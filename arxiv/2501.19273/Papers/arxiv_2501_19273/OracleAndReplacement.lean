module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Model
   Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation",
   arXiv:2501.19273v4, https://arxiv.org/abs/2501.19273v4, DOI:
   https://doi.org/10.1109/tit.2025.3649611. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2501_19273.LowerBounds

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2501_19273.MomentBounds
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Oracle-Assisted Minimax Bounds and Data-Replacement Lower Bounds

Formalization of the oracle-assisted self-consuming estimation model and Lemma 5
(Section III-B and Appendix C), Corollary 4 (Section III-A and Appendix A), sharpness
counterexamples, and the multi-stage data-replacement recursion of Section IV-E for
`self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`, lines 235–254, 405–421, 499–505,
574–609).

## Main declarations (all in `namespace Papers.arxiv_2501_19273`)

* **Oracle model & Lemma 5**: `OracleStageData`, `OracleSampleHistory`, `OracleStageEstimator`,
  `oracleStepKernel`, `oracleSelfConsumingMeasure`, `oracleWorstCaseL2SqRisk`,
  `oracleMinimaxL2SqRisk`, `klDiv_oracleSelfConsumingMeasure_eq`, `oracleMinimaxL2SqRisk_ge`,
  `oracleEmpiricalEstimator`, `oracleMinimaxL2SqRisk_le`.
* **Data replacement & Corollary 4**: `replacementMixKernel`, `replacementBatchMeasure`,
  `replacementErrorTerm`, `replacementWorstCaseRisk`, `replacementMinimaxRisk`,
  `replacementWorstCaseL2SqRisk`, `replacementWorstCaseL1Risk`, `replacementMinimaxL2SqRisk`,
  `replacementMinimaxL1Risk`, `klDiv_replacementBatchMeasure_same_prior_le`,
  `klDiv_replacementBatchMeasure_le`, `ReplacementPriorAssouadKL`, `replacementMinimaxL2SqRisk_ge`,
  `replacementMinimaxL1Risk_ge`, `replacementMinimaxL2SqRisk_ge_of_const`,
  `not_replacementMinimaxL2SqRisk_ge_of_dirac`, `not_replacementMinimaxL2SqRisk_ge_of_lt_quarter`.
* **Section IV-E recursion & simplex diameter**: `replacementErrorTerm_le_mul_worstCase`,
  `replacement_stage_step_ge`, `replacement_trajectory_inf_ge`,
  `replacement_trajectory_inf_ge_two`, `l2SqLoss_dirac_eq_two`.

## Source correspondence & formalization notes

* Corollary 4 (lines 235–242) omits $k \ge 2$, omits
  $D_{\mathrm{KL}}(\mathbf{Q}_{p_v} \| \mathbf{Q}_{p_{v-2e_j}})$ (refuted for $\mathbf{Q}_p =
  \delta_p$ by `not_replacementMinimaxL2SqRisk_ge_of_dirac`), and requires $k/4 \le n_1 \alpha^2 +
  h(1/(4k))$ (`not_replacementMinimaxL2SqRisk_ge_of_lt_quarter`).
* Section IV-E line 410 omits the minus sign in $\hat{P}_t[j] < p'[j] - \frac{1}{4k}$ (cf. line
  241), and line 420 states $M \le \sqrt{2}$ whereas the sharp $\ell_2^2$ diameter for $k \ge 2$ is
  $2$ (`l2SqLoss_dirac_eq_two`), giving $m \ge \frac{1}{512(B_0 + n \alpha^2 + 32 k^2 n \alpha)}$
  (and $\frac{1}{512(1 + 32 k^2) n \alpha}$ when $B_0 = 0$).
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2501_19273

open ProbabilityTheory MeasureTheory InformationTheory Convexity TauCeti.Probability

/-! ### 1. Oracle-Assisted Sample Histories, Step Kernel, and Joint Law -/

/-- Per-stage observable data (`false` = real, `true` = synthetic). -/
abbrev OracleStageData (n : ℕ → ℕ) (k : ℕ) : ℕ → Type
  | 0 => Fin (n 0) → Fin k
  | i + 1 => (Fin (n (i + 1)) → Bool) × (Fin (n (i + 1)) → Fin k)

instance instFintypeOracleStageData (n : ℕ → ℕ) (k i : ℕ) : Fintype (OracleStageData n k i) := by
  cases i <;> infer_instance
instance instMeasurableSpaceOracleStageData (n : ℕ → ℕ) (k i : ℕ) :
    MeasurableSpace (OracleStageData n k i) := by cases i <;> infer_instance
instance instDiscreteMeasurableSpaceOracleStageData (n : ℕ → ℕ) (k i : ℕ) :
    DiscreteMeasurableSpace (OracleStageData n k i) := by cases i <;> infer_instance

/-- Oracle-assisted sample history up to stage `t`. -/
abbrev OracleSampleHistory (n : ℕ → ℕ) (k t : ℕ) : Type :=
  ∀ i : Fin (t + 1), OracleStageData n k i.1

/-- Deterministic stage-`i` estimator with oracle source access. -/
abbrev OracleStageEstimator (n : ℕ → ℕ) (k i : ℕ) : Type :=
  OracleSampleHistory n k i → StdSimplex ℝ≥0 (Fin k)

/-- Prefix of the first `t + 1` stages of a stage-`(t + 1)` oracle sample history. -/
@[expose] def oracleHistoryInit {n : ℕ → ℕ} {k t : ℕ} (x : OracleSampleHistory n k (t + 1)) :
    OracleSampleHistory n k t := fun i ↦ x i.castSucc

@[simp, grind =]
theorem oracleHistoryInit_apply {n : ℕ → ℕ} {k t : ℕ} (x : OracleSampleHistory n k (t + 1))
    (i : Fin (t + 1)) : oracleHistoryInit x i = x i.castSucc := rfl

/-- Final stage-`(t + 1)` pair $(W_{t+1}^{n_{t+1}}, X_{t+1}^{n_{t+1}})$ of an oracle history. -/
@[expose] def oracleHistoryLast {n : ℕ → ℕ} {k t : ℕ} (x : OracleSampleHistory n k (t + 1)) :
    (Fin (n (t + 1)) → Bool) × (Fin (n (t + 1)) → Fin k) := x (Fin.last (t + 1))

/-- Measurable equivalence identifying `OracleSampleHistory n k 0` with `Fin (n 0) → Fin k`. -/
@[expose] def oracleHistoryZeroMeasurableEquiv {n : ℕ → ℕ} {k : ℕ} :
    OracleSampleHistory n k 0 ≃ᵐ (Fin (n 0) → Fin k) where
  toFun x := x 0
  invFun x₀ i := Fin.cases x₀ (fun j ↦ Fin.elim0 j) i
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  right_inv _ := rfl
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

/-- Measurable equivalence splitting `OracleSampleHistory n k (t + 1)` into
`(oracleHistoryInit, oracleHistoryLast)`. -/
@[expose] def oracleHistorySplitMeasurableEquiv {n : ℕ → ℕ} {k t : ℕ} :
    OracleSampleHistory n k (t + 1) ≃ᵐ
      OracleSampleHistory n k t × ((Fin (n (t + 1)) → Bool) × (Fin (n (t + 1)) → Fin k)) where
  toFun x := (oracleHistoryInit x, oracleHistoryLast x)
  invFun p := Fin.snoc (α := fun i : Fin (t + 2) ↦ OracleStageData n k i.1) p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := Prod.ext (funext fun i ↦
      Fin.snoc_castSucc (α := fun j : Fin (t + 2) ↦ OracleStageData n k j.1) p.2 p.1 i)
    (Fin.snoc_last (α := fun j : Fin (t + 2) ↦ OracleStageData n k j.1) p.2 p.1)
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

/-- Conditional kernel generating stage-`(t + 1)` samples given indicators `w` and history `x`. -/
@[expose] noncomputable def oracleCondSampleKernel {k t : ℕ} (n : ℕ → ℕ)
    (est : OracleStageEstimator n k t) (p : StdSimplex ℝ≥0 (Fin k))
    (x : OracleSampleHistory n k t) : Kernel (Fin (n (t + 1)) → Bool) (Fin (n (t + 1)) → Fin k) :=
  ⟨fun w ↦ Measure.pi fun s ↦ categoricalMeasure (if w s then est x else p), measurable_of_finite _⟩
instance instIsMarkovKernelOracleCondSampleKernel {k t : ℕ} (n : ℕ → ℕ)
    (est : OracleStageEstimator n k t) (p : StdSimplex ℝ≥0 (Fin k))
    (x : OracleSampleHistory n k t) : IsMarkovKernel (oracleCondSampleKernel n est p x) where
  isProbabilityMeasure _ := by dsimp [oracleCondSampleKernel]; infer_instance

/-- Oracle-assisted transition kernel generating `(W_{t+1}^{n_{t+1}}, X_{t+1}^{n_{t+1}})` given
the stage-`t` oracle history `x`. -/
@[expose] noncomputable def oracleStepKernel {k t : ℕ} (n : ℕ → ℕ) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (est : OracleStageEstimator n k t)
    (p : StdSimplex ℝ≥0 (Fin k)) : Kernel (OracleSampleHistory n k t)
      ((Fin (n (t + 1)) → Bool) × (Fin (n (t + 1)) → Fin k)) :=
  ⟨fun x ↦ (Measure.pi fun _ : Fin (n (t + 1)) ↦ bernoulliMeasure false true ⟨α_next, hα⟩) ⊗ₘ
    oracleCondSampleKernel n est p x, measurable_of_finite _⟩

@[simp, grind =]
theorem oracleStepKernel_apply {k t : ℕ} (n : ℕ → ℕ) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (est : OracleStageEstimator n k t)
    (p : StdSimplex ℝ≥0 (Fin k)) (x : OracleSampleHistory n k t) :
    oracleStepKernel n α_next hα est p x = (Measure.pi fun _ : Fin (n (t + 1)) ↦
        bernoulliMeasure false true ⟨α_next, hα⟩) ⊗ₘ oracleCondSampleKernel n est p x := rfl

instance instIsMarkovKernelOracleStepKernel {k t : ℕ} (n : ℕ → ℕ) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (est : OracleStageEstimator n k t)
    (p : StdSimplex ℝ≥0 (Fin k)) : IsMarkovKernel (oracleStepKernel n α_next hα est p) where
  isProbabilityMeasure x := by rw [oracleStepKernel_apply]; infer_instance

/-- Recursive joint law $\bar{\mathbf{P}}'_{t, (p)}$ of the oracle-assisted sample history. -/
@[expose] noncomputable def oracleSelfConsumingMeasure {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) :
    (t : ℕ) → (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1) →
      (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) →
      (p : StdSimplex ℝ≥0 (Fin k)) → Measure (OracleSampleHistory n k t)
  | 0, _, _, p => (Measure.pi fun _ : Fin (n 0) ↦
        categoricalMeasure p).map oracleHistoryZeroMeasurableEquiv.symm
  | t + 1, hα, pHat, p => ((oracleSelfConsumingMeasure n α t
          (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) p) ⊗ₘ
        oracleStepKernel n (α (t + 1))
          (hα (t + 1) (Nat.succ_pos t) le_rfl) (pHat (Fin.last t)) p).map
        oracleHistorySplitMeasurableEquiv.symm

theorem oracleSelfConsumingMeasure_zero {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ i, 1 ≤ i → i ≤ 0 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin 0, OracleStageEstimator n k i.1) (p : StdSimplex ℝ≥0 (Fin k)) :
    oracleSelfConsumingMeasure n α 0 hα pHat p = (Measure.pi fun _ : Fin (n 0) ↦
        categoricalMeasure p).map oracleHistoryZeroMeasurableEquiv.symm := rfl

theorem oracleSelfConsumingMeasure_succ {k t : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ i, 1 ≤ i → i ≤ t + 1 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin (t + 1), OracleStageEstimator n k i.1) (p : StdSimplex ℝ≥0 (Fin k)) :
    oracleSelfConsumingMeasure n α (t + 1) hα pHat p = ((oracleSelfConsumingMeasure n α t
          (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) p) ⊗ₘ
        oracleStepKernel n (α (t + 1))
          (hα (t + 1) (Nat.succ_pos t) le_rfl) (pHat (Fin.last t)) p).map
        oracleHistorySplitMeasurableEquiv.symm := rfl

instance instIsProbabilityMeasureOracleSelfConsumingMeasure {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (t : ℕ) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) (p : StdSimplex ℝ≥0 (Fin k)) :
    IsProbabilityMeasure (oracleSelfConsumingMeasure n α t hα pHat p) := by
  induction t with
  | zero => rw [oracleSelfConsumingMeasure_zero]; infer_instance
  | succ t ih =>
    rw [oracleSelfConsumingMeasure_succ]
    have _ := ih (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc)
    infer_instance

/-! ### 2. Oracle-Assisted Risks, KL Decomposition, and Lemma 5 Lower Bound -/

/-- Worst-case expected $\ell_2^2$ risk of a stage-`t` oracle-assisted estimator `est`. -/
@[expose] noncomputable def oracleWorstCaseL2SqRisk {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) (est : OracleStageEstimator n k t) : ℝ :=
  ⨆ p : StdSimplex ℝ≥0 (Fin k),
    ∫ x, l2SqLoss (est x) p ∂oracleSelfConsumingMeasure n α t hα pHat p

/-- Stage-`t` oracle-assisted minimax $\ell_2^2$ risk $r^{\ell_2^2, \mathrm{oracle}}_{t, k}$. -/
@[expose] noncomputable def oracleMinimaxL2SqRisk {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) : ℝ :=
  ⨅ est : OracleStageEstimator n k t, oracleWorstCaseL2SqRisk n α t hα pHat est

private lemma bddAbove_range_oracle_integral_l2SqLoss {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) (est : OracleStageEstimator n k t) :
    BddAbove (Set.range fun p : StdSimplex ℝ≥0 (Fin k) ↦
      ∫ x, l2SqLoss (est x) p ∂oracleSelfConsumingMeasure n α t hα pHat p) :=
  ⟨2, by rintro _ ⟨p, rfl⟩; exact ((integral_mono Integrable.of_finite Integrable.of_finite fun x ↦
    l2SqLoss_le_two (est x) p).trans_eq (by rw [integral_const, probReal_univ, one_smul]))⟩

theorem oracleWorstCaseL2SqRisk_le_iff {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1)
    (est : OracleStageEstimator n k t) {B : ℝ} : oracleWorstCaseL2SqRisk n α t hα pHat est ≤ B ↔
      ∀ p : StdSimplex ℝ≥0 (Fin k),
        ∫ x, l2SqLoss (est x) p ∂oracleSelfConsumingMeasure n α t hα pHat p ≤ B :=
  ciSup_le_iff (bddAbove_range_oracle_integral_l2SqLoss n α t hα pHat est)

theorem oracleMinimaxL2SqRisk_le_worstCaseL2SqRisk {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ)
    (t : ℕ) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) (est : OracleStageEstimator n k t) :
    oracleMinimaxL2SqRisk n α t hα pHat ≤ oracleWorstCaseL2SqRisk n α t hα pHat est :=
  ciInf_le ⟨0, by rintro _ ⟨e, rfl⟩; exact (integral_nonneg fun x ↦ l2SqLoss_nonneg (e x)
    (uniformStdSimplex k)).trans (le_ciSup (bddAbove_range_oracle_integral_l2SqLoss n α t hα
      pHat e) (uniformStdSimplex k))⟩ est

private lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable) ((klDiv_map_le _ _ e.symm.measurable).trans_eq' (by
    rw [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable]; simp))

private lemma klDiv_pi_categorical_family {k m : ℕ} (P Q : Fin m → StdSimplex ℝ≥0 (Fin k)) :
    klDiv (Measure.pi fun s : Fin m ↦ categoricalMeasure (P s))
        (Measure.pi fun s : Fin m ↦ categoricalMeasure (Q s)) = ∑ s : Fin m, klDiv
        (categoricalMeasure (P s)) (categoricalMeasure (Q s)) := by
  induction m with
  | zero =>
    rw [← klDiv_map_equiv (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → Fin k) Unit),
      (measurePreserving_pi_empty _).map_eq, (measurePreserving_pi_empty _).map_eq,
      klDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    rw [← klDiv_map_equiv (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin k) 0),
      (measurePreserving_piFinSuccAbove _ 0).map_eq,
      (measurePreserving_piFinSuccAbove _ 0).map_eq, TauCeti.klDiv_prod_prod]
    simp only [Fin.succAbove_zero]
    rw [ih (fun s ↦ P s.succ) (fun s ↦ Q s.succ), Fin.sum_univ_succ]

private lemma lintegral_bernoulli_ite_false {m : ℕ} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : Fin m) (C : ℝ≥0∞) :
    (∫⁻ w : Fin m → Bool, (if w s = false then C else 0)
      ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure false true ⟨α, hα⟩)) =
      ENNReal.ofReal α * C := by
  let μB := bernoulliMeasure false true ⟨α, hα⟩
  have hfalse : μB {false} = ENNReal.ofReal α := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ MeasurableSet.of_discrete (by simp) (by simp)]
    simp only [ENNReal.ofReal]; congr 1; exact Subtype.ext (Real.coe_toNNReal _ hα.1).symm
  have h := lintegral_map (μ := Measure.pi fun _ : Fin m ↦ μB) (f := fun b : Bool ↦
    if b = false then C else 0) (measurable_of_finite _) (measurable_pi_apply s)
  rw [(measurePreserving_eval (fun _ : Fin m ↦ μB) s).map_eq, lintegral_fintype,
    Fintype.sum_bool] at h
  simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, zero_add] at h
  exact h.symm.trans (by simp [hfalse, mul_comm])

private lemma klDiv_oracleStepKernel {k t : ℕ} (n : ℕ → ℕ) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (est : OracleStageEstimator n k t)
    (p q : StdSimplex ℝ≥0 (Fin k)) (x : OracleSampleHistory n k t) : klDiv
        (oracleStepKernel n α_next hα est p x) (oracleStepKernel n α_next hα est q x) =
      ENNReal.ofReal ((n (t + 1) : ℝ) * α_next) * klDiv (categoricalMeasure p)
          (categoricalMeasure q) := by
  rw [oracleStepKernel_apply, oracleStepKernel_apply, TauCeti.klDiv_compProd_eq_add_lintegral,
    klDiv_self, zero_add]
  have hker : ∀ w : Fin (n (t + 1)) → Bool, klDiv (oracleCondSampleKernel n est p x w)
        (oracleCondSampleKernel n est q x w) = ∑ s : Fin (n (t + 1)), if w s = false then
          klDiv (categoricalMeasure p) (categoricalMeasure q) else 0 := fun w ↦ by
    dsimp [oracleCondSampleKernel]; rw [klDiv_pi_categorical_family]
    exact Finset.sum_congr rfl fun s _ ↦ by cases w s <;> simp
  simp_rw [hker]; rw [lintegral_fintype]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← lintegral_fintype, lintegral_bernoulli_ite_false hα]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Exact KL decomposition (eq. (19), line 584) for oracle-assisted
self-consuming sample laws when `α 0 = 1`. -/
theorem klDiv_oracleSelfConsumingMeasure_eq {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) (p q : StdSimplex ℝ≥0 (Fin k)) : klDiv
        (oracleSelfConsumingMeasure n α t hα pHat p)
        (oracleSelfConsumingMeasure n α t hα pHat q) =
      ENNReal.ofReal (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) * klDiv
          (categoricalMeasure p) (categoricalMeasure q) := by
  induction t with
  | zero => rw [oracleSelfConsumingMeasure_zero, oracleSelfConsumingMeasure_zero,
      klDiv_map_equiv oracleHistoryZeroMeasurableEquiv.symm, klDiv_pi_categoricalMeasure,
      Finset.range_one, Finset.sum_singleton, hα₀, mul_one, ENNReal.ofReal_natCast]
  | succ t ih =>
    rw [oracleSelfConsumingMeasure_succ, oracleSelfConsumingMeasure_succ,
      klDiv_map_equiv oracleHistorySplitMeasurableEquiv.symm,
      TauCeti.klDiv_compProd_eq_add_lintegral]
    simp_rw [klDiv_oracleStepKernel]
    rw [lintegral_const, measure_univ, mul_one,
      ih (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc),
      ← add_mul, ← ENNReal.ofReal_add (Finset.sum_nonneg fun i hi ↦ by
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos; · simp [hα₀]
          exact mul_nonneg (Nat.cast_nonneg _)
            (hα i hi_pos (Nat.le_succ_of_le (Finset.mem_range_succ_iff.mp hi))).1)
        (mul_nonneg (Nat.cast_nonneg _) (hα (t + 1) (Nat.succ_pos t) le_rfl).1)]
    conv_rhs => rw [Finset.sum_range_succ]

private lemma toReal_klDiv_categorical_assouad_le' {k : ℕ} [NeZero k] {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) (v : AssouadVertex k) (j : Fin (k / 2))
    (hv : v j = true) :
    let hδ_icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
    (klDiv (categoricalMeasure (assouadStdSimplex δ hδ_icc v)) (categoricalMeasure
          (assouadStdSimplex δ hδ_icc (assouadFlip v j)))).toReal ≤
      8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2)) := by
  intro hδ_icc; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hδ_ico : δ ∈ Set.Ico (0 : ℝ) 1 := ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩
  let pv := assouadStdSimplex δ hδ_icc v; let pw := assouadStdSimplex δ hδ_icc (assouadFlip v j)
  have hsum := toReal_klDiv_categoricalMeasure_le_sum_sq_div pv pw
    (coe_weights_assouadStdSimplex_pos hδ_ico (assouadFlip v j))
  let j₁ : Fin k := ⟨j.1, by omega⟩; let j₂ : Fin k := ⟨j.1 + k / 2, by omega⟩
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase (Finset.univ.erase j₁) _
      (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩), Finset.sum_eq_zero fun x hx ↦ by
      rw [coe_weights_assouadStdSimplex_sub_flip δ hδ_icc v j hv x,
        ite_eq_right fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h),
        ite_eq_right fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)]; simp, add_zero] at hsum
  have h1 : ((pv.weights j₁ : ℝ) - (pw.weights j₁ : ℝ)) ^ 2 / (pw.weights j₁ : ℝ) =
      (4 * δ ^ 2 / (k : ℝ)) * (1 / (1 - δ)) := by
    rw [coe_weights_assouadStdSimplex_first, coe_weights_assouadStdSimplex_first,
      assouadFlip_same, hv, assouadSign_true, Bool.not_true, assouadSign_false]
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_ico.2
    field_simp; ring
  have h2 : ((pv.weights j₂ : ℝ) - (pw.weights j₂ : ℝ)) ^ 2 / (pw.weights j₂ : ℝ) =
      (4 * δ ^ 2 / (k : ℝ)) * (1 / (1 + δ)) := by
    rw [coe_weights_assouadStdSimplex_second, coe_weights_assouadStdSimplex_second,
      assouadFlip_same, hv, assouadSign_true, Bool.not_true, assouadSign_false]
    simp only [one_mul, neg_one_mul, sub_neg_eq_add]
    have h1δ : 0 < 1 + δ := by linarith [hδ.1]
    field_simp; ring
  rw [h1, h2, ← mul_add] at hsum
  exact (hsum.trans (mul_le_mul_of_nonneg_left (inv_one_sub_add_inv_one_add_le hδ)
    (by positivity))).trans_eq (by field_simp [hk_pos.ne']; ring)

/-- Lemma 5 lower bound: for `2 ≤ k`, `α 0 = 1`, and
`(k : ℝ) / 4 ≤ ∑ i ≤ t, n i * α i`, the oracle-assisted minimax $\ell_2^2$ risk is at least
`(1 / 512) / (∑ i ≤ t, n i * α i)`. -/
theorem oracleMinimaxL2SqRisk_ge {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1)
    (hthresh : (k : ℝ) / 4 ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) :
    (1 / 512 : ℝ) / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) ≤
      oracleMinimaxL2SqRisk n α t hα pHat := by
  have : NeZero k := ⟨by omega⟩; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i :=
    lt_of_lt_of_le (by positivity) hthresh
  refine le_ciInf fun est ↦ iSup_integral_l2SqLoss_ge_of_klDiv_le hk
    (oracleSelfConsumingMeasure n α t hα pHat) hthresh (fun j v hv ↦ ?_)
    (measurable_of_finite est)
  have hδq := assouadDelta_mem_Icc_quarter hk hthresh
  have hδ_ico : _ ∈ Set.Ico (0 : ℝ) 1 := ⟨hδq.1, lt_of_le_of_lt hδq.2 (by norm_num)⟩
  rw [klDiv_oracleSelfConsumingMeasure_eq n α t hα₀, ← ENNReal.ofReal_toReal
      (klDiv_categoricalMeasure_ne_top_of_pos _ _
        (coe_weights_assouadStdSimplex_pos hδ_ico (assouadFlip v j))),
    ← ENNReal.ofReal_mul hB_pos.le]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (toReal_klDiv_categorical_assouad_le' hδq v j hv) hB_pos.le).trans_eq (by ring))

/-! ### 3. Oracle Empirical Estimator and Lemma 5 Upper Bound -/

/-- Flat sample index `(0, s)` at stage `0` and `(r + 1, s)` at stages `1..t`. -/
abbrev OracleSampleIdx (n : ℕ → ℕ) (t : ℕ) : Type := Fin (n 0) ⊕ (Σ r : Fin t, Fin (n (r.1 + 1)))

/-- Extracts the full source-indicator vector (`false` at stage `0`, `W_{r+1}[s]` at `r + 1`). -/
@[expose] def oracleIndicators {n : ℕ → ℕ} {k t : ℕ} (x : OracleSampleHistory n k t) :
    OracleSampleIdx n t → Bool
  | Sum.inl _ => false
  | Sum.inr ⟨r, s⟩ => (x r.succ).1 s

/-- Extracts the flat sample vector across stages `0..t` from an oracle sample history. -/
@[expose] def oracleSamples {n : ℕ → ℕ} {k t : ℕ} (x : OracleSampleHistory n k t) :
    OracleSampleIdx n t → Fin k
  | Sum.inl s => (x 0) s
  | Sum.inr ⟨r, s⟩ => (x r.succ).2 s

/-- Oracle empirical estimator $\hat{p}_{t, \mathrm{oracle}}$ (line 597): outputs the empirical
distribution of all real samples (`W = false`, including all stage-`0` samples), defaulting to
`uniformStdSimplex k` when the real-sample count `Z_t` is `0`. -/
@[expose] noncomputable def oracleEmpiricalEstimator (n : ℕ → ℕ) (k t : ℕ) [NeZero k] :
    OracleStageEstimator n k t := fun x ↦
  let realSet := Finset.univ.filter fun idx : OracleSampleIdx n t ↦ oracleIndicators x idx = false
  if hz : realSet.card = 0 then uniformStdSimplex k else
    { weights := Finsupp.equivFunOnFinite.symm fun j ↦
        ((realSet.filter fun idx ↦ oracleSamples x idx = j).card : ℝ≥0) / (realSet.card : ℝ≥0)
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm,
          ← Finset.sum_div]
        have hsum : (∑ j : Fin k, ((realSet.filter fun idx ↦ oracleSamples x idx = j).card :
            ℝ≥0)) = (realSet.card : ℝ≥0) := by
          exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := realSet)
            (t := (Finset.univ : Finset (Fin k))) (f := oracleSamples x)
            fun _ _ ↦ Finset.mem_univ _).symm
        rw [hsum, div_self (Nat.cast_ne_zero.mpr hz)] }

private def oracleAlphaFlat (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) : OracleSampleIdx n t → ℝ
  | Sum.inl _ => α 0
  | Sum.inr ⟨r, _⟩ => α (r.1 + 1)

private lemma sum_oracleAlphaFlat (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) :
    ∑ idx : OracleSampleIdx n t, oracleAlphaFlat n α t idx =
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [oracleAlphaFlat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ (n (r + 1) : ℝ) * α (r + 1)) t, Finset.sum_range_succ']
  ring

private noncomputable def oracleCondStepKernel {n : ℕ → ℕ} {k t : ℕ} (n_next : ℕ)
    (est : OracleStageEstimator n k t) (p : StdSimplex ℝ≥0 (Fin k))
    (w_next : Fin n_next → Bool) :
    Kernel (OracleSampleHistory n k t) ((Fin n_next → Bool) × (Fin n_next → Fin k)) :=
  ⟨fun x_prev ↦ (Measure.pi fun s ↦ categoricalMeasure (if w_next s then est x_prev else p)).map
    (fun y ↦ (w_next, y)), measurable_of_finite _⟩

private instance instIsMarkovKernelOracleCondStepKernel {n : ℕ → ℕ} {k t : ℕ} (n_next : ℕ)
    (est : OracleStageEstimator n k t) (p : StdSimplex ℝ≥0 (Fin k))
    (w_next : Fin n_next → Bool) :
    IsMarkovKernel (oracleCondStepKernel (n := n) (t := t) n_next est p w_next) where
  isProbabilityMeasure _ := by dsimp [oracleCondStepKernel]; infer_instance

private noncomputable def oracleCondHistoryKernel {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) :
    (t : ℕ) → (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) →
      (p : StdSimplex ℝ≥0 (Fin k)) → Kernel (OracleSampleIdx n t → Bool) (OracleSampleHistory n k t)
  | 0, _, p => ⟨fun _ ↦ (Measure.pi fun _ : Fin (n 0) ↦
      categoricalMeasure p).map oracleHistoryZeroMeasurableEquiv.symm, measurable_of_finite _⟩
  | t + 1, pHat, p => ⟨fun w ↦ ((oracleCondHistoryKernel n α t (fun i ↦ pHat i.castSucc) p
        (Sum.elim (fun s ↦ w (Sum.inl s)) (fun idx ↦ w (Sum.inr ⟨idx.1.castSucc, idx.2⟩)))) ⊗ₘ
      oracleCondStepKernel (n (t + 1)) (pHat (Fin.last t)) p
        (fun s ↦ w (Sum.inr ⟨Fin.last t, s⟩))).map
    oracleHistorySplitMeasurableEquiv.symm, measurable_of_finite _⟩

private instance instIsMarkovKernelOracleCondHistoryKernel {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (t : ℕ) (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) (p : StdSimplex ℝ≥0 (Fin k)) :
    IsMarkovKernel (oracleCondHistoryKernel n α t pHat p) where
  isProbabilityMeasure w := by
    induction t with
    | zero => dsimp [oracleCondHistoryKernel]; infer_instance
    | succ t ih =>
      dsimp [oracleCondHistoryKernel]; have _ := ih (fun i ↦ pHat i.castSucc)
        (Sum.elim (fun s ↦ w (Sum.inl s)) (fun idx ↦ w (Sum.inr ⟨idx.1.castSucc, idx.2⟩)))
      infer_instance

private def oracleIdxSplitEquiv (n : ℕ → ℕ) (t : ℕ) :
    OracleSampleIdx n (t + 1) ≃ OracleSampleIdx n t ⊕ Fin (n (t + 1)) where
  toFun := Sum.elim (fun s ↦ Sum.inl (Sum.inl s)) (fun idx ↦ Fin.lastCases (fun s ↦ Sum.inr s)
    (fun r s ↦ Sum.inl (Sum.inr ⟨r, s⟩)) idx.1 idx.2)
  invFun := Sum.elim (Sum.elim (fun s ↦ Sum.inl s) (fun idx ↦ Sum.inr ⟨idx.1.castSucc, idx.2⟩))
    (fun s ↦ Sum.inr ⟨Fin.last t, s⟩)
  left_inv := by
    rintro (s | ⟨r, s⟩); · rfl
    by_cases hr : r = Fin.last t; · subst hr; simp
    · obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr; simp
  right_inv := by rintro ((s | ⟨r, s⟩) | s) <;> simp

private lemma oracleSelfConsumingMeasure_eq_bind_cond {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) (p : StdSimplex ℝ≥0 (Fin k))
    (hq : ∀ idx : OracleSampleIdx n t, oracleAlphaFlat n α t idx ∈ Set.Icc (0 : ℝ) 1) :
    oracleSelfConsumingMeasure n α t hα pHat p = ((Measure.pi fun idx : OracleSampleIdx n t ↦
        bernoulliMeasure false true ⟨oracleAlphaFlat n α t idx, hq idx⟩) ⊗ₘ
        oracleCondHistoryKernel n α t pHat p).snd := by
  classical
  induction t with
  | zero =>
    rw [oracleSelfConsumingMeasure_zero, Measure.snd_compProd]; dsimp [oracleCondHistoryKernel]
    rw [Measure.bind_const]; simp [measure_univ]
  | succ t ih =>
    rw [oracleSelfConsumingMeasure_succ, Measure.snd_compProd]
    have hq_prev : ∀ idx, oracleAlphaFlat n α t idx ∈ Set.Icc (0 : ℝ) 1 := by
      rintro (s | ⟨r, s⟩); · simp [oracleAlphaFlat, hα₀]
      exact hα (r.1 + 1) (Nat.succ_pos _) (Nat.le_succ_of_le (Nat.succ_le_of_lt r.2))
    let μ_prev := Measure.pi fun idx : OracleSampleIdx n t ↦
      bernoulliMeasure false true ⟨oracleAlphaFlat n α t idx, hq_prev idx⟩
    let μ_next := Measure.pi fun _ : Fin (n (t + 1)) ↦
      bernoulliMeasure false true ⟨α (t + 1), hα (t + 1) (Nat.succ_pos t) le_rfl⟩
    let eIdx := oracleIdxSplitEquiv n t
    let eBool : (OracleSampleIdx n (t + 1) → Bool) ≃ᵐ
        (OracleSampleIdx n t → Bool) × (Fin (n (t + 1)) → Bool) :=
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eIdx).trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ Bool))
    have hmp : MeasurePreserving eBool (Measure.pi fun idx : OracleSampleIdx n (t + 1) ↦
          bernoulliMeasure false true ⟨oracleAlphaFlat n α (t + 1) idx, hq idx⟩)
        (μ_prev.prod μ_next) := by
      let ν := fun i : OracleSampleIdx n t ⊕ Fin (n (t + 1)) ↦
        bernoulliMeasure false true ⟨oracleAlphaFlat n α (t + 1) (eIdx.symm i), hq _⟩
      have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eIdx)
          (Measure.pi fun idx : OracleSampleIdx n (t + 1) ↦
            bernoulliMeasure false true ⟨oracleAlphaFlat n α (t + 1) idx, hq idx⟩)
          (Measure.pi ν) := by
        convert measurePreserving_piCongrLeft ν eIdx using 2
        funext idx; simp [ν, eIdx.symm_apply_apply]
      have hprod_eq : (Measure.pi fun i ↦ ν (Sum.inl i)).prod (Measure.pi fun s ↦ ν (Sum.inr s)) =
          μ_prev.prod μ_next := congrArg₂ Measure.prod
        (congrArg Measure.pi (funext fun idx ↦ by rcases idx with s | ⟨r, s⟩ <;> rfl)) rfl
      exact hprod_eq ▸ (measurePreserving_sumPiEquivProdPi ν).comp h1
    have hprev_eq := ih (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂))
      (fun i ↦ pHat i.castSucc) hq_prev
    rw [Measure.snd_compProd] at hprev_eq; rw [← hmp.symm.map_eq]
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.map_apply oracleHistorySplitMeasurableEquiv.symm.measurable
        MeasurableSet.of_discrete, Measure.compProd_apply
        (oracleHistorySplitMeasurableEquiv.symm.measurable MeasurableSet.of_discrete),
      lintegral_fintype, Measure.bind_map eBool.symm.measurable.aemeasurable
        (measurable_of_finite _).aemeasurable, Measure.bind_apply MeasurableSet.of_discrete
        (measurable_of_finite _).aemeasurable, lintegral_fintype, Fintype.sum_prod_type]
    have hprev_sum : ∀ x₁, (oracleSelfConsumingMeasure n α t
        (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) p) {x₁} =
        ∑ w_prev, oracleCondHistoryKernel n α t (fun i ↦ pHat i.castSucc) p w_prev {x₁} *
          μ_prev {w_prev} := fun x₁ ↦ by
      rw [hprev_eq, Measure.bind_apply MeasurableSet.of_discrete
        (measurable_of_finite _).aemeasurable, lintegral_fintype]
    simp_rw [hprev_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w_prev _ ↦ ?_
    have hlhs : ∀ w_next : Fin (n (t + 1)) → Bool,
        oracleCondHistoryKernel n α (t + 1) pHat p (eBool.symm (w_prev, w_next)) {x} *
          (μ_prev.prod μ_next) {(w_prev, w_next)} = ∑ x_prev : OracleSampleHistory n k t,
          (Measure.pi fun s ↦ categoricalMeasure (if w_next s then pHat (Fin.last t) x_prev
            else p)) (Prod.mk w_next ⁻¹' (Prod.mk x_prev ⁻¹'
              (oracleHistorySplitMeasurableEquiv.symm ⁻¹' {x}))) * μ_next {w_next} *
          (oracleCondHistoryKernel n α t (fun i ↦ pHat i.castSucc) p w_prev {x_prev} *
            μ_prev {w_prev}) := fun w_next ↦ by
      have hw_prev : Sum.elim (fun s ↦ (eBool.symm (w_prev, w_next)) (Sum.inl s))
          (fun idx ↦ (eBool.symm (w_prev, w_next)) (Sum.inr ⟨idx.1.castSucc, idx.2⟩)) =
          w_prev := by
        ext (s | ⟨r, s⟩); · rfl
        change (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ Bool).symm (w_prev, w_next)
          (eIdx (Sum.inr ⟨r.castSucc, s⟩)) = w_prev (Sum.inr ⟨r, s⟩)
        dsimp [eIdx, oracleIdxSplitEquiv]; rw [Fin.lastCases_castSucc]; rfl
      have hw_next : (fun s : Fin (n (t + 1)) ↦
          (eBool.symm (w_prev, w_next)) (Sum.inr ⟨Fin.last t, s⟩)) = w_next := by
        ext s; change (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ Bool).symm (w_prev, w_next)
          (eIdx (Sum.inr ⟨Fin.last t, s⟩)) = w_next s
        dsimp [eIdx, oracleIdxSplitEquiv]; rw [Fin.lastCases_last]; rfl
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]; dsimp [oracleCondHistoryKernel]
      rw [hw_prev, hw_next, Measure.map_apply oracleHistorySplitMeasurableEquiv.symm.measurable
          MeasurableSet.of_discrete, Measure.compProd_apply
          (oracleHistorySplitMeasurableEquiv.symm.measurable MeasurableSet.of_discrete),
        lintegral_fintype]
      simp_rw [oracleCondStepKernel, Kernel.coe_mk,
        Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x_prev _ ↦ by ring
    simp_rw [hlhs]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x_prev _ ↦ ?_
    rw [oracleStepKernel_apply, Measure.compProd_apply
      ((measurable_of_finite _) (MeasurableSet.of_discrete)), lintegral_fintype, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w_next _ ↦ rfl

private lemma oracleCondHistoryKernel_real_law {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1) (p : StdSimplex ℝ≥0 (Fin k))
    (w : OracleSampleIdx n t → Bool) (hw₀ : ∀ s : Fin (n 0), w (Sum.inl s) = false) :
    (∀ᵐ x ∂(oracleCondHistoryKernel n α t pHat p w), oracleIndicators x = w) ∧
    (oracleCondHistoryKernel n α t pHat p w).map
      (fun x (u : {idx : OracleSampleIdx n t // w idx = false}) ↦ oracleSamples x u.1) =
      Measure.pi fun _ : {idx : OracleSampleIdx n t // w idx = false} ↦ categoricalMeasure p := by
  induction t with
  | zero =>
    constructor
    · dsimp [oracleCondHistoryKernel]
      rw [ae_map_iff oracleHistoryZeroMeasurableEquiv.symm.measurable.aemeasurable
        (MeasurableSet.of_discrete (s := {x | oracleIndicators x = w}))]
      exact Filter.Eventually.of_forall fun _ ↦ funext fun
        | Sum.inl s => (hw₀ s).symm | Sum.inr ⟨r, _⟩ => Fin.elim0 r
    · dsimp [oracleCondHistoryKernel]
      rw [Measure.map_map (measurable_of_finite _)
        oracleHistoryZeroMeasurableEquiv.symm.measurable]
      let e₀ : {idx : OracleSampleIdx n 0 // w idx = false} ≃ Fin (n 0) :=
        { toFun := fun u ↦ match u.1 with | Sum.inl s => s | Sum.inr ⟨r, _⟩ => Fin.elim0 r
          invFun := fun s ↦ ⟨Sum.inl s, hw₀ s⟩
          left_inv := fun ⟨x, _⟩ ↦ match x with | Sum.inl _ => rfl | Sum.inr ⟨r, _⟩ => Fin.elim0 r
          right_inv := fun _ ↦ rfl }
      rw [show (fun x (u : {idx : OracleSampleIdx n 0 // w idx = false}) ↦ oracleSamples x u.1) ∘
          oracleHistoryZeroMeasurableEquiv.symm = ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ Fin k)
            e₀.symm) from by
        ext x₀ ⟨x, _⟩; rcases x with s | ⟨r, _⟩; · rfl
        exact Fin.elim0 r]
      exact (measurePreserving_piCongrLeft (fun _ : {idx : OracleSampleIdx n 0 // w idx = false} ↦
        categoricalMeasure p) e₀.symm).map_eq
  | succ t ih =>
    let w_prev : OracleSampleIdx n t → Bool :=
      Sum.elim (fun s ↦ w (Sum.inl s)) (fun idx ↦ w (Sum.inr ⟨idx.1.castSucc, idx.2⟩))
    let w_next : Fin (n (t + 1)) → Bool := fun s ↦ w (Sum.inr ⟨Fin.last t, s⟩)
    obtain ⟨ih_ind, ih_law⟩ := ih (fun i ↦ pHat i.castSucc) w_prev hw₀
    let K_prev := oracleCondHistoryKernel n α t (fun i ↦ pHat i.castSucc) p w_prev
    let K_step := oracleCondStepKernel (n := n) (t := t) (n (t + 1)) (pHat (Fin.last t)) p w_next
    have hK_eq : oracleCondHistoryKernel n α (t + 1) pHat p w =
        (K_prev ⊗ₘ K_step).map oracleHistorySplitMeasurableEquiv.symm := rfl
    constructor
    · rw [hK_eq, ae_map_iff oracleHistorySplitMeasurableEquiv.symm.measurable.aemeasurable
        (MeasurableSet.of_discrete (s := {x | oracleIndicators x = w})),
        Measure.ae_compProd_iff MeasurableSet.of_discrete]
      filter_upwards [ih_ind] with x_prev hx_prev
      dsimp [K_step, oracleCondStepKernel]
      rw [ae_map_iff (measurable_of_finite _).aemeasurable MeasurableSet.of_discrete]
      refine Filter.Eventually.of_forall fun y_next ↦ ?_
      have hpair := oracleHistorySplitMeasurableEquiv.apply_symm_apply (x_prev, w_next, y_next)
      ext (s | ⟨r, s⟩); · exact (hw₀ s).symm
      by_cases hr : r = Fin.last t
      · subst hr
        exact congrFun (congrArg Prod.fst (congrArg Prod.snd hpair)) s
      · obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
        exact (congrFun (congrArg (fun h : OracleSampleHistory n k t ↦ (h r'.succ).1)
          (congrArg Prod.fst hpair)) s).trans (congrFun hx_prev (Sum.inr ⟨r', s⟩))
    · let eSub : {idx : OracleSampleIdx n (t + 1) // w idx = false} ≃
          {idx : OracleSampleIdx n t // w_prev idx = false} ⊕
            {s : Fin (n (t + 1)) // w_next s = false} :=
        { toFun := fun u ↦ match u with
            | ⟨Sum.inl s, hu⟩ => Sum.inl ⟨Sum.inl s, hu⟩
            | ⟨Sum.inr ⟨r, s⟩, hu⟩ => Fin.lastCases
                (motive := fun r ↦ ∀ s : Fin (n (r.1 + 1)), w (Sum.inr ⟨r, s⟩) = false →
                  {idx : OracleSampleIdx n t // w_prev idx = false} ⊕
                    {s : Fin (n (t + 1)) // w_next s = false})
                (fun s hu ↦ Sum.inr ⟨s, hu⟩) (fun r s hu ↦ Sum.inl ⟨Sum.inr ⟨r, s⟩, hu⟩) r s hu
          invFun := Sum.elim (fun u ↦ match u with
              | ⟨Sum.inl s, hu⟩ => ⟨Sum.inl s, hu⟩
              | ⟨Sum.inr ⟨r, s⟩, hu⟩ => ⟨Sum.inr ⟨r.castSucc, s⟩, hu⟩)
            (fun u ↦ ⟨Sum.inr ⟨Fin.last t, u.1⟩, u.2⟩)
          left_inv := by
            rintro ⟨s | ⟨r, s⟩, hu⟩; · rfl
            by_cases hr : r = Fin.last t; · subst hr; simp
            obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr; simp
          right_inv := by rintro (⟨s | ⟨r, s⟩, hu⟩ | ⟨s, hu⟩) <;> simp }
      let eProd : ({idx : OracleSampleIdx n (t + 1) // w idx = false} → Fin k) ≃ᵐ
          ({idx : OracleSampleIdx n t // w_prev idx = false} → Fin k) ×
            ({s : Fin (n (t + 1)) // w_next s = false} → Fin k) :=
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Fin k) eSub).trans
          (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ Fin k))
      have hstep_sub : ∀ x_prev, (K_step x_prev).map
            (fun wy (u : {s : Fin (n (t + 1)) // w_next s = false}) ↦ wy.2 u.1) =
            Measure.pi fun _ : {s : Fin (n (t + 1)) // w_next s = false} ↦
              categoricalMeasure p := fun x_prev ↦ by
        dsimp [K_step, oracleCondStepKernel]
        rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
        have hpi_eq : (Measure.pi fun u : {s : Fin (n (t + 1)) // w_next s = false} ↦
            categoricalMeasure (if w_next u.1 then pHat (Fin.last t) x_prev else p)) =
            Measure.pi fun _ : {s : Fin (n (t + 1)) // w_next s = false} ↦
              categoricalMeasure p := by congr 1; funext u; simp [u.2]
        exact hpi_eq ▸ (measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
          (fun s : Fin (n (t + 1)) ↦ categoricalMeasure (if w_next s then pHat (Fin.last t) x_prev
            else p)) (fun s : Fin (n (t + 1)) ↦ w_next s = false))).map_eq
      let projAll := fun (x : OracleSampleHistory n k (t + 1))
          (u : {idx : OracleSampleIdx n (t + 1) // w idx = false}) ↦ oracleSamples x u.1
      let projPrev := fun (x : OracleSampleHistory n k t)
          (u : {idx : OracleSampleIdx n t // w_prev idx = false}) ↦ oracleSamples x u.1
      let projNext := fun (wy : (Fin (n (t + 1)) → Bool) × (Fin (n (t + 1)) → Fin k))
          (u : {s : Fin (n (t + 1)) // w_next s = false}) ↦ wy.2 u.1
      have hcoord : ∀ x_prev wy, eProd (projAll (oracleHistorySplitMeasurableEquiv.symm
          (x_prev, wy))) = (projPrev x_prev, projNext wy) := fun x_prev wy ↦ by
        rw [← eProd.eq_symm_apply]; funext ⟨idx, hu⟩; rcases idx with s | ⟨r, s⟩
        · exact congrFun (Fin.snoc_castSucc
            (α := fun j : Fin (t + 2) ↦ OracleStageData n k j.1) wy x_prev 0) s
        · by_cases hr : r = Fin.last t
          · subst hr; have he : eSub ⟨Sum.inr ⟨Fin.last t, s⟩, hu⟩ = Sum.inr ⟨s, hu⟩ := by
              dsimp [eSub]; rw [Fin.lastCases_last]
            exact (congrFun (congrArg Prod.snd (Fin.snoc_last (α := fun j : Fin (t + 2) ↦
              OracleStageData n k j.1) wy x_prev)) s).trans (by
                change projNext wy ⟨s, hu⟩ = (MeasurableEquiv.sumPiEquivProdPi fun _ ↦
                  Fin k).symm (projPrev x_prev, projNext wy) (eSub ⟨Sum.inr ⟨Fin.last t, s⟩, hu⟩)
                rw [he]; rfl)
          · obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
            have he : eSub ⟨Sum.inr ⟨r'.castSucc, s⟩, hu⟩ = Sum.inl ⟨Sum.inr ⟨r', s⟩, hu⟩ := by
              dsimp [eSub]; rw [Fin.lastCases_castSucc]
            exact (congrFun (congrArg Prod.snd (Fin.snoc_castSucc (α := fun j : Fin (t + 2) ↦
              OracleStageData n k j.1) wy x_prev r'.succ)) s).trans (by
                change projPrev x_prev ⟨Sum.inr ⟨r', s⟩, hu⟩ = (MeasurableEquiv.sumPiEquivProdPi
                  fun _ ↦ Fin k).symm (projPrev x_prev, projNext wy)
                  (eSub ⟨Sum.inr ⟨r'.castSucc, s⟩, hu⟩)
                rw [he]; rfl)
      have hprod_eq : (oracleCondHistoryKernel n α (t + 1) pHat p w).map (⇑eProd ∘ projAll) =
          (Measure.pi fun _ : {idx : OracleSampleIdx n t // w_prev idx = false} ↦
            categoricalMeasure p).prod (Measure.pi fun _ : {s : Fin (n (t + 1)) //
              w_next s = false} ↦ categoricalMeasure p) := by
        rw [hK_eq, Measure.map_map (measurable_of_finite _)
          oracleHistorySplitMeasurableEquiv.symm.measurable]
        refine Measure.ext_of_singleton fun ⟨z_prev, z_next⟩ ↦ ?_
        rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
          Measure.compProd_apply ((measurable_of_finite _) MeasurableSet.of_discrete),
          lintegral_fintype, ← Set.singleton_prod_singleton, Measure.prod_prod]
        have hpart : ∀ x_prev, K_step x_prev (Prod.mk x_prev ⁻¹'
              (((⇑eProd ∘ projAll) ∘ oracleHistorySplitMeasurableEquiv.symm) ⁻¹'
                {(z_prev, z_next)})) = if projPrev x_prev = z_prev then (Measure.pi fun _ :
                {s : Fin (n (t + 1)) // w_next s = false} ↦ categoricalMeasure p) {z_next}
              else 0 := fun x_prev ↦ by
          by_cases hz : projPrev x_prev = z_prev
          · rw [ite_eq_left hz, show Prod.mk x_prev ⁻¹' (((⇑eProd ∘ projAll) ∘
                oracleHistorySplitMeasurableEquiv.symm) ⁻¹' {(z_prev, z_next)}) =
                projNext ⁻¹' {z_next} from by ext wy; simp [hcoord, hz],
              ← hstep_sub x_prev, Measure.map_apply (measurable_of_finite _)
                MeasurableSet.of_discrete]
          · rw [ite_eq_right hz, show Prod.mk x_prev ⁻¹' (((⇑eProd ∘ projAll) ∘
                oracleHistorySplitMeasurableEquiv.symm) ⁻¹' {(z_prev, z_next)}) = ∅ from by
                ext wy; simp [hcoord, hz], measure_empty]
        rw [Set.singleton_prod_singleton]; simp only [hpart, ite_mul, zero_mul]
        rw [← Finset.sum_filter, ← Finset.mul_sum, mul_comm, ← ih_law,
          Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
        congr 1; rw [show projPrev ⁻¹' {z_prev} = ↑(Finset.univ.filter fun x_prev ↦
          projPrev x_prev = z_prev) from by ext; simp, sum_measure_singleton]
      rw [← Measure.map_map eProd.measurable (measurable_of_finite _)] at hprod_eq
      exact eProd.measurableEmbedding.map_injective (hprod_eq.trans
        ((measurePreserving_sumPiEquivProdPi _).comp (measurePreserving_piCongrLeft
          (fun _ : {idx : OracleSampleIdx n t // w_prev idx = false} ⊕
            {s : Fin (n (t + 1)) // w_next s = false} ↦ categoricalMeasure p) eSub)).map_eq.symm)

private lemma oracleEmpiricalEstimator_cond_loss_le {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ)
    (t : ℕ) (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1)
    (p : StdSimplex ℝ≥0 (Fin k)) (w : OracleSampleIdx n t → Bool)
    (hw₀ : ∀ s : Fin (n 0), w (Sum.inl s) = false) :
    ∫ x, l2SqLoss (oracleEmpiricalEstimator n k t x) p
        ∂(oracleCondHistoryKernel n α t pHat p w) ≤
      if (Finset.univ.filter fun idx : OracleSampleIdx n t ↦ w idx = false).card = 0 then 1
      else 1 / ((Finset.univ.filter fun idx : OracleSampleIdx n t ↦ w idx = false).card : ℝ) := by
  let μ := oracleCondHistoryKernel n α t pHat p w
  let realSet := Finset.univ.filter fun idx : OracleSampleIdx n t ↦ w idx = false
  obtain ⟨hind_ae, hlaw⟩ := oracleCondHistoryKernel_real_law n α t pHat p w hw₀
  by_cases hz : realSet.card = 0
  · rw [ite_eq_left hz]
    have hae_eq : (fun x ↦ l2SqLoss (oracleEmpiricalEstimator n k t x) p) =ᵐ[μ]
        fun _ ↦ l2SqLoss (uniformStdSimplex k) p := hind_ae.mono fun x hx ↦ by
      simp [oracleEmpiricalEstimator, show (Finset.univ.filter fun idx ↦
        oracleIndicators x idx = false).card = 0 by simpa [hx, realSet] using hz]
    rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]
    exact (l2SqLoss_uniformStdSimplex_left_le p).trans (sub_le_self 1 (by positivity))
  · rw [ite_eq_right hz]
    let eCard : {idx : OracleSampleIdx n t // w idx = false} ≃ Fin realSet.card :=
      (Equiv.subtypeEquivRight fun idx ↦ by simp [realSet]).symm.trans realSet.equivFin
    let proj := fun x : OracleSampleHistory n k t ↦ MeasurableEquiv.piCongrLeft (fun _ ↦ Fin k)
      eCard (fun u : {idx : OracleSampleIdx n t // w idx = false} ↦ oracleSamples x u.1)
    have hproj_apply : ∀ x r, proj x r = oracleSamples x (eCard.symm r).1 := fun x r ↦ by
      simp [proj, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hae_est : (fun x ↦ l2SqLoss (oracleEmpiricalEstimator n k t x) p) =ᵐ[μ]
        fun x ↦ l2SqLoss (batchEmpiricalStdSimplex (proj x)) p := by
      filter_upwards [hind_ae] with x hx; congr 1; ext j : 2; refine NNReal.coe_injective ?_
      have hset_eq : (Finset.univ.filter fun idx : OracleSampleIdx n t ↦
          oracleIndicators x idx = false) = realSet := by simp [hx, realSet]
      rw [coe_weights_batchEmpiricalStdSimplex_of_pos (Nat.pos_of_ne_zero hz)]
      dsimp [oracleEmpiricalEstimator]; rw [dite_eq_right (by simpa [hset_eq] using hz)]
      simp only [hset_eq, Finsupp.coe_equivFunOnFinite_symm, NNReal.coe_div, NNReal.coe_natCast]
      congr 1; norm_cast; refine Finset.card_bij
        (fun idx (hidx : idx ∈ realSet.filter fun idx ↦ oracleSamples x idx = j) ↦
          eCard ⟨idx, by simpa [realSet] using (Finset.mem_filter.mp hidx).1⟩)
        (fun idx hidx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hproj_apply] at hidx ⊢
          simpa using hidx.2)
        (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val (eCard.injective h))
        (fun r hr ↦ ⟨(eCard.symm r).1, ⟨Finset.mem_filter.mpr
          ⟨by simpa [realSet] using (eCard.symm r).2,
            by simpa [hproj_apply] using (Finset.mem_filter.mp hr).2⟩, by simp⟩⟩)
    have hproj_law : μ.map proj = Measure.pi fun _ : Fin realSet.card ↦ categoricalMeasure p := by
      change μ.map (⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ Fin k) eCard) ∘
        (fun x (u : {idx : OracleSampleIdx n t // w idx = false}) ↦ oracleSamples x u.1)) = _
      rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hlaw]
      exact (measurePreserving_piCongrLeft
        (fun _ : Fin realSet.card ↦ categoricalMeasure p) eCard).map_eq
    rw [integral_congr_ae hae_est, ← integral_map (f := fun u : Fin realSet.card → Fin k ↦
        l2SqLoss (batchEmpiricalStdSimplex u) p) (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable, hproj_law]
    simp_rw [l2SqLoss_def]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp_rw [integral_sub_sq_batchEmpiricalStdSimplex (Nat.pos_of_ne_zero hz) p, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right
      ((sum_weights_mul_one_sub_le p).trans (sub_le_self 1 (by positivity))) (Nat.cast_nonneg _)

/-- Lemma 5 upper bound: for `[NeZero k]`, `α 0 = 1`, and
`0 < ∑ i ≤ t, n i * α i`, the oracle-assisted minimax $\ell_2^2$ risk is at most
`2 / (∑ i ≤ t, n i * α i)`. -/
theorem oracleMinimaxL2SqRisk_le {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, OracleStageEstimator n k i.1)
    (hsum : 0 < ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) :
    oracleMinimaxL2SqRisk n α t hα pHat ≤ 2 / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) := by
  refine (oracleMinimaxL2SqRisk_le_worstCaseL2SqRisk n α t hα pHat
    (oracleEmpiricalEstimator n k t)).trans ?_
  rw [oracleWorstCaseL2SqRisk_le_iff]; intro p
  have hq : ∀ idx : OracleSampleIdx n t, oracleAlphaFlat n α t idx ∈ Set.Icc (0 : ℝ) 1 := by
    rintro (s | ⟨r, s⟩); · simp [oracleAlphaFlat, hα₀]
    exact hα (r.1 + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt r.2)
  let μ_w := Measure.pi fun idx : OracleSampleIdx n t ↦
    bernoulliMeasure false true ⟨oracleAlphaFlat n α t idx, hq idx⟩
  rw [oracleSelfConsumingMeasure_eq_bind_cond n α t hα₀ hα pHat p hq, Measure.snd,
    integral_map measurable_snd.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    Measure.integral_compProd Integrable.of_finite]
  have hw₀_ae : ∀ᵐ w ∂μ_w, ∀ s : Fin (n 0), w (Sum.inl s) = false := by
    rw [ae_all_iff]; intro s; dsimp [μ_w]
    have hmp := measurePreserving_eval (fun idx : OracleSampleIdx n t ↦
      bernoulliMeasure false true ⟨oracleAlphaFlat n α t idx, hq idx⟩) (Sum.inl s)
    have hae : ∀ᵐ b ∂(bernoulliMeasure false true
        ⟨oracleAlphaFlat n α t (Sum.inl s), hq (Sum.inl s)⟩), b ∈ ({false} : Set Bool) := by
      rw [show (⟨oracleAlphaFlat n α t (Sum.inl s), hq (Sum.inl s)⟩ : unitInterval) = 1 from
        Subtype.ext (by simp [oracleAlphaFlat, hα₀])]; simp
    exact (ae_map_iff (measurable_pi_apply (Sum.inl s)).aemeasurable
      (MeasurableSet.singleton false)).mp (hmp.map_eq ▸ hae)
  have hae_le : (fun w ↦ ∫ x, l2SqLoss (oracleEmpiricalEstimator n k t x) p
      ∂(oracleCondHistoryKernel n α t pHat p w)) ≤ᵐ[μ_w] fun w ↦ 2 * (1 /
        (((Finset.univ.filter fun idx : OracleSampleIdx n t ↦ w idx = false).card : ℝ) + 1)) :=
    hw₀_ae.mono fun w hw₀ ↦ (oracleEmpiricalEstimator_cond_loss_le n α t pHat p w hw₀).trans
      ((min_one_inv_nat_le_two_div_succ _).trans_eq (by ring))
  exact ((integral_mono_ae Integrable.of_finite Integrable.of_finite hae_le).trans_eq
    (integral_const_mul _ _)).trans ((mul_le_mul_of_nonneg_left
      (integral_inv_one_add_card_filter_le_inv_sum hq (by rwa [sum_oracleAlphaFlat]))
      (by norm_num)).trans_eq (by rw [sum_oracleAlphaFlat]; ring))

/-! ### 4. Data-Replacement Batch Law and Corollary 4 -/

private lemma measurable_stdSimplex_weight {k : ℕ} (j : Fin k) :
    Measurable fun p : StdSimplex ℝ≥0 (Fin k) ↦ (p.weights j : ℝ) :=
  (NNReal.continuous_coe.comp ((continuous_pi_iff.mp
    (StdSimplex.continuous_iff_toFun_comp_weights_nnreal.mp continuous_id)) j)).measurable

private lemma measurable_categorical_mixStdSimplex {k : ℕ}
    (p : StdSimplex ℝ≥0 (Fin k)) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Measurable fun pHat : StdSimplex ℝ≥0 (Fin k) ↦
      categoricalMeasure (mixStdSimplex p pHat α hα) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  let fs := (Set.toFinite s).toFinset
  have h_eq : (fun pHat : StdSimplex ℝ≥0 (Fin k) ↦
      categoricalMeasure (mixStdSimplex p pHat α hα) s) =
      fun pHat ↦ ∑ j ∈ fs, (((mixStdSimplex p pHat α hα).weights j : ℝ≥0) : ℝ≥0∞) := by
    ext pHat; conv_lhs => rw [show s = ⋃ j ∈ fs, ({j} : Set (Fin k)) from by ext j; simp [fs]]
    rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    exact Finset.sum_congr rfl fun j _ ↦ categoricalMeasure_singleton _ _
  rw [h_eq]; exact Finset.measurable_sum _ fun j _ ↦ (ENNReal.continuous_coe.comp
    ((continuous_pi_iff.mp (StdSimplex.continuous_iff_toFun_comp_weights_nnreal.mp
      (continuous_mixStdSimplex_right p α hα))) j)).measurable

private lemma integrable_l2SqLoss_left {k : ℕ} (μ : Measure (StdSimplex ℝ≥0 (Fin k)))
    [IsFiniteMeasure μ] (p : StdSimplex ℝ≥0 (Fin k)) :
    Integrable (fun pHat : StdSimplex ℝ≥0 (Fin k) ↦ l2SqLoss pHat p) μ :=
  Integrable.of_bound (by simp_rw [l2SqLoss_def]; exact (Finset.measurable_sum _ fun j _ ↦
    ((measurable_stdSimplex_weight j).sub measurable_const).pow_const 2).aestronglyMeasurable) 2
    (Filter.Eventually.of_forall fun pHat ↦ by
      rw [Real.norm_of_nonneg (l2SqLoss_nonneg pHat p)]; exact l2SqLoss_le_two pHat p)

/-- Markov kernel mapping a prior simplex estimate $\hat{P}$ to the $n_1$-fold product categorical
measure $\tilde{P}(p, \hat{P}, \alpha)^{n_1}$. -/
@[expose] noncomputable def replacementMixKernel {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (p : StdSimplex ℝ≥0 (Fin k)) : Kernel (StdSimplex ℝ≥0 (Fin k)) (Fin n₁ → Fin k) where
  toFun pHat := Measure.pi fun _ : Fin n₁ ↦ categoricalMeasure (mixStdSimplex p pHat α hα)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    let fs := (Set.toFinite s).toFinset
    have h_eq : (fun pHat : StdSimplex ℝ≥0 (Fin k) ↦ (Measure.pi fun _ : Fin n₁ ↦
          categoricalMeasure (mixStdSimplex p pHat α hα)) s) = fun pHat ↦ ∑ x ∈ fs, ∏ i : Fin n₁,
          (((mixStdSimplex p pHat α hα).weights (x i) : ℝ≥0) : ℝ≥0∞) := by
      ext pHat
      conv_lhs => rw [show s = ⋃ x ∈ fs, ({x} : Set (Fin n₁ → Fin k)) from by ext x; simp [fs]]
      rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ MeasurableSet.of_discrete)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Measure.pi_singleton]
      exact Finset.prod_congr rfl fun i _ ↦ categoricalMeasure_singleton _ _
    rw [h_eq]; exact Finset.measurable_sum _ fun x _ ↦ Finset.measurable_prod _ fun i _ ↦
      (ENNReal.continuous_coe.comp ((continuous_pi_iff.mp
        (StdSimplex.continuous_iff_toFun_comp_weights_nnreal.mp
          (continuous_mixStdSimplex_right p α hα))) (x i))).measurable

@[simp, grind =]
theorem replacementMixKernel_apply {k : ℕ} (n₁ : ℕ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (p pHat : StdSimplex ℝ≥0 (Fin k)) : replacementMixKernel n₁ α hα p pHat =
      Measure.pi fun _ : Fin n₁ ↦ categoricalMeasure (mixStdSimplex p pHat α hα) := rfl

instance instIsMarkovKernelReplacementMixKernel {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (p : StdSimplex ℝ≥0 (Fin k)) :
    IsMarkovKernel (replacementMixKernel n₁ α hα p) where
  isProbabilityMeasure pHat := by rw [replacementMixKernel_apply]; infer_instance

/-- Marginal law of a data-replacement batch $X_1^{n_1} \sim \tilde{P}(p, \hat{P}, \alpha)^{n_1}$
where $\hat{P} \sim \mathbf{Q}_p$. -/
@[expose] noncomputable def replacementBatchMeasure {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    (p : StdSimplex ℝ≥0 (Fin k)) : Measure (Fin n₁ → Fin k) :=
  ((Q p) ⊗ₘ replacementMixKernel n₁ α hα p).snd

theorem replacementBatchMeasure_def {k : ℕ} (n₁ : ℕ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    (p : StdSimplex ℝ≥0 (Fin k)) :
    replacementBatchMeasure n₁ α hα Q p = ((Q p) ⊗ₘ replacementMixKernel n₁ α hα p).snd := rfl

instance instIsProbabilityMeasureReplacementBatchMeasure {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] (p : StdSimplex ℝ≥0 (Fin k)) :
    IsProbabilityMeasure (replacementBatchMeasure n₁ α hα Q p) := by
  rw [replacementBatchMeasure_def]; infer_instance

/-- Data-replacement deviation error term
$h(\epsilon) := n_1 \alpha \sup_{p \in \Delta_k} \max_{j \in \mathrm{Fin}\,k}
\mathbf{Q}_p\{\hat{P}[j] < p[j] - \epsilon\}$ (line 241). -/
@[expose] noncomputable def replacementErrorTerm {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k))) (ε : ℝ) : ℝ :=
  (n₁ : ℝ) * α * ⨆ p : StdSimplex ℝ≥0 (Fin k),
    ⨆ j : Fin k, (Q p).real {pHat | (pHat.weights j : ℝ) < (p.weights j : ℝ) - ε}

theorem replacementErrorTerm_def {k : ℕ} (n₁ : ℕ) (α : ℝ) (Q : StdSimplex ℝ≥0 (Fin k) →
      Measure (StdSimplex ℝ≥0 (Fin k))) (ε : ℝ) : replacementErrorTerm n₁ α Q ε =
      (n₁ : ℝ) * α * ⨆ p : StdSimplex ℝ≥0 (Fin k),
        ⨆ j : Fin k, (Q p).real {pHat | (pHat.weights j : ℝ) < (p.weights j : ℝ) - ε} := rfl

private lemma bddAbove_inner_replacementErrorTerm {k : ℕ} (μ : Measure (StdSimplex ℝ≥0 (Fin k)))
    [IsProbabilityMeasure μ] (p : StdSimplex ℝ≥0 (Fin k)) (ε : ℝ) : BddAbove (Set.range fun
      j : Fin k ↦ μ.real {pHat | (pHat.weights j : ℝ) < (p.weights j : ℝ) - ε}) :=
  ⟨1, by rintro _ ⟨j, rfl⟩; exact measureReal_le_one⟩

private lemma bddAbove_outer_replacementErrorTerm {k : ℕ} [NeZero k]
    (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] (ε : ℝ) : BddAbove (Set.range fun
      p : StdSimplex ℝ≥0 (Fin k) ↦ ⨆ j : Fin k,
        (Q p).real {pHat | (pHat.weights j : ℝ) < (p.weights j : ℝ) - ε}) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact ciSup_le fun _ ↦ measureReal_le_one⟩

/-- Nonnegativity of `replacementErrorTerm` for `0 ≤ α`. -/
theorem replacementErrorTerm_nonneg {k : ℕ} [NeZero k] (n₁ : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] (ε : ℝ) : 0 ≤ replacementErrorTerm n₁ α Q ε := by
  rw [replacementErrorTerm_def]; refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hα) ?_
  have hp₀ := uniformStdSimplex k
  exact measureReal_nonneg.trans ((le_ciSup (bddAbove_inner_replacementErrorTerm (Q hp₀) hp₀ ε)
    ⟨0, NeZero.pos k⟩).trans (le_ciSup (bddAbove_outer_replacementErrorTerm Q ε) hp₀))

/-- Worst-case expected loss in the data-replacement model. -/
@[expose] noncomputable def replacementWorstCaseRisk {k : ℕ}
    (loss : StdSimplex ℝ≥0 (Fin k) → StdSimplex ℝ≥0 (Fin k) → ℝ)
    (n₁ : ℕ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) →
      Measure (StdSimplex ℝ≥0 (Fin k))) (est : (Fin n₁ → Fin k) → StdSimplex ℝ≥0 (Fin k)) : ℝ :=
  ⨆ p : StdSimplex ℝ≥0 (Fin k), ∫ x, loss (est x) p ∂replacementBatchMeasure n₁ α hα Q p

/-- Minimax risk $r^{\ell}_{k, \{\alpha, n_1\}}$ in the data-replacement model. -/
@[expose] noncomputable def replacementMinimaxRisk {k : ℕ}
    (loss : StdSimplex ℝ≥0 (Fin k) → StdSimplex ℝ≥0 (Fin k) → ℝ)
    (n₁ : ℕ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) →
      Measure (StdSimplex ℝ≥0 (Fin k))) : ℝ :=
  ⨅ est : (Fin n₁ → Fin k) → StdSimplex ℝ≥0 (Fin k), replacementWorstCaseRisk loss n₁ α hα Q est

/-- Worst-case expected $\ell_2^2$ risk in the data-replacement model. -/
@[expose] noncomputable def replacementWorstCaseL2SqRisk {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    (est : (Fin n₁ → Fin k) → StdSimplex ℝ≥0 (Fin k)) : ℝ :=
  replacementWorstCaseRisk l2SqLoss n₁ α hα Q est
/-- Worst-case expected $\ell_1$ risk in the data-replacement model. -/
@[expose] noncomputable def replacementWorstCaseL1Risk {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    (est : (Fin n₁ → Fin k) → StdSimplex ℝ≥0 (Fin k)) : ℝ :=
  replacementWorstCaseRisk l1Loss n₁ α hα Q est
/-- Minimax $\ell_2^2$ risk $r^{\ell_2^2}_{k, \{\alpha, n_1\}}$ in the data-replacement model. -/
@[expose] noncomputable def replacementMinimaxL2SqRisk {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) →
      Measure (StdSimplex ℝ≥0 (Fin k))) : ℝ := replacementMinimaxRisk l2SqLoss n₁ α hα Q
/-- Minimax $\ell_1$ risk $r^{\ell_1}_{k, \{\alpha, n_1\}}$ in the data-replacement model. -/
@[expose] noncomputable def replacementMinimaxL1Risk {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k))) : ℝ :=
  replacementMinimaxRisk l1Loss n₁ α hα Q

private lemma bddAbove_range_replacement_integral_l2SqLoss {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] (est : (Fin n₁ → Fin k) → StdSimplex ℝ≥0 (Fin k)) :
    BddAbove (Set.range fun p : StdSimplex ℝ≥0 (Fin k) ↦
      ∫ x, l2SqLoss (est x) p ∂replacementBatchMeasure n₁ α hα Q p) :=
  ⟨2, by rintro _ ⟨p, rfl⟩; exact ((integral_mono Integrable.of_finite Integrable.of_finite fun x ↦
    l2SqLoss_le_two (est x) p).trans_eq (by rw [integral_const, probReal_univ, one_smul]))⟩

theorem replacementWorstCaseL2SqRisk_le_iff {k : ℕ} [NeZero k] (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] (est : (Fin n₁ → Fin k) → StdSimplex ℝ≥0 (Fin k))
    {B : ℝ} : replacementWorstCaseL2SqRisk n₁ α hα Q est ≤ B ↔ ∀ p : StdSimplex ℝ≥0 (Fin k),
      ∫ x, l2SqLoss (est x) p ∂replacementBatchMeasure n₁ α hα Q p ≤ B :=
  ciSup_le_iff (bddAbove_range_replacement_integral_l2SqLoss n₁ α hα Q est)

theorem replacementMinimaxL2SqRisk_le_worstCaseL2SqRisk {k : ℕ} [NeZero k] (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] (est : (Fin n₁ → Fin k) → StdSimplex ℝ≥0 (Fin k)) :
    replacementMinimaxL2SqRisk n₁ α hα Q ≤ replacementWorstCaseL2SqRisk n₁ α hα Q est :=
  ciInf_le ⟨0, by rintro _ ⟨e, rfl⟩; exact (integral_nonneg fun x ↦ l2SqLoss_nonneg (e x)
    (uniformStdSimplex k)).trans (le_ciSup (bddAbove_range_replacement_integral_l2SqLoss n₁ α hα
      Q e) (uniformStdSimplex k))⟩ est

private lemma lintegral_klDiv_replacementMixKernel {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    (p q : StdSimplex ℝ≥0 (Fin k)) : ∫⁻ pHat, klDiv
        (replacementMixKernel n₁ α hα p pHat) (replacementMixKernel n₁ α hα q pHat) ∂(Q p) =
      (n₁ : ℝ≥0∞) * ∫⁻ pHat, klDiv (categoricalMeasure (mixStdSimplex p pHat α hα))
          (categoricalMeasure (mixStdSimplex q pHat α hα)) ∂(Q p) := by
  simp only [replacementMixKernel_apply, klDiv_pi_categoricalMeasure]
  let κp : Kernel (StdSimplex ℝ≥0 (Fin k)) (Fin k) :=
    ⟨_, measurable_categorical_mixStdSimplex p α hα⟩
  let κq : Kernel (StdSimplex ℝ≥0 (Fin k)) (Fin k) :=
    ⟨_, measurable_categorical_mixStdSimplex q α hα⟩
  have _ : IsMarkovKernel κp := ⟨fun _ ↦ by dsimp [κp]; infer_instance⟩
  have _ : IsMarkovKernel κq := ⟨fun _ ↦ by dsimp [κq]; infer_instance⟩
  exact lintegral_const_mul _ (ProbabilityTheory.Kernel.measurable_klDiv κp κq)

/-- Full data-processing / chain-rule KL upper bound for `replacementBatchMeasure` with distinct
priors `Q p` and `Q q`. -/
theorem klDiv_replacementBatchMeasure_le {k : ℕ} (n₁ : ℕ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] (p q : StdSimplex ℝ≥0 (Fin k)) : klDiv
        (replacementBatchMeasure n₁ α hα Q p) (replacementBatchMeasure n₁ α hα Q q) ≤
      klDiv (Q p) (Q q) + (n₁ : ℝ≥0∞) * ∫⁻ pHat, klDiv
            (categoricalMeasure (mixStdSimplex p pHat α hα))
            (categoricalMeasure (mixStdSimplex q pHat α hα)) ∂(Q p) := by
  rw [replacementBatchMeasure_def, replacementBatchMeasure_def]
  exact (klDiv_map_le _ _ measurable_snd).trans_eq (by
    rw [TauCeti.klDiv_compProd_eq_add_lintegral, lintegral_klDiv_replacementMixKernel])

/-- Same-prior KL convexity bound for data replacement (Appendix A, line 502). -/
theorem klDiv_replacementBatchMeasure_same_prior_le {k : ℕ} (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] (p q : StdSimplex ℝ≥0 (Fin k)) : klDiv
        (((Q p) ⊗ₘ replacementMixKernel n₁ α hα p).snd)
        (((Q p) ⊗ₘ replacementMixKernel n₁ α hα q).snd) ≤ (n₁ : ℝ≥0∞) * ∫⁻ pHat, klDiv
          (categoricalMeasure (mixStdSimplex p pHat α hα))
          (categoricalMeasure (mixStdSimplex q pHat α hα)) ∂(Q p) :=
  (klDiv_replacementBatchMeasure_le n₁ α hα (fun _ ↦ Q p) p q).trans_eq
    (by rw [klDiv_self, zero_add])

private lemma lintegral_klDiv_mix_assouad_le {k : ℕ} (hk : 2 ≤ k) (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) (j : Fin (k / 2)) (v : AssouadVertex k) (hv : v j = true) :
    let hδ_icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
    let pv := @assouadStdSimplex k ⟨by omega⟩ δ hδ_icc v
    let pw := @assouadStdSimplex k ⟨by omega⟩ δ hδ_icc (assouadFlip v j)
    (n₁ : ℝ≥0∞) * ∫⁻ pHat, klDiv (categoricalMeasure (mixStdSimplex pv pHat α hα))
          (categoricalMeasure (mixStdSimplex pw pHat α hα)) ∂(Q pv) ≤
      ENNReal.ofReal (8 * δ ^ 2 * ((n₁ : ℝ) * α ^ 2 +
        replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ)))) / ((k : ℝ) * (9 / 16 - δ ^ 2))) := by
  intro hδ_icc pv pw; have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hδ_ico : δ ∈ Set.Ico (0 : ℝ) 1 := ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩
  rcases eq_or_lt_of_le hα.1 with hzero | hα_pos
  · have hconst : ∀ pHat, mixStdSimplex pv pHat α hα = mixStdSimplex pw pHat α hα := fun pHat ↦ by
      ext j' : 2; exact NNReal.coe_injective (by simp [← hzero])
    simp_rw [hconst, klDiv_self, lintegral_zero, mul_zero]; simp
  · let f_enn := fun pHat : StdSimplex ℝ≥0 (Fin k) ↦ klDiv
        (categoricalMeasure (mixStdSimplex pv pHat α hα))
        (categoricalMeasure (mixStdSimplex pw pHat α hα))
    have hpos_mix : ∀ pHat (j' : Fin k), 0 < ((mixStdSimplex pw pHat α hα).weights j' : ℝ) :=
      fun pHat j' ↦ by
        rw [coe_weights_mixStdSimplex]
        linarith [mul_pos hα_pos (coe_weights_assouadStdSimplex_pos hδ_ico (assouadFlip v j) j'),
          mul_nonneg (sub_nonneg.mpr hα.2) (NNReal.coe_nonneg (pHat.weights j'))]
    let j₁ : Fin k := ⟨j.1, by omega⟩; let j₂ : Fin k := ⟨j.1 + k / 2, by omega⟩
    have hj₁₂ : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
    let g₁ := fun pHat : StdSimplex ℝ≥0 (Fin k) ↦
      1 / ((α * (1 - δ) / (k : ℝ)) + (1 - α) * (pHat.weights j₁ : ℝ))
    let g₂ := fun pHat : StdSimplex ℝ≥0 (Fin k) ↦
      1 / ((α * (1 + δ) / (k : ℝ)) + (1 - α) * (pHat.weights j₂ : ℝ))
    have hpoint : ∀ pHat, (f_enn pHat).toReal ≤
        (4 * (α * δ) ^ 2 / (k : ℝ) ^ 2) * (g₁ pHat + g₂ pHat) := fun pHat ↦ by
      have hchi := toReal_klDiv_categoricalMeasure_le_sum_sq_div
        (mixStdSimplex pv pHat α hα) (mixStdSimplex pw pHat α hα) (hpos_mix pHat)
      have hdiff : ∀ j' : Fin k, ((mixStdSimplex pv pHat α hα).weights j' : ℝ) -
            ((mixStdSimplex pw pHat α hα).weights j' : ℝ) =
            α * ((pv.weights j' : ℝ) - (pw.weights j' : ℝ)) := fun j' ↦ by
        simp only [coe_weights_mixStdSimplex]; ring
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
        ← Finset.add_sum_erase (Finset.univ.erase j₁) _
          (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩), Finset.sum_eq_zero fun x hx ↦ by
          rw [hdiff x, coe_weights_assouadStdSimplex_sub_flip δ hδ_icc v j hv x,
            ite_eq_right fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h),
            ite_eq_right fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)]; simp, add_zero] at hchi
      have hterm1 : (((mixStdSimplex pv pHat α hα).weights j₁ : ℝ) -
            ((mixStdSimplex pw pHat α hα).weights j₁ : ℝ)) ^ 2 /
            ((mixStdSimplex pw pHat α hα).weights j₁ : ℝ) =
            (4 * (α * δ) ^ 2 / (k : ℝ) ^ 2) * g₁ pHat := by
        rw [hdiff j₁, coe_weights_assouadStdSimplex_sub_flip δ hδ_icc v j hv j₁, ite_eq_left rfl,
          coe_weights_mixStdSimplex, coe_weights_assouadStdSimplex_first, assouadFlip_same, hv]
        simp only [Bool.not_true, assouadSign_false, neg_one_mul, g₁]; ring
      have hterm2 : (((mixStdSimplex pv pHat α hα).weights j₂ : ℝ) -
            ((mixStdSimplex pw pHat α hα).weights j₂ : ℝ)) ^ 2 /
            ((mixStdSimplex pw pHat α hα).weights j₂ : ℝ) =
            (4 * (α * δ) ^ 2 / (k : ℝ) ^ 2) * g₂ pHat := by
        rw [hdiff j₂, coe_weights_assouadStdSimplex_sub_flip δ hδ_icc v j hv j₂,
          ite_eq_right (by dsimp [j₂]; omega), ite_eq_left rfl, coe_weights_mixStdSimplex,
          coe_weights_assouadStdSimplex_second, assouadFlip_same, hv]
        simp only [Bool.not_true, assouadSign_false, neg_one_mul, sub_neg_eq_add, g₂]; ring
      rw [hterm1, hterm2, ← mul_add] at hchi; exact hchi
    have ha₁ : 0 < α * (1 - δ) / (k : ℝ) := div_pos (mul_pos hα_pos (sub_pos.mpr hδ_ico.2)) hk_pos
    have ha₂ : 0 < α * (1 + δ) / (k : ℝ) := div_pos (mul_pos hα_pos (by linarith [hδ.1])) hk_pos
    have hb_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hg₁_int := integrable_inv_add_mul_of_ae_nonneg (Q := Q pv) (measurable_stdSimplex_weight
      j₁).aemeasurable (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) ha₁ hb_nonneg
    have hg₂_int := integrable_inv_add_mul_of_ae_nonneg (Q := Q pv) (measurable_stdSimplex_weight
      j₂).aemeasurable (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) ha₂ hb_nonneg
    let κpv : Kernel (StdSimplex ℝ≥0 (Fin k)) (Fin k) :=
      ⟨_, measurable_categorical_mixStdSimplex pv α hα⟩
    let κpw : Kernel (StdSimplex ℝ≥0 (Fin k)) (Fin k) :=
      ⟨_, measurable_categorical_mixStdSimplex pw α hα⟩
    have _ : IsMarkovKernel κpv := ⟨fun _ ↦ by dsimp [κpv]; infer_instance⟩
    have _ : IsMarkovKernel κpw := ⟨fun _ ↦ by dsimp [κpw]; infer_instance⟩
    have hf_int : Integrable (fun pHat ↦ (f_enn pHat).toReal) (Q pv) :=
      ((hg₁_int.add hg₂_int).const_mul (4 * (α * δ) ^ 2 / (k : ℝ) ^ 2)).mono'
        (ProbabilityTheory.Kernel.measurable_klDiv κpv κpw).ennreal_toReal.aestronglyMeasurable
        (Filter.Eventually.of_forall fun pHat ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hpoint pHat)
    have h_ofReal := ofReal_integral_eq_lintegral_ofReal (μ := Q pv)
      hf_int (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have h_fn : (fun pHat ↦ ENNReal.ofReal ((f_enn pHat).toReal)) = f_enn := funext fun pHat ↦
      ENNReal.ofReal_toReal (klDiv_categoricalMeasure_ne_top_of_pos _ _ (hpos_mix pHat))
    rw [h_fn] at h_ofReal
    have hpvj₁ : (pv.weights j₁ : ℝ) - 1 / (4 * (k : ℝ)) = (3 / 4 + δ) / (k : ℝ) := by
      rw [coe_weights_assouadStdSimplex_first, hv, assouadSign_true, one_mul]; ring
    have hpvj₂ : (pv.weights j₂ : ℝ) - 1 / (4 * (k : ℝ)) = (3 / 4 - δ) / (k : ℝ) := by
      rw [coe_weights_assouadStdSimplex_second, hv, assouadSign_true, one_mul]; ring
    have hgb₁ := integral_inv_add_mul_le (Q := Q pv) (measurable_stdSimplex_weight j₁).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) ha₁ hb_nonneg
      (div_nonneg (add_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) hδ.1) hk_pos.le)
    have hgb₂ := integral_inv_add_mul_le (Q := Q pv) (measurable_stdSimplex_weight j₂).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) ha₂ hb_nonneg
      (div_nonneg (sub_nonneg.mpr (hδ.2.trans (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4))) hk_pos.le)
    let supErr := ⨆ p : StdSimplex ℝ≥0 (Fin k), ⨆ j' : Fin k,
      (Q p).real {pHat | (pHat.weights j' : ℝ) < (p.weights j' : ℝ) - 1 / (4 * (k : ℝ))}
    have hprob₁ : (Q pv).real {pHat | (pHat.weights j₁ : ℝ) < (3 / 4 + δ) / (k : ℝ)} ≤ supErr :=
      hpvj₁ ▸ (le_ciSup (bddAbove_inner_replacementErrorTerm (Q pv) pv _) j₁).trans
        (le_ciSup (bddAbove_outer_replacementErrorTerm Q _) pv)
    have hprob₂ : (Q pv).real {pHat | (pHat.weights j₂ : ℝ) < (3 / 4 - δ) / (k : ℝ)} ≤ supErr :=
      hpvj₂ ▸ (le_ciSup (bddAbove_inner_replacementErrorTerm (Q pv) pv _) j₂).trans
        (le_ciSup (bddAbove_outer_replacementErrorTerm Q _) pv)
    have hsum_scaled : (∫ pHat, g₁ pHat ∂(Q pv)) + (∫ pHat, g₂ pHat ∂(Q pv)) ≤
        (k : ℝ) * ((2 * supErr / α + 2) / (9 / 16 - δ ^ 2)) := by
      have hg₁_s : ∫ pHat, g₁ pHat ∂(Q pv) ≤
          (k : ℝ) * ((supErr / α) * (1 / (1 - δ)) + 1 / (α * (1 - δ) + (1 - α) * (3 / 4 + δ))) :=
        (hgb₁.trans (add_le_add (div_le_div_of_nonneg_right hprob₁ ha₁.le) le_rfl)).trans_eq
          (by field_simp [hk_pos.ne', hα_pos.ne', (sub_pos.mpr hδ_ico.2).ne'])
      have hg₂_s : ∫ pHat, g₂ pHat ∂(Q pv) ≤
          (k : ℝ) * ((supErr / α) * (1 / (1 + δ)) + 1 / (α * (1 + δ) + (1 - α) * (3 / 4 - δ))) :=
        (hgb₂.trans (add_le_add (div_le_div_of_nonneg_right hprob₂ ha₂.le) le_rfl)).trans_eq
          (by field_simp [hk_pos.ne', hα_pos.ne', (by linarith [hδ.1] : (1 + δ : ℝ) ≠ 0)])
      have hcomb : (supErr / α) * (1 / (1 - δ) + 1 / (1 + δ)) + (1 / (α * (1 - δ) + (1 - α) *
              (3 / 4 + δ)) + 1 / (α * (1 + δ) + (1 - α) * (3 / 4 - δ))) ≤
          (2 * supErr / α + 2) / (9 / 16 - δ ^ 2) :=
        (add_le_add (mul_le_mul_of_nonneg_left (inv_one_sub_add_inv_one_add_le hδ)
          (div_nonneg (measureReal_nonneg.trans hprob₁) hα_pos.le))
          (inv_mix_sub_add_inv_mix_add_le hα hδ)).trans_eq (by ring)
      exact (add_le_add hg₁_s hg₂_s).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hcomb hk_pos.le))
    have hint_real : ∫ pHat, (f_enn pHat).toReal ∂(Q pv) ≤
        8 * δ ^ 2 * (α ^ 2 + α * supErr) / ((k : ℝ) * (9 / 16 - δ ^ 2)) := by
      have hmono := integral_mono hf_int ((hg₁_int.add hg₂_int).const_mul
        (4 * (α * δ) ^ 2 / (k : ℝ) ^ 2)) hpoint
      rw [integral_const_mul] at hmono; dsimp only [Pi.add_apply] at hmono
      rw [integral_add hg₁_int hg₂_int] at hmono
      refine hmono.trans ((mul_le_mul_of_nonneg_left hsum_scaled (by positivity)).trans_eq ?_)
      field_simp [hk_pos.ne', hα_pos.ne']; ring
    rw [← h_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n₁)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hint_real
      (Nat.cast_nonneg n₁)).trans_eq ?_)
    rw [replacementErrorTerm_def]; dsimp [supErr]; ring

/-- Assouad-flip KL perturbation condition on a prior distribution family `Q` with effective
sample size `B₀`. -/
abbrev ReplacementPriorAssouadKL {k : ℕ} (hk : 2 ≤ k) (Q : StdSimplex ℝ≥0 (Fin k) →
      Measure (StdSimplex ℝ≥0 (Fin k))) (B₀ B : ℝ) (hB : (k : ℝ) / 4 ≤ B) : Prop :=
  let δ := Real.sqrt ((k : ℝ) / (64 * B))
  have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨(assouadDelta_mem_Icc_quarter hk hB).1,
    (assouadDelta_mem_Icc_quarter hk hB).2.trans (by norm_num)⟩
  ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true →
    klDiv (Q (@assouadStdSimplex k ⟨by omega⟩ δ hδ v))
      (Q (@assouadStdSimplex k ⟨by omega⟩ δ hδ (assouadFlip v j))) ≤
      ENNReal.ofReal (8 * δ ^ 2 * B₀ / ((k : ℝ) * (9 / 16 - δ ^ 2)))

private lemma klDiv_replacementBatchMeasure_assouad_of_prior {k : ℕ} (hk : 2 ≤ k) (n₁ : ℕ)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) →
      Measure (StdSimplex ℝ≥0 (Fin k))) [∀ p, IsProbabilityMeasure (Q p)] {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hthresh : (k : ℝ) / 4 ≤ B₀ + (n₁ : ℝ) * α ^ 2 +
      replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ)))) (hQ_kl : ReplacementPriorAssouadKL hk Q B₀
      (B₀ + (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ)))) hthresh) :
    let B := B₀ + (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ)))
    let δ := Real.sqrt ((k : ℝ) / (64 * B))
    have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨(assouadDelta_mem_Icc_quarter hk hthresh).1,
      (assouadDelta_mem_Icc_quarter hk hthresh).2.trans (by norm_num)⟩
    ∀ (j : Fin (k / 2)) (v : AssouadVertex k), v j = true → klDiv
          (replacementBatchMeasure n₁ α hα Q (@assouadStdSimplex k ⟨by omega⟩ δ hδ v))
          (replacementBatchMeasure n₁ α hα Q
            (@assouadStdSimplex k ⟨by omega⟩ δ hδ (assouadFlip v j))) ≤
        ENNReal.ofReal (8 * δ ^ 2 * B / ((k : ℝ) * (9 / 16 - δ ^ 2))) := by
  intro B δ hδ j v hv; have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hδq := assouadDelta_mem_Icc_quarter hk hthresh
  have hden_pos : 0 < (k : ℝ) * (9 / 16 - δ ^ 2) := by
    have : δ ^ 2 ≤ 1 / 16 := by nlinarith [hδq.1, hδq.2]
    nlinarith [hk_pos]
  refine (klDiv_replacementBatchMeasure_le n₁ α hα Q _ _).trans ((add_le_add (hQ_kl j v hv)
    (lintegral_klDiv_mix_assouad_le hk n₁ α hα Q hδq j v hv)).trans ?_)
  have ht2 : 0 ≤ 8 * δ ^ 2 * ((n₁ : ℝ) * α ^ 2 +
      replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ)))) / ((k : ℝ) * (9 / 16 - δ ^ 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg α)) (replacementErrorTerm_nonneg n₁ hα.1 Q _)))
      hden_pos.le
  rw [← ENNReal.ofReal_add (by positivity) ht2]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp [B, δ]; ring))

/-- Corollary 4 for $\ell_2^2$ minimax risk when `Q`
satisfies `ReplacementPriorAssouadKL` with effective sample size `B₀ ≥ 0`. -/
theorem replacementMinimaxL2SqRisk_ge {k : ℕ} (hk : 2 ≤ k) (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hthresh : (k : ℝ) / 4 ≤
      B₀ + (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ))))
    (hQ_kl : ReplacementPriorAssouadKL hk Q B₀
      (B₀ + (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ)))) hthresh) :
    (1 / 512 : ℝ) / (B₀ + (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ)))) ≤
      replacementMinimaxL2SqRisk n₁ α hα Q :=
  let : NeZero k := ⟨by omega⟩
  le_ciInf fun est ↦ iSup_integral_l2SqLoss_ge_of_klDiv_le hk (replacementBatchMeasure n₁ α hα Q)
    hthresh (klDiv_replacementBatchMeasure_assouad_of_prior hk n₁ α hα Q hB₀ hthresh hQ_kl)
    (measurable_of_finite est)

/-- Corollary 4 for $\ell_1$ minimax risk when `Q`
satisfies `ReplacementPriorAssouadKL` with effective sample size `B₀ ≥ 0`. -/
theorem replacementMinimaxL1Risk_ge {k : ℕ} (hk : 2 ≤ k) (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hthresh : (k : ℝ) / 4 ≤
      B₀ + (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ))))
    (hQ_kl : ReplacementPriorAssouadKL hk Q B₀
      (B₀ + (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ)))) hthresh) :
    Real.sqrt (((k : ℝ) / 4096) /
        (B₀ + (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ))))) ≤
      replacementMinimaxL1Risk n₁ α hα Q :=
  let : NeZero k := ⟨by omega⟩
  le_ciInf fun est ↦ iSup_integral_l1Loss_ge_of_klDiv_le hk (replacementBatchMeasure n₁ α hα Q)
    hthresh (klDiv_replacementBatchMeasure_assouad_of_prior hk n₁ α hα Q hB₀ hthresh hQ_kl)
    (measurable_of_finite est)

/-- Specialization of Corollary 4 to a $p$-independent prior distribution `Q₀` (`B₀ = 0`). -/
theorem replacementMinimaxL2SqRisk_ge_of_const {k : ℕ} (hk : 2 ≤ k) (n₁ : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q₀ : Measure (StdSimplex ℝ≥0 (Fin k)))
    [IsProbabilityMeasure Q₀] (hthresh : (k : ℝ) / 4 ≤
      (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α (fun _ ↦ Q₀) (1 / (4 * (k : ℝ)))) :
    (1 / 512 : ℝ) /
        ((n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α (fun _ ↦ Q₀) (1 / (4 * (k : ℝ)))) ≤
      replacementMinimaxL2SqRisk n₁ α hα (fun _ ↦ Q₀) := by
  simpa using replacementMinimaxL2SqRisk_ge hk n₁ α hα (fun _ ↦ Q₀) (B₀ := 0) le_rfl
    (by simpa using hthresh) (fun _ _ _ ↦ by simp)

/-- Counterexample showing Corollary 4 requires bounding
$D_{\mathrm{KL}}(\mathbf{Q}_{p_v} \| \mathbf{Q}_{p_{v-2e_j}})$: `Q p = Measure.dirac p` with
`k = 2`, `n₁ = 1024`, `α = 1 / 32` gives `replacementMinimaxL2SqRisk ≤ 1 / 2048 < 1 / 512`. -/
theorem not_replacementMinimaxL2SqRisk_ge_of_dirac :
    ∃ (k : ℕ) (n₁ : ℕ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) →
        Measure (StdSimplex ℝ≥0 (Fin k))) (_ : ∀ p, IsProbabilityMeasure (Q p)), 2 ≤ k ∧
      (k : ℝ) / 4 ≤ (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ))) ∧
      ¬ ((1 / 512 : ℝ) / ((n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α Q (1 / (4 * (k : ℝ)))) ≤
          replacementMinimaxL2SqRisk n₁ α hα Q) := by
  let hα : (1 / 32 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let Q : StdSimplex ℝ≥0 (Fin 2) → Measure (StdSimplex ℝ≥0 (Fin 2)) := fun p ↦ Measure.dirac p
  have herr_zero : replacementErrorTerm 1024 (1 / 32) Q (1 / (4 * (2 : ℝ))) = 0 := by
    rw [replacementErrorTerm_def]
    have hsup : (⨆ p : StdSimplex ℝ≥0 (Fin 2), ⨆ j : Fin 2, (Q p).real {pHat |
        (pHat.weights j : ℝ) < (p.weights j : ℝ) - 1 / (4 * (2 : ℝ))}) = 0 := by
      refine le_antisymm (ciSup_le fun p ↦ ciSup_le fun j ↦ ?_) (measureReal_nonneg.trans
        ((le_ciSup (bddAbove_inner_replacementErrorTerm (Q (uniformStdSimplex 2))
          (uniformStdSimplex 2) _) 0).trans (le_ciSup (bddAbove_outer_replacementErrorTerm Q _)
          (uniformStdSimplex 2))))
      have hnot : p ∉ {pHat : StdSimplex ℝ≥0 (Fin 2) | (pHat.weights j : ℝ) <
          (p.weights j : ℝ) - 1 / (4 * (2 : ℝ))} := by simp only [Set.mem_ofPred_eq]; norm_num
      dsimp [Q]; rw [measureReal_def, Measure.dirac_apply' p (measurableSet_lt
        (measurable_stdSimplex_weight j) measurable_const), Set.indicator_of_notMem hnot]; simp
    rw [hsup, mul_zero]
  refine ⟨2, 1024, 1 / 32, hα, Q, fun _ ↦ inferInstance, le_rfl,
    by simp only [Nat.cast_ofNat, herr_zero]; norm_num, ?_⟩
  simp only [Nat.cast_ofNat, herr_zero]
  have hub : replacementMinimaxL2SqRisk 1024 (1 / 32) hα Q ≤ 1 / 2048 :=
    (replacementMinimaxL2SqRisk_le_worstCaseL2SqRisk 1024 (1 / 32) hα Q
      batchEmpiricalStdSimplex).trans ((replacementWorstCaseL2SqRisk_le_iff _ _ _ _ _).mpr
        fun p ↦ by
        have hbatch : replacementBatchMeasure 1024 (1 / 32) hα Q p =
            Measure.pi fun _ : Fin 1024 ↦ categoricalMeasure p := by
          rw [replacementBatchMeasure_def, Measure.snd_compProd]; dsimp [Q]
          rw [Measure.dirac_bind (replacementMixKernel 1024 (1 / 32) hα p).measurable,
            replacementMixKernel_apply]
          congr 1; funext _; congr 1; ext j : 2; exact NNReal.coe_injective (by simp)
        rw [hbatch]; simp_rw [l2SqLoss_def]
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        simp_rw [integral_sub_sq_batchEmpiricalStdSimplex (by decide : 0 < 1024) p,
          ← Finset.sum_div]
        exact (div_le_div_of_nonneg_right (sum_weights_mul_one_sub_le p) (by norm_num)).trans
          (by norm_num))
  linarith

/-- Sharpness showing the threshold `(k : ℝ) / 4 ≤ n₁ * α ^ 2 + h(1 / (4 * k))` in Corollary 4
cannot be dropped even for a constant prior `Q₀`. -/
theorem not_replacementMinimaxL2SqRisk_ge_of_lt_quarter :
    ∃ (k : ℕ) (n₁ : ℕ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
      (Q₀ : Measure (StdSimplex ℝ≥0 (Fin k))) (_ : IsProbabilityMeasure Q₀), 2 ≤ k ∧
      0 < (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α (fun _ ↦ Q₀) (1 / (4 * (k : ℝ))) ∧
      (n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α (fun _ ↦ Q₀) (1 / (4 * (k : ℝ))) <
        (k : ℝ) / 4 ∧
      ¬ ((1 / 512 : ℝ) / ((n₁ : ℝ) * α ^ 2 + replacementErrorTerm n₁ α (fun _ ↦ Q₀)
          (1 / (4 * (k : ℝ)))) ≤ replacementMinimaxL2SqRisk n₁ α hα (fun _ ↦ Q₀)) := by
  let hα : (1 / 1024 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let Q₀ : Measure (StdSimplex ℝ≥0 (Fin 2)) := Measure.dirac (uniformStdSimplex 2)
  have herr_le : replacementErrorTerm 1 (1 / 1024) (fun _ ↦ Q₀) (1 / (4 * (2 : ℝ))) ≤ 1 / 1024 := by
    rw [replacementErrorTerm_def]; nlinarith [show (⨆ p : StdSimplex ℝ≥0 (Fin 2), ⨆ j : Fin 2,
      Q₀.real {pHat | (pHat.weights j : ℝ) < (p.weights j : ℝ) - 1 / (4 * (2 : ℝ))}) ≤ 1 from
        ciSup_le fun _ ↦ ciSup_le fun _ ↦ measureReal_le_one]
  have herr_nonneg : 0 ≤ replacementErrorTerm 1 (1 / 1024) (fun _ ↦ Q₀) (1 / (4 * (2 : ℝ))) :=
    replacementErrorTerm_nonneg 1 (by norm_num) (fun _ ↦ Q₀) _
  have hub : replacementMinimaxL2SqRisk 1 (1 / 1024) hα (fun _ ↦ Q₀) ≤ 1 / 2 :=
    (replacementMinimaxL2SqRisk_le_worstCaseL2SqRisk 1 (1 / 1024) hα (fun _ ↦ Q₀)
      (fun _ ↦ uniformStdSimplex 2)).trans ((replacementWorstCaseL2SqRisk_le_iff _ _ _ _ _).mpr
      fun p ↦ ((integral_mono Integrable.of_finite Integrable.of_finite fun _ ↦
        l2SqLoss_uniformStdSimplex_left_le p).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])).trans (by norm_num))
  have h1_pos : (0 : ℝ) < 1 * (1 / 1024) ^ 2 := by norm_num
  refine ⟨2, 1, 1 / 1024, hα, Q₀, inferInstance, le_rfl,
    by simp only [Nat.cast_one]; linarith,
    by simp only [Nat.cast_one, Nat.cast_ofNat]; linarith, ?_⟩
  simp only [Nat.cast_one, Nat.cast_ofNat]; intro hle
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 512) (by linarith)
    (show (1 : ℝ) * (1 / 1024) ^ 2 + replacementErrorTerm 1 (1 / 1024) (fun _ ↦ Q₀)
      (1 / (4 * (2 : ℝ))) ≤ 1 / 1048576 + 1 / 1024 by linarith)
  have hcontra : (1 / 512 : ℝ) / (1 / 1048576 + 1 / 1024) ≤ 1 / 2 := hdiv.trans (hle.trans hub)
  norm_num at hcontra

/-! ### 5. Multi-Stage Data-Replacement Recursion (Section IV-E, lines 405–421) -/

/-- Chebyshev/Markov bound on `replacementErrorTerm` (Section IV-E, line 415):
$h(\frac{1}{4k}) \le 16 n \alpha k^2 \sigma_{\mathrm{prev}}$. -/
theorem replacementErrorTerm_le_mul_worstCase {k : ℕ} [NeZero k] (n : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] {σ_prev : ℝ}
    (hσ : ∀ p' : StdSimplex ℝ≥0 (Fin k), ∫ pHat, l2SqLoss pHat p' ∂(Q p') ≤ σ_prev) :
    replacementErrorTerm n α Q (1 / (4 * (k : ℝ))) ≤ 16 * (n : ℝ) * α * (k : ℝ) ^ 2 * σ_prev := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hε : 0 < 1 / (4 * (k : ℝ)) := by positivity
  rw [replacementErrorTerm_def]
  have hsup_le : (⨆ p' : StdSimplex ℝ≥0 (Fin k), ⨆ j : Fin k, (Q p').real {pHat |
      (pHat.weights j : ℝ) < (p'.weights j : ℝ) - 1 / (4 * (k : ℝ))}) ≤
      16 * (k : ℝ) ^ 2 * σ_prev := by
    refine ciSup_le fun p' ↦ ciSup_le fun j ↦ ?_
    let s := {pHat : StdSimplex ℝ≥0 (Fin k) |
      (pHat.weights j : ℝ) < (p'.weights j : ℝ) - 1 / (4 * (k : ℝ))}
    have hs_meas : MeasurableSet s := measurableSet_lt (measurable_stdSimplex_weight j)
      measurable_const
    have hpoint : ∀ pHat, s.indicator (fun _ ↦ (1 / (4 * (k : ℝ))) ^ 2) pHat ≤ l2SqLoss pHat p' :=
      fun pHat ↦ by
        by_cases hx : pHat ∈ s
        · rw [Set.indicator_of_mem hx, l2SqLoss_def]
          have hdiff : 1 / (4 * (k : ℝ)) < (p'.weights j : ℝ) - (pHat.weights j : ℝ) := by
            have : (pHat.weights j : ℝ) < (p'.weights j : ℝ) - 1 / (4 * (k : ℝ)) := hx; linarith
          have hsq : (1 / (4 * (k : ℝ))) ^ 2 ≤ ((pHat.weights j : ℝ) - (p'.weights j : ℝ)) ^ 2 := by
            linarith [pow_le_pow_left₀ hε.le hdiff.le 2, show ((p'.weights j : ℝ) -
              (pHat.weights j : ℝ)) ^ 2 = ((pHat.weights j : ℝ) - (p'.weights j : ℝ)) ^ 2 by ring]
          exact hsq.trans (Finset.single_le_sum (f := fun j' : Fin k ↦ ((pHat.weights j' : ℝ) -
            (p'.weights j' : ℝ)) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        · rw [Set.indicator_of_notMem hx]; exact l2SqLoss_nonneg pHat p'
    have hint : (Q p').real s * (1 / (4 * (k : ℝ))) ^ 2 ≤ σ_prev :=
      ((le_of_eq (by rw [integral_indicator_const _ hs_meas, smul_eq_mul])).trans (integral_mono
        ((integrable_const _).indicator hs_meas) (integrable_l2SqLoss_left (Q p') p')
        hpoint)).trans (hσ p')
    exact ((le_div_iff₀ (sq_pos_of_pos hε)).mpr hint).trans
      (le_of_eq (by field_simp [hk_pos.ne']; ring))
  exact (mul_le_mul_of_nonneg_left hsup_le (mul_nonneg (Nat.cast_nonneg n) hα)).trans_eq (by ring)

/-- One-step recursion in the Section IV-E data-replacement setting
(eq. (11) and line 416) with prior KL budget `B₀ ≥ 0`. -/
theorem replacement_stage_step_ge {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : StdSimplex ℝ≥0 (Fin k) → Measure (StdSimplex ℝ≥0 (Fin k)))
    [∀ p, IsProbabilityMeasure (Q p)] {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hthresh : (k : ℝ) / 4 ≤ B₀ + (n : ℝ) * α ^ 2) {σ_prev : ℝ}
    (hσ : ∀ p' : StdSimplex ℝ≥0 (Fin k), ∫ pHat, l2SqLoss pHat p' ∂(Q p') ≤ σ_prev)
    (hQ_kl : ReplacementPriorAssouadKL hk Q B₀
      (B₀ + (n : ℝ) * α ^ 2 + replacementErrorTerm n α Q (1 / (4 * (k : ℝ))))
      (hthresh.trans (le_add_of_nonneg_right
        (@replacementErrorTerm_nonneg k ⟨by omega⟩ n α hα.1 Q _ (1 / (4 * (k : ℝ))))))) :
    1 / (512 * (B₀ + (n : ℝ) * α ^ 2 + 16 * (n : ℝ) * α * (k : ℝ) ^ 2 * σ_prev)) ≤
      replacementMinimaxL2SqRisk n α hα Q := by
  have : NeZero k := ⟨by omega⟩; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hB_ge : (k : ℝ) / 4 ≤
      B₀ + (n : ℝ) * α ^ 2 + replacementErrorTerm n α Q (1 / (4 * (k : ℝ))) := by
    linarith [replacementErrorTerm_nonneg n hα.1 Q (1 / (4 * (k : ℝ)))]
  have hden_le : B₀ + (n : ℝ) * α ^ 2 + replacementErrorTerm n α Q (1 / (4 * (k : ℝ))) ≤
      B₀ + (n : ℝ) * α ^ 2 + 16 * (n : ℝ) * α * (k : ℝ) ^ 2 * σ_prev :=
    add_le_add le_rfl (replacementErrorTerm_le_mul_worstCase n hα.1 Q hσ)
  calc 1 / (512 * (B₀ + (n : ℝ) * α ^ 2 + 16 * (n : ℝ) * α * (k : ℝ) ^ 2 * σ_prev))
      ≤ 1 / (512 * (B₀ + (n : ℝ) * α ^ 2 + replacementErrorTerm n α Q (1 / (4 * (k : ℝ))))) :=
        one_div_le_one_div_of_le (mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) hB_ge))
          (mul_le_mul_of_nonneg_left hden_le (by norm_num))
    _ = (1 / 512 : ℝ) / (B₀ + (n : ℝ) * α ^ 2 +
          replacementErrorTerm n α Q (1 / (4 * (k : ℝ)))) := by rw [← div_div]
    _ ≤ replacementMinimaxL2SqRisk n α hα Q :=
        replacementMinimaxL2SqRisk_ge hk n α hα Q hB₀ hB_ge hQ_kl

/-- Trajectory-wide infimum lower bound for multi-stage data replacement (Section IV-E, line 418):
$m := \inf_{t \ge 1} \bar{\sigma}_t^2 \ge \frac{1}{512 (B_0 + n \alpha^2 + 16 M n \alpha k^2)}$. -/
theorem replacement_trajectory_inf_ge {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : ℕ → StdSimplex ℝ≥0 (Fin k) →
      Measure (StdSimplex ℝ≥0 (Fin k))) [∀ t p, IsProbabilityMeasure (Q t p)] {B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (hthresh : (k : ℝ) / 4 ≤ B₀ + (n : ℝ) * α ^ 2) {σSq : ℕ → ℝ} {M : ℝ}
    (hσ_prev : ∀ (t : ℕ) (p' : StdSimplex ℝ≥0 (Fin k)),
      ∫ pHat, l2SqLoss pHat p' ∂(Q t p') ≤ σSq t)
    (hσ_next : ∀ t : ℕ, replacementMinimaxL2SqRisk n α hα (Q t) ≤ σSq (t + 1))
    (hM : ∀ t : ℕ, σSq t ≤ M) (hQ_kl : ∀ t : ℕ, ReplacementPriorAssouadKL hk (Q t) B₀
      (B₀ + (n : ℝ) * α ^ 2 + replacementErrorTerm n α (Q t) (1 / (4 * (k : ℝ))))
      (hthresh.trans (le_add_of_nonneg_right
        (@replacementErrorTerm_nonneg k ⟨by omega⟩ n α hα.1 (Q t) _ (1 / (4 * (k : ℝ))))))) :
    1 / (512 * (B₀ + (n : ℝ) * α ^ 2 + 16 * M * (n : ℝ) * α * (k : ℝ) ^ 2)) ≤
      ⨅ t : {t : ℕ // 1 ≤ t}, σSq t.1 := by
  have : NeZero k := ⟨by omega⟩; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hBna_pos : 0 < B₀ + (n : ℝ) * α ^ 2 := lt_of_lt_of_le (by positivity) hthresh
  have hσ_nonneg : ∀ t : ℕ, 0 ≤ σSq t := fun t ↦ (integral_nonneg fun pHat ↦
      l2SqLoss_nonneg pHat (uniformStdSimplex k)).trans (hσ_prev t (uniformStdSimplex k))
  refine le_ciInf fun t ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, t.1 = m + 1 := ⟨t.1 - 1, by have := t.2; omega⟩
  rw [hm]
  have hcoeff : 0 ≤ 16 * (n : ℝ) * α * (k : ℝ) ^ 2 := by have := hα.1; positivity
  have hden_pos : 0 < 512 * (B₀ + (n : ℝ) * α ^ 2 + 16 * (n : ℝ) * α * (k : ℝ) ^ 2 * σSq m) := by
    have := mul_nonneg hcoeff (hσ_nonneg m); linarith
  exact (one_div_le_one_div_of_le hden_pos (by nlinarith [hM m])).trans
    ((replacement_stage_step_ge hk n α hα (Q m) hB₀ hthresh (hσ_prev m) (hQ_kl m)).trans
      (hσ_next m))

/-- Unconditional $O(1 / (n \alpha))$ trajectory lower bound in the Section IV-E data-replacement
setting using the universal simplex diameter bound `M ≤ 2` (`l2SqLoss_le_two`, with `B₀ = 0`):
$\inf_{t \ge 1} \bar{\sigma}_t^2 \ge \frac{1}{512 (1 + 32 k^2) n \alpha}$. -/
theorem replacement_trajectory_inf_ge_two {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q : ℕ → StdSimplex ℝ≥0 (Fin k) →
      Measure (StdSimplex ℝ≥0 (Fin k))) [∀ t p, IsProbabilityMeasure (Q t p)]
    (hthresh : (k : ℝ) / 4 ≤ (n : ℝ) * α ^ 2) {σSq : ℕ → ℝ}
    (hσ_prev : ∀ (t : ℕ) (p' : StdSimplex ℝ≥0 (Fin k)),
      ∫ pHat, l2SqLoss pHat p' ∂(Q t p') ≤ σSq t)
    (hσ_next : ∀ t : ℕ, replacementMinimaxL2SqRisk n α hα (Q t) ≤ σSq (t + 1))
    (hQ_kl : ∀ t : ℕ, ReplacementPriorAssouadKL hk (Q t) 0
      ((n : ℝ) * α ^ 2 + replacementErrorTerm n α (Q t) (1 / (4 * (k : ℝ))))
      (hthresh.trans (le_add_of_nonneg_right
        (@replacementErrorTerm_nonneg k ⟨by omega⟩ n α hα.1 (Q t) _ (1 / (4 * (k : ℝ))))))) :
    1 / (512 * (1 + 32 * (k : ℝ) ^ 2) * (n : ℝ) * α) ≤ ⨅ t : {t : ℕ // 1 ≤ t}, σSq t.1 := by
  have : NeZero k := ⟨by omega⟩; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hna2_pos : 0 < (n : ℝ) * α ^ 2 := lt_of_lt_of_le (by positivity) hthresh
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle; simp [le_antisymm hle hα.1] at hna2_pos
  let σTrunc : ℕ → ℝ := fun t ↦ min (σSq t) 2
  have htrunc_prev : ∀ (t : ℕ) (p' : StdSimplex ℝ≥0 (Fin k)),
      ∫ pHat, l2SqLoss pHat p' ∂(Q t p') ≤ σTrunc t := fun t p' ↦ le_min (hσ_prev t p')
    ((integral_mono (integrable_l2SqLoss_left (Q t p') p') (integrable_const 2) fun pHat ↦
      l2SqLoss_le_two pHat p').trans_eq (by rw [integral_const, probReal_univ, one_smul]))
  have htrunc_next : ∀ t : ℕ, replacementMinimaxL2SqRisk n α hα (Q t) ≤ σTrunc (t + 1) :=
    fun t ↦ le_min (hσ_next t) ((replacementMinimaxL2SqRisk_le_worstCaseL2SqRisk n α hα (Q t)
        (fun _ ↦ uniformStdSimplex k)).trans ((replacementWorstCaseL2SqRisk_le_iff n α hα
        (Q t) _).mpr fun p ↦ ((integral_mono Integrable.of_finite Integrable.of_finite fun _ ↦
        (l2SqLoss_uniformStdSimplex_left_le p).trans (sub_le_self 1 (by positivity))).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])).trans (by norm_num)))
  have hbase := replacement_trajectory_inf_ge hk n α hα Q (B₀ := 0) le_rfl
    (by simpa using hthresh) htrunc_prev htrunc_next (fun t ↦ min_le_right _ _)
    (fun t j v hv ↦ by simpa using hQ_kl t j v hv)
  have hden_le : 512 * (0 + (n : ℝ) * α ^ 2 + 16 * 2 * (n : ℝ) * α * (k : ℝ) ^ 2) ≤
      512 * (1 + 32 * (k : ℝ) ^ 2) * (n : ℝ) * α := by
    have : (n : ℝ) * α ^ 2 ≤ (n : ℝ) * α :=
      mul_le_mul_of_nonneg_left (by nlinarith [hα.1, hα.2]) (Nat.cast_nonneg n)
    linarith [show 512 * (0 + (n : ℝ) * α + 16 * 2 * (n : ℝ) * α * (k : ℝ) ^ 2) =
      512 * (1 + 32 * (k : ℝ) ^ 2) * (n : ℝ) * α by ring]
  have hσ_nonneg : ∀ t : ℕ, 0 ≤ σSq t := fun t ↦ (integral_nonneg fun pHat ↦
      l2SqLoss_nonneg pHat (uniformStdSimplex k)).trans (hσ_prev t (uniformStdSimplex k))
  have hinf_le : (⨅ t : {t : ℕ // 1 ≤ t}, σTrunc t.1) ≤ ⨅ t : {t : ℕ // 1 ≤ t}, σSq t.1 :=
    le_ciInf fun t ↦ (ciInf_le (f := fun s : {t : ℕ // 1 ≤ t} ↦ σTrunc s.1)
      ⟨0, by rintro _ ⟨s, rfl⟩; exact le_min (hσ_nonneg s.1) (by norm_num)⟩ t).trans
      (min_le_left _ _)
  exact (one_div_le_one_div_of_le (by positivity) hden_le).trans (hbase.trans hinf_le)

/-- Sharpness of `l2SqLoss_le_two` (Section IV-E line 420): for `2 ≤ k`, two distinct point-mass
distributions on `Fin k` achieve `l2SqLoss p₀ p₁ = 2`. -/
theorem l2SqLoss_dirac_eq_two {k : ℕ} (hk : 2 ≤ k) :
    ∃ p₀ p₁ : StdSimplex ℝ≥0 (Fin k), l2SqLoss p₀ p₁ = 2 := by
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  refine ⟨⟨Finsupp.single i₀ 1, fun _ ↦ bot_le, Finsupp.sum_single_index rfl⟩,
    ⟨Finsupp.single i₁ 1, fun _ ↦ bot_le, Finsupp.sum_single_index rfl⟩, ?_⟩
  rw [l2SqLoss_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) _
      (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩), Finset.sum_eq_zero fun x hx ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm,
        (Finset.mem_erase.mp hx).1.symm], add_zero]
  simp [hi₀₁, hi₀₁.symm]; norm_num

end Papers.arxiv_2501_19273

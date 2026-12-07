module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Haim Permuter, Eliya
   Nachmani, "Plan for Speed: Dilated Scheduling for Masked Diffusion Language Models",
   arXiv:2506.19037 (v5), https://arxiv.org/abs/2506.19037v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.MarkovChain
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2506_19037.Channel4Witness
public import Papers.arxiv_2506_19037.FastMixingMI
public import Papers.arxiv_2506_19037.JointEntropyGap
public import Papers.arxiv_2506_19037.MarkovMixingLaw
public import Papers.arxiv_2506_19037.NonVacuityWitness
public import Papers.arxiv_2506_19037.Schedule
public import Papers.arxiv_2506_19037.Xor2Witness

import Papers.arxiv_2506_19037.PlannerObjective
import Mathlib.Tactic.NormNum
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Errata Counterexamples for `arXiv:2506.19037v5`

Provides machine-checked counterexamples showing that four compiled claims in
`arXiv:2506.19037v5` (`main_rebuttal.tex`) fail as stated under
the paper's standing hypotheses:

1. **Non-power and `B = 1` unclamped DUS step sizes (`eq:dus_settings`, lines 425–439)**:
   for `B = 8, a = 3` and `B = 32, a = 4` (from `tab:sensitivity`, line 726), the unclamped
   schedule hits `s_R = ⌊B / a^R⌋ = 0` (`R = ⌈log_a B⌉`) and leaves positions masked even after
   the last-step merge rule; for `B = 1, a = 2`, `R = 0` unmasks `∅ ≠ {1}`.
2. **NFE ratio formula (`tab:appendix_symbols`, line 683)**: for `G = 16, B = 8, k = 2`,
   `NFE / NFE_block = G / B = 2 ≠ 4 = B / k` (and `G / NFE = 2 ≠ 4`).
3. **Missing context-separation hypothesis on `S_t` in `lemma:joint_entropy_bound`
   (`eq:joint_entropy_bound`, lines 458–468)**:
   - Under the standing §3.1/§3.3 masked-sequence definition `S_t = M_t = X_U` (`U` disjoint from
     `I_t`), on the stationary, primitive, order-2 (`L = 2`) VLMC `xor2VLMCMeasure` over
     `Bool × Bool` (`Xor2Witness.lean`), taking `I_n = {3, 2n + 3}` (separation `2n`) and
     disjoint revealed context `U_n = U₀ ∪ {4, 6, ..., 2n + 2}` (for `n ≥ 1` and any
     `U₀ ⊆ (-∞, 0]`) yields `entropyGap = Real.log 2 > 0` for every `n ≥ 1`
     (`erratum_joint_entropy_bound_masked_state`).
   - If `S_t` is instead left completely unconstrained as an arbitrary measurable function of the
     sequence, the bound already fails at `L = 1` on `iidBoolMeasure`
     (`erratum_joint_entropy_bound_unconstrained_state`).
4. **Realization-wise MI decay claim in `app:joint_entropy_restate_proof` (line 876)**:
   on `channel4Measure` (`Channel4Witness.lean`), the disjoint (adjacent) even-position context
   `U_n = {2, 4, ..., 2n + 2}` has positive-probability realizations `S_{U_n} = 0`
   (`evenCtxEvent n`) on which `I(X_1; X_{2n+3} | S_{U_n} = 0)` stays uniformly bounded below by
   `δ > 0` for all `n`.

## Source correspondence

- `eq:dus_settings`, `eq:dus_process` (`main_rebuttal.tex` lines 425–439).
- `tab:appendix_symbols` (`main_rebuttal.tex` line 683).
- `lemma:joint_entropy_bound` (`main_rebuttal.tex` lines 458–468, 865–873).
- `app:joint_entropy_restate_proof` (`main_rebuttal.tex` line 876).
-/

public section

namespace Papers.arxiv_2506_19037

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Schedule Coverage and NFE Ratio Errata -/

section ScheduleAndNFEErrata

private lemma ceil_log_div_log_eq {a B R : ℕ} (ha : 1 < a) (hR : 1 ≤ R)
    (hlo : a ^ (R - 1) < B) (hhi : B ≤ a ^ R) :
    Nat.ceil (Real.log (B : ℝ) / Real.log (a : ℝ)) = R := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlog_a : 0 < Real.log (a : ℝ) := Real.log_pos ha1
  have hpow_pos : (0 : ℝ) < (a : ℝ) ^ (R - 1) := pow_pos (by positivity) _
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le hpow_pos (by exact_mod_cast hlo.le)
  have h1 : ((R - 1 : ℕ) : ℝ) < Real.log (B : ℝ) / Real.log (a : ℝ) := by
    rw [lt_div_iff₀ hlog_a, ← Real.log_pow]
    exact Real.log_lt_log hpow_pos (by exact_mod_cast hlo)
  have h2 : Real.log (B : ℝ) / Real.log (a : ℝ) ≤ (R : ℝ) := by
    rw [div_le_iff₀ hlog_a, ← Real.log_pow]
    exact Real.log_le_log hB_pos (by exact_mod_cast hhi)
  exact (Nat.ceil_eq_iff (by omega : R ≠ 0)).mpr ⟨h1, h2⟩

private lemma floor_div_pow_eq {B a t q : ℕ} (ha : 0 < a)
    (hlo : q * a ^ t ≤ B) (hhi : B < (q + 1) * a ^ t) :
    Nat.floor ((B : ℝ) / (a : ℝ) ^ t) = q := by
  have hpow_pos : (0 : ℝ) < (a : ℝ) ^ t := pow_pos (by exact_mod_cast ha) t
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg B) hpow_pos.le)]
  refine ⟨(le_div_iff₀ hpow_pos).mpr (by exact_mod_cast hlo),
    (div_lt_iff₀ hpow_pos).mpr (by exact_mod_cast hhi)⟩

/-- Erratum to `eq:dus_settings` (`main_rebuttal.tex` lines 425–439): for `B = 8, a = 3`,
`R = ⌈log_3 8⌉ = 2`, the final step size hits `s_2 = ⌊8 / 9⌋ = 0`, and even after the last-step
merge rule, positions `{2, 4, 6, 8}` remain masked. -/
theorem erratum_dus_settings_eight_three :
    dusRoundsReal 3 8 = 2 ∧
      dusStepSize 8 3 1 = 2 ∧
      dusStepSize 8 3 2 = 0 ∧
      dusUnmasked 8 3 2 ≠ Finset.Icc 1 8 ∧
      (Finset.Icc 1 2).biUnion (dusMergedBatch 8 (dusStepSize 8 3) 2) ≠ Finset.Icc 1 8 := by
  have hR : dusRoundsReal 3 8 = 2 := by
    rw [dusRoundsReal_def]
    simpa using ceil_log_div_log_eq (a := 3) (B := 8) (R := 2) (by decide) (by decide)
      (by decide) (by decide)
  have hs1 : dusStepSize 8 3 1 = 2 := by
    rw [dusStepSize_def]
    simpa using floor_div_pow_eq (B := 8) (a := 3) (t := 1) (q := 2) (by decide)
      (by decide) (by decide)
  have hs2 : dusStepSize 8 3 2 = 0 := by
    rw [dusStepSize_def]
    simpa using floor_div_pow_eq (B := 8) (a := 3) (t := 2) (q := 0) (by decide)
      (by decide) (by decide)
  have hU1 : dusUnmaskedBy 8 (dusStepSize 8 3) 1 = {1, 3, 5, 7} := by
    rw [dusUnmaskedBy_succ, dusUnmaskedBy_zero, Finset.empty_union, dusBatchBy_succ,
      dusUnmaskedBy_zero, Finset.sdiff_empty, hs1]
    decide
  have hU2 : dusUnmasked 8 3 2 = {1, 3, 5, 7} := by
    rw [dusUnmasked_def, dusUnmaskedBy_succ, hU1, dusBatchBy_succ, hU1, hs2]
    decide
  have hne : dusUnmasked 8 3 2 ≠ Finset.Icc 1 8 := by rw [hU2]; decide
  have hmerge : (Finset.Icc 1 2).biUnion (dusMergedBatch 8 (dusStepSize 8 3) 2) =
      dusUnmasked 8 3 2 := by
    rw [biUnion_dusMergedBatch_eq_dusUnmaskedBy, dusUnmasked_def]
  exact ⟨hR, hs1, hs2, hne, hmerge ▸ hne⟩

/-- Erratum to `eq:dus_settings` at `B = 32, a = 4` (from `tab:sensitivity`, line 726):
`R = ⌈log_4 32⌉ = 3`, `s_1 = 8`, `s_2 = 2`, `s_3 = 0`, leaving position `2` (and all even
positions) masked after `R = 3` unclamped rounds. -/
theorem erratum_dus_settings_thirtytwo_four :
    dusRoundsReal 4 32 = 3 ∧
      dusStepSize 32 4 1 = 8 ∧
      dusStepSize 32 4 2 = 2 ∧
      dusStepSize 32 4 3 = 0 ∧
      2 ∉ dusUnmasked 32 4 3 ∧
      dusUnmasked 32 4 3 ≠ Finset.Icc 1 32 := by
  have hR : dusRoundsReal 4 32 = 3 := by
    rw [dusRoundsReal_def]
    simpa using ceil_log_div_log_eq (a := 4) (B := 32) (R := 3) (by decide) (by decide)
      (by decide) (by decide)
  have hs1 : dusStepSize 32 4 1 = 8 := by
    rw [dusStepSize_def]
    simpa using floor_div_pow_eq (B := 32) (a := 4) (t := 1) (q := 8) (by decide)
      (by decide) (by decide)
  have hs2 : dusStepSize 32 4 2 = 2 := by
    rw [dusStepSize_def]
    simpa using floor_div_pow_eq (B := 32) (a := 4) (t := 2) (q := 2) (by decide)
      (by decide) (by decide)
  have hs3 : dusStepSize 32 4 3 = 0 := by
    rw [dusStepSize_def]
    simpa using floor_div_pow_eq (B := 32) (a := 4) (t := 3) (q := 0) (by decide)
      (by decide) (by decide)
  have hnot2 : 2 ∉ dusUnmasked 32 4 3 := by
    rw [dusUnmasked_def, dusUnmaskedBy_succ, dusUnmaskedBy_succ, dusUnmaskedBy_succ,
      dusUnmaskedBy_zero, dusBatchBy_succ, dusBatchBy_succ, dusBatchBy_succ,
      hs1, hs2, hs3]
    simp
  have hne : dusUnmasked 32 4 3 ≠ Finset.Icc 1 32 := fun heq ↦
    hnot2 (heq.symm ▸ by decide : 2 ∈ dusUnmasked 32 4 3)
  exact ⟨hR, hs1, hs2, hs3, hnot2, hne⟩

/-- Base-case erratum to `eq:dus_settings`: for `B = 1` and `a = 2`, `R = ⌈log_2 1⌉ = 0`
yields `0` rounds and `dusUnmasked 1 2 0 = ∅ ≠ {1}`. -/
theorem erratum_dus_settings_base_case :
    dusRoundsReal 2 1 = 0 ∧ dusUnmasked 1 2 0 ≠ Finset.Icc 1 1 := by
  have hR : dusRoundsReal 2 1 = 0 := by
    rw [dusRoundsReal_def, Nat.cast_one, Real.log_one, zero_div, Nat.ceil_zero]
  have hne : dusUnmasked 1 2 0 ≠ Finset.Icc 1 1 := by
    rw [dusUnmasked_def, dusUnmaskedBy_zero]; decide
  exact ⟨hR, hne⟩

/-- Erratum to `tab:appendix_symbols` (`main_rebuttal.tex` line 683): for `G = 16, B = 8, k = 2`,
`NFE / NFE_block = n_blocks = G / B = 2` and `G / NFE = k = 2`, whereas the table prints
`NFE / NFE_block = B / k = 4`. -/
theorem erratum_tab_appendix_symbols_nfe_ratio :
    totalNFE 16 8 2 / nfePerBlock 8 2 = nBlocks 16 8 ∧
      totalNFE 16 8 2 / nfePerBlock 8 2 = 2 ∧
      (16 : ℝ) / totalNFE 16 8 2 = 2 ∧
      totalNFE 16 8 2 / nfePerBlock 8 2 ≠ (8 : ℝ) / 2 := by
  rw [totalNFE_def, nfePerBlock_def, nBlocks_def]
  norm_num

end ScheduleAndNFEErrata

/-! ### 2a. Counterexample to Unconstrained `S_t` in `lemma:joint_entropy_bound` -/

section UnconstrainedStateErratum

/-- Order-1 (`L = 1`) transition matrix for i.i.d. uniform `Bool` tokens (`1 / 2` everywhere). -/
noncomputable def iidBoolTransition : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 2

/-- Uniform stationary distribution `1 / 2` on `Fin 1 → Bool`. -/
noncomputable def iidBoolStationary : (Fin 1 → Bool) → ℝ := fun _ ↦ 1 / 2

private lemma sum_finOneBool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ c : Fin 1 → Bool, f c = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  let e : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun c ↦ c 0
      invFun := fun b _ ↦ b
      left_inv := fun c ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_bool (fun b ↦ f (fun _ ↦ b))]
  exact Fintype.sum_equiv e f (fun b ↦ f (fun _ ↦ b)) fun c ↦
    congrArg f (funext fun i ↦ by dsimp [e]; rw [Fin.fin_one_eq_zero i])

/-- `iidBoolTransition` is row-stochastic. -/
theorem iidBoolTransition_isStochasticMatrix : IsStochasticMatrix iidBoolTransition := by
  refine ⟨fun _ _ ↦ by norm_num [iidBoolTransition], fun c ↦ ?_⟩
  rw [sum_finOneBool]
  norm_num [iidBoolTransition]

/-- `iidBoolStationary` is a probability distribution on `Fin 1 → Bool`. -/
theorem iidBoolStationary_isProbDist : IsProbDist iidBoolStationary := by
  refine ⟨fun _ ↦ by norm_num [iidBoolStationary], ?_⟩
  rw [sum_finOneBool]
  norm_num [iidBoolStationary]

/-- `iidBoolStationary` is stationary for `iidBoolTransition`. -/
theorem iidBoolStationary_isStationary :
    IsStationaryMeasure iidBoolTransition iidBoolStationary := by
  ext c'
  dsimp [Matrix.vecMul, dotProduct]
  rw [sum_finOneBool]
  norm_num [iidBoolStationary, iidBoolTransition]

/-- Every positive matrix power `iidBoolTransition ^ d` (`d ≥ 1`) has uniform entries `1 / 2`. -/
theorem iidBoolTransition_pow_eq (d : ℕ) (hd : 1 ≤ d) (c c' : Fin 1 → Bool) :
    (iidBoolTransition ^ d) c c' = 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  clear hd
  induction m generalizing c c' with
  | zero => simp [iidBoolTransition]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, sum_finOneBool]
    rw [ih c (fun _ ↦ true), ih c (fun _ ↦ false)]
    norm_num [iidBoolTransition]

/-- `iidBoolTransition` is primitive (`IsPrimitive` with exponent `1`). -/
theorem iidBoolTransition_isPrimitive : iidBoolTransition.IsPrimitive :=
  ⟨iidBoolTransition_isStochasticMatrix.1, ⟨1, by decide, fun c c' ↦ by
    rw [iidBoolTransition_pow_eq 1 le_rfl c c']; norm_num⟩⟩

/-- Canonical bi-infinite measure on `ℤ → Bool` for the i.i.d. uniform `Bool` VLMC (`L = 1`). -/
noncomputable def iidBoolMeasure : Measure (ℤ → Bool) :=
  stationaryZWordLaw (by decide : 1 ≤ 1) iidBoolTransition iidBoolTransition_isStochasticMatrix
    iidBoolStationary iidBoolStationary_isProbDist iidBoolStationary_isStationary

/-- `iidBoolMeasure` is a probability measure on `ℤ → Bool`. -/
instance isProbabilityMeasure_iidBoolMeasure : IsProbabilityMeasure iidBoolMeasure :=
  isProbabilityMeasure_stationaryZWordLaw (by decide : 1 ≤ 1) iidBoolTransition
    iidBoolTransition_isStochasticMatrix iidBoolStationary iidBoolStationary_isProbDist
    iidBoolStationary_isStationary

/-- `iidBoolMeasure` satisfies the fast-mixing order-1 VLMC hypothesis `IsFastMixingVLMC`. -/
theorem isFastMixingVLMC_iidBoolMeasure :
    IsFastMixingVLMC (fun t (ω : ℤ → Bool) ↦ ω t) iidBoolMeasure 1 :=
  isFastMixingVLMC_stationaryZWordLaw (by decide : 1 ≤ 1) iidBoolTransition
    iidBoolTransition_isStochasticMatrix
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic iidBoolTransition).mp
      iidBoolTransition_isPrimitive).1
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic iidBoolTransition).mp
      iidBoolTransition_isPrimitive).2
    iidBoolStationary iidBoolStationary_isProbDist iidBoolStationary_isStationary
    (fun _ _ _ _ hr ↦ by omega)

private noncomputable def iidC : ℤ → (ℤ → Bool) → (Fin 1 → Bool) :=
  contextWindow (fun t ω ↦ ω t) 1

private lemma measurable_iidC (s : ℤ) : Measurable (iidC s) :=
  measurable_contextWindow measurable_pi_apply 1 s

private lemma hasLaw_iidC (t₀ : ℤ) :
    HasLaw (fun (ω : ℤ → Bool) (n : ℕ) ↦ iidC (t₀ + (n : ℤ)) ω)
      (markovChainLaw iidBoolStationary_isProbDist.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel iidBoolTransition_isStochasticMatrix.toRowStochastic))
      iidBoolMeasure :=
  hasLaw_contextWindow_stationaryZWordLaw (by decide : 1 ≤ 1) iidBoolTransition
    iidBoolTransition_isStochasticMatrix iidBoolStationary iidBoolStationary_isProbDist
    iidBoolStationary_isStationary (fun _ _ _ _ hr ↦ by omega) t₀

private lemma iidBoolMeasure_pair_eq (d : ℕ) (hd : 1 ≤ d) (b₁ b₂ : Bool) :
    iidBoolMeasure.real {ω : ℤ → Bool | ω 1 = b₁ ∧ ω (1 + (d : ℤ)) = b₂} = 1 / 4 := by
  have hset : {ω : ℤ → Bool | ω 1 = b₁ ∧ ω (1 + (d : ℤ)) = b₂} =
      {ω : ℤ → Bool | iidC 1 ω = (fun _ ↦ b₁) ∧ iidC (1 + (d : ℤ)) ω = (fun _ ↦ b₂)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨funext fun i ↦ (by
          dsimp only [iidC]; rw [contextWindow_apply, Fin.fin_one_eq_zero i]; simpa using h1),
        funext fun i ↦ (by
          dsimp only [iidC]; rw [contextWindow_apply, Fin.fin_one_eq_zero i]; simpa using h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [iidC, contextWindow_apply] using congrFun h1 0,
        by simpa [iidC, contextWindow_apply] using congrFun h2 0⟩
  have hlt : (1 : ℤ) < 1 + (d : ℤ) := by omega
  rw [hset, sorted_pair_prob_eq_two iidBoolTransition_isStochasticMatrix
    iidBoolStationary_isProbDist iidBoolStationary_isStationary measurable_iidC hasLaw_iidC hlt]
  have hdist : 1 ≤ (1 + (d : ℤ) - 1).toNat := by omega
  rw [iidBoolTransition_pow_eq _ hdist]
  change (1 / 2 : ℝ) * (1 / 2) = 1 / 4
  norm_num

private lemma negMulLog_half : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
  rw [Real.negMulLog_def]
  simp only [one_div, Real.log_inv]
  ring

private def iidXor (d : ℕ) (ω : ℤ → Bool) : Bool := Bool.xor (ω 1) (ω (1 + (d : ℤ)))

private lemma measurable_iidXor (d : ℕ) : Measurable (iidXor d) := by
  change Measurable ((fun p : Bool × Bool ↦ Bool.xor p.1 p.2) ∘
    fun ω : ℤ → Bool ↦ (ω 1, ω (1 + (d : ℤ))))
  exact Measurable.of_discrete.comp
    ((measurable_pi_apply (1 : ℤ)).prodMk (measurable_pi_apply (1 + (d : ℤ))))

private lemma iid_xor_prob_half (d : ℕ) (hd : 1 ≤ d) (s : Bool) :
    iidBoolMeasure.real {ω : ℤ → Bool | iidXor d ω = s} = 1 / 2 := by
  have hunion : {ω : ℤ → Bool | iidXor d ω = s} =
      {ω : ℤ → Bool | ω 1 = false ∧ ω (1 + (d : ℤ)) = s} ∪
        {ω : ℤ → Bool | ω 1 = true ∧ ω (1 + (d : ℤ)) = !s} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, iidXor]
    cases ω 1 <;> cases ω (1 + (d : ℤ)) <;> cases s <;> decide
  have hdisj : Disjoint {ω : ℤ → Bool | ω 1 = false ∧ ω (1 + (d : ℤ)) = s}
      {ω : ℤ → Bool | ω 1 = true ∧ ω (1 + (d : ℤ)) = !s} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact Bool.false_ne_true (h1.1.symm.trans h2.1)
  have hm2 : MeasurableSet {ω : ℤ → Bool | ω 1 = true ∧ ω (1 + (d : ℤ)) = !s} := by
    have heq : {ω : ℤ → Bool | ω 1 = true ∧ ω (1 + (d : ℤ)) = !s} =
        ((fun ω : ℤ → Bool ↦ ω 1) ⁻¹' {true}) ∩
          ((fun ω : ℤ → Bool ↦ ω (1 + (d : ℤ))) ⁻¹' {!s}) := by ext ω; simp
    rw [heq]
    exact (measurable_pi_apply (1 : ℤ) (measurableSet_singleton true)).inter
      (measurable_pi_apply (1 + (d : ℤ)) (measurableSet_singleton !s))
  rw [hunion, measureReal_union hdisj hm2,
    iidBoolMeasure_pair_eq d hd false s, iidBoolMeasure_pair_eq d hd true !s]
  norm_num

private lemma iid_condEntropy_of_fiber_log2 {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (d : ℕ) (hd : 1 ≤ d) (U : (ℤ → Bool) → X)
    (hU : AEMeasurable U iidBoolMeasure)
    (hfiber : ∀ (s : Bool) (hs : (iidBoolMeasure.map (iidXor d)) {s} ≠ 0),
      pmfShannonEntropyReal
        (condMarginPMF U (iidXor d) iidBoolMeasure hU (measurable_iidXor d).aemeasurable hs) =
          Real.log 2) :
    condEntropyRVReal U (iidXor d) iidBoolMeasure = Real.log 2 := by
  have hS_meas := measurable_iidXor d
  have hS : AEMeasurable (iidXor d) iidBoolMeasure := hS_meas.aemeasurable
  rw [condEntropyRVReal_eq_sum_pmfShannonEntropyReal U (iidXor d) iidBoolMeasure hU hS]
  have hs_mass : ∀ s : Bool, (iidBoolMeasure.map (iidXor d)).real {s} = 1 / 2 := fun s ↦ by
    rw [Measure.real, Measure.map_apply hS_meas (measurableSet_singleton s)]
    exact iid_xor_prob_half d hd s
  have hs_ne : ∀ s : Bool, (iidBoolMeasure.map (iidXor d)) {s} ≠ 0 := fun s h0 ↦ by
    have hr := hs_mass s
    rw [Measure.real, h0, ENNReal.toReal_zero] at hr
    norm_num at hr
  calc
    (∑ s : Bool, if hs : (iidBoolMeasure.map (iidXor d)) {s} ≠ 0 then
        (iidBoolMeasure.map (iidXor d)).real {s} *
          pmfShannonEntropyReal (condMarginPMF U (iidXor d) iidBoolMeasure hU hS hs)
        else 0)
      = ∑ _s : Bool, (1 / 2 : ℝ) * Real.log 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [dite_eq_left (hs_ne s), hs_mass s, hfiber s (hs_ne s)]
    _ = Real.log 2 := by simp

private lemma iid_condEntropy_coord (d : ℕ) (hd : 1 ≤ d) (j : ℤ)
    (hj : j = 1 ∨ j = 1 + (d : ℤ)) :
    condEntropyRVReal (fun ω : ℤ → Bool ↦ ω j) (iidXor d) iidBoolMeasure = Real.log 2 := by
  let U : (ℤ → Bool) → Bool := fun ω ↦ ω j
  have hU : AEMeasurable U iidBoolMeasure := (measurable_pi_apply j).aemeasurable
  refine iid_condEntropy_of_fiber_log2 d hd U hU fun s hs ↦ ?_
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
  have hp : ∀ b : Bool,
      (condMarginPMF U (iidXor d) iidBoolMeasure hU
        (measurable_iidXor d).aemeasurable hs b).toReal = 1 / 2 := by
    intro b
    rw [condMarginPMF_apply_toReal]
    have hS_pre : iidBoolMeasure.real ((iidXor d) ⁻¹' {s}) = 1 / 2 := iid_xor_prob_half d hd s
    have hinter : iidBoolMeasure.real (U ⁻¹' {b} ∩ (iidXor d) ⁻¹' {s}) = 1 / 4 := by
      rcases hj with rfl | rfl
      · have heq : U ⁻¹' {b} ∩ (iidXor d) ⁻¹' {s} =
            {ω : ℤ → Bool | ω 1 = b ∧ ω (1 + (d : ℤ)) = Bool.xor b s} := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, U, iidXor]
          constructor
          · rintro ⟨hb, hs⟩
            refine ⟨hb, ?_⟩
            rw [← hs, hb]; cases b <;> cases ω (1 + (d : ℤ)) <;> rfl
          · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1, h2]; cases b <;> cases s <;> rfl
        rw [heq, iidBoolMeasure_pair_eq d hd b (Bool.xor b s)]
      · have heq : U ⁻¹' {b} ∩ (iidXor d) ⁻¹' {s} =
            {ω : ℤ → Bool | ω 1 = Bool.xor b s ∧ ω (1 + (d : ℤ)) = b} := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, U, iidXor]
          constructor
          · rintro ⟨hb, hs⟩; refine ⟨?_, hb⟩; rw [← hs, hb]; cases ω 1 <;> cases b <;> rfl
          · rintro ⟨h1, h2⟩; refine ⟨h2, ?_⟩; rw [h1, h2]; cases b <;> cases s <;> rfl
        rw [heq, iidBoolMeasure_pair_eq d hd (Bool.xor b s) b]
    rw [hinter, hS_pre]; norm_num
  rw [hp true, hp false, negMulLog_half]; ring

private lemma iid_condEntropy_pair (d : ℕ) (hd : 1 ≤ d) :
    condEntropyRVReal (coordBlock (fun t (ω : ℤ → Bool) ↦ ω t) {1, 1 + (d : ℤ)})
      (iidXor d) iidBoolMeasure = Real.log 2 := by
  let I : Finset ℤ := {1, 1 + (d : ℤ)}
  let X : ℤ → (ℤ → Bool) → Bool := fun t ω ↦ ω t
  let U : (ℤ → Bool) → (∀ _ : I, Bool) := coordBlock X I
  have hU : AEMeasurable U iidBoolMeasure :=
    aemeasurable_coordBlock (fun t ↦ (measurable_pi_apply t).aemeasurable) I
  have h1_mem : (1 : ℤ) ∈ I := Finset.mem_insert_self _ _
  have h2_mem : (1 + (d : ℤ)) ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hne_12 : (1 : ℤ) ≠ 1 + (d : ℤ) := by omega
  refine iid_condEntropy_of_fiber_log2 d hd U hU fun s hs ↦ ?_
  rw [pmfShannonEntropyReal_def]
  let uf : (∀ _ : I, Bool) := fun i ↦ if i.1 = 1 then false else s
  let ut : (∀ _ : I, Bool) := fun i ↦ if i.1 = 1 then true else !s
  have huf_ut : uf ≠ ut := fun h ↦ by
    have := congrFun h ⟨1, h1_mem⟩
    simp [uf, ut] at this
  have hprob : ∀ u : (∀ _ : I, Bool),
      (condMarginPMF U (iidXor d) iidBoolMeasure hU
        (measurable_iidXor d).aemeasurable hs u).toReal =
        if u = uf ∨ u = ut then 1 / 2 else 0 := by
    intro u
    rw [condMarginPMF_apply_toReal]
    have hS_pre : iidBoolMeasure.real ((iidXor d) ⁻¹' {s}) = 1 / 2 := iid_xor_prob_half d hd s
    by_cases hu : u = uf ∨ u = ut
    · rw [ite_eq_left hu]
      rcases hu with rfl | rfl
      · have hinter : U ⁻¹' {uf} ∩ (iidXor d) ⁻¹' {s} =
            {ω : ℤ → Bool | ω 1 = false ∧ ω (1 + (d : ℤ)) = s} := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, U, iidXor]
          constructor
          · rintro ⟨hEq, _⟩
            have h1 := congrFun hEq ⟨1, h1_mem⟩
            have h2 := congrFun hEq ⟨1 + (d : ℤ), h2_mem⟩
            exact ⟨by simpa [coordBlock_apply, X, uf] using h1,
              by simpa [coordBlock_apply, X, uf, hne_12.symm] using h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨funext fun ⟨k, hk⟩ ↦ ?_, ?_⟩
            · rcases Finset.mem_insert.mp hk with rfl | hk2
              · simp [coordBlock_apply, X, uf, h1]
              · obtain rfl := Finset.mem_singleton.mp hk2
                simp [coordBlock_apply, X, uf, hne_12.symm, h2]
            · simp [h1, h2]
        rw [hinter, iidBoolMeasure_pair_eq d hd false s, hS_pre]; norm_num
      · have hinter : U ⁻¹' {ut} ∩ (iidXor d) ⁻¹' {s} =
            {ω : ℤ → Bool | ω 1 = true ∧ ω (1 + (d : ℤ)) = !s} := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, U, iidXor]
          constructor
          · rintro ⟨hEq, _⟩
            have h1 := congrFun hEq ⟨1, h1_mem⟩
            have h2 := congrFun hEq ⟨1 + (d : ℤ), h2_mem⟩
            exact ⟨by simpa [coordBlock_apply, X, ut] using h1,
              by simpa [coordBlock_apply, X, ut, hne_12.symm] using h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨funext fun ⟨k, hk⟩ ↦ ?_, ?_⟩
            · rcases Finset.mem_insert.mp hk with rfl | hk2
              · simp [coordBlock_apply, X, ut, h1]
              · obtain rfl := Finset.mem_singleton.mp hk2
                simp [coordBlock_apply, X, ut, hne_12.symm, h2]
            · simp [h1, h2]
        rw [hinter, iidBoolMeasure_pair_eq d hd true !s, hS_pre]; norm_num
    · rw [ite_eq_right hu]
      have hempty : U ⁻¹' {u} ∩ (iidXor d) ⁻¹' {s} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, U, iidXor]
        rintro ⟨hEq, hsEq⟩
        have hu1 : u ⟨1, h1_mem⟩ = ω 1 := (congrFun hEq ⟨1, h1_mem⟩).symm
        have hu2 : u ⟨1 + (d : ℤ), h2_mem⟩ = ω (1 + (d : ℤ)) :=
          (congrFun hEq ⟨1 + (d : ℤ), h2_mem⟩).symm
        have hchoose : u = uf ∨ u = ut := by
          cases hω1 : ω 1 with
          | false =>
            left; funext ⟨k, hk⟩
            rcases Finset.mem_insert.mp hk with rfl | hk2
            · simp [uf, hu1, hω1]
            · obtain rfl := Finset.mem_singleton.mp hk2
              have hω2 : ω (1 + (d : ℤ)) = s := by simpa [hω1] using hsEq
              simp [uf, hu2, hne_12.symm, hω2]
          | true =>
            right; funext ⟨k, hk⟩
            rcases Finset.mem_insert.mp hk with rfl | hk2
            · simp [ut, hu1, hω1]
            · obtain rfl := Finset.mem_singleton.mp hk2
              have hω2 : ω (1 + (d : ℤ)) = !s := by simpa [hω1] using hsEq
              simp [ut, hu2, hne_12.symm, hω2]
        exact hu hchoose
      rw [hempty, measureReal_empty, zero_div]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uf),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huf_ut.symm, Finset.mem_univ ut⟩)]
  have hzero : ∑ u ∈ (Finset.univ.erase uf).erase ut,
      ((condMarginPMF U (iidXor d) iidBoolMeasure hU
        (measurable_iidXor d).aemeasurable hs u).toReal).negMulLog = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hne_ut : u ≠ ut := (Finset.mem_erase.mp hu).1
    have hne_uf : u ≠ uf := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    rw [hprob u, ite_eq_right (not_or.mpr ⟨hne_uf, hne_ut⟩), Real.negMulLog_zero]
  rw [hzero, add_zero, hprob uf, ite_eq_left (Or.inl rfl), hprob ut, ite_eq_left (Or.inr rfl),
    negMulLog_half]
  ring

/-- **Supplementary unconstrained-state erratum to `lemma:joint_entropy_bound`
(`eq:joint_entropy_bound`, lines 458–468, 865–873)**: when the conditioning state `S_t` is
left as an arbitrary measurable function (not restricted to the standing §3.1/§3.3 masked-sequence
state `M_t = X_U`), the bound already fails on the i.i.d. uniform `Bool` VLMC (`L = 1`,
`IsFastMixingVLMC`): for `I_d = {1, 1 + d}` (`d ≥ 1`) and `S_t = xor X_1 X_{1+d}`,
`entropyGap = Real.log 2 > 0` for every `d ≥ 1`. For the genuine on-model counterexample where
`S_t = X_U` obeys the standing §3.1/§3.3 definition, see
`erratum_joint_entropy_bound_masked_state`. -/
theorem erratum_joint_entropy_bound_unconstrained_state :
    let X : ℤ → (ℤ → Bool) → Bool := fun t ω ↦ ω t
    IsFastMixingVLMC X iidBoolMeasure 1 ∧
      ∀ (d : ℕ), 1 ≤ d →
        let I_d : Finset ℤ := {1, 1 + (d : ℤ)}
        let S_t : (ℤ → Bool) → Bool := fun ω ↦ Bool.xor (ω 1) (ω (1 + (d : ℤ)))
        (∀ i₁ ∈ I_d, ∀ i₂ ∈ I_d, i₁ ≠ i₂ → d ≤ Int.natAbs (i₁ - i₂)) ∧
        entropyGap X iidBoolMeasure I_d S_t = Real.log 2 ∧
        condEntropyRVReal (coordBlock X I_d) S_t iidBoolMeasure <
          (∑ i ∈ I_d, condEntropyRVReal (X i) S_t iidBoolMeasure) - Real.log 2 / 2 := by
  intro X
  refine ⟨isFastMixingVLMC_iidBoolMeasure, fun d hd ↦ ?_⟩
  dsimp only
  have hne : (1 : ℤ) ≠ 1 + (d : ℤ) := by omega
  have hsep : ∀ i₁ ∈ ({1, 1 + (d : ℤ)} : Finset ℤ),
      ∀ i₂ ∈ ({1, 1 + (d : ℤ)} : Finset ℤ), i₁ ≠ i₂ → d ≤ Int.natAbs (i₁ - i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne12
    rcases Finset.mem_insert.mp hi₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hi₂ with rfl | h2
    · exact False.elim (hne12 rfl)
    · rw [Finset.mem_singleton.mp h2]; omega
    · rw [Finset.mem_singleton.mp h1]; omega
    · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne12
      exact False.elim (hne12 rfl)
  have hS_eq : (fun ω : ℤ → Bool ↦ Bool.xor (ω 1) (ω (1 + (d : ℤ)))) = iidXor d := rfl
  have hsum : ∑ i ∈ ({1, 1 + (d : ℤ)} : Finset ℤ),
      condEntropyRVReal (X i) (iidXor d) iidBoolMeasure = 2 * Real.log 2 := by
    rw [Finset.sum_pair hne, iid_condEntropy_coord d hd 1 (Or.inl rfl),
      iid_condEntropy_coord d hd (1 + (d : ℤ)) (Or.inr rfl)]
    ring
  have hjoint : condEntropyRVReal (coordBlock X {1, 1 + (d : ℤ)}) (iidXor d) iidBoolMeasure =
      Real.log 2 := iid_condEntropy_pair d hd
  have hgap : entropyGap X iidBoolMeasure {1, 1 + (d : ℤ)} (iidXor d) = Real.log 2 := by
    rw [entropyGap_def, hsum, hjoint]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hsep, hgap, ?_⟩
  rw [hS_eq, hjoint, hsum]
  linarith

end UnconstrainedStateErratum

/-! ### 2b. On-Model Counterexample to `lemma:joint_entropy_bound` (`S_t = M_t = X_U`) -/

section MaskedStateErratum

/-- **On-model erratum to `lemma:joint_entropy_bound` (`eq:joint_entropy_bound`, lines 458–468,
865–873)**: under the standing §3.1/§3.3 masked-sequence definition `S_t = M_t = X_U` (`U`
disjoint from `I_t`), omitting a separation or past-ordering constraint between `U` and `I_t`
causes the bound to fail on the stationary, primitive, order-2 VLMC `xor2VLMCMeasure` over
`Bool × Bool` (`Xor2Witness.lean`). For every `n ≥ 1` and any revealed prefix `U₀ ⊆ (-∞, 0]`,
`I_n = {3, 2n + 3}` has pairwise separation `2n`, `U_n = U₀ ∪ {4, 6, ..., 2n + 2}` is disjoint
from `I_n`, and `entropyGap = Real.log 2 > 0`, violating `ε = Real.log 2 / 2` uniformly in `n`. -/
theorem erratum_joint_entropy_bound_masked_state :
    let X : ℤ → (ℤ → Bool × Bool) → Bool × Bool := fun t ω ↦ ω t
    IsFastMixingVLMC X xor2VLMCMeasure 2 ∧
      ∀ (n : ℕ) (U₀ : Finset ℤ), 1 ≤ n → (∀ p ∈ U₀, p ≤ 0) →
        let I_n : Finset ℤ := {3, 2 * (n : ℤ) + 3}
        let U_n : Finset ℤ := U₀ ∪ (Finset.Icc 2 (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ))
        Disjoint I_n U_n ∧
        (∀ i₁ ∈ I_n, ∀ i₂ ∈ I_n, i₁ ≠ i₂ → 2 * n ≤ Int.natAbs (i₁ - i₂)) ∧
        entropyGap X xor2VLMCMeasure I_n (coordBlock X U_n) = Real.log 2 ∧
        condEntropyRVReal (coordBlock X I_n) (coordBlock X U_n) xor2VLMCMeasure <
          (∑ i ∈ I_n, condEntropyRVReal (X i) (coordBlock X U_n) xor2VLMCMeasure) -
            Real.log 2 / 2 := by
  intro X
  refine ⟨isFastMixingVLMC_xor2VLMCMeasure, fun n U₀ hn hU₀ ↦ ?_⟩
  dsimp only
  let I_n : Finset ℤ := {3, 2 * (n : ℤ) + 3}
  let U_n : Finset ℤ := U₀ ∪ (Finset.Icc 2 (n + 1)).image (fun k : ℕ ↦ 2 * (k : ℤ))
  have hne_3 : (3 : ℤ) ≠ 2 * (n : ℤ) + 3 := by omega
  have h1_mem : (3 : ℤ) ∈ I_n := Finset.mem_insert_self _ _
  have h2_mem : (2 * (n : ℤ) + 3) ∈ I_n := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hdisj : Disjoint I_n U_n := by
    rw [Finset.disjoint_left]
    intro x hxI hxU
    have hxI' : x = 3 ∨ x = 2 * (n : ℤ) + 3 := by simpa [I_n] using hxI
    rcases Finset.mem_union.mp hxU with hxU₀ | hxEv
    · have := hU₀ x hxU₀; omega
    · rcases Finset.mem_image.mp hxEv with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      omega
  have hsep : ∀ i₁ ∈ I_n, ∀ i₂ ∈ I_n, i₁ ≠ i₂ → 2 * n ≤ Int.natAbs (i₁ - i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne
    have hi₁' : i₁ = 3 ∨ i₁ = 2 * (n : ℤ) + 3 := by simpa [I_n] using hi₁
    have hi₂' : i₂ = 3 ∨ i₂ = 2 * (n : ℤ) + 3 := by simpa [I_n] using hi₂
    rcases hi₁' with rfl | rfl <;> rcases hi₂' with rfl | rfl <;> omega
  obtain ⟨hjoint, hsingle⟩ := xor2_condEntropies_eq n U₀ hn hU₀
  have hsum : ∑ i ∈ I_n, condEntropyRVReal (X i) (coordBlock X U_n) xor2VLMCMeasure =
      4 * Real.log 2 := by
    rw [Finset.sum_pair hne_3, hsingle 3 h1_mem, hsingle (2 * (n : ℤ) + 3) h2_mem]
    ring
  have hgap : entropyGap X xor2VLMCMeasure I_n (coordBlock X U_n) = Real.log 2 := by
    rw [entropyGap_def, hsum, hjoint]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hdisj, hsep, hgap, ?_⟩
  rw [hjoint, hsum]
  linarith

end MaskedStateErratum

/-! ### 3. Counterexample: Realization-Wise MI Decay (`app:joint_entropy_restate_proof`, l. 876) -/

section RealizationWiseErratum

/-- **Erratum to `app:joint_entropy_restate_proof` (line 876)**: under the stationary, primitive,
order-2 VLMC `channel4Measure`, for every `n : ℕ`, the tokens `X_1` and `X_{2n + 3}` have
pairwise separation `2n + 2`, and the disjoint (adjacent) even-position revealed-context event
`evenCtxEvent n` (`S_{U_n} = 0` at `U_n = evenCtxIndices n = {2, 4, ..., 2(n+1)}`, where `2` sits
at distance `1` from `1` and `2n + 2` sits at distance `1` from `2n + 3`) has positive probability
while keeping `I(X_1; X_{2n+3} | S_{U_n} = 0)` uniformly bounded below by a fixed constant
`δ > 0` independent of `n`. -/
theorem erratum_realization_wise_mi_bound :
    let X : ℤ → (ℤ → Fin 4) → Fin 4 := fun t ω ↦ ω t
    IsFastMixingVLMC X channel4Measure 2 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
        channel4Measure (evenCtxEvent n) ≠ 0 ∧
          δ ≤ (mutualInfoRV (X 1) (X (2 * (n : ℤ) + 3))
            (channel4Measure[| evenCtxEvent n])).toReal := by
  intro X
  let denom : ℝ := ∑ x₀ : Fin 4, channel4Stationary (pairVec x₀ 0)
  have hdenom_pos : 0 < denom :=
    Finset.sum_pos (fun x₀ _ ↦ channel4Stationary_pos (pairVec x₀ 0)) Finset.univ_nonempty
  let c₁ : ℝ := channel4Stationary (pairVec 1 0) / denom
  let c₂ : ℝ := channel4Stationary (pairVec 2 0) / denom
  have hc₁_pos : 0 < c₁ := div_pos (channel4Stationary_pos _) hdenom_pos
  have hc₂_pos : 0 < c₂ := div_pos (channel4Stationary_pos _) hdenom_pos
  let δ : ℝ := 2 * (c₁ * c₂) ^ 2
  have hδ_pos : 0 < δ := by positivity
  refine ⟨isFastMixingVLMC_channel4Measure, δ, hδ_pos, fun n ↦ ?_⟩
  have hev_real : channel4Measure.real (evenCtxEvent n) = denom * (1 / 4 : ℝ) ^ n :=
    channel4_even_prob n
  have hev_pos : 0 < channel4Measure.real (evenCtxEvent n) := by
    rw [hev_real]; positivity
  have hev_ne : channel4Measure (evenCtxEvent n) ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hev_pos
    exact lt_irrefl 0 hev_pos
  refine ⟨hev_ne, ?_⟩
  let Q : Measure (ℤ → Fin 4) := channel4Measure[| evenCtxEvent n]
  have hQ_prob : IsProbabilityMeasure Q := cond_isProbabilityMeasure hev_ne
  have hm_ev : MeasurableSet (evenCtxEvent n) := measurableSet_evenCtxEvent n
  have hQ_real : ∀ A : Set (ℤ → Fin 4),
      Q.real A = channel4Measure.real (evenCtxEvent n ∩ A) /
        channel4Measure.real (evenCtxEvent n) := fun A ↦ by
    rw [Measure.real, Measure.real, Measure.real,
      cond_apply hm_ev channel4Measure A, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul]
  have hpow_ne : (1 / 4 : ℝ) ^ n ≠ 0 := by positivity
  have hQ_11 : Q.real {ω | X 1 ω = 1 ∧ X (2 * (n : ℤ) + 3) ω = 1} = c₁ := by
    rw [hQ_real]
    have heq : evenCtxEvent n ∩ {ω : ℤ → Fin 4 | X 1 ω = 1 ∧ X (2 * (n : ℤ) + 3) ω = 1} =
        {ω : ℤ → Fin 4 | ω 1 = 1 ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = 1} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, X]; tauto
    rw [heq, channel4_good_end_prob n (Or.inl rfl), hev_real]
    dsimp only [c₁]
    field_simp [hdenom_pos.ne', hpow_ne]
  have hQ_22 : Q.real {ω | X 1 ω = 2 ∧ X (2 * (n : ℤ) + 3) ω = 2} = c₂ := by
    rw [hQ_real]
    have heq : evenCtxEvent n ∩ {ω : ℤ → Fin 4 | X 1 ω = 2 ∧ X (2 * (n : ℤ) + 3) ω = 2} =
        {ω : ℤ → Fin 4 | ω 1 = 2 ∧ ω ∈ evenCtxEvent n ∧ ω (2 * (n : ℤ) + 3) = 2} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, X]; tauto
    rw [heq, channel4_good_end_prob n (Or.inr rfl), hev_real]
    dsimp only [c₂]
    field_simp [hdenom_pos.ne', hpow_ne]
  have hQ_1 : Q.real {ω | X 1 ω = 1} = c₁ := by
    rw [hQ_real]
    have heq : evenCtxEvent n ∩ {ω : ℤ → Fin 4 | X 1 ω = 1} =
        {ω : ℤ → Fin 4 | ω 1 = 1 ∧ ω ∈ evenCtxEvent n} := by
      ext ω; simp [X, and_comm]
    rw [heq, channel4_start_even_prob n 1, hev_real]
    dsimp only [c₁]
    field_simp [hdenom_pos.ne', hpow_ne]
  have hm1 : Measurable (X 1) := measurable_pi_apply 1
  have hm2 : Measurable (X (2 * (n : ℤ) + 3)) := measurable_pi_apply (2 * (n : ℤ) + 3)
  have hm12 : Measurable (fun ω ↦ (X 1 ω, X (2 * (n : ℤ) + 3) ω)) := hm1.prodMk hm2
  let μ : Measure (Fin 4 × Fin 4) := Q.map (fun ω ↦ (X 1 ω, X (2 * (n : ℤ) + 3) ω))
  let ν : Measure (Fin 4 × Fin 4) := μ.fst.prod μ.snd
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hm12 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hμ_11 : μ.real {((1 : Fin 4), (1 : Fin 4))} = c₁ := by
    have hpre : (fun ω ↦ (X 1 ω, X (2 * (n : ℤ) + 3) ω)) ⁻¹' {((1 : Fin 4), (1 : Fin 4))} =
        {ω | X 1 ω = 1 ∧ X (2 * (n : ℤ) + 3) ω = 1} := by
      ext ω; simp [Prod.ext_iff]
    rw [Measure.real, Measure.map_apply hm12 (measurableSet_singleton _), hpre]
    exact hQ_11
  have hν_11 : ν.real {((1 : Fin 4), (1 : Fin 4))} =
      Q.real {ω | X 1 ω = 1} * Q.real {ω | X (2 * (n : ℤ) + 3) ω = 1} := by
    have hs : ({((1 : Fin 4), (1 : Fin 4))} : Set (Fin 4 × Fin 4)) = {1} ×ˢ {1} := by
      ext ⟨a, b⟩; simp [Prod.ext_iff]
    have hpre1 : (fun ω ↦ (X 1 ω, X (2 * (n : ℤ) + 3) ω)) ⁻¹' (Prod.fst ⁻¹' {(1 : Fin 4)}) =
        {ω | X 1 ω = 1} := by ext ω; simp
    have hpre2 : (fun ω ↦ (X 1 ω, X (2 * (n : ℤ) + 3) ω)) ⁻¹' (Prod.snd ⁻¹' {(1 : Fin 4)}) =
        {ω | X (2 * (n : ℤ) + 3) ω = 1} := by ext ω; simp
    rw [Measure.real, hs, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.fst_apply (measurableSet_singleton 1),
      Measure.snd_apply (measurableSet_singleton 1),
      Measure.map_apply hm12 ((measurableSet_singleton 1).preimage measurable_fst),
      Measure.map_apply hm12 ((measurableSet_singleton 1).preimage measurable_snd),
      hpre1, hpre2]
    rfl
  have hQ_end2 : c₂ ≤ Q.real {ω | X (2 * (n : ℤ) + 3) ω = 2} := by
    rw [← hQ_22]
    exact measureReal_mono (fun ω h ↦ h.2)
  have hQ_end1 : Q.real {ω | X (2 * (n : ℤ) + 3) ω = 1} ≤ 1 - c₂ := by
    have hdisj_e : Disjoint {ω : ℤ → Fin 4 | X (2 * (n : ℤ) + 3) ω = 1}
        {ω : ℤ → Fin 4 | X (2 * (n : ℤ) + 3) ω = 2} := by
      rw [Set.disjoint_left]; intro ω h1 h2; exact absurd (h1.symm.trans h2) (by decide)
    have hsum_le : Q.real {ω | X (2 * (n : ℤ) + 3) ω = 1} +
        Q.real {ω | X (2 * (n : ℤ) + 3) ω = 2} ≤ 1 := by
      rw [← measureReal_union hdisj_e (by
        have heq : {ω : ℤ → Fin 4 | X (2 * (n : ℤ) + 3) ω = 2} =
            (X (2 * (n : ℤ) + 3)) ⁻¹' {2} := by ext ω; simp
        rw [heq]; exact hm2 (measurableSet_singleton 2))]
      have h1 : Q.real ({ω : ℤ → Fin 4 | X (2 * (n : ℤ) + 3) ω = 1} ∪
          {ω : ℤ → Fin 4 | X (2 * (n : ℤ) + 3) ω = 2}) ≤ Q.real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      have huniv : Q.real Set.univ = 1 := by simp [Measure.real]
      linarith
    linarith
  have hdiff : c₁ * c₂ ≤ μ.real {((1 : Fin 4), (1 : Fin 4))} -
      ν.real {((1 : Fin 4), (1 : Fin 4))} := by
    rw [hμ_11, hν_11, hQ_1]
    nlinarith [mul_le_mul_of_nonneg_left hQ_end1 hc₁_pos.le]
  have hnn : 0 ≤ c₁ * c₂ := by positivity
  have hmul_sq : (c₁ * c₂) ^ 2 ≤ (μ.real {((1 : Fin 4), (1 : Fin 4))} -
      ν.real {((1 : Fin 4), (1 : Fin 4))}) ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self hnn hdiff
  have hsq_le : δ ≤ 2 * (μ.real {((1 : Fin 4), (1 : Fin 4))} -
      ν.real {((1 : Fin 4), (1 : Fin 4))}) ^ 2 := by
    dsimp only [δ]
    nlinarith
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν)
    (measurableSet_singleton ((1 : Fin 4), (1 : Fin 4)))
  have hne_top : mutualInfoRV (X 1) (X (2 * (n : ℤ) + 3)) Q ≠ ∞ := by
    rw [mutualInfoRV_def]
    exact mutualInfo_ne_top_of_fintype _
  rw [mutualInfoRV_def, mutualInfo_def] at hne_top ⊢
  exact hsq_le.trans (by
    have hto := ENNReal.toReal_mono hne_top hpinsker
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto)

end RealizationWiseErratum

end Papers.arxiv_2506_19037

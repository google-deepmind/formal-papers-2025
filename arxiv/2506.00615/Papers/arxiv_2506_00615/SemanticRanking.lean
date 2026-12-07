module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreu Ballus Santacana, "An Incremental
   Framework for Topological Dialogue Semantics: Efficient Reasoning in Discrete Spaces",
   arXiv:2506.00615 (v2), https://arxiv.org/abs/2506.00615v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.WeightedPerplexity
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2506_00615.IncrementalAlgorithm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Semantic Ranking and Probabilistic Extensions

This module formalizes Section 7 (and the semantic ranking portion of Appendix A.2) of
Andreu Ballús Santacana, *"An Incremental Framework for Topological Dialogue Semantics:
Efficient Reasoning in Discrete Spaces"* (`arXiv:2506.00615v2`), stated directly on the canonical
shared carriers `PMF`, `ProbabilityTheory.IsProbDist`, and `InformationTheory.surprisal`.

## Main declarations

* `Papers.arxiv_2506_00615.setProb`, `Papers.arxiv_2506_00615.formulaProb`: the probability
  $\mu(S) = \sum_{x \in S} \mu(x)$ of a subset $S \subseteq X$ and $\mu(\nu(\phi))$ of a formula
  $\phi$ for a discrete probability mass function `μ : PMF X` (bridged to real-valued distributions
  `ProbabilityTheory.IsProbDist` via `setProb_toPMF`).
* `Papers.arxiv_2506_00615.consistentWorlds`: the set of worlds $W_A = \bigcap_{i \in A} S_i$
  consistent with a subset of asserted utterances $A$.
* `Papers.arxiv_2506_00615.setImprobability`, `Papers.arxiv_2506_00615.improbability`: the
  improbability (surprisal) ranking function $-\log \mu(\nu(\psi))$ defined via
  `InformationTheory.surprisal`.
* `Papers.arxiv_2506_00615.improbability_le_of_entails`,
  `Papers.arxiv_2506_00615.improbability_eq_of_interp_eq_consistentWorlds`: bounds and
  maximality of consequence improbability among logical consequences of asserted utterances.
* `Papers.arxiv_2506_00615.exampleWeight`, `Papers.arxiv_2506_00615.isProbDist_exampleWeight`,
  `Papers.arxiv_2506_00615.examplePMF`, `Papers.arxiv_2506_00615.examplePsi1`,
  `Papers.arxiv_2506_00615.examplePsi2`, `Papers.arxiv_2506_00615.examplePsi3`,
  `Papers.arxiv_2506_00615.examplePMF_improbability_psi1_approx`,
  `Papers.arxiv_2506_00615.examplePMF_improbability_psi2_approx`,
  `Papers.arxiv_2506_00615.examplePMF_improbability_strict_ranking`: full verification of the
  worked probabilistic consequence-ranking example on $X = \{1, 2, 3\}$ with $\mu(1) = 0.2$,
  $\mu(2) = 0.5$, $\mu(3) = 0.3$.

## Source correspondence

* Section 7.1: `setProb`, `setProb_eq_sum`, `setProb_toPMF`, `formulaProb`,
  `setProb_nonneg`, `setProb_le_one`, `setProb_mono`, `setProb_compl`, `formulaProb_not`.
* Section 7.2: `consistentWorlds`, `entails_utteranceSet_iff_consistentWorlds_subset`,
  `setImprobability`, `improbability`, `setImprobability_nonneg`, `setImprobability_eq_zero_iff`,
  `setImprobability_anti`, `setImprobability_lt_of_lt`, `improbability_le_of_entails`,
  `improbability_eq_of_interp_eq_consistentWorlds`.
* Section 7.3, Section 7.4, and Appendix A.2: `exampleWeight`, `isProbDist_exampleWeight`,
  `examplePMF`, `consistentWorlds_example_zero_one`, `examplePsi1`, `examplePsi2`, `examplePsi3`,
  `example_entails_psi1_psi2_psi3`, `examplePMF_formulaProb_psi1`, `examplePMF_formulaProb_psi2`,
  `examplePMF_formulaProb_psi3`, `examplePMF_improbability_psi1`, `examplePMF_improbability_psi2`,
  `examplePMF_improbability_psi3`, `examplePMF_improbability_psi1_approx`,
  `examplePMF_improbability_psi2_approx`, `examplePMF_improbability_strict_ranking`,
  `examplePMF_improbability_le_psi1_of_entails`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

namespace Papers.arxiv_2506_00615

/-! ### Consistent Worlds for Asserted Utterances -/

section ConsistentWorlds

variable {P X I : Type*}

/-- The set of worlds $W_\sigma = \bigcap_{i \in \sigma} S_i$ consistent with a finite subset of
asserted dialogue utterances $\sigma \subseteq I$. -/
def consistentWorlds (A : SemanticAtlas P X) (U : I → Formula P) (σ : Finset I) : Set X :=
  simplexInter (A.utteranceFamily U) σ

theorem consistentWorlds_def (A : SemanticAtlas P X) (U : I → Formula P) (σ : Finset I) :
    consistentWorlds A U σ = simplexInter (A.utteranceFamily U) σ := by
  rfl

/-- A formula $\psi$ is a logical consequence of the asserted utterances $\sigma$ if and only if
$W_\sigma \subseteq \nu(\psi)$. -/
theorem entails_utteranceSet_iff_consistentWorlds_subset
    (A : SemanticAtlas P X) (U : I → Formula P) (σ : Finset I) (ψ : Formula P) :
    A.Entails (utteranceSet U σ) ψ ↔ consistentWorlds A U σ ⊆ A.interp ψ := by
  exact entails_utteranceSet_iff_simplexInter_subset A U σ ψ

end ConsistentWorlds

/-! ### Probability Measures and Improbability Ranking on Semantic Spaces -/

section ProbabilityRanking

variable {P X I : Type*}

/-- The real-valued probability $\mu(S)$ of a semantic subset $S \subseteq X$ under a discrete
probability mass function `μ : PMF X`. -/
noncomputable def setProb (μ : PMF X) (S : Set X) : ℝ :=
  (μ.toOuterMeasure S).toReal

theorem setProb_def (μ : PMF X) (S : Set X) :
    setProb μ S = (μ.toOuterMeasure S).toReal := by
  rfl

/-- Over a finite semantic space $X$, `setProb μ S` equals the finite sum
$\sum_{x \in S} \mu(x)$ of the real-valued probability distribution `μ.toProbDist`. -/
theorem setProb_eq_sum [Fintype X] (μ : PMF X) (S : Set X) :
    setProb μ S = by
      classical
      exact ∑ x ∈ Finset.univ.filter (· ∈ S), μ.toProbDist x := by
  classical
  rw [setProb_def, PMF.toOuterMeasure_apply, tsum_fintype]
  have hne : ∀ x : X, S.indicator μ x ≠ ⊤ := by
    intro x
    by_cases hx : x ∈ S
    · simp [hx, μ.apply_ne_top x]
    · simp [hx]
  rw [ENNReal.toReal_sum (fun x _ ↦ hne x), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · simp [hx, PMF.toProbDist_apply]
  · simp [hx]

/-- For any real-valued probability distribution $p : X \to [0, 1]$ with $\sum_{x \in X} p(x) = 1$
(`ProbabilityTheory.IsProbDist p`), the subset probability of its canonical `PMF` equals
$\sum_{x \in S} p(x)$. -/
theorem setProb_toPMF [Fintype X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) (S : Set X) :
    setProb hp.toPMF S = by
      classical
      exact ∑ x ∈ Finset.univ.filter (· ∈ S), p x := by
  classical
  rw [setProb_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toProbDist_apply, hp.toReal_toPMF_apply]

/-- The probability $\mu(\nu(\phi))$ that a formula $\phi$ holds in a semantic atlas $A$ under
`μ : PMF X`. -/
noncomputable def formulaProb (μ : PMF X) (A : SemanticAtlas P X) (φ : Formula P) : ℝ :=
  setProb μ (A.interp φ)

theorem formulaProb_def (μ : PMF X) (A : SemanticAtlas P X) (φ : Formula P) :
    formulaProb μ A φ = setProb μ (A.interp φ) := by
  rfl

@[simp]
theorem setProb_empty (μ : PMF X) :
    setProb μ ∅ = 0 := by
  simp [setProb_def]

@[simp]
theorem setProb_univ (μ : PMF X) :
    setProb μ Set.univ = 1 := by
  rw [setProb_def, PMF.toOuterMeasure_apply]
  simp [μ.tsum_coe]

@[simp]
theorem setProb_singleton (μ : PMF X) (x : X) :
    setProb μ {x} = μ.toProbDist x := by
  rw [setProb_def, PMF.toOuterMeasure_apply_singleton, PMF.toProbDist_apply]

/-- Set probabilities are nonnegative: $0 \le \mu(S)$. -/
theorem setProb_nonneg (μ : PMF X) (S : Set X) :
    0 ≤ setProb μ S := by
  exact ENNReal.toReal_nonneg

/-- Set probabilities are at most $1$: $\mu(S) \le 1$. -/
theorem setProb_le_one (μ : PMF X) (S : Set X) :
    setProb μ S ≤ 1 := by
  have hle : μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ :=
    μ.toOuterMeasure.mono (Set.subset_univ S)
  have huniv : μ.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simp [μ.tsum_coe]
  rw [huniv] at hle
  rw [setProb_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- Set probability is monotonic with respect to set inclusion:
$S \subseteq T \implies \mu(S) \le \mu(T)$. -/
theorem setProb_mono (μ : PMF X) {S T : Set X} (hST : S ⊆ T) :
    setProb μ S ≤ setProb μ T := by
  have hle : μ.toOuterMeasure S ≤ μ.toOuterMeasure T := μ.toOuterMeasure.mono hST
  have hTne : μ.toOuterMeasure T ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact μ.tsum_coe_indicator_ne_top T
  exact ENNReal.toReal_mono hTne hle

/-- Complement rule for set probabilities: $\mu(X \setminus S) = 1 - \mu(S)$. -/
theorem setProb_compl (μ : PMF X) (S : Set X) :
    setProb μ Sᶜ = 1 - setProb μ S := by
  have hadd : μ.toOuterMeasure S + μ.toOuterMeasure Sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have hfun : (fun x ↦ S.indicator μ x + Sᶜ.indicator μ x) = ⇑μ := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [hfun, μ.tsum_coe]
  have hS : μ.toOuterMeasure S ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact μ.tsum_coe_indicator_ne_top S
  have hSc : μ.toOuterMeasure Sᶜ ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact μ.tsum_coe_indicator_ne_top Sᶜ
  have hreal : setProb μ S + setProb μ Sᶜ = 1 := by
    rw [setProb_def, setProb_def, ← ENNReal.toReal_add hS hSc, hadd, ENNReal.toReal_one]
  linarith

/-- Formula probabilities are nonnegative. -/
theorem formulaProb_nonneg (μ : PMF X) (A : SemanticAtlas P X) (φ : Formula P) :
    0 ≤ formulaProb μ A φ := by
  exact setProb_nonneg μ (A.interp φ)

/-- Formula probabilities are bounded above by $1$. -/
theorem formulaProb_le_one (μ : PMF X) (A : SemanticAtlas P X) (φ : Formula P) :
    formulaProb μ A φ ≤ 1 := by
  exact setProb_le_one μ (A.interp φ)

/-- The probability of a negated formula is $\mu(\nu(\neg \phi)) = 1 - \mu(\nu(\phi))$. -/
@[simp]
theorem formulaProb_not (μ : PMF X) (A : SemanticAtlas P X) (φ : Formula P) :
    formulaProb μ A (.not φ) = 1 - formulaProb μ A φ := by
  rw [formulaProb_def, A.interp_not, setProb_compl, ← formulaProb_def]

/-- The improbability (information content / surprisal) $-\log \mu(S)$ of a subset
$S \subseteq X$, defined via `InformationTheory.surprisal`. -/
noncomputable def setImprobability (μ : PMF X) (S : Set X) : ℝ :=
  InformationTheory.surprisal (setProb μ S)

theorem setImprobability_def (μ : PMF X) (S : Set X) :
    setImprobability μ S = InformationTheory.surprisal (setProb μ S) := by
  rfl

theorem setImprobability_eq_neg_log (μ : PMF X) (S : Set X) :
    setImprobability μ S = -Real.log (setProb μ S) := by
  rw [setImprobability_def, InformationTheory.surprisal_def]

/-- The improbability ranking function $-\log \mu(\nu(\psi))$ of a formula $\psi$ in a semantic
atlas $A$. -/
noncomputable def improbability (μ : PMF X) (A : SemanticAtlas P X) (ψ : Formula P) : ℝ :=
  InformationTheory.surprisal (formulaProb μ A ψ)

theorem improbability_def (μ : PMF X) (A : SemanticAtlas P X) (ψ : Formula P) :
    improbability μ A ψ = InformationTheory.surprisal (formulaProb μ A ψ) := by
  rfl

theorem improbability_eq_neg_log (μ : PMF X) (A : SemanticAtlas P X) (ψ : Formula P) :
    improbability μ A ψ = -Real.log (formulaProb μ A ψ) := by
  rw [improbability_def, InformationTheory.surprisal_def]

theorem improbability_eq_setImprobability (μ : PMF X) (A : SemanticAtlas P X) (ψ : Formula P) :
    improbability μ A ψ = setImprobability μ (A.interp ψ) := by
  rfl

@[simp]
theorem setImprobability_univ (μ : PMF X) :
    setImprobability μ Set.univ = 0 := by
  rw [setImprobability_def, setProb_univ, InformationTheory.surprisal_one]

/-- For any subset $S \subseteq X$ with positive probability $\mu(S) > 0$, its improbability
$-\log \mu(S)$ is nonnegative. -/
theorem setImprobability_nonneg (μ : PMF X) {S : Set X} (hpos : 0 < setProb μ S) :
    0 ≤ setImprobability μ S := by
  rw [setImprobability_def]
  exact InformationTheory.surprisal_nonneg hpos (setProb_le_one μ S)

/-- For any subset $S \subseteq X$ with positive probability $\mu(S) > 0$, its improbability
$-\log \mu(S)$ is zero if and only if $\mu(S) = 1$. -/
theorem setImprobability_eq_zero_iff (μ : PMF X) {S : Set X} (hpos : 0 < setProb μ S) :
    setImprobability μ S = 0 ↔ setProb μ S = 1 := by
  rw [setImprobability_def]
  exact InformationTheory.surprisal_eq_zero_iff hpos

/-- Improbability is antitone with respect to set inclusion on positive-probability events: if
$S \subseteq T$ and $\mu(S) > 0$, then $-\log \mu(T) \le -\log \mu(S)$. -/
theorem setImprobability_anti (μ : PMF X) {S T : Set X}
    (hS : 0 < setProb μ S) (hST : S ⊆ T) :
    setImprobability μ T ≤ setImprobability μ S := by
  have hmono : setProb μ S ≤ setProb μ T := setProb_mono μ hST
  have hT : 0 < setProb μ T := lt_of_lt_of_le hS hmono
  rw [setImprobability_def, setImprobability_def,
    InformationTheory.surprisal_le_surprisal_iff hT hS]
  exact hmono

/-- Strictly less probable events have strictly higher improbability: if
$0 < \mu(S) < \mu(T)$, then $-\log \mu(T) < -\log \mu(S)$. -/
theorem setImprobability_lt_of_lt (μ : PMF X) {S T : Set X}
    (hS : 0 < setProb μ S) (hST : setProb μ S < setProb μ T) :
    setImprobability μ T < setImprobability μ S := by
  have hT : 0 < setProb μ T := lt_trans hS hST
  rw [setImprobability_def, setImprobability_def,
    InformationTheory.surprisal_lt_surprisal_iff hT hS]
  exact hST

/-- Every logical consequence $\psi$ of an asserted utterance set $\sigma$ with $\mu(W_\sigma) > 0$
has nonnegative improbability bounded above by $-\log \mu(W_\sigma)$. -/
theorem improbability_le_of_entails (μ : PMF X) (A : SemanticAtlas P X)
    (U : I → Formula P) {σ : Finset I} {ψ : Formula P}
    (hW : 0 < setProb μ (consistentWorlds A U σ))
    (hent : A.Entails (utteranceSet U σ) ψ) :
    0 ≤ improbability μ A ψ ∧
      improbability μ A ψ ≤ setImprobability μ (consistentWorlds A U σ) := by
  have hsub : consistentWorlds A U σ ⊆ A.interp ψ :=
    (entails_utteranceSet_iff_consistentWorlds_subset A U σ ψ).mp hent
  have hψ_pos : 0 < setProb μ (A.interp ψ) :=
    lt_of_lt_of_le hW (setProb_mono μ hsub)
  exact ⟨setImprobability_nonneg μ hψ_pos, setImprobability_anti μ hW hsub⟩

/-- A consequence $\psi$ whose interpretation coincides with the consistent world set $W_\sigma$
achieves the maximum possible improbability $-\log \mu(W_\sigma)$. -/
theorem improbability_eq_of_interp_eq_consistentWorlds (μ : PMF X)
    (A : SemanticAtlas P X) (U : I → Formula P) (σ : Finset I) {ψ : Formula P}
    (hEq : A.interp ψ = consistentWorlds A U σ) :
    improbability μ A ψ = setImprobability μ (consistentWorlds A U σ) := by
  rw [improbability_eq_setImprobability, hEq]

end ProbabilityRanking

/-! ### Worked Probabilistic Consequence-Ranking Example on $X = \{1, 2, 3\}$ -/

/-- The world weights on $X = \{1, 2, 3\}$ (`Fin 3`): $\mu(1) = 0.2 = 1/5$,
$\mu(2) = 0.5 = 1/2$, $\mu(3) = 0.3 = 3/10$. -/
noncomputable def exampleWeight : Fin 3 → ℝ
  | 0 => 1 / 5
  | 1 => 1 / 2
  | 2 => 3 / 10

theorem exampleWeight_def (x : Fin 3) :
    exampleWeight x =
      match x with
      | 0 => 1 / 5
      | 1 => 1 / 2
      | 2 => 3 / 10 := by
  fin_cases x <;> rfl

/-- `exampleWeight` is a valid real-valued probability distribution (`ProbabilityTheory.IsProbDist`)
on `Fin 3`. -/
theorem isProbDist_exampleWeight :
    ProbabilityTheory.IsProbDist exampleWeight := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · fin_cases x <;> norm_num [exampleWeight_def]
  · rw [Fin.sum_univ_three]
    norm_num [exampleWeight_def]

/-- The canonical `PMF (Fin 3)` induced by `exampleWeight`. -/
noncomputable def examplePMF : PMF (Fin 3) :=
  isProbDist_exampleWeight.toPMF

theorem examplePMF_def :
    examplePMF = isProbDist_exampleWeight.toPMF := by
  rfl

/-- The set of worlds consistent with $A = \{0, 1\}$ (utterances $U_1$ and $U_2$) is
$W_A = S_1 \cap S_2 = \{1\}$ (world $2$). -/
theorem consistentWorlds_example_zero_one :
    consistentWorlds exampleAtlas exampleUtterances {0, 1} = {1} := by
  rw [consistentWorlds_def, ← exampleFamily_def, simplexInter_insert, simplexInter_singleton]
  exact exampleFamily_zero_inter_one

/-- First candidate consequence $\psi_1 = p \land q$. -/
def examplePsi1 : Formula ExampleAtom :=
  .and (.atom .p) (.atom .q)

/-- Second candidate consequence $\psi_2 = q$. -/
def examplePsi2 : Formula ExampleAtom :=
  .atom .q

/-- Third candidate consequence $\psi_3 = p \lor q$. -/
def examplePsi3 : Formula ExampleAtom :=
  .or (.atom .p) (.atom .q)

/-- In `exampleAtlas`, $\nu(\psi_1) = \{1\}$ (`{2}` in 1-indexed notation). -/
@[simp]
theorem exampleAtlas_interp_psi1 :
    exampleAtlas.interp examplePsi1 = {1} := by
  ext x
  fin_cases x <;> simp [examplePsi1, exampleAtlas_def, exampleValuation_def]

/-- In `exampleAtlas`, $\nu(\psi_2) = \{1, 2\}$ (`{2, 3}` in 1-indexed notation). -/
@[simp]
theorem exampleAtlas_interp_psi2 :
    exampleAtlas.interp examplePsi2 = {1, 2} := by
  simp [examplePsi2, exampleAtlas_def, exampleValuation_def]

/-- In `exampleAtlas`, $\nu(\psi_3) = X$ (`{1, 2, 3}` in 1-indexed notation). -/
@[simp]
theorem exampleAtlas_interp_psi3 :
    exampleAtlas.interp examplePsi3 = Set.univ := by
  ext x
  fin_cases x <;> simp [examplePsi3, exampleAtlas_def, exampleValuation_def]

/-- All three candidate formulas $\psi_1, \psi_2, \psi_3$ are logical consequences of the asserted
utterances $A = \{U_1, U_2\}$. -/
theorem example_entails_psi1_psi2_psi3 :
    exampleAtlas.Entails (utteranceSet exampleUtterances {0, 1}) examplePsi1 ∧
      exampleAtlas.Entails (utteranceSet exampleUtterances {0, 1}) examplePsi2 ∧
      exampleAtlas.Entails (utteranceSet exampleUtterances {0, 1}) examplePsi3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact example_entails_first_second_and
  · rw [example_entails_first_second_iff]
    simp
  · rw [example_entails_first_second_iff]
    simp

/-- $\mu(\nu(\psi_1)) = \mu(2) = 0.5 = 1 / 2$. -/
theorem examplePMF_formulaProb_psi1 :
    formulaProb examplePMF exampleAtlas examplePsi1 = 1 / 2 := by
  rw [formulaProb_def, exampleAtlas_interp_psi1, setProb_singleton, examplePMF_def,
    PMF.toProbDist_apply, isProbDist_exampleWeight.toReal_toPMF_apply]
  norm_num [exampleWeight_def]

/-- $\mu(\nu(\psi_2)) = \mu(2) + \mu(3) = 0.5 + 0.3 = 0.8 = 4 / 5$. -/
theorem examplePMF_formulaProb_psi2 :
    formulaProb examplePMF exampleAtlas examplePsi2 = 4 / 5 := by
  classical
  rw [formulaProb_def, examplePMF_def, setProb_toPMF, Finset.sum_filter, Fin.sum_univ_three]
  simp [exampleWeight_def]
  norm_num

/-- $\mu(\nu(\psi_3)) = 1$. -/
theorem examplePMF_formulaProb_psi3 :
    formulaProb examplePMF exampleAtlas examplePsi3 = 1 := by
  rw [formulaProb_def, exampleAtlas_interp_psi3, setProb_univ]

/-- $-\log \mu(\nu(\psi_1)) = -\log(1 / 2) = \log 2$. -/
theorem examplePMF_improbability_psi1 :
    improbability examplePMF exampleAtlas examplePsi1 = Real.log 2 := by
  rw [improbability_def, examplePMF_formulaProb_psi1, InformationTheory.surprisal_one_div]

/-- $-\log \mu(\nu(\psi_2)) = -\log(4 / 5) = \log(5 / 4)$. -/
theorem examplePMF_improbability_psi2 :
    improbability examplePMF exampleAtlas examplePsi2 = Real.log (5 / 4) := by
  rw [improbability_eq_neg_log, examplePMF_formulaProb_psi2, ← Real.log_inv, inv_div]

/-- $-\log \mu(\nu(\psi_3)) = -\log 1 = 0$. -/
theorem examplePMF_improbability_psi3 :
    improbability examplePMF exampleAtlas examplePsi3 = 0 := by
  rw [improbability_def, examplePMF_formulaProb_psi3, InformationTheory.surprisal_one]

/-- Numerical verification of $-\log \mu(\nu(\psi_1)) = \log 2 \approx 0.693$:
$0.693 < -\log \mu(\nu(\psi_1)) < 0.694$. -/
theorem examplePMF_improbability_psi1_approx :
    693 / 1000 < improbability examplePMF exampleAtlas examplePsi1 ∧
      improbability examplePMF exampleAtlas examplePsi1 < 694 / 1000 := by
  rw [examplePMF_improbability_psi1]
  have hgt := Real.log_two_gt_d9
  have hlt := Real.log_two_lt_d9
  constructor <;> linarith

/-- Numerical verification of $-\log \mu(\nu(\psi_2)) = \log(5 / 4) \approx 0.223$:
$0.223 < -\log \mu(\nu(\psi_2)) < 0.224$. -/
theorem examplePMF_improbability_psi2_approx :
    223 / 1000 < improbability examplePMF exampleAtlas examplePsi2 ∧
      improbability examplePMF exampleAtlas examplePsi2 < 224 / 1000 := by
  rw [examplePMF_improbability_psi2]
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound (x := (223 / 1000 : ℝ)) (n := 4)
      (by norm_num) (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hbound
    have habs := (abs_le.mp hbound).2
    norm_num [Nat.factorial] at habs
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hbound := Real.exp_bound (x := (224 / 1000 : ℝ)) (n := 4)
      (by norm_num) (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hbound
    have habs := (abs_le.mp hbound).1
    norm_num [Nat.factorial] at habs
    linarith

/-- Strict consequence ranking among $\psi_1 = p \land q$, $\psi_2 = q$, and $\psi_3 = p \lor q$:
$0 = -\log \mu(\nu(\psi_3)) < -\log \mu(\nu(\psi_2)) < -\log \mu(\nu(\psi_1))$. -/
theorem examplePMF_improbability_strict_ranking :
    improbability examplePMF exampleAtlas examplePsi3 <
        improbability examplePMF exampleAtlas examplePsi2 ∧
      improbability examplePMF exampleAtlas examplePsi2 <
        improbability examplePMF exampleAtlas examplePsi1 := by
  rw [examplePMF_improbability_psi1, examplePMF_improbability_psi2,
    examplePMF_improbability_psi3]
  constructor
  · exact Real.log_pos (by norm_num)
  · exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Every logical consequence $\psi$ of $A = \{U_1, U_2\}$ has improbability at most that of
$\psi_1 = p \land q$. -/
theorem examplePMF_improbability_le_psi1_of_entails {ψ : Formula ExampleAtom}
    (hent : exampleAtlas.Entails (utteranceSet exampleUtterances {0, 1}) ψ) :
    improbability examplePMF exampleAtlas ψ ≤
      improbability examplePMF exampleAtlas examplePsi1 := by
  have hEq : exampleAtlas.interp examplePsi1 =
      consistentWorlds exampleAtlas exampleUtterances {0, 1} := by
    rw [exampleAtlas_interp_psi1, consistentWorlds_example_zero_one]
  rw [improbability_eq_of_interp_eq_consistentWorlds examplePMF exampleAtlas exampleUtterances
    {0, 1} hEq]
  have hW : 0 < setProb examplePMF (consistentWorlds exampleAtlas exampleUtterances {0, 1}) := by
    rw [consistentWorlds_example_zero_one, setProb_singleton, examplePMF_def,
      PMF.toProbDist_apply, isProbDist_exampleWeight.toReal_toPMF_apply]
    norm_num [exampleWeight_def]
  exact (improbability_le_of_entails examplePMF exampleAtlas exampleUtterances hW hent).2

end Papers.arxiv_2506_00615

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, "A Note on Exact State
   Visit Probabilities in Two-State Markov Chains", arXiv:2502.03073 (v2),
   https://arxiv.org/abs/2502.03073. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03073.VisitFormula
public import TauCeti.Combinatorics.Enumerative.SuccessorArray
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import Papers.arxiv_2502_03073.PathEnumeration

/-!
# Exact State Visit Probabilities in Two-State Markov Chains

Measure-theoretic formalization (under standard Lean axioms) of the exact state visit
probability identities of Mohammad Taha Shah, *A Note on Exact State Visit Probabilities in
Two-State Markov Chains* (`arXiv:2502.03073v2`,
`ArticleTemplate.tex`), connecting the finite-horizon trajectory
enumeration of `Papers.arxiv_2502_03073.PathEnumeration` and the closed-form binomial sums of
`Papers.arxiv_2502_03073.VisitFormula` to the homogeneous Markov chain path law
`TauCeti.Probability.markovChainLaw`.

- **Pathwise occupation conservation and finite-prefix disintegration**: For `ω : ℕ → Fin 2` and
  `N : ℕ`, `TauCeti.visitCount ω 0 N + TauCeti.visitCount ω 1 N = N`. On `Fin (n + 1)`
  observations, the `markovChainLaw ν κ` probability of any finite trajectory set `S` disintegrates
  into the sum of products `ν.real {w 0} * ∏ i : Fin n, (κ (w i.castSucc)).real {w i.succ}`.
- **Endpoint-resolved conditional visit probabilities**: For `0 < k < N`, conditioning on the
  initial state `1` or `0` and resolving by the final state `ω (N - 1) ∈ {0, 1}` identifies the
  path-law probabilities with `condVisitSumX`, `condVisitSumY`, `condVisitSumL`, and
  `condVisitSumM`.
- **Conditional and unconditional visit probability laws**: For `1 ≤ N` and all `k : ℕ`, the
  conditional path-law probabilities under `Measure.dirac 1` and `Measure.dirac 0` equal
  `condVisitProbOne` and `condVisitProbZero`, and the unconditional law `markovChainLaw ν κ`
  satisfies the weighted mixture formula, transferred to arbitrary `ProbabilityTheory.HasLaw`
  realizations, `Matrix.rowStochastic` transition matrices, state-`0` visits, total-probability
  normalization, and the `N = 2, k = 1` specialization.
- **Concrete non-degenerate chain and counterexample**: A concrete two-state Markov chain
  `(asymmetricInitialMeasure, Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix)` with all
  probabilities strictly inside `(0, 1)` provides an intended-domain witness evaluating exact
  interior visit probabilities and separating the true `N = 8, k = 4` last-state-`0` event mass
  from the literal printed right-hand side of the displayed Section 3 example.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2502_03073`:

- **Pathwise conservation and finite-prefix disintegration**:
  - `visitCount_zero_add_visitCount_one`
  - `markovChainLaw_real_preimage_prefix`
- **Endpoint-resolved conditional visit probabilities**:
  - `markovChainLaw_dirac_one_real_visitCount_and_last_zero_eq`
  - `markovChainLaw_dirac_one_real_visitCount_and_last_one_eq`
  - `markovChainLaw_dirac_zero_real_visitCount_and_last_one_eq`
  - `markovChainLaw_dirac_zero_real_visitCount_and_last_zero_eq`
- **Conditional visit probability theorems**:
  - `markovChainLaw_dirac_one_real_visitCount_eq`
  - `markovChainLaw_dirac_zero_real_visitCount_eq`
- **Main theorem, realizations, state-`0` adaptation, normalization, and `N = 2` case**:
  - `markovChainLaw_real_visitCount_one_eq`
  - `markovChainLaw_real_visitCount_one_eq_exactVisitProb`
  - `HasLaw.real_visitCount_one_eq`
  - `markovChainLaw_toKernel_real_visitCount_one_eq`
  - `markovChainLaw_real_visitCount_zero_eq`
  - `HasLaw.real_visitCount_zero_eq`
  - `sum_range_exactVisitProb_markovChainLaw_eq_one`
  - `markovChainLaw_real_visitCount_one_two_eq`
- **Section 3 identity, concrete witness, and counterexample**:
  - `markovChainLaw_dirac_one_real_visitCount_four_eight_and_last_zero_eq`
  - `asymmetricTwoStateMatrix`, `asymmetricTwoStateMatrix_def`
  - `asymmetricInitialMeasure`, `asymmetricInitialMeasure_def`
  - `asymmetricMarkovChain_interior_probs`
  - `asymmetricMarkovChain_visitCount_two_three_eq`
  - `asymmetricMarkovChain_visitCount_three_four_eq`
  - `asymmetricMarkovChain_visitCount_four_eight_and_last_zero_eq`
  - `exists_nondegenerate_twoState_markovChain_witness`
  - `exists_markovChain_counterexample_eq_three_printed_rhs`

## Source correspondence

Source file: `ArticleTemplate.tex` (`arXiv:2502.03073v2`):

- Section 1 (`\mathbb{P}(N_l = k \mid N)`, line 83) and Section 2 (`S_0` adaptation and
  `N = 2, k = 1` illustration, line 103):
  `markovChainLaw_real_visitCount_zero_eq`, `HasLaw.real_visitCount_zero_eq`,
  `markovChainLaw_real_visitCount_one_two_eq`.
- `\label{th:main_th}` and `\label{eq:main}` (lines 107–135):
  `markovChainLaw_real_visitCount_one_eq`, `markovChainLaw_real_visitCount_one_eq_exactVisitProb`,
  `HasLaw.real_visitCount_one_eq`, `markovChainLaw_toKernel_real_visitCount_one_eq`,
  `sum_range_exactVisitProb_markovChainLaw_eq_one`.
- `\label{eq:eq_A}` and `\label{eq:eq_B}` (lines 115–132):
  `markovChainLaw_dirac_one_real_visitCount_eq`, `markovChainLaw_dirac_zero_real_visitCount_eq`.
- `\label{eq:eq_1}` and `\label{eq:eq_2}` (lines 140–151):
  `markovChainLaw_dirac_one_real_visitCount_and_last_zero_eq`,
  `markovChainLaw_dirac_one_real_visitCount_and_last_one_eq`,
  `markovChainLaw_dirac_zero_real_visitCount_and_last_one_eq`,
  `markovChainLaw_dirac_zero_real_visitCount_and_last_zero_eq`.
- Section 3 (`\label{eq:eq_3}`, lines 165–230):
  `markovChainLaw_dirac_one_real_visitCount_four_eight_and_last_zero_eq`,
  `asymmetricMarkovChain_visitCount_four_eight_and_last_zero_eq`,
  `exists_markovChain_counterexample_eq_three_printed_rhs`.

## Formalization Notes

Two localized statement and typographical discrepancies in `arXiv:2502.03073v2` affect intermediate
displays while leaving `\label{th:main_th}` (`\eqref{eq:main}`, `\eqref{eq:eq_A}`,
`\eqref{eq:eq_B}`) true as proved in `markovChainLaw_real_visitCount_one_eq`:

1. **Even-midpoint threshold for $c_3(k, N)$ (Proof of `\label{th:main_th}`, line 162)**:
   The proof prose asserts that $k < (N + 1) / 2$ yields $c_3(k, N) = \min(k, N - k - 1) = k$,
   which fails at even midpoints $N = 2k$ ($k \ge 1$) where $c_3(k, 2k) = k - 1$. Since the
   additional $j = k$ summand of $M$ carries $\binom{k - 1}{k} = 0$, the closed form
   `\eqref{eq:eq_B}` holds unchanged (`markovChainLaw_dirac_zero_real_visitCount_eq`).
2. **Printed right-hand side of `\label{eq:eq_3}` (Section 3, lines 219–221)**:
   For $k = 4, N = 8$, the printed expansion writes $p_{11}^2$ in place of $p_{00}^2$ at $j = 2$,
   $p_{11}$ in place of $p_{00}$ at $j = 3$, and $p_{01}$ in place of $p_{01}^3$ at $j = 4$,
   whereas `\label{fig:fig_2}` and the left-hand side of `\eqref{eq:eq_3}` yield the repaired
   identity `markovChainLaw_dirac_one_real_visitCount_four_eight_and_last_zero_eq`. An explicit
   strictly interior Markov-chain counterexample separating the actual path-law probability from
   the printed right-hand side is proved in
   `exists_markovChain_counterexample_eq_three_printed_rhs`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_03073

/-! ### 1. Pathwise occupation conservation and finite-prefix disintegration -/

/-- Pathwise conservation of state visits across the two-state space `Fin 2`: over `N`
observations `ω 0, …, ω (N - 1)`, the visit counts to states `0` and `1` sum to `N`. -/
theorem visitCount_zero_add_visitCount_one (ω : ℕ → Fin 2) (N : ℕ) :
    TauCeti.visitCount ω 0 N + TauCeti.visitCount ω 1 N = N := by
  cases N with
  | zero =>
    rw [TauCeti.visitCount_zero, TauCeti.visitCount_zero]
  | succ n =>
    rw [TauCeti.visitCount_def, TauCeti.visitCount_def]
    exact occCount_zero_add_occCount_one (fun i : Fin (n + 1) ↦ ω i.1)

/-- Finite-horizon prefix mass disintegration for `TauCeti.Probability.markovChainLaw` on `Fin 2`:
the probability that the first `n + 1` observations lie in `S : Finset (Fin (n + 1) → Fin 2)` is
the sum over `w ∈ S` of the initial mass `ν.real {w 0}` times the `n` transition factors
`(κ (w i.castSucc)).real {w i.succ}`. -/
theorem markovChainLaw_real_preimage_prefix (ν : Measure (Fin 2)) [IsFiniteMeasure ν]
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] (n : ℕ)
    (S : Finset (Fin (n + 1) → Fin 2)) :
    (TauCeti.Probability.markovChainLaw ν κ).real
        ((fun (ω : ℕ → Fin 2) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' (S : Set (Fin (n + 1) → Fin 2))) =
      ∑ w ∈ S, ν.real {w 0} * ∏ i : Fin n, (κ (w i.castSucc)).real {w i.succ} := by
  let π : (ℕ → Fin 2) → (Fin (n + 1) → Fin 2) := fun ω i ↦ ω i.1
  have hπ : Measurable π := by fun_prop
  have hmap : (TauCeti.Probability.markovChainLaw ν κ).real
      (π ⁻¹' (S : Set (Fin (n + 1) → Fin 2))) =
      ((TauCeti.Probability.markovChainLaw ν κ).map π).real
        (S : Set (Fin (n + 1) → Fin 2)) := by
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hπ S.measurableSet]
  rw [hmap, ← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Measure.real_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton ν κ n w,
    ENNReal.toReal_mul, ENNReal.toReal_prod]
  rfl

/-! ### 2. Endpoint-resolved conditional visit probabilities -/

private lemma measurableSet_visitCount_eq (a : Fin 2) (N k : ℕ) :
    MeasurableSet {ω : ℕ → Fin 2 | TauCeti.visitCount ω a N = k} := by
  cases N with
  | zero =>
    have heq : {ω : ℕ → Fin 2 | TauCeti.visitCount ω a 0 = k} =
        if (0 : ℕ) = k then Set.univ else ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, TauCeti.visitCount_zero]
      split_ifs with hk <;> simp [hk]
    rw [heq]
    split_ifs <;> simp
  | succ n =>
    let S : Finset (Fin (n + 1) → Fin 2) :=
      Finset.univ.filter fun w ↦ Function.occCount w a = k
    have hpre : {ω : ℕ → Fin 2 | TauCeti.visitCount ω a (n + 1) = k} =
        (fun (ω : ℕ → Fin 2) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' (S : Set (Fin (n + 1) → Fin 2)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, S, TauCeti.visitCount_def]
    rw [hpre]
    exact S.measurableSet.preimage (by fun_prop)

private lemma measurableSet_visitCount_one_and_last_eq (n k : ℕ) (b : Fin 2) :
    MeasurableSet {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 (n + 1) = k ∧ ω n = b} := by
  let S : Finset (Fin (n + 1) → Fin 2) :=
    Finset.univ.filter fun w ↦ Function.occCount w 1 = k ∧ w (Fin.last n) = b
  have hpre : {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 (n + 1) = k ∧ ω n = b} =
      (fun (ω : ℕ → Fin 2) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' (S : Set (Fin (n + 1) → Fin 2)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, S, TauCeti.visitCount_def, Fin.val_last]
  rw [hpre]
  exact S.measurableSet.preimage (by fun_prop)

private lemma markovChainLaw_dirac_real_visitCount_and_last_eq
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] (a₀ b : Fin 2) (n k : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac a₀) κ).real
        {ω | TauCeti.visitCount ω 1 (n + 1) = k ∧ ω n = b} =
      ∑ w ∈ binaryTrajectories n a₀ b k,
        ∏ i : Fin n, (κ (w i.castSucc)).real {w i.succ} := by
  classical
  let S : Finset (Fin (n + 1) → Fin 2) :=
    Finset.univ.filter fun w ↦ Function.occCount w 1 = k ∧ w (Fin.last n) = b
  have hpre : {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 (n + 1) = k ∧ ω n = b} =
      (fun (ω : ℕ → Fin 2) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' (S : Set (Fin (n + 1) → Fin 2)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, S, TauCeti.visitCount_def, Fin.val_last]
  rw [hpre, markovChainLaw_real_preimage_prefix]
  have hterm : ∀ w : Fin (n + 1) → Fin 2,
      (Measure.dirac a₀).real {w 0} * ∏ i : Fin n, (κ (w i.castSucc)).real {w i.succ} =
        if w 0 = a₀ then ∏ i : Fin n, (κ (w i.castSucc)).real {w i.succ} else 0 := by
    intro w
    by_cases hw0 : w 0 = a₀
    · simp [Measure.real_def, Measure.dirac_apply', hw0]
    · simp [Measure.real_def, Measure.dirac_apply', hw0]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun w _ ↦ rfl
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S,
    mem_binaryTrajectories_iff]
  tauto

private lemma markovChainLaw_dirac_real_visitCount_eq_binaryStatePaths
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] (a₀ : Fin 2) (n k : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac a₀) κ).real
        {ω | TauCeti.visitCount ω 1 (n + 1) = k} =
      ∑ w ∈ binaryStatePaths n a₀ k,
        ∏ i : Fin n, (κ (w i.castSucc)).real {w i.succ} := by
  classical
  let S : Finset (Fin (n + 1) → Fin 2) :=
    Finset.univ.filter fun w ↦ Function.occCount w 1 = k
  have hpre : {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 (n + 1) = k} =
      (fun (ω : ℕ → Fin 2) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' (S : Set (Fin (n + 1) → Fin 2)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, S, TauCeti.visitCount_def]
  rw [hpre, markovChainLaw_real_preimage_prefix]
  have hterm : ∀ w : Fin (n + 1) → Fin 2,
      (Measure.dirac a₀).real {w 0} * ∏ i : Fin n, (κ (w i.castSucc)).real {w i.succ} =
        if w 0 = a₀ then ∏ i : Fin n, (κ (w i.castSucc)).real {w i.succ} else 0 := by
    intro w
    by_cases hw0 : w 0 = a₀
    · simp [Measure.real_def, Measure.dirac_apply', hw0]
    · simp [Measure.real_def, Measure.dirac_apply', hw0]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun w _ ↦ rfl
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S,
    mem_binaryStatePaths_iff]
  tauto

/-- Started at state `1`, the probability of visiting state `1` exactly `k` times across `N`
observations (`0 < k < N`) and ending at state `0` equals `condVisitSumX`. -/
theorem markovChainLaw_dirac_one_real_visitCount_and_last_zero_eq
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] {k N : ℕ} (hk : 0 < k) (hkN : k < N) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac 1) κ).real
        {ω | TauCeti.visitCount ω 1 N = k ∧ ω (N - 1) = 0} =
      condVisitSumX ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1}) k N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_sub_one, markovChainLaw_dirac_real_visitCount_and_last_eq,
    sum_prod_binaryTrajectories_one_zero (fun a b ↦ (κ a).real {b})
      (by omega) (by omega),
    condVisitSumX_succ]

/-- Started at state `1`, the probability of visiting state `1` exactly `k` times across `N`
observations (`0 < k < N`) and ending at state `1` equals `condVisitSumY`. -/
theorem markovChainLaw_dirac_one_real_visitCount_and_last_one_eq
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] {k N : ℕ} (hk : 0 < k) (hkN : k < N) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac 1) κ).real
        {ω | TauCeti.visitCount ω 1 N = k ∧ ω (N - 1) = 1} =
      condVisitSumY ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1}) k N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_sub_one, markovChainLaw_dirac_real_visitCount_and_last_eq,
    sum_prod_binaryTrajectories_one_one (fun a b ↦ (κ a).real {b})
      (by omega) (by omega),
    condVisitSumY_succ]

/-- Started at state `0`, the probability of visiting state `1` exactly `k` times across `N`
observations (`0 < k < N`) and ending at state `1` equals `condVisitSumL`. -/
theorem markovChainLaw_dirac_zero_real_visitCount_and_last_one_eq
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] {k N : ℕ} (hk : 0 < k) (hkN : k < N) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac 0) κ).real
        {ω | TauCeti.visitCount ω 1 N = k ∧ ω (N - 1) = 1} =
      condVisitSumL ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1}) k N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_sub_one, markovChainLaw_dirac_real_visitCount_and_last_eq,
    sum_prod_binaryTrajectories_zero_one (fun a b ↦ (κ a).real {b})
      (by omega) (by omega),
    condVisitSumL_succ]

/-- Started at state `0`, the probability of visiting state `1` exactly `k` times across `N`
observations (`0 < k < N`) and ending at state `0` equals `condVisitSumM`. -/
theorem markovChainLaw_dirac_zero_real_visitCount_and_last_zero_eq
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] {k N : ℕ} (hk : 0 < k) (hkN : k < N) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac 0) κ).real
        {ω | TauCeti.visitCount ω 1 N = k ∧ ω (N - 1) = 0} =
      condVisitSumM ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1}) k N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_sub_one, markovChainLaw_dirac_real_visitCount_and_last_eq,
    sum_prod_binaryTrajectories_zero_zero (fun a b ↦ (κ a).real {b})
      (by omega) (by omega),
    condVisitSumM_succ]

/-! ### 3. Conditional visit probability theorems -/

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma visitCount_eq_split_last (n k : ℕ) :
    {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 (n + 1) = k} =
      {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 (n + 1) = k ∧ ω n = 0} ∪
        {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 (n + 1) = k ∧ ω n = 1} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro h
    rcases fin2_eq_zero_or_one (ω n) with hω | hω
    · exact Or.inl ⟨h, hω⟩
    · exact Or.inr ⟨h, hω⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

private lemma visitCount_and_last_disjoint (n k : ℕ) :
    Disjoint {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 (n + 1) = k ∧ ω n = 0}
      {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 (n + 1) = k ∧ ω n = 1} := by
  refine Set.disjoint_left.mpr fun ω h0 h1 ↦ ?_
  have h01 : (0 : Fin 2) = 1 := h0.2.symm.trans h1.2
  exact absurd h01 (by decide)

/-- Started at state `1`, the probability of visiting state `1` exactly `k` times across `N ≥ 1`
observations equals `condVisitProbOne`. -/
theorem markovChainLaw_dirac_one_real_visitCount_eq (κ : Kernel (Fin 2) (Fin 2))
    [IsMarkovKernel κ] {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac 1) κ).real
        {ω | TauCeti.visitCount ω 1 N = k} =
      condVisitProbOne ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1}) k N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · rw [markovChainLaw_dirac_real_visitCount_eq_binaryStatePaths,
      sum_prod_binaryStatePaths_one_zero_visits (fun a b ↦ (κ a).real {b}) n,
      condVisitProbOne_zero]
  · rcases lt_trichotomy k (n + 1) with hkN | rfl | hkN
    · rw [visitCount_eq_split_last, measureReal_union (visitCount_and_last_disjoint n k)
        (measurableSet_visitCount_one_and_last_eq n k 1)]
      have h0 := markovChainLaw_dirac_one_real_visitCount_and_last_zero_eq κ hk0 hkN
      have h1 := markovChainLaw_dirac_one_real_visitCount_and_last_one_eq κ hk0 hkN
      rw [Nat.add_sub_cancel] at h0 h1
      rw [h0, h1, condVisitProbOne_of_pos_of_lt hk0 hkN]
    · rw [markovChainLaw_dirac_real_visitCount_eq_binaryStatePaths,
        sum_prod_binaryStatePaths_one_all_visits (fun a b ↦ (κ a).real {b}) n,
        condVisitProbOne_self hN, Nat.add_sub_cancel]
    · rw [markovChainLaw_dirac_real_visitCount_eq_binaryStatePaths,
        sum_prod_binaryStatePaths_of_gt (fun a b ↦ (κ a).real {b}) hkN,
        condVisitProbOne_of_gt hkN]

/-- Started at state `0`, the probability of visiting state `1` exactly `k` times across `N ≥ 1`
observations equals `condVisitProbZero`. -/
theorem markovChainLaw_dirac_zero_real_visitCount_eq (κ : Kernel (Fin 2) (Fin 2))
    [IsMarkovKernel κ] {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac 0) κ).real
        {ω | TauCeti.visitCount ω 1 N = k} =
      condVisitProbZero ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1})
        k N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · rw [markovChainLaw_dirac_real_visitCount_eq_binaryStatePaths,
      sum_prod_binaryStatePaths_zero_zero_visits (fun a b ↦ (κ a).real {b}) n,
      condVisitProbZero_zero, Nat.add_sub_cancel]
  · rcases lt_trichotomy k (n + 1) with hkN | rfl | hkN
    · rw [visitCount_eq_split_last, measureReal_union (visitCount_and_last_disjoint n k)
        (measurableSet_visitCount_one_and_last_eq n k 1)]
      have h1 := markovChainLaw_dirac_zero_real_visitCount_and_last_one_eq κ hk0 hkN
      have h0 := markovChainLaw_dirac_zero_real_visitCount_and_last_zero_eq κ hk0 hkN
      rw [Nat.add_sub_cancel] at h1 h0
      rw [add_comm, h1, h0, condVisitProbZero_of_pos_of_lt hk0 hkN]
    · rw [markovChainLaw_dirac_real_visitCount_eq_binaryStatePaths,
        sum_prod_binaryStatePaths_zero_all_visits (fun a b ↦ (κ a).real {b}) n,
        condVisitProbZero_self hN]
    · rw [markovChainLaw_dirac_real_visitCount_eq_binaryStatePaths,
        sum_prod_binaryStatePaths_of_gt (fun a b ↦ (κ a).real {b}) hkN,
        condVisitProbZero_of_gt hkN]

/-! ### 4. Main state-visit probability theorem and specializations -/

/-- Exact unconditional probability that state `1` is visited `k` times across `N ≥ 1`
observations of the homogeneous two-state Markov chain `TauCeti.Probability.markovChainLaw ν κ`. -/
theorem markovChainLaw_real_visitCount_one_eq (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw ν κ).real {ω | TauCeti.visitCount ω 1 N = k} =
      ν.real {1} *
          condVisitProbOne ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1})
            k N +
        ν.real {0} *
          condVisitProbZero ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1})
            k N := by
  let E : Set (ℕ → Fin 2) := {ω | TauCeti.visitCount ω 1 N = k}
  have hE : MeasurableSet E := measurableSet_visitCount_eq 1 N k
  have hbind : TauCeti.Probability.markovChainLaw ν κ E =
      ν {0} * TauCeti.Probability.markovChainLaw (Measure.dirac 0) κ E +
        ν {1} * TauCeti.Probability.markovChainLaw (Measure.dirac 1) κ E := by
    rw [MeasureTheory.Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hE (Kernel.aemeasurable _), lintegral_fintype, Fin.sum_univ_two]
    simp only [ProbabilityTheory.Kernel.markovChainKernel_apply]
    rw [mul_comm _ (ν {0}), mul_comm _ (ν {1})]
  rw [Measure.real_def, hbind, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, add_comm]
  simp_rw [← Measure.real_def]
  rw [markovChainLaw_dirac_one_real_visitCount_eq κ hN k,
    markovChainLaw_dirac_zero_real_visitCount_eq κ hN k]

/-- Bundled `exactVisitProb` restatement of the exact probability of `k` visits to state `1` across
`N ≥ 1` observations under `TauCeti.Probability.markovChainLaw ν κ`. -/
theorem markovChainLaw_real_visitCount_one_eq_exactVisitProb (ν : Measure (Fin 2))
    [IsProbabilityMeasure ν] (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ]
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw ν κ).real {ω | TauCeti.visitCount ω 1 N = k} =
      exactVisitProb (ν.real {0}) (ν.real {1})
        ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1}) k N := by
  rw [markovChainLaw_real_visitCount_one_eq ν κ hN k, exactVisitProb_apply]

/-- Exact state-`1` visit probability formula for any stochastic process `X : ℕ → Ω → Fin 2` whose
path law is `TauCeti.Probability.markovChainLaw ν κ`. -/
theorem HasLaw.real_visitCount_one_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure (Fin 2)} [IsProbabilityMeasure ν] {κ : Kernel (Fin 2) (Fin 2)} [IsMarkovKernel κ]
    {X : ℕ → Ω → Fin 2}
    (hX : HasLaw (fun ω n ↦ X n ω) (TauCeti.Probability.markovChainLaw ν κ) μ)
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    μ.real {ω | TauCeti.visitCount (fun n ↦ X n ω) 1 N = k} =
      ν.real {1} *
          condVisitProbOne ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1})
            k N +
        ν.real {0} *
          condVisitProbZero ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1})
            k N := by
  have hE : MeasurableSet {η : ℕ → Fin 2 | TauCeti.visitCount η 1 N = k} :=
    measurableSet_visitCount_eq 1 N k
  have hpre : μ {ω | TauCeti.visitCount (fun n ↦ X n ω) 1 N = k} =
      TauCeti.Probability.markovChainLaw ν κ {η | TauCeti.visitCount η 1 N = k} := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hE]
    rfl
  rw [Measure.real_def, hpre, ← Measure.real_def]
  exact markovChainLaw_real_visitCount_one_eq ν κ hN k

/-- Exact state-`1` visit probability formula specialized to the Markov kernel
`Matrix.rowStochastic.toKernel M` of a `2 × 2` row-stochastic transition matrix `M`. -/
theorem markovChainLaw_toKernel_real_visitCount_one_eq (ν : Measure (Fin 2))
    [IsProbabilityMeasure ν] (M : Matrix.rowStochastic ℝ≥0 (Fin 2))
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel M)).real
        {ω | TauCeti.visitCount ω 1 N = k} =
      ν.real {1} *
          condVisitProbOne (M.val 0 0 : ℝ) (M.val 0 1 : ℝ) (M.val 1 0 : ℝ) (M.val 1 1 : ℝ)
            k N +
        ν.real {0} *
          condVisitProbZero (M.val 0 0 : ℝ) (M.val 0 1 : ℝ) (M.val 1 0 : ℝ) (M.val 1 1 : ℝ)
            k N := by
  rw [markovChainLaw_real_visitCount_one_eq ν (Matrix.rowStochastic.toKernel M) hN k]
  simp only [Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal]

/-- Exact unconditional probability that state `0` is visited `k` times across `N ≥ 1`
observations of `TauCeti.Probability.markovChainLaw ν κ`, obtained by state-swap duality. -/
theorem markovChainLaw_real_visitCount_zero_eq (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw ν κ).real {ω | TauCeti.visitCount ω 0 N = k} =
      ν.real {0} *
          condVisitProbOne ((κ 1).real {1}) ((κ 1).real {0}) ((κ 0).real {1}) ((κ 0).real {0})
            k N +
        ν.real {1} *
          condVisitProbZero ((κ 1).real {1}) ((κ 1).real {0}) ((κ 0).real {1}) ((κ 0).real {0})
            k N := by
  rcases le_or_gt k N with hkN | hkN
  · have hset : {ω : ℕ → Fin 2 | TauCeti.visitCount ω 0 N = k} =
        {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 N = N - k} := by
      ext ω
      have hcons := visitCount_zero_add_visitCount_one ω N
      simp only [Set.mem_ofPred_eq]
      omega
    have hsub : N - (N - k) = k := Nat.sub_sub_self hkN
    rw [hset, markovChainLaw_real_visitCount_one_eq_exactVisitProb ν κ hN (N - k),
      exactVisitProb_swap _ _ _ _ _ _ hN (Nat.sub_le N k), hsub, exactVisitProb_apply]
  · have hemp : {ω : ℕ → Fin 2 | TauCeti.visitCount ω 0 N = k} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hle := TauCeti.visitCount_le ω 0 N
      omega
    rw [hemp, measureReal_empty, condVisitProbOne_of_gt hkN, condVisitProbZero_of_gt hkN,
      mul_zero, mul_zero, add_zero]

/-- Exact state-`0` visit probability formula for any stochastic process `X : ℕ → Ω → Fin 2` whose
path law is `TauCeti.Probability.markovChainLaw ν κ`. -/
theorem HasLaw.real_visitCount_zero_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure (Fin 2)} [IsProbabilityMeasure ν] {κ : Kernel (Fin 2) (Fin 2)} [IsMarkovKernel κ]
    {X : ℕ → Ω → Fin 2}
    (hX : HasLaw (fun ω n ↦ X n ω) (TauCeti.Probability.markovChainLaw ν κ) μ)
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    μ.real {ω | TauCeti.visitCount (fun n ↦ X n ω) 0 N = k} =
      ν.real {0} *
          condVisitProbOne ((κ 1).real {1}) ((κ 1).real {0}) ((κ 0).real {1}) ((κ 0).real {0})
            k N +
        ν.real {1} *
          condVisitProbZero ((κ 1).real {1}) ((κ 1).real {0}) ((κ 0).real {1}) ((κ 0).real {0})
            k N := by
  have hE : MeasurableSet {η : ℕ → Fin 2 | TauCeti.visitCount η 0 N = k} :=
    measurableSet_visitCount_eq 0 N k
  have hpre : μ {ω | TauCeti.visitCount (fun n ↦ X n ω) 0 N = k} =
      TauCeti.Probability.markovChainLaw ν κ {η | TauCeti.visitCount η 0 N = k} := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hE]
    rfl
  rw [Measure.real_def, hpre, ← Measure.real_def]
  exact markovChainLaw_real_visitCount_zero_eq ν κ hN k

/-- Total probability normalization: summing `exactVisitProb` over `k = 0, …, N` equals `1` for
any initial probability measure `ν` and Markov kernel `κ` on `Fin 2` whenever `1 ≤ N`. -/
theorem sum_range_exactVisitProb_markovChainLaw_eq_one (ν : Measure (Fin 2))
    [IsProbabilityMeasure ν] (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ]
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        exactVisitProb (ν.real {0}) (ν.real {1})
          ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1}) k N = 1 := by
  have hsum :
      ∑ k ∈ Finset.range (N + 1),
          exactVisitProb (ν.real {0}) (ν.real {1})
            ((κ 0).real {0}) ((κ 0).real {1}) ((κ 1).real {0}) ((κ 1).real {1}) k N =
        ∑ k ∈ Finset.range (N + 1),
          (TauCeti.Probability.markovChainLaw ν κ).real
            {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 N = k} :=
    Finset.sum_congr rfl fun k _ ↦
      (markovChainLaw_real_visitCount_one_eq_exactVisitProb ν κ hN k).symm
  have hdisj :
      Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
        fun k ↦ {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 N = k} := by
    intro k₁ _ k₂ _ hne
    refine Set.disjoint_left.mpr fun ω hk₁ hk₂ ↦ hne ?_
    exact hk₁.symm.trans hk₂
  have huniv :
      (⋃ k ∈ Finset.range (N + 1), {ω : ℕ → Fin 2 | TauCeti.visitCount ω 1 N = k}) =
        Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨TauCeti.visitCount ω 1 N, Nat.lt_succ_of_le (TauCeti.visitCount_le ω 1 N), rfl⟩
  rw [hsum, ← measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_visitCount_eq 1 N k),
    huniv, probReal_univ]

/-- Specialization to `N = 2` observations and `k = 1` visit to state `1`:
`ℙ(N₁ = 1 | 2) = p₁ p₁₀ + p₀ p₀₁`. -/
theorem markovChainLaw_real_visitCount_one_two_eq (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] :
    (TauCeti.Probability.markovChainLaw ν κ).real {ω | TauCeti.visitCount ω 1 2 = 1} =
      ν.real {1} * (κ 1).real {0} + ν.real {0} * (κ 0).real {1} := by
  rw [markovChainLaw_real_visitCount_one_eq ν κ (by decide) 1,
    condVisitProbOne_one_two, condVisitProbZero_one_two]

/-! ### 5. Section 3 identity, concrete non-degenerate chain, and counterexample -/

/-- Repaired Markov-chain path-law identity for `k = 4, N = 8`, starting at `1` and ending at
`0`. -/
theorem markovChainLaw_dirac_one_real_visitCount_four_eight_and_last_zero_eq
    (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ] :
    (TauCeti.Probability.markovChainLaw (Measure.dirac 1) κ).real
        {ω | TauCeti.visitCount ω 1 8 = 4 ∧ ω 7 = 0} =
      ((κ 1).real {1}) ^ 3 * (κ 1).real {0} * ((κ 0).real {0}) ^ 3 +
        (3 * ((κ 1).real {1}) ^ 2 * ((κ 1).real {0}) ^ 2) *
          (3 * (κ 0).real {1} * ((κ 0).real {0}) ^ 2) +
        (3 * (κ 1).real {1} * ((κ 1).real {0}) ^ 3) *
          (3 * ((κ 0).real {1}) ^ 2 * (κ 0).real {0}) +
        ((κ 1).real {0}) ^ 4 * ((κ 0).real {1}) ^ 3 := by
  rw [markovChainLaw_dirac_one_real_visitCount_and_last_zero_eq κ (by decide) (by decide),
    condVisitSumX_four_eight_eq]

/-- Asymmetric non-degenerate two-state row-stochastic transition matrix with entries
`(0, 0) ↦ 1/4`, `(0, 1) ↦ 3/4`, `(1, 0) ↦ 1/2`, `(1, 1) ↦ 1/2`. -/
noncomputable def asymmetricTwoStateMatrix : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (1 / 4 : ℝ≥0)
    | 0, 1 => (3 / 4 : ℝ≥0)
    | 1, 0 => (1 / 2 : ℝ≥0)
    | 1, 1 => (1 / 2 : ℝ≥0), by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun _ _ ↦ zero_le, fun i ↦ ?_⟩
      fin_cases i <;> simp only [Fin.sum_univ_two, Matrix.of_apply] <;> norm_num⟩

/-- Definitional characterization of `asymmetricTwoStateMatrix`. -/
theorem asymmetricTwoStateMatrix_def :
    asymmetricTwoStateMatrix.val =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (1 / 4 : ℝ≥0)
        | 0, 1 => (3 / 4 : ℝ≥0)
        | 1, 0 => (1 / 2 : ℝ≥0)
        | 1, 1 => (1 / 2 : ℝ≥0) := rfl

@[simp, grind =]
theorem asymmetricTwoStateMatrix_val_zero_zero : asymmetricTwoStateMatrix.val 0 0 = 1 / 4 := rfl

@[simp, grind =]
theorem asymmetricTwoStateMatrix_val_zero_one : asymmetricTwoStateMatrix.val 0 1 = 3 / 4 := rfl

@[simp, grind =]
theorem asymmetricTwoStateMatrix_val_one_zero : asymmetricTwoStateMatrix.val 1 0 = 1 / 2 := rfl

@[simp, grind =]
theorem asymmetricTwoStateMatrix_val_one_one : asymmetricTwoStateMatrix.val 1 1 = 1 / 2 := rfl

/-- Asymmetric non-degenerate initial distribution on `Fin 2` assigning mass `1/3` to state `0`
and mass `2/3` to state `1`. -/
noncomputable def asymmetricInitialMeasure : Measure (Fin 2) :=
  ((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((2 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1

/-- Definitional expansion of `asymmetricInitialMeasure`. -/
theorem asymmetricInitialMeasure_def :
    asymmetricInitialMeasure =
      ((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((2 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 := rfl

/-- `asymmetricInitialMeasure` has total mass `1` on `Fin 2`. -/
instance instIsProbabilityMeasureAsymmetricInitialMeasure :
    IsProbabilityMeasure asymmetricInitialMeasure := by
  refine ⟨?_⟩
  rw [asymmetricInitialMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  norm_cast
  norm_num

@[simp, grind =]
theorem asymmetricInitialMeasure_real_zero : asymmetricInitialMeasure.real {0} = 1 / 3 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Measure.real_def, asymmetricInitialMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, ↓reduceIte, h01.symm, Pi.one_apply,
    smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]

@[simp, grind =]
theorem asymmetricInitialMeasure_real_one : asymmetricInitialMeasure.real {1} = 2 / 3 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Measure.real_def, asymmetricInitialMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, ↓reduceIte, h01, Pi.one_apply,
    smul_eq_mul, mul_zero, mul_one, zero_add, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_ofNat]

/-- All initial probabilities of `asymmetricInitialMeasure` and all transition probabilities of
`Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix` lie strictly inside `(0, 1)`. -/
theorem asymmetricMarkovChain_interior_probs :
    (∀ i : Fin 2, 0 < asymmetricInitialMeasure.real {i} ∧ asymmetricInitialMeasure.real {i} < 1) ∧
      (∀ i j : Fin 2,
        0 < (Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix i).real {j} ∧
          (Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix i).real {j} < 1) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> simp <;> norm_num
  · fin_cases i <;> fin_cases j <;>
      simp [Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton] <;> norm_num

/-- Exact visit probability `ℙ(N₁ = 2 | 3) = 13 / 24` for the non-degenerate two-state Markov
chain `(asymmetricInitialMeasure, Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix)`. -/
theorem asymmetricMarkovChain_visitCount_two_three_eq :
    (TauCeti.Probability.markovChainLaw asymmetricInitialMeasure
        (Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix)).real
        {ω | TauCeti.visitCount ω 1 3 = 2} = 13 / 24 := by
  rw [markovChainLaw_toKernel_real_visitCount_one_eq asymmetricInitialMeasure
      asymmetricTwoStateMatrix (by decide) 2,
    condVisitProbOne_of_pos_of_lt (by decide) (by decide),
    condVisitProbZero_of_pos_of_lt (by decide) (by decide),
    condVisitSumX_succ, condVisitSumY_succ, condVisitSumL_succ, condVisitSumM_succ]
  norm_num [Finset.Icc_eq_empty, Nat.choose]

/-- Exact visit probability `ℙ(N₁ = 3 | 4) = 19 / 48` for the non-degenerate two-state Markov
chain `(asymmetricInitialMeasure, Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix)`. -/
theorem asymmetricMarkovChain_visitCount_three_four_eq :
    (TauCeti.Probability.markovChainLaw asymmetricInitialMeasure
        (Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix)).real
        {ω | TauCeti.visitCount ω 1 4 = 3} = 19 / 48 := by
  rw [markovChainLaw_toKernel_real_visitCount_one_eq asymmetricInitialMeasure
      asymmetricTwoStateMatrix (by decide) 3,
    condVisitProbOne_of_pos_of_lt (by decide) (by decide),
    condVisitProbZero_of_pos_of_lt (by decide) (by decide),
    condVisitSumX_succ, condVisitSumY_succ, condVisitSumL_succ, condVisitSumM_succ]
  norm_num [Finset.Icc_eq_empty, Nat.choose]

/-- Exact `N = 8, k = 4` last-state-`0` conditional visit probability `17 / 128` for
`Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix` started at state `1`. -/
theorem asymmetricMarkovChain_visitCount_four_eight_and_last_zero_eq :
    (TauCeti.Probability.markovChainLaw (Measure.dirac 1)
        (Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix)).real
        {ω | TauCeti.visitCount ω 1 8 = 4 ∧ ω 7 = 0} = 17 / 128 := by
  rw [markovChainLaw_dirac_one_real_visitCount_and_last_zero_eq _ (by decide) (by decide)]
  simp only [Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
    asymmetricTwoStateMatrix_val_zero_zero, asymmetricTwoStateMatrix_val_zero_one,
    asymmetricTwoStateMatrix_val_one_zero, asymmetricTwoStateMatrix_val_one_one, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  exact condVisitSumX_four_eight_asymmetric_ne_printed.1

/-- Non-vacuous intended-domain witness: there exists a genuinely asymmetric, strictly interior
two-state Markov chain `(ν, κ)` realizing exact nontrivial interior visit probabilities
`17 / 128` at `(k = 4, N = 8, ω 7 = 0)` and `13 / 24` at `(k = 2, N = 3)`. -/
theorem exists_nondegenerate_twoState_markovChain_witness :
    ∃ (ν : Measure (Fin 2)) (_ : IsProbabilityMeasure ν)
      (κ : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel κ),
      (∀ i : Fin 2, 0 < ν.real {i} ∧ ν.real {i} < 1) ∧
      (∀ i j : Fin 2, 0 < (κ i).real {j} ∧ (κ i).real {j} < 1) ∧
      (TauCeti.Probability.markovChainLaw (Measure.dirac 1) κ).real
          {ω | TauCeti.visitCount ω 1 8 = 4 ∧ ω 7 = 0} = 17 / 128 ∧
      (TauCeti.Probability.markovChainLaw ν κ).real
          {ω | TauCeti.visitCount ω 1 3 = 2} = 13 / 24 :=
  ⟨asymmetricInitialMeasure, inferInstance,
    Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix, inferInstance,
    asymmetricMarkovChain_interior_probs.1, asymmetricMarkovChain_interior_probs.2,
    asymmetricMarkovChain_visitCount_four_eight_and_last_zero_eq,
    asymmetricMarkovChain_visitCount_two_three_eq⟩

/-- Counterexample on a genuine strictly interior two-state Markov chain demonstrating that the
actual `k = 4, N = 8` last-state-`0` visit probability differs from the literal printed right-hand
side `p₁₁^3 * p₁₀ * p₀₀^3 + (3 * p₁₁^2 * p₁₀^2) * (3 * p₀₁ * p₁₁^2) +
(3 * p₁₁ * p₁₀^3) * (3 * p₀₁^2 * p₁₁) + p₁₀^4 * p₀₁`. -/
theorem exists_markovChain_counterexample_eq_three_printed_rhs :
    ∃ (ν : Measure (Fin 2)) (_ : IsProbabilityMeasure ν)
      (κ : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel κ),
      (∀ i : Fin 2, 0 < ν.real {i} ∧ ν.real {i} < 1) ∧
      (∀ i j : Fin 2, 0 < (κ i).real {j} ∧ (κ i).real {j} < 1) ∧
      (TauCeti.Probability.markovChainLaw (Measure.dirac 1) κ).real
          {ω | TauCeti.visitCount ω 1 8 = 4 ∧ ω 7 = 0} ≠
        ((κ 1).real {1}) ^ 3 * (κ 1).real {0} * ((κ 0).real {0}) ^ 3 +
          (3 * ((κ 1).real {1}) ^ 2 * ((κ 1).real {0}) ^ 2) *
            (3 * (κ 0).real {1} * ((κ 1).real {1}) ^ 2) +
          (3 * (κ 1).real {1} * ((κ 1).real {0}) ^ 3) *
            (3 * (κ 0).real {1} ^ 2 * (κ 1).real {1}) +
          ((κ 1).real {0}) ^ 4 * (κ 0).real {1} := by
  refine ⟨asymmetricInitialMeasure, inferInstance,
    Matrix.rowStochastic.toKernel asymmetricTwoStateMatrix, inferInstance,
    asymmetricMarkovChain_interior_probs.1, asymmetricMarkovChain_interior_probs.2, ?_⟩
  rw [markovChainLaw_dirac_one_real_visitCount_and_last_zero_eq _ (by decide) (by decide)]
  simp only [Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
    asymmetricTwoStateMatrix_val_zero_zero, asymmetricTwoStateMatrix_val_zero_one,
    asymmetricTwoStateMatrix_val_one_zero, asymmetricTwoStateMatrix_val_one_one, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  exact condVisitSumX_four_eight_asymmetric_ne_printed.2

end Papers.arxiv_2502_03073

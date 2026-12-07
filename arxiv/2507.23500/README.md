# Online Combinatorial Allocation with Interdependent Values (`arXiv:2507.23500`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Michal Feldman, Simon Mauras, Divyarthi Mohan, and Rebecca
Reiffenhäuser, *Online Combinatorial Allocation with Interdependent Values* (`arXiv:2507.23500`,
DOI: `10.1145/3736252.3742518`), verified entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

> **Scope summary:** All sound results in the paper — Section 2 definitions (Definitions 1–4 and
> separability), Claim 1, Lemma 1, Theorem 1 (for `n ≥ 3` and `n = 1`), Theorem 2 (for all
> `n ≥ 1`), Informal Theorem 1, Lemma 2 (for all `n ≥ 1` with `s_{\hat A ∪ {i}}`), the Section 3.3
> black-box `4α`-competitive framework (Algorithm 3), Section 4.1 incentive compatibility
> definitions (Definition 5), and Lemma 3 (universal truthfulness, individual rationality, and
> nonnegative payments of Algorithm 4) — are formally proved. In addition, the literal
> competitive-ratio claims of **Theorem 3** (`thm:secretary-e-rei19`) and **Theorem 4**
> (`thm:secretary-truthful`) are formally refuted under standard Lean axioms for every valid
> optimal-matching oracle, and the dependent **Informal Theorem 2** is omitted (see
> [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Online Combinatorial Allocation with Interdependent Values*
- **Author(s)**: Michal Feldman, Simon Mauras, Divyarthi Mohan, Rebecca Reiffenhäuser
- **Copyright**: Copyright © 2025 Michal Feldman, Simon Mauras, Divyarthi Mohan, Rebecca Reiffenhäuser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23500 (`arXiv:2507.23500v1`); DOI: https://doi.org/10.1145/3736252.3742518
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

Every theorem, lemma, disproof, and non-vacuity witness in `Papers.arxiv_2507_23500` depends
strictly on standard Lean axioms.

## Formalization Notes

1. **Literal `Rei19-Allocation-Subroutine` and Algorithm 4 (`main.tex:582-596`, `main.tex:608-634`, `main.tex:673-675`, `arXiv:2507.23500`)**:
   As written in `main.tex:592` and `main.tex:624`, each active step `t` computes an optimal
   matching `OPT(A^t, w; J^t)` (respectively `OPT(\hat A^t, w; J^t)`) between *all* arrived
   agents so far (including previously processed agents whose matched items were already removed)
   and only the *remaining* available items `J^t`, and then removes agent `i_t`'s matched item
   from `J^t`. On the `3n`-item Blocker family (`blockerInstance`, `n ≥ 3`, `B ≥ 7n`), agents
   `0, ..., n - 2` value big item `0` at `B + b`, their private tiny item `b + 1` at `4n`, and
   `2n` common dummy items at `1`; agent `n - 1` values item `0` at `B - 2n` and the dummy items
   at `1`. With probability `1 - 1 / (k₂ + 1)` the first active agent is a blocker `b₀` that does
   not win item `0` and instead removes its own tiny item `b₀ + 1`. On every subsequent round,
   `b₀` remains in the active agent pool with `b₀ + 1 ∉ J^t`, so any optimal matching on
   `(A^t, J^t)` strictly prefers giving item `0` to the already-processed blocker `b₀` rather than
   to the newly arriving agent `i_t`. Consequently item `0` is never allocated at any step,
   yielding `E[ALG] ≤ 4 n^2 + (B + n) / (k₂ + 1)` while `OPT ≥ B`, which decays as `O(1 / n)`
   regardless of tie-breaking (`blocker_twoPhase_expected_welfare_le`).
   - **Theorem 3 (`thm:secretary-e-rei19`, `main.tex:582-596`, `arXiv:2507.23500`)**:
     Under all standing and local hypotheses, the literal `Rei19-Allocation-Subroutine` does not
     achieve its claimed constant competitive ratio for any valid deterministic optimal-matching
     oracle, as witnessed by `Papers.arxiv_2507_23500.disproof_thm_secretary_e_rei19` (explicit
     6-agent, 18-item classic weighted bipartite matching instance where `E[ALG] < OPT / e` for
     every valid optimal-matching oracle) and
     `Papers.arxiv_2507_23500.disproof_rei19_no_const_approx` (showing that for every `c > 0`,
     there exists a valid unit-demand instance with `E[ALG] < OPT / c` for every valid
     optimal-matching oracle).
   - **Theorem 4 (`thm:secretary-truthful`, `main.tex:673-675`, `arXiv:2507.23500`)**:
     Algorithm 4 likewise does not achieve its claimed constant competitive ratio for any valid
     deterministic optimal-matching oracle, as witnessed by
     `Papers.arxiv_2507_23500.disproof_thm_secretary_truthful` (explicit 60-agent, 180-item
     separable, subadditive-over-signals, unit-demand interdependent instance where
     `E[ALG_4] < OPT / (4 * e)` for every valid optimal-matching oracle) and
     `Papers.arxiv_2507_23500.disproof_alg4_no_const_approx` (showing that for every `c > 0`,
     there exists a valid separable, subadditive-over-signals, unit-demand instance with
     `E[ALG_4] < OPT / c` for every valid optimal-matching oracle).
   - **Downstream results not formalized**: Informal Theorem 2 (`main.tex:245-247`,
     `arXiv:2507.23500`), which depends on Theorem 3 and Theorem 4.
   - **Standing-hypothesis non-vacuity**: Joint satisfiability of all Section 2–4 model
     hypotheses (unit-demand, XOS over items, subadditive and XOS over signals, separable
     valuations, strictly positive `OPT`, and valid/local optimal oracles) is witnessed on a
     non-degenerate 3-agent, 2-item instance by `Papers.arxiv_2507_23500.nonvacuity_section3_and_4`
     (and for Section 3.3 by `Papers.arxiv_2507_23500.nonvacuity_framework`).
   - Notably, Algorithm 4's incentive compatibility proof (**Lemma 3**, `lem:truthful`,
     `main.tex:638-668`) does not depend on the competitive ratio and holds verbatim under
     separability and any local optimal-matching oracle (`lem_truthful`, `alg4_isIR`,
     `alg4_hasNonnegPayments`).

2. **Subadditivity index in the proof of Theorem 1 (`main.tex:433`, `arXiv:2507.23500`)**:
   In the proof of Theorem 1, line 433 writes `α_n ≤ α_t + α_{n - t}` for the conditional average
   `α_t(i) = E[v_i(O_i^*, s_{A^t}) | i ∈ A^t]`. Because conditioning on `i ∈ A^t` fixes `t - 1`
   other signals out of `n - 1`, the complement of `A^t \ {i}` inside `[n] \ {i}` has size
   `n - t`, which together with `i` forms a subset of size `n + 1 - t` rather than `n - t`. For
   `n = 3` and `v(s) = s_1 + s_2` on `s = (0, 1, 1)`, one obtains `α_1 = 0`, `α_2 = 1`, `α_3 = 2`,
   so `α_2 + α_1 = 1 < 2 = α_3` (`counterexample_alpha_subadd_index`). The true subadditivity
   relation is `α_n ≤ α_t + α_{n + 1 - t}` (`alphaVal_subadd`). We prove the literal Claim 1
   inequality under `α_n ≤ α_t + α_{n - t}` (`claim_alpha_sum_literal_2e`), the half-bound
   `α_n / 2 ≤ ∑_{t=k+1}^n α_t / (t - 1)` under the true index (`claim_alpha_sum_half`), the exact
   non-asymptotic `2e` bound under the true index for all `n ≥ 3, n ≠ 5` (`claim_alpha_sum_2e`),
   and the `n = 5` case using the 5-singleton subadditivity inequality `α_5 ≤ 5 α_2`
   (`alphaVal_le_n_mul_two`, `claim_alpha_sum_2e_five`), yielding Theorem 1 without any `o(1)` error
   term.

3. **Edge case `n = 2` in Theorem 1 (`main.tex:392-394`, `arXiv:2507.23500`)**:
   When `n = 2`, the sample size `k = ⌊2 / e⌋₊ = 0` skips no agents. On a 2-agent, 1-item
   unit-demand additive-over-signals instance where agent 0 values item 0 at `10 * s_1` and agent 1
   values item 0 at `1`, a valid minimal-bundle optimal-allocation oracle allocates `∅` when agent
   0 arrives first (with `v_0({0}, s_{{0}}) = 0`), giving `E[ALG] ≤ 1/2 < 10 / (2e) ≤ OPT / (2e)`
   (`counterexample_secretary_algo_2e_n2`). Theorem 1 is proved unconditionally for all `n ≥ 3`
   (`thm_secretary_algo_2e`) and for `n = 1` (`thm_secretary_algo_2e_one`).

4. **Proxy valuation typo in Lemma 2 (`main.tex:605`, `arXiv:2507.23500`)**:
   The statement of Lemma 2 at `main.tex:605` writes `w_i(X, s_i) = v_i(X, s_{\hat A})`, omitting
   `∪ {i}` from the signal restriction (whereas Algorithm 3 at `main.tex:533`, Algorithm 4 at
   `main.tex:615`, and the Appendix proof of Lemma 2 at `main.tex:1146` all use
   `w_i(X) = v_i(X, s_{\hat A ∪ {i}})`). Without `∪ {i}`, purely private valuations
   `v_i(X, s) = s_i` yield `w_i ≡ 0` on `[n] \ \hat A` (`counterexample_lem_4_approx_without_self_signal`).
   With `proxyVal` defined via `s_{\hat A ∪ {i}}`, Lemma 2 holds unconditionally for all `n ≥ 1`
   (both even and odd `n`, without padding with a dummy agent; `lem_4_approx_random_sampling`).

5. **Minor presentation clarifications**:
   - In the proof of Lemma 1 (`main.tex:466`), the conditional availability probability is `≥ k / ℓ`
     rather than `= k / ℓ` when item `j` is unallocated in `OPT(A)`; Lemma 1's statement already
     uses `≥` and holds unconditionally for every deterministic allocation oracle
     (`item_avail_prob_ge`, `lem_xos_items_prob`).
   - In Algorithm 4 (`main.tex:625`), `OPT(A^t, w; J^t)` is a typographical slip for
     `OPT(\hat A^t, w; J^t)` (as written at lines 624, 630, and 647).
   - In Lemma 3 (`lem_truthful`), the optimal-matching oracle is explicitly required to be local
     (`IsLocalMatchingOracle`, satisfied by `canonicalLocalMatchingOracle`), matching the paper's
     assumption that `OPT(\hat A^t, w; J^t)` depends only on `{w_i}_{i ∈ \hat A^t}` and `J^t`.

## Module Structure and Declaration Map

| Paper Item | Source Location | Lean Declaration | Module | Status |
| --- | --- | --- | --- | --- |
| Model & restricted signals `s_A` | `main.tex:305-318` | `InterdependentInstance`, `restrictSignal` | `Defs.lean` | Proved |
| Definition 1 (Subadditive over signals) | `main.tex:321-326` | `IsSubadditiveOverSignals` | `Defs.lean` | Proved |
| Definition 2 (XOS over signals) | `main.tex:329-334` | `IsXOSOverSignals` | `Defs.lean` | Proved |
| Definition 3 (Unit-demand) | `main.tex:341-346` | `IsUnitDemand`, `IsUnitDemand.isXOSOverItems` | `Defs.lean` | Proved |
| Definition 4 (XOS over items) | `main.tex:348-352` | `IsXOSOverItems` | `Defs.lean` | Proved |
| Optimal allocations & matchings | `main.tex:354-363` | `IsFeasibleOn`, `IsMatchingOn`, `optWelfare`, `optMatchingWelfare` | `Defs.lean` | Proved |
| Uniform arrival conditioning | `main.tex:371-376` | `arrivedSet`, `permsWithPrefix`, `expectPerm`, `expectPerm_two_phase` | `PermutationProb.lean` | Proved |
| Algorithm 1 (`algo:2e-secretary`) | `main.tex:379-390` | `secretaryRemaining`, `secretaryAlloc`, `secretaryExpectedWelfare` | `SecretaryAlgorithms.lean` | Proved |
| Theorem 1 (`thm:secretary-algo-2e`) | `main.tex:392-394` | `thm_secretary_algo_2e` (`n ≥ 3`), `thm_secretary_algo_2e_one` (`n = 1`), `counterexample_secretary_algo_2e_n2` | `SecretaryAlgorithms.lean` | Proved (`n ≥ 3`, `n = 1`) + `n = 2` witness |
| Claim 1 (`claim:alpha_sum`) | `main.tex:436-441`, `1113-1141` | `claim_alpha_sum_literal_2e`, `claim_alpha_sum_half`, `claim_alpha_sum_2e`, `claim_alpha_sum_2e_five`, `counterexample_alpha_subadd_index` | `AlphaSum.lean` | Proved (exact) + L433 witness |
| Lemma 1 (`lem:xos_items_prob`) | `main.tex:454-480` | `item_avail_prob_ge`, `lem_xos_items_prob` | `SecretaryAlgorithms.lean` | Proved |
| Algorithm 2 (`algo:4-secretary`) | `main.tex:487-498` | `secretaryAlloc`, `secretaryExpectedWelfare` (at `k = n / 2`) | `SecretaryAlgorithms.lean` | Proved |
| Theorem 2 (`thm:secretary-algo-XOSoS`) | `main.tex:500-520` | `thm_secretary_algo_XOSoS` (`n ≥ 1`) | `SecretaryAlgorithms.lean` | Proved |
| Informal Theorem 1 | `main.tex:231-235` | `informal_thm_1` | `Umbrella.lean` | Proved |
| Algorithm 3 & Section 3.3 Framework | `main.tex:522-548` | `proxyVal`, `ClassicSecretaryAlg`, `frameworkAlloc`, `framework_4alpha_competitive` | `RandomSampling.lean` | Proved |
| Lemma 2 (`lem:4-approx-random-sampling`) | `main.tex:600-606`, `1143-1156` | `lem_4_approx_random_sampling` (`n ≥ 1`), `counterexample_lem_4_approx_without_self_signal` | `RandomSampling.lean` | Proved (`s_{\hat A ∪ {i}}`) + L605 witness |
| Definition 5 (EPIC / Universal truthfulness) & Separability | `main.tex:553-573` | `DeterministicMechanism`, `IsEPIC`, `IsIR`, `HasNonnegPayments`, `IsUniversallyTruthful`, `IsSeparableOverSignals` | `TruthfulMechanism.lean`, `Defs.lean` | Proved |
| Literal `Rei19-Allocation-Subroutine` & Theorem 3 (`thm:secretary-e-rei19`) | `main.tex:582-596` | `rei19ExpectedWelfare`, `disproof_thm_secretary_e_rei19`, `disproof_rei19_no_const_approx` | `TruthfulMechanism.lean`, `RefutationsAndWitnesses.lean` | Refuted |
| Algorithm 4 (`alg:secretary-mechanism`) & Lemma 3 (`lem:truthful`) | `main.tex:608-668` | `alg4Mechanism`, `alg4ExpectedWelfare`, `lem_truthful`, `alg4_isIR`, `alg4_hasNonnegPayments` | `TruthfulMechanism.lean` | Proved |
| Theorem 4 (`thm:secretary-truthful`) | `main.tex:673-675` | `disproof_thm_secretary_truthful`, `disproof_alg4_no_const_approx` | `RefutationsAndWitnesses.lean` | Refuted |
| Informal Theorem 2 | `main.tex:245-247` | — | — | Omitted (depends on refuted Theorems 3 & 4) |
| Joint non-vacuity witnesses | — | `nonvacuity_section3_and_4`, `nonvacuity_framework` | `RefutationsAndWitnesses.lean` | Proved |

## Upstream Library Reuse

- `CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.Walrasian`:
  `Cslib.GameTheory.CombinatorialAuction.Allocation`, `Allocation.ext`, and `welfare`.
- `CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.GrossSubstitutes`:
  `Cslib.GameTheory.CombinatorialAuction.unitDemandValuation`, `unitDemandValuation_singleton`,
  `unitDemandValuation_nonneg`, `le_unitDemandValuation`, and `exists_mem_unitDemandValuation_eq`.
- `Cslib.Probability.PMF` and `CslibFrontier.Probability.PMF.Expect`:
  `Cslib.Probability.PMF.uniformOfFintype`, `uniformOfFinset`, and `sum_map_mul`.

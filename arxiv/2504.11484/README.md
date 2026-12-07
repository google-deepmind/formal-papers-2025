# The Coase Theorem and Ideal Exchanges (`arXiv:2504.11484v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Lü, *"The Coase Theorem and Ideal Exchanges"* (`arXiv:2504.11484v6`).

## Formalization Notes

The notes below record formal statement discrepancies identified while formalizing Daniel Lü, *"The Coase Theorem and Ideal Exchanges"* (`arXiv:2504.11484v6`, source file `The_Coase_Theorem_And_Ideal_Exchanges.tex`), together with the corresponding Lean counterexamples and amended formulations.

### 1. Strict Completeness on Equal Bundles (`(B3)` vs. `(B1)`)

- **Source location**: Section 3, Condition `(B3)` (`\label{Completeness}`, line 199) alongside Condition `(B1)` (`\label{asymmetry }`, line 195) of `arXiv:2504.11484v6`.
- **Note**: Condition `(B1)` states that for every agent $a_i$ and bundles $A, B \in \mathcal{P}(R)$, $(A, B) \in W(a_i) \implies (B, A) \notin W(a_i)$ (which forces irreflexivity $(A, A) \notin W(a_i)$). Condition `(B3)` is written without distinctness as $\forall A, B \in \mathcal{P}(R), (A, B) \in W(a_i) \lor (B, A) \in W(a_i)$. Instantiating $A = B = \emptyset$ yields $(\emptyset, \emptyset) \in W(a_0)$ by `(B3)` and $(\emptyset, \emptyset) \notin W(a_0)$ by `(B1)`, making `(B1)` and `(B3)` jointly unsatisfiable whenever the set of agents is nonempty.
- **Lean counterexample**: `Papers.arxiv_2504_11484.not_isAsymmetricPref_and_literalIsCompletePref` in [`Foundations.lean`](Papers/arxiv_2504_11484/Foundations.lean) proves `¬ (IsAsymmetricPref W ∧ LiteralIsCompletePref W)` for every preference profile `W` whenever `[Nonempty A]`.
- **Formalized statement**: Following the accompanying text describing $W(a_i)$ as a strict total order, completeness is restricted to distinct bundles $X \neq Y$ (`IsCompletePref`), yielding `IsRationalPref` (`ExchangeEconomy`), which is inhabited on every finite resource type (`ExchangeEconomy.ofRank`).

### 2. Executed Swap Benefit and Third-Party Invariance in `(C1)` vs. the Convergence Lemma

- **Source location**: Section 3, Condition `(C1)` (`\label{DoubleCoincidence}`, lines 212–221), and Section 4, Lemma 4.1 (`\label{ConvergenceLemma}`, lines 265–269) of `arXiv:2504.11484v6`.
- **Note**: Condition `(C1)` states that if there exist $i \neq j$ and $R_1, R_2$ forming a mutually beneficial bilateral swap at step $t$, then there exist $i \neq j$ and $R_1, R_2$ such that $\mathcal{I}_{t+1}(a_i) = (\mathcal{I}_t(a_i) \setminus R_1) \cup R_2$ and $\mathcal{I}_{t+1}(a_j) = (\mathcal{I}_t(a_j) \setminus R_2) \cup R_1$. Two constraints used in the proof of the Convergence Lemma are omitted from the symbolic consequent:
  1. The existentially quantified swap $(i, j, R_1, R_2)$ in the consequent is not required to be mutually beneficial (nor even to satisfy $R_1 \subseteq \mathcal{I}_t(a_i), R_2 \subseteq \mathcal{I}_t(a_j)$).
  2. No frame condition requires non-participating agents $k \notin \{i, j\}$ to retain $\mathcal{I}_{t+1}(a_k) = \mathcal{I}_t(a_k)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2504_11484.exists_counterexample_convergence_literal_C1` in [`BilateralBargaining.lean`](Papers/arxiv_2504_11484/BilateralBargaining.lean) exhibits a two-agent, two-resource rational exchange economy (`Fin 2`, `Fin 2`) and an alternating 2-cycle of valid partitions satisfying `(A1)`, `(A2)`, literal `(C1)` (`LiteralDoubleCoincidence`), and `(C2)` (`BilateralStagnation`) that never stabilizes.
  - `Papers.arxiv_2504_11484.exists_counterexample_convergence_no_frame_C1` in [`BilateralBargaining.lean`](Papers/arxiv_2504_11484/BilateralBargaining.lean) exhibits a four-agent, four-resource rational exchange economy (`Fin 4`, `Fin 4`) and an alternating 2-cycle satisfying `(A1)`, `(A2)`, beneficial-swap `(C1)` without third-party invariance (`NoFrameDoubleCoincidence`), and `(C2)` that also never stabilizes.
- **Formalized statement**: `DoubleCoincidence` in [`Foundations.lean`](Papers/arxiv_2504_11484/Foundations.lean) requires that when a beneficial bilateral swap exists at step $t$, step $t + 1$ executes a beneficial bilateral swap `IsBeneficialSwap W (I t) a b R₁ R₂` while preserving `I (t + 1) c = I t c` for all `c ≠ a, b`. Under `IsBilateralProcess`, finite-step stabilization holds in at most `|A| ^ |R|` steps (`convergence_lemma_card_bound` and `convergence_lemma` in [`BilateralBargaining.lean`](Papers/arxiv_2504_11484/BilateralBargaining.lean)).

### 3. Quantifier Scope in the Ideal Exchange Rule `(D1)`

- **Source location**: Section 5, Condition `(D1)` (`\label{D1}`, lines 340–343) of `arXiv:2504.11484v6`.
- **Note**: The symbolic display in `(D1)` places the existential quantifier over $\mathfrak{K}$ inside the antecedent,
  $$\exists \, \mathfrak{K} \neq \mathfrak{I}_t \in \mathcal{P}(R)^n \, \big[ \dots \big] \implies (\mathfrak{I}_{t+1} = \mathfrak{K}),$$
  closing the scope of $\exists \mathfrak{K}$ before the implication and leaving $\mathfrak{K}$ unbound in the consequent. Moreover, reading $\mathfrak{K}$ as universally quantified over all Pareto-improving distributions makes `(D1)` unsatisfiable whenever a distribution admits two distinct Pareto improvements $\mathfrak{K}_1 \neq \mathfrak{K}_2$.
- **Lean counterexample**: `Papers.arxiv_2504_11484.exists_not_universalIdealExchangeRule` in [`IdealExchanges.lean`](Papers/arxiv_2504_11484/IdealExchanges.lean) exhibits a two-agent, two-resource rational exchange economy (`Fin 2`, `Fin 2`) and a valid initial distribution `I₀` admitting two distinct Pareto improvements `K₁ ≠ K₂`, giving a counterexample to the existence of any trajectory satisfying `UniversalIdealExchangeRule`.
- **Formalized statement**: `IdealExchangeRule` in [`IdealExchanges.lean`](Papers/arxiv_2504_11484/IdealExchanges.lean) states that whenever at least one valid distribution Pareto-improves upon `I t`, `I (t + 1)` is a valid distribution that Pareto-improves upon `I t` (`IsDistribution (I (t + 1)) ∧ ParetoImproves W (I t) (I (t + 1))`).

### 4. Partition Validity on Competing Allocations in Definition 3.4, `(D1)–(D2)`, and Theorem 5.1

- **Source location**: Section 3, Definition 3.4 (`Pareto Optimality`, lines 254–258), and Section 5, `(D1)` (line 342), `(D2)` (line 346), and Theorem 5.1 (`The Coase Theorem`, lines 358–363) of `arXiv:2504.11484v6`.
- **Note**: Although Definition 3.1 defines a distribution as an $n$-tuple in $\mathcal{P}(R)^n$ satisfying `(A1)` (pairwise disjointness) and `(A2)` (full coverage of $R$), the symbolic quantifiers over alternative allocations $\mathfrak{K} \in \mathcal{P}(R)^n$ in Definition 3.4, `(D1)`, `(D2)`, and Theorem 5.1 omit the validity predicate `IsDistribution K`. Without restricting $\mathfrak{K}$ to valid partitions of $R$, any partition in a two-agent, one-resource economy where both agents prefer $\{x\}$ to $\emptyset$ is strictly dominated by the infeasible tuple $(\{x\}, \{x\}) \in \mathcal{P}(R)^2$ that duplicates $x$.
- **Lean counterexamples**:
  - `Papers.arxiv_2504_11484.exists_isParetoOptimal_not_literalUnrestricted` in [`Foundations.lean`](Papers/arxiv_2504_11484/Foundations.lean) shows a valid Pareto-optimal distribution in a two-agent, one-resource economy that fails `LiteralUnrestrictedParetoOptimal`.
  - `Papers.arxiv_2504_11484.not_literalUnrestrictedCoaseTheorem` in [`IdealExchanges.lean`](Papers/arxiv_2504_11484/IdealExchanges.lean) refutes `LiteralUnrestrictedCoaseTheorem` along a constant valid trajectory in that economy.
- **Formalized statement**: Restricting competing allocations $\mathfrak{K}$ to `IsDistribution K` in `IsParetoOptimal`, `IdealExchangeRule`, `IdealStagnationRule`, and `coase_theorem` (`coase_theorem_expanded`) yields unconditional finite-step convergence to a permanently Pareto-optimal distribution.

### 5. Additional Formalization Notes

- **Utility-difference quotient in Section 2, condition `(P1)` (`\label{Pareto Optimality in Edgeworth}`, lines 150–153)**: The textbook ratio criterion $(U_A(x_A', y_A') - U_A(x_A, y_A)) / (U_B(Q_x - x_A', Q_y - y_A') - U_B(Q_x - x_A, Q_y - y_A)) \in \mathbb{R}_{<0}$ for all $x_A' \neq x_A, y_A' \neq y_A$ fails even at interior Pareto optima when both agents' utilities strictly decrease at a suboptimal comparison point (producing a positive ratio) or when one agent is indifferent (producing a zero denominator). In Figure 1's `[0, 8] × [0, 6]` Cobb–Douglas economy, `Ω = (4, 3)` is genuinely Pareto optimal (`isEdgeworthParetoOptimal_cobbDouglas_omegaStar`), whereas `(P1)` fails at `(11 / 2, 2)` (`not_literalEdgeworthParetoRatio_cobbDouglas_omegaStar` in [`Preliminaries.lean`](Papers/arxiv_2504_11484/Preliminaries.lean)).
- **Preference-list quantifier display in the proof of Theorem 4.5 (Section 4, line 315)**: The displayed equivalence $\forall a_q \in \mathbb{A} \, [\exists (A, B) \in W(a_q) \iff \exists i \neq j \in [0, 2^m - 1] \, ((\alpha_i = A \land \alpha_j = B) \land i < j)]$ places $\exists (A, B)$ inside the left-hand side of $\iff$ rather than universally quantifying over bundles $A, B \in \mathcal{P}(R)$. The intended equivalence is proved in [`BilateralBargaining.lean`](Papers/arxiv_2504_11484/BilateralBargaining.lean) as `disproofPref_iff_exists_lt`.

## Source & Attribution

- **Title**: *The Coase Theorem and Ideal Exchanges*
- **Author(s)**: Daniel Lü
- **Copyright**: Copyright © 2025 Daniel Lü (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.11484 (`arXiv:2504.11484v6`); arXiv econ.TH (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, lemmas, propositions, and theorems across Sections 2–5 of `arXiv:2504.11484v6` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Where the literal symbolic formulas in `arXiv:2504.11484v6` contain formal statement discrepancies (such as missing distinctness on strict completeness, unbound or unframed consequent variables in transition rules, or omitted partition validity on competing allocations), both the literal predicates (with compiling counterexamples) and the repaired mathematical formulations (with full proofs) are formalized; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2 (`Preliminaries`, Figure 1, `(F1)`, `(P1)`) | [`Papers.arxiv_2504_11484.Preliminaries`](Papers/arxiv_2504_11484/Preliminaries.lean) | Edgeworth box `edgeworthBox`, complementary bundles `agentBBundle`, indifference curves `indifferenceCurveA` / `indifferenceCurveB`, division-free Pareto optimality `IsEdgeworthParetoOptimal` (bridged to `Multiobjective.IsEfficient`), Figure 1 Cobb–Douglas benchmark (`Ω = (4, 3)` vs. `ω_A = (6, 2)`), and disproof of the literal quotient condition `(P1)` |
| Section 3 (`Foundations`, `(A1)–(A2)`, `(B1)–(B3)`, `(C1)–(C2)`, Definitions 3.1–3.4) | [`Papers.arxiv_2504_11484.Foundations`](Papers/arxiv_2504_11484/Foundations.lean) | Ownership and covering axioms (`IsWellDefinedOwnership`, `HasNoUnclaimedResources`), finite resource partitions `IsDistribution` and `Distribution` (`\|Distribution A R\| = \|A\| ^ \|R\|`), rational strict total orders `IsRationalPref` (`ExchangeEconomy`), bilateral swap mechanics (`IsBeneficialSwap`, `swapBundles`, `DoubleCoincidence`, `BilateralStagnation`, `IsBilateralProcess`), trajectory existence `exists_isBilateralProcess_of_isDistribution`, projection function, and distributional Pareto optimality `IsParetoOptimal` |
| Section 4 (`Secondary Results`: Lemma 4.1, Proposition 4.2, Theorem 4.3, Proposition 4.4, Theorem 4.5) | [`Papers.arxiv_2504_11484.BilateralBargaining`](Papers/arxiv_2504_11484/BilateralBargaining.lean) | Convergence lemma (`convergence_lemma` and `convergence_lemma_card_bound`), counterexamples to convergence under literal and unframed `(C1)`, refutation of outcome invariance (`not_invarianceProp` and `not_isOutcomeInvariant_fin_add_two`), and primary disproof (`primary_disproof`) on the three-agent, three-resource economy (`disproofEconomy`) |
| Section 5 (`Primary Result`: `(D1)–(D2)`, Theorem 5.1) | [`Papers.arxiv_2504_11484.IdealExchanges`](Papers/arxiv_2504_11484/IdealExchanges.lean) | Multilateral Pareto improvement `ParetoImproves`, ideal exchange processes `IsIdealExchangeProcess`, formalization notes counterexamples for universal `(D1)` and partition-unrestricted competing allocations, the Coase theorem (`coase_theorem`, `coase_theorem_card_bound`, `coase_theorem_expanded`, `coase_theorem_of_initial`), and the three-agent cyclic exchange benchmark |
| Umbrella Re-export | [`Papers.arxiv_2504_11484`](Papers/arxiv_2504_11484/) | Public re-export of all four formalization modules |

## Building & Verification

From the repository root, run scoped builds and checks:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2504_11484'
lake exe axioms --module 'Papers.arxiv_2504_11484'
```

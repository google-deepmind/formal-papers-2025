# Understanding the Monty Hall Problem Through a Quantum Measurement Analogy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mo Li, *Understanding the Monty Hall Problem Through a Quantum Measurement Analogy* (`arXiv:2506.00012v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Mo Li, *Understanding the Monty Hall Problem Through a Quantum Measurement Analogy* (`arXiv:2506.00012v1`).

None.

## Source & Attribution

- **Title**: *Understanding the Monty Hall Problem Through a Quantum Measurement Analogy*
- **Author(s)**: Mo Li
- **Copyright**: Copyright © 2025 Mo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.00012 (`arXiv:2506.00012v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization models the generalized $(N, m, k, r)$ Monty Hall game ($N$ total doors, $m$ doors with prizes, contestant selects one door, host opens $k$ unchosen doors revealing $r$ prizes, and the contestant either stays or switches uniformly to one of the $N - k - 1$ remaining unopened doors) on canonical finite uniform probability spaces (`MeasureTheory.Measure.uniformOfFinset`), proved under standard Lean axioms:

- **Combinatorial Foundations** (`Papers.arxiv_2506_00012.Combinatorics`): finite configuration spaces of $m$-prize subsets, $k$-door host openings, general powerset-intersection fiber counts, hypergeometric fiber counts for $\lvert O \cap P \rvert = r$, fixed-opening prize fiber counts, nonemptiness of valid openings when $r \le k$, $r + 1 \le m$, and $k - r + 1 \le N - m$, and binomial absorption identities.
- **Informed Host** (`Papers.arxiv_2506_00012.InformedHost`): uniform probability space induced by any deliberate host selection policy revealing $r$ prizes among $k$ opened doors, conditional likelihoods $P(E \mid S_1) = P(E \mid S_0) = 1$, Bayes' theorem decomposition and posterior stay probability $P(S_1 \mid E) = m / N$, conditional switching probabilities given $S_1$ and $S_0$, switching win probability $P(\text{win by switching} \mid E) = \frac{(m / N)(N - 1) - r}{N - k - 1}$, conservation of expected prizes $P(S_1 \mid E) + r + (N - k - 1) P(\text{win by switching} \mid E) = m$, and the switching advantage threshold $r N < m k$.
- **Random Host** (`Papers.arxiv_2506_00012.RandomHost`): uniform joint probability space over prize sets, host door openings, and switch choices; conditioned partition law of total probability and Bayes' theorem; hypergeometric conditional likelihoods $P(E \mid S_1)$ and $P(E \mid S_0)$ connected to `TauCeti.Probability.hypergeometricWeight`; Bayesian posterior stay probabilities $P(S_1 \mid E) = (m - r) / (N - k)$ and $P(S_0 \mid E) = (N - m - k + r) / (N - k)$; conditional switching probabilities given $E \cap S_1$ and $E \cap S_0$; equality $P(\text{win by switching} \mid E) = (m - r) / (N - k)$; and unopened-door symmetry showing every unopened door has conditional prize probability $(m - r) / (N - k)$.
- **Concrete Specializations** (`Papers.arxiv_2506_00012.Examples`): an explicit deterministic informed-host policy (`canonicalInformedPolicy`) and exact evaluations and comparisons for $(N, m, k, r) = (3, 1, 1, 0)$ (informed stay $1/3 < 2/3$ switch, random stay $1/2 = 1/2$ switch) and $(100, 37, 3, 2)$ (informed stay $37/100 > 3463/9600$ switch, random stay $35/97 = 35/97$ switch).

Every mathematical equation and theorem in the preprint is formalized above; informal pedagogical analogies to quantum measurement (Sections 2.2, 4.1–4.2, and 5.4) and empirical Python Monte Carlo simulations (Section 5.3 and Appendix B) state no separate mathematical theorems.

## Module Map

- `Papers/arxiv_2506_00012.lean`: root module re-exporting all submodules.
- `Papers/arxiv_2506_00012/Combinatorics.lean`: subset counting and binomial identities.
- `Papers/arxiv_2506_00012/InformedHost.lean`: informed-host Bayesian and expectation-conservation theorems.
- `Papers/arxiv_2506_00012/RandomHost.lean`: random-host hypergeometric and Bayesian theorems.
- `Papers/arxiv_2506_00012/Examples.lean`: constructive informed policy and $(3,1,1,0)$ / $(100,37,3,2)$ evaluations.

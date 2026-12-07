# On Erdős Problem #648

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stijn Cambie, *"On Erdős problem #648"* (`arXiv:2503.22691`), proving the exact order of magnitude $g(n) = \Theta((n / \log n)^{1/2})$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Erdős problem #648*
- **Author(s)**: Stijn Cambie
- **Copyright**: Copyright © 2025 Stijn Cambie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.22691 (`arXiv:2503.22691v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes the paper's full mathematical content—the definition of admissible sequences and $g(n)$, the upper bound $g(n) = O((n / \log n)^{1/2})$, the lower bound $(n / \log n)^{1/2} = O(g(n))$, and the main theorem $g(n) = \Theta((n / \log n)^{1/2})$. The concluding remark concerning the conjectural constant $c \in [2, 2\sqrt{2}]$ and numerical explorations is informal commentary and is omitted.
- **Proof method & axioms**: Both bounds are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using Chebyshev's elementary prime-counting bounds (`Mathlib.NumberTheory.Chebyshev`) in place of the Prime Number Theorem and Dusart's estimates to establish the exact $\Theta((n / \log n)^{1/2})$ asymptotic order.
- **Version pin**: Based on the staged preprint `arXiv:2503.22691` (`main.tex`, dated `2025-03-13`).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Opening formulation (`0 < a_1 < ... < a_t ≤ n`, `P(a_i) > P(a_{i+1})`, `g(n)`) | [`Papers.arxiv_2503_22691.Basic`](Papers/arxiv_2503_22691/Basic.lean) | `IsAdmissibleSeq`, `erdos648G`, `isGreatest_admissibleLength`, `erdos648G_mono`, `erdos648G_four`, `three_le_erdos648G_eight` |
| Main theorem, upper bound proof | [`Papers.arxiv_2503_22691.UpperBound`](Papers/arxiv_2503_22691/UpperBound.lean) | `primeQuotient`, `IsAdmissibleSeq.primeQuotient_strictMono`, `erdos648G_le_add_primeCounting`, `erdos648G_le_sqrt_add_primeCounting`, `erdos648G_isBigO` |
| Main theorem, lower bound proof | [`Papers.arxiv_2503_22691.LowerBound`](Papers/arxiv_2503_22691/LowerBound.lean) | `greedySeq`, `greatestPrimeFactor_greedySeq`, `card_primes_le_erdos648G_of_sum_le`, `isBigO_erdos648G` |
| Main theorem (`g(n) = Θ((n / \log n)^{1/2})`) | [`Papers.arxiv_2503_22691.Main`](Papers/arxiv_2503_22691/Main.lean) | `erdos648G_isTheta`, `erdos648G_isTheta_rpow` |
| Package umbrella | [`Papers.arxiv_2503_22691`](Papers/arxiv_2503_22691/) | Re-exports `Basic`, `UpperBound`, `LowerBound`, and `Main` |

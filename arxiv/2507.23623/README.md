# Ramsey numbers for $1$-degenerate $3$-graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Allen, Simona Boyadzhiyska, and Matías Pavez-Signé, *Ramsey numbers for $1$-degenerate $3$-graphs* (`arXiv:2507.23623`), built on `TauCeti.UniformHypergraph`, `Mathlib.Combinatorics.SimpleGraph`, and `SimpleGraph.binomialRandom` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Ramsey numbers for 1-degenerate 3-graphs*
- **Author(s)**: Peter Allen, Simona Boyadzhiyska, Matías Pavez-Signé
- **Copyright**: Copyright © 2026 Peter Allen, Simona Boyadzhiyska, Matías Pavez-Signé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23623 (`arXiv:2507.23623v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, and theorems in `main.tex` unconditionally under standard Lean axioms:

1. **Generalised hedgehogs and $1$-degeneracy (`Basic.lean`)**: Formalizes $2$-colour $r$-uniform hypergraph Ramsey numbers $R(G, H)$ and $R(G)$ (`IsTwoColorRamsey`, `ramseyNumber`, `diagRamseyNumber`), finiteness via the Erdős–Rado hypergraph Ramsey theorem, standard and generalised $3$-uniform hedgehogs (`IsGeneralisedHedgehog`, `IsStandardHedgehog`), the proof that every generalised hedgehog is $1$-degenerate (`IsGeneralisedHedgehog.isDegenerate_one`), and the $6$-body, $9$-spike witness from Figure 1 (`figOneHedgehog`).
2. **Sparse random graph existence (`RandomGraph.lean`)**: Proves Lemma 3 (`lemma:randomgraphs`) directly on the binomial random graph $G(N, p)$ (`SimpleGraph.binomialRandom`) via union bounds and multiplicative Chernoff concentration, obtaining for all sufficiently large $n$ an $N$-vertex graph ($N = \lfloor n^{3/2} / (10^6 \log n) \rfloor$) with maximum degree at most $3n / (2 \cdot 10^3)$, no $K_{10}$, and no independent set of size $\ge \sqrt{n}/50$.
3. **Ramsey lower bound (`LowerBound.lean`)**: Constructs the $n$-vertex generalised hedgehog $H^*$ with body size $\lceil \sqrt{n}/50 \rceil$ and $\lceil n/100 \rceil$ spikes on each pair among the first $10$ body vertices, and proves Theorem 1 (`thm:genheg-lb`), $R(H^*) \ge c\, n^{3/2} / \log n$ ($c = 1 / (2 \cdot 10^6)$), as well as the asymmetric bound $R(S_n, H^*) \ge c\, n^{3/2} / \log n$ for every $n$-vertex standard hedgehog $S_n$, refuting the remaining open cases of the hypergraph Burr–Erdős conjecture.
4. **Asymmetric Ramsey upper bound (`UpperBound.lean`)**: Proves the pair-codegree dichotomy Lemma 4 (`lem:onlyone`, `exists_few_red_or_blue_pairs`) and Theorem 2 (`thm:genheg-ub`, `exists_generalisedHedgehog_ramsey_upper_bound`), showing $R(H, H') \le 10\, n^{3/2}$ for all $n$-vertex $3$-uniform generalised hedgehogs $H, H'$ by embedding the body along a degeneracy ordering of its $2$-shadow graph and extending greedily to the spikes.
5. **Generalised hedgehog decomposition (`Decomposition.lean`)**: Proves Lemma 5 (`lemma:hedgehogs`, `exists_generalisedHedgehog_decomposition`), decomposing any $1$-degenerate $3$-uniform hypergraph without isolated vertices into edge-disjoint generalised hedgehogs by iteratively peeling a maximal non-co-edge set of degree-$1$ vertices, together with a $5$-vertex, $3$-edge witness (`threeEdgeNonHedgehog`) requiring at least two pieces.

## Section-to-Module Mapping

| Source (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`lines 217–280`, `fig:hedgehog`) | `Papers/arxiv_2507_23623/Basic.lean` | `IsTwoColorRamsey`, `ramseyNumber`, `diagRamseyNumber`, `IsGeneralisedHedgehog`, `IsStandardHedgehog`, `IsGeneralisedHedgehog.isDegenerate_one`, `figOneHedgehog` |
| Section 2, Lemma 3 (`lemma:randomgraphs`) | `Papers/arxiv_2507_23623/RandomGraph.lean` | `exists_sparse_ramsey_graph` |
| Section 1–2, Theorem 1 (`thm:genheg-lb`) & remark | `Papers/arxiv_2507_23623/LowerBound.lean` | `exists_generalisedHedgehog_ramsey_lower_bound`, `asymmetric_standard_generalisedHedgehog_ramsey_lower_bound` |
| Section 1–2, Lemma 4 (`lem:onlyone`) & Theorem 2 (`thm:genheg-ub`) | `Papers/arxiv_2507_23623/UpperBound.lean` | `colorTripleCount`, `sparseColorPairs`, `exists_few_red_or_blue_pairs`, `colorSparseGraph`, `bodyShadowGraph`, `exists_generalisedHedgehog_ramsey_upper_bound` |
| Section 3, Lemma 5 (`lemma:hedgehogs`) | `Papers/arxiv_2507_23623/Decomposition.lean` | `restrictEdgesToSubtype`, `exists_generalisedHedgehog_decomposition`, `threeEdgeNonHedgehog`, `exists_oneDegenerate_noIsolated_decomposition_nontrivial` |
| Top-level re-export | `Papers/arxiv_2507_23623.lean` | Imports and summarizes all modules under `namespace Papers.arxiv_2507_23623` |

# A Note on the Complexity of Defensive Domination

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *A Note on the Complexity of Defensive Domination* by Steven
Chaplick, Grzegorz Gutowski, and Tomasz Krawczyk (`arXiv:2504.14390`, MFCS 2025,
DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35). Every definition, observation, lemma,
algorithm, theorem, and reduction in the paper (including Appendix A) is formalized without `sorry`
under standard Lean axioms on canonical `Mathlib`, `Cslib.Complexity`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *A Note on the Complexity of Defensive Domination*
- **Author(s)**: Steven Chaplick, Grzegorz Gutowski, Tomasz Krawczyk
- **Copyright**: Copyright (c) 2025 Steven Chaplick, Grzegorz Gutowski, Tomasz Krawczyk (`\Copyright{Steven Chaplick, Grzegorz Gutowski, Tomasz Krawczyk}`)
- **Source**: https://arxiv.org/abs/2504.14390 (`arXiv:2504.14390v1`); DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35; Published (MFCS 2025, LIPIcs vol. 345, pp. 35:1–35:13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module and Result Overview

All paper-specific declarations live in `namespace Papers.arxiv_2504_14390` across the modules
under `Papers/arxiv_2504_14390/`. Reusable textbook results on closed-interval graphs and
polynomial-time interval reconstruction are formalized under
`PaperLib/Combinatorics/SimpleGraph/IntervalGraph/` (under `namespace PaperLib`), and
complexity classes (`P`, `NP`, `coNP`, `SigmaP 2`, `W 1`) and standard benchmark problems
(`DominatingSet`, `Clique`, `SigmaSAT 2`) are reused directly from `Cslib.Complexity`.

| Module | Paper Section / Claim | Key Lean Declarations |
| --- | --- | --- |
| `Sigma2ThreeSAT.lean` | Appendix A Problem 11 & strict `c > 6` normal form | `Sigma2ThreeCNF`, `sigma2ThreeCNF`, `strictSigma2ThreeCNF`, `sigma2ThreeCNF_sigmaPComplete`, `toStrictSigma2ThreeCNF`, `strictSigma2ThreeCNF_sigmaPComplete` |
| `Defs.lean` | §1 Observation 1, star separation `K_{1, t}`, Problems 1–11 | `isDefensiveDominatingSet_iff_hall`, `isDefensiveDominatingMultiset_iff_hall`, `le_card_of_isDefensiveDominatingSet_two_starGraph`, `exists_isDefensiveDominatingMultiset_two_starGraph`, `defensiveDominatingSet`, `defensiveDominatingMultiset`, `kDefensiveDominatingSet`, `aDefensiveDominatingMultiset`, `existential2LevelSAT_sigmaPComplete`, `existential2Level3CNF_sigmaPComplete`, `goodDefense`, `badDefense`, `hallSet`, `cliqueNodeDeletion` |
| `ClassicalComplexity.lean` | §1 Classical NP-completeness (`defensive_domination.tex:157, 175–194`) | `dominatingSetAtMost_npComplete`, `kDefensiveDominatingSet_npComplete`, `aDefensiveDominatingMultiset_npComplete` |
| `Parameterized.lean` | §1 Lemma 2 (`lem:w1`) | `hallSet_npComplete`, `hallSet_wHard`, `badDefense_npComplete`, `badDefense_wHard`, `goodDefense_coNPComplete` |
| `RutenburgGadget.lean`, `CliqueNodeDeletion.lean` | §2 Theorem 3 (`thm:rutenburg`) & Appendix A | `rutenburgReduction`, `rutenburgReduction_mem_iff`, `computableInPolyTime_rutenburgReduction`, `cliqueNodeDeletion_sigmaPComplete` |
| `MainReductionGadget.lean`, `MainReduction.lean` | §1 & §2 Theorem 1 (`thm:main`) | `defensiveDominatingSet_mem_SigmaP`, `defensiveDominatingMultiset_mem_SigmaP`, `cndToDefensiveDom`, `cndToDefensiveDom_mem_set_iff`, `cndToDefensiveDom_mem_multiset_iff`, `computableInPolyTime_cndToDefensiveDom`, `defensiveDominatingSet_sigmaPComplete`, `defensiveDominatingMultiset_sigmaPComplete` |
| `IntervalGreedy.lean`, `IntervalGraphs.lean` | §3 Observations 2–3 (`obs:proper`, `obs:span`), Lemma 3 (`lem:block`), Algorithm 1 (`alg:greedy`), Theorem 2 (`thm:interval`) | `exists_isProperMultiset_counters`, `multisetCount_closedNbr_lt_of_intervalSum_subset`, `setCount_closedNbr_lt_of_intervalSum_subset`, `IsBlockDefense.isDefensiveDominatingMultiset`, `greedyDefense`, `greedyDefense_isDefensiveDominatingMultiset`, `card_greedyDefense_le`, `execGreedyDefense`, `computableInPolyTime_execGreedyDefense`, `isIntervalGraph_mem_P`, `defensiveDominatingMultisetOnIntervalGraphs_mem_P`, `defensiveDominatingMultiset_intervalSubtype_mem_P`, `intervalDefensiveDominatingMultiset_mem_P`, `exists_intervalMultisetDomInstance_of_isIntervalGraph`, `defensiveDominatingMultisetOnIntervalGraphs_witness` |

## Formalization Notes

- **Section 2 defense-budget constant (`defensive_domination.tex:281`, `arXiv:2504.14390`)**: In
  the construction of `(G', k, ℓ)` from a `CliqueNodeDeletion` instance `(G, s, t)` with `n = |V(G)|`
  and `k = n + s`, line 281 writes `ℓ = 4(n + s) + n t - (t - 1)`, whereas summing the explicit
  defender allocations in lines 306 and 348 gives
  `(n + s) + n t + (k + (k - (t + 1)) + k) = 4(n + s) + n t - (t + 1)`. With the two-unit larger
  budget `4(n + s) + n t - (t - 1)`, the negative `CliqueNodeDeletion` instance `(K₆, s = 1, t = 4)`
  (which satisfies all standing assumptions `t ≥ 4`, `1 ≤ s < n`, and `n + s = 7 > C(4, 2) = 6`,
  verified in `Papers.arxiv_2504_14390.sec2Gadget_paperDefenseBudget_hypotheses_witness`) admits a
  `7`-defensive dominating set of cardinality `49` in `G'` by placing double defenders at three
  vertices of `K₆`, while no `7`-defensive dominating set or multiset of cardinality `47` exists;
  this is verified under standard Lean axioms in
  `Papers.arxiv_2504_14390.sec2Gadget_paperDefenseBudget_counterexample`. The reduction
  `Papers.arxiv_2504_14390.cndToDefensiveDom` uses the exact sum `ℓ = 4(n + s) + n t - (t + 1)`,
  establishing Theorem 1 in full.

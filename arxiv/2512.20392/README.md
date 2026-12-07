# Disproof of the Odd Hadwiger Conjecture (`arXiv:2512.20392`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcus Kühn, Lisa Sauermann, Raphael Steiner, and Yuval Wigderson, *Disproof of the odd Hadwiger conjecture* (`arXiv:2512.20392`).

## Overview and Scope

Every compiled definition, lemma, proposition, and theorem in `main.tex` (Sections 1–6 and Appendix A) is formalized inside `namespace Papers.arxiv_2512_20392` and proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or megatheorems.

Key headline results exported via `Papers.arxiv_2512_20392`:

- **Disproof of the odd Hadwiger conjecture (`conj:odd hadwiger`)**:
  `Papers.arxiv_2512_20392.not_oddHadwigerConjecture : ¬ SimpleGraph.OddHadwigerConjecture`
- **Theorem `thm:main`**:
  - `Papers.arxiv_2512_20392.exists_graph_chromaticNumber_ge_not_hasOddCliqueMinor`: for every $\delta > 0$ and all sufficiently large $t$, there exists a finite graph $G$ with $\chi(G) \ge (\frac{3}{2} - \delta)t$ avoiding $K_t$ as an odd minor.
  - `Papers.arxiv_2512_20392.exists_counterexample_oddHadwiger`: for every sufficiently large $t$, there exists a finite graph $G$ with $\chi(G) \ge t$ avoiding $K_t$ as an odd minor.
- **Theorem `thm:main alpha=2`**:
  `Papers.arxiv_2512_20392.exists_graph_indepNum_le_two_not_hasOddCliqueMinor`: for every $\eta > 0$ and all sufficiently large $n$, there exists an $n$-vertex graph $G$ with $\alpha(G) \le 2$ avoiding $K_t$ as an odd minor for all $t \ge (\frac{1}{3} + \eta)n$.
- **Theorem `thm:odd pairing`**:
  `Papers.arxiv_2512_20392.exists_graph_indepNum_le_two_not_hasOddConnectedPairing`: for every $\varepsilon > 0$ and all sufficiently large $n$, there exists an $n$-vertex graph $G$ with $\alpha(G) \le 2$ containing no odd connected pairing of size at least $\varepsilon n$.
- **Proposition `prop:stupid` and Gallai's Theorem `thm:gallai` (Appendix A)**:
  - `Papers.arxiv_2512_20392.gallai_complete_bipartition`
  - `Papers.arxiv_2512_20392.colorable_ceil_three_halves_sub_one_of_not_hasOddCliqueMinor`
  - `Papers.arxiv_2512_20392.chromaticNumber_toNat_le_ceil_three_halves_of_not_hasOddCliqueMinor`

## Module Map

### Paper Modules (`Papers/arxiv_2512_20392/`)

| Module | Source correspondence | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_20392.lean` | Public barrel | Re-exports all paper modules under `Papers.arxiv_2512_20392`. |
| `Defs.lean` | Sections 2–4 (`sec:construction`) | Parameters $m, p, q^*, q_{\mathrm{thin}}$, $s$-pairings, odd connected pairings, $\varepsilon$-respectful maps, deterministic graphs $H_R', H_B', H_0, H, G = \overline{H}$, and $\Gamma$. |
| `ProbSpace.lean` | Sections 3–4 (`sec:probabilistic lemmas`) | 6-factor finite product space `Sample n`, thinning coupling, $R \leftrightarrow B$ swap symmetry, product disintegration, and events $\mathcal{D}_X, \mathcal{F}_X, \mathcal{E}(\varepsilon), \mathcal{T}_X$. |
| `CombinatorialLemmas.lean` | Sections 4.1, 4.3 | `lem:closed by cherries`, `lem:respectful yields many edges`, edge/degree bounds on $\Gamma$, and pairing-to-minor / chromatic-number reductions. |
| `ChernoffAndConcentration.lean` | Section 6.1, 6.3 | `lemma: chernoff`, `lemma: talagrand`, `lem:easy chernoff`, and `lem:easy chernoff triangles`. |
| `RandomFunctions.lean` | Section 5 (`sec:coupling`) | `lem:random coupling` ($\mathcal{E}(\varepsilon)$ holds with high probability for $0 < \varepsilon < 1/10$). |
| `RandomGraphs.lean` | Sections 6.1–6.2 | `lem:first-two-sparsifications` and `lemma: one connection survives`. |
| `MainTheorems.lean` | Sections 1, 3, 4.2–4.3 | Per-pairing bound `eq:to-show-one-P`, `thm:odd pairing`, `thm:main alpha=2`, `thm:main`, and `not_oddHadwigerConjecture`. |
| `AppendixOptimality.lean` | Appendix A (`appendix:optimality`) | Gallai's theorem `thm:gallai` (on canonical `SimpleGraph.IsChromaticCritical`) and optimality Proposition `prop:stupid`. |

### Supporting Library Modules (`PaperLib/`)

- `PaperLib.Combinatorics.GraphMinor.OddMinorIndependence`: color normalization, complete-join gluing, and Kawarabayashi–Song's 2007 theorem that every finite graph with $\alpha(G) \le 2$ contains an odd $K_{\lceil |V|/3 \rceil}$-minor.
- `PaperLib.Probability.Concentration.SelfBounding`: McDiarmid–Reed (2006) lower-tail Bernstein concentration for $r$-lower-certifiable functions on finite product probability spaces.

## Source & Attribution

- **Title**: *Disproof of the Odd Hadwiger Conjecture*
- **Author(s)**: Marcus Kühn, Lisa Sauermann, Raphael Steiner, Yuval Wigderson
- **Copyright**: Copyright © 2025 Marcus Kühn, Lisa Sauermann, Raphael Steiner, Yuval Wigderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20392 (`arXiv:2512.20392v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

**Source**: Marcus Kühn, Lisa Sauermann, Raphael Steiner, Yuval Wigderson, *Disproof of the odd Hadwiger conjecture* (`arXiv:2512.20392`).

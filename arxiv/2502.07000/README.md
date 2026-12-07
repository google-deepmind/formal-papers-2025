# Multimodal Search on a Line (`arXiv:2502.07000v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Multimodal Search on a Line* by Jared Coleman, Dmitry Ivanov, Evangelos Kranakis, Danny Krizanc, and Oscar Morales Ponce (`arXiv:2502.07000v1`). All 6 algorithms, 4 lemmas, and 7 theorems in the paper are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Multimodal Search on a Line*
- **Author(s)**: Jared Coleman, Dmitry Ivanov, Evangelos Kranakis, Danny Krizanc, Oscar Morales Ponce
- **Copyright**: Copyright © 2025 Jared Coleman, Dmitry Ivanov, Evangelos Kranakis, Danny Krizanc, Oscar Morales Ponce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07000v1 (`arXiv:2502.07000v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In the $p$-mode linear search problem, a unit-speed searcher starts at the origin of $\mathbb{R}$ and must explore an unknown target point $x \in \mathbb{R}$ (with $|x| \ge 1$) in all $p \ge 1$ sensing modes, operating in at most one mode at a time. The competitive ratio of an algorithm $\mathcal{A}$ is $\mathrm{CR}_{\mathcal{A}} = \sup_{x \in \mathbb{R}} T_{\mathcal{A}}(x) / |x|$, where $T_{\mathcal{A}}(x)$ is the first time at which $x$ has been visited in every mode $m \in \mathrm{Fin}\,p$.

The paper establishes tight optimal competitive ratios for all $p \ge 1$:
- For **odd $p \ge 1$**, the optimal competitive ratio is $2p + 3 + \sqrt{8(p + 1)}$ (matching the classical cow-path constant $9$ at $p = 1$).
- For **even $p \ge 2$**, the optimal competitive ratio is the unique root $c^*(p) \in (2p + 3 + \sqrt{8(p - 1)}, 2p + 3 + \sqrt{8p})$ of the discriminant equation $D_p(c) = 0$ (Theorems 2, 4, and 5).
- In Section 4, replacing the idealized continuous-limit `ThoroughSearch` primitive with finite-turn `CompliantThoroughSearch` (Algorithm 6) yields practical finite-turn algorithms within any additive $\varepsilon > 0$ of optimal using $O(\log(p / \varepsilon))$ calls to `CellSearch` per round (Theorems 6 and 7).

## Module Structure

All declarations live in `namespace Papers.arxiv_2502_07000` and are re-exported by `Papers/arxiv_2502_07000.lean`:

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2502_07000/Defs.lean` | `Segment p`, `IsChain`, `DiscreteSearch p`, general approximable `SearchAlgorithm p`, `explorationTime`, `pointCR`, `competitiveRatio`, `thoroughFactor`. |
| `Papers/arxiv_2502_07000/Crossing.lean` | 1D crossing parity (`odd_crossingCount_iff`), Banach-indicatrix weighted interval packing (`sum_weighted_intervals_le_totalDuration`), trajectory slicing (`DiscreteSearch.slice`, `DiscreteSearch.multiSlice`), and the $p$-mode crossing lower bound (`p_le_crossingCount_multiSlice_of_explored`). |
| `Papers/arxiv_2502_07000/Discriminant.lean` | Discriminant $D_p(c)$ analysis (**Lemma 1**), optimal parameters (`oddOptA`, `oddOptCR`, `evenOptA`, `evenOptR`, `evenOptCR`), tight bounds (**Theorem 5**), and generalized Beck–Newman recurrence lemma (**Lemma 2**). |
| `Papers/arxiv_2502_07000/RoundGeometry.lean` | **Algorithms 1–2** (`cellSearchSegments`, `thoroughCellSegments`, `partitionedThoroughSegments`, `discreteThoroughSegments`), round coordinates, and cell-level visit-time lemmas. |
| `Papers/arxiv_2502_07000/MultimodalAlg.lean` | **Algorithms 3–5** (`oddAlg`, `evenAlg`) constructed as genuine approximable `SearchAlgorithm p` limits of finite-turn `DiscreteSearch p` approximations. |
| `Papers/arxiv_2502_07000/UpperBounds.lean` | Exact competitive-ratio upper bounds for odd $p$ (**Theorem 1**) and even $p$ (**Theorem 2**). |
| `Papers/arxiv_2502_07000/PeriodExtraction.lean` | Central-island extraction (`periodTime`, `periodRadius`, `period_invariants`) for arbitrary finite-competitive-ratio `SearchAlgorithm p`. |
| `Papers/arxiv_2502_07000/OddLowerBound.lean` | Exponential period growth (**Lemma 3**) and matching odd-mode lower bound (**Theorem 3**). |
| `Papers/arxiv_2502_07000/EvenLowerBound.lean` | Refined period finish times (`periodFinishTime`, `periodFinishRadius`) and matching even-mode lower bound (**Theorem 4**). |
| `Papers/arxiv_2502_07000/CompliantCore.lean` | **Algorithm 6** (`compliantCellCount`, `compliantCellWidths`, `compliantThoroughSegments`), **Lemma 4** (`replacing_thorough`), and `replacing_thorough_counterexample`. |
| `Papers/arxiv_2502_07000/CompliantOdd.lean` | Finite-turn practical odd-mode algorithm (`compliantOddAlg`), **Theorem 6** (`odd_compliant`), and `odd_compliant_large_eps_counterexample`. |
| `Papers/arxiv_2502_07000/CompliantEven.lean` | Finite-turn practical even-mode algorithm (`compliantEvenAlg`), **Theorem 7** (`even_compliant`), `even_compliant_large_eps_counterexample`, and unconditional joint witnesses. |

## Main Results

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2502_07000.*`) | Module |
| :--- | :--- | :--- |
| Algorithm 1 (`alg:cellsearch`, lines 298–311) | `cellSearchSegments` | `RoundGeometry` |
| Algorithm 2 (`alg:discrete-thorough`, lines 317–335) | `discreteThoroughSegments` | `RoundGeometry` |
| Algorithm 3 (`alg:thorough`, lines 341–353) | Phase-1 speed-$1/p'$ limit inside `multimodalAlg` | `MultimodalAlg` |
| Algorithm 4 (`alg:odd`, lines 387–400) | `oddAlg` | `MultimodalAlg` |
| **Theorem 1** (`thm:odd_upbound`, lines 402–404) | `odd_upbound` | `UpperBounds` |
| **Lemma 1** (`lem:discrim_behavior`, lines 431–433) | `discrim_behavior` | `Discriminant` |
| Algorithm 5 (`alg:even`, lines 456–472) | `evenAlg` | `MultimodalAlg` |
| **Theorem 2** (`thm:even_upbound`, lines 474–480) | `even_upbound` | `UpperBounds` |
| **Lemma 2** (`lem:general_becknewman`, lines 589–591) | `general_becknewman` | `Discriminant` |
| **Theorem 3** (`thm:odd_lowbound`, lines 615–617) | `odd_lowbound` | `OddLowerBound` |
| **Theorem 4** (`thm:even_lowbound`, lines 658–660) | `even_lowbound` | `EvenLowerBound` |
| **Lemma 3** (`lem:min_x_growth`, lines 665–668) | `min_x_growth` | `OddLowerBound` |
| **Theorem 5** (`thm:even_cr_bounds`, lines 785–787) | `even_cr_bounds` | `Discriminant` |
| Algorithm 6 (`alg`, lines 807–828) | `compliantThoroughSegments`, `compliantCellCount`, `compliantCellWidths` | `CompliantCore` |
| **Lemma 4** (`lem:replacing_thorough`, lines 830–836) | `replacing_thorough` | `CompliantCore` |
| **Theorem 6** (`thm:odd_compliant`, lines 859–861) | `odd_compliant` | `CompliantOdd` |
| **Theorem 7** (`thm:even_compliant`, lines 884–886) | `even_compliant` | `CompliantEven` |

Concrete non-degenerate joint witnesses verifying the hypotheses and values of Theorems 1–7 are provided in `CompliantEven.lean`: `odd_p1_classical_witness` ($p = 1$, optimal $\mathrm{CR} = 9$), `odd_p7_exact_witness` ($p = 7$, $a = 3/2$, $\mathrm{CR} = 25$), and `joint_even_and_compliant_witness` (even $p = 2$ and compliant odd $p = 3$ with $\varepsilon = 1/10$).

## Formalization Notes

During formalization of Section 4 of `arXiv:2502.07000v1`, two omitted side conditions on parameter regimes were identified and made explicit, with compiling counterexamples illustrating the boundary behavior:

1. **Lemma 4 (`lem:replacing_thorough`, `main.tex:830-836`)**: The source statement asks for an arbitrary search algorithm with $\mathrm{CR}_{\mathcal{A}} \le c$ calling `ThoroughSearch` over a segment of length $\delta$ from $x_{\text{init}}$, without explicitly assuming $p' < c + \varepsilon$ (where $p' = p$ for odd $p$ and $p' = p + 1$ for even $p$, and $2 \le p$, $x_{\text{init}} \ne 0$, $\delta > 0$, $\varepsilon > 0$). When $c + \varepsilon \le p'$, the cell-growth factor $b = (c + \varepsilon - 1) / (p' - 1)$ satisfies $b \le 1$, so the uncapped geometric cell widths may fail to cover $\delta$ (preventing the `while` loop in Algorithm 6 from terminating) and the logarithm argument $1 + (c + \varepsilon - p')\delta / (\varepsilon |x_{\text{init}}|)$ in `main.tex:833` can become negative.
   - Witness: `Papers.arxiv_2502_07000.replacing_thorough_counterexample` (`CompliantCore.lean`), instantiated at $p = 3$, $x_{\text{init}} = 1$, $\delta = 1/10$, $c = 6/5$, $\varepsilon = 1/10$, where a `ThoroughSearch` call starting at $T_0 = 1$ achieves $\mathrm{CR} \le c$ on all $x \in (1, 1 + \delta]$, yet $b = 3/20 < 1$, every partial sum of uncapped cell widths is strictly below $\delta$, and the logarithm argument is $-7/10 < 0$.
   - Repair: `Papers.arxiv_2502_07000.replacing_thorough` adds the explicit condition `(thoroughFactor p : ℝ) < c + ε` (together with `2 ≤ p`, `xInit ≠ 0`, `0 < δ`, `0 < ε`), which holds automatically in Theorems 6 and 7 since $p' < \mathrm{CR}_{\mathrm{opt}}$.

2. **Theorems 6 and 7 (`thm:odd_compliant`, `main.tex:859-861`; `thm:even_compliant`, `main.tex:884-886`)**: The source statements write the exact equality $\mathrm{CR}_{\mathcal{B}} = \mathrm{CR}_{\mathcal{A}} + \varepsilon$ for any $\varepsilon > 0$. When $\varepsilon$ exceeds $(p' - 1) \cdot (\delta_i / |x_{\text{init}, i}|)$ (namely $(p - 1)(a^2 - 1)$ for odd $p \ge 3$ and $p r (a^2 - 1)$ for even $p \ge 2$), the very first cell width of Algorithm 6 is clamped to the entire interval length $\delta_i$, so Algorithm 6 makes only a single `CellSearch` call per round and achieves a competitive ratio strictly smaller than $\mathrm{CR}_{\mathrm{opt}} + \varepsilon$.
   - Witnesses: `Papers.arxiv_2502_07000.odd_compliant_large_eps_counterexample` ($p = 3$, $\varepsilon = 10$, `CompliantOdd.lean`) and `Papers.arxiv_2502_07000.even_compliant_large_eps_counterexample` ($p = 2$, $\varepsilon = 200$, `CompliantEven.lean`).
   - Repair: `Papers.arxiv_2502_07000.odd_compliant` and `Papers.arxiv_2502_07000.even_compliant` prove the exact identity $\mathrm{CR} = \mathrm{CR}_{\mathrm{opt}} + \min(\varepsilon, (p' - 1)(\delta_i / |x_{\text{init}, i}|))$ for every $\varepsilon > 0$, together with the upper bound $\mathrm{CR} \le \mathrm{CR}_{\mathrm{opt}} + \varepsilon$ for all $\varepsilon > 0$, exact equality $\mathrm{CR} = \mathrm{CR}_{\mathrm{opt}} + \varepsilon$ whenever $\varepsilon \le (p' - 1)(\delta_i / |x_{\text{init}, i}|)$, and the paper's `CellSearch` call-count upper bounds for all $\varepsilon > 0$.

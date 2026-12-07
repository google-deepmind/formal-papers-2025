# Planar Turán Number of Quasi-Double Stars (`arXiv:2507.11860v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two compiled statements in `quasi-DS-submit.tex` (`arXiv:2507.11860v1`) omit hypotheses present in their proofs and do not hold as stated without those hypotheses; both are accompanied by compiling counterexamples and sharp amended theorems in `Main.lean` and `Preliminaries.lean` under standard Lean axioms.

### 1. Theorem 1.2, parts (2)–(3): Missing divisibility hypotheses on lower bounds

- **Source location**: `quasi-DS-submit.tex:156-167`, Theorem 1.2 (`thm-h+k=6`), lines 162 and 164 (`arXiv:2507.11860v1`).
- **Note**: Part (2) states unconditionally for $h + k = 6$ that $\frac{9}{4}n \le \mathrm{ex}_{\mathcal{P}}(n, W_{h,k}) \le \frac{5}{2}n$, and part (3) states unconditionally that $\frac{5}{2}n \le \mathrm{ex}_{\mathcal{P}}(n, W_{2,5}) \le \frac{17}{6}n$. However, for any $n \ge 3$, Euler's bound gives $\mathrm{ex}_{\mathcal{P}}(n, H) \le 3n - 6$, which is strictly smaller than $\frac{9}{4}n$ for $3 \le n \le 7$ (e.g., $15 < \frac{63}{4}$ at $n = 7$) and strictly smaller than $\frac{5}{2}n$ for $3 \le n \le 11$ (e.g., $27 < \frac{55}{2}$ at $n = 11$).
- **Counterexamples (`Main.lean`)**:
  - `Papers.arxiv_2507_11860.erratum_thm_h_add_k_eq_six_part2_counterexample` (`n = 7`, $W_{2,4}$): proves `(planarExtremalNumber 7 (quasiDoubleStar 2 4) : ℝ) < (9 / 4 : ℝ) * 7`.
  - `Papers.arxiv_2507_11860.erratum_thm_h_add_k_eq_six_part2_one_five_counterexample` (`n = 7`, $W_{1,5}$): proves `(planarExtremalNumber 7 (quasiDoubleStar 1 5) : ℝ) < (9 / 4 : ℝ) * 7`.
  - `Papers.arxiv_2507_11860.erratum_thm_h_add_k_eq_six_part3_counterexample` (`n = 11`, $W_{2,5}$): proves `(planarExtremalNumber 11 (quasiDoubleStar 2 5) : ℝ) < (5 / 2 : ℝ) * 11`.
- **Adjusted formulation (`LowerBounds.lean`, `Main.lean`)**: Adding the divisibility hypotheses `8 ∣ n` (i.e., `(h + k + 2) ∣ n`) to the lower bound of part (2) and `12 ∣ n` to the lower bound of part (3) matches the disjoint-copy constructions in Section 3 (`quasi-DS-submit.tex:246-250`) and is proved in `planarExtremalNumber_quasiDoubleStar_of_sum_eq_six`, `planarExtremalNumber_quasiDoubleStar_two_five`, `thm_planarExtremalNumber_quasiDoubleStar`, and `thm_planarExtremalNumber_caterpillarGraph`.

### 2. Lemma 2.6: Missing minimum component-size hypothesis $|C| \ge 3$

- **Source location**: `quasi-DS-submit.tex:217-218`, Lemma 2.6 (`C-edge`, `arXiv:2507.11860v1`).
- **Note**: Lemma 2.6 states that if $C$ is a component of a planar graph $G$ on $n$ vertices with $e(G - C) \le \tau(n - |C|)$ and $|C| \le \frac{6}{3 - \tau}$ ($\tau < 3$), then $e(G) \le \tau n$. The proof applies Lemma 2.1 ($e(C) \le 3|C| - 6$), which requires $|C| \ge 3$. When $|C| \le 2$, taking $G = K_2$ ($n = 2$), $C = V(G)$, and $\tau = 0 < 3$ satisfies $|C| = 2 \le \frac{6}{3 - 0}$ and $e(G - C) = 0 \le 0 \cdot (2 - 2)$, while $e(G) = 1 > 0 = \tau n$.
- **Counterexample (`Main.lean`)**: `Papers.arxiv_2507_11860.erratum_lemma_c_edge_counterexample` constructs `completeGraph (Fin 2)` with `C = Finset.univ` and `τ = 0`, proving topologically planarity, closure and connectivity of `C`, the hypothesis bounds, and `¬ ((G.edgeSet.ncard : ℝ) ≤ 0 * (Fintype.card (Fin 2) : ℝ))`.
- **Adjusted formulation (`Preliminaries.lean`)**: `ncard_edgeSet_le_of_closed_component` includes the sharp hypothesis `3 ≤ C.card`, which holds in every downstream application in the paper (Lemma 2.7, Facts 1, 2, 4, 5, and degree-7 elimination).

## Source & Attribution

- **Title**: *Planar Turán number of quasi-double stars*
- **Author(s)**: Huiqing Liu, Tian Xie, Qin Zhao
- **Copyright**: Copyright © 2025 Huiqing Liu, Tian Xie, Qin Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11860 (`arXiv:2507.11860v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All original mathematical definitions, intermediate lemmas, structural claims, extremal constructions, and Theorem 1.2 in `quasi-DS-submit.tex` (`arXiv:2507.11860v1`) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

### Scope Notes
- **Canonical carriers**: Results are built on `SimpleGraph`, `SimpleGraph.Free`, and `SimpleGraph.Copy` from `Mathlib`, together with `SimpleGraph.IsTopologicallyPlanar`, Euler's planar edge bounds, $K_{3,3}$-nonplanarity, `SimpleGraph.planarExtremalNumber`, `SimpleGraph.caterpillarGraph`, and `SimpleGraph.icosahedronGraph` from `PaperLib`. Explicit graph isomorphisms connect `quasiDoubleStar h k` to `SimpleGraph.caterpillarGraph ![h, 0, k]` and the `figure-s15` icosahedron `icosahedronGraph` to `SimpleGraph.icosahedronGraph`.
- **Introduction background**: Theorem 1.1 (Ghosh et al., `arXiv:2110.10515`, `quasi-DS-submit.tex:139-150`) summarizing double-star bounds is cited background literature rather than an original theorem proved in this paper, and is not used in any proof.
- **Divisibility and hypothesis repairs**: As detailed in `## Formalization Notes`, the lower bounds in Theorem 1.2 parts (2)–(3) are proved under the divisibility conditions `8 ∣ n` and `12 ∣ n` from the Section 3 disjoint-copy constructions, and Lemma 2.6 includes the hypothesis `3 ≤ |C|` needed for Euler's bound. Additionally, the standing parameter and minimum-degree hypotheses (`1 ≤ h`, `δ(G) ≥ h + 1`, `δ(G) ≥ 3`) are stated explicitly in Lemma 2.3 and Claims 1 and 2, `d(y) = q` is inferred from `IsPQEdge` in Lemma 2.5, and the proof of Claim 6 (`quasi-DS-submit.tex:723,727`) and final edge count (`quasi-DS-submit.tex:735`) are carried out rigorously by double-counting $S'_0 \cup S'_1$ and internal edges of $G[S']$.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2507_11860/Defs.lean) | $W_{h,k}$ (`quasiDoubleStar`), $N[x]$, $N_2(x)$, $S[xy]$, $S_{xy}$, $S_x$, $S_y$, $E[S,T]$, $p$-$q$ configurations, `targetEdgeBound` |
| [`Preliminaries.lean`](Papers/arxiv_2507_11860/Preliminaries.lean) | Section 2 Lemmas 2.1–2.8 (`thm-edge`, `obs-s1k`, `obs-xyz`, `obs-star`, `obs-xy`, `C-edge`, `obs-k+2`, `delta`) and Section 3 degree reductions |
| [`LowerBounds.lean`](Papers/arxiv_2507_11860/LowerBounds.lean) | Disjoint-replica straight-line planarity (`finReplicateGraph`), double-fan triangulations (`fanTriangulation`), 12-vertex 5-regular icosahedron (`figure-s15`), and Theorem 1.2 lower bounds |
| [`SumFiveSix.lean`](Papers/arxiv_2507_11860/SumFiveSix.lean) | Claims 1–2 (`S-com` and `S-3path`), Subsection 3.1 ($h + k = 5$, $\frac{15}{7}n$ bound), and Subsection 3.2 ($h + k = 6$, $\frac{5}{2}n$ bound) |
| [`CaseTwoFive.lean`](Papers/arxiv_2507_11860/CaseTwoFive.lean) | Subsection 3.3 ($h = 2, k = 5$, $\frac{17}{6}n$ bound): `d=6`, `xy=12`, Claim 3 (`fact-2`), eq. `(10)`, Claim 4 (`fact-n`), Claim 5 (`fact-s251`), Claim 6 (`fact-s252`), and final assembly |
| [`Main.lean`](Papers/arxiv_2507_11860/Main.lean) | Canonical `PaperLib` bridges, component connectedness, Section 3 strong induction, Theorem 1.2 (parts (1)–(3)), non-vacuity witnesses, and formalization notes counterexamples |

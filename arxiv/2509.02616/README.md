# Sorting with Constraints (`arXiv:2509.02616`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of A. Manas, *"Sorting with constraints"* (`arXiv:2509.02616`).

## Source & Attribution

- **Title**: *Sorting with constraints*
- **Author(s)**: A. Manas
- **Copyright**: Copyright © 2025 A. Manas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02616 (`arXiv:2509.02616v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The paper studies the **generalized sorting problem** (the $1$-$\infty$ comparison cost model) and
its generalization without a Hamiltonian-path promise: given an undirected comparability graph
$G = (V, E)$ with forbidden-pair complement $H = G^c$ and an unknown acyclic orientation $D$ of $G$,
recover all edge orientations of $D$ (and therefore the unique Hamiltonian path whenever one exists)
by adaptively probing only edges in $E$.

All declarations live under `namespace Papers.arxiv_2509_02616` and are built directly on
canonical upstream carriers:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.chromaticNumber`,
  `SimpleGraph.cliqueNum`, `SimpleGraph.indepNum`, `SimpleGraph.CliqueFree`, `Digraph`,
  `SimpleGraph.binomialRandom` ($G(n, p)$), `MeasureTheory`, `ProbabilityTheory`.
- **CSLib**: `Cslib.FreeM` (query trees, `eval`, `countQueries`), `Cslib.Query.LEQuery`,
  `Cslib.Query.mergeSort` (`mergeSort_perm`, `mergeSort_sorted`, `mergeSort_countQueries_le`).
- **cslib-frontier**: `Cslib.Query.LEQuery.queriedPairs`, `Cslib.Query.LEQuery.eval_eq_of_agree`.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2509_02616/Defs.lean` | Acyclic orientations, induced/reversed digraphs, `HasNoEmptyInduced`, Hamiltonian path uniqueness, `IsProbeOracle`, `OnlyValidProbes`, and `mergeSort` probe-validity/sorting lemmas on cliques. |
| `Papers/arxiv_2509_02616/ColorSolve.lean` | Section 3: `AddEdges`, `ColorSolve`, Lemma 3.1, Lemma 3.2, Lemma 3.3, Corollary 3.4, $O(n \log n + n \chi(H))$ bound, cross-pair lower bound, and counterexamples for `AddEdges` pseudocode polarity and the intermediate subgraph claim. |
| `Papers/arxiv_2509_02616/SelectPivot.lean` | Section 4.1–4.3: rooted-forest `Select` and `Pivot` procedures, Claim 4.3, Lemma 4.2 (`lem_4_2_upper`, `lem_4_2_lower`), and Lemma 4.1 (`lem_4_1`). |
| `Papers/arxiv_2509_02616/CliqueSolve.lean` | Section 4.2–4.4: `DirectEdges`, `CliqueSolve`, probe validity, correctness, Lemma 4.4 (`lem_4_4_exact`, `lem_4_4_unified`, `lem_4_4`), and $O(n \omega(H) \log n)$ bound. |
| `Papers/arxiv_2509_02616/RandomGraph.lean` | Section 5: `bruteForceSolve`, `erdosRenyiSolve`, independence/clique/edge-count tails on `SimpleGraph.binomialRandom (Fin n) p`, $O(p^{-1} n \log^2 n)$ and $O(n^{3/2} \log n)$ w.h.p. bounds, and the $G(n, 1/2)$ lower bound for `ColorSolve`. |
| `Papers/arxiv_2509_02616/Witnesses.lean` | Non-degenerate joint-hypothesis non-vacuity witnesses for all main results (including Hamiltonian and non-Hamiltonian acyclic orientations and $n > 10k$ instances). |
| `Papers/arxiv_2509_02616.lean` | Public umbrella importing all submodules. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2509_02616.*`) |
|---|---|
| Sec. 1–2 (`main.tex:72–82`): Problem model & Hamiltonian path | `IsAcyclicOrientation`, `IsHamiltonianPath`, `isHamiltonianPath_unique`, `IsProbeOracle`, `OnlyValidProbes` |
| Alg. `AddEdges` (`main.tex:105–122`, prose `L129–130`) | `addEdges`, `addEdges_onlyValidProbes` (literal pseudocode: `addEdgesLiteral`) |
| Alg. `ColorSolve` (`main.tex:134–161`) | `colorSolve`, `colorSolveByChromaticNumber`, `colorSolve_onlyValidProbes` |
| Sec. 3.3 (`main.tex:165`): Auxiliary digraph invariant | `colorSolveAux_le_transGen` ($A \subseteq D^+$; see Formalization Notes) |
| Lemma 3.1 (`main.tex:167–180`) | `lem_3_1` |
| Sec. 3.3 (`main.tex:183`): `ColorSolve` correctness | `colorSolve_correct`, `colorSolveByChromaticNumber_correct` |
| Lemma 3.2 (`main.tex:187–193`) | `lem_3_2` |
| Lemma 3.3 (`main.tex:194–202`) | `lem_3_3` |
| Corollary 3.4 (`main.tex:203–209`) | `cor_3_4` |
| Sec. 2 / Sec. 3.4 (`main.tex:79, 211`): $O(n \log n + n \chi(H))$ | `colorSolve_queries_le`, `colorSolveByChromaticNumber_queries_le_real` |
| Alg. `Select` (`main.tex:241–278`) | `ForestState`, `mergeAll`, `selectRound`, `selectRun`, `select` |
| Claim (`main.tex:386–391`) | `claim_4_3` |
| Lemma 4.2 (`main.tex:232–238, 383–395`) | `lem_4_2_upper`, `lem_4_2_lower` |
| Alg. `Pivot` (`main.tex:302–311`) & Lemma 4.1 (`main.tex:222–228`) | `pivot`, `lem_4_1` |
| Alg. `DirectEdges` (`main.tex:325–356`, `L397–399`) | `directEdges`, `directEdges_onlyValidProbes`, `directEdges_correct` |
| Lemma 4.4 (`main.tex:405–415`) | `log_inv_eta_ge`, `lem_4_4_exact`, `lem_4_4_unified`, `lem_4_4` |
| Alg. `CliqueSolve` (`main.tex:365–378`, `L400, 418`) | `cliqueSolve`, `cliqueSolveByCliqueNum`, `cliqueSolve_onlyValidProbes`, `cliqueSolve_correct`, `cliqueSolveByCliqueNum_correct`, `cliqueSolve_queries_le`, `cliqueSolveByCliqueNum_queries_le` |
| Sec. 2 / Sec. 5 (`main.tex:87, 431`): $G(n, p)$ `CliqueSolve` | `binomialRandom_indepNum_tail`, `cliqueSolve_binomialRandom_whp`, `cliqueSolve_binomialRandom_const_p_whp` |
| Abstract / Sec. 2 / Sec. 5 (`main.tex:64, 87, 432`): Hybrid $G(n, p)$ | `bruteForceSolve`, `erdosRenyiSolve`, `erdosRenyiSolve_correct`, `binomialRandom_edgeCount_upper_tail`, `erdosRenyiSolve_whp`, `erdosRenyiSolve_tendsto_one` |

## Formalization Notes

During formalization of `arXiv:2509.02616`, three minor discrepancies in `main.tex` were identified, each with an explicit, compiling counterexample under standard Lean axioms and a clean repair that preserves all main results of the paper:

1. **`AddEdges` branch condition (`main.tex:113` and Lemma 3.3 proof `main.tex:200`, `arXiv:2509.02616`)**:
   Section 1 (`main.tex:72`) defines $\textsc{probe}(u, v) = 1 \iff u \prec v$, and the prose explanation of `AddEdges` (`main.tex:130`, `main.tex:165`) describes scanning $x \in X$ right-to-left until finding $a^{(i)}_x \prec a^{(j)}_L$ (i.e., $\textsc{probe}(a^{(j)}_L, a^{(i)}_x) = 0$) and updating $R \gets x$ while $a^{(j)}_L \prec a^{(i)}_x$ ($\textsc{probe} = 1$). Line 5 of Algorithm `AddEdges` (`main.tex:113`) and the corresponding sentence in the proof of Lemma 3.3 (`main.tex:200`) invert this polarity to `if probe = 1 then break`.
   - **Witness**: `Papers.arxiv_2509_02616.addEdgesLiteral_counterexample` proves that on the valid 3-vertex path instance `pathThreeGraph` / `pathThreeDigraph` (`0 → 1 → 2` with forbidden pair `{0, 2}` and proper 2-coloring `pathThreeColoring`, verified in `pathThree_valid_instance`), the literal pseudocode `addEdgesLiteral` adds the reversed edge `(1, 0)` (which is not even in $D^+$) and omits `(1, 2)`, breaking Lemma 3.1.
   - **Repair**: `Papers.arxiv_2509_02616.addEdges` breaks on `probe = false` and updates `R ← x` on `probe = true`, matching the prose (`main.tex:130, 165`) and satisfying `lem_3_1`, `lem_3_3`, `cor_3_4`, and `colorSolve_correct`.

2. **Intermediate subgraph claim for auxiliary digraph $A$ (`main.tex:165`, `arXiv:2509.02616`)**:
   Section 3.3 (`main.tex:165`) states that every edge $(a^{(j)}_L, a^{(i)}_R)$ added by line 11 of `AddEdges` is an edge of $\vec{G}$, concluding that $A$ is a subgraph of $\vec{G}$. However, when pointer $R \le |S_i|$ is carried over from an earlier iteration $L' > L$ and the current set $X$ is empty (or all elements of $X$ precede $a^{(j)}_L$), $(a^{(j)}_L, a^{(i)}_R)$ can be a forbidden pair not in $G$ (though still satisfying $a^{(j)}_L \prec a^{(j)}_{L'} \prec a^{(i)}_R$ in $D^+$).
   - **Witness**: `Papers.arxiv_2509_02616.colorSolveAux_not_subgraph_counterexample` proves on `pathThreeGraph` / `pathThreeDigraph` that `colorSolveAux` adds the forbidden edge `(0, 2)` to $A$ while `¬ pathThreeDigraph.Adj 0 2`.
   - **Repair**: `Papers.arxiv_2509_02616.colorSolveAux_le_transGen` proves the invariant $A \subseteq D^+$ (every edge of $A$ lies in the transitive closure of $D$). Since $D$ is acyclic, $A^+ \subseteq D^+$, so restricting reachability in $A$ to comparable pairs $(u, v) \in E$ still recovers $D$ exactly (`colorSolve_correct`).

3. **Dense-regime algorithm name in Section 5 (`main.tex:432`, `arXiv:2509.02616`)**:
   In Section 5 (`main.tex:432`), the text writes that depending on whether $p < \frac{\log n}{\sqrt{n}}$ or not, one can use brute force or `ColorSolve` to obtain $O(n^{3/2} \log n)$ probes — whereas Section 2 (`main.tex:87`) and the immediately preceding paragraph (`main.tex:431`) specify `CliqueSolve`.
   - **Witness**: `Papers.arxiv_2509_02616.colorSolve_binomialRandom_half_lower_bound` proves that on `G(Fin n, 1/2)` (which satisfies $\frac{\log n}{\sqrt{n}} \le \frac{1}{2}$ for all sufficiently large $n$), for every constant $C \in \mathbb{R}$, the probability that *every* execution of `colorSolve` (for any proper coloring of $G^c$ and any oracle) makes strictly more than $C n^{3/2} \log n$ probes tends to $1$ as $n \to \infty$ (since `ColorSolve` queries at least one cross-pair per pair of color classes sharing an edge of $G$, giving $\Omega(n^2 / \log^2 n)$ probes w.h.p. via `colorSolve_queries_lower_bound_of_edgeCount`).
   - **Repair**: `Papers.arxiv_2509_02616.erdosRenyiSolve` uses `bruteForceSolve` for $p < \frac{\log n}{\sqrt{n}}$ and `cliqueSolveByCliqueNum` for $p \ge \frac{\log n}{\sqrt{n}}$, recovering every acyclic orientation deterministically (`erdosRenyiSolve_correct`) and achieving at most $260 n^{3/2} \log n$ probes with probability at least $1 - 4/n$ uniformly over all $p \in [0, 1]$ (`erdosRenyiSolve_whp`, `erdosRenyiSolve_tendsto_one`).

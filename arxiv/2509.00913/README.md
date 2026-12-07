# Quantum Linear Solvers for Networks-Based Systems of Linear Equations

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, constructions, spectral bounds, algorithmic runtime comparisons, and network survey classifications from:

> Disha Shetty, Supriyo Dutta, Palak Chawla, Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, and V. S. Prasannaa, *"Do quantum linear solvers offer advantage for networks-based system of linear equations?"*, `arXiv:2509.00913v4` (2026).

All formalized results in `Papers/arxiv_2509_00913/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record verified mathematical discrepancies in the compiled source of Disha Shetty, Supriyo Dutta, Palak Chawla, Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, and V. S. Prasannaa, *"Do quantum linear solvers offer advantage for networks-based system of linear equations?"*, `arXiv:2509.00913v4` (`main.tex`).

### 1. Distinctness Hypothesis Omitted in Theorem 3

- **Source location**: `main.tex`, Section VII.2 (`main.tex:966–969`) and Supplemental Material Section S.7 (`main.tex:1554–1557`), Theorem 3 (`arXiv:2509.00913v4`).
- **Note**: The theorem adds two vertices $v_{N+1}, v_{N+2}$ to a graph $G$ and defines $E(H) = E(G) \cup \{(v_{N+1}, u_1), \dots, (v_{N+1}, u_k)\} \cup \{(v_{N+2}, u_1), \dots, (v_{N+2}, u_k)\}$ "where $u_1, u_2, \dots u_k \in V(G)$ in some order," concluding that $L(H)$ has eigenvalue $k$ with eigenvector $\vec{b} = (0, \dots, 0, 1, -1)^{\mathsf{T}}$. Under the paper's standing simple-graph definition (Section III.A, Definition III.1, and Supplemental Material Section S.2), edge sets are simple sets without parallel multiedges, so if $u_1, \dots, u_k$ contain repetitions then duplicate pairs collapse and the actual eigenvalue on $\vec{b}$ is $|\{u_1, \dots, u_k\}| < k$.
- **Lean counterexample**: `Papers.arxiv_2509_00913.twinExtensionGraph_fin2_counterexample` in `Papers/arxiv_2509_00913/SurveyAdvantage.lean` (lines 149–174), constructed on $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) with $k = 2$ and $u = \mathrm{fun}\ \_ \mapsto 0$, where the twin vertex has degree $1$ and $(L(H)\vec{b}) = 1 \cdot \vec{b} \ne 2 \cdot \vec{b}$.
- **Formalized statement**: `Papers.arxiv_2509_00913.lapMatrix_twinExtensionGraph_mulVec_unitDemand` (and its distinct-tuple form `lapMatrix_twinExtensionGraph_mulVec_unitDemand_of_injective`, together with `degree_twinExtensionGraph_image_lt_of_not_injective`) in `Papers/arxiv_2509_00913/AllQubitFixing.lean`, formulated for a subset $S \subseteq V(G)$ (equivalently, pairwise distinct neighbors $u_1, \dots, u_k$), proving $(L(H)\vec{b}) = |S| \cdot \vec{b}$.

### 2. Sparsity Typo in Figure 5 (`gHCG.png`) at `(a = 4, m = 7)`

- **Source location**: `main.tex`, Section V (`main.tex:782–785`), Figure 5 (`gHCG.png`, `arXiv:2509.00913v4`).
- **Note**: In the tableau of $(\kappa, s)$ values for generalized hypercube graphs $G_a^m$, the cell at $(a = 4, m = 7)$ displays $(\kappa, s) = (7, 23)$. Because $G_a^m$ is regular of degree $(a - 1)m$, its Laplacian sparsity is $s(L(G_a^m)) = (a - 1)m + 1 = am - m + 1$, which gives $4 \cdot 7 - 7 + 1 = 22$ rather than $23$ (all other cells in Figure 5 agree with $am - m + 1$).
- **Lean counterexample**: `Papers.arxiv_2509_00913.generalizedHypercube_four_seven_matrixSparsity_ne_twentythree` in `Papers/arxiv_2509_00913/GeneralizedHypercube.lean` (lines 198–201), proving `matrixSparsity ((generalizedHypercube 4 7).lapMatrix ℝ) ≠ 23`.
- **Formalized statement**: `Papers.arxiv_2509_00913.generalizedHypercube_four_seven_matrixSparsity` (`matrixSparsity ((generalizedHypercube 4 7).lapMatrix ℝ) = 22`) and `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_generalizedHypercube` ($s = am - m + 1$) in `Papers/arxiv_2509_00913/GeneralizedHypercube.lean`.

### 3. Non-Adjacent Sink/Source Compatibility in Algorithm 1 (Lines 21–27)

- **Source location**: `main.tex`, Supplemental Material Section S.5.B.2 (`main.tex:1422–1462`, specifically Lines 21–27 at `main.tex:1453–1460`), Algorithm 1 (`arXiv:2509.00913v4`).
- **Note**: When both `source` and `sink` are nonempty (`|source| ≤ |sink|` or `|sink| < |source|`), Lines 21–27 instruct adding edges from sink vertices to source vertices "without creating a bi-directed edge" to produce an oriented directed graph without sources or sinks. On an oriented digraph where a source `w` is already directly adjacent to every sink `v` (or a sink `v` is already reached from every source `w`), adding any sink-to-source arc `(v, w)` necessarily creates a bi-directed pair.
- **Lean counterexample**: `Papers.arxiv_2509_00913.alg1_branch4_transitiveTournamentFin3_counterexample` in `Papers/arxiv_2509_00913/DirectedSurveyAndAlgorithms.lean`, constructed on the 3-vertex transitive tournament `transitiveTournamentFin3` (`0 → 1, 0 → 2, 1 → 2` on `Fin 3`), where every vertex has `inDegree + outDegree = 2` (so Lines 2–10 make no changes), `0` is the unique source, `2` is the unique sink, and `Adj 0 2` holds, so no sink-to-source arc subset `S` can eliminate sources and sinks while keeping `addArcs transitiveTournamentFin3 S` oriented.
- **Formalized statement**: `Papers.arxiv_2509_00913.alg1_branches4_5_addArcs_iff` in `Papers/arxiv_2509_00913/DirectedSurveyAndAlgorithms.lean`, proving that on any finite oriented digraph without isolated vertices, an orientation-preserving sink-to-source arc set eliminating all sources and sinks exists if and only if every source has a non-adjacent sink and every sink has a non-adjacent source (instantiated directly on `directedHypercubeGraph n` for `2 ≤ n` in `directedHypercubeGraph_alg1_elim`).

### 4. Triangular Lattice Asymptotic Scaling vs. Finite-Horizon Table III Entry (`Triangular lattice (No)`)

- **Source location**: `main.tex`, Table III (`main.tex:462–463`), Section IV.B.2 (`main.tex:624`), Section S.4 (`main.tex:1231`), and Supplemental Material Section S.5.A.1 (item (6), `main.tex:1304–1306`) (`arXiv:2509.00913v4`).
- **Note**: Section S.5.A.1 defines the triangular lattice family with fixed column count $c = 101$ and varying row count $r$ (fitted numerically over $1 \le r \le 100$, $103 \le N \le 5202$). On that finite horizon, Table III lists $\kappa \sim N$ and `(Nil, Exp, Exp)`. However, as $r \to \infty$ with $c = 101$ fixed, the graph is a quasi-1D strip of bounded width whose true asymptotic condition number scales as $\kappa = \Omega(N^2)$ rather than $\mathcal{O}(N)$, yielding `(Nil, Nil, Nil)` asymptotically (matching the finite-horizon transition discussed in Section IV.B.2 and Section S.4).
- **Lean refutation & asymptotic classification**: `Papers.arxiv_2509_00913.triangularLatticeGraph_quadratic_condition` ($\kappa = \Omega(N^2)$), `Papers.arxiv_2509_00913.triangularLatticeGraph_asymptotic_no_advantage` (`Nil, Nil, Nil`), and `Papers.arxiv_2509_00913.triangularLatticeGraph_not_linear_condition` (`¬ ∃ C, ∀ᶠ n, κ n ≤ C * N n`, `¬ HasCksOneAdvantage`, `¬ HasDreamQlsAdvantage`) in `Papers/arxiv_2509_00913/TableIIILattices.lean`.
- **Finite-horizon regime**: `Papers.arxiv_2509_00913.triangularLatticeGraph_linear_regime_advantage` in `Papers/arxiv_2509_00913/TableIIILattices.lean`, isolating the `(Nil, Exp, Exp)` classification under the finite-horizon linear fit $c N \le \kappa_{\mathrm{fit}} \le C N$.

## Source & Attribution

- **Title**: *Do quantum linear solvers offer advantage for networks-based system of linear equations?*
- **Author(s)**: Disha Shetty, Supriyo Dutta, Palak Chawla, Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa
- **Copyright**: Copyright © 2026 Disha Shetty, Supriyo Dutta, Palak Chawla, Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00913 (`arXiv:2509.00913v4`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms on canonical graph, matrix, digraph, and network carriers**:
  - Definitions II.1–II.3 (`finiteConditionNumber`, `matrixSparsity`, `systemSize`), scaling invariance, and block-diagonal scalar padding (`S.4`).
  - Table I quantum and classical linear solver runtime expressions, Equations (1)–(3) runtime ratios, KMP and planar classical benchmarks (`S.4`), the solver dominance hierarchy, and `good`/`bad` asymptotic advantage predicates (Definitions III.4–III.5).
  - Graph Laplacian linear systems, electrical effective resistance (`ResistorNetwork`), solvability ($\sum_i b_i = 0$), arc-indexed directed incidence matrices $B(\overrightarrow{G})$, sources/sinks, Hermitian block dilations $H(B)$ of size $N' = N + M$, and $\kappa(H(B)) = \sqrt{\kappa(L(G))}$ (Section III & S.2).
  - Worked circuit and traffic-flow examples (`S.3`) and the four 4-vertex IonQ circuits (`VII.1`).
  - All-qubit fixing and twin-vertex extensions (`VII.2`, `S.7`, Theorems 1–4, and $K_6$/$K_8$ hardware demonstrations).
  - Exact spectrum $\{k a \mid 0 \le k \le m\}$, sparsity $am - m + 1$, exact finite condition number $\kappa = m$, Remarks 1–2, Claims 1–2, and complete-graph graduation for the generalized hypercube superfamily $G_a^m$ (Section V & Fig. 5).
  - Deterministic Laplacian graph families and Tables II–III runtime classifications:
    - Table II (`good`): binary hypercube, modified Margulis–Gabber–Galil (`κ ≤ 3200`), Sudoku graph (exact 4-coordinate commuting projector spectrum giving $\kappa = (3n - 1)/n \le 3$), and spectral expander / Ramanujan families.
    - Table III (`bad`): complete graphs, Turán $T(N, 2)$, rectangular and square 2D grids (`Combinatorics.Grid.rectGridGraph`), hexagonal lattices, triangular lattices (asymptotic fixed-width `c = 101` proof of $\kappa = \Omega(N^2)$, refutation of $\mathcal{O}(N)$ / `Exp, Exp`, and `Nil, Nil, Nil`, alongside the finite-horizon linear-fit theorem matching Section S.4's horizon discussion), Harary graphs $H_{3, n}$ (`SimpleGraph.hararyGraph 3 n` for even $n$) and $H_{n+1, n}$, ladders, circular ladders, rings of cliques, balanced binary/ternary trees, and binomial trees $B_n$.
  - Directed survey families and Algorithm 1 (`S.5.B`, Tables IV–V): directed Paley graphs ($p \equiv 3 \pmod 4$, $\kappa = 1$), directed hypercubes (`directedHypercubeGraph_advantage` for Table IV's `Directed Hypercube graph (Yes)` with unique source/sink, and `directedHypercubeGraph_alg1_elim_advantage` preserving `Exp, Exp, Exp` after Algorithm 1's single-arc source/sink elimination), Algorithm 1 source/sink elimination branches, directed $G(n, p)$ source/sink probabilities, Section VIII item 2 (`GN (No)` cancellation), and asymptotic `GNC`/`GNR`/`GN` parameter regimes.
  - Section VI: $s = d_{\max} + 1$, Cheeger edge-boundary cut bound, `HasSlowDegreeGrowth`, `HasEdgeSpawning`, the open conjecture `EdgeSpawningConjecture` (Conjecture 1, formalized as a `Prop` without assuming or proving it), and explicit slow-degree / edge-spawning analyses across diffuse, complete, lattice, and repetitive-unit graph families.
- **Empirical and numerical simulation scope**:
  - Empirical NetworkX numerical fits ($\mathcal{N} \lesssim 20{,}000$), crossover plots ($R(\mathcal{N}) = 1$), Section S.4 non-uniform edge-weight numerical experiments, classical runtime benchmarks, and hardware QPU execution counts are empirical/experimental parts of the paper and are not formalized as numerical datasets.
  - For random and generative ensembles whose scaling exponents in Tables II–V are obtained empirically in the paper rather than proved analytically (Barabási–Albert, Newman–Watts–Strogatz, random regular, Gaussian random partition, geographical threshold, random geometric, uniform random intersection, random lobster, navigable small world, uniform $k$-out, directed scale-free, and empirical `GN`/`GNC`/`GNR` ensembles), we formalize structural measure bridges and asymptotic parameter-regime propositions rather than proving their random-matrix spectral-gap scalings.

## Module Map

| Module | Paper Sections & Content |
|:--- |:--- |
| [`ConditionAndSparsity.lean`](Papers/arxiv_2509_00913/ConditionAndSparsity.lean) | Defs II.1–II.3 ($\kappa$, $s$, $\mathcal{N}$), scaling invariance, S.4 scalar padding |
| [`QuantumLinearSolvers.lean`](Papers/arxiv_2509_00913/QuantumLinearSolvers.lean) | Sec. II, Table I runtimes, Eqs. (1)–(3) ratios $R$, S.4 KMP/planar solvers, Defs III.4–III.5 |
| [`NetworkLinearSystems.lean`](Papers/arxiv_2509_00913/NetworkLinearSystems.lean) | Sec. III & S.2 graph Laplacians, effective resistance, directed incidence dilations $H(B)$, $\kappa(H(B)) = \sqrt{\kappa(L(G))}$ |
| [`AllQubitFixing.lean`](Papers/arxiv_2509_00913/AllQubitFixing.lean) | Secs. VII.2 & S.7 Theorems 1–4, $K_6$/$K_8$ circuits |
| [`CircuitAndFlowExamples.lean`](Papers/arxiv_2509_00913/CircuitAndFlowExamples.lean) | Sec. S.3 Examples 1–2 and Sec. VII.1 four 4-vertex IonQ circuits |
| [`GeneralizedHypercube.lean`](Papers/arxiv_2509_00913/GeneralizedHypercube.lean) | Sec. V superfamily $G_a^m$, exact spectrum & $\kappa = m$, Fig. 5 `(4,7)` check, Remarks 1–2, Claims 1–2 |
| [`DirectedSurveyAndAlgorithms.lean`](Papers/arxiv_2509_00913/DirectedSurveyAndAlgorithms.lean) | Sec. S.5.B, Table IV Paley & directed hypercubes, Algorithm 1 source/sink elimination, directed $G(n, p)$ |
| [`SurveyedLatticeGraphs.lean`](Papers/arxiv_2509_00913/SurveyedLatticeGraphs.lean) | Sec. S.5.A.1 modified MGG, Sudoku, 2D grids, hexagonal/triangular lattices, ladders, ring of cliques |
| [`SurveyedTreesAndExpanders.lean`](Papers/arxiv_2509_00913/SurveyedTreesAndExpanders.lean) | Secs. S.5.A.1 & S.5.A.2 $T(N,2)$, Harary graphs, balanced & binomial trees, expanders, random-graph bridges |
| [`SurveyAdvantage.lean`](Papers/arxiv_2509_00913/SurveyAdvantage.lean) | Sec. S.4 weight scaling, Theorem 3 counterexample, solver hierarchy, Sec. VIII item 2, Tables II–V synthesis |
| [`DirectedHypercubeElimAdvantage.lean`](Papers/arxiv_2509_00913/DirectedHypercubeElimAdvantage.lean) | Table IV & Algorithm 1 advantage preservation for source/sink-eliminated directed hypercubes |
| [`UniversalSpectralBounds.lean`](Papers/arxiv_2509_00913/UniversalSpectralBounds.lean) | 1-Lipschitz Rayleigh & walk-diameter bounds on $a(G)$ and Table III asymptotic criteria |
| [`SudokuSpectrum.lean`](Papers/arxiv_2509_00913/SudokuSpectrum.lean) | Sec. S.5.A.1(3) & Table II exact 4-coordinate Sudoku spectrum, $\kappa = (3n-1)/n \le 3$, and HHL/CKS/Dream advantage |
| [`TableIIILattices.lean`](Papers/arxiv_2509_00913/TableIIILattices.lean) | Table III (`Grid 2d`, `Grid 2d (r=c)`, `Hexagonal lattice`, `Triangular lattice`) asymptotic refutation & finite-horizon results |
| [`TableIIIHarary.lean`](Papers/arxiv_2509_00913/TableIIIHarary.lean) | Table III $\Omega(N^2)$ bounds and `Nil, Nil, Nil` for Harary $H_{3,n}$ and $H_{n+1,n}$ |
| [`TableIIILaddersAndTrees.lean`](Papers/arxiv_2509_00913/TableIIILaddersAndTrees.lean) | Table III `Nil, Nil, Nil` for ladders & ring of cliques; `Nil, Exp, Exp` for balanced & binomial trees |
| [`SectionVIConjecture.lean`](Papers/arxiv_2509_00913/SectionVIConjecture.lean) | Sec. VI $s = d_{\max} + 1$, Cheeger cut bound, Conjecture 1, MGG/hypercube/complete examples |
| [`SectionVILatticeEdgeSpawning.lean`](Papers/arxiv_2509_00913/SectionVILatticeEdgeSpawning.lean) | Sec. VI slow degree growth and non-edge-spawning for rectangular/square grids and hex/triangular lattices |
| [`SectionVIRepetitiveUnits.lean`](Papers/arxiv_2509_00913/SectionVIRepetitiveUnits.lean) | Sec. VI slow degree growth and non-edge-spawning for Harary, ladders, ring of cliques, balanced & binomial trees |

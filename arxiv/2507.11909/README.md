# Splitting a Graph by a Given Partition Based on Minimum Weight of Induced Trees

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies identified during formalization of V. A. Buslov, *"Splitting a graph by a given partition of the set of vertices based on the minimum weight of the induced trees"* (`arXiv:2507.11909v2`, compiled source `Splitting.tex`), together with compiling Lean 4 counterexamples and amended theorems.

---

### 1. Theorem 1' (`Splitting.tex`, §3.3, lines 964–971)

#### Source Statement
For an undirected weighted graph $\Phi$ with partition $\aleph$, a spanning $k$-forest $F' \in \mathsf{F}^k(\Phi \mid \aleph)$, and a principal $F$ of $F'$, Theorem 1' states that $F$ is a minimal principal if and only if
$$\Upsilon^F_{\mathtt{X}} = \nu_{\mathtt{X}} \quad (\mathtt{X} \in \aleph), \qquad \mathrm{f}_{xy} = \nu_{\mathtt{XY}} \quad ((\mathtt{X}, \mathtt{Y}) \in \mathtt{E}F'),$$
where $(x, y)$ is the unique edge of $F$ with $x \in \mathtt{X}$ and $y \in \mathtt{Y}$, $\nu_{\mathtt{X}}$ is the minimum weight of a spanning tree of $\Phi[\mathtt{X}]$, and $\nu_{\mathtt{XY}}$ is the minimum weight of a partition-edge tree $T \in \mathsf{T}_{\mathtt{XY}}$ on $\mathtt{X}$ extending by one edge into $\mathtt{Y}$.

#### Note
By Equation (`xy`) (`Splitting.tex` line 915) and Equation (21) (`Splitting.tex` line 935), for symmetric weights $\phi_{ij} = \phi_{ji}$ and distinct parts $\mathtt{X} \neq \mathtt{Y}$ of $\aleph$, the minimum weight of a partition-edge tree on $\mathtt{X}$ extending by one cross-edge to $\mathtt{Y}$ is
$$\nu_{\mathtt{XY}} = \nu_{\mathtt{X}} + \min_{i \in \mathtt{X},\, j \in \mathtt{Y}} \phi_{ij},$$
so the induced weight of the inter-part edge $(\mathtt{X}, \mathtt{Y})$ in $\Phi \mid \aleph$ is
$$\phi^\aleph_{\mathtt{XY}} = \nu_{\mathtt{XY}} - \nu_{\mathtt{X}} = \min_{i \in \mathtt{X},\, j \in \mathtt{Y}} \phi_{ij}.$$
For any principal $F$ of $F'$, the total weight decomposes as
$$\Upsilon^F = \sum_{\mathtt{X} \in \aleph} \Upsilon^F_{\mathtt{X}} + \sum_{(\mathtt{X}, \mathtt{Y}) \in \mathtt{E}F'} \phi_{xy},$$
while the minimum total weight of a principal of $F'$ is $\sum_{\mathtt{X} \in \aleph} \nu_{\mathtt{X}} + \sum_{(\mathtt{X}, \mathtt{Y}) \in \mathtt{E}F'} \phi^\aleph_{\mathtt{XY}}$.

In `Splitting.tex` line 968, Theorem 1' prints $\mathrm{f}_{xy} = \nu_{\mathtt{XY}}$ (with $\mathrm{f}_{xy}$ denoting the weight of the single cross-edge $(x, y)$ in the undirected setting, unlike Theorem 1 where $\mathrm{f}_{xy}$ denotes the weight of the entire inter-part transition tree on $\mathtt{X} \cup \{y\}$). Because $\nu_{\mathtt{XY}} = \nu_{\mathtt{X}} + \phi^\aleph_{\mathtt{XY}}$, the literal condition $\phi_{xy} = \nu_{\mathtt{XY}}$ omits the internal tree weight $\nu_{\mathtt{X}}$ and fails whenever $\nu_{\mathtt{X}} \neq 0$:
- **Counterexample** (`theorem1'_literal_counterexample_finThree` in [`UndirectedTheorems.lean`](Papers/arxiv_2507_11909/UndirectedTheorems.lean)): For $\Phi = K_3$ on `Fin 3` with unit edge weights ($\phi_{ij} = 1$ for $i \neq j$), partition $\aleph = \{\{0, 1\}, \{2\}\}$, and $k = 1$, the spanning tree $F$ with edges $\{0, 1\}$ and $\{1, 2\}$ is a minimal principal of $F' = K_2$ ($\nu_{\{0,1\}} = 1$, $\nu_{\{0,1\}\{2\}} = 2$, $\phi^\aleph_{\{0,1\}\{2\}} = 1$), yet the cross-edge weight is $\phi_{12} = 1 \neq 2 = \nu_{\{0,1\}\{2\}}$.
- **Amended Theorem** (`undirected_isMinimalPrincipal_iff` in [`UndirectedTheorems.lean`](Papers/arxiv_2507_11909/UndirectedTheorems.lean)): A principal $F$ of $F' \in \mathsf{F}^k(\Phi \mid \aleph)$ is minimal if and only if $\Upsilon^F_{\mathtt{X}} = \nu_{\mathtt{X}}$ for every $\mathtt{X} \in \aleph$ and $\nu_{\mathtt{X}} + \phi_{xy} = \nu_{\mathtt{XY}}$ (equivalently $\Upsilon^F_{\mathtt{X}} + \phi_{xy} = \nu_{\mathtt{XY}}$ or $\phi_{xy} = \phi^\aleph_{\mathtt{XY}} = \nu_{\mathtt{XY}} - \nu_{\mathtt{X}}$) for every edge $(\mathtt{X}, \mathtt{Y}) \in \mathtt{E}F'$.

---

### 2. Unweighted Edge Coverage Boundary (`Splitting.tex`, §4.1, line 1005)

#### Source Statement
Subsection 4.1 states that for an undirected unweighted graph $\Phi$ divisible by a partition $\aleph$ with $k \le |\aleph|$, if $\Phi^*$ is formed by keeping only those edges of $\Phi$ that occur in spanning $k$-forests of $\Phi$ divisible by $\aleph$, then every edge of $\Phi$ appears in at least one such forest and $\Phi^* = \Phi$.

#### Note
The conclusion $\Phi^* = \Phi$ holds for all $1 \le k < |\aleph|$ whenever $\mathsf{F}^{*k}(\Phi, \aleph) \neq \emptyset$, but fails at the upper boundary $k = |\aleph|$ whenever $\Phi$ has at least one edge between distinct parts of $\aleph$:
- Every $\aleph$-divisible spanning $k$-forest $F$ induces a connected tree on each of the $|\aleph|$ parts of $\aleph$, so the splitting graph $F^\aleph$ on the $|\aleph|$ partition elements has $k$ connected components.
- When $k = |\aleph|$, the forest $F^\aleph$ on $|\aleph|$ vertices has $|\aleph|$ connected components and therefore $0$ edges. Hence no $\aleph$-divisible spanning $|\aleph|$-forest can contain any edge connecting two distinct parts of $\aleph$.

#### Lean Counterexample and Adjusted formulation
- **Counterexample** (`lightweightUndirectedGraph_boundary_finTwo` in [`UnweightedCoverage.lean`](Papers/arxiv_2507_11909/UnweightedCoverage.lean)): For $\Phi = K_2$ on `Fin 2` with the discrete 2-part partition $\aleph = \{\{0\}, \{1\}\}$ ($|\aleph| = 2$) and $k = 2$, the spanning empty subgraph belongs to $\mathsf{F}^{*2}(K_2, \aleph)$ (so $\mathsf{F}^{*2}(K_2, \aleph) \neq \emptyset$ and $k \le |\aleph|$ hold), yet $K_2^* = \bot \neq K_2$.
- **Amended Theorem** (`lightweightUndirectedGraph_eq_self` in [`UnweightedCoverage.lean`](Papers/arxiv_2507_11909/UnweightedCoverage.lean)): For any finite graph $\Phi$, partition $\aleph$, and $k < |\aleph|$ such that $\mathsf{F}^{*k}(\Phi, \aleph)$ is nonempty, every edge of $\Phi$ belongs to some $F \in \mathsf{F}^{*k}(\Phi, \aleph)$ and `lightweightUndirectedGraph Φ P k = Φ`.

## Source & Attribution

- **Title**: *Splitting a graph by a given partition of the set of vertices based on the minimum weight of the induced trees*
- **Author(s)**: V. A. Buslov
- **Copyright**: Copyright © 2025 V. A. Buslov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11909 (`arXiv:2507.11909v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of V. A. Buslov's paper `arXiv:2507.11909v2` (`Splitting.tex`). All declarations live inside `namespace Papers.arxiv_2507_11909` and are stated on canonical `Mathlib` and `PaperLib` carriers (`Digraph`, `SimpleGraph`, `SimpleGraph.Subgraph`, `Finpartition`, `Digraph.IsOutForest`, `Digraph.WCC`, `Digraph.toSimpleGraphInclusive`).

Every mathematical definition, property, proposition, theorem, worked example (Figures 1–3), and proof argument in Sections 1–3 and Subsections 4.1–4.2 is formalized and proved unconditionally under standard Lean axioms. Subsections 4.3–4.4 consist of physical interpretations for small random perturbations of dynamical systems and citations (`[V1]–[V12]`) to companion papers rather than new theorem statements in the source.

Two statements in `arXiv:2507.11909v2` require sharper hypotheses or conditions than stated literally in the preprint; both are proved in sharp form, paired with compiling Lean counterexamples to the literal wording, and documented in `## Formalization Notes`:

1. **Theorem 1' (`Splitting.tex` §3.3, lines 964–971)**: In an undirected graph $\Phi$, a principal $F$ of $F' \in \mathsf{F}^k(\Phi \mid \aleph)$ is minimal if and only if $\Upsilon^F_{\mathtt{X}} = \nu_{\mathtt{X}}$ for all $\mathtt{X} \in \aleph$ and $\nu_{\mathtt{X}} + \phi_{xy} = \nu_{\mathtt{XY}}$ (equivalently $\Upsilon^F_{\mathtt{X}} + \phi_{xy} = \nu_{\mathtt{XY}}$ or $\phi_{xy} = \phi^\aleph_{\mathtt{XY}} = \nu_{\mathtt{XY}} - \nu_{\mathtt{X}}$) for all $(\mathtt{X}, \mathtt{Y}) \in \mathtt{E}F'$, rather than $\mathrm{f}_{xy} = \nu_{\mathtt{XY}}$ with single-edge weight $\mathrm{f}_{xy} = \phi_{xy}$.
2. **Unweighted edge coverage (`Splitting.tex` §4.1, line 1005)**: For an unweighted undirected graph $\Phi$ with $\mathsf{F}^{*k}(\Phi, \aleph) \neq \emptyset$, every edge of $\Phi$ appears in some $\aleph$-divisible spanning $k$-forest ($\Phi^* = \Phi$) whenever $k < |\aleph|$; at the boundary $k = |\aleph|$, $K_2$ with the discrete 2-part partition satisfies $\mathsf{F}^{*2}(K_2, \aleph) \neq \emptyset$ yet $K_2^* = \bot \neq K_2$.

## Module Map

| Source Section | Lean Module | Main Formalized Contents |
|:--- |:--- |:--- |
| §1 (Definitions & Properties) | [`Basic.lean`](Papers/arxiv_2507_11909/Basic.lean) | `IsEnteringForest`, `IsEnteringTree`, `Subdigraph`, `outRestrict`, `replaceOut` (Property 3), `kEnteringForests`, `minForestWeight`, `minKEnteringForests`, `minForestAtomPartition` |
| §1.1–1.3, §4.2 | [`SubsetTrees.lean`](Papers/arxiv_2507_11909/SubsetTrees.lean) | `IsRootedSubsetTree`, `IsSubsetTree`, `IsOutRootedSubsetTree`, Properties 1–2, `kEnteringForests_pair_exchange`, convexity `minForestWeight_convex` |
| §2.1–2.2 | [`DigraphSplitting.lean`](Papers/arxiv_2507_11909/DigraphSplitting.lean) | `IsPartitionArcTree`, `partitionArcTreeWeight`, `IsTreeDivisibleBy`, `splittingDigraph` ($\Psi \mid P$), `splittingWeight` ($\psi^P_{XY}$) |
| §2.3 | [`ForestRepresentatives.lean`](Papers/arxiv_2507_11909/ForestRepresentatives.lean) | `IsDivisibleEnteringForest`, Propositions 1–6, `IsRepresentative`, `IsPrincipal`, `existsUnique_representative`, `exists_principal` |
| §2.4–2.6 | [`MinimalPrincipals.lean`](Papers/arxiv_2507_11909/MinimalPrincipals.lean) | `IsMinimalPrincipal`, `exists_minimalPrincipal`, Theorems 1–3, global optimality over `divisibleKEnteringForests`, `lightweightDigraph` ($\hat{\Psi}$) |
| Figures 1–3 | [`FiguresWitness.lean`](Papers/arxiv_2507_11909/FiguresWitness.lean) | Exact 9-vertex 20-arc digraph `figNineDigraph` on `Fin 9` with 3-part partition `figNinePartition`, exact subset tree and splitting weights ($\lambda^\bullet_X = 3, \lambda^\bullet_Y = 5, \lambda^\bullet_Z = 3$, $\lambda_{XY} = 8$, $\psi^\aleph_{XY} = 5$, $\psi^\aleph_{YX} = 3$, $\psi^\aleph_{XZ} = 2$, $\psi^\aleph_{ZY} = 2$), Figures 2–3 forests $F, H$, minimal principal strict Theorem 2 witness ($\psi^\aleph_{XY} = 5 > 4 = f^\aleph_{XY}$), and lightweight inclusion ($F \le \hat{\Psi}$, $H \not\le \hat{\Psi}$) |
| §3.1–3.3 | [`UndirectedSplitting.lean`](Papers/arxiv_2507_11909/UndirectedSplitting.lean) | `SimpleGraph.toDigraph`, `IsUndirectedTreeDivisibleBy`, `undirectedSplittingGraph` ($\Phi \mid P$), `undirectedSplittingWeight` ($\phi^P_{XY}$, Eq. 21), `potentialBarrierWeight` (Eq. 20) |
| §3.3 | [`UndirectedPrincipals.lean`](Papers/arxiv_2507_11909/UndirectedPrincipals.lean) | `IsDivisibleSimpleForest`, `simpleForestSplitting`, `IsUndirectedPrincipal`, `IsUndirectedMinimalPrincipal`, `exists_undirectedMinimalPrincipal` |
| §3.3 | [`UndirectedTheorems.lean`](Papers/arxiv_2507_11909/UndirectedTheorems.lean) | Sharp Theorem 1' (`undirected_isMinimalPrincipal_iff`), Theorem 2' (`undirected_minimalPrincipal_splittingWeight_eq`), Theorem 3' (`mem_minDivisibleKSimpleForests_iff`), and `theorem1'_literal_counterexample_finThree` |
| §4.1 | [`UnweightedCoverage.lean`](Papers/arxiv_2507_11909/UnweightedCoverage.lean) | `lightweightUndirectedGraph` ($\Phi^*$), `lightweightUndirectedGraph_eq_self` ($k < |P|$), and `lightweightUndirectedGraph_boundary_finTwo` ($k = |P| = 2$) |

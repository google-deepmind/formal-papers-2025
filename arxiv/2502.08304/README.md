# On Euler-Sombor Energy of Graphs (`arXiv:2502.08304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, and proofs of
Sopan Bansode, Sharad Barde, and Ganesh Mundhe, *On Euler-Sombor Energy of Graphs*
(`arXiv:2502.08304v1`).

## Source & Attribution

- **Title**: *On Euler-Sombor Energy of Graphs*
- **Author(s)**: Sopan Bansode, Sharad Barde, Ganesh Mundhe
- **Copyright**: Copyright © 2025 Sopan Bansode, Sharad Barde, Ganesh Mundhe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08304 (`arXiv:2502.08304v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, preliminary lemma, main theorem, and corollary in Sections 1–4 of
`arXiv:2502.08304v1` is formalized inside `namespace Papers.arxiv_2502_08304` on canonical
`SimpleGraph`, `Matrix`, topological-index, and singular-value carriers and proved solely under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero conditional conjecture hypotheses.

The empirical decimal tables of molecular energies and physicochemical regression correlations for
the 18 octane isomers (Table 1 at the end of Section 4 and Tables 2–4 in Section 5) contain no
mathematical theorems or propositions and are outside the theorem scope. Statement discrepancies in
Lemmas 2.3, 3.8, 3.9, 3.13, Corollary 3.3, and Lemma 4.7 are documented with machine-checked
counterexamples and sharp repaired formulations in [Formalization Notes](#formalization-notes).

## Module Map

- [`Defs.lean`](Papers/arxiv_2502_08304/Defs.lean): Section 1 definitions (`eulerSomborWeight`, `eulerSomborIndex`,
  `esMatrix`, `esEigenvalues`, `distinctEsEigenvalues`, `esEnergy`), edge-sum bridges to
  `SimpleGraph.somborIndex`, `SimpleGraph.forgottenIndex`, and `SimpleGraph.secondZagrebIndex`,
  symmetry/irreducibility/trace properties of $ES(G)$ (Section 2, line 99), and the second-moment
  identity $\sum_i \nu_i(G)^2 = 2(FI(G) + SZ(G))$.
- [`RegularCompleteSpectra.lean`](Papers/arxiv_2502_08304/RegularCompleteSpectra.lean): Section 2–3 adjacency and
  Euler-Sombor spectra for complete graphs $K_n$ (Lemma 2.1, Corollary 3.2), $r$-regular graphs
  (Theorem 3.1), and complete bipartite graphs $K_{m,n}$ (Lemma 2.2, Theorem 3.4).
- [`CycleStarSpectra.lean`](Papers/arxiv_2502_08304/CycleStarSpectra.lean): Section 2–3 adjacency and Euler-Sombor spectra
  for cycle graphs $C_n$ (Lemma 2.3, Corollary 3.3, together with $n = 2$ counterexamples and
  repaired characterizations for $n \ge 3$) and star graphs $S_n$ (Lemma 2.4, Theorem 3.5).
- [`DistinctEigenvalues.lean`](Papers/arxiv_2502_08304/DistinctEigenvalues.lean): Section 3 Perron–Frobenius eigenvector
  properties and polynomial rank-one characterizations of the number of distinct eigenvalues
  (Lemmas 3.8–3.9, $s = 2$ equivalence, repaired characterizations for $s \ge 2$, and $K_3$
  counterexamples).
- [`SpectralCharacterizations.lean`](Papers/arxiv_2502_08304/SpectralCharacterizations.lean): Section 3 spectral
  characterizations of complete graphs $K_n$ (two distinct $ES$ eigenvalues, Theorem 3.10),
  bipartite spectral symmetry (Lemma 3.11), and complete bipartite graphs (three distinct $ES$
  eigenvalues among connected bipartite graphs, Theorem 3.12).
- [`SpectralBounds.lean`](Papers/arxiv_2502_08304/SpectralBounds.lean): Section 3 quadratic and pairwise eigenvalue-sum
  identities (Theorems 3.6–3.7), walk counts with the $P_3$ simple-path counterexample
  (Lemma 3.13), the diameter bound $\mathrm{diam}(G) \le m - 1$ (Theorem 3.14), and sharp lower
  and upper bounds on the largest $ES$ eigenvalue $\nu_1(G)$ (Theorems 3.15–3.16).
- [`Energy.lean`](Papers/arxiv_2502_08304/Energy.lean): Section 4 Euler-Sombor energy identities for $r$-regular graphs,
  $K_n$, $C_n$, and $K_{m,n}$ (Theorem 4.1, Corollaries 4.2–4.4), McClelland-type lower and upper
  bounds in terms of $FI(G) + SZ(G)$ (Theorems 4.5–4.6), and Ky Fan singular-value subadditivity
  with its orthogonal positive-semidefinite equality characterization and signed-eigenvalue
  counterexample (Lemma 4.7).
- [`PathEnergy.lean`](Papers/arxiv_2502_08304/PathEnergy.lean): Section 4 path-graph energy upper bound
  $E_{ES}(P_n) \le \sqrt{12}\, E(P_n) + 2(\sqrt{7} - \sqrt{12})$ for $n \ge 4$ (Theorem 4.8) and
  intended-domain non-vacuity witnesses on $K_3$, $K_{2,2}$, and $P_4$.

## Formalization Notes

Source paper: Sopan Bansode, Sharad Barde, and Ganesh Mundhe, *On Euler-Sombor Energy of Graphs*,
`arXiv:2502.08304v1` (`https://arxiv.org/abs/2502.08304`).

Below we record mathematical statement discrepancies encountered when formalizing the compiled
preprint `main.tex` under the paper's standing assumptions (Section 1,
line 59: all graphs are undirected, finite, and simple). Each item below is accompanied by a
machine-checked counterexample on canonical carriers together with the repaired theorem proved
under standard Lean axioms.

### 1. Cycle-graph order hypothesis $n \ge 3$ in Lemma 2.3 and Corollary 3.3

- **Source location**: Section 2, Lemma 2.3 (`main.tex` lines 107–109) and Section 3,
  Corollary 3.3 (`main.tex` lines 135–138).
- **Statement discrepancy**: Lemma 2.3 states that for $n \ge 2$, the adjacency eigenvalues of
  $C_n$ are $2 \cos(2\pi i / n)$ ($i = 1, \dots, n$), and Corollary 3.3 states without an explicit
  order bound (unlike Corollary 4.3 on line 367, which specifies $n \ge 3$) that the Euler-Sombor
  eigenvalues of $C_n$ are $4\sqrt{3} \cos(2\pi i / n)$ ($i = 0, \dots, n - 1$). Under the
  standing simple-graph convention (`main.tex` line 59), every simple graph on $2$ vertices has
  maximum degree at most $1$ and therefore adjacency eigenvalues in $[-1, 1]$; in particular, at
  $n = 2$ the formula gives $\{-2, 2\}$ (and $\{-4\sqrt{3}, 4\sqrt{3}\}$ for $ES(C_2)$), whereas
  `SimpleGraph.cycleGraph 2` ($K_2$) has adjacency eigenvalues $\{-1, 1\}$ and Euler-Sombor
  eigenvalues $\{-\sqrt{3}, \sqrt{3}\}$ (and similarly for $n \le 1$, `cycleGraph 1` has no edges).
  (In addition, the trigonometric list $2\cos(2\pi i / n)$ is unordered rather than non-increasing.)
- **Counterexamples & repaired statements**: `counterexample_lemma_3_cycleGraph_two`,
  `counterexample_lemma_3_order_two_general`, and `counterexample_cor_7_cycleGraph_two` in
  `Papers/arxiv_2502_08304/CycleStarSpectra.lean` refute the $n = 2$ specialization (and show no
  simple graph of order $2$ has adjacency eigenvalue $2$); the repaired eigenvalue multiset and
  permutation characterizations are proved for all $n \ge 3$.

### 2. Converse of the distinct-eigenvalue product characterization for $s \ge 3$ (Lemmas 3.8 and 3.9)

- **Source location**: Section 3, Lemma 3.8 (`main.tex` lines 222–228, citing Liu
  and Shiu 2015) and Lemma 3.9 (`main.tex` lines 231–237).
- **Statement discrepancy**: Lemma 3.8 states that an $n \times n$ ($n \ge 2$) irreducible
  nonnegative real symmetric matrix $A$ with Perron eigenvalue $\alpha_1$ and unit Perron-Frobenius
  eigenvector $\mathbf{x}$ has $s$ ($2 \le s \le n$) distinct eigenvalues if and only if there
  exist $\alpha_1 > \alpha_2 > \dots > \alpha_s$ such that
  $$\prod_{i=2}^s (A - \alpha_i I) = \prod_{i=2}^s (\alpha_1 - \alpha_i) \mathbf{x}\mathbf{x}^T,$$
  and that $\alpha_1 > \dots > \alpha_s$ are then the exact $s$ distinct eigenvalues of $A$;
  Lemma 3.9 states the specialization to $ES(G)$ for a connected graph $G$ of order $n \ge 2$.
  While the forward implication ($\Rightarrow$) holds unconditionally and the product identity
  always implies that $A$ has *at most* $s$ distinct eigenvalues (making the equivalence exact at
  $s = 2$, which is the case used in Theorem 3.10), for $s \ge 3$ multiplying a valid identity by
  an extra factor $(A - \alpha_s I)$ with $\alpha_s < \alpha_{s-1}$ not in the spectrum preserves
  the identity because $(A - \alpha_2 I)\cdots(A - \alpha_{s-1} I)$ already maps $\mathbf{x}^\perp$
  to $0$ and maps $\mathbf{x}$ to a scalar multiple of $\mathbf{x}$. Concretely, for $G = K_3$
  ($n = 3$), $A(K_3)$ has $2$ distinct eigenvalues ($2$ and $-1$) with
  $\mathbf{x} = \frac{1}{\sqrt{3}}(1, 1, 1)^T$, yet taking $s = 3$, $\alpha_2 = -1$, and
  $\alpha_3 = -2$ satisfies $(A(K_3) + I)(A(K_3) + 2I) = 12 \mathbf{x}\mathbf{x}^T =
  (2 - (-1))(2 - (-2)) \mathbf{x}\mathbf{x}^T$; scaling by $2\sqrt{3}$ gives the same phenomenon
  for $ES(K_3)$ with $\nu_1 = 4\sqrt{3} > \nu_2 = -2\sqrt{3} > \nu_3 = -3\sqrt{3}$.
- **Counterexamples & repaired statements**: `counterexample_lemma_30_completeGraph_three` and
  `counterexample_lemma_31_completeGraph_three` in
  `Papers/arxiv_2502_08304/DistinctEigenvalues.lean` verify the $K_3$ counterexamples; we prove
  the unconditional forward direction, the converse upper bound ($\le s$ distinct eigenvalues),
  the unamended equivalence at $s = 2$, and the exact repaired equivalence (requiring each
  $\alpha_i$ to belong to the spectrum, equivalently minimality of $s$).

### 3. Walks versus vertex-simple paths in Lemma 3.13

- **Source location**: Section 3, Lemma 3.13 (`main.tex` lines 280–282).
- **Statement discrepancy**: Lemma 3.13 states that the $(i, j)$ entry of $(A(G))^k$ equals the
  number of different "paths" of length $k$ between vertices $i$ and $j$. Under standard modern
  graph-theoretic terminology (in which paths are vertex-simple walks `SimpleGraph.Walk.IsPath`),
  $(A(G))^k_{ij}$ counts all *walks* (`SimpleGraph.Walk`) of length $k$ rather than simple paths:
  for example, on the connected path graph $P_3$ (`SimpleGraph.pathGraph 3`), $(A(P_3)^3)_{0,1} = 2$
  whereas there are $0$ simple paths of length $3$ from $0$ to $1$. Only walk existence (which
  suffices for shortest-path distance bounds) is used in Theorem 3.14.
- **Counterexample & repaired statement**: `counterexample_lemma_18_simple_paths` and the walk-count
  identity `adjMatrix_pow_apply_eq_card_walk` are proved in
  `Papers/arxiv_2502_08304/SpectralBounds.lean`.

### 4. Singular-value notation in Lemma 4.7

- **Source location**: Section 4, Lemma 4.7 (`main.tex` lines 411–417, citing Rather and Imran
  2022).
- **Statement discrepancy**: Lemma 4.7 writes $\sum_{i=1}^n \nu_i(M_1 + M_2) \le
  \sum_{i=1}^n \nu_i(M_1) + \sum_{i=1}^n \nu_i(M_2)$ for general $n \times n$ matrices $M_1, M_2$,
  with equality if and only if there exists an orthogonal matrix $M$ such that $M M_1$ and $M M_2$
  are (symmetric) positive semi-definite. Earlier in the paper (`main.tex` line 87), $\nu_i$ denotes
  signed eigenvalues; if $\nu_i$ were read as signed eigenvalues here, $\sum_i \lambda_i(M_1 + M_2)
  = \mathrm{tr}(M_1 + M_2) = \sum_i \lambda_i(M_1) + \sum_i \lambda_i(M_2)$ would hold with equality
  for all symmetric matrices (for instance $M_1 = I_2$ and $M_2 = -I_2$, where no $M \in O(2)$ can
  make both $M$ and $-M$ positive semi-definite). In Rather and Imran (2022, Lemma 2.3; Day and So
  2007), the quantity is the $i$-th *singular value* $\sigma_i(M)$ (whose sum is the nuclear/trace
  norm, coinciding with $\sum_i |\lambda_i(M)|$ when $M$ is symmetric).
- **Counterexample & repaired statement**: `counterexample_lemma_4_7_signed_eigenvalues`, the
  full singular-value subadditivity inequality `sum_singularValues_add_le`, and the exact orthogonal
  positive-semidefinite equality characterization `sum_singularValues_add_eq_iff` are proved in
  `Papers/arxiv_2502_08304/Energy.lean`.

### 5. Minor index and proof-sketch notes (Lemma 2.2, Theorem 3.6, and Theorem 4.8)

- **Lemma 2.2 (`main.tex` line 105)**: The zero-eigenvalue index range is printed as
  $\lambda_2 = \lambda_3 = \dots = \lambda_{m+n-2} = 0$, omitting $\lambda_{m+n-1} = 0$ (corrected
  in the proof of Theorem 3.4 at `main.tex` line 148); `RegularCompleteSpectra.lean` proves the
  exact multiplicity $m + n - 2$ and all indices $0 < i < m + n - 1$.
- **Theorem 3.6 (`main.tex` line 184)**: The proof writes `= r(FI+SZ)` at the end of an inequality
  chain; `sum_esEigenvalues_sq_le_deg_mul_of_regular` (`SpectralBounds.lean`) establishes the valid
  inequality $\sum_{i=1}^n \nu_i(G)^2 \le r(FI(G) + SZ(G))$ using $2 \le r$ for connected
  $r$-regular graphs of order $n \ge 3$.
- **Theorem 4.8 (`main.tex` lines 418–456)**: The stated bound $E_{ES}(P_n) \le \sqrt{12}\, E(P_n) +
  2(\sqrt{7} - \sqrt{12})$ ($n \ge 4$) holds as written and is proved in `esEnergy_pathGraph_le`
  (`PathEnergy.lean`) via variational trace duality rather than the triangle-inequality sketch in
  `main.tex` lines 450–455 (which would yield $+4(\sqrt{12} - \sqrt{7})$).

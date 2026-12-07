# Formalization of *Two identities of hook immanantal polynomials of (di)graphs and their applications* (`arXiv:2507.14607v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Two identities of hook immanantal polynomials of (di)graphs and their applications* (arXiv metadata title: *On the edge reconstruction of the second immanantal polynomials of undirected graph and digraph*)
- **Author(s)**: Tingzeng Wu, Wenwei Zhang, and Hong-Jian Lai (arXiv metadata lists Tingzeng Wu)
- **Copyright**: Copyright © 2025 Tingzeng Wu, Wenwei Zhang, and Hong-Jian Lai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14607 (`arXiv:2507.14607v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of `arXiv:2507.14607v1` in `namespace Papers.arxiv_2507_14607`, built over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero megatheorem axioms.

The paper establishes two differential identities for hook immanantal polynomials $\Phi_k^M(G, x) = d_{(k, 1^{n-k})}(x I_n - M)$:

1. **Theorem 1** (loopless digraphs $\overrightarrow{G}$ on $n$ vertices and $m$ arcs, for $M \in \{A, L, Q\}$ and more generally $M = \beta D(\overrightarrow{G}) + \gamma A(\overrightarrow{G})$):
   $$(m - n)\Phi_k^M(\overrightarrow{G}, x) + x (\Phi_k^M)'(\overrightarrow{G}, x) = \sum_{\overrightarrow{e} \in E(\overrightarrow{G})} \Phi_k^M(\overrightarrow{G} - \overrightarrow{e}, x).$$
2. **Theorem 2** (simple graphs $G$ on $n$ vertices and $m$ edges, for $M = A$):
   $$(m - n)\Phi_k^A(G, x) + x (\Phi_k^A)'(G, x) = \sum_{v_s v_t \in E(G)} \Bigl[\Phi_k^A(G - v_s v_t, x) - \Phi_k^{A(\square\!\square)}(G - v_s - v_t, x) + \Phi_k^{A(\text{vert})}(G - v_s - v_t, x)\Bigr].$$

Four compiled statements in the preprint require mathematical qualification or repair (detailed in `## Formalization Notes` below): the summation range in Lemma 3.1, the unstated symmetry hypothesis in Lemma 3.2, the sign on the vertical rim-hook term in Lemma 3.3, and the hypothesis $m \neq n$ in Theorems 3–4 and Corollaries 2.6–2.7 and 3.4–3.5 (which fails when $1 \le m < n$ because the Euler operator $(m - n)P + x P'$ has nontrivial kernel spanned by $x^{n - m}$). For each of these, we formalize concrete counterexamples under the literal compiled hypotheses, standing-hypothesis non-vacuity witnesses, and the sharp repaired theorems (`m > n ∨ m = 0` for reconstruction, plus the exact $x = 0$ constant-term formula under $m \neq n$).

## Module Map

| File | Role |
|---|---|
| `Papers/arxiv_2507_14607.lean` | Root umbrella module re-exporting all five paper modules |
| `Papers/arxiv_2507_14607/Defs.lean` | Matrix zeroing/keeping operations (`zeroEntry`, `zeroSymEntry`, `keepEntry`), principal and deleted submatrix extractors, combinatorial matrices and hook polynomials (`CombMatrixKind`, `digraphCombMatrix`, `digraphHookPoly`, `graphHookPoly`), 2-rim-hook endpoint-deleted polynomials (`graphHorizRimPoly`, `graphVertRimPoly`), and multiset reconstruction decks (`digraphPolyDeck`, `graphEdgePolyDeck`, `graphHorizRimDeck`, `graphVertRimDeck`) |
| `Papers/arxiv_2507_14607/Section2Matrix.lean` | Lemmas 2.1–2.5 (`lemma_2_1` through `lemma_2_5`) and Euler-ODE polynomial reconstruction lemmas (`coeff_euler_ode`, `eval_zero_of_euler_ode`, `coeff_of_euler_ode_of_gt`, `poly_eq_of_euler_ode_of_gt`) |
| `Papers/arxiv_2507_14607/Section3Matrix.lean` | 2-rim-hook minor immanants (`horizRimImmanant`, `vertRimImmanant`), repaired Lemmas 3.1–3.3 (`lemma_3_1`, `lemma_3_1_symm`, `lemma_3_2_general`, `lemma_3_2`, `lemma_3_2_of_isSymm`, `lemma_3_3_of_subset`, `lemma_3_3`), and concrete complex-matrix counterexamples (`lemma_3_1_counterexample`, `lemma_3_2_counterexample`, `lemma_3_3_counterexample`) |
| `Papers/arxiv_2507_14607/DigraphIdentity.lean` | Theorem 1 (`theorem_1_general`, `theorem_1`, `theorem_1_deck`), constant-term and coefficient formulas (`theorem_3_eval_zero`, `theorem_3_coeff`), sharp repaired Theorem 3 and Corollaries 2.6–2.7 (`theorem_3`, `corollary_2_1`, `corollary_2_2`), non-vacuity witness (`theorem_3_nonvacuous`), and `Fin 4` counterexamples (`theorem_3_counterexample`, `corollary_2_1_counterexample`, `corollary_2_2_counterexample`) |
| `Papers/arxiv_2507_14607/SimpleGraphIdentity.lean` | Theorem 2 (`theorem_2`, `theorem_2_deck`), constant-term and coefficient formulas (`theorem_4_eval_zero`, `theorem_4_coeff`), sharp repaired Theorem 4 and Corollaries 3.4–3.5 (`theorem_4`, `corollary_3_1`, `corollary_3_2`), non-vacuity witness (`theorem_4_nonvacuous`), and `Fin 4`, `Fin 5`, and `Fin 6` counterexamples (`theorem_4_counterexample_fin4`, `corollary_3_1_counterexample`, `corollary_3_2_counterexample`, `theorem_4_counterexample_fin5`, `theorem_4_counterexample_fin6`) |

## Reusable Library Modules Added

To support this formalization on canonical carriers without paper-specific dependencies, the following reusable modules were added to `PaperLib/`:

- `PaperLib.Combinatorics.Digraph.Laplacian`: in-degree diagonal matrix `Digraph.inDegMatrix`, directed Laplacian `Digraph.lapMatrix`, signless Laplacian `Digraph.signlessLapMatrix`, arc-deletion update identities, submatrix invariance, and isomorphism reindexing.
- `PaperLib.RepresentationTheory.SymmetricGroup.HookCharacterBranching`: integer hook characters `Nat.Partition.hookChar` and Murnaghan–Nakayama 1-rim-hook and 2-rim-hook branching rules (`hookChar_one_rimHook`, `hookChar_two_rimHook`).
- `PaperLib.RepresentationTheory.SymmetricGroup.HookImmanant`: `Matrix.hookImmanant` and `Matrix.hookImmanantPoly`, multilinearity, single-entry and diagonal perturbation formulas (`hookImmanant_add_single_diag`), fixed-point/swap expansion (`hookImmanant_eq_sum_fixed_plus_swap`), specialization to determinant/permanent and characteristic/permanental polynomials, and degree/leading-coefficient API.
- `PaperLib.RepresentationTheory.SymmetricGroup.MerrisWatkins`: the Merris–Watkins expansion `Matrix.hookImmanant_add_pred_eq_sum_permanent_mul_det`.

## Correspondence with Compiled Source Statements

All line numbers refer to `Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex` in `arXiv:2507.14607v1`. Note that in the LaTeX source, `\newtheorem{cor}[theorem]{Corollary}` shares the section counter with `\newtheorem{lemma}[theorem]{Lemma}`, so the two corollaries following Lemmas 2.1–2.5 compile as Corollaries 2.6–2.7 (Lean identifiers `corollary_2_1*`, `corollary_2_2*`) and the two corollaries following Lemmas 3.1–3.3 compile as Corollaries 3.4–3.5 (Lean identifiers `corollary_3_1*`, `corollary_3_2*`).

| Paper Statement | Source Line | Lean Declaration(s) in `Papers.arxiv_2507_14607` | Notes |
|---|---|---|---|
| Theorem 1 | L135, L304 | `theorem_1`, `theorem_1_deck`, `theorem_1_general` | Proved faithfully for all `M ∈ {A, L, Q}` and general `β D + γ A` |
| Theorem 2 | L143, L480 | `theorem_2`, `theorem_2_deck` | Proved faithfully for all finite simple graphs |
| Theorem 3 | L157, L344 | `theorem_3_eval_zero`, `theorem_3_coeff`, `theorem_3`, `theorem_3_counterexample`, `theorem_3_nonvacuous` | Literal `m ≠ n` claim refuted for `1 ≤ m < n` (`Fin 4` counterexample); sharp repair `m > n ∨ m = 0` + `x = 0` formula proved |
| Theorem 4 | L166, L505 | `theorem_4_eval_zero`, `theorem_4_coeff`, `theorem_4`, `theorem_4_counterexample_fin4`, `theorem_4_counterexample_fin5`, `theorem_4_counterexample_fin6`, `theorem_4_nonvacuous` | Literal `m ≠ n` claim refuted for `1 ≤ m < n` (`Fin 4`, `Fin 5`, `Fin 6` counterexamples); sharp repair `m > n ∨ m = 0` + `x = 0` formula proved |
| Lemma 2.1 | L216 | `lemma_2_1` | Proved faithfully |
| Lemma 2.2 | L222 | `lemma_2_2` | Proved via `Matrix.hookImmanant_add_pred_eq_sum_permanent_mul_det` |
| Lemma 2.3 | L228 | `lemma_2_3` | Proved faithfully |
| Lemma 2.4 | L262 | `lemma_2_4`, `lemma_2_4_of_subset` | Proved faithfully |
| Lemma 2.5 | L269 | `lemma_2_5` | Proved faithfully |
| Corollary 2.6 | L350 | `corollary_2_1`, `corollary_2_1_permanent`, `corollary_2_1_counterexample` | Literal `m ≠ n` claim refuted for `1 ≤ m < n` (`Fin 4` counterexample); sharp repair `m > n ∨ m = 0` proved |
| Corollary 2.7 | L353 | `corollary_2_2`, `corollary_2_2_charpoly`, `corollary_2_2_counterexample` | Literal `m ≠ n` claim refuted for `1 ≤ m < n` (`Fin 4` counterexample); sharp repair `m > n ∨ m = 0` proved |
| Lemma 3.1 | L431 | `lemma_3_1`, `lemma_3_1_symm`, `lemma_3_1_counterexample` | Repaired full sum over all `(i, j)` + `2 × 2` symmetric counterexample |
| Lemma 3.2 | L442 | `lemma_3_2_general`, `lemma_3_2_two_mul`, `lemma_3_2`, `lemma_3_2_of_isSymm`, `lemma_3_2_counterexample` | Repaired with `b_{ij} b_{ji}` (or `B.IsSymm`) + `3 × 3` non-symmetric counterexample |
| Lemma 3.3 | L470 | `lemma_3_3_of_subset`, `lemma_3_3`, `lemma_3_3_counterexample` | Repaired `+` sign on vertical rim-hook sum + `3 × 3` symmetric counterexample |
| Corollary 3.4 | L511 | `corollary_3_1`, `corollary_3_1_counterexample` | Literal `m ≠ n` claim refuted for `1 ≤ m < n` (`Fin 4` counterexample); sharp repair `m > n ∨ m = 0` proved |
| Corollary 3.5 | L514 | `corollary_3_2`, `corollary_3_2_counterexample` | Literal `m ≠ n` claim refuted for `1 ≤ m < n` (`Fin 4` counterexample); sharp repair `m > n ∨ m = 0` proved |

## Formalization Notes

All file and line references below refer to `Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex` in `arXiv:2507.14607v1`.

1. **Lemma 3.1 (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:431-435`, `arXiv:2507.14607v1`)**:
   - **Compiled statement**: $\sum_{1 \le i \le j \le n} d_k(B_{(ij)}) = n\, d_k(B)$ for an $n \times n$ complex matrix $B$.
   - **Mathematical note and counterexample**: Summing $d_k(B) = d_k(B_{(ij)}) + d_k(B_{ij})$ over *all* pairs $1 \le i, j \le n$ and applying Lemma 2.3 gives $\sum_{1 \le i, j \le n} d_k(B_{(ij)}) = n\, d_k(B)$, whereas restricting to $1 \le i \le j \le n$ drops the terms with $i > j$ even when $B$ is symmetric (note that line 458 in the source proof of Lemma 3.2 uses the full sum $\sum_i d_k(B_{(ii)}) + \sum_{i < j}[d_k(B_{(ij)}) + d_k(B_{(ji)})] = n\,d_k(B)$). `Papers.arxiv_2507_14607.lemma_3_1_counterexample` (`Section3Matrix.lean`) exhibits the symmetric $2 \times 2$ complex matrix $B = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ at $k = 1$, where the upper-triangular sum equals $-1$ while $2 \det(B) = -2$.
   - **Repaired formalization**: `Papers.arxiv_2507_14607.lemma_3_1` proves $\sum_{i, j} d_k(B_{(ij)}) = n\, d_k(B)$ over any commutative ring, and `Papers.arxiv_2507_14607.lemma_3_1_symm` proves $\sum_i d_k(B_{(ii)}) + 2 \sum_{i < j} d_k(B_{(ij)}) = n\, d_k(B)$ for symmetric matrices.

2. **Lemma 3.2 (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:442-444`, `arXiv:2507.14607v1`)**:
   - **Compiled statement**: For an arbitrary $n \times n$ complex matrix $B$,
     $$\frac{1}{2}(n^2 - n) d_k(B) = \sum_{1 \le i \le j \le n} d_k(B_{[ij]}) - \sum_{1 \le i < j \le n} b_{ij}^2 d_{(k-2, 1^{n-k})}(B_{i,j}^{i,j}) + \sum_{1 \le i < j \le n} b_{ij}^2 d_{(k, 1^{n-k-2})}(B_{i,j}^{i,j}).$$
   - **Mathematical note and counterexample**: In the inclusion-exclusion step for $i < j$ (line 450), permutations mapping $j \mapsto i$ and $i \mapsto j$ contribute $b_{ij} b_{ji}$ rather than $b_{ij}^2$. Without assuming $B$ is symmetric ($b_{ji} = b_{ij}$), the identity fails: `Papers.arxiv_2507_14607.lemma_3_2_counterexample` (`Section3Matrix.lean`) exhibits the non-symmetric $3 \times 3$ matrix $B = \mathrm{diag}(0, 0, 1) + E_{12}$ at $k = 1$, where the left-hand side is $0$ and the right-hand side is $1$.
   - **Repaired formalization**: `Papers.arxiv_2507_14607.lemma_3_2_general`, `Papers.arxiv_2507_14607.lemma_3_2_two_mul`, and `Papers.arxiv_2507_14607.lemma_3_2` prove the identity with $b_{ij} b_{ji}$ for arbitrary square matrices (with the empty-minor convention returning $1$ at $n = 2, k = 1$), and `Papers.arxiv_2507_14607.lemma_3_2_of_isSymm` recovers the $b_{ij}^2$ formula under the explicit hypothesis `B.IsSymm`.

3. **Lemma 3.3 (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:470-476`, `arXiv:2507.14607v1`; intermediate display in Theorem 2 proof at lines `485-502`)**:
   - **Compiled statement**: For a symmetric $n \times n$ complex matrix $B$ with $2m$ nonzero off-diagonal entries and $c$ zero diagonal entries,
     $$(m - c) d_k(B) = \sum_{(i,j) \in I_1} d_k(B_{[ij]}) - \sum_{(i,j) \in I_2} \bigl[b_{ij}^2 d_{(k-2, 1^{n-k})}(B_{i,j}^{i,j}) + b_{ij}^2 d_{(k, 1^{n-k-2})}(B_{i,j}^{i,j})\bigr].$$
   - **Mathematical note and counterexample**: Distributing the leading minus sign produces $-b_{ij}^2 d_{(k, 1^{n-k-2})}(B_{i,j}^{i,j})$, reversing the $+b_{ij}^2 d_{(k, 1^{n-k-2})}(B_{i,j}^{i,j})$ sign from Lemma 3.2 (whereas Theorem 2 itself at line 146 carries the correct `+` sign). `Papers.arxiv_2507_14607.lemma_3_3_counterexample` (`Section3Matrix.lean`) exhibits the symmetric $3 \times 3$ matrix with top-left $2 \times 2$ all-ones block and $(3, 3)$-entry $1$ at $k = 1$, where $(m - c) d_1(B) = 0$ while the stated right-hand side equals $-2$.
   - **Repaired formalization**: `Papers.arxiv_2507_14607.lemma_3_3_of_subset` and `Papers.arxiv_2507_14607.lemma_3_3` prove the identity with $+\sum_{(i,j) \in I_2} b_{ij}^2 d_{(k, 1^{n-k-2})}(B_{i,j}^{i,j})$, yielding `Papers.arxiv_2507_14607.theorem_2` verbatim.

4. **Theorems 3–4 and Corollaries 2.6–2.7 and 3.4–3.5 (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:157-167, 344-354, 505-515`, `arXiv:2507.14607v1`)**:
   - **Compiled statements**: Claim that whenever $m \neq n$, $\Phi_k^M(\overrightarrow{G}, x)$ ($M \in \{A, L, Q\}$) and $\Phi_k^A(G, x)$ — together with their permanental ($k = n$) and characteristic ($k = 1$) specializations — can be uniquely reconstructed from the corresponding single-arc/edge-deleted and 2-rim-hook endpoint-deleted polynomial decks.
   - **Mathematical note**: Both Theorems 1 and 2 yield the Euler differential equation $(m - n) P(x) + x P'(x) = R(x)$, whose $j$-th coefficient equation is $(m - n + j)[x^j] P = [x^j] R$ (`Papers.arxiv_2507_14607.coeff_euler_ode`). Evaluating at $x = 0$ uniquely determines the constant term $P(0) = R(0)/(m - n)$ whenever $m \neq n$ (`Papers.arxiv_2507_14607.theorem_3_eval_zero` and `Papers.arxiv_2507_14607.theorem_4_eval_zero`). However, when $1 \le m < n$, the multiplier $m - n + j$ vanishes at degree $j = n - m \in \{1, \dots, n - 1\}$, so $c x^{n - m}$ lies in the kernel of the Euler operator and the decks do not determine $[x^{n - m}] P$.
   - **Counterexamples**: Concrete counterexamples under all standing hypotheses in the regime $1 \le m < n$ are formalized in `DigraphIdentity.lean` and `SimpleGraphIdentity.lean`:
     - **Theorem 3** (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:157-159, 344-348`, `arXiv:2507.14607v1`): `Papers.arxiv_2507_14607.theorem_3_counterexample` exhibits two loopless digraphs on `Fin 4` with $m = 2 \neq 4$ arcs ($\overrightarrow{G}_1$ with arcs $\{(0,1), (0,2)\}$ and $\overrightarrow{G}_2$ with arcs $\{(0,1), (1,0)\}$) having identical single-arc-deleted decks for every $M \in \{A, L, Q\}$ and every $k \in \mathbb{N}$ yet distinct hook immanantal polynomials for all $M \in \{A, L, Q\}$ and all $1 \le k \le 4$.
     - **Corollary 2.6** (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:350-351`, `arXiv:2507.14607v1`): `Papers.arxiv_2507_14607.corollary_2_1_counterexample` at $k = n = 4$ across all $M \in \{A, L, Q\}$.
     - **Corollary 2.7** (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:353-354`, `arXiv:2507.14607v1`): `Papers.arxiv_2507_14607.corollary_2_2_counterexample` at $k = 1$ across all $M \in \{A, L, Q\}$.
     - **Theorem 4** (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:166-167, 505-509`, `arXiv:2507.14607v1`): `Papers.arxiv_2507_14607.theorem_4_counterexample_fin4` ($K_{1,3}$ vs $K_3 \sqcup K_1$ on `Fin 4`, $m = 3 \neq 4$, distinct $\Phi_1^A$ and $\Phi_4^A$), `Papers.arxiv_2507_14607.theorem_4_counterexample_fin5` ($K_{1,3} \sqcup K_1$ vs $K_3 \sqcup 2 K_1$ on `Fin 5`, $m = 3 \neq 5$, distinct $\Phi_k^A$ for $k \in \{1, 2, 4, 5\}$), and `Papers.arxiv_2507_14607.theorem_4_counterexample_fin6` ($K_{1,3} \sqcup 2 K_1$ vs $K_3 \sqcup 3 K_1$ on `Fin 6`, $m = 3 \neq 6$, distinct $\Phi_k^A$ for all $1 \le k \le 6$ including $k = 3$).
     - **Corollary 3.4** (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:511-512`, `arXiv:2507.14607v1`): `Papers.arxiv_2507_14607.corollary_3_1_counterexample` at $k = n = 4$.
     - **Corollary 3.5** (`Two_identities_of_hook_immanantal_polynomials_of__di_graphs_and_their_applications.tex:514-515`, `arXiv:2507.14607v1`): `Papers.arxiv_2507_14607.corollary_3_2_counterexample` at $k = 1$.
   - **Sharp repairs and non-vacuity**: Under the sharp condition $m > n \lor m = 0$ (where $m - n + j > 0$ for all $j \ge 0$ when $m > n$, and the graph/digraph is edgeless when $m = 0$), full polynomial reconstruction holds and is formalized in `Papers.arxiv_2507_14607.theorem_3`, `Papers.arxiv_2507_14607.corollary_2_1`, `Papers.arxiv_2507_14607.corollary_2_1_permanent` (Corollary 2.6), `Papers.arxiv_2507_14607.corollary_2_2`, `Papers.arxiv_2507_14607.corollary_2_2_charpoly` (Corollary 2.7), `Papers.arxiv_2507_14607.theorem_4`, `Papers.arxiv_2507_14607.corollary_3_1` (Corollary 3.4), and `Papers.arxiv_2507_14607.corollary_3_2` (Corollary 3.5), alongside explicit coefficient formulas for $m > n$ (`Papers.arxiv_2507_14607.theorem_3_coeff`, `Papers.arxiv_2507_14607.theorem_4_coeff`) and standing-hypothesis non-vacuity witnesses (`Papers.arxiv_2507_14607.theorem_3_nonvacuous`, `Papers.arxiv_2507_14607.theorem_4_nonvacuous`).
   - **Downstream results not formalized (depend on Theorems 3–4 or Corollaries 2.6–2.7, 3.4–3.5)**: None (no compiled claims in `arXiv:2507.14607v1` depend on these reconstruction statements; moreover, their sharp repaired versions under $m > n \lor m = 0$ and constant-term evaluations under $m \neq n$ are formalized above).

## Verification Scope

All declarations in `Papers.arxiv_2507_14607` and the four supporting `PaperLib` modules compile cleanly under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Section 4 of the paper ("Summary", lines 516–519) contains only prose remarks and an open question about reconstructing Laplacian and signless Laplacian hook immanantal polynomials of undirected graphs for $k \neq 1$, with no formal claims.

# Dynamical Structure of AGM over Finite Fields with Order Congruent to $5 \bmod 8$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel A. N. Vargas, *"Dynamical structure of AGM over finite fields with
order congruent to $5 \bmod 8$"* (`arXiv:2504.07973`).

## Formalization Notes

All notes below refer to the compiled LaTeX source
`submission-with-bbl.tex` of Daniel A. N. Vargas,
*"Dynamical structure of AGM over finite fields with order congruent to $5 \bmod 8$"*
(`arXiv:2504.07973`, dated `2025-03-25`). Every main theorem statement of the paper holds as
intended; the four items below record minor algebraic or typographic discrepancies in intermediate
proof steps, auxiliary set notation, or a lemma statement whose proof establishes the intended
version.

### 1. Product Formula in the Proof of Lemma `\ref{advanceability extension}`

- **Source location**: `submission-with-bbl.tex`, Section 2, line 403 (proof of Lemma
  `\ref{advanceability extension}`).
- **Note**: For a node $(a_0, b_0) \in S_{\mathbb{F}_q}^{\mathrm{adv}_2}$ with children
  $(a_1, b_1)$ and $(a_1, -b_1)$ (where $2a_1 = a_0 + b_0$ and $b_1^2 = a_0 b_0$), the proof
  defines
  $$A = \left(\frac{a_1 + b_1}{2}\right)^2 a_1 b_1, \qquad
    B = \left(\frac{a_1 - b_1}{2}\right)^2 a_1 (-b_1),$$
  and writes $AB = -\left(\frac{a_0 - b_0}{4}\right)^4 b_0^4$. Since
  $(a_1 + b_1)^2 (a_1 - b_1)^2 = (a_1^2 - b_1^2)^2 = \left(\frac{a_0 - b_0}{2}\right)^4$, the
  exact product is
  $$AB = -\left(\frac{a_0 - b_0}{4}\right)^4 a_1^2 b_1^2,$$
  which carries the factor $a_1^2 b_1^2$ (a fourth power because $(a_0, b_0) \in S_{\mathbb{F}_q}^{\mathrm{adv}_2}$) rather than $b_0^4$.
- **Lean witness & amended statement** (`Papers/arxiv_2504_07973/Errata.lean` and
  `Papers/arxiv_2504_07973/Advancement.lean`):
  - `Papers.arxiv_2504_07973.AGM.erratum_advanceability_extension_product_counterexample` verifies
    over $\mathbb{F}_{29}$ (`ZMod 29`, where $29 \equiv 5 \pmod 8$) that for the node
    $(a_0, b_0) = (13, 28) \in S_{\mathbb{F}_{29}}^{\mathrm{adv}_2}$ with child $(a_1, b_1) = (6, 25)$,
    $AB \neq -\left(\frac{13 - 28}{4}\right)^4 28^4$.
  - `Papers.arxiv_2504_07973.AGM.advanceability_extension_product_repaired` proves the exact
    identity $AB = -\left(\frac{a_0 - b_0}{4}\right)^4 a_1^2 b_1^2$ over every field $K$ with
    $2 \neq 0$, from which Lemma `\ref{advanceability extension}` follows unchanged.

### 2. Indexing and Union Notation in the Definitions of $T_K^{\mathrm{adv}_n}$, $T_K^{\mathrm{back}_n}$, $T_K^{\mathrm{adv}_\infty}$, and $T_K^{\mathrm{back}_\infty}$

- **Source location**: `submission-with-bbl.tex`, Section 3, line 438.
- **Note**: Line 438 writes
  $$T_K^{\mathrm{adv}_n} = \{k_1 : (k_1, k_2) \in G_K \cap (T_K^{\mathrm{adv}_{n-1}} \times T_k)\}, \qquad
    T_K^{\mathrm{back}_n} = \{k_2 : (k_1, k_2) \in G_K \cap (T_k \times T_K^{\mathrm{back}_{n-1}})\},$$
  and $T_K^{\mathrm{adv}_\infty} = \bigcup_{n \in \mathbb{N}} T_K^{\mathrm{adv}_n}$,
  $T_K^{\mathrm{back}_\infty} = \bigcup_{n \in \mathbb{N}} T_K^{\mathrm{back}_n}$. For $n$-step
  advanceability and backtrackability, the recursive membership condition applies to the target
  coordinate $k_2 \in T_K^{\mathrm{adv}_{n-1}}$ (respectively source coordinate
  $k_1 \in T_K^{\mathrm{back}_{n-1}}$) rather than $k_1$ (respectively $k_2$), and the
  indefinite sets are the intersections $\bigcap_{n \in \mathbb{N}} T_K^{\mathrm{adv}_n}$ and
  $\bigcap_{n \in \mathbb{N}} T_K^{\mathrm{back}_n}$ (as in Section 1 for $S_K^{\mathrm{adv}_\infty}$).
- **Lean witness & amended definitions** (`Papers/arxiv_2504_07973/Errata.lean` and
  `Papers/arxiv_2504_07973/Basic.lean`):
  - `Papers.arxiv_2504_07973.AGM.erratum_kAdvSet_indexing_and_union_counterexample` shows over
    $\mathbb{F}_{29}$ (`ZMod 29`) that the swapped recursion at $n = 2$ yields
    $T_{\mathbb{F}_{29}}^{\mathrm{adv}_1} \neq T_{\mathbb{F}_{29}}^{\mathrm{adv}_2}$ and the
    union over $n \in \mathbb{N}$ yields $T_{\mathbb{F}_{29}} \neq T_{\mathbb{F}_{29}}^{\mathrm{adv}_\infty}$.
  - `Papers.arxiv_2504_07973.AGM.kAdvSet`, `kBackSet`, `kAdvInfSet`, and `kBackInfSet` formalize
    the intended recursive and intersection definitions, preserving Corollary `\ref{improved biconditional}`
    and all subsequent results.

### 3. Excluded Affine Points on $y^2 = 2x(x^2 + 1)$ in the Proof of Theorem `\ref{Legendre elliptic curve counts}`

- **Source location**: `submission-with-bbl.tex`, Section 3, line 497 (proof of Theorem
  `\ref{Legendre elliptic curve counts}`).
- **Note**: When subtracting the $8$ projective points of $E' : y^2 = 2x(x^2 + 1)$ with
  $x^2 \in \{0, 1, -1\}$ (where $i^2 = -1$), line 497 lists the $7$ affine points as
  $$(0, 0),\ (1, 0),\ (-1, 0),\ (i, 1 - i),\ (i, -1 + i),\ (-i, 1 + i),\ (-i, -1 - i).$$
  Substituting $x \in \{0, 1, -1, i, -i\}$ into $y^2 = 2x(x^2 + 1)$ instead gives $y^2 = 0$ at
  $x \in \{0, \pm i\}$, $y^2 = 4$ at $x = 1$, and $y^2 = -4 = (2i)^2$ at $x = -1$, so the true
  $7$ affine excluded points are
  $$(0, 0),\ (1, 2),\ (1, -2),\ (-1, 2i),\ (-1, -2i),\ (i, 0),\ (-i, 0).$$
  The total excluded count of $7 + 1 = 8$ projective points and the resulting formula
  $\lvert T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}\rvert = \frac{q - a_q - 7}{4}$ remain exact.
- **Lean witness & amended statement** (`Papers/arxiv_2504_07973/Errata.lean` and
  `Papers/arxiv_2504_07973/Counts.lean`):
  - `Papers.arxiv_2504_07973.AGM.erratum_twoMulCurve_excluded_points_counterexample` checks over
    $\mathbb{F}_5$ (`ZMod 5`, $5 \equiv 5 \pmod 8$, $i = 2$) that $(1, 0)$ and $(2, 1 - 2)$ do not
    lie on $y^2 = 2x(1 + x^2)$.
  - `Papers.arxiv_2504_07973.AGM.erratum_twoMulCurve_excluded_points_repaired` proves the exact
    $7$-point classification over any field $K$ with $2 \neq 0$ and $i^2 = -1$.

### 4. "Children" vs. "Parents" in the Statement of Lemma `\ref{backtrackability extension}`

- **Source location**: `submission-with-bbl.tex`, Section 4, line 575 (statement of Lemma
  `\ref{backtrackability extension}`).
- **Note**: The statement reads: *"If $(a_n, b_n) \in S_{\mathbb{F}_q}^{\mathrm{back}_2}$,
  then exactly one of its children can be backtracked at least twice"*, whereas the proof
  (lines 579–583), Theorem `\ref{5mod8backtrackingresults}` (4), and Theorem
  `\ref{tentacle colon structure}` establish that **exactly one of its parents** lies in
  $S_{\mathbb{F}_q}^{\mathrm{back}_2}$ (indeed, a node in $S_{\mathbb{F}_q}^{\mathrm{back}_2}$ need
  not have any children in $S_{\mathbb{F}_q}$).
- **Lean witness & amended theorem** (`Papers/arxiv_2504_07973/Errata.lean` and
  `Papers/arxiv_2504_07973/Backtracking.lean`):
  - `Papers.arxiv_2504_07973.AGM.erratum_backtrackability_extension_children_counterexample`
    verifies over $\mathbb{F}_{29}$ (`ZMod 29`) that $(1, 11) \in S_{\mathbb{F}_{29}}^{\mathrm{back}_2}$
    (via $(13, 28) \mapsto (6, 25) \mapsto (1, 11)$) has zero children in $S_{\mathbb{F}_{29}}$.
  - `Papers.arxiv_2504_07973.AGM.existsUnique_parent_mem_backSet_two_of_mod_eight_eq_five`
    proves the intended unique-parent theorem for all finite fields with $q \equiv 5 \pmod 8$.

## Source & Attribution

- **Title**: Dynamical structure of AGM over finite fields with order congruent to $5 \bmod 8$
- **Author**: Daniel A. N. Vargas (Department of Mathematics, Harvey Mudd College)
- **Copyright**: Copyright © 2025 Daniel A. N. Vargas (retained under the Creative Commons
  Attribution 4.0 International license)
- **Source**: <https://arxiv.org/abs/2504.07973> (`arXiv:2504.07973v1`, compiled source
  `submission-with-bbl.tex`, dated `2025-03-25`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind under Section 5 of the
  CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2504_07973/` (together
  with the companion elliptic-curve Frobenius trace module
  `PaperLib/AlgebraicGeometry/EllipticCurve/CongruentNumberTrace.lean`), `README.md`, and
  `## Formalization Notes` constitute an AI-generated Lean 4 formalization adapted from `arXiv:2504.07973`. No
  endorsement by or affiliation with the original author is implied.

## Main Results Formalized

All declarations in `Papers/arxiv_2504_07973/` live inside `namespace Papers.arxiv_2504_07973`:

1. **Advancement and Backtracking Stabilization for $q \equiv 5 \bmod 8$**
   (`AGM.theorem_5mod8results`, `AGM.theorem_5mod8backtrackingresults`):
   - $S_{\mathbb{F}_q}^{\mathrm{adv}_\infty} = S_{\mathbb{F}_q}^{\mathrm{adv}_2} = \{(a, b) \in S_{\mathbb{F}_q} : 4ab(a + b)^2 \in (\mathbb{F}_q^\times)^4\}$.
   - $S_{\mathbb{F}_q}^{\mathrm{back}_\infty} = S_{\mathbb{F}_q}^{\mathrm{back}_2} = \{(a, b) \in S_{\mathbb{F}_q} : a^2(a^2 - b^2) \in (\mathbb{F}_q^\times)^4\}$.
   - Every vertex of $F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}$ has out-degree $1$, and every vertex of
     $F_{\mathbb{F}_q}^{\mathrm{back}_\infty}$ has in-degree $1$.
2. **Exact Populations via $y^2 = x^3 - x$**
   (`AGM.card_kAdvInfSet_of_mod_eight_eq_five`, `AGM.card_advInfSet_of_mod_eight_eq_five`,
   `AGM.card_backInfSet_of_mod_eight_eq_five`, `AGM.advInfSet_eq_empty_iff`):
   - $\lvert T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}\rvert = \frac{q - a_q - 7}{4}$ and
     $\lvert S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}\rvert = \lvert S_{\mathbb{F}_q}^{\mathrm{back}_\infty}\rvert = \frac{q - 1}{4}(q - a_q - 7)$,
     where $a_q$ is the Frobenius trace of the congruent-number elliptic curve $y^2 = x^3 - x$
     over $\mathbb{F}_q$.
   - $S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}$ and $T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}$ are
     empty if and only if $q \in \{5, 13\}$.
3. **Quarter Overlap and Cycle Fraction**
   (`AGM.four_mul_card_cycSet_eq_card_advInfSet_of_mod_eight_eq_five`,
   `AGM.proposition_cycle_fractions`):
   - $\lvert S_{\mathbb{F}_q}^{\mathrm{cyc}}\rvert = \frac{1}{4}\lvert S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}\rvert = \frac{1}{4}\lvert S_{\mathbb{F}_q}^{\mathrm{back}_\infty}\rvert$
     for $q \equiv 5 \bmod 8$.
4. **Reversal Symmetry**
   (`AGM.kGraphAntiAut`, `AGM.kAdvInfGraphIsoReverse`, `AGM.theorem_population_reversal`):
   - The Möbius involution $\sigma(k) = \frac{1 - k}{1 + k}$ is an involutive anti-automorphism of
     $G_K$ for every field $K$ of characteristic $\neq 2$, yielding stabilization and cardinality
     symmetries between $S_{\mathbb{F}_q}^{\mathrm{adv}_n}$ and $S_{\mathbb{F}_q}^{\mathrm{back}_n}$
     for every odd prime power $q$.
5. **Jellyfish Structure and Node-Level Contravariant Isomorphism**
   (`AGM.advInfGraphIsoDepthTwoJellyfish`, `AGM.backInfGraphIsoDepthTwoJellyfishReverse`,
   `AGM.advInfGraphIsoDepthOneJellyfish`, `AGM.corollary_introduction_reversal`,
   `AGM.not_exists_iso_compatible_with_sigma_f29`):
   - For $q \equiv 5 \bmod 8$, $F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}$ is isomorphic to a
     disjoint union of bell-head cycles with length-two Y-shaped tentacles (`AGM.depthTwoJellyfish`),
     and $F_{\mathbb{F}_q}^{\mathrm{back}_\infty}$ is isomorphic to its reversal.
   - Consequently, $(F_{\mathbb{F}_q}^{\mathrm{back}_\infty})^{\mathrm{rev}} \simeq F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}$
     for every odd prime power $q \not\equiv 1 \bmod 8$, though over $\mathbb{F}_{29}$ no such
     isomorphism lifts $\sigma$ on $k$-ratios.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Definitions, Examples, Main Statements) | `Papers/arxiv_2504_07973/Basic.lean`, `Papers/arxiv_2504_07973/Main.lean` | `AGM.nodeSet`, `AGM.graph`, `AGM.depthOneJellyfish`, `AGM.depthTwoJellyfish`, `AGM.theorem_3mod4results`, `AGM.theorem_5mod8results`, `AGM.theorem_5mod8backtrackingresults` |
| Section 2 (Advancement criteria) | `Papers/arxiv_2504_07973/Advancement.lean` | `AGM.mem_advSet_two_iff`, `AGM.existsUnique_child_mem_advSet_two_of_mod_eight_eq_five`, `AGM.advInfSet_eq_advSet_two_of_mod_eight_eq_five` |
| Section 3 (Indefinitely advanceable node counts) | `Papers/arxiv_2504_07973/Counts.lean`, `PaperLib/AlgebraicGeometry/EllipticCurve/CongruentNumberTrace.lean` | `AGM.graph_adj_iff_kGraph_adj`, `AGM.card_kAdvInfSet_of_mod_eight_eq_five`, `AGM.card_advInfSet_of_mod_eight_eq_five`, `AGM.advInfSet_eq_empty_iff` |
| Section 4 (Backtracking & cycle fractions) | `Papers/arxiv_2504_07973/Backtracking.lean` | `AGM.mem_backSet_one_iff`, `AGM.mem_backSet_two_iff`, `AGM.existsUnique_parent_mem_backSet_two_of_mod_eight_eq_five`, `AGM.proposition_cycle_fractions` |
| Section 5 (Reversal symmetry) | `Papers/arxiv_2504_07973/Reversal.lean` | `AGM.sigmaEquiv`, `AGM.kGraphAntiAut`, `AGM.kAdvInfGraphIsoReverse`, `AGM.population_reversal_main_theorem` |
| Section 6 (Jellyfish structure) | `Papers/arxiv_2504_07973/Jellyfish.lean` | `AGM.advInfGraphIsoDepthTwoJellyfish`, `AGM.backInfGraphIsoDepthTwoJellyfishReverse`, `AGM.advInfGraphIsoBackInfGraphReverse`, `AGM.not_exists_iso_compatible_with_sigma_f29` |
| Section 7 (Proofs of main theorems) | `Papers/arxiv_2504_07973/Main.lean` | `AGM.theorem_5mod8results`, `AGM.corollary_introduction_reversal`, `AGM.theorem_5mod8backtrackingresults`, `AGM.theorem_population_reversal`, `AGM.proposition_cycle_fractions` |
| Source discrepancies & counterexamples | `Papers/arxiv_2504_07973/Errata.lean`, `## Formalization Notes` | `AGM.erratum_advanceability_extension_product_counterexample`, `AGM.erratum_kAdvSet_indexing_and_union_counterexample`, `AGM.erratum_twoMulCurve_excluded_points_counterexample`, `AGM.erratum_backtrackability_extension_children_counterexample` |

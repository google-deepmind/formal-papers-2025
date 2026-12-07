# Formalization of *On a conjecture of Faudree and Schelp* (`arXiv:2506.09667v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Jan Goedgebeur,
Jorik Jooken, Michiel Provoost, and Carol T. Zamfirescu, *On a conjecture of Faudree and Schelp*
(`arXiv:2506.09667v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The following minor discrepancies were identified in the compiled LaTeX source
`revision.tex` of *On a conjecture of Faudree and Schelp*
(`arXiv:2506.09667v1`, Jan Goedgebeur, Jorik Jooken, Michiel Provoost, Carol T. Zamfirescu)
during formal verification. All main results of the paper remain true and are proved under
standard Lean axioms.

1. **Missing reversal arrow in Lemma 2, Case 2 (`revision.tex:417`, `arXiv:2506.09667v1`)**:
   In the proof of Lemma 2, Case 2 (subcase $P = b c a P_{fg} d P_{ev}$),
   the third displayed Hamiltonian $b'v$-path on `revision.tex:417` is written
   `b'c'c''b''a''a'cdP_{fg}aP_{bv}` without a reversal arrow over $P_{fg}$. Since $P_{fg}$ is
   directed from $f$ to $g$, whereas in $H_{k-1}$ the vertex $d$ is adjacent to $g$ and not to
   $f$ (`Papers.arxiv_2506_09667.not_hGraph_adj_hD_hF`) while $f$ is adjacent to $a$ and not
   to $g$ (`Papers.arxiv_2506_09667.not_hGraph_adj_hG_hA`), the unreversed concatenation is not
   a walk in $H_k$. Reversing $P_{fg}$ to `\overleftarrow{P_{fg}}` (matching the other three
   paths on `revision.tex:418`) yields a valid Hamiltonian $b'v$-path, formalized in
   `Papers/arxiv_2506_09667/PlanarHamiltonianParts.lean` (`hamSeg_part2`).

2. **Vacuous equal-irrational endpoints in the first concluding question
   (`revision.tex:2154-2156`, `arXiv:2506.09667v1`)**:
   The first question in Section 4 asks whether there exist real
   numbers $r_1, r_2$ with $\frac{2}{3} \le r_1 \le r_2 < 1$ such that every sufficiently large
   Hamiltonian-connected $n$-vertex graph satisfies $\mathfrak{P}_k$ for all integers $k$ with
   $r_1 n \le k \le r_2 n$. Allowing equal irrational endpoints such as $r_1 = r_2 = \sqrt{2}/2$
   makes the integer range $[r_1 n, r_2 n]$ empty for every $n \ge 1$, so the literal unguarded
   statement `Papers.arxiv_2506_09667.Question1Literal` holds vacuously, as proved in
   `Papers.arxiv_2506_09667.question1Literal_true` (`Papers/arxiv_2506_09667/Defs.lean`). The
   intended non-vacuous question is formalized as `Papers.arxiv_2506_09667.Question1`, which
   adds the condition that $[r_1 n, r_2 n]$ contains an integer for arbitrarily large $n$ (which
   holds whenever $r_1 < r_2$ or $r_1 = r_2 \in \mathbb{Q}$).

## Source & Attribution

- **Title**: *On a conjecture of Faudree and Schelp*
- **Author(s)**: Jan Goedgebeur, Jorik Jooken, Michiel Provoost, Carol T. Zamfirescu
- **Copyright**: Copyright © 2025 Jan Goedgebeur, Jorik Jooken, Michiel Provoost, Carol T. Zamfirescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.09667 (`arXiv:2506.09667v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Results Formalized**:
  - **Conjecture 1** (Faudree–Schelp, 1976, `revision.tex:111-113`), property $\mathfrak{P}_k$,
    and cycle-spectrum consequences (`revision.tex:115, 124, 2160`): `HasPathOfOrder`,
    `FaudreeSchelpConjectureFor`, `FaudreeSchelpConjecture`,
    `HasPathOfOrder.exists_isCycle_mem_edges`, `HasPathOfOrder.mem_cycleSpectrum`.
  - **Proposition 1 & Figure 1** (`revision.tex:134-180`): the three non-isomorphic 8-vertex
    counterexamples (`fig1Graph`), their Hamiltonian-connectedness (`\mathfrak{P}_8`), failure
    of `\mathfrak{P}_5`, cubic/planar vs. $K_{3,3}$-minor non-planarity, order `< 8` and size
    `< 12` minimality, disproof `not_faudreeSchelpConjecture`, exact 8-vertex classification
    (`iso_fig1Graph_of_card_eq_eight_not_faudreeSchelpConjectureFor`), and uniqueness of the
    12-edge counterexample (`iso_fig1Graph_false_false_of_card_edgeFinset_eq_twelve`).
  - **Lemma 1** (`\label{lem:baseCaseH}`, `revision.tex:200-203`), **Lemma 2**
    (`\label{lem:HamConnH}`, `revision.tex:353-530`), **Lemma 3** (`\label{lem:LengthH}`,
    `revision.tex:533-561`), planarity of $H_k$, and **Theorem 1** (`\label{thm:HFamily}`,
    `revision.tex:589-592`): the infinite cubic topologically planar Hamiltonian-connected family
    `HGraph k` on `16 + 6 * k` vertices missing `\mathfrak{P}_i` for every even
    `4 ≤ i ≤ 10 + 4 * k` (including at least `k / 2 + 1` values inside `[n / 2 + 1, n]`).
  - **Lemma 4** (`\label{lem:FHamConn}`, `revision.tex:629-1839`), **Lemma 5**
    (`\label{lem:FCycNotPresent}`, `revision.tex:1843-2129`), **Lemma 6**
    (`\label{lem:FCycPresent}`, `revision.tex:2133-2141`), and **Theorem 2**
    (`\label{thm:HamConnGaps}`, `revision.tex:2145-2148`): the infinite cubic
    Hamiltonian-connected family `FGraph k` on `6 * k` vertices (`k ≥ 2`) with exact cycle
    spectrum `{4} ∪ {3 * ℓ + 2 | 1 ≤ ℓ < k} ∪ {3 * k, ..., 6 * k}` of cardinality
    `4 * k + 1` (leaving `2 * k - 3` missing cycle lengths below `3 * k`).
  - **Section 4 Concluding Questions** (`revision.tex:2154-2163`): `Question1Literal` (with
    vacuity witness `question1Literal_true`), guarded `Question1`, and `Question2`.
  - **Note on Appendix**: The Appendix (`revision.tex:2697-2820`) reports computational
    exhaustive-generation statistics (no formal theorems) and is not part of the formal theorem
    inventory.
- **Minor Formalization notes**: Two minor source slips in `arXiv:2506.09667v1` (a missing reversal
  arrow in one formula of the proof of Lemma 2, and unguarded equal irrational endpoints
  `r₁ = r₂` in the first concluding question) are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2506_09667.lean`: Umbrella module re-exporting the public formalization modules.
- `Papers/arxiv_2506_09667/Defs.lean`: `HasPathOfOrder`, `FaudreeSchelpConjectureFor`,
  `FaudreeSchelpConjecture`, `fig1Graph`, `Question1Literal`, `question1Literal_true`,
  `Question1`, and `Question2`.
- `Papers/arxiv_2506_09667/Families.lean`: Constructions of `H0Graph`, `HGraph k`, `gadgetGA`,
  and `FGraph k`, graph isomorphisms, cubic regularity, and exact neighborhood characterizations.
- `Papers/arxiv_2506_09667/SmallestCounterexamples.lean`: Proposition 1, Figure 1 counterexamples,
  planarity and $K_{3,3}$-minor non-planarity, minimality (`n ≥ 8`, `|E| ≥ 12`), and
  `not_faudreeSchelpConjecture`.
- `Papers/arxiv_2506_09667/SmallestClassification.lean`: Exact 8-vertex classification
  (`iso_fig1Graph_of_card_eq_eight_not_faudreeSchelpConjectureFor`) and uniqueness of the 12-edge
  counterexample (`iso_fig1Graph_false_false_of_card_edgeFinset_eq_twelve`).
- `Papers/arxiv_2506_09667/PlanarDrawing.lean`: Explicit straight-line planar drawings in `ℂ` and
  `isTopologicallyPlanar_hGraph` for all `k : ℕ`.
- `Papers/arxiv_2506_09667/PlanarLengths.lean`: Lemma 1 (`lemma1_baseCaseH`) and Lemma 3
  (`exists_adj_not_exists_odd_path_hGraph`).
- `Papers/arxiv_2506_09667/PlanarHamiltonianInfra.lean`, `PlanarHamiltonianParts.lean`,
  `PlanarHamiltonianOuter.lean`: Internal segment-forcing, local `Fin 13` splicing, and
  case-analysis modules supporting Lemma 2.
- `Papers/arxiv_2506_09667/PlanarHamiltonian.lean`: Lemma 2 (`isHamiltonianConnected_hGraph`)
  and Theorem 1 (`hGraph_theorem1_properties`, `theorem1_hFamily`).
- `Papers/arxiv_2506_09667/PorousHamiltonian.lean`: Lemma 4 (`isHamiltonianConnected_fGraph`).
- `Papers/arxiv_2506_09667/PorousCycleSpectrum.lean`: Lemma 5
  (`not_mem_cycleSpectrum_fGraph_mul_three`, `not_mem_cycleSpectrum_fGraph_mul_three_add_one`),
  Lemma 6 (`fCycleSpectrumSet_subset_cycleSpectrum`), and Theorem 2 (`cycleSpectrum_fGraph`,
  `ncard_cycleSpectrum_fGraph`, `exists_cubic_hamiltonianConnected_cycleSpectrum`).
- `PaperLib/Combinatorics/SimpleGraph/HamiltonianConnected.lean`: Paper-independent
  definitions and theorems on `SimpleGraph.cycleSpectrum`, `SimpleGraph.IsHamiltonianConnected`,
  minimum-degree and edge bounds, and Ore's theorem for Hamiltonian-connectedness.

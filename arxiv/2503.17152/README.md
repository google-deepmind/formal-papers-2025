# A Note on Mixed Cages of Girth 5 (`arXiv:2503.17152v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Note on Mixed Cages of Girth 5*
- **Author(s)**: Gabriela Araujo-Pardo, Lydia Mirabel Mendoza-Cadena
- **Copyright**: Copyright © 2025 Gabriela Araujo-Pardo, Lydia Mirabel Mendoza-Cadena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17152 (`arXiv:2503.17152v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of *A Note on Mixed Cages of Girth 5*
(`arXiv:2503.17152v1`) by Gabriela Araujo-Pardo and Lydia Mirabel Mendoza-Cadena, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

General definitions and extremal properties of `[z, r]`-mixed regular graphs, `[z, r; g]`-mixed
graphs, `[z, r; g]`-mixed cages, and `MixedGraph.mixedCageOrder z r g` ($n[z, r; g]$) are developed
in `PaperLib/Combinatorics/MixedGraph/MixedCage.lean`; general girth-five mixed Moore lower
bounds (`r ^ 2 + 2 * r + 3 ≤ mixedCageOrder z r 5` and
`r ^ 2 + r + 4 * z + 1 ≤ mixedCageOrder z r 5` for `4 * z ≤ r + 2`) in
`PaperLib/Combinatorics/MixedGraph/MooreBound.lean`; general elliptic semiplanes from flagless
point-line deletion in `PaperLib/Combinatorics/Configuration/EllipticSemiplane.lean`; and
circulant digraphs on `ZMod n` in `PaperLib/Combinatorics/Digraph/Circulant.lean`.

## Module Structure

- `Papers/arxiv_2503_17152.lean`: umbrella module re-exporting all paper modules.
- `Papers/arxiv_2503_17152/EllipticSemiplane.lean`: coordinatized projective plane $PG(2; q)$ over
  a field $F$, isomorphism with `ℙ F (Fin 3 → F)`, Levi incidence graph $G_{(2, q)}$ as a
  $[0, q + 1; 6]$-mixed cage of order $2q^2 + 2q + 2$ and girth $6$, and Definition 1's elliptic
  semiplane graph $G_q$ canonically isomorphic to `Configuration.ellipticSemiplaneGraph` of order
  $2(q - 1)(q + 1) = 2q^2 - 2$, degree $q$, and girth $6$.
- `Papers/arxiv_2503_17152/CirculantDigraph.lean`: primitive elements of $\mathbb{F}_q^\times$ and
  circulant digraphs $\vec{C}_n(1, 2, \dots, z)$ (backed by `Digraph.circulantZMod`) as
  $[z, 0; g]$-mixed graphs when $n = z(g - 1) + 1$.
- `Papers/arxiv_2503_17152/MixedGirthFive.lean`: partition of $G_q$ into $2(q + 1)$ parts of size
  $q - 1$ with inter-part matchings, construction of the mixed graph family $H_q$, Lemma 2
  ($\mathrm{girth}(H_q) = 5$), Corollary 3 ($H_q$ is a $[k, q; 5]$-mixed graph), Corollary 4
  ($n[k, q; 5] \le 2q^2 - 2$), and the full two-sided enclosure
  $q^2 + q + 4z + 1 \le n[z, q; 5] \le 2q^2 - 2$.

## Source Correspondence

| Source item (`arxiv.tex`) | Lean declaration(s) in `Papers.arxiv_2503_17152` |
| --- | --- |
| §2 (`arxiv.tex:101-112`), $PG(2; q)$ & $G_{(2, q)}$ | `PG2Point`, `PG2Line`, `PG2Incident`, `pg2IsoProjectivization`, `projectivePlaneGraph`, `card_projectivePlaneGraph_verts`, `isRegularOfDegree_projectivePlaneGraph`, `diam_projectivePlaneGraph`, `girth_projectivePlaneGraph`, `isMixedCage_projectivePlaneGraph`, `not_isMixedCage_projectivePlaneGraph_zero_card` |
| Definition 1 (`arxiv.tex:115-121`), elliptic semiplane graph $G_q$ | `lineSet`, `pointSet`, `inftyLineSet`, `inftyPointSet`, `ellipticSemiplaneVerts`, `ellipticSemiplaneVerts_eq_compl_deleted`, `ellipticSemiplaneGraph`, `ellipticSemiplaneGraphIsoCanonical`, `card_ellipticSemiplaneVerts`, `card_ellipticSemiplaneVerts_eq_two_mul_sq_sub_two`, `isRegularOfDegree_ellipticSemiplaneGraph`, `girth_ellipticSemiplaneGraph` |
| §2 (`arxiv.tex:123`), primitive elements of $\mathbb{F}_q^\times$ | `IsPrimitiveElement`, `exists_isPrimitiveElement`, `isPrimitiveElement_iff_orderOf`, `isPrimitiveElement_iff_powers_range`, `zmodEquivUnits`, `zmodEquivUnits_add`, `isPrimitiveElement_three_zmod_seven`, `not_isPrimitiveElement_two_zmod_seven` |
| §2 (`arxiv.tex:125-127`), circulant digraphs $\vec{C}_n(1, \dots, z)$ | `circulantDigraph`, `stdCirculantDigraph`, `isOriented_stdCirculantDigraph`, `isMixedRegularOfGirth_stdCirculantDigraph` |
| §3 (`arxiv.tex:131-201`, Fig. 1), construction of $H_q$ and $H_8$ | `semiplaneArcCoord`, `mixedSemiplaneGraph`, `isMixedRegular_mixedSemiplaneGraph`, `partCirculantEquiv`, `partArc_iff_stdCirculantDigraph_adj`, `isMixedRegularOfGirth_mixedSemiplaneGraph_eight` |
| §3 (`arxiv.tex:203`), $2(q + 1)$-part partition and matchings | `SemiplanePart`, `semiplanePart`, `card_semiplanePart`, `card_semiplanePart_fiber`, `eq_of_digon_of_same_part`, `existsUnique_line_adj_point_of_ne`, `adj_point_inftyLine_iff`, `adj_line_inftyPoint_iff`, `not_adj_inftyLine_inftyPoint` |
| Lemma 2 (`arxiv.tex:205-223`), $H_q$ has girth $5$ | `mixedEgirth_mixedSemiplaneGraph`, `mixedGirth_mixedSemiplaneGraph`, `mixedGirth_mixedSemiplaneGraph_of_seven_le` |
| Corollary 3 (`arxiv.tex:226-228`), $H_q$ is a $[k, q; 5]$-mixed graph | `seven_le_iff_one_le_of_isPrimePow`, `isMixedRegularOfGirth_mixedSemiplaneGraph`, `isMixedRegularOfGirth_mixedSemiplaneGraph_of_one_le`, `mixedGirth_mixedSemiplaneGraph_zero` |
| Corollary 4 (`arxiv.tex:230-235`), $n[k, q; 5] \le 2q^2 - 2$ & enclosure | `existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two`, `mixedCageOrder_le_two_mul_sq_sub_two`, `mixedCageOrder_le_two_mul_sq_sub_two_of_le`, `ahmBound_and_two_mul_sq_sub_two_enclosure`, `ahmBound_and_two_mul_sq_sub_two_enclosure_eight`, `not_existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two_of_large_z` |

## Formalization Notes

1. **Inherited Section 3 standing hypothesis $q \ge 7$ (equivalently $k \ge 1$) in Corollary 3 (`arxiv.tex:131, 226-228`)**:
   Section 3 opens with the standing assumption that $q \ge 7$ is a prime power (`arxiv.tex:131`).
   Corollary 3 (`arxiv.tex:226-228`) states *"For all prime power $q$ and $k$ such that
   $q - 1 = 4k + R$ for some $R \in \{1, \dots, 5\}$, the graph $H_q$ is a $[k, q, 5]$-mixed
   graph"*, whereas Corollary 4 (`arxiv.tex:230-233`) explicitly states *"let $k$ be a positive
   integer"*. When $k = 0$ ($q \in \{2, 3, 4, 5\}$), the jump set $\{1, \dots, k\}$ is empty, so no
   oriented arcs are added and $H_q = G_q$ has girth $6$ rather than $5$
   (`Papers.arxiv_2503_17152.mixedGirth_mixedSemiplaneGraph_zero`). Because $6$ is not a prime
   power, $q \ge 7$ and $k \ge 1$ are equivalent for prime powers $q$ satisfying $q - 1 = 4k + R$
   with $R \in \{1, \dots, 5\}$ (`Papers.arxiv_2503_17152.seven_le_iff_one_le_of_isPrimePow`), and
   Corollary 3 is formalized under both equivalent formulations
   (`Papers.arxiv_2503_17152.isMixedRegularOfGirth_mixedSemiplaneGraph` and
   `Papers.arxiv_2503_17152.isMixedRegularOfGirth_mixedSemiplaneGraph_of_one_le`).
2. **Parameter regime $1 \le z \le k$ in the concluding enclosure (`arxiv.tex:76, 93, 235`)**:
   The concluding comparison (`arxiv.tex:235`, `arXiv:2503.17152v1`) states
   $q^2 + q + 4z + 1 \le n[z, q; 5] \le 2q^2 - 2$ for $q - 1 = 4k + R$ and $R \in \{1, \dots, 5\}$.
   The Lean theorem `Papers.arxiv_2503_17152.ahmBound_and_two_mul_sq_sub_two_enclosure` proves
   both sides with the full $4z$ lower bound under the intended regime `z ∈ Finset.Icc 1 k` (for
   which $4z \le 4k \le q - 2 \le q + 2$ satisfies the mixed Moore bound hypothesis); for
   unbounded $z \ge q^2$, a $[z, q; 5]$-mixed graph cannot have order $2q^2 - 2$
   (`Papers.arxiv_2503_17152.not_existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two_of_large_z`).
   Similarly, the abstract (`arxiv.tex:76`) and introduction (`arxiv.tex:93`) write $q - 1 \le 4z + R$
   where the construction uses $q - 1 = 4k + R$ with $1 \le z \le k$.
3. **Minor exposition slips in `arxiv.tex` (`arxiv.tex:111, 123, 131, 199, 209, 222`)**:
   - `arxiv.tex:111` describes $G_{(2, q)}$ as a "$[0, q; 6]$-mixed cage"; as $G_{(2, q)}$ is
     $(q + 1)$-regular (`arxiv.tex:105`), it is a $[0, q + 1; 6]$-mixed cage
     (`Papers.arxiv_2503_17152.isMixedCage_projectivePlaneGraph`,
     `Papers.arxiv_2503_17152.not_isMixedCage_projectivePlaneGraph_zero_card`).
   - `arxiv.tex:123` gives $2$ as a passing example of a primitive element of $\mathbb{F}_7$; since
     $2^3 \equiv 1 \pmod 7$, $2$ has multiplicative order $3$ rather than $6$
     (`Papers.arxiv_2503_17152.not_isPrimitiveElement_two_zmod_seven`), while $3$ is a primitive
     element (`Papers.arxiv_2503_17152.isPrimitiveElement_three_zmod_seven`).
   - `arxiv.tex:131` refers to $G_q$ as having "$q^2 - 1$ nodes" ($q^2 - 1$ is the number of point
     vertices, half the total order $2(q - 1)(q + 1) = 2q^2 - 2$ stated in Definition 1 at
     `arxiv.tex:121` and Corollary 4 at `arxiv.tex:232`).
   - `arxiv.tex:199` (caption of Figure 1, $q = 8$) writes "$k = 1$ as $7 = 5 \times 1 + 2$" for
     $8 - 1 = 4 \times 1 + 3$ ($k = 1, R = 3$).
   - `arxiv.tex:209` (first sentence of the proof of Lemma 2) writes "all undirected cycles have
     length at most 6" for "at least 6" (since $\mathrm{girth}(G_q) = 6$).
   - `arxiv.tex:222` (explicit $5$-cycle witness in Lemma 2) writes
     $((1, 0), [m, b], (\xi^{q - 2}, m\xi^{q - 2} + b), (1, m\xi^{q - 2} + b), L_1)$, where
     incidence of $(1, 0)$ with $[m, b]$ requires $0 = m \cdot 1 + b$, i.e., $b = -m$ (for example
     $m = 1, b = -1$).

# Formalization of *On the Vietoris-Rips Complexes of Integer Lattices* (`arXiv:2511.04238v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of:

> Raju Kumar Gupta, Sourav Sarkar, Samir Shukla,
> *On the Vietoris-Rips Complexes of Integer Lattices*,
> `arXiv:2511.04238v1` (submitted 2025-11-06, `math.CO`).

## Scope

- Every compiled definition, lemma, proposition, theorem, claim, conjecture, and question in `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`) is formalized in `namespace Papers.arxiv_2511_04238`, exported via [`Papers/arxiv_2511_04238.lean`](Papers/arxiv_2511_04238/).
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`s and no external megatheorems.
- Four minor boundary/missing-hypothesis discrepancies in the preprint (Lemmas 3.7 and 3.10, Theorem 4.13, and Conjecture 5.1) are documented in [Formalization Notes](#formalization-notes) with formal counterexamples and sharp repairs; all downstream main theorems are proved in full.
- Open conjectures (Conjecture 1.1 / Zaremsky's conjecture, Conjecture 5.1, Conjecture 5.4) and open questions (Questions 5.2, 5.3) are stated as named `Prop` definitions, and the paper's conditional derivations of Conjecture 1.1 from (repaired) Conjecture 5.1 and from Conjecture 5.4 are proved formally.

## Module Map

### Supporting Reusable Library Modules (`PaperLib/`)
- `PaperLib.AlgebraicTopology.SimplicialComplex.Domination`: Vertex domination, flag-complex closed-neighborhood removal (Proposition 2.3), link-deletion wedge decomposition (Proposition 2.1), and subcomplex-exhaustion Whitehead contractibility.
- `PaperLib.AlgebraicTopology.SimplicialComplex.RipsLattice`: Vietoris–Rips complexes $\mathcal{VR}(X; r)$ (`vietorisRipsComplexLE`), graph Rips complexes on $\mathbb{Z}^n$, the canonical homeomorphism $|\mathcal{VR}_{\mathrm{graph}}(\mathbb{Z}^n; r)| \simeq_t |\mathcal{VR}(\ell^1(\mathbb{Z}^n); r)|$, and `SimpleGraph.ZaremskyRipsContractibilityConjecture`.
- `PaperLib.AlgebraicTopology.SimplicialComplex.GreedyMorse`: Partial and acyclic matchings on posets, the greedy vertex-ordered matching on simplicial face posets, and acyclicity/criticality criteria.
- `PaperLib.AlgebraicTopology.SimplicialComplex.MorseHomology`: Forman–Kozlov discrete Morse theory (Theorem 4.5), concentrated cellular/singular homology, simple connectivity, and finite sphere-bouquet homotopy equivalence (Remark 4.6).
- `PaperLib.AlgebraicTopology.Sphere.MooreBouquet`: Simply connected CW Moore-space recognition for finite and countably infinite sphere wedges.

### Paper Modules (`Papers/arxiv_2511_04238/`)
- [`Defs.lean`](Papers/arxiv_2511_04238/Defs.lean): Manhattan distance, anti-lexicographic order $\prec$, coordinate shrinking $\lambda^{[x; S]}$ (Definition 3.1), signed shifts $x^{i_1, \ldots, i_k}$ and $x^{[i; k^+]}$, and grid boxes $\mathcal{G}_m^n$.
- [`StepLink.lean`](Papers/arxiv_2511_04238/StepLink.lean): Preliminaries (Propositions 2.1, 2.3; Definition 2.2), Cayley-graph word metric on $\mathbb{Z}^n$, box clamping retractions, and step-link complexes $\Gamma_n^{\alpha, r}$.
- [`CoordBounds.lean`](Papers/arxiv_2511_04238/CoordBounds.lean): Lemmas 3.2, 3.3, 3.4, and 3.5.
- [`TupleSums.lean`](Papers/arxiv_2511_04238/TupleSums.lean): Lemmas 3.7 and 3.10 (counterexamples and repaired statements), Claim 3.9 (`claim1`), and the reduction steps of Lemmas 3.8 and 3.11.
- [`StrictBounds.lean`](Papers/arxiv_2511_04238/StrictBounds.lean): Lemma 3.6, full Lemmas 3.8 and 3.11, and Lemma 3.12 (including Claims 3.13 and 3.14).
- [`Contractibility.lean`](Papers/arxiv_2511_04238/Contractibility.lean): Theorems 3.15 / 1.2 ($n \le 5, r \ge n$), Theorems 3.16 / 1.3 ($n = 6, r \ge 10$), Theorem 4.13 ($n = 2, m = 3$) counterexample, and Conjecture 5.1 (disproof of literal form and conditional proof of Conjecture 1.1 from the $r \ge 4$ repair).
- [`MaximalSimplices.lean`](Papers/arxiv_2511_04238/MaximalSimplices.lean): Lemma 4.1 (maximal simplices of $\mathcal{VR}(\mathbb{Z}^n; 2)$).
- [`BoxSimplices.lean`](Papers/arxiv_2511_04238/BoxSimplices.lean): Lemma 4.2 (maximal simplices of $\Delta_m^{n, 2}$), dimension bound $2n$, and closed-neighborhood containment for $2$-simplices and $(\ge 4)$-simplices.
- [`BoxMorse.lean`](Papers/arxiv_2511_04238/BoxMorse.lean): Anti-lexicographic greedy matching $\mu$ on $\Delta_m^{n, 2}$, Proposition 4.7, and Lemmas 4.8, 4.9, and 4.10 (all critical faces have dimension $3$).
- [`BoxHomotopy.lean`](Papers/arxiv_2511_04238/BoxHomotopy.lean): Lemma 4.11 ($\ge (m - 2)^3$ critical $3$-simplices in $\Delta_m^{3, 2}$), Proposition 4.12 (retraction $\Delta_m^{n, 2} \to \Delta_m^{3, 2}$), and Theorem 4.13 ($\Delta_m^{n, 2} \simeq \bigvee^{\nu_m} \mathbb{S}^3$, $\nu_m \ge (m - 2)^3$).
- [`ScaleTwoHomotopy.lean`](Papers/arxiv_2511_04238/ScaleTwoHomotopy.lean): Theorems 4.14 / 1.5 (simple connectivity of $\mathcal{VR}(\mathbb{Z}^n; r)$ for $r \ge 2$), Theorems 4.15 / 1.4 ($\mathcal{VR}(\mathbb{Z}^n; 2) \simeq \bigvee_{\mathbb{N}} \mathbb{S}^3$ for $n \ge 3$), Questions 5.2–5.3, and Conjecture 5.4 (with conditional derivation of Conjecture 1.1).

## Main Results Correspondence

| Paper Reference | Formal Declaration (`Papers.arxiv_2511_04238`) |
|---|---|
| Conjecture 1.1 (`conj:main`) | `SimpleGraph.ZaremskyRipsContractibilityConjecture` |
| Theorems 1.2 & 3.15 (`thm:n<=5`, `maintheorem`) | `contractibleSpace_intRipsComplex_of_le_five`, `contractibleSpace_vietorisRipsComplexLE_of_le_five`, `zaremskyRipsContractibilityConjectureAt_of_le_five` |
| Theorems 1.3 & 3.16 (`thm:n=6`, `thm:n=6(Inside)`) | `contractibleSpace_intRipsComplex_six`, `contractibleSpace_vietorisRipsComplexLE_six` |
| Theorems 1.4 & 4.15 (`thm:r=2_Intro`, `thm:(Z^n;2)`) | `homotopyEquiv_intRipsComplex_two_sphereWedge_nat`, `homotopyEquiv_vietorisRipsComplexLE_two_sphereWedge_nat` |
| Theorems 1.5 & 4.14 (`thm:simplyconnected_intro`, `theorem:simplyconnected_inside`) | `simplyConnectedSpace_intRipsComplex`, `simplyConnectedSpace_vietorisRipsComplexLE` |
| Propositions 2.1 & 2.3 (`Link and Deletion`, `flag`) | `link_deletion_wedge_homotopyEquiv`, `flag_homotopyEquiv_restrict_compl_of_closedNeighborhood_subset` |
| Lemmas 3.2–3.12 | `lemma_3_2_one_vertex`, `homotopyEquiv_stepLinkComplex_leHalfFloorSet`, `lemma_3_4_two_vertex`, `homotopyEquiv_stepLinkComplex_pairHalfCeilSet`, `homotopyEquiv_stepLinkComplex_ltHalfFloorSet`, `threevertex_i`/`ii`/`iii`, `homotopyEquiv_stepLinkComplex_tripleBoundSet`, `fourvertex_i`/`ii`/`iii`, `homotopyEquiv_stepLinkComplex_quadBoundSet`, `homotopyEquiv_stepLinkComplex_strictQuadSupportSet` |
| Lemmas 4.1 & 4.2 | `maximal_simplex_intRipsComplex_two`, `maximal_simplex_boxRipsComplex_two` |
| Prop. 4.7, Lemmas 4.8–4.11, Prop. 4.12 | `not_isCritical_boxMorseMatching_of_exists_lt_insert_mem`, `no_critical_dim_zero_or_one_boxMorseMatching`, `not_isCritical_boxMorseMatching_of_card_three`, `not_isCritical_boxMorseMatching_of_five_le_card`, `card_criticalFace_boxMorseMatching_three_ge`, `boxRipsRetractToThree` |
| Theorem 4.13 (`theorem:finitecase`) | `homotopyEquiv_boxRipsComplex_two_sphereBouquet_of_le` (with `not_homotopyEquiv_boxRipsComplex_two_three_sphereBouquet` for $n = 2$) |
| Conjecture 5.1 & implication | `FutureStepLinkReductionConjecture`, `not_futureStepLinkReductionConjecture`, `FutureStepLinkReductionConjectureGeFour`, `zaremskyRipsContractibilityConjecture_of_futureStepLinkReductionConjectureGeFour` |
| Questions 5.2–5.3 & Conjecture 5.4 | `ScaleThreeWedgeQuestion`, `IntermediateScaleSphereWedgeQuestion`, `LatticeCubeHomologyConjecture`, `zaremskyRipsContractibilityConjecture_of_latticeCubeHomologyConjecture` |

## Source & Attribution

- **Title**: *On the Vietoris-Rips Complexes of Integer Lattices*
- **Author(s)**: Raju Kumar Gupta, Sourav Sarkar, Samir Shukla
- **Copyright**: Copyright © 2025 Raju Kumar Gupta, Sourav Sarkar, Samir Shukla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04238 (`arXiv:2511.04238v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source file: `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`).

All counterexamples and repaired statements below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Lemma 3.7 (`\label{threevertex}`, `Rips_Complexes_of_Integer_Lattices.tex:636-644`, `arXiv:2511.04238v1`)**:
   - **Discrepancy**: The statement assumes $|y_l| = |x_l| - 1$ for $l \in \{i, j, k\}$ and $y_l = x_l$ for $l \notin \{i, j, k\}$, but omits the hypothesis $d(x, y) = 3$ (i.e., that $y_l$ has the same sign as $x_l$ when $y_l \neq 0$, as for $y = \lambda^{[x; ijk]}$). Without $d(x, y) = 3$, a coordinate of $y$ can flip sign (e.g., $x_i = -2$, $y_i = 1$), invalidating the inequality $|z_l - y_l| \le |z_l - x_l| + 1$ used in the proof.
   - **Formal counterexamples**: `Papers.arxiv_2511_04238.threevertex_counterexamples` disproves the literal statements of parts (i), (ii), and (iii) without $d(x, y) = 3$.
   - **Repair**: Adding $d(x, y) = 3$ (automatically satisfied whenever $y = \lambda^{[x; ijk]}$ with $x_i, x_j, x_k \neq 0$, as in all applications in the paper) restores all three parts (`Papers.arxiv_2511_04238.threevertex_i`, `threevertex_ii`, `threevertex_iii`, `threevertex_shrinkTowardZero`).

2. **Lemma 3.10 (`\label{fourvertex}`, `Rips_Complexes_of_Integer_Lattices.tex:736-744`, `arXiv:2511.04238v1`)**:
   - **Discrepancy**: As in Lemma 3.7, the statement assumes $|y_t| = |x_t| - 1$ for $t \in \{i, j, k, l\}$ and $y_s = x_s$ otherwise, but omits $d(x, y) = 4$ (note that the proof of part (i) at line 751 explicitly invokes "$d(y, x) = 4$"). Without $d(x, y) = 4$, sign flips break all three parts.
   - **Formal counterexamples**: `Papers.arxiv_2511_04238.fourvertex_counterexamples` disproves the literal statements of parts (i), (ii), and (iii) without $d(x, y) = 4$.
   - **Repair**: Adding $d(x, y) = 4$ (automatically satisfied for $y = \lambda^{[x; ijkl]}$ with $x_i, x_j, x_k, x_l \neq 0$) restores all three parts (`Papers.arxiv_2511_04238.fourvertex_i`, `fourvertex_ii`, `fourvertex_iii`, `fourvertex_shrinkTowardZero`).

3. **Theorem 4.13 (`\label{theorem:finitecase}`, `Rips_Complexes_of_Integer_Lattices.tex:1593-1596`, `arXiv:2511.04238v1`)**:
   - **Discrepancy**: The theorem states "For $m \ge 3$, $\Delta_m^{n, 2} \simeq \bigvee^{\nu_m} \mathbb{S}^3$, where $\nu_m \ge (m - 2)^3$" without stating the hypothesis $n \ge 3$ (Section 4 has no global $n \ge 3$ standing hypothesis; Lemma 4.2 explicitly assumes $n \ge 2$). For $n = 2$ and $m = 3$, $\Delta_3^{2, 2}$ is contractible (by Theorem 3.15), so it cannot be homotopy equivalent to a bouquet of $\nu_3 \ge (3 - 2)^3 = 1$ three-spheres.
   - **Formal counterexample**: `Papers.arxiv_2511_04238.not_homotopyEquiv_boxRipsComplex_two_three_sphereBouquet` proves that for every $\nu \ge (3 - 2)^3$, $|\Delta_3^{2, 2}|$ is not homotopy equivalent to $\bigvee^\nu \mathbb{S}^3$.
   - **Repair**: Adding $n \ge 3$ (matching Lemma 4.8, Lemma 4.11, and Proposition 4.12 cited in the proof at line 1599) makes the statement true (`Papers.arxiv_2511_04238.homotopyEquiv_boxRipsComplex_two_sphereBouquet_of_le`).

4. **Conjecture 5.1 (`\label{conj:future}`, `Rips_Complexes_of_Integer_Lattices.tex:1655-1657`, `arXiv:2511.04238v1`)**:
   - **Discrepancy**: The conjecture is stated for $r \ge n \ge 2$ with condition (i) requiring $|x_i| < \lfloor r / 2 \rfloor$ for all $i \in [n]$. For $r \in \{2, 3\}$, $\lfloor r / 2 \rfloor = 1$, so condition (i) forces $x = \mathbf{0} \notin V(\Gamma_n^{\alpha, r})$, making the induced subcomplex $\Delta$ empty while $\Gamma_n^{\alpha, r}$ is nonempty.
   - **Formal disproof**: `Papers.arxiv_2511_04238.not_futureStepLinkReductionConjecture` disproves the literal conjecture at $n = 2, r = 2, m = 1, \alpha = 0$.
   - **Repair**: Strengthening the lower bound to $r \ge 4$ (`Papers.arxiv_2511_04238.FutureStepLinkReductionConjectureGeFour`) avoids the empty subcomplex and suffices to derive Zaremsky's Conjecture 1.1 (`Papers.arxiv_2511_04238.zaremskyRipsContractibilityConjecture_of_futureStepLinkReductionConjectureGeFour`), since $n \le 3$ is already settled unconditionally by Theorem 3.15.

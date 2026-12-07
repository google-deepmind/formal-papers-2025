# Circulant TSP: Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds (`arXiv:2506.10758v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel C. Gutekunst, *"Circulant TSP: Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds"* (`arXiv:2506.10758v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All counterexamples and sharp amended statements below are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv-2506.10758/Errata.lean`](Papers/arxiv_2506_10758/Errata.lean), referring strictly to the compiled text of `main.tex` (`arXiv:2506.10758v1`).

---

### 1. Introduction: $n = 4$ Hamiltonian Path Example

- **Source location**: Section 1 (Introduction), `main.tex` line 251 (`arXiv:2506.10758v1`).
- **Source statement**: *"A Hamiltonian path can either use three short edges, two short edges and one long edge, or one short edge and three long edges."*
- **Note**: A Hamiltonian path on $n = 4$ vertices has $n - 1 = 3$ edges rather than $4$, so `(1, 3)` ("one short edge and three long edges") has sum $4 \neq 3$ and violates the divisibility obstruction for $q = 2$. In the rightmost diagram of Figure 1 (lines 282–290, path `1 — 4 — 2 — 3`), the third valid path instead uses **one short edge (`{2, 3}`) and two long edges (`{1, 4}`, `{4, 2}`)**, i.e., edge-length vector `(1, 2)`.
- **Formal verification & repair** (`erratum_intro_four_one_short_three_long`): Proves `¬ SimpleGraph.IsRealizablePathEdgeLengths 4 ![1, 3]`, `SimpleGraph.IsRealizablePathEdgeLengths 4 ![1, 2]`, and `SimpleGraph.numRealizablePathEdgeLengths 4 = 3`.

---

### 2. Section 3.1 Proposition 3.1: Prime Polytope `EL(p)` Boundary Cases and Ambient Space

- **Source location**: Section 3.1, Proposition 3.1, `main.tex` lines 536–538 (`arXiv:2506.10758v1`).
- **Source statement**: *"Let $n$ be prime. The polytope $EL(n)$ has exactly $d = \lfloor \frac{n}{2}\rfloor$ vertices and $d = \lfloor \frac{n}{2}\rfloor$ facets. Specifically, the polytope $EL(n)$ is a scaled simplex $\{x \in \mathbb{R}^n : x_1 + \dots + x_n = n,\, x_i \geq 0 \text{ for } i = 1, \dots, d\}$."*
- **Discrepancies**:
  1. At the prime $p = 2$, $K_2$ admits no simple Hamiltonian cycles, so $EL(2) = \emptyset$ has $0 \neq \lfloor 2/2 \rfloor = 1$ vertices and $0 \neq 1$ facets.
  2. At the prime $p = 3$, $d = \lfloor 3/2 \rfloor = 1$ and $EL(3) = \{(3)\} \subset \mathbb{R}^1$ is a $0$-dimensional simplex (a single point), which has $0 \neq 1$ facets (`ncard_facets_edgeLengthPolytope_three`).
  3. The printed set sits in $\mathbb{R}^n$ with nonnegativity imposed only on coordinates $1, \dots, d$, leaving $x_{d+1}, \dots, x_n$ unconstrained; for every odd prime (e.g., $p = 3$, where `(3, t, -t)` lies in the printed set for all $t \in \mathbb{R}$), the printed set is unbounded and lives in $\mathbb{R}^p$ instead of $\mathbb{R}^{\lfloor p/2 \rfloor}$.
- **Formal verification & adjusted formulation** (`erratum_prop3_1_prime_facets_and_set`, `SmallAndStructuredPolytopes.lean`): Proves the $p = 2$ and $p = 3$ boundary counterexamples and the unbounded witness `![3, t, -t]`, and establishes the sharp statements for all primes $p$:
  - For primes $p \ge 3$, $EL(p)$ has $p / 2$ extreme points and equals the scaled standard simplex in $\mathbb{R}^{p / 2}$ (`edgeLengthPolytope_eq_smul_stdSimplex_of_prime`, `edgeLengthPolytope_eq_nonneg_sum_of_prime`, `ncard_extremePoints_edgeLengthPolytope_of_prime`).
  - For primes $p \ge 5$, $EL(p)$ has $p / 2$ facets (`ncard_facets_edgeLengthPolytope_of_prime`).

---

### 3. Section 4.1 Definition 4.4: Last-Slice `gcd` Condition

- **Source location**: Section 4.1, Definition 4.4 (Encoding Sequence), `main.tex` line 657 (`arXiv:2506.10758v1`).
- **Source statement**: *"$s_k \in \{1 \leq j \leq d : \gcd(n, d) = 1\}$."*
- **Note**: For $n = 2^k$ and $d = 2^k / 2 = 2^{k-1}$ with $k \ge 2$, $\gcd(n, d) = 2^{k-1} \neq 1$, so filtering by $\gcd(n, d) = 1$ produces the empty set rather than the final slice $S_k$. As in Proposition 4.2, Proposition 4.3, and Section 4.2 (line 725), the intended condition is $\gcd(n, j) = 1$.
- **Formal verification & repair** (`erratum_defn4_4_gcd_typo`): Proves that the printed filter `{j : Fin (2 ^ k / 2) | Nat.gcd (2 ^ k) (2 ^ k / 2) = 1}` is empty for all $k \ge 2$, while `sliceSet k ⟨k - 1, _⟩` (defined with `Nat.gcd (2 ^ k) (j.val + 1) = 1`) has cardinality $2^{k-2}$ (`card_sliceSet_last`) and yields the exact count $2^k \prod_{i=1}^{k-3} (2^i + 1)$ of encoding sequences for $k \ge 4$ (`card_encodingSeq`).

---

### 4. Section 4.1 Table 2: Non-Hamiltonian Extended Vectors in Rows 5–6

- **Source location**: Section 4.1, Table 2, caption (line 665) and rows 5–6 (lines 673–674), `main.tex` (`arXiv:2506.10758v1`).
- **Source statement**: Table 2 carries the caption *"Extended edge-length vectors correspond to Hamiltonian cycles"*, and rows 5 and 6 (for encoding sequences `(4, x, 1)` and `(4, x, 3)`) list the extended edge-length vectors `(4, 0, 0, 4)` and `(0, 0, 4, 4)`.
- **Note**: Neither `(4, 0, 0, 4)` nor `(0, 0, 4, 4)` is realized by a Hamiltonian cycle on $K_8$, and neither lies in $EL(8)$: every point $x \in EL(8)$ satisfies the valid inequalities $x_1 + 2 x_2 + 3 x_3 \ge 6$ and $3 x_1 + 2 x_2 + x_3 \ge 6$, both of which evaluate to $4 < 6$ on `(4, 0, 0, 4)` and `(0, 0, 4, 4)`. Consistently with Section 5 (`main.tex` line 902), the $+1$ BLG cycle extension applies when $s_{k-1} \neq x$ (the 6 valid rows in `table2_blg8_examples`), while the true vertices of $EL(8)$ with $t_4 = 4, t_2 = 0$ are `(1, 0, 3, 4)` and `(3, 0, 1, 4)`.
- **Formal verification & repair** (`erratum_table2_rows5_6_non_hamiltonian`, `table2_blg8_examples`): Proves `(4, 0, 0, 4), (0, 0, 4, 4) ∉ elCycleGenerators 8` and `∉ edgeLengthPolytope 8`, while proving `(1, 0, 3, 4), (3, 0, 1, 4) ∈ elCycleGenerators 8` and `∈ (edgeLengthPolytope 8).extremePoints ℝ`.

---

### 5. Section 5 Figure 6 Prose and Proof Sketch of Proposition 2.4

- **Source location**: Section 5, Figure 6 prose (`main.tex` line 770) and Proof (Sketch) of Proposition 2.4 (`main.tex` line 890) (`arXiv:2506.10758v1`).
- **Source statements & discrepancies**:
  1. Line 770 writes `$\{v \in [24] : v \equiv_{g_2^\phi} 1\} = \{1, 3, 5, \dots, 31\}$` and writes $\phi(2) = 6$ for the Figure 6 example ($n = 32$, $\phi(1) = 8$, $\phi(2) = 10$, $\phi(3) = 7$, $g_1^\phi = 8$, $g_2^\phi = 2$). In fact $25, 27, 29, 31 \notin [24]$ (the ambient vertex set is $[32]$, giving $16$ vertices in the coset), and the second edge length is $\phi(2) = 10$ (matching the Figure 6 caption and TikZ labels `1 — 11 — 21 — 31`).
  2. Line 890 states that stage $j$ merges paths into a single path on `$\{v \in [n] : v \equiv_{g_{j-1}^\phi} 1\}$` (which has $n / g_{j-1}^\phi$ vertices rather than $n / g_j^\phi$, e.g., $4$ vs. $16$ at $j = 2$ in Figure 6) and gives the odd-$t$ connecting-edge range as `$1 \le t \le \frac{g_{j-1}^\phi}{g_j^\phi} - 1,\; t \equiv_2 1$`. Whenever $q = g_{j-1}^\phi / g_j^\phi$ is even (such as $q = 8 / 2 = 4$ in Figure 6 at $j = 2$), $t = q - 1 = 3$ is odd and satisfies $1 \le t \le q - 1$; the resulting edge `{v_1 + 3 \phi(2), v_1 + 4 \phi(2)}` (in `Fin 32`, `{30, 8}` since `0 + 3 • 10 = 30` and `0 + 4 • 10 = 8`) lands on the interior vertex `8` of the $t = 0$ stage-1 path (`0 → 8 → 16 → 24`, endpoints `0` and `24`), forming a cycle and a degree-$3$ vertex rather than a path.
- **Formal verification & adjusted formulation** (`erratum_prop_hp_proof_sketch_and_fig6_prose`, `blgCosetWalk_spec`): Verifies all arithmetic and vertex-membership witnesses on the Figure 6 `n = 32` instance (`8 ∈ (blgCosetWalk 32 _ φ 1).support`, `8 ≠ 0`, `8 ≠ blgCosetEnd 32 _ φ 1 = 24`) and proves that restricting both parity branches to `0 ≤ t ≤ q - 2` (`snakeWalk` / `blgCosetWalk`) yields a simple path visiting all `16` vertices of `{v : Fin 32 | v.val % 2 = 0}`.

## Source & Attribution

- **Title**: *Circulant TSP: Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds*
- **Author(s)**: Samuel C. Gutekunst
- **Copyright**: Copyright © 2025 Samuel C. Gutekunst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10758 (`arXiv:2506.10758v1`); arXiv cs.DM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, claims, propositions, theorems, corollaries, examples, tables (`Table 1` and `Table 2`), figures (`Figure 1`–`Figure 6`), and `Appendix A` (`n = 7..14`) of `main.tex` (`arXiv:2506.10758v1`), including the McKay–Peters cyclotomic irreducibility theorem equating OEIS A352568 and OEIS A030077 for $n = 2^k$.
- **Boundary & Reference Notes**:
  - The open **Buratti–Horak–Rosa conjecture** is formalized as a reusable `Prop` definition (`SimpleGraph.BurattiHorakRosaConjecture`) alongside the proved divisibility necessity theorem (`SimpleGraph.Walk.IsHamiltonian.isBurattiHorakRosaAdmissible`); no theorem in the formalization assumes the conjecture.
  - In **Table 1**, all `STSP(6..14)` vertex counts `(n - 1)! / 2` (`table1_stsp_vertex_counts`) and all `EL(6..14)` vertex and facet counts (`edgeLengthPolytope_6_counts` through `edgeLengthPolytope_14_counts`) are proved formally; the `STSP(6..9)` facet counts quoted from Boyd–Cunningham (1991), Christof–Jünger–Reinelt (1991), and Christof–Reinelt (1996) are background literature citations (`STSP(10..14)` facet counts are listed as `?`).
  - Five minor statement discrepancies found in the compiled preprint (together with genuine-carrier counterexamples and sharp amended statements) are recorded in `## Formalization Notes` and proved in `Papers/arxiv-2506.10758/Errata.lean`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv-2506.10758.lean` | Umbrella export importing all modules of `Papers.arxiv_2506_10758`. |
| `PaperLib/Combinatorics/SimpleGraph/BurattiHorakRosa.lean` | Circular edge-length counts (`SimpleGraph.cycleEdgeLength`, `Walk.edgeLengthVec`), divisibility obstruction, `SimpleGraph.BurattiHorakRosaConjecture`, small-$n$ counts ($n \in \{1, 2, 4\}$), and McKay–Peters theorem (`numRealizableEuclideanPathLengths_two_pow_eq`). |
| `Papers/arxiv-2506.10758/Defs.lean` | Circulant graphs (`circulantLengthGraph`), cost permutations (`IsCostPerm`, `IsStrictCostPerm`), `gSeq`, `blgStopIndex`, `blgEdgeVec`, `IsBLGPathVec`, `stspPolytope`, `edgeLengthProj`, `edgeLengthPolytope`, and divisibility/extreme-point lemmas. |
| `Papers/arxiv-2506.10758/CirculantPaths.lean` | Burkard–Sandholzer component counts and Hamiltonicity (`card_connectedComponent_circulantLengthGraph_prefix`, `circulantLengthGraph_prefix_isHamiltonian_iff`), BLG minimum-cost path (`prop_HP_min_cost`, `blgCosetWalk`), and cycle extension (`exists_blg_extended_cycle`). |
| `Papers/arxiv-2506.10758/SmallAndStructuredPolytopes.lean` | Extreme points and `(n - 1)! / 2` count of `STSP(n)` (`3 ≤ n`), `EL(p)` simplex structure/vertices/facets for prime `p`, and `EL(p ^ 2)` vertex classification and `(p ^ 3 - p) / 4` count for prime `p ≥ 3`. |
| `Papers/arxiv-2506.10758/EncodingSequences.lean` | Slice partition `sliceSet` (`S_1, ..., S_k`), `EncodingSeq`, bijection `blgPathVecEquivEncodingSeq`, exact BLG count `card_encodingSeq`, `two_pow_lt_blgPathCount`, and superpolynomial lower bounds on OEIS A352568 and A030077 (`superpolynomial_numRealizablePathEdgeLengths_and_euclidean`). |
| `Papers/arxiv-2506.10758/PowerOfTwoLowerBound.lean` | Extended cycle vectors (`blgExtendedEdgeVec`), Table 2 verification (`table2_blg8_examples`), `EL(2 ^ k)` vertex lower bound (`ncard_extremePoints_edgeLengthPolytope_two_pow`, `k ≥ 4`), and superpolynomial growth (`superpolynomial_extremePoints_edgeLengthPolytope_two_pow`). |
| `Papers/arxiv-2506.10758/SmallPolytopesCycleTools.lean` | Multiplicative `(ℤ / nℤ)ˣ` cycle automorphisms (`unitLengthEquiv`), odd-edge parity invariant, and tour-list verifier (`checkTourList`). |
| `Papers/arxiv-2506.10758/SmallPolytopesViolators.lean` | Rotated Hamiltonian-cycle DFS (`hasHamCycleShifted`) and branch-and-bound violator enumerator (`collectViolators`, `forall_sum_mul_ge_of_forbidden`). |
| `Papers/arxiv-2506.10758/SmallPolytopesPolyhedral.lean` | Certified rational Double Description and integer rank engine (`ddRun`, `greedyRankGe`, `polyOf`, `DDInv`). |
| `Papers/arxiv-2506.10758/SmallPolytopesFacets.lean` | Inductive soundness proofs for `ddStepOpt_sound` and `ddRun_sound`. |
| `Papers/arxiv-2506.10758/SmallPolytopesFacetCount.lean` | Facet-counting soundness (`ncard_facets_of_doubleDesc_and_rank`, `ncard_facets_of_doubleDesc_filtered`) plus `figure3_circulant_12_example` and `figure6_blg_32_example`. |
| `Papers/arxiv-2506.10758/SmallPolytopes6To10.lean` | `Table 1` `STSP(6..14)` vertex counts (`table1_stsp_vertex_counts`), `Figure 4`–`Figure 5`, `EL(6..10)` vertex/facet counts, and `Appendix A` vertices (`n = 7..10`). |
| `Papers/arxiv-2506.10758/SmallPolytopes11To12.lean` | `Table 1` counts and `Appendix A` vertices for `EL(11)` and `EL(12)`. |
| `Papers/arxiv-2506.10758/SmallPolytopes13To14.lean` | `Table 1` counts and `Appendix A` vertices for `EL(13)` and `EL(14)`. |
| `Papers/arxiv-2506.10758/Errata.lean` | Formalized counterexamples and adjusted formulations for the five discrepancies listed in `## Formalization Notes`. |

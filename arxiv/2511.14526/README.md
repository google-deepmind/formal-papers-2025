# Embracing Exchange Sequences in Oriented Matroids (`arXiv:2511.14526v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kristóf Bérczi and Benedek Nádor, *"A note on embracing
exchange sequences in oriented matroids"*, exported under
[`Papers/arxiv_2511_14526/`](Papers/arxiv_2511_14526/). All paper-specific declarations live
strictly inside `namespace Papers.arxiv_2511_14526`.

## Source & Attribution

- **Title**: *A note on embracing exchange sequences in oriented matroids*
- **Authors**: Kristóf Bérczi and Benedek Nádor
- **Copyright**: Copyright © 2025 Kristóf Bérczi and Benedek Nádor (retained by the authors under
  the license below).
- **Source**: [https://arxiv.org/abs/2511.14526](https://arxiv.org/abs/2511.14526)
  (`arXiv:2511.14526v2`, 2025-11-23; compiled TeX source at
  `simplex.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are
  provided as-is, without warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2511_14526/*.lean`
  and `README.md`) is an AI-generated adaptation translated and formalized from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Open conjectures from the paper —
  Conjecture 1.1 (`Papers.arxiv_2511_14526.ZeroEmbracingSimplexConjecture`), Conjecture 1.2
  (`Papers.arxiv_2511_14526.EmbracingExchangeConjecture`), the Section 2 monotone question
  (`Papers.arxiv_2511_14526.MonotoneEmbracingExchangeQuestion`), Gabow's conjecture
  (`Matroid.GabowConjecture`), White's conjecture (`Matroid.WhiteConjecture`), and Conjecture 3.1
  (`Matroid.HamidouneConjecture`) — are formalized as explicit `Prop` predicates, and conditional
  results (such as `Papers.arxiv_2511_14526.EmbracingExchangeConjecture.{0} →
  Papers.arxiv_2511_14526.ZeroEmbracingSimplexConjecture` and conditional strict monotonicity for
  disjoint bases) take the corresponding conjecture explicitly as a hypothesis.

## Module Overview & Source Correspondence

### Paper Modules (`Papers/arxiv_2511_14526/`)

All declarations in the modules below reside in `namespace Papers.arxiv_2511_14526`.

| Module | Source sections / labels | Main formalizations |
| :--- | :--- | :--- |
| [`AffineEmbracing.lean`](Papers/arxiv_2511_14526/AffineEmbracing.lean) | Sec. 1 | `IsZeroEmbracingSet`, `IsZeroEmbracingSimplex`, `IsZeroEmbracingSetExchangeSeq`, `zeroEmbracingSetExchangeDist`, `IsZeroEmbracingExchangeSeq`, `zeroEmbracingExchangeDist`, `ZeroEmbracingSimplexConjecture`, unconditional `d = 0, 1` verifications, and `d = 2` positive/negative witnesses. |
| [`EmbracingPolyhedron.lean`](Papers/arxiv_2511_14526/EmbracingPolyhedron.lean) | Sec. 1 (lines 194–200) | `embracingMatrix`, `embracingRHS`, `embracingPolyhedron` (`IsConvexPolyhedron`, `IsCompactPolyhedron`, `IsPolytope`), extreme-point correspondence with `0`-embracing affinely independent subfamilies, `1`-skeleton `embracingSkeleton`, and walk-to-exchange-sequence theorem (`exists_isZeroEmbracingExchangeSeq_of_walk`). |
| [`EmbracingMatroid.lean`](Papers/arxiv_2511_14526/EmbracingMatroid.lean) | Sec. 1.1, Sec. 1.2, Sec. 2 (line 295) | `IsEmbracing`, `IsEmbracingExchangeSeq`, `IsMonotoneEmbracingSeq`, `IsStrictlyMonotoneEmbracingSeq`, `embracingExchangeDist`, `EmbracingExchangeConjecture`, `MonotoneEmbracingExchangeQuestion`, rank `0, 1` proofs, $U_{2,3}$ rank-`2` witness, and `vectorSignedMatroid_isEmbracing_iff` / `affineSignedMatroid_isEmbracing_iff`. |
| [`AffineReduction.lean`](Papers/arxiv_2511_14526/AffineReduction.lean) | Sec. 1.2, Sec. 2 (line 295) | `Option`-lift `embracingAffineMatroid`, reduction `orientedMatroid_embracingExchangeConjecture_imp_zeroEmbracingSimplexConjecture`, general `SignedMatroid` lower bound `embracingExchangeDist_ge_rank_of_disjoint`, and conditional strict monotonicity for disjoint bases. |
| [`DirectedTrees.lean`](Papers/arxiv_2511_14526/DirectedTrees.lean) | Sec. 2 | `IsDirectedTreePath`, `IsEmbracingSpanningTree`, `IsEmbracingSpanningForest`, one-step exchange (`one_step_embracing_exchange`, `one_step_embracing_exchange_isBase`), and two-phase monotone exchange algorithm (`exists_monotone_embracing_exchange_seq`, `exists_monotone_embracing_exchange_seq_isBase`). |
| [`GraphicEmbracing.lean`](Papers/arxiv_2511_14526/GraphicEmbracing.lean) | Sec. 1.1, Sec. 2 (Claim 2.3, line 293) | Exact path uniqueness `B[s, vᵢ] = T'[s, vᵢ]` (`one_step_embracing_exchange_path_eq`), directed-path and self-loop characterizations (`graphicSignedMatroid_isEmbracing_iff`, `graphicSignedMatroid_isEmbracing_of_isLoopAt`), equivalence with `IsEmbracingSpanningForest` / `IsEmbracingSpanningTree`, monotone conjecture verification (`graphicSignedMatroid_exists_monotone_embracing_seq`), and disjoint spanning-tree lower bound / strict monotonicity. |
| [`GraphicExample.lean`](Papers/arxiv_2511_14526/GraphicExample.lean) | Sec. 2 (Example 2.1, lines 248–252) | 5-vertex, 6-arc obstruction (`example21Graph`, `example21_no_length_le_two`, `example21_three_step_seq`) and 7-arc oriented graphic matroid realization (`example21MatroidGraph`, `example21Matroid_embracingExchangeDist_eq_three`). |
| [`PlanarCircleConfig.lean`](Papers/arxiv_2511_14526/PlanarCircleConfig.lean) | Sec. 3 | `IsEmbracingSymmExchangeStep`, `IsEmbracingSymmExchangeSeq`, `SymmetricEmbracingStrengthening`, `SymmetricEmbracingStrengtheningOnAffine`, cyclic 6-point unit-circle configuration `IsExample32CircleConfig`, `ne_neg_of_mem_interior`, and affine embracing basis lemmas. |
| [`SymmetricExchangeCounterexample.lean`](Papers/arxiv_2511_14526/SymmetricExchangeCounterexample.lean) | Sec. 1.1, Sec. 3 | Repaired general planar theorem (`IsExample32CircleConfig.not_exists_isEmbracingSymmExchangeSeq_of_interior`), rational Pythagorean refutation (`not_symmetricEmbracingStrengtheningOnAffine`, `not_symmetricEmbracingStrengthening`), and compiling counterexamples for the two compiled statement discrepancies noted below. |

### Supporting General Theory

| Module | Topic |
| :--- | :--- |
| [`PaperLib/Combinatorics/Matroid/SymmetricExchangeConjecture.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Matroid/SymmetricExchangeConjecture.lean) | Symmetric basis exchange sequences, `CompatibleBasePairs`, `GabowConjecture`, `WhiteConjecture`, `HamidouneConjecture`, implications, and unconditional rank `≤ 2` proofs. |
| [`PaperLib/Combinatorics/OrientedMatroid/SignedCircuit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/OrientedMatroid/SignedCircuit.lean) | Signed sets, `(C1)`–`(C4)` `SignedMatroid`, underlying matroid `toMatroid`, `anchoredFundCircuit`, positive-support fundamental circuit characterization, and single-element basis exchange (`symmDiff_ncard_eq_two_iff_exists_exchange`). |
| [`PaperLib/Combinatorics/OrientedMatroid/VectorMatroid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/OrientedMatroid/VectorMatroid.lean) | Realizable vector and affine signed-circuit oriented matroids (`vectorSignedMatroid`, `affineSignedMatroid`), conical-hull and convex-hull characterizations of positive-support fundamental circuits, and affine rank/basis characterizations. |
| [`PaperLib/Combinatorics/OrientedMatroid/GraphicMatroid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/OrientedMatroid/GraphicMatroid.lean) | Rational incidence vectors, `vectorMatroid ℚ o.incidenceVec E(G) = G.cycleMatroid`, `graphicSignedMatroid`, signed cycle circuit classification, and uniform directed-path characterization of positive-support fundamental circuits. |

## Formalization Notes

All notes below refer strictly to the compiled text of `simplex.tex`
(`arXiv:2511.14526v2`, 2025-11-23). All paper-specific Lean declarations cited below live inside
`namespace Papers.arxiv_2511_14526` and are proved under standard Lean axioms.

1. **Section 3, Example 3.2 (`simplex.tex:311-313`, `arXiv:2511.14526v2`) — non-antipodality / strict-interior hypothesis**:
   - **Source statement note**: Example 3.2 states that if $A = \{u, v, w\}$ and $B = \{x, y, z\}$ are $0$-embracing simplices in the plane whose vertices lie on the unit circle in the clockwise order $u, x, y, v, w, z$, and the diameter passing through $w$ meets the circle strictly between $u$ and $x$, then the only symmetric exchange preserving the $0$-embracing property is $v \leftrightarrow y$ (yielding $A' = \{u, y, w\}$ and $B' = \{x, v, z\}$, from which only $y \leftrightarrow v$ is possible). Because being "$0$-embracing" only requires $0 \in \mathrm{conv}(A)$ and $0 \in \mathrm{conv}(B)$ (allowing $0$ on a boundary segment when $u = -v$ or $y = -z$), the literal hypotheses permit diameter chords $[u, v]$ or $[y, z]$.
   - **Compiling counterexample**: In [`SymmetricExchangeCounterexample.lean`](Papers/arxiv_2511_14526/SymmetricExchangeCounterexample.lean), the six rational unit-circle points
     $$u = (\tfrac{3}{5}, \tfrac{4}{5}), \quad x = (\tfrac{12}{13}, -\tfrac{5}{13}), \quad y = (\tfrac{5}{13}, -\tfrac{12}{13}), \quad v = (-\tfrac{3}{5}, -\tfrac{4}{5}) = -u, \quad w = (-1, 0), \quad z = (-\tfrac{5}{13}, \tfrac{12}{13}) = -y$$
     satisfy all literal conditions of Example 3.2 (`Papers.arxiv_2511_14526.erratum1_satisfies_literal_hypotheses`), including strict clockwise order, $-w = (1, 0)$ strictly between $u$ and $x$, affine independence, and $0 \in \mathrm{conv}(A) \cap \mathrm{conv}(B)$. Nevertheless, the symmetric exchange $w \leftrightarrow x$ preserves the $0$-embracing property (`Papers.arxiv_2511_14526.erratum1_step_wx`), and the explicit $3$-step sequence $(w \leftrightarrow x) \to (u \leftrightarrow z) \to (v \leftrightarrow y)$ transforms $(A, B)$ into $(B, A)$ (`Papers.arxiv_2511_14526.erratum1_three_step_seq`).
   - **Repaired formulation**: Adding the non-antipodality assumption $u \neq -v$ and $y \neq -z$ — which holds automatically whenever $0 \in \mathrm{int}(\mathrm{conv}(A)) \cap \mathrm{int}(\mathrm{conv}(B))$, proved in [`PlanarCircleConfig.lean`](Papers/arxiv_2511_14526/PlanarCircleConfig.lean) as `Papers.arxiv_2511_14526.IsExample32CircleConfig.ne_neg_of_mem_interior` — restores both the uniqueness of the $v \leftrightarrow y$ step (`Papers.arxiv_2511_14526.IsExample32CircleConfig.eq_mid_of_isEmbracingSymmExchangeStep` in [`SymmetricExchangeCounterexample.lean`](Papers/arxiv_2511_14526/SymmetricExchangeCounterexample.lean)) and the impossibility of reaching $(B, A)$ (`Papers.arxiv_2511_14526.IsExample32CircleConfig.not_exists_isEmbracingSymmExchangeSeq_of_interior`). Instantiating the repaired theorem on the rational Pythagorean configuration with $u = (\tfrac{5}{13}, \tfrac{12}{13}), x = (\tfrac{12}{13}, -\tfrac{5}{13}), y = (\tfrac{5}{13}, -\tfrac{12}{13}), v = (0, -1), w = (-1, 0), z = (-\tfrac{4}{5}, \tfrac{3}{5})$ still yields an unconditional refutation of the symmetric embracing strengthening (`Papers.arxiv_2511_14526.not_symmetricEmbracingStrengtheningOnAffine`, `Papers.arxiv_2511_14526.not_symmetricEmbracingStrengthening`).

2. **Section 1.1 (`simplex.tex:220`, `arXiv:2511.14526v2`) — symmetric-difference cardinality typo**:
   - **Source statement note**: In defining an $e$-embracing exchange sequence $A = T_0, T_1, \dots, T_q = B$ of bases, Section 1.1 writes $|T_i \triangle T_{i-1}| = 1$, whereas a single basis exchange swaps one element out and one distinct element in and therefore has $|T_i \triangle T_{i-1}| = 2$ (as written in Section 2, Theorem 2.2, `simplex.tex:274`).
   - **Compiling counterexample**: In [`SymmetricExchangeCounterexample.lean`](Papers/arxiv_2511_14526/SymmetricExchangeCounterexample.lean), `Papers.arxiv_2511_14526.symmDiff_ncard_ne_one_of_isBase` proves $(B_1 \triangle B_2).\mathrm{ncard} = 2 |B_1 \setminus B_2| \neq 1$ for any two bases $B_1, B_2$ of any matroid, and `Papers.arxiv_2511_14526.erratum2_no_symmDiff_ncard_eq_one_seq` exhibits a rank-$1$ realizable oriented matroid on $\mathrm{Fin}\, 3$ with distinct $2$-embracing bases $\{0\}$ and $\{1\}$ admitting no exchange sequence satisfying $|T_i \triangle T_{i-1}| = 1$.
   - **Formalization choice**: `Papers.arxiv_2511_14526.IsEmbracingExchangeSeq` (in [`EmbracingMatroid.lean`](Papers/arxiv_2511_14526/EmbracingMatroid.lean)) uses the standard single-exchange step `(symmDiff (T i.castSucc) (T i.succ)).ncard = 2`, consistent with Theorem 2.2.

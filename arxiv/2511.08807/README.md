# On the `dib`-Chromatic Number of a Digraph (`arXiv:2511.08807v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juan José Montellano-Ballesteros and Christian Rubio-Montiel,
*On the dib-chromatic number of a digraph* (`arXiv:2511.08807v1`), proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Digraph` carriers from
`Mathlib` and `PaperLib`.

Every compiled definition, proposition, lemma, claim, theorem, corollary, and figure construction in
`dib_chromatic_number20251111.tex` (and `Fig1.pdf`) is formalized
inside `namespace Papers.arxiv_2511_08807`, including concrete counterexamples and sharp repairs
for two minor local discrepancies in Lemma 1 and Theorem 10 Part 2; see
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the dib-chromatic number of a digraph*
- **Author(s)**: Juan José Montellano-Ballesteros, Christian Rubio-Montiel
- **Copyright**: Copyright © 2025 Juan José Montellano-Ballesteros, Christian Rubio-Montiel
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.08807 (`arXiv:2511.08807v1`); arXiv math.CO (2025-11-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2511_08807.lean`: public umbrella exporting all four modules below.
- `Papers/arxiv_2511_08807/Defs.lean`: Sections 1–2 definitions (`IsBPlusVertex`, `IsBMinusVertex`,
  `IsBVertex`, `IsBPair`, `IsBColoring`, `IsAcyclicBColoring`, `AcyclicBColorable`,
  `dibChromaticNumber`, `IsLastClassBIrreducible`, `IsBIrreducible`), Lemma 1 (including Claims
  2–3, symmetric repair, and `Fin 3` counterexample), Theorem 4 (`dc(D) ≤ dib(D)`), Section 3
  bipartite foundations, Proposition 5, Corollary 6, Lemma 7, and Lemma 8.
- `Papers/arxiv_2511_08807/BipartiteCharacterization.lean`: Theorem 9, Theorem 10 (Part 1, `Fin 8`
  strongly connected counterexample to literal Part 2, and sharp repair under digon-connectivity
  and symmetric weak connectivity), and the exact 17-vertex 3-component bipartite digraph of
  Figure 1 (`Fig1.pdf`).
- `Papers/arxiv_2511_08807/SimpleBipartiteMinDeg.lean`: bad paths (`IsAltSourcePath`, `IsBadPath`),
  Claims 12–17, Theorem 11, Corollary 18 (with a `Fin 8` 2-regular simple bipartite witness), and
  Corollary 19.
- `Papers/arxiv_2511_08807/SimpleBipartiteLowerBounds.lean`: Theorem 20, Corollary 21, Theorem 22
  (both parts), Theorem 23, Theorem 24, and concrete joint-satisfiability witnesses for all
  lower-bound theorems.

## Result Correspondence

| Paper Item (`dib_chromatic_number20251111.tex`) | Lean Declaration (`Papers.arxiv_2511_08807`) |
| --- | --- |
| Lemma 1 (L75–101) | `isBColoring_of_isBIrreducible`, `last_class_has_bPair_of_isLastClassBIrreducible`, `symPathFinThree_counterexample_lastClassBIrreducible` |
| Claims 2–3 (L84–99) | `forall_exists_missing_out_or_in`, `exists_dissolve_color_of_not_hasBPlus_or_not_hasBMinus` |
| Theorem 4 (L103–108) | `chromaticNumber_le_dibChromaticNumber`, `acyclicBColorable_dibChromaticNumber` |
| Proposition 5 (L133–138) | `two_le_dibChromaticNumber_of_two_le_minSemidegree` |
| Corollary 6 (L142–144) | `dibChromaticNumber_le_card_sub_indepNum_add_one` |
| Lemma 7 (L146–151) | `dibChromaticNumber_le_ncard_left_add_one` |
| Lemma 8 (L153–158) | `exists_all_colors_and_pred_colors_of_isBColoring` |
| Theorem 9 (L162–183) | `two_lt_dibChromaticNumber_iff_of_disconnected` |
| Theorem 10 Part 1 (L187–198) | `unionNonNeighborSet_cover_of_two_lt_dibChromaticNumber` |
| Theorem 10 Part 2 (L192–206) | `teo10Counterexample_disproves_literal_part2`, `not_literal_teo10_part2`, `two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_of_strict_preconnected`, `two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_of_isSymmetric` |
| Theorem 11 (L217–290) | `three_le_dibChromaticNumber_of_isOriented_bipartite` |
| Claims 12–17 (L228–286) | `not_exists_badPath_eight`, `not_exists_badPath_seven`, `not_exists_badPath_six`, `not_exists_badPath_five`, `isRegularOfDegree_two_of_dib_le_two`, `not_exists_badPath_four` |
| Corollary 18 (L293–296) | `dibChromaticNumber_eq_three_of_isOriented_bipartite_two_regular`, `exists_isOriented_bipartite_two_regular_dib_three` |
| Corollary 19 (L300–305) | `dibChromaticNumber_le_ncard_left_of_no_source_or_no_sink` |
| Theorem 20 (L310–327) | `ncard_left_le_dibChromaticNumber_of_equitable_partition_bound` |
| Corollary 21 (L330–334) | `ncard_left_le_dibChromaticNumber_of_log_degree_bound` |
| Theorem 22 (L337–354) | `ncard_left_le_dibChromaticNumber_of_two_mul_le_minPartDegree`, `ncard_left_le_dibChromaticNumber_of_orientation_sq_le_minPartDegree` |
| Theorem 23 (L363–369) | `twoStepBetweenCount_add_one_le_dibChromaticNumber` |
| Theorem 24 (L378–395) | `le_dibChromaticNumber_of_orientation_zarankiewicz` |
| Figure 1 (L405–410, `Fig1.pdf`) | `fig1Digraph`, `fig1Digraph_properties` |

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s and zero external axiom pillars. Section 4 (*Proposed problems*, Problems 1–2) poses
open research directions rather than proved theorems; the concrete 3-component bipartite digraph of
Figure 1 illustrating Problem 1 is formalized in `fig1Digraph_properties`.

## Formalization Notes

This document records two minor, locally repairable mathematical discrepancies identified in the
compiled source `dib_chromatic_number20251111.tex`
(`arXiv:2511.08807v1`) during formalization. Both admit concrete finite counterexamples and sharp
repairs formalized under standard Lean axioms, and all downstream results in the paper hold.

### 1. Definition of `b`-irreducibility and Lemma 1

- **Location**: `dib_chromatic_number20251111.tex:67` and `dib_chromatic_number20251111.tex:75-101`
  (`arXiv:2511.08807v1`).
- **Discrepancy**: Line 67 defines an acyclic `r`-coloring $\Gamma : V(D) \to [r]$ to be
  *$b$-irreducible* if there is no acyclic $(r-1)$-coloring $\Gamma'$ with
  $\Gamma^{-1}(i) \subseteq \Gamma'^{-1}(i)$ for each $i \in [r-1]$, which only forbids dissolving
  the last color class $\Gamma^{-1}(r)$. The proof of Lemma 1 (lines 77–101) shows that
  $\Gamma^{-1}(r)$ must contain a $b$-vertex or a $b$-pair, and concludes that $\Gamma$ is a
  $b$-coloring (i.e., *every* color class $i \in [r]$ contains a $b$-vertex or a $b$-pair). Under
  the literal last-class-only condition, the other color classes $1, \dots, r-1$ need not have
  $b$-vertices or $b$-pairs.
- **Counterexample**: On the 3-vertex symmetric path `symPathFinThree` ($0 \leftrightarrow 1
  \leftrightarrow 2$, no arc between $0$ and $2$), the acyclic 3-coloring $0 \mapsto 0, 2 \mapsto 1,
  1 \mapsto 2$ satisfies the literal last-class-only condition `IsLastClassBIrreducible` (vertex $1$
  forms a digon with both $0$ and $2$, so class $2$ cannot be dissolved into $\{0, 1\}$), yet is not
  a $b$-coloring because class $0$ ($\{0\}$) has no arc to class $1$ ($\{2\}$). Formalized in
  `Papers.arxiv_2511_08807.symPathFinThree_counterexample_lastClassBIrreducible`.
- **Sharp repair**: Defining `b`-irreducibility symmetrically across all color classes
  (`Papers.arxiv_2511_08807.IsBIrreducible`: no color class $k \in [r]$ can be dissolved into
  the remaining $r - 1$ colors while preserving every other class) makes Lemma 1 hold verbatim
  (`Papers.arxiv_2511_08807.isBColoring_of_isBIrreducible`), and the literal last-class-only
  condition yields the exact last-class conclusion
  (`Papers.arxiv_2511_08807.last_class_has_bPair_of_isLastClassBIrreducible`). Theorem 4
  ($\mathrm{dc}(D) \le \mathrm{dib}(D)$) follows directly from the repaired Lemma 1 because a
  minimum acyclic coloring is symmetrically `b`-irreducible.

### 2. Theorem 10, Part 2

- **Location**: `dib_chromatic_number20251111.tex:187-194` and
  `dib_chromatic_number20251111.tex:200-206` (`arXiv:2511.08807v1`).
- **Discrepancy**: Theorem 10 Part 2 states that if $D = (A, B)$ is a weakly connected bipartite
  digraph with $\delta_D \ge 2$ and $A \subseteq \bigcup_{v \in B} \overline{N}_\cap(v)$ or
  $B \subseteq \bigcup_{v \in A} \overline{N}_\cap(v)$, then $\mathrm{dib}(D) > 2$. In the proof
  (lines 204–206), the authors construct an acyclic $k$-coloring ($k \ge 3$) with at least $k - 1$
  color classes intersecting both $A$ and $B$, dissolve non-$b$-classes one by one while preserving
  at least $k - 2$ mixed classes, and conclude that this cannot terminate at $k = 2$ because a
  2-coloring with a mixed class is impossible. That final step holds when $D$ is connected by
  digons (as in symmetric bipartite graphs), where every acyclic 2-coloring must separate $A$ and
  $B$, but fails for general weakly (or even strongly) connected bipartite digraphs, where one-way
  arcs allow an acyclic 2-coloring to mix $A$ and $B$.
- **Counterexample**: Let `teo10Counterexample` on `Fin 8` consist of two disjoint symmetric copies
  of $K_{2,2}$ on $(\{0, 1\}, \{2, 3\})$ and $(\{4, 5\}, \{6, 7\})$ together with the two one-way
  arcs $0 \to 6$ and $4 \to 2$, with bipartition $A = \{0, 1, 4, 5\}$ and $B = \{2, 3, 6, 7\}$. This
  digraph is finite, loopless, bipartite, **strongly connected** (hence weakly connected), has
  $\delta_D = 2$, and satisfies both $A \subseteq \bigcup_{v \in B} \overline{N}_\cap(v)$ and
  $B \subseteq \bigcup_{v \in A} \overline{N}_\cap(v)$, yet $\mathrm{dib}(D) = 2$. Formalized in
  `Papers.arxiv_2511_08807.teo10Counterexample_disproves_literal_part2` and
  `Papers.arxiv_2511_08807.not_literal_teo10_part2`.
- **Sharp repair**: Assuming connectivity of the digon subgraph `D.toSimpleGraphStrict.Preconnected`
  (in particular, whenever $D$ is symmetric and weakly connected), every acyclic 2-coloring must be
  monochromatic on $A$ and on $B$, so the dissolution proof in lines 200–206 goes through and yields
  $\mathrm{dib}(D) > 2$. Formalized in
  `Papers.arxiv_2511_08807.two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_of_strict_preconnected`
  and
  `Papers.arxiv_2511_08807.two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_of_isSymmetric`.
  No downstream result in the paper depends on Theorem 10 Part 2.

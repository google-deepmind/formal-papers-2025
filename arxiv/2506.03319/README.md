# A Linear Kernel for Independent Set Reconfiguration in Planar Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Linear Kernel for Independent Set Reconfiguration in Planar Graphs* by
Nicolas Bousquet and Daniel W. Cranston (`arXiv:2506.03319v2`). The complete $K_{3,r}$-minor-free
linear kernel (`main_general_thm`), Corollary 10 (`general_complexity`), and the $40k$ planar
kernel (`main_planar_thm_40k`, via Thomassen's $5$-colorability theorem) are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), while the sharp $39k$
planar kernel (`main_planar_thm`, `main_planar_thm_dichotomy`) and the $4$-color planar bounds in
Lemmas 6 and 11 invoke the Four Color Theorem (`PaperLib.FourColor.IsWagnerPlanar.colorable_four`
via `IsTopologicallyPlanar.colorable_four` in `PaperLib`).

## Source & Attribution

- **Title**: *A Linear Kernel for Independent Set Reconfiguration in Planar Graphs*
- **Author(s)**: Nicolas Bousquet, Daniel W. Cranston
- **Copyright**: Copyright © 2026 Nicolas Bousquet, Daniel W. Cranston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03319 (`arXiv:2506.03319v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite graph $G$ and two independent sets $I_s, I_t$ of equal cardinality $k$, the
*Independent Set Reconfiguration under Token Jumping* problem ($\mathrm{ISR\text{-}TJ}$) asks
whether $I_s$ can be transformed into $I_t$ through a sequence of $k$-element independent sets,
moving a single token at each step. Bousquet and Cranston (`arXiv:2506.03319v2`) construct:

1. **General $K_{3,r}$-minor-free linear kernel (Section 1, Theorem 1; Section 2)**: for every
   $r \ge 1$, every $K_{3,r}$-minor-free graph admits an equivalent induced-subgraph kernel of size
   $O_r(k)$ obtained by bounding the projection classes $\mathcal{C}_1$, $\mathcal{C}_3$, and
   large $2$-classes in $\mathcal{C}_2$ relative to $X = I_s \cup I_t$.
2. **Planar $39k$ linear kernel (Section 1, Theorem 2; Section 3, Theorem 19)**: for every planar
   graph $G$, combining planar $2$-class separation via Jordan/Kuratowski obstructions, clean
   independent-set extraction in $\mathcal{C}_2$, unlocking reconfiguration for size-$\ge 7$
   $2$-classes and pairs of size-$\ge 5$ $2$-classes sharing a key vertex, and Reduction Rules 1--3
   yields an equivalent induced-subgraph kernel $G[S']$ with $|S'| \le 39 k$ (and $|S'| \le 40 k$
   using $5$-coloring alone under standard Lean axioms).

All declarations live in `namespace Papers.arxiv_2506_03319`, building on reusable textbook
infrastructure in `PaperLib`:

- `PaperLib.Combinatorics.SimpleGraph.TokenJumping`: token-jumping adjacency, reconfiguration
  graphs, list/walk witnesses, and induced-subgraph reachability (`TokenJumpReachableWithin`).
- `PaperLib.Combinatorics.GraphMinor.MaderDensity`: Mader's $K_t$-minor edge-density bound
  $|E(G)| \le 2^{t-2} |V(G)|$ and the elementary linear $K_{3,r}$-minor edge-density,
  $(4r + 1)$-degeneracy, and $(4r + 2)$-colorability bounds under standard Lean axioms.
- `PaperLib.Combinatorics.GraphMinor.NeighborhoodComplexity`: closed-ball neighborhood traces and
  radius-$1$ linear neighborhood complexity on minor-closed graph classes under standard Lean
  axioms.

## Module Structure & Source Correspondence

| Module | Source (`arXiv:2506.03319v2`) | Main Declarations |
|---|---|---|
| `Defs.lean` | §2.1, §3.2 | `keyVertices`, `projClass`, `classC1`, `classC2`, `classC3`, `twoClassKeys`, `geThreeClassKeys`, `IsUnlocked`, `CanUnlock`, `IsAnticomplete`, `IsInducedKernel` |
| `Greedy.lean` | §3.1, §3.3, §3.4 | `IsGreedy`, `IsWeaklyGreedyWith`, `IsThreeClean`, `IsTwoTwoClean`, `IsWeaklyClean`, `IsClean`, `IsImportantIn`, `IsImportantForIn` |
| `GeneralC1C3.lean` | §2.2 (Lemma 6, Lemma 7, Lemma 8, Corollary 10, Lemma 11) | `planar_complexity`, `general_complexity`, `card_classC1_add_classC3_le_of_not_isMinor_K3r`, `card_classC1_add_classC3_le_twelve_mul_of_planar`, `card_classC1_add_classC3_le_thirteen_mul_of_planar` |
| `GeneralConstruction.lean` | §2.3 (Construction 13, Proposition 14, Remark 15, Lemma 16) | `IsBigTwoClass`, `IsHelpful`, `tokenJumpReachableWithin_of_isHelpful`, `lem_minor2vertices`, `generalKernelSet`, `card_generalKernelSet_classC2_le` |
| `GeneralKernel.lean` | §1 (Theorem 1), §2.1 (Lemma 4), §2.3 (Lemma 12, Lemma 18) | `lem_unlock`, `key_lem`, `lem_boundC2`, `main_general_thm`, `main_general_thm_dichotomy`, `nonvacuity_main_general_thm` |
| `PlanarSeparation.lean` | §3.2 (Remark 20, Remark 21, Lemma 22, Lemma 23(a)) | `rem_CC'_a`, `rem_CC'_b`, `lem_deletion2perclass`, `lem_deletion2perclass_upd_a`, `lem_deletion2perclass_asym` |
| `PlanarClean.lean` | §3.3 (Lemma 24, Lemma 25, Lemma 27) | `lem_hardcase_threeClean`, `lem_hardcase_twoTwoClean`, `lem_atmost8`, `lem_atmost8_of_planar`, `goodTwoClassKeys`, `badTwoClassKeys`, `cor_condition` |
| `PlanarCondition.lean` | §3.3 (Lemma 26) | `lem_condition_strong`, `lem_condition` |
| `PlanarUnlockBase.lean` | §3.2, §3.5 (Lemma 30 base) | `tokenJumpReachableWithin_subset_twoClass_of_card_add_lt`, `tokenJumpReachableWithin_pair_twoClass_of_anticomplete`, `exists_minimal_unlock_sequence`, `unlock_seven_base` |
| `PlanarUnlockPair.lean` | §3.5 (Lemma 31 Phase 1 & $3$-clean) | `reach_clear_pair_five`, `align_pair_into_subsets`, `unlock_pair_five_activate_threeClean` |
| `PlanarUnlockTwoTwo.lean` | §3.5 (Lemma 31 $(2,2)$-clean) | `unlock_pair_five_activate_twoTwoClean` |
| `PlanarInducedLift.lean` | §3.4 (Lemma 28), §3.5 (Lemma 30, Lemma 31) | `lem_locked_classes2_base`, `lem_locked_classes3_base`, `lem_reduc_equiv_base`, `lem_locked_classes2`, `lem_reduc_equiv_moreover_repaired`, `lem_locked_classes3_moreover_repaired` |
| `PlanarKernel.lean` | §1 (Theorem 2), §3.1 (Theorem 19), §3.4 (Claim 29) | `isInducedKernel_planarReducedSet`, `card_planarReducedSet_inter_classC2_le`, `main_planar_thm`, `main_planar_thm_dichotomy`, `main_planar_thm_40k`, `nonvacuity_main_planar_thm` |
| `Errata.lean` | §3.2 (Lemma 23(b)), §3.4 (Lemma 28), §3.5 (Lemma 31) | `erratum_lem_deletion2perclass_upd_b`, `lem_deletion2perclass_upd_b_of_twoClass`, `erratum_lem_reduc_equiv_and_locked_classes3_moreover` |

## Formalization Notes

During formalization of `linear-kernel-planar-SIDMA-revised2.tex` (`arXiv:2506.03319v2`), two
localized statement discrepancies in intermediate lemmas were identified, formally refuted under
standard Lean axioms in `Papers/arxiv_2506_03319/Errata.lean`, and sharply repaired without
affecting any main theorem (`main_planar_thm`, `main_planar_thm_40k`, or `main_general_thm*`),
alongside two deliberate external-dependency choices documented below:

1. **Lemma 23(b) (`linear-kernel-planar-SIDMA-revised2.tex:808--816`, `arXiv:2506.03319v2`)**:
   Clause (b) quantifies over an arbitrary connected vertex subset $C$ disjoint from
   $C_1 \cup C_2 \cup X$ without constraining how vertices of $C$ attach to $C_1 \cup C_2$. When an
   unconstrained connected set $C$ attaches to a vertex of $C_1$, planarity allows an arbitrary fan
   from $C_1$ to all of $C$: `Papers.arxiv_2506_03319.erratum_lem_deletion2perclass_upd_b`
   constructs a $10$-vertex planar fan ($k = 2$, $|C| = 5$) in which no subset $C' \subseteq C$ of
   size $|C'| \ge |C| - 4 = 1$ is anticomplete to $C_1$. Two sharp repairs are proved:
   - `Papers.arxiv_2506_03319.lem_deletion2perclass_upd_b_of_twoClass` (`Errata.lean`): when $C$
     is a third $2$-class $\mathcal{C}_{Y_3}$ ($Y_3 \notin \{Y_1, Y_2\}$), deleting at most four
     vertices from $\mathcal{C}_{Y_3}$ yields $C' \subseteq \mathcal{C}_{Y_3}$ such that $C', C_1,
     C_2$ are pairwise anticomplete.
   - `Papers.arxiv_2506_03319.lem_deletion2perclass_asym` (`PlanarSeparation.lean`): for the
     overlapping $(2,2)$-clean subcase (Case 1) of Lemma 31 (`L1648--1660`), separating
     $\mathcal{C}_A$ from $\mathcal{C} \cup \mathcal{C}' \cup \{j_1\}$ and $\mathcal{C}_B$ from
     $\mathcal{C} \cup \{j_2\}$ (which share $i_1 \in \mathcal{C}$) holds under all standing
     hypotheses and suffices for all downstream proofs.
2. **"Moreover" clauses of Lemma 28 (`linear-kernel-planar-SIDMA-revised2.tex:1070--1077`,
   `arXiv:2506.03319v2`) and Lemma 31 (`linear-kernel-planar-SIDMA-revised2.tex:1436--1445`,
   `arXiv:2506.03319v2`)**: Whereas the literal "moreover" clause of Lemma 30 (`L1219--1225`) holds
   under all standing hypotheses (`Papers.arxiv_2506_03319.lem_locked_classes2`, since both key
   vertices of any $2$-class of size at least $7$ are important in $G$), a $2$-class
   $\mathcal{C}_{Y_D}$ of size $5$ or $6$ may have one important key vertex $x$ and one
   non-important key vertex $y$. If $G'$ deletes vertices from $\mathcal{C}_{Y_D} \setminus I$ down
   to size $< 5$ while preserving the importance of $x$ via two *other* $I_s$-locked $2$-classes,
   an unlocking move freeing $x$ via $\mathcal{C}_{Y_D}$ need not survive in $G'$.
   `Papers.arxiv_2506_03319.erratum_lem_reduc_equiv_and_locked_classes3_moreover` exhibits an
   explicit $24$-vertex planar counterexample ($k = 3$) under standard Lean axioms. Notice that
   Reduction Rule 1 (`L1131--1134`) in Section 3.4 *already* restricts reducing a $2$-class below
   size $5$ to classes where **both** key vertices are important (`hrule1`); adding this exact
   Reduction Rule 1 invariant yields the sharp repairs
   `Papers.arxiv_2506_03319.lem_reduc_equiv_moreover_repaired` and
   `Papers.arxiv_2506_03319.lem_locked_classes3_moreover_repaired` (`PlanarInducedLift.lean`),
   which in turn prove Claim 29 (`isInducedKernel_planarReducedSet`) and Theorem 2 / Theorem 19
   (`main_planar_thm`, `main_planar_thm_40k`) in full generality.
3. **Four Color Theorem dependency and unconditional $40k$ planar variant (Lemma 6, Lemma 11,
   Theorem 2 / Theorem 19)**: The sharp $4$-color planar results
   (`tokenJumpReachable_of_card_classC1_ge_four_mul_of_planar`,
   `card_classC1_add_classC3_le_twelve_mul_of_planar`, `main_planar_thm`, and
   `main_planar_thm_dichotomy`) invoke the Four Color Theorem directly via
   `IsTopologicallyPlanar.colorable_four` from
   `PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring` (backed by the `PaperLib`
   megatheorem `PaperLib.FourColor.IsWagnerPlanar.colorable_four`). In addition, the formalization
   retains unconditional $5$-color planar variants
   (`tokenJumpReachable_of_card_classC1_ge_five_mul_of_planar`,
   `card_classC1_add_classC3_le_thirteen_mul_of_planar`, and `main_planar_thm_40k`) proved strictly
   under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via Thomassen's
   $5$-colorability theorem (`IsTopologicallyPlanar.colorable_five`).
4. **Constant weakening in Lemma 6 ($K_{3,r}$-minor-free case) and omission of cited external
   Lemmas 5 and 9**: The first sentence of Lemma 6 (`tokenJumpReachable_of_card_classC1_ge_mul_of_colorable`)
   is formalized verbatim. For the second sentence, the formalization bypasses the cited external
   Kostochka--Prince theorem (Lemma 5, `L371--376`, requiring $r \ge 6300$ and yielding
   $\chi(G) \le r + 3$) and instead applies Mader's edge-density bound from `PaperLib`
   (`PaperLib.Combinatorics.GraphMinor.MaderDensity`), which proves $(4r + 2)$-colorability for
   all $r \ge 1$ under standard Lean axioms. Accordingly,
   `tokenJumpReachable_of_card_classC1_ge_of_not_isMinor_K3r` weakens the manuscript's $k(r + 3)$
   threshold (for $r \ge 6300$) to $(4r + 2)k$ (valid for all $r \ge 1$). Likewise, the cited
   external distance-$s$ neighborhood-complexity theorem (Lemma 9) is omitted because only its
   $s = 1$ specialization (Corollary 10, `general_complexity`) is used in the paper, and
   `general_complexity` is proved directly under standard Lean axioms from Mader density. Neither
   choice affects Theorem 1 (`main_general_thm`), which establishes an $O_r(k)$ kernel for all
   $r \ge 1$.

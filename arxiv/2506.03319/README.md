# A Linear Kernel for Independent Set Reconfiguration in Planar Graphs

Lean 4 formalization of *A Linear Kernel for Independent Set Reconfiguration in Planar Graphs* by
Nicolas Bousquet and Daniel W. Cranston (`arXiv:2506.03319v2`), verified strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The complete $K_{3,r}$-minor-free linear
kernel (`main_general_thm`) and the $40k$ planar kernel (`main_planar_thm_40k`, via Thomassen's
$5$-colorability theorem) are proved unconditionally, while the sharp $39k$ planar kernel
(`main_planar_thm`) takes an explicit $4$-colorability hypothesis `G.Colorable 4` reflecting the
Four Color Theorem.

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

1. **General $K_{3,r}$-minor-free linear kernel (Section 2, Theorem `main-thm`)**: for every
   $r \ge 1$, every $K_{3,r}$-minor-free graph admits an equivalent induced-subgraph kernel of size
   $O_r(k)$ obtained by bounding the projection classes $\mathcal{C}_1$, $\mathcal{C}_3$, and
   large $2$-classes in $\mathcal{C}_2$ relative to $X = I_s \cup I_t$.
2. **Planar $39k$ linear kernel (Section 3, Theorem `mainplanarthm`)**: for every planar graph $G$,
   combining planar $2$-class separation via Jordan/Kuratowski obstructions, clean independent-set
   extraction in $\mathcal{C}_2$, unlocking reconfiguration for size-$\ge 7$ $2$-classes and pairs
   of size-$\ge 5$ $2$-classes sharing a key vertex, and Reduction Rules 1--3 yields an equivalent
   induced-subgraph kernel $G[S']$ with $|S'| \le 39 k$ (and $|S'| \le 40 k$ using $5$-coloring
   alone under standard Lean axioms).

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
| `GeneralC1C3.lean` | §2.2 (`clm:C1`, `clm:C3`, `planar-complexity`, `general-complexity`) | `planar_complexity`, `general_complexity`, `card_classC1_add_classC3_le_of_not_isMinor_K3r`, `card_classC1_add_classC3_le_twelve_mul_of_planar`, `card_classC1_add_classC3_le_thirteen_mul_of_planar` |
| `GeneralConstruction.lean` | §2.3 (`G'const`, Prop `L501`, `rem:allgraal`, `lem:minor2vertices`) | `IsBigTwoClass`, `IsHelpful`, `tokenJumpReachableWithin_of_isHelpful`, `lem_minor2vertices`, `generalKernelSet`, `card_generalKernelSet_classC2_le` |
| `GeneralKernel.lean` | §2.3 (`lem:unlock`, `key-lem`, `lem:boundC2`), §1 (`main-thm`) | `lem_unlock`, `key_lem`, `lem_boundC2`, `main_general_thm`, `main_general_thm_dichotomy`, `nonvacuity_main_general_thm` |
| `PlanarSeparation.lean` | §3.2 (`rem:CC'`, `lem:deletion2perclass`, `lem:deletion2perclass_upd`(a)) | `rem_CC'_a`, `rem_CC'_b`, `lem_deletion2perclass`, `lem_deletion2perclass_upd_a`, `lem_deletion2perclass_asym` |
| `PlanarClean.lean` | §3.3 (`lem:hardcase`, `lem:atmost8`, `cor:condition`) | `lem_hardcase_threeClean`, `lem_hardcase_twoTwoClean`, `lem_atmost8`, `lem_atmost8_of_planar`, `goodTwoClassKeys`, `badTwoClassKeys`, `cor_condition` |
| `PlanarCondition.lean` | §3.3 (`lem:condition`) | `lem_condition_strong`, `lem_condition` |
| `PlanarUnlockBase.lean` | §3.2, §3.5 (`lem:locked_classes2` base) | `tokenJumpReachableWithin_subset_twoClass_of_card_add_lt`, `tokenJumpReachableWithin_pair_twoClass_of_anticomplete`, `exists_minimal_unlock_sequence`, `unlock_seven_base` |
| `PlanarUnlockPair.lean` | §3.5 (`lem:locked_classes3` Phase 1 & $3$-clean) | `reach_clear_pair_five`, `align_pair_into_subsets`, `unlock_pair_five_activate_threeClean` |
| `PlanarUnlockTwoTwo.lean` | §3.5 (`lem:locked_classes3` $(2,2)$-clean) | `unlock_pair_five_activate_twoTwoClean` |
| `PlanarInducedLift.lean` | §3.4 (`lem:reduc-equiv`), §3.5 (`lem:locked_classes2`, `lem:locked_classes3`) | `lem_locked_classes2_base`, `lem_locked_classes3_base`, `lem_reduc_equiv_base`, `lem_locked_classes2`, `lem_reduc_equiv_moreover_repaired`, `lem_locked_classes3_moreover_repaired` |
| `PlanarKernel.lean` | §1, §3.4 (`mainplanarthm`, Claim `L1143`) | `isInducedKernel_planarReducedSet`, `card_planarReducedSet_inter_classC2_le`, `main_planar_thm`, `main_planar_thm_dichotomy`, `main_planar_thm_40k`, `nonvacuity_main_planar_thm` |
| `Errata.lean` | §3.2 (`L808`), §3.4 (`L1070`), §3.5 (`L1436`) | `erratum_lem_deletion2perclass_upd_b`, `lem_deletion2perclass_upd_b_of_twoClass`, `erratum_lem_reduc_equiv_and_locked_classes3_moreover` |

## Formalization Notes

During formalization of `linear-kernel-planar-SIDMA-revised2.tex` (`arXiv:2506.03319v2`), two
localized statement discrepancies in intermediate lemmas were identified, formally refuted under
standard Lean axioms in `Papers/arxiv_2506_03319/Errata.lean`, and sharply repaired without
affecting any main theorem (`main_planar_thm`, `main_planar_thm_40k`, or `main_general_thm*`):

1. **Lemma `lem:deletion2perclass_upd`(b) (`linear-kernel-planar-SIDMA-revised2.tex:808--816`,
   `arXiv:2506.03319v2`)**: Clause (b) quantifies over an arbitrary connected vertex subset $C$
   disjoint from $C_1 \cup C_2 \cup X$ without constraining how vertices of $C$ attach to $C_1 \cup
   C_2$. When an unconstrained connected set $C$ attaches to a vertex of $C_1$, planarity allows an
   arbitrary fan from $C_1$ to all of $C$: `Papers.arxiv_2506_03319.erratum_lem_deletion2perclass_upd_b`
   constructs a $10$-vertex planar fan ($k = 2$, $|C| = 5$) in which no subset $C' \subseteq C$ of
   size $|C'| \ge |C| - 4 = 1$ is anticomplete to $C_1$. Two sharp repairs are proved:
   - `Papers.arxiv_2506_03319.lem_deletion2perclass_upd_b_of_twoClass` (`Errata.lean`): when $C$
     is a third $2$-class $\mathcal{C}_{Y_3}$ ($Y_3 \notin \{Y_1, Y_2\}$), deleting at most four
     vertices from $\mathcal{C}_{Y_3}$ yields $C' \subseteq \mathcal{C}_{Y_3}$ such that $C', C_1,
     C_2$ are pairwise anticomplete.
   - `Papers.arxiv_2506_03319.lem_deletion2perclass_asym` (`PlanarSeparation.lean`): for the
     overlapping $(2,2)$-clean subcase of Lemma `lem:locked_classes3` (`L1579--1585`), separating
     $\mathcal{C}_A$ from $\mathcal{C} \cup \mathcal{C}' \cup \{j_1\}$ and $\mathcal{C}_B$ from
     $\mathcal{C} \cup \{j_2\}$ (which share $i_1 \in \mathcal{C}$) holds under all standing
     hypotheses and suffices for all downstream proofs.
2. **"Moreover" clauses of Lemma `lem:reduc-equiv` (`linear-kernel-planar-SIDMA-revised2.tex:1070--1077`,
   `arXiv:2506.03319v2`) and Lemma `lem:locked_classes3` (`linear-kernel-planar-SIDMA-revised2.tex:1436--1445`,
   `arXiv:2506.03319v2`)**: Whereas the literal "moreover" clause of Lemma `lem:locked_classes2`
   (`L1219--1225`) holds under all standing hypotheses (`Papers.arxiv_2506_03319.lem_locked_classes2`,
   since both key vertices of any $2$-class of size at least $7$ are important in $G$), a $2$-class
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
   which in turn prove Claim `L1143` (`isInducedKernel_planarReducedSet`) and Theorem
   `mainplanarthm` (`main_planar_thm`, `main_planar_thm_40k`) in full generality.
3. **Explicit Four Color Theorem hypothesis**: To ensure every module depends strictly on standard
   Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without relying on custom axioms, the
   sharp $4$-color planar specializations (`tokenJumpReachable_of_card_classC1_ge_four_mul_of_planar`,
   `card_classC1_add_classC3_le_twelve_mul_of_planar`, `main_planar_thm`, and
   `main_planar_thm_dichotomy`) take an explicit `h4col : G.Colorable 4` hypothesis, alongside the
   unconditional $5$-color planar theorems (`tokenJumpReachable_of_card_classC1_ge_five_mul_of_planar`,
   `card_classC1_add_classC3_le_thirteen_mul_of_planar`, `main_planar_thm_40k`) proved directly
   from `G.IsTopologicallyPlanar`.

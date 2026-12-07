# Labeled histories and maximally probable labeled topologies with multifurcation (`arXiv:2511.16799v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emily H. Dickey and Noah A. Rosenberg,
*Labeled histories and maximally probable labeled topologies with multifurcation*
(`arXiv:2511.16799v1`, compiled from `mainForArxiv.tex`).

## Scope & Verification Summary

- **Complete coverage**: Every compiled definition, proposition, lemma, theorem, figure example,
  recurrence specialization, and numerical table check in `mainForArxiv.tex` (Sections 2–4,
  Propositions 1, 2, 8, 10, 11, Definitions 3 and 5, Lemmas 4, 6, and 12, Theorems 7, 9, and 13,
  Conjecture 14 implication and Discussion corollary, Figures 1–4, Tables 1 and 2 in full, and
  concrete evaluations from Table 3) is formally proved in `namespace Papers.arxiv_2511_16799`.
- **Axioms**: Every declaration in `Papers.arxiv_2511_16799` and its companion reusable module
  `PaperLib.Combinatorics.PhylogeneticTree.LabeledHistory` relies solely on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Open Conjecture 14 is
  encoded as named `Prop` definitions
  (`PhylogeneticTree.SimultaneousBifurcatingMaxTotalConjecture` and
  `PhylogeneticTree.SimultaneousBifurcatingMaxEventConjecture`) passed as explicit hypotheses where
  assumed.
- **Verified source discrepancies**: Theorems 9 and 13
  both fail at the single boundary case $(n = 3, r \ge 3)$, where the 3-leaf corolla
  `TauCeti.ReducedPlanarTree.corolla 1` ties `PhylogeneticTree.hammersleyTree 3` with count `1`.
  Both theorems are formally proved in their sharp form ($r = 2 \lor n \ne 3$) alongside explicit
  counterexamples for all $r \ge 3$ and universal existence of a strictly bifurcating maximizer for
  all $r \ge 2, n \ge 1$. See [Formalization Notes](#formalization-notes) for full details.
- **Note on source numbering**: The LaTeX `\newtheorem` environments in `mainForArxiv.tex` share a
  single counter yielding sequential numbers 1–14 (Propositions 1, 2; Definition 3; Lemma 4;
  Definition 5; Lemma 6; Theorem 7; Proposition 8; Theorem 9; Propositions 10, 11; Lemma 12;
  Theorem 13; Conjecture 14), even though some `%`-comments in Section 3.2 of `mainForArxiv.tex`
  are off by one. Table references below cite compiled theorem numbers and exact `\label{...}` keys.

## Canonical Shared Infrastructure

- `TauCeti.Combinatorics.Tree.ReducedPlanar`: `TauCeti.ReducedPlanarTree` (rooted planar trees
  with every internal node having $\ge 2$ children).
- `PaperLib.Combinatorics.LabeledTree.RootedCanonLabel`: `SimpleGraph.CanonTree` (canonical
  unlabeled rooted tree shapes).
- `PaperLib.Combinatorics.PhylogeneticTree.LabeledHistory`: reusable phylogenetic tree API
  (`PhylogeneticTree.toCanonTree`, `InternalNode`, `IsAncestor`, `LabeledHistory`,
  `TiePermittingHistory`, `numLabeledHistories`, `eventHistoriesCount`,
  `numTiePermittingHistories`, `IsStrictlyRFurcating`, `IsStrictlyBifurcating`,
  `hammersleySplit`, `hammersleyTree`, `SimultaneousBifurcatingMaxTotalConjecture`,
  `SimultaneousBifurcatingMaxEventConjecture`).

## Module Map

| Module | Role |
|---|---|
| `Papers/arxiv_2511_16799.lean` | Umbrella re-exporting all modules of the formalization |
| `Papers/arxiv_2511_16799/Basic.lean` | Section 2 definitions: `IsAtMostRFurcating`, `IsCherryTree`, `IsBroomstickTree`, `IsBifurcatable`, `paddedSubtree`, Figure 1 (`fig1A_spec`, `fig1B_spec`, `fig1C_spec`) |
| `Papers/arxiv_2511_16799/LabeledTree.lean` | Canonical leaf-labeled trees `LabeledTree α` and `LeafLabeledTopology n` |
| `Papers/arxiv_2511_16799/LabeledTopology.lean` | `AtMostRFurcatingTopology r n`, `totalNonSimHistories` ($A_r(n)$), `totalSimHistories` ($S_r(n)$), diagonal stabilization ($r \ge n$) |
| `Papers/arxiv_2511_16799/HammersleyArithmetic.lean` | Hammersley--Grimmett split bounds (`hammersleySplit`), `hgMinProd`, `hgHistoryCount`, and arithmetic monotonicity for Proposition 8 |
| `Papers/arxiv_2511_16799/PendantPruning.lean` | Definition 3 (`IsPendantPrunedAt`, `pendantPruneAll`) and Lemma 4 (`exists_pendantPruned_bifurcating_of_isBifurcatable`) |
| `Papers/arxiv_2511_16799/Bifurcatization.lean` | Definition 5 (`IsStrictBifurcatizationStep`), termination to bifurcatable trees, and Figure 2 (`fig2_spec`) |
| `Papers/arxiv_2511_16799/SpecificNonSim.lean` | Section 3.1.2: eq. (1) (`numLabeledHistories_eq_multinomial_paddedSubtree`), Proposition 2 (`numLabeledHistories_eq_factorial_div`), eq. (2) (`numLabeledHistories_eq_div_of_isStrictlyRFurcating`) |
| `Papers/arxiv_2511_16799/SpecificSim.lean` | Section 3.2.2: Proposition 11 (`numTiePermittingHistories_eq_sum_Icc`, `eventHistoriesCount_eq_sum_composition`) and Table 3 concrete checks |
| `Papers/arxiv_2511_16799/TotalNonSimContraction.lean` | Broomstick grafting and rank-zero minimal-node contraction equivalence for Section 3.1.1 |
| `Papers/arxiv_2511_16799/TotalNonSim.lean` | Section 3.1.1: Proposition 1 (`totalNonSimHistories_eq_sum_Icc`, `totalNonSimHistories_prop_one`), $r = 2$ closed forms, and all 50 entries of Table 1 (`totalNonSimHistories_table1_r2`--`r6`) |
| `Papers/arxiv_2511_16799/TotalSimBlocks.lean` | Event-profile tuples, multinomial weights, falling-choose equivalence, and pairwise-disjoint block counting for Section 3.2.1 |
| `Papers/arxiv_2511_16799/TotalSimContraction.lean` | Native labeled-tree poset, simultaneous first-event block contraction/grafting, and history equivalence for Section 3.2.1 |
| `Papers/arxiv_2511_16799/TotalSim.lean` | Section 3.2.1: Proposition 10 (`totalSimHistories_rec`, `totalSimHistories_prop_ten`, `totalSimHistories_rec_explicit`), $r = 2$ specialization, and all 50 entries of Table 2 (`totalSimHistories_table2_r2`--`r6`) |
| `Papers/arxiv_2511_16799/NonSimultaneousMax.lean` | Section 3.1.3: Lemma 6 (with Figure 3 `fig3_spec`), Theorem 7 (Hammersley--Grimmett), Proposition 8, Theorem 9 (sharp repair + $(n = 3, r \ge 3)$ counterexamples) |
| `Papers/arxiv_2511_16799/SimultaneousMax.lean` | Section 3.2.3 & Discussion: Lemma 12, Theorem 13 (sharp repair + $(n = 3, r \ge 3)$ counterexamples), Conjecture 14 implication & Discussion corollary, Figure 4 (`fig4_spec`), and $(2^k - 3, k)$ non-uniqueness family (`nonUniqueFamily_spec`) |

## Paper-to-Lean Correspondence

| Paper Result (`mainForArxiv.tex`) | Primary Lean Declaration(s) |
|---|---|
| Section 2 definitions & Figure 1 (`\label{fig:bifurcatable}`, L70–106) | `IsAtMostRFurcating`, `IsBifurcatable`, `LeafLabeledTopology`, `AtMostRFurcatingTopology`, `fig1A_spec`, `fig1B_spec`, `fig1C_spec` |
| Proposition 1 (`\label{eq: num_at_most_r}`, L125–130) & $r = 2$ (L132) | `totalNonSimHistories_one`, `totalNonSimHistories_eq_sum_Icc`, `totalNonSimHistories_prop_one`, `totalNonSimHistories_two_recurrence`, `two_pow_mul_totalNonSimHistories_two` |
| Table 1 (`\label{tab:r_nonsim}`, L135–155) | `totalNonSimHistories_table1_r2` through `totalNonSimHistories_table1_r6`, `totalNonSimHistories_eq_diag` |
| Equation (1) (`\label{eq: LH_at_most_r}`, L164–166) | `numLabeledHistories_node`, `numLabeledHistories_eq_multinomial_paddedSubtree` |
| Proposition 2 (`\label{prop:non-sim_specific}`, L171–178) & eq. (2) (`\label{eq:semple}`, L181–184) | `numLabeledHistories_eq_factorial_div`, `numLabeledHistories_eq_div_of_isStrictlyRFurcating` |
| Definition 3 (`\label{defi:pendant-pruning}`, L194–201) & Lemma 4 (`\label{thm: bi_equal}`, L208–210) | `IsPendantPrunedAt`, `pendantPruneAll`, `exists_pendantPruned_bifurcating_of_isBifurcatable` |
| Definition 5 (`\label{defi:bifurcatization}`, L214–219) & Figure 2 (`\label{fig:transformation}`, L223–228) | `IsStrictBifurcatizationStep`, `exists_bifurcatable_transGen`, `fig2_spec` |
| Lemma 6 (`\label{thm:transform_more_LH}`, L234–246) & Figure 3 (`\label{fig:Transformation_LH_matching}`, L249–254) | `numLabeledHistories_lt_of_isStrictBifurcatizationStep`, `fig3_spec` |
| Theorem 7 (`\label{thm: hammersley}`, L261–267) | `numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating`, `leafLabeledTopology_numLabeledHistories_le_hammersleyTree` |
| Proposition 8 (`\label{prop:monotonic}`, L274–308) | `numLabeledHistories_hammersleyTree_lt_succ`, `strictMonoOn_numLabeledHistories_hammersleyTree` |
| Theorem 9 (`\label{thm:bi_max_prob}`, L311–326) | `numLabeledHistories_le_hammersleyTree_of_isAtMostRFurcating`, `numLabeledHistories_eq_hammersleyTree_iff_of_isAtMostRFurcating`, `corolla_three_erratum_counterexample` |
| Proposition 10 (`\label{eq:arb_at_most_r_sim}`, L346–353) & $r = 2$ (L380) | `totalSimHistories_one`, `totalSimHistories_rec`, `totalSimHistories_rec_explicit`, `totalSimHistories_two_rec` |
| Table 2 (`\label{tab:r_sim}`, L356–376) | `totalSimHistories_table2_r2` through `totalSimHistories_table2_r6`, `totalSimHistories_eq_diag` |
| Proposition 11 (`\label{eq:sim_for_at_most_r}`, L399–415) | `numTiePermittingHistories_eq_sum_Icc`, `optEventHistoriesCount_leaf_or_none`, `eventHistoriesCount_corolla_padded`, `eventHistoriesCount_eq_sum_composition` |
| Lemma 12 (`\label{thm:sim_transformation}`, L425–430) | `eventHistoriesCount_lt_of_isStrictBifurcatizationStep`, `numTiePermittingHistories_lt_of_isStrictBifurcatizationStep` |
| Theorem 13 (`\label{thm:sim_max_bi}`, L433–439) | `exists_strictlyBifurcating_sim_maximizer`, `isStrictlyBifurcating_of_sim_maximizer`, `corolla_three_sim_erratum_counterexample` |
| Conjecture 14 (`\label{conj:max_bi_sim}`, L445–455) & Discussion (L481) | `SimultaneousBifurcatingMaxTotalConjecture`, `SimultaneousBifurcatingMaxEventConjecture`, `simultaneousBifurcatingMaxEventConjecture_imp_total`, `numTiePermittingHistories_le_hammersleyTree_of_conjecture` |
| Figure 4 (`\label{fig:non_unique_bi}`, L457–465) & $(2^k - 3, k)$ family | `fig4_spec`, `nonUniqueFamily_spec` |

## Source & Attribution

- **Title**: *Labeled histories and maximally probable labeled topologies with multifurcation*
- **Author(s)**: Emily H. Dickey, Noah A. Rosenberg
- **Copyright**: Copyright © 2025 Emily H. Dickey, Noah A. Rosenberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.16799 (`arXiv:2511.16799v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records verified mathematical discrepancies in the compiled source preprint
Emily H. Dickey and Noah A. Rosenberg, *Labeled histories and maximally probable labeled topologies
with multifurcation* (`arXiv:2511.16799v1`, `mainForArxiv.tex`).
Both discrepancies occur at the single boundary case $(n = 3, r \ge 3)$ and admit sharp repairs;
all counterexamples and sharp repairs are formally proved under standard Lean axioms.

---

### 1. Theorem 9 (`\label{thm:bi_max_prob}`, `mainForArxiv.tex:311–326`)

- **Compiled statement**: For all $r \ge 2$ and $n \ge 1$, the maximally probable
  at-most-$r$-furcating unlabeled tree topology with $n$ leaves is unique, and equals the unique
  maximally probable strictly bifurcating unlabeled tree topology $U_n^*$ on $n$ leaves.
- **Discrepancy at $(n = 3, r \ge 3)$**: For $n = 3$ and any $r \ge 3$, the 3-leaf star (corolla)
  $C_3$ (`TauCeti.ReducedPlanarTree.corolla 1`) is an at-most-$r$-furcating tree with $3$ leaves
  and $1$ internal node, so it has $N(C_3) = 1$ labeled history. The unique strictly bifurcating
  3-leaf topology $U_3^*$ (`PhylogeneticTree.hammersleyTree 3`) has $2$ internal nodes in a chain
  and also has $N(U_3^*) = 1$ labeled history. Hence $C_3$ attains the maximum labeled-history
  count without being strictly bifurcating or isomorphic to $U_3^*$, so uniqueness fails at
  $(n = 3, r \ge 3)$.
- **Source of the gap in the proof**: In case (ii) (`mainForArxiv.tex:321`), pendant-pruning the
  bifurcatable non-bifurcating tree $C_3$ produces the 2-leaf cherry $T^*$ with $n^* = 2$ leaves.
  The proof invokes Proposition 8 (`\label{prop:monotonic}`, `mainForArxiv.tex:274–277`) to claim
  $N(U_{n^*}^*) < N(U_n^*)$, but Proposition 8 establishes strict monotonicity only for $n^* \ge 3$
  (indeed $N(U_2^*) = 1 = N(U_3^*)$). For all $n \ge 4$, any bifurcatable non-bifurcating $n$-leaf
  tree either has $n^* \ge 3$ (so $N(U_{n^*}^*) < N(U_n^*)$ by Proposition 8) or $n^* = 2$
  (so $N(T^*) = 1 < 2 = N(U_4^*) \le N(U_n^*)$).
- **Formalized counterexamples and sharp repair** (`Papers/arxiv_2511_16799/NonSimultaneousMax.lean`):
  - Counterexamples: `Papers.arxiv_2511_16799.corolla_three_erratum_counterexample` and
    `Papers.arxiv_2511_16799.corolla_three_atMostRTopology_erratum`.
  - Universal optimality (all $r \ge 2, n \ge 1$):
    `Papers.arxiv_2511_16799.numLabeledHistories_le_hammersleyTree_of_isAtMostRFurcating` and
    `Papers.arxiv_2511_16799.atMostRFurcatingTopology_numLabeledHistories_le_hammersleyTree`.
  - Sharp uniqueness repair (exact condition $r = 2 \lor n \ne 3$):
    `Papers.arxiv_2511_16799.numLabeledHistories_eq_hammersleyTree_iff_of_isAtMostRFurcating` and
    `Papers.arxiv_2511_16799.atMostRFurcatingTopology_numLabeledHistories_eq_iff`.

---

### 2. Theorem 13 (`\label{thm:sim_max_bi}`, `mainForArxiv.tex:433–436`)

- **Compiled statement**: For all $r \ge 2$ and $n \ge 1$, every at-most-$r$-furcating tree shape
  maximizing the number of tie-permitting labeled histories among at-most-$r$-furcating tree shapes
  with $n$ leaves is strictly bifurcating.
- **Discrepancy at $(n = 3, r \ge 3)$**: For $n = 3$, every tree on $3$ leaves has either $1$
  internal node (the 3-leaf corolla $C_3$) or $2$ internal nodes in an ancestor-descendant chain
  (the strictly bifurcating tree $U_3^*$), so no two internal nodes can coalesce simultaneously and
  every 3-leaf tree has exactly $1$ tie-permitting labeled history. Thus for any $r \ge 3$, the
  non-bifurcating corolla $C_3$ maximizes the number of tie-permitting labeled histories alongside
  $U_3^*$. As in Theorem 9, the proof's reduction via pendant-pruning breaks at $n = 3$ because the
  maximum tie-permitting count is strictly increasing for $n \ge 3$ ($1 < 3 < \cdots$) but tied at
  $n = 2$ and $n = 3$ ($1 = 1$).
- **Formalized counterexamples and sharp repair** (`Papers/arxiv_2511_16799/SimultaneousMax.lean`):
  - Counterexamples: `Papers.arxiv_2511_16799.corolla_three_sim_erratum_counterexample` and
    `Papers.arxiv_2511_16799.corolla_three_sim_atMostRTopology_erratum`.
  - Universal existence of a strictly bifurcating maximizer (all $r \ge 2, n \ge 1$):
    `Papers.arxiv_2511_16799.exists_strictlyBifurcating_sim_maximizer` and
    `Papers.arxiv_2511_16799.atMostRFurcatingTopology_exists_strictlyBifurcating_sim_maximizer`.
  - Sharp repair (every maximizer is strictly bifurcating iff $r = 2 \lor n \ne 3$):
    `Papers.arxiv_2511_16799.isStrictlyBifurcating_of_sim_maximizer` and
    `Papers.arxiv_2511_16799.atMostRFurcatingTopology_isStrictlyBifurcating_of_sim_maximizer`.
  - The downstream Discussion corollary conditional on Conjecture 14 (`\label{conj:max_bi_sim}`,
    `mainForArxiv.tex:481`) is likewise proved under the sharp condition $r = 2 \lor n \ne 3$ in
    `Papers.arxiv_2511_16799.numTiePermittingHistories_le_hammersleyTree_of_conjecture` and
    `Papers.arxiv_2511_16799.atMostRFurcatingTopology_numTiePermittingHistories_eq_iff_of_conjecture`.

# On some affine semigroups characterized by a finite-state automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state automata* (`arXiv:2510.13612v1`).

## Source & Attribution

- **Title**: *On some affine semigroups characterized by a finite-state automata*
- **Author(s)**: J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, A. Vigneron-Tenorio
- **Copyright**: Copyright © 2025 J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, A. Vigneron-Tenorio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13612 (`arXiv:2510.13612v1`); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, proposition, lemma, theorem, algorithm, and worked example of `arXiv:2510.13612v1` (`Csemig_and_automata_arXiv.tex`, including Figures 1–6 and Table 1) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Minor local discrepancies in the preprint (Example 2/6 gap $(5, 4)$ and Table 1 entry, Lemma 7 hypotheses, Theorem 8 assumption $(P \cap \mathcal{C}) \neq \emptyset$, Algorithm 1's $a - p \in T \setminus \{0\}$ condition affecting Figure 3 and Figure 6, Section 5's $\widetilde{S}_a'$ deletion set, and the 2D finiteness remark on line 635) are documented in [Formalization Notes](#formalization-notes) with explicit counterexamples to the literal unguarded claims and complete proofs of the sharp repaired statements.
- Standing hypotheses from the preprint (`HasFiniteInitialSegments C m` from Section 2, `(P ∩ C).Nonempty` from Section 3, and `(0 : Fin d →₀ ℕ) ∉ P` from the Introduction) are carried explicitly as theorem binders and proved jointly satisfiable on genuine 2D examples (`Papers.arxiv_2510_13612.joint_hypotheses_nonvacuous_2d`).
- All declarations live inside `namespace Papers.arxiv_2510_13612`, built on canonical shared carriers (`Fin d →₀ ℕ`, `AddSubmonoid (Fin d →₀ ℕ)`, `PointedCone ℚ (Fin d → ℚ)`, `PointedCone.latticePoints`, `PointedCone.fg_latticePoints_hull_finset`, `AffineAddMonoid.hilbertBasis`, `MonomialOrder`, `MonomialOrder.degLex`, `DFA`, `AddSubmonoid.IsNumericalSemigroup`, `Digraph.IsRootedInTree`, `Digraph.IsRootedTree`, `Digraph.IsStrictRootedInTree`, and `SimpleGraph.IsTree`).

## Module Map

Exported by [`Papers.arxiv_2510_13612`](Papers/arxiv_2510_13612/):

| Module | Contents | Source Correspondence |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2510_13612/Defs.lean) | Integer cones (`integerCone`), finite generation by Gordan's lemma (`fg_integerCone`), full-dimensionality (`HasFullDimCone`), minimal generating sets (`msg`), $\mathcal{C}$-semigroups (`IsCSemigroup`), finite generation (`IsCSemigroup.fg`), gaps, genus, 1D bridge to `IsNumericalSemigroup` | Section 1 (`lines 83–108`) |
| [`PSemigroups.lean`](Papers/arxiv_2510_13612/PSemigroups.lean) | Special gaps (`specialGaps`, `insertSpecialGap`), generator deletion (`eraseGenerator`), Apéry set inclusion (`cAperySet_insertSpecialGap_subset`), $P$-semigroups (`IsPSemigroup`, `IsCPSemigroup`), Proposition 1 (`isPSemigroup_iff_forall_msg`) | Section 1 (`lines 109–125`), Section 4 (`lines 563–567`) |
| [`MonomialInvariants.lean`](Papers/arxiv_2510_13612/MonomialInvariants.lean) | Frobenius element (`frobeniusWithBot`, `frobeniusElem`, `frobeniusIntVec`), multiplicity (`multiplicity`), small elements (`smallElements`, `smallCount`), finite initial segments (`HasFiniteInitialSegments`, `hasFiniteInitialSegments_degLex`), ordinary semigroups $\Delta(f)$ (`ordinarySemigroup`), multiplicity root $S_v$ (`multiplicityRoot`), parent-rank tree criterion | Sections 1–5 |
| [`Automata.lean`](Papers/arxiv_2510_13612/Automata.lean) | DFA dead states, reachability, connectedness (`IsDeadState`, `IsReachableState`, `IsConnectedDFA`), $G$, $Q_P$, alphabet $\mathcal{A}$, associated automaton $M(S)$ (`semigroupDFA`), reachability of $\mathrm{N}(S)$ (`reachable_of_mem_smallElements`), reduced automaton omitting $Q_P$ (`semigroupDFAReduced`) | Section 2, Definitions 3–4, Remark 5 (`lines 156–227`) |
| [`AutomataLanguage.lean`](Papers/arxiv_2510_13612/AutomataLanguage.lean) | Exact alphabet intersection (`automatonAlphabet_inter_sdiff_zero`), unconditional language characterization (`mem_semigroupDFA_accepts_iff`), conditional Lemma 7 (`mem_semigroupDFA_accepts_of_disjoint_of_subset`), sharp Theorem 8 (`isCPSemigroup_iff_forall_accepts_extendable`) | Section 2, Lemma 7 & Theorem 8 (`lines 374–395`) |
| [`TwoDimCones.lean`](Papers/arxiv_2510_13612/TwoDimCones.lean) | 2D lattice helper `vec2`, coordinate `degLex` characterization (`degLex_lt_iff_fin2`), full-dimensionality criteria, exact inequality characterizations for 2D integer cones | Examples 2, 6, 12, 15, 19 & Section 2 counterexamples |
| [`AutomataCounterexamples.lean`](Papers/arxiv_2510_13612/AutomataCounterexamples.lean) | Remark 5 disconnectedness witness (`remark5_reduced_not_connected`), Lemma 7 counterexamples (`lemma7_counterexample_first_letter_in_P`, `lemma7_counterexample_path_leaves_cone`), Theorem 8 counterexample when $P \cap \mathcal{C} = \emptyset$ (`theorem8_counterexample_disjoint_P_C`) | Section 2, Remark 5, Lemma 7, Theorem 8 |
| [`GenusTree.lean`](Papers/arxiv_2510_13612/GenusTree.lean) | Infinitude of $\mathcal{S}(P)$ (`infinite_cpSemigroup`), Lemma 9 (`isCPSemigroup_insertFrobenius`), Theorem 10 (`genusTreeDigraph`, `childrenSet_genusTreeDigraph`), Proposition 11 (`not_isCPSemigroup_eraseGenerator_iff`), repaired Algorithm 1 (`computePSemigroupsByGenus`, `mem_computePSemigroupsByGenus_iff`), literal Algorithm 1 erratum (`literalAlg1_drops_genus1_counterexample`) | Section 3, Lemma 9, Theorem 10, Proposition 11, Algorithm 1 (`lines 397–473`) |
| [`FrobeniusTree.lean`](Papers/arxiv_2510_13612/FrobeniusTree.lean) | Family $\mathcal{S}(P, f)$, finiteness, Lemma 13 (`isCPSemigroupWithFrobenius_eraseMultiplicity`), Theorem 14 (`frobeniusTreeDigraph`, `childrenSet_frobeniusTreeDigraph`), Algorithm 2 and BFS stabilization (`computePSemigroupsByFrobenius`, `mem_computePSemigroupsByFrobenius_iff`, `frobeniusBFS_terminates_and_exact`) | Section 4, Lemma 13, Theorem 14, Algorithm 2 (`lines 506–567`) |
| [`MultiplicityFiniteness.lean`](Papers/arxiv_2510_13612/MultiplicityFiniteness.lean) | Family $\mathcal{S}(P)_m$, repaired $\widetilde{S}_a'$ (`multiplicityTailSubmonoid`) & line 629 erratum (`literalMultiplicityTail_not_mem_of_nsmul_eq`), $d \ge 3$ infinitude, $d = 2$ characterization & unconditional infinitude + line 635 erratum (`line635_fin_two_finiteness_counterexample`), Proposition 16 for $d = 1$ (`finite_cpSemigroupWithMultiplicity_fin_one_iff`) | Section 5, Proposition 16 (`lines 627–650`) |
| [`MultiplicityTree.lean`](Papers/arxiv_2510_13612/MultiplicityTree.lean) | Theorem 17 (`multiplicityTreeDigraph`, `childrenSet_multiplicityTreeDigraph`), adapted step & up-to-genus algorithms (`computePSemigroupsByMultiplicityStep`, `computePSemigroupsByMultiplicityUpToGenus`, `finite_level_stabilizes_and_exact`) | Section 5, Theorem 17 (`lines 651–694`) |
| [`Examples.lean`](Papers/arxiv_2510_13612/Examples.lean) | Example 2 ($P$-semigroup, erratum `ex2PaperGapSet_not_submonoid`, `genus = 13`), Example 6 (complete Table 1 transitions via `ex6_table1_complete` & Figure 2 path via `ex6_table1_and_fig2_path`), Example 18 ($d = 1$ finiteness & 4-element classification) | Examples 2, 6, 18 (`lines 127–148`, `230–372`, `668–686`) |
| [`Cone53Box.lean`](Papers/arxiv_2510_13612/Cone53Box.lean) | Cone $\mathcal{C}_{5,3} = \langle (5, 1), (3, 1) \rangle$, bounded-gap submonoid constructor `ex53OfGaps`, `degLex` Frobenius evaluation (`frobeniusElem_ex53OfGaps`) | Examples 12, 15, 19 |
| [`Cone53Steps.lean`](Papers/arxiv_2510_13612/Cone53Steps.lean) | Computable $\mathrm{msg}$ and child-expansion characterizations for `ex53OfGaps` under `genusStep` and `multiplicityStep` | Examples 12, 19 |
| [`TreeExamples.lean`](Papers/arxiv_2510_13612/TreeExamples.lean) | Example 12 complete levels `1..3` (`3, 9, 25` semigroups, Figure 3's 16 leaves + 9 omitted `(3, 1)`-branch leaves), 2D joint non-vacuity (`joint_hypotheses_nonvacuous_2d`) | Section 3, Example 12 & Figure 3 (`lines 475–504`) |
| [`FrobeniusExampleSetup.lean`](Papers/arxiv_2510_13612/FrobeniusExampleSetup.lean) | Example 15 root $\Delta((9, 2))$, 20 minimal generators, genus `7`, computable small-element builder `ex15OfSmall` | Section 4, Example 15 (`lines 571–577`) |
| [`FrobeniusExamples.lean`](Papers/arxiv_2510_13612/FrobeniusExamples.lean) | Complete BFS level enumeration `0..6` of Example 15 / Figure 4 (`1, 3, 5, 6, 4, 2`, totaling 21 semigroups) | Section 4, Example 15 & Figure 4 (`lines 571–622`) |
| [`MultiplicityExamples.lean`](Papers/arxiv_2510_13612/MultiplicityExamples.lean) | Example 18 / Figure 5 invariants & tree edges (`ex18_fig5_frob_and_tree`); Example 19 / Figure 6 complete up-to-genus-3 enumeration (`1 + 4 + 13 = 18` semigroups) and errata (`ex19_fig6_errata`) | Section 5, Examples 18–19, Figures 5–6 (`lines 668–735`) |

## Formalization Notes

This document records statement discrepancies identified during the Lean 4 formalization of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state automata* (`arXiv:2510.13612v1`, `Csemig_and_automata_arXiv.tex`). Every literal discrepancy is witnessed in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the repaired statements are proved in full.

### 1. Example 2 and Example 6: Vector `(5, 4)` and Table 1 Entry

- **Source location**: `Csemig_and_automata_arXiv.tex`, Section 1, Example 2 (lines 131–138, Figure 1); Section 2, Example 6 (lines 233 and 254, Table 1, Figure 2).
- **Discrepancy**: The minimal generating set specified on lines 131–133 contains both $(1, 1)$ and $(4, 3)$. Since $(1, 1) + (4, 3) = (5, 4)$, the vector $(5, 4)$ belongs to $S = \langle \mathrm{msg}(S) \rangle$ and cannot be a gap, whereas line 136 includes $(5, 4)$ among the 14 listed gaps (and Figures 1 and 2 draw an empty circle at $(5, 4)$). Consequently:
  1. The true gap set $\mathcal{H}(S) = \mathcal{C} \setminus S$ has 13 elements ($\mathrm{g}(S) = 13$ rather than $14$).
  2. Since $(5, 4) \prec_{\mathrm{degLex}} (3, 7) = \mathrm{Fb}(S)$, the small-element set $\mathrm{N}(S)$ has 10 elements (the 9 listed on line 233 together with $(5, 4)$).
  3. In Table 1 (`line 254`), transitioning from $s_5 = (3, 4)$ on input $p_2 = (2, 0)$ yields $(3, 4) + (2, 0) = (5, 4) \in \mathrm{N}(S)$ rather than $\chi$.
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2510_13612.ex2PaperGapSet_not_submonoid` (shows $\mathcal{C}$ minus the 14-element list is not closed under addition)
  - `Papers.arxiv_2510_13612.gaps_ex2Semigroup`, `Papers.arxiv_2510_13612.genus_ex2Semigroup` (`13`), `Papers.arxiv_2510_13612.smallElements_ex2Semigroup` (10 elements), `Papers.arxiv_2510_13612.ex6_table1_and_fig2_path`, and `Papers.arxiv_2510_13612.ex6_table1_complete` (`M.step s₅ ap₂ = s₉` where `s₉` represents `(5, 4)`, plus all transitions of Table 1 and state `s₉`).

### 2. Section 2, Lemma 7: First-Letter Disjointness and `P ⊆ C`

- **Source location**: `Csemig_and_automata_arXiv.tex`, Section 2, Lemma 7 (lines 376–378).
- **Discrepancy**: Lemma 7 states without extra hypotheses that $L(M(S))$ is contained in words $\alpha_1 \alpha_2 \cdots \alpha_n$ with $\alpha_1 \in \mathcal{A} \setminus P$ and $\alpha_i \in P$ ($i > 1$), and that recognized words correspond to paths inside $\mathcal{C}$ starting in $G \cup Q_P$ that stay inside $S$. Two edge cases fail as literally stated:
  1. When $P \cap (S \setminus \{0\}) \neq \emptyset$, any $p \in P \cap (S \setminus \{0\})$ yields a recognized one-letter word $[p] \in L(M(S))$ with $\alpha_1 = p \in P$ (and possibly $\alpha_1 \notin G \cup Q_P$). Exact decomposition: $\mathcal{A} \cap (S \setminus \{0\}) = G \cup Q_P \cup (P \cap (S \setminus \{0\}))$.
  2. When $P \not\subseteq \mathcal{C}$ (for example $P = \{(1, 2), (2, 0)\}$ in Example 2/6, where $(2, 0) \notin \mathcal{C}$), transitions out of $\kappa$ stay at $\kappa$ for every $\alpha \in P$, allowing accepted words whose partial sums leave both $\mathcal{C}$ and $S$.
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2510_13612.lemma7_counterexample_first_letter_in_P`
  - `Papers.arxiv_2510_13612.lemma7_counterexample_path_leaves_cone`
  - `Papers.arxiv_2510_13612.automatonAlphabet_inter_sdiff_zero`
  - `Papers.arxiv_2510_13612.mem_semigroupDFA_accepts_iff` (unconditional characterization) and `Papers.arxiv_2510_13612.mem_semigroupDFA_accepts_of_disjoint_of_subset` (original conclusion under `Disjoint P (S \ {0})` and `P ⊆ C`).

### 3. Section 2, Theorem 8: Missing `(P ∩ C).Nonempty` Assumption

- **Source location**: `Csemig_and_automata_arXiv.tex`, Section 2, Theorem 8 (lines 382–385).
- **Discrepancy**: The condition $P \cap \mathcal{C} \neq \emptyset$ is introduced only at the start of Section 3 (`line 401`). When $P \cap \mathcal{C} = \emptyset$, $M(S)$ can recognize a nonempty language in which every recognized word extends indefinitely (via $\kappa$), even though $S$ is not a $P$-semigroup.
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2510_13612.theorem8_counterexample_disjoint_P_C`
  - `Papers.arxiv_2510_13612.isCPSemigroup_iff_forall_accepts_extendable` (sharp equivalence under `(P ∩ C).Nonempty`, `0 ∉ P`, and `IsCSemigroup C S`).

### 4. Section 3, Algorithm 1 (`line 461`) and Example 12 / Figure 3

- **Source location**: `Csemig_and_automata_arXiv.tex`, Section 3, Algorithm 1 (line 461) and Example 12 (lines 475–504, Figure 3).
- **Discrepancy**: In Algorithm 1, line 461 checks `$a - p \in S$` rather than `$a - p \in T \setminus \{0\}$` as established in Proposition 11 (`line 433`, where $T$ is the parent semigroup). Whenever $a \in P \cap \mathrm{msg}(T)$ and $a + p' \notin T$ for all $p' \in P \setminus \{a\}$, choosing $p = a$ makes $a - p = 0 \in T$, so the literal pseudocode rejects $a$.
  In Example 12 ($\mathcal{C} = \langle (5, 1), (3, 1) \rangle$, $P = \{(1, 4), (3, 1)\}$), $a = (3, 1) \in P \cap \mathrm{msg}(\mathcal{C})$ produces the valid genus-1 $P$-semigroup $\mathcal{C} \setminus \{(3, 1)\}$. Omitting $(3, 1)$ drops its entire subtree of $3$ genus-2 and $9$ genus-3 $P$-semigroups from Figure 3 (leaving $2$ of $3$ genus-1, $6$ of $9$ genus-2, and $16$ of $25$ genus-3 semigroups).
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2510_13612.literalAlg1_drops_genus1_counterexample` and `Papers.arxiv_2510_13612.ex12_omitted_31_branch`
  - `Papers.arxiv_2510_13612.mem_computePSemigroupsByGenus_iff` (exactness of the repaired filter `genusChildFilter`)
  - `Papers.arxiv_2510_13612.ex12_level1_eq`, `Papers.arxiv_2510_13612.ex12_level2_eq`, `Papers.arxiv_2510_13612.ex12_level3_eq`, and `Papers.arxiv_2510_13612.ex12_fig3_and_counts` (`3, 9, 25`).

### 5. Section 5: $\widetilde{S}_a'$ Deletion Formula (`line 629`) and 2D Finiteness Remark (`line 635`)

- **Source location**: `Csemig_and_automata_arXiv.tex`, Section 5, lines 629–636.
- **Discrepancies**:
  1. **Line 629**: When $p \prec m$, choosing $k \in \mathbb{N}$ with $kp \succ m$ and setting $\widetilde{S}_a' = \widetilde{S}_a \setminus \{p, 2p, \dots, (k-1)p\}$ removes $m$ itself whenever $m = jp$ for some $j \ge 2$, violating $\mathrm{m}(\widetilde{S}_a') = m$. Removing $\{jp \mid 1 \le j,\, jp \prec m\}$ instead preserves $\widetilde{S}_a' \in \mathcal{S}(P)_m$ and restores the proof of infinitude whenever $\langle m, p \rangle$ is not a $\mathcal{C}$-semigroup.
  2. **Line 635**: The prose claims that analyzing finiteness of $\mathcal{S}(P)_m$ is equivalent to determining when $\langle m, p \rangle$ is a $\mathcal{C}$-semigroup. While Proposition 16 establishes the exact equivalence for $d = 1$ (and for $d \ge 3$, $\langle m, p \rangle$ is never a $\mathcal{C}$-semigroup), for any full-dimensional 2D cone $\mathcal{C}$ the set $\mathcal{S}(P)_m$ is always infinite even when $\langle m, p \rangle = \mathcal{C}$ (e.g., $\mathcal{C} = \mathbb{N}^2$, $P = \{(1, 0)\}$, $m = (0, 1)$, via $\{0\} \cup \{am + bp \mid a \ge 1\} \cup \{bp \mid b \ge k\}$).
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2510_13612.literalMultiplicityTail_not_mem_of_nsmul_eq`
  - `Papers.arxiv_2510_13612.multiplicityTailSubmonoid`, `Papers.arxiv_2510_13612.mem_multiplicityTailSubmonoid_iff_sdiff_nsmul_lt`, and `Papers.arxiv_2510_13612.infinite_cpSemigroupWithMultiplicity_of_not_isCSemigroup`
  - `Papers.arxiv_2510_13612.line635_fin_two_finiteness_counterexample` and `Papers.arxiv_2510_13612.infinite_cpSemigroupWithMultiplicity_of_fin_two`.

### 6. Section 5, Example 19 / Figure 6: Child Labels and Omitted Node

- **Source location**: `Csemig_and_automata_arXiv.tex`, Section 5, Example 19 (lines 696–735, Figure 6; note also line 696 duplicates the LaTeX label `example:treeGenus` from Example 12).
- **Discrepancies**:
  1. Line 708 prints `(6, 1)` as a child of `(5, 1)`, whereas $(6, 1) \notin \mathcal{C}_{5,3} = \{(x, y) \in \mathbb{N}^2 \mid 3y \le x \le 5y\}$; the true minimal generator removed is `(6, 2)`.
  2. Lines 715–720 omit the child `(7, 2)` under `(6, 2)` because literal Algorithm 1 (inherited on lines 689–693 without `\ {0}`) rejects `a = (7, 2)` via `p = (7, 2) ∈ P` with `a - p = (0, 0)`. Consequently, there are $1 + 4 + 13 = 18$ semigroups in $\mathcal{S}(P)_{(4, 1)}$ up to genus $3$ (rather than $17$ nodes in Figure 6).
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2510_13612.ex19_fig6_errata`
  - `Papers.arxiv_2510_13612.ex19_step1_eq`, `Papers.arxiv_2510_13612.ex19_step2_eq`, and `Papers.arxiv_2510_13612.ex19_upToGenus3_eq`.

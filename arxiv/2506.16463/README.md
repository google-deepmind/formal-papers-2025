# Generalized Hockey Stick Theorem (`arXiv:2506.16463v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Molly Lynch and Michael Weselcouch, *Generalized Hockey Stick Theorem* (`arXiv:2506.16463v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Generalized Hockey Stick Theorem*
- **Author(s)**: Molly Lynch, Michael Weselcouch
- **Copyright**: Copyright © 2025 Molly Lynch, Michael Weselcouch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16463 (`arXiv:2506.16463v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Status

All definitions, lemmas, propositions, theorems, corollaries, and worked examples in the compiled text of `main.tex` (Sections 1–3, active compiled text prior to `\end{document}`, excluding `\begin{comment}` draft blocks) are formalized under standard Lean axioms, with no `sorry` and no custom axioms. Table 1 in Section 1 lists external OEIS sequence identifiers rather than formal statements and is not formalized as a theorem. A minor boundary discrepancy in Proposition 2.4 at $r = 0$ and an implicit side condition in Lemma 2.9 are documented collegially in `## Formalization Notes` below.

## Formalization Notes

- **Enumeration of $\Lambda(\alpha, r)$ at $r = 0$ (`main.tex:253-262`, `arXiv:2506.16463v1`, Proposition 2.4)**:
  - The compiled statement reads: *"Let $r$ be a nonnegative integer. Then if $r=0$, the size of the set $\Lambda(\alpha, r)$ is 1. If $r \geq 1$, then $|\Lambda(\alpha, r)| = \prod_{j=1}^{\ell(\alpha)}\binom{r}{\alpha_j-1}$."* Its proof states: *"If $r = 0$, then the only element of $\Lambda(\alpha, r)$ is the labeled tableau with empty shape."*
  - **Mathematical analysis**:
    1. When $\alpha$ has any part $\alpha_j \ge 2$ (for instance $\alpha = (2)$), row $j$ requires $\alpha_j - 1 \ge 1$ nonnegative labels strictly less than $r = 0$, so $|\Lambda(\alpha, 0)| = 0$.
    2. When every part of $\alpha$ equals $1$ (for instance $\alpha = (1)$), every row has zero labeled boxes, so $|\Lambda(\alpha, 0)| = 1$ and the unique tableau has shape $\alpha$ (not the empty shape unless $\alpha = ()$).
    3. The uniform product formula $\prod_{j=1}^{\ell(\alpha)} \binom{r}{\alpha_j - 1}$ already holds for every $r \ge 0$ (including $r = 0$). Since Proposition 2.11 and the main theorems restrict $\alpha$ to $\mathcal{C}(k, 0) = \{()\}$, all downstream results are unaffected.
  - **Lean verification and repair** (`Papers/arxiv_2506_16463/LabeledTableaux.lean`):
    - Counterexamples at $\alpha = (2), r = 0$: `Papers.arxiv_2506_16463.card_labeledTableaux_zero_counterexample` proves `(labeledTableaux [2] 0).card = 0`, `Papers.arxiv_2506_16463.not_prop_numberLT` proves `¬ (∀ (k : ℕ) (c : Composition k), (labeledTableaux c.blocks 0).card = 1)`, and `Papers.arxiv_2506_16463.isEmpty_compDiagramFilling_two_zero` witnesses emptiness directly on `Composition.compDiagram`.
    - Shape witness at $\alpha = (1), r = 0$: `Papers.arxiv_2506_16463.card_labeledTableaux_one_zero` proves `(labeledTableaux [1] 0).card = 1 ∧ ∀ t ∈ labeledTableaux [1] 0, t.shape ≠ []`.
    - Characterization for all-one shapes at $r = 0$: `Papers.arxiv_2506_16463.card_labeledTableaux_zero_of_all_one` proves `(labeledTableaux α 0).card = 1` when `∀ a ∈ α, a = 1`.
    - Uniform repair for all $r \ge 0$: `Papers.arxiv_2506_16463.card_labeledTableaux` proves `(labeledTableaux α r).card = ∏ j : Fin α.length, r.choose (α[j] - 1)` whenever `∀ a ∈ α, 1 ≤ a`, which is used directly in `Papers.arxiv_2506_16463.card_filter_shape_labeledLatticeSequences` and all downstream theorems.

- **Implicit hypothesis $i \le k$ in the fixed-point bijection (`main.tex:428-431`, `arXiv:2506.16463v1`, Lemma 2.9)**:
  - The verbatim statement of Lemma 2.9 lets $r, k, n, i$ be nonnegative integers and states that $A = \{L \in \mathcal{L}(\eta, k) \mid \mu_\eta(L) \ge r \cdot \omega_\eta(L) \text{ and } \omega_\eta(L) = k - i\}$ (with $\eta = rk + n + 1$) has cardinality $\binom{(r+1)i+n}{i}$.
  - **Mathematical note**: Because every $L \in \mathcal{L}(\eta, k)$ is weakly increasing with height $k$, the wall length satisfies $0 \le \omega_\eta(L) \le k$, so $i = k - \omega_\eta(L)$ necessarily satisfies $i \le k$ (the proof's appended suffix $B$ of length $r(k-i)+1$ also relies on $i \le k$). When $i > k$, the cardinality formula does not hold. This side condition is implicitly assumed in the paper's proof and is always satisfied where Lemma 2.9 is applied in Theorem 3.1 ($0 \le i \le k$).
  - **Lean formalization** (`Papers/arxiv_2506_16463/FixedPointBijection.lean`): `Papers.arxiv_2506_16463.fixedPointEquivLatticeSequences`, `Papers.arxiv_2506_16463.card_fixedPointLatticeSequences`, and `Papers.arxiv_2506_16463.card_fixedPointLatticeSequences_int` include the explicit hypothesis `hi : i ≤ k`.

## Section-to-Module Mapping

| Source section / result | Lean module | Main declarations |
| :--- | :--- | :--- |
| Core structures & definitions (Sections 2–3) | `Papers/arxiv_2506_16463/Defs.lean` | `IsSignReversingInvolution`, `compSign`, `compRight`, `compUp`, `compDiagDown`, `boundedPartCompositions`, `boundedCompositions`, `LabeledTableau`, `LatticeSequence`, `labeledLatticeSequences`, `nu` |
| Section 2.1 (Sign-Reversing Involutions) & Section 2.2 (Compositions, Proposition 2.1, Example 2.2) | `Papers/arxiv_2506_16463/Preliminaries.lean` | `sum_eq_sum_fix_of_signReversing`, `sum_eq_card_fix_of_signReversing`, `exists_isSignReversingInvolution`, `compSign_ops_of_two_le_head`, `compSign_ops_of_composition`, `boundedPartCompositionsEquivComposition`, `boundedCompositionsEquivSigmaComposition`, `boundedCompositions_five_three` |
| Section 2.3 (Young Diagrams, Example 2.3, Proposition 2.4, Example 2.5) | `Papers/arxiv_2506_16463/LabeledTableaux.lean` | `labeledTableaux`, `labeledTableauxEquivDiagramFilling`, `labeledTableauxEquivCompDiagramFilling`, `card_labeledTableaux`, `card_labeledTableaux_zero_counterexample`, `not_prop_numberLT`, `isEmpty_compDiagramFilling_two_zero`, `card_labeledTableaux_one_zero`, `tableauCons`, `tableauInsertFirst`, `tableauDiagDown` |
| Section 2.4 (Lattice Sequences $\mathcal{L}(m, n)$, Definition 2.6, Examples 2.7–2.8, statistics $\omega_\eta, \gamma_\eta, \mu_\eta$) | `Papers/arxiv_2506_16463/LatticeSequences.lean` | `latticeSequences`, `card_latticeSequences`, `latticeSequencesEquivLatticePath`, `latticeSequencesEquivLatticePath_yMin`, `latticeSequencesEquivLatticePath_yMax`, `LatticeSequence.ascentSet`, `mem_ascentSet_iff_yMin_lt_yMax`, `LatticeSequence.omega`, `LatticeSequence.gamma`, `LatticeSequence.mu`, `exampleAscentSeq`, `exampleStatsSeq` |
| Section 2.4 (Lemma 2.9): Fixed-point bijection | `Papers/arxiv_2506_16463/FixedPointBijection.lean` | `fixedPointEquivLatticeSequences`, `card_fixedPointLatticeSequences`, `card_fixedPointLatticeSequences_int` |
| Section 2.5 (Definition 2.10, Proposition 2.11) & Section 3 sequence surgery | `Papers/arxiv_2506_16463/TauSurgery.lean` | `card_filter_shape_labeledLatticeSequences`, `two_le_nu`, `nu_lt_eta`, `nu_int_eq`, `tauSeqCase1`, `tauSeqCase3`, `tauSeqCase4`, `tauSeqCase5` |
| Section 3 (Theorem 3.1): Five-case involution $\tau$ | `Papers/arxiv_2506_16463/LabeledLatticeSequences.lean` | `tau`, `tau_mem`, `tau_tau`, `tau_fixed_iff`, `tau_sign_neg`, `sign_eq_one_of_tau_eq_self`, `tau_isSignReversingInvolution` |
| Section 1 & Section 3 (Theorem 3.1, Corollaries 3.2–3.4, Example 3.5): Generalized Hockey Stick Theorem & specializations | `Papers/arxiv_2506_16463/MainTheorem.lean` | `sum_sign_labeledLatticeSequences`, `generalized_hockey_stick`, `generalized_hockey_stick_composition`, `hockey_stick_identity`, `big_hockey_stick_and_pucks`, `hockey_stick_example_two_three`, `big_hockey_stick_example_one_four`, `generalized_hockey_stick_example_three_five_zero` |
| Umbrella module | `Papers/arxiv_2506_16463.lean` | Exports all eight submodules |

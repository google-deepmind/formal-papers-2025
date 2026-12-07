# Sequential Cone-Compactness Does Not Imply Cone-Compactness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Marius Durea** and **Elena-Andreea Florea**, *"Sequential cone-compactness does not imply cone-compactness"* (`arXiv:2501.04728v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms.

## Source & Attribution

- **Title**: *Sequential cone-compactness does not imply cone-compactness*
- **Author(s)**: Marius Durea, Elena-Andreea Florea
- **Copyright**: Copyright © 2025 Marius Durea, Elena-Andreea Florea (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04728 (`arXiv:2501.04728v1`, 2025-01-06); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, background comparison theorem, example property, and remark in `arXiv:2501.04728v1` is formalized under standard Lean axioms:

1. **Cone compactness and sequential cone compactness (Section 1, Preliminaries)**:
   - Topological cone compactness (`ConeCompactness.IsConeCompact`, after Luc, 1989) and sequential cone compactness (`ConeCompactness.IsSeqConeCompact`, after Durea–Florea, 2024), together with stationary sequential cone compactness (`ConeCompactness.IsStationaryConeCompact`).
   - Full proofs under standard Lean axioms of the two background theorems cited in Section 1: cone compactness implies sequential cone compactness (`isSeqConeCompact_of_isConeCompact`), and sequential cone compactness implies cone compactness on separable subsets (`isConeCompact_of_isSeqConeCompact_of_isSeparable`, giving `isConeCompact_iff_isSeqConeCompact_of_isSeparable`).
2. **Counterexample in $B(\mathbb{R})$ without separability (Section 2, Example 2.1 & Remark 2.2)**:
   - Ambient Banach space $X = B(\mathbb{R})$ modeled by Mathlib's $\ell^\infty(\mathbb{R}, \mathbb{R})$ (`lp (fun _ : ℝ ↦ ℝ) ∞`, identified with bounded functions $\mathbb{R} \to \mathbb{R}$ via `memℓp_infty_iff_isBounded_range`), and closed convex pointed salient cone $C = B(\mathbb{R})_+$ (`nonnegCone`, `salient_nonnegCone`).
   - Subset $A \subseteq B(\mathbb{R})$ (`exampleSet`) of bounded functions equal to $-1$ on a countably infinite set $X_f \subseteq \mathbb{R}$ ($\mathrm{card}\,X_f = \aleph_0$) and $0$ elsewhere, proved to have cardinality $2^{\aleph_0}$ (`card_exampleSet`), pairwise supremum distance $1$ (`pairwise_norm_sub_eq_one_exampleSet`), and non-separability (`not_isSeparable_exampleSet`, `not_separableSpace_lp_infty_real`).
   - Conic open cover $A \subseteq \bigcup_{f \in A} (U(f, 1) + C)$ (`exampleSet_subset_conic_unitBall_cover`), impossibility of extracting a countable or finite subcover (`not_exists_countable_subcover_conic_unitBall`, `not_exists_finite_subcover_conic_unitBall`, `not_exists_fin_subcover_conic_unitBall`), and failure of $C$-cone-compactness (`not_isConeCompact_exampleSet`).
   - Stationary (hence sequential) $C$-cone-compactness of $A$ (`isStationaryConeCompact_exampleSet`, `isSeqConeCompact_exampleSet`), together with the concrete and existential separation theorems (`exampleSet_seqConeCompact_not_coneCompact`, `exists_banach_seqConeCompact_not_coneCompact`).

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (Preliminaries) | Definitions of cone compactness and sequential cone compactness; Durea–Florea comparison and separable equivalence theorems | `PaperLib.Optimization.ConeCompactness`, `Papers.arxiv_2501_04728.Counterexample` |
| Section 2, Example 2.1 | Construction of $(B(\mathbb{R}), B(\mathbb{R})_+, A)$, cardinality $2^{\aleph_0}$, pairwise norm $1$, non-separability, failure of countable/finite conic subcovers and $C$-compactness, and $C$-sequential compactness | `Papers.arxiv_2501_04728.Counterexample` |
| Section 2, Remark 2.2 | Stationary $C$-sequential compactness of $A$ and separation from $C$-compactness in real Banach spaces | `Papers.arxiv_2501_04728.Counterexample` |
| Umbrella | Public re-export of the paper formalization | `Papers.arxiv_2501_04728` |

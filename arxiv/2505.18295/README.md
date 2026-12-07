# Stack-sorting preimages and 0-1 trees (`arXiv:2505.18295v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miklós Bóna, *Stack-sorting preimages and 0-1 trees* (`arXiv:2505.18295v5`, *Discrete Mathematics & Theoretical Computer Science*, vol. 28:1, Permutation Patterns 2025, 2026).

## Formalization Notes

- **Axioms and completeness**: All definitions, propositions, theorems, and examples in Sections 1–4 of `0-1-trees_final-post.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` and no custom axioms.
- **Minor subscript typos in the source proofs**: At the end of the proof of Theorem 3.1 (Section 3) and the proof of Theorem 4.1 (Section 4) in `0-1-trees_final-post.tex`, the resulting length-$n$ permutation $p$ obtained by prepending or appending $n$ to $p'$ is written as $p \in s^{-1}(\mathrm{Av}_{n-1}(132, 312))$ and $p \in s^{-1}(\mathrm{Av}_{n-1}(231, 312))$, respectively, rather than $s^{-1}(\mathrm{Av}_n(132, 312))$ and $s^{-1}(\mathrm{Av}_n(231, 312))$. The formalization proves the intended length-$n$ statements (`bSeq_recurrence` and `fSeq_recurrence`).

## Source & Attribution

- **Title**: *Stack-sorting preimages and 0-1-trees*
- **Author(s)**: Miklos Bona
- **Copyright**: Copyright © 2026 Miklos Bona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18295v5 (`arXiv:2505.18295v5`); DOI: https://doi.org/10.46298/dmtcs.16393; Discrete Mathematics & Theoretical Computer Science, vol. 28:1, Permutation Patterns 2025, Special issues (March 26, 2026) dmtcs:16393
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All definitions, propositions, theorems, and examples in Sections 1–4 of `0-1-trees_final-post.tex` (Definition 2.1, Equation (1), Figure 1, Proposition 2.2, Figure 2, Theorem 3.1, Example 3.2, Figure 3, Figure 4, Theorem 4.1, Example 4.2, and Figure 5). Section 5 is an open-ended remark asking whether $|s^{-1}(\mathrm{Av}_n(132, 231))| = a_n$ admits an analogous elementary proof.

## Module Structure

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Top-level umbrella | `Papers/arxiv_2505_18295/Umbrella.lean` | `bSeq_eq_fSeq_eq_zeroOneTreeCount`, `bSeqOGF_analytic_closed_form`, `fSeqOGF_analytic_closed_form` |
| Section 1 (Introduction) | `Papers/arxiv_2505_18295/ZeroOneTrees.lean` | `perm3752416`, `perm2413_le_perm3752416`, `stackPreimage21`, `card_stackPreimage21` |
| Section 2 (0-1-Trees, Def. 2.1, Eq. (1), Fig. 1, Prop. 2.2) | `Papers/arxiv_2505_18295/ZeroOneTrees.lean` | `zeroOneTreeCount`, `zeroOneTreeCount_recurrence`, `zeroOneTreeCount_three`, `zeroOneTreeOGF_functional_eq`, `zeroOneTreeOGF_analytic_closed_form` |
| Section 3 (Fig. 2, Theorem 3.1, Example 3.2, Fig. 3) | `Papers/arxiv_2505_18295/PermutationDecomposition.lean`, `Papers/arxiv_2505_18295/Avoid132And312.lean` | `mem_avoids132And312_iff_lrMax_or_lrMin`, `card_avoids132And312`, `bSeq_recurrence`, `bSeq_eq_booleanCatalan`, `example32PermMin`, `example32PermMax` |
| Section 4 (Fig. 4, Theorem 4.1, Example 4.2, Fig. 5) | `Papers/arxiv_2505_18295/LayeredPermutations.lean`, `Papers/arxiv_2505_18295/Avoid231And312.lean` | `IsLayered`, `mem_avoids231And312_iff_isLayered`, `card_avoids231And312`, `fSeq_recurrence`, `fSeq_eq_booleanCatalan`, `example42_perm1`, `example42_perm2`, `example42_preimage1`, `example42_preimage2`, `example42_witnesses` |

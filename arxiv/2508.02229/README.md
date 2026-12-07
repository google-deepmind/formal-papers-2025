# Sequence Reconstruction over Coloring Channels for Protein Identification

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jessica Bariffi, Antonia Wachter-Zeh, and Eitan Yaakobi, *Sequence Reconstruction over Coloring Channels for Protein Identification* (`arXiv:2508.02229v1`).

## Formalization Notes

Formalization notes for Jessica Bariffi, Antonia Wachter-Zeh, and Eitan Yaakobi, *Sequence Reconstruction over Coloring Channels for Protein Identification* (`arXiv:2508.02229v1`).

### 1. Sign discrepancy in Lemma 1 finite-length information rate (`Sections/InfoRate_colorings.tex`, line 13)

- **Source location**: Section III, Lemma 1 (, `Sections/InfoRate_colorings.tex`, line 13).
- **Note**: From $|\mathcal{S}_q^{(n)}(I)| = \frac{c^{n+1} - 1}{c - 1}$, the finite-length information rate $\mathcal{R}_n(q, c, I) = \frac{1}{n}\log_q\bigl(|\mathcal{S}_q^{(n)}(I)|\bigr)$ is printed as
  $$\mathcal{R}_n(q, c, I) = \tfrac{1}{n}\log_q(c^{n+1}-1) + \tfrac{1}{n}\log_q(c - 1),$$
  with a $+$ sign before $\frac{1}{n}\log_q(c - 1)$ instead of a $-$ sign.
- **Counterexample**: Taking $q = 4$, $c = 3$, $n = 1$, and $I = \{0, 1, 2\} \subset \{0, 1, 2, 3\}$ gives $|\mathcal{S}_4^{(1)}(I)| = 4$, so the true information rate is $\mathcal{R}_1(4, 3, I) = \log_4(4) = 1$, whereas the printed expression evaluates to $\log_4(8) + \log_4(2) = \frac{3}{2} + \frac{1}{2} = 2 > 1$. Formalized in `Papers.arxiv_2508_02229.lemma_one_sign_counterexample` (`Papers/arxiv_2508_02229/SingleAndDisjointRate.lean`).
- **Formalization**: Using $\log_q(A / B) = \log_q(A) - \log_q(B)$ for $A = c^{n+1} - 1 > 0$ and $B = c - 1 > 0$ ($c \ge 2$), the identity reads
  $$\mathcal{R}_n(q, c, I) = \frac{1}{n}\log_q(c^{n+1} - 1) - \frac{1}{n}\log_q(c - 1),$$
  proved in `Papers.arxiv_2508_02229.infoRate_single` (`Papers/arxiv_2508_02229/SingleAndDisjointRate.lean`). The asymptotic capacity $\mathcal{C}(q, c, I) = \log_q(c)$ is unaffected.

## Source & Attribution

- **Title**: *Sequence Reconstruction over Coloring Channels for Protein Identification*
- **Author(s)**: Jessica Bariffi, Antonia Wachter-Zeh, Eitan Yaakobi
- **Copyright**: Copyright © 2025 Jessica Bariffi, Antonia Wachter-Zeh, Eitan Yaakobi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02229 (`arXiv:2508.02229v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, propositions, theorems, and corollaries in the compiled LaTeX source (`main_ISIT25.tex` and its included section files) are formalized and proved in Lean 4 under standard Lean axioms, building on `Mathlib`, `TauCeti`, `PaperLib.Combinatorics.SetFamily.CoveringDesign`, `PaperLib.Combinatorics.SetFamily.Schonheim`, and `PaperLib.InformationTheory.Coding.CoveringRate`. One minor sign discrepancy in Lemma 1 (`Sections/InfoRate_colorings.tex`, line 13) is documented with a counterexample and repaired in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2508_02229.lean`](Papers/arxiv_2508_02229/): top-level module importing and re-exporting all modules below.
- [`Papers/arxiv_2508_02229/Defs.lean`](Papers/arxiv_2508_02229/Defs.lean): $c$-colorings $\mathcal{I}(q, c)$, $c$-coloring profiles $\mathbf{I} = (I_1, \ldots, I_t)$, disjoint profiles, $I$-colored subsequences $\mathbf{y}_I(\mathbf{x})$, output sets $\mathcal{S}_q^{(n)}(\mathbf{I})$, unique sequence reconstructibility, joint information rate $\mathcal{R}_n(q, c, \mathbf{I})$, asymptotic capacity $\mathcal{C}(q, c, \mathbf{I})$, extremal thresholds $t_{\min}(q, c)$ and $T_{\min}(q, c)$, binomial entropy bounds, Section I example (`intro_example_subseq`), Example 1 (`example_one_subseq_one`, `example_one_subseq_two`), maximum-capacity consequence (`capacity_eq_one_of_isProfileReconstructible`), and trivial boundary cases ($c = 1$ and $c = q$).
- [`Papers/arxiv_2508_02229/SingleAndDisjointRate.lean`](Papers/arxiv_2508_02229/SingleAndDisjointRate.lean): Lemma 1 (`card_outputSet_single`, `mul_card_outputSet_single`, `card_outputSet_single_eq_div`, `infoRate_single`, `tendsto_infoRate_single`, `capacity_single`, `lemma_one_sign_counterexample`) and Theorem 3 (`card_outputSet_disjoint_of_mul_eq`, `card_outputSet_disjoint_of_mul_lt`, `tendsto_infoRate_disjoint`, `capacity_disjoint`).
- [`Papers/arxiv_2508_02229/TwoColoringCount.lean`](Papers/arxiv_2508_02229/TwoColoringCount.lean): Proposition 1 (`twoColoringProfile`, `isColoringProfile_twoColoringProfile_iff`, `card_outputSet_two_sub_one`, `card_outputSet_two_sub_one_profile`), giving the exact output set cardinality for two distinct $(q - 1)$-colorings.
- [`Papers/arxiv_2508_02229/TwoColoringCapacity.lean`](Papers/arxiv_2508_02229/TwoColoringCapacity.lean): Theorem 2 (`twoColoringOptParam`, `twoColoringCapacityFormula`, `twoColoringCapacityFormula_eq_logb_ratio`, `tendsto_infoRate_two_sub_one`, `capacity_two_sub_one`, `capacity_two_sub_one_pair`) and the large-alphabet limit $\lim_{q \to \infty} \mathcal{C}(q, q-1, (I_1, I_2)) = 1$ (`tendsto_twoColoringCapacityFormula_atTop`, `tendsto_capacity_two_sub_one_atTop`).
- [`Papers/arxiv_2508_02229/MaxCapacity.lean`](Papers/arxiv_2508_02229/MaxCapacity.lean): Theorem 4 (`isProfileReconstructible_iff_pair_covered`, `isProfileReconstructible_iff_distinct_pair_covered`), Definition 1 and Schönheim's lower bound (`isProfileReconstructible_iff_isCoveringDesign`, `minReconstructibleProfileSize_eq_coveringNumber`, `schonheimBound_le_minReconstructibleProfileSize`), Corollary 1 (`minUniversalProfileSize_two_eq`, `minUniversalProfileSize_sub_one_eq`), and Proposition 2 (`minUniversalProfileSize_eq`).
- [Formalization Notes](#formalization-notes): formalization notes and counterexample for the printed sign in Lemma 1.

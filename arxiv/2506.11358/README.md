# Cardinalities in Proofreading (`arXiv:2506.11358`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Martin Klazar's paper *"Cardinalities in proofreading"* (`arXiv:2506.11358v2`, `proofread2.tex`).

## Formalization Notes

1. **Missing factor of $2$ in the two-sided tail bound of Theorem 2.3 (`proofread2.tex`, lines 547–553)**
   - **Note**: In quoting Corollary A.1.7 of N. Alon and J. H. Spencer (*The Probabilistic Method*, 4th ed., 2016, p. 325) for $X_0 = \sum_{i=1}^m X_i$, where $X_1, \dots, X_m$ are independent two-valued real random variables with $\mathrm{Pr}(X_i = 1 - p) = p$ and $\mathrm{Pr}(X_i = -p) = 1 - p$, the statement writes for every real $a > 0$:
     $$\mathrm{Pr}(|X_0| > a) < \exp\left(-\frac{2a^2}{m}\right).$$
     This omits the factor of $2$ required for a two-sided deviation bound; the one-sided bounds $\mathrm{Pr}(X_0 > a) < \exp(-2a^2 / m)$ and $\mathrm{Pr}(X_0 < -a) < \exp(-2a^2 / m)$ combine via the union bound to give $2\exp(-2a^2 / m)$ (which matches Corollary A.1.7 in Alon–Spencer and is the bound actually applied with factor $2$ in Theorem 2.2, lines 518–530).
   - **Counterexample**: For $m = 1$, $p = 1/2$, and $a = 1/10 > 0$, a single fair centered Bernoulli random variable $X_1 \in \{1/2, -1/2\}$ satisfies $|X_0| = 1/2 > 1/10$ with probability $1$, whereas $\exp(-2(1/10)^2 / 1) = \exp(-1/50) < 1$. Formalized in `Papers.arxiv_2506_11358.thm_corInPM_counterexample` (`Papers/arxiv_2506_11358/Errata.lean`).
   - **Formalized statement**: Formalized in `Papers.arxiv_2506_11358.alonSpencer_cor_A_1_7` (`Papers/arxiv_2506_11358/LargeDeviations.lean`) as the strict two-sided upper bound $\mathrm{Pr}(|X_0| > a) < 2\exp(-2a^2 / m)$.

## Source & Attribution

- **Title**: *Cardinalities in proofreading*
- **Author(s)**: Martin Klazar
- **Copyright**: Copyright © 2026 Martin Klazar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11358 (`arXiv:2506.11358v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, and corollaries of the compiled preprint (`proofread2.tex`), proved completely under standard Lean axioms:

1. **Discrete $(p, n)$- and $(p, q, n)$-proofreader models** (`Proofreaders.lean`): constructs the lexicographic enumeration of $[l]^n$ (`lexTupleEquiv`), the canonical $(p, n)$-proofreader $\mathcal{P} = (P, \overline{s})$ for $p \in (0, 1] \cap \mathbb{Q}$ (`canonicalProofreader`), and the paired $(p, q, n)$-proofreaders $\mathcal{R} = (P, \overline{S})$ (`canonicalTwoProofreaders`), establishing exact single-proofreader detection frequencies $p^{|I|}$ (`prop_runs`) and marginal/joint detection frequencies $p^{|I|}$, $q^{|I|}$, and $(pq)^{|I|}$ (`prop_twoProof_fst`, `prop_twoProof_snd`, `prop_twoProof_both`).
2. **Large-deviation concentration bounds** (`LargeDeviations.lean`): constructs the finite uniform probability space $\mathrm{PS}(MN)$ (`uniformFinMeasure`), proves mutual independence (`ProbabilityTheory.iIndepSet`) of the coordinatewise detection events $A_i$, $A'_i$, and $C_i$, deduces the two-sided Hoeffding–Chernoff concentration inequality (`alonSpencer_cor_A_1_7`, restoring the factor of `2` omitted in Theorem 2.3; see `## Formalization Notes`), proves the cylinder large-deviation bounds (`largeDeviation_A`, `largeDeviation_A'`, `largeDeviation_C`), and derives concentration of detected error counts around $pm$, $qm$, and $pqm$ (`concentration_first_proofreader`, `concentration_second_proofreader`, `concentration_joint_proofreaders`).
3. **Pólya's error-count approximation theorem and corollaries** (`MainTheorem.lean`): defines Pólya's estimator $\frac{\|P(\overline{s}, \overline{t})\| \cdot \|P(\overline{u}, \overline{t})\|}{\|P(\overline{s}, P(\overline{u}, \overline{t}))\|}$ (returning `⊤` / $+\infty$ when the denominator vanishes) and proves the finite-sample accuracy bound (`polya_proofreading_bound`) together with its sublinear (`polya_proofreading_cor_sublinear`, `polya_proofreading_cor_sublinear_tendsto`) and linear (`polya_proofreading_cor_linear`, `polya_proofreading_cor_linear_tendsto`) asymptotic corollaries.
4. **Counterexample and intended-domain non-vacuity** (`Errata.lean`):
   - Gives a compiling counterexample (`thm_corInPM_counterexample`) for the omitted factor of `2` in Theorem 2.3.
   - Verifies a concrete nontrivial witness (`polya_proofreading_nontrivial_witness`) for Theorem 1.5 achieving a strictly positive lower bound.

## Module & Source Mapping

| Source item (`proofread2.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Definition 1.1 | `lexTuple`, `lexTupleEquiv`, `Proofreader`, `canonicalProofreader` | `Papers/arxiv_2506_11358/Proofreaders.lean` |
| Proposition 1.2 | `prop_runs` | `Papers/arxiv_2506_11358/Proofreaders.lean` |
| Definition 1.3 | `TwoProofreaders`, `canonicalTwoProofreaders` | `Papers/arxiv_2506_11358/Proofreaders.lean` |
| Proposition 1.4 | `prop_twoProof_fst`, `prop_twoProof_snd`, `prop_twoProof_both` | `Papers/arxiv_2506_11358/Proofreaders.lean` |
| Theorem 1.5 | `polyaConst`, `polyaApprox`, `polyaApproxWithin`, `polya_proofreading_bound` | `Papers/arxiv_2506_11358/MainTheorem.lean` |
| Corollary 1.6 | `polya_proofreading_cor_sublinear`, `polya_proofreading_cor_sublinear_tendsto` | `Papers/arxiv_2506_11358/MainTheorem.lean` |
| Corollary 1.7 | `polya_proofreading_cor_linear`, `polya_proofreading_cor_linear_tendsto` | `Papers/arxiv_2506_11358/MainTheorem.lean` |
| Proposition 2.1 | `concentration_first_proofreader`, `concentration_second_proofreader`, `concentration_joint_proofreaders` | `Papers/arxiv_2506_11358/LargeDeviations.lean` |
| Theorem 2.2 | `largeDeviation_A`, `largeDeviation_A'`, `largeDeviation_C` | `Papers/arxiv_2506_11358/LargeDeviations.lean` |
| Theorem 2.3 (repaired) | `alonSpencer_cor_A_1_7` | `Papers/arxiv_2506_11358/LargeDeviations.lean` |
| Theorem 2.3 (counterexample) | `thm_corInPM_counterexample` | `Papers/arxiv_2506_11358/Errata.lean` |
| Theorem 1.5 (nontrivial witness) | `polya_proofreading_nontrivial_witness` | `Papers/arxiv_2506_11358/Errata.lean` |

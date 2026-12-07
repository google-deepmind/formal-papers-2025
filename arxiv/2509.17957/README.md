# On the Variational Costs of Changing Our Minds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the motivated variational belief-updating framework and analytical results of David Hyland and Mahault Albarracin (`arXiv:2509.17957v1`).

## Source & Attribution

- **Title**: *On the Variational Costs of Changing Our Minds*
- **Author(s)**: David Hyland, Mahault Albarracin
- **Copyright**: Copyright © 2025 David Hyland, Mahault Albarracin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17957 (`arXiv:2509.17957v1`); arXiv cs.AI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in `Papers/arxiv_2509_17957/` are formalized in `namespace Papers.arxiv_2509_17957` on canonical discrete probability and information-theoretic carriers (`ProbabilityTheory.IsProbDist`, `ProbabilityTheory.binaryPrior`, `InformationTheory.discreteKLDiv`, `InformationTheory.pmfShannonEntropyReal`, and `Finset.softmax`/`Finset.logSumExp`) and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

The formalization covers all analytical definitions, equations, and mathematical derivations in Section 3, Section 4, and Appendix A of `arXiv:2509.17957v1`:
- Equivalence of the accuracy-complexity and energy-entropy decompositions of variational free energy (`Eqs. 1–2`), expected free energy (`Eq. 3`), the motivated variational belief-updating objective (`Eq. 4`), linear-combination belief utility (`Eq. 5`), linear affective utility (`Eq. 7`), and recovery of standard variational free energy when affective utility is constant and $\alpha = \lambda = 1$.
- General monotone comparative statics showing that Kullback–Leibler revision cost $D_{\mathrm{KL}}[q \,\|\, p]$ is antitone in conservatism $\lambda$ and expected log-likelihood $\mathbb{E}_q[\log p(o \mid s)]$ is monotone in likelihood weight $\alpha$.
- Appendix A's closed-form optimal variational posterior $q^\star(s)$ (`Eqs. 8–13`) for linear affective utility when $\lambda > 0$, including coordinate partial differentiation (`HasDerivAt`/`deriv`) of the augmented Lagrangian $\mathcal{L}(q, o, \eta)$, derivation of $q^\star$ and $\eta$ from first-order stationarity, the exact variational identity $\mathcal{F}[q, o] = \lambda \log Z(o) - \lambda D_{\mathrm{KL}}[q \,\|\, q^\star]$, strict global optimality and uniqueness on the probability simplex, exact recovery of Bayes' rule under constant valence and $\alpha = \lambda > 0$, and asymptotic convergence $q^\star_\lambda \to p$ as $\lambda \to +\infty$.
- Analytical characterizations of the three two-state (Bernoulli) regimes in Section 4: closed-form logistic sigmoid posterior and comparative statics in evidence strength, valence, and conservatism (`Section 4.1`); strict dominance versus unique threshold switching both for fixed posteriors and for $\lambda$-dependent optimal posteriors $q^\star(\lambda)$ and optimal objective value $V(\lambda) = \lambda \log Z(\lambda)$ via the envelope derivative $V'(\lambda) = -D_{\mathrm{KL}}[q^\star_\lambda \,\|\, p]$ (`Section 4.2`, `Figure 4`); and persistent attitude polarization with convergence as $\lambda \to +\infty$ or $\alpha \to +\infty$ (`Section 4.3`).

Empirical simulation plots in Section 4 (`Figures 3–7`) are not reproduced as numerical tables; instead, the exact symbolic formulas and qualitative comparative statics governing those landscapes are proved analytically.

## Module Map

- [`Papers/arxiv_2509_17957/Model.lean`](Papers/arxiv_2509_17957/Model.lean) — Variational free energy decompositions, expected free energy, motivated variational objective, linear belief utility, VFE recovery, and general comparative statics.
- [`Papers/arxiv_2509_17957/OptimalUpdate.lean`](Papers/arxiv_2509_17957/OptimalUpdate.lean) — Closed-form optimal posterior $q^\star(s)$ for linear affective utility, augmented Lagrangian differentiation and stationarity derivation, exact variational identity, global simplex optimality and uniqueness, Bayes' rule recovery, and infinite-conservatism limit.
- [`Papers/arxiv_2509_17957/TwoStateDynamics.lean`](Papers/arxiv_2509_17957/TwoStateDynamics.lean) — Two-state Bernoulli logistic characterization, comparative statics, fixed-posterior and $\lambda$-dependent optimal-value evidence-selection dominance vs. unique threshold switching, and attitude polarization and convergence.

## Formalization Notes

- `arXiv:2509.17957v1` presents its theory via equations and prose derivations without numbered theorem environments. Every analytical identity, Appendix A derivation, and qualitative regime property in Sections 3, 4, and Appendix A is stated and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- In Appendix A (`main.tex` lines 248–249), the introductory sentence refers to "minimises"/"minimised" before explicitly writing "We maximise (6)" on line 265; the formalization maximizes $\mathcal{F}[q, o]$ consistently with Eq. (4), Eq. (6), and the rest of Appendix A.
- In Section 4.2 (`Figure 4`), `evidenceSelection_dominance` and `evidenceSelection_unique_threshold` capture the fixed-posterior / pointwise utility-vs-KL trade-off, while `hasDerivAt_optimalValue`, `optimalValue_lt_of_optimalPosterior_dominance`, `optimalValue_evidenceSelection_dominance`, `optimalValue_evidenceSelection_crossover`, and `optimalValue_evidenceSelection_unique_threshold` formalize the $\lambda$-dependent optimal-posterior curves $V_A(\lambda), V_B(\lambda)$ plotted in Figure 4.

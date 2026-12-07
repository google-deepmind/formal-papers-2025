# Statistical Comparison of Hidden Markov Models via Fragment Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Carlos M. Hernandez-Suarez and Osval A. Montesinos-López, *Statistical Comparison of Hidden Markov Models via Fragment Analysis* (`arXiv:2504.21046v1`).

## Source & Attribution

- **Title**: *Statistical comparison of Hidden Markov Models via Fragment Analysis*
- **Author(s)**: Carlos M. Hernandez-Suarez, Osval A. Montesinos-López
- **Copyright**: Copyright © 2025 Carlos M. Hernandez-Suarez, Osval A. Montesinos-López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21046 (`arXiv:2504.21046v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All theorems are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The mathematical formulation models finite hidden state spaces and finite observation alphabets (`Fintype κ`), matching Sections 2–5 and Appendix A (while noting that the concluding remark in Section 6 on unbounded Poisson emission matrices is outside the finite-alphabet matrix formalization).

- **Reusable Hidden Markov Model Theory (`PaperLib.Probability.MarkovChain.HiddenMarkov`)**: forward step matrices $M(y) = P\,\mathrm{Diag}(S(\cdot, y))$, forward state recursion, path-marginal trajectory factorization, nonnegativity and normalization over $|\kappa|^r$ fragments, induced probability mass functions on fragments, expected fragment likelihood $\mu(M_0, M_1; r) = \sum_{s \in \kappa^r} l_0(s) l_1(s)$, coincidence probability of two independent length-$r$ fragment realizations, and Cauchy–Schwarz inequality.
- **Kronecker & Moment Algebra (`Papers.arxiv_2504_21046.Defs`, `Papers.arxiv_2504_21046.Kronecker`)**: binary Kronecker product representation $\mu_j(r) = (\pi_0 \otimes \pi_j)^\top \left(\sum_{m \in \kappa} M_0(m) \otimes M_j(m)\right)^r \mathbf{1} = (\pi_0 \otimes \pi_j)^\top W_j^r \mathbf{1}$ with $W_j = (P_0 \otimes P_j)\,\mathrm{Diag}(\mathrm{vec}(S_j S_0^\top))$, triple Kronecker product formula for the second moment $\mu_{12}^{(2)}(r)$, and central variance identity $\sigma_{12}^2(r) = \mu_{12}^{(2)}(r) - (\mu_{12}(r))^2$.
- **Asymptotic Normality & Spectral Rate (`Papers.arxiv_2504_21046.Asymptotics`)**: unbiasedness and variance of the $k$-fragment sample mean $\bar{d}_k$, Central Limit Theorem for $\bar{d}_k$ under independent fragment sampling from `hmmFragmentPMF`, consistency of the sample variance $\hat{S}_d^2(k)$ and asymptotic standard normality of the Studentized $Z$-statistic $Z(k) = \bar{d}_k / (\hat{S}_d(k) / \sqrt{k})$ under $H_0 : \mu_1(r) = \mu_2(r)$, exponential growth/decay governed by the spectral radius `Matrix.perronRoot` of $W_j$, and existence of a dominance threshold $r^*$ whenever $\rho(W_1) > \rho(W_2)$ with $W_1$ primitive and $\pi_0, \pi_1 > 0$.
- **Appendix Candidate Models (`Papers.arxiv_2504_21046.AppendixModels`)**: exact rational and real-valued verification of the three-state and four-state transition and emission matrices in Appendix A.1 and A.2 (together with row-normalized stochastic counterparts accounting for six-decimal printed rounding in the Appendix tables). Empirical Python/Excel simulations on the Kaggle ozone dataset in Section 5 (`Tables 1–2` and `Figure 1`) are empirical numerical experiments outside the deductive theorem scope.

## Module Map

- `Papers/arxiv_2504_21046.lean`: top-level module re-exporting all formalization submodules.
- `Papers/arxiv_2504_21046/Defs.lean`: Kronecker operators, emission overlap Gram matrices, difference moments, and sample $Z$-statistics.
- `Papers/arxiv_2504_21046/Kronecker.lean`: Kronecker and triple-Kronecker identities.
- `Papers/arxiv_2504_21046/Asymptotics.lean`: CLT, Studentized $Z$-test asymptotics, spectral radius asymptotics, and threshold $r^*$ dominance.
- `Papers/arxiv_2504_21046/AppendixModels.lean`: verification of Appendix A.1 and A.2 matrices.
- `## Formalization Notes`: statement discrepancy log.

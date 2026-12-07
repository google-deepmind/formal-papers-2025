# Information Efficiency of Scientific Automation (`arXiv:2511.15671v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Information Efficiency of Scientific Automation*
- **Author(s)**: Mihir Rao
- **Copyright**: Copyright © 2025 Mihir Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15671 (`arXiv:2511.15671v1`); arXiv cs.IT / math.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, thermodynamic and information-theoretic bounds, partitioning limits, and regime analyses in Mihir Rao, *Information Efficiency of Scientific Automation* (`arXiv:2511.15671v1`, Sections 2–6), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations are scoped inside `namespace Papers.arxiv_2511_15671` and built directly on discrete probability spaces, conditional measures (`ProbabilityTheory.cond`), Shannon entropy, conditional entropy, and conditional mutual information (`InformationTheory.shannonEntropyRVReal`, `InformationTheory.condEntropyRVReal`, `InformationTheory.condMutualInfoRVReal`).

## Module Map

| Module | Paper Section | Main Formalized Content |
|:--- |:--- |:--- |
| [`MeasureUpdateErase.lean`](Papers/arxiv_2511_15671/MeasureUpdateErase.lean) | Section 2 (*Measure–Update–Erase Cycles*) | Sequential Bayesian history `prefixSeq`, per-round mutual information `roundMutualInfo`, adapted control policies `IsAdaptedControls`, chain-rule telescoping $I_{1:\tau} = H(\Theta_0) - H(\Theta_0 \mid Y_{1:\tau}, U_{1:\tau}) \le H(\Theta_0)$, Sagawa–Ueda and Landauer work lower bounds, compression monotonicity, and the efficiency upper bound $\eta_\tau \le \sum_t I_t / \sum_t (I_t + H(Y_t)) \le 1$ with equality characterization. |
| [`FiniteBudget.lean`](Papers/arxiv_2511_15671/FiniteBudget.lean) | Section 3 (*Learning Under a Finite Work Budget*) | Average per-round work $\langle W_t \rangle = W_{\mathrm{tot}} / \tau$, finite-budget information bound $I_{1:\tau} \le \min\{H(\Theta_0), \beta W_{\mathrm{tot}} - \sum_t H(Y_t)\}$, unpartitioned efficiency bound `unpartitionedEfficiencyBound`, and prior-limited vs. budget-limited regime characterizations. |
| [`FederatedPartition.lean`](Papers/arxiv_2511_15671/FederatedPartition.lean) | Section 4 (*Partitioning the Environment*) | Discrete subdomain partition variable $K$, prior masses $p_i = \Pr[K = i]$, conditional measures `condMeasureSubdomain`, grouping law $H_{\mathrm{fed}} = H(\Theta_0 \mid K) = \sum_i p_i H(\Theta_0^{(i)})$, per-subdomain bound, federated efficiency upper bound $\eta_\tau^{(\mathrm{fed})}$, and strict entropic reduction $H_{\mathrm{fed}} = H_{\mathrm{gen}} - I(\Theta_0; K) < H_{\mathrm{gen}}$ iff $I(\Theta_0; K) > 0$. |
| [`PartitionLimits.lean`](Papers/arxiv_2511_15671/PartitionLimits.lean) | Section 5 (*Strategies at the Limits of K-Partitions*) | Concentrated partition priors `IsConcentratedPartition`, recovery of the generalist ($N = 1$ or $p_{i_0} = 1$) and single-domain specialist ($p_{i^\star} = 1$) strategies and efficiency bounds, three-strategy prior entropy ordering $H_{\mathrm{spec}} \le H_{\mathrm{fed}} \le H_{\mathrm{gen}}$, and an explicit non-vacuity witness on an informative binary partition. |
| [`ToyScreening.lean`](Papers/arxiv_2511_15671/ToyScreening.lean) | Section 6 (*Numerical Screening of Information–Work Efficiency*) | Dimensionless budget $\omega = \beta W_{\mathrm{tot}} / H_{\mathrm{gen}}$, toy efficiency law $\eta^{(\mathrm{str})}(\omega) = \min\{c_{\mathrm{str}}/\omega, 1/(1 + \alpha_{\mathrm{str}})\}$, federated compression $c_{\mathrm{fed}}(N) = c_{\min} + (1 - c_{\min})/N^\gamma$ with monotonicity and $\lim_{N \to \infty} c_{\mathrm{fed}}(N) = c_{\min}$, symmetric-regime ordering $\eta_{\mathrm{gen}} \ge \eta_{\mathrm{fed}} \ge \eta_{\mathrm{spec}}$, asymmetric-regime $\Delta\eta = 0$ phase boundaries, and simultaneous federated dominance over both generalist and specialist architectures. |

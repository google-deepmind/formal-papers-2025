# Local Information-Theoretic Security via Euclidean Geometry (`arXiv:2510.13661v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Emmanouil M. Athanasakos, Nicholas Kalouptsidis, and Hariprasad
Manjunath**, *Local Information-Theoretic Security via Euclidean Geometry*, `arXiv:2510.13661v2`
(2026).

## Source & Attribution

- **Title**: *Local Information-Theoretic Security via Euclidean Geometry*
- **Author(s)**: Emmanouil M. Athanasakos, Nicholas Kalouptsidis, Hariprasad Manjunath
- **Copyright**: Copyright © 2026 Emmanouil M. Athanasakos, Nicholas Kalouptsidis, Hariprasad Manjunath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13661 (`arXiv:2510.13661v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Namespace**: All declarations live in `namespace Papers.arxiv_2510_13661` and are exported by
  `Papers/arxiv_2510_13661.lean`.
- **Formalization scope & disclosures**: All well-posed definitions, optimization problems,
  assumptions, lemmas, propositions, upstream and independent theorems, and analytical BSWC
  derivations in `arXiv:2510.13661v2` (`ath_SIC_EIT_v12.tex`) are formalized under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), together with standard-Lean-axioms disproof
  theorems and repaired minimization/SDP/commuting formulations for three interrelated
  dual-formulation statements in Section V and Section VII-B (Theorem 8, Theorem 10, and Remark 3)
  that do not hold as written (see `## Formalization Notes` below; the flawed `max`-sense and
  non-commuting diagonal-LP claims of Theorem 8, Theorem 10, and Remark 3 are refuted by explicit
  counterexamples rather than proved as true statements, while their exact repaired formulations and
  all downstream results are formalized). Purely numerical simulation curves (Section VI-A) and
  solver tables (Appendix N) are not mathematical theorem statements, while their structural claims
  (binary-input 1D reduction, BSWC analytical formulas, perfect-secrecy dichotomy, KKT overlap
  identity, LP vertex attainment, and finite-support invariance for $|\mathcal{U}| \ge 2$) are
  proved analytically.
- **Conventions**: Mutual information (`InformationTheory.channelMutualInfoNat`,
  `InformationTheory.pmfMutualInfo`) and KL divergence (`InformationTheory.discreteKLDiv`) are
  expressed in natural logarithms (nats), matching the paper's Taylor expansion
  $\log(1 + z) = z - z^2/2 + O(z^3)$ in Appendix A (`ath_SIC_EIT_v12.tex:1216`) and bridged to
  `InformationTheory.channelMutualInfo` and `InformationTheory.mutualInfo`.

## Formalization Notes

Three interrelated dual-formulation statements in Section V and Section VII-B
(`ath_SIC_EIT_v12.tex:837-899`, `1081-1086`, and Appendices E and G) of `arXiv:2510.13661v2` do
not hold as written under the paper's standing hypotheses and are refuted by concrete
finite-alphabet discrete memoryless wiretap channel counterexamples in
`Papers/arxiv_2510_13661/Counterexamples.lean`, accompanied by exact repaired theorems across
`DualityAndKKT.lean`, `CapacityRegimes.lean`, and `CommutingChannels.lean`:

1. **Dual optimization sense (`min` vs. `max`) in Theorem 8, Theorem 10, and Remark 3**
   (`ath_SIC_EIT_v12.tex:837-847, 876-896, 1081-1086`, Appendices E and G):
   - Theorem 8 writes the dual optimization for $(\rho^*, \nu^*)$ as
     $\max_{\rho, \nu \ge 0} (\rho R + \nu \Theta)$ subject to $\rho + \nu \lambda_j \ge d_j
     \lambda_j$ and $\rho R + \nu \Theta \le C_{\max} = \lambda_{\max}^{\perp}(V) R$, and Theorem 10
     and Remark 3 correspondingly write $C_{\mathrm{SIC}} = \max\{C_R, C_\Theta, C_{\mathrm{inter}}\}$.
   - Because Problem 2 (the EIT-approximated SIC problem) is a primal maximization problem, its
     Lagrangian dual minimizes $\rho R + \nu \Theta$ over dual-feasible $(\rho, \nu) \ge 0$ (matching
     Appendix C `ath_SIC_EIT_v12.tex:1418`, "$g^* = \min g$", Section VI-B2
     `ath_SIC_EIT_v12.tex:1006`, "$C_{\mathrm{SIC}} = \min(C_{\mathrm{R-dom}},
     C_{\Theta\text{-dom}})$", and Appendix I `ath_SIC_EIT_v12.tex:1759-1772`). Under maximization
     with cap $C_{\max} = \lambda_{\max}^{\perp}(V) R$, the feasible point $(\lambda_{\max}^{\perp}(V),
     0)$ always achieves $C_{\max}$ regardless of $\Theta > 0$.
   - On the uniform-input BSWC (`bswcBobChannel` = $\mathrm{BSC}(1/10)$, `bswcEveChannel` =
     $\mathrm{BSC}(1/4)$, $R = 1/2$, $\Theta = 1/20$), all standing positivity,
     positive-definiteness, and strict Lemma 9 feasibility hypotheses hold
     (`bswc_standing_hypotheses`, `bswc_maxEig_and_feasibility_ineq`), and $C_{\mathrm{SIC}} =
     16/125$ (`bswc_approxLocalSecrecyCapacity_eq`), whereas for *every* $\Lambda$-unit generalized
     eigenbasis the `max`-LP supremum and `max{C_R, C_\Theta, C_inter}` both evaluate to $8/25 \neq
     16/125$ (`Papers.arxiv_2510_13661.bswc_max_boundedLP_ne_approxLocalSecrecyCapacity`,
     `Papers.arxiv_2510_13661.bswc_max_boundedLP_ne_for_any_genEigenBasis`,
     `Papers.arxiv_2510_13661.bswc_max_regimes_ne_approxLocalSecrecyCapacity`).
2. **Non-commuting LMI vs. diagonal generalized-eigenvector LP constraints** (Theorem 8,
   `ath_SIC_EIT_v12.tex:837-847`, and Appendix E, `ath_SIC_EIT_v12.tex:1506-1518`):
   - Appendix E transforms $-V + \rho I + \nu \Lambda \succeq_{\mathcal{S}^{\perp}} 0$ via
     $\mathbf{L} = \Lambda^{-1/2}|_{\mathcal{S}^{\perp}} \mathbf{z}$ into $\mathbf{z}^{\mathsf{T}}
     (\rho \Lambda^{-1} + \nu I - \tilde{V})\mathbf{z} \ge 0$ and tests only on the orthonormal
     eigenvectors $\mathbf{q}_j$ of $\tilde{V} = \Lambda^{-1/2} V \Lambda^{-1/2}$. When $V$ and
     $\Lambda$ do not commute on $\mathcal{S}^{\perp}$, $\Lambda^{-1}|_{\mathcal{S}^{\perp}}$ has
     off-diagonal entries in the $\{\mathbf{q}_j\}$ basis, so diagonal nonnegativity is necessary
     but not sufficient for positive semidefiniteness when $\rho > 0$.
   - On `Fin 3` with uniform input and strictly positive symmetric doubly stochastic channels
     `ncBobChannel` and `ncEveChannel` at $R = 1, \Theta = 421/3136$, all standing hypotheses hold
     and $V \Lambda \neq \Lambda V$ (`nc_channels_marginals_and_noncommute`,
     `nc_isPosDefOnPerturb_eve`, `nc_maxEig_and_feasibility_ineq`), yet for *every*
     $\Lambda$-orthonormal generalized eigenbasis of $(V, \Lambda)$ on $\mathcal{S}^{\perp}$, the
     pair $(\rho, \nu) = (49/304, 0)$ satisfies every diagonal LP constraint while violating the
     dual SDP LMI and giving $\mathrm{lpMinOpt} \le 49/304 < 169/784 \le C_{\mathrm{SIC}}$
     (`Papers.arxiv_2510_13661.nc_diagLP_not_sdpDualFeasible`,
     `Papers.arxiv_2510_13661.nc_diagLP_basis_independent_and_capacity_gap`).
3. **Repaired theorems formalized**:
   - Exact 2-variable SDP minimization duality for general (possibly non-commuting) channels:
     `Papers.arxiv_2510_13661.exists_sdpDual_attained_eq_mixOpt` and
     `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_eq_sdpDualOpt` (`DualityAndKKT.lean`).
   - Exact diagonal LP minimization and piecewise regime minimum $\min\{C_R, C_\Theta,
     C_{\mathrm{inter}}\}$ in the commuting case (Section V-E Theorem 11):
     `Papers.arxiv_2510_13661.lpMinOpt_eq_min_regimes`,
     `Papers.arxiv_2510_13661.lpMinOpt_eq_min_of_inter_empty` (`CapacityRegimes.lean`), and
     `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_eq_min_regimes_of_commute`,
     `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_eq_min_of_inter_empty_of_commute`
     (`CommutingChannels.lean`).
4. **Downstream results not formalized**:
   - None beyond the un-repaired `max`-sense and non-commuting diagonal-LP claims refuted by
     `Papers.arxiv_2510_13661.bswc_max_boundedLP_ne_approxLocalSecrecyCapacity`,
     `Papers.arxiv_2510_13661.nc_diagLP_not_sdpDualFeasible`, and
     `Papers.arxiv_2510_13661.bswc_max_regimes_ne_approxLocalSecrecyCapacity` (all subsequent results
     in Sections V–VII and Appendices C–M hold under the repaired 2-variable SDP dual and commuting
     diagonal-LP minimization formulations and are formalized in full).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_13661/Defs.lean` | Discrete-channel composition, natural-log mutual information (`InformationTheory.channelMutualInfoNat`, `InformationTheory.pmfMutualInfo`), Problem 1 (`IsSICFeasible`, `sicOptUtility`), PUT problem (`IsPUTFeasible`), EIT perturbation subspace $\mathcal{S}^{\perp}$, Divergence Transfer Matrix $B_{Y\mid X}$ and Gram matrix $V = B_{Y\mid X}^{\mathsf{T}} B_{Y\mid X}$, Problem 2 (`IsEITSICFeasible`, `eitOptValue`, `approxLocalSecrecyCapacity`), Assumption 1 (`IsPosDefOnPerturb`), exact dual SDP (`IsSDPDualFeasible`, `sdpDualOpt`), and secret contraction coefficients (`secretLocalContractionCoeff`, `secretGlobalContractionCoeff`). |
| `Papers/arxiv_2510_13661/SICProblem.lean` | Data Processing Inequality and Remark 1 (Section II-B), Lemma 1 (rate caps, compactness/Weierstrass attainment of $I^*(R, \Theta)$, monotonicity in $R$ and $\Theta$), Bayes channel inversion, exact SIC–PUT equivalence (Definition 1, `putOptUtility_eq_sicOptUtility`), and convexity of mutual information in $P_{X\mid U}$. |
| `Papers/arxiv_2510_13661/EITApproximation.lean` | Locally perturbed PMFs and channels, Remark 2 (Section IV-B), second-order KL Taylor expansion $D_{\mathrm{KL}}(Q_X \Vert P_X) = \frac{\epsilon^2}{2}\|\mathbf{L}_X\|^2 + O(\epsilon^3)$, Lemmas 2–4 (Appendix A), and positive homogeneity / $\epsilon$-invariance of Problem 2. |
| `Papers/arxiv_2510_13661/DualityAndKKT.lean` | Weak and strong 2-variable SDP duality via convex cone separation, rank-1 primal attainment, Proposition 6 (Appendix C), Theorem 5 (Appendix B), and Theorem 7 (Appendix D) + repaired Theorem 8 ($C_{\mathrm{SIC}} = \rho^* R + \nu^* \Theta = \mathrm{sdpDualOpt}$). |
| `Papers/arxiv_2510_13661/GeneralizedEigenproblem.lean` | Dimension $|\mathcal{X}| - 1$ of $\mathcal{S}^{\perp}$, simultaneous congruence diagonalization of $(V, \Lambda)$ on $\mathcal{S}^{\perp}$, Theorem 12 (Appendix J: $\eta_{\mathrm{loc}}^{\mathrm{sec}} = d_{\max}^{\perp}(V, \Lambda)$), and Lemma 9 (Appendix F Farkas-lemma proof). |
| `Papers/arxiv_2510_13661/CapacityRegimes.lean` | Vertex attainment of the 2-variable diagonal multiplier LP (`exists_lpMinOpt_attained_at_vertex`) and repaired Theorem 10 (Appendix G: `lpMinOpt_eq_min_regimes` across rate-dominant, leakage-dominant, and interior intersection vertices). |
| `Papers/arxiv_2510_13661/CommutingChannels.lean` | Theorem 11 (Appendix H): simultaneous orthonormal eigenbasis for commuting $V$ and $\Lambda$, equivalence of the dual SDP LMI and diagonal LP, repaired Remark 3 (Section VII-B), active-mode KKT equation $(d_V)_j = \rho^* + \nu^* (d_\Lambda)_j$, and primal modal energy-allocation LP. |
| `Papers/arxiv_2510_13661/ContractionCoefficients.lean` | Standard and secret local contraction coefficients (Section VII-A), Lemma 13 (Appendix K), Theorem 14 (Appendix L), non-asymptotic KL–$\chi^2$ bounds (`InformationTheory.UnifiedDiv.chiSqDivFinite`), and Lemma 15 (Appendix M: $\eta_{\mathrm{loc}}^{\mathrm{sec}} \le \eta_{\mathrm{glo}}^{\mathrm{sec}} \le \frac{2}{P_{\min}} \eta_{\mathrm{loc}}^{\mathrm{sec}}$). |
| `Papers/arxiv_2510_13661/BinaryWiretapChannel.lean` | Section VI-B and Appendix I: general binary-input ($|\mathcal{X}| = 2$) 1D reduction and automatic commutativity, BSWC eigenvalues $(1 - 2p)^2$ and $(1 - 2q)^2$, piecewise closed-form $C_{\mathrm{SIC}}(R, \Theta)$, lower-envelope identity $\min(C_{R\text{-dom}}, C_{\Theta\text{-dom}})$, perfect-secrecy ($\Theta \to 0$) dichotomy ($q \neq 1/2$ vs. $q = 1/2$), and explicit KKT multiplier verification. |
| `Papers/arxiv_2510_13661/Counterexamples.lean` | Concrete finite-alphabet DM-WTC counterexamples (`bswc_max_boundedLP_ne_for_any_genEigenBasis`, `bswc_max_regimes_ne_approxLocalSecrecyCapacity`, `nc_diagLP_not_sdpDualFeasible`, `nc_diagLP_basis_independent_and_capacity_gap`) and a 3-symbol commuting interior-regime witness (`comm_interior_regime_strict_witness`). |

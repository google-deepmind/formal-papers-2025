# Critical Lack of Equilibrium in Stochastic Kinetic Proofreading (`arXiv:2508.19983v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic proofreading* (`arXiv:2508.19983v1`, staged source bundle version `2` per `00README.json`; compiled source `main.tex`).

## Scope

- **Refuted Claims (Upfront Disclosure)**: Three half-line asymptotic statements in Section 5 of `main.tex` (Theorem 5.9 Item 2, Eq. (5.27) at lines 1499–1502; and Theorem 5.10 Items 1–2, Eqs. (5.32)–(5.33) at lines 1647–1654) are mathematically false as written under the paper's standing hypotheses. We commit public, `0-sorry`, standard-Lean-axioms disproof theorems (`Papers.arxiv_2508_19983.halfLine_supercrit_item2_refuted`, `Papers.arxiv_2508_19983.halfLine_crit_item1_refuted`, and `Papers.arxiv_2508_19983.halfLine_crit_item2_refuted`) together with standing-hypothesis non-vacuity witnesses (`Papers.arxiv_2508_19983.halfLine_crit_item1_hypotheses_nonvacuous` and `Papers.arxiv_2508_19983.halfLine_standing_hypotheses_nonvacuous`), omit conditional proofs of the verbatim refuted claims, prove the repaired half-line asymptotics directly, and formalize all sound Sections 2–8 results unconditionally (the Section 6–8 results do not depend on those three Section 5 claims). See [Formalization Notes](#formalization-notes) for exact citations and local repairs.
- **Figures & Non-Deductive Heuristic Sections**: Figures 1–2 (`delta_c.pdf`, `Example_FL_20.pdf` in `main.tex:414-420, 457-464`) are illustrative numerical plots containing no definitions or theorem statements; their Figure 2 parameter regimes are proved as concrete witnesses (`subcritical_witness_fig2`, `supercritical_witness_fig2`). Section 4 develops formal matched asymptotic expansions (reproducing `C₁`, `C₂`, and `HasStrongDiscrimination` for the formal response probability), Section 7 derives continuum renewal PDEs and scaling limits (including the steady-state analysis and mass-balance laws), Section 8.1 formalizes exact discrete steady states for the $\Delta$-dependent detachment model (replacing the heuristic WKB sketch with rigorous truncation limits and asymptotics), and Section 9 (*Conclusions and open problems*, `main.tex:2180-2233`) contains only prose discussion.

## Source & Attribution

- **Title**: *Critical lack of equilibrium in stochastic kinetic proofreading*
- **Author(s)**: E. Franco, J. J. L. Velázquez
- **Copyright**: Copyright © 2025 E. Franco, J. J. L. Velázquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19983 (`arXiv:2508.19983v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Architecture

All modules reside inside `namespace Papers.arxiv_2508_19983` and build directly on `Mathlib` and shared `PaperLib` foundations (`PaperLib.Analysis.ODE.Compartmental`, `PaperLib.Analysis.LaplaceTransform.{BromwichHalfPlane,BromwichRieszKernel,LerchLaplaceUniqueness}`, `PaperLib.Analysis.Complex.HardySpace.HalfPlane`):

| Module | Paper Section(s) | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2508_19983.lean` | Root umbrella | Re-exports all 24 leaf modules |
| `Parameters.lean` | Sec 2.1–2.3, 4.3 | Rates, Wegscheider ratio $e^\Delta$, $\varphi$, $\Delta_c$, $\psi_\Delta$, $\lambda_\Delta$, `HasStrongDiscrimination`, limits, Fig. 2 witnesses |
| `ReservoirCompletion.lean` | Sec 3.1–3.2 | ATP/ADP/P enlarged network (`EuclideanSpace`), Gibbs equilibrium, conservation laws, frozen-reservoir fluxes |
| `MatchedAsymptotics.lean` | Sec 4.1–4.3 | Outer/inner QSS recurrences, boundary-layer matching, formal constants $C_1, C_2$, formal strong discrimination |
| `HalfLineODE.lean` | Sec 5 | Half-line ODE on $\ell^1(\mathrm{Option}\,\mathbb{N}, \mathbb{R})$, positivity, mass conservation, right half-plane Laplace system |
| `HalfLineSqrtBranch.lean` | Sec 5 | Canonical $\sqrt{w^2 - 1}$ branch on $\mathbb{C} \setminus [-1, 1]$, poles $z_S, z_A$, branch points $z_1^* < z_1 < z_2$ |
| `HalfLineLaplace.lean` | Sec 5 Lemmas 5.1–5.4 | Characteristic roots $\theta_1, \theta_2$, $\varphi(z), B(z)$, repaired half-plane bounds, vertical-line bound |
| `HalfLineLaplaceAnalyticity.lean` | Sec 5 Prop. 5.6, Lemma 5.7 | Closed-form $\hat{n}_k(z)$, removable singularities at $z_A, -e^\sigma$, analyticity on $\mathbb{C} \setminus (\{0, z_S\} \cup [z_1^*, z_2])$ |
| `HalfLineBromwich.lean` | Sec 5 | Schwarz symmetry, half-plane decay, Bromwich inversion, $\hat{\ell}_k + \hat{h}_k$ decomposition |
| `HalfLineContourShift.lean` | Sec 5 | Cauchy vertical-line contour shifts and uniform $O(|y|^{-2})$ strip decay bounds |
| `HalfLineEllEvaluation.lean` | Sec 5 | Exact Bromwich evaluation of $\ell_k(t)$ across subcritical (distinct and resonant $z_A = z_S$), critical, supercritical cases |
| `HalfLineSpectralGeometry.lean` | Sec 5 | Rescaled $w, w_0, w_S, w_A$, $\varphi_{\mathbb{R}}$, steepest-descent phase $\Phi_\theta$, envelope $\Psi_M$ |
| `HalfLineShiftBounds.lean` | Sec 5 | Uniform-in-$(k, t)$ contour-shift remainder bounds and double-pole $z_A = 0$ residue evaluation |
| `HalfLineSubSuperAsymptotics.lean` | Sec 5 | Subcritical and supercritical half-line asymptotics, local repairs, `halfLine_supercrit_item2_refuted` |
| `HalfLineCriticalAsymptotics.lean` | Sec 5 | Critical half-line asymptotics, local repairs, `halfLine_crit_item1_refuted`, `halfLine_crit_item2_refuted`, non-vacuity |
| `FiniteNetworkODE.lean` | Sec 2.1 | Finite-$N$ ODE on `EuclideanSpace ℝ (Option (Fin (N + 1)))`, positivity, mass dissipation, cumulative conservation |
| `FiniteNetworkLaplace.lean` | Sec 2.1, 2.3, 6 | Response probability $p_{\mathrm{res}, N}$, $\mu = 0$ failure, finite-$N$ Laplace system on $\{\mathrm{Re}(z) > -\mu\}$ |
| `FiniteNetworkAlgebra.lean` | Sec 6 | $\mu$-shifted roots $\varphi_{1,\mu}, \varphi_{2,\mu}$, exact algebraic solution (Lemmas 6.1 and 6.2) |
| `FiniteNetworkBoundaryAsymptotics.lean` | Sec 6 | Lemma 6.3, convergence $\Psi_N \to \varphi(\sigma)$ and $G_N \to G$ under $\mu(N) \sim e^{-b N}$ |
| `FiniteNetworkMassAsymptotics.lean` | Sec 6 | $\hat{M}(0) \to \infty$, $\hat{n}_S(0)/\hat{M}(0) \to \overline{n}_S$, Proposition 6.4 |
| `FiniteNetworkAsymptotics.lean` | Sec 6 | Theorem 6.5, $\frac{1}{N}\log(1/p_{\mathrm{res},N} - 1) \to \lambda_\Delta - b$, Section 6 Remark, witnesses |
| `RenewalPDEs.lean` | Sec 7 | Renewal PDE 1 and PDE 2, steady states, mass balances, boundary-layer matching, $N \to \infty$ scalings |
| `AlternativeDetachment.lean` | Sec 8.1 | $\Delta$-dependent detachment network, cycle ratio $e^\Delta$, exact steady state, lack of strong discrimination |
| `AlternativeAttachment.lean` | Sec 8.2 | $\Delta$-dependent attachment network, cycle ratio $e^\Delta$, threshold $\Delta_c^{\mathrm{att}}$, steady-state asymptotics |
| `AlternativeDephosphorylation.lean` | Sec 8.3–8.4 | $\Delta$-dependent dephosphorylation network, $\Delta_c^{\mathrm{dep}}$ dichotomy, one-directional limit $\Delta \to \infty$ |

## Correspondence with Source

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Sec 2.1 Eqs. (2.2), (2.3), (2.5), cumulative conservation | `cycleLackOfDetailedBalance_eq_exp`, `kineticFieldN`, `solN`, `hasDerivAt_totalMassN`, `probConservationN` | `Parameters.lean`, `FiniteNetworkODE.lean` |
| Sec 2.2 Definition 2.1, Eqs. (2.9)–(2.11) | `HasStrongDiscrimination`, `not_hasStrongDiscrimination_of_tendsto_const`, `hasStrongDiscrimination_logistic_witness`, `lambdaExponent`, `psiExponent`, `critDelta`, `existsUnique_critSigma_iff` | `Parameters.lean` |
| Sec 2.3 Fig. 1–2, $\mu=0$, $\Delta \to \infty$ | `subcritical_witness_fig2`, `supercritical_witness_fig2`, `responseProbN_zero_mu`, `tendsto_psiExponent_atTop_delta` | `Parameters.lean`, `FiniteNetworkLaplace.lean` |
| Sec 3.1 Eqs. (3.2)–(3.3), $m_1, m_2$, $N_T/(N_P N_D)$ | `enlargedCycleRatio_eq_one`, `enlargedVectorField`, `enlargedVectorField_gibbsEquilibrium`, `ligandConservation`, `m2Conservation`, `phosphateConservation`, `steadyState_atp_ratio` | `ReservoirCompletion.lean` |
| Sec 3.2 Eqs. (3.4)–(3.5) | `reservoirDelta`, `reducedCycleRatio_eq_exp`, `externalATPFlux_reservoirState_eq`, `externalADPFlux_reservoirState_eq`, `externalPhosphateFlux_reservoirState_eq` | `ReservoirCompletion.lean` |
| Sec 4.1–4.3 Matched asymptotics & formal discrimination | `qssSignal_eq_steadySignalFrac_mul`, `outerQSSSol`, `outerQSSSolCrit`, `innerMatchedSubcrit`, `innerMatchedSupercrit`, `innerMatchedCrit`, `hasStrongDiscrimination_formalRespProb` | `MatchedAsymptotics.lean` |
| Sec 5 half-line ODE & Laplace system | `HalfLineState`, `halfLineSol`, `hasDerivAt_halfS`, `hasDerivAt_halfC_zero`, `hasDerivAt_halfC_succ`, `halfLaplaceS_eq`, `halfLaplaceC_zero_eq`, `halfLaplaceC_succ_eq` | `HalfLineODE.lean` |
| Sec 5 Lemmas 5.1–5.4, Proposition 5.6, Lemma 5.7 | `halfLaplaceS_eq_formula`, `halfLaplacePart_satisfies_difference`, `hom_recurrence_eq_linear_comb`, `norm_halfThetaOne_lt_one`, `one_lt_norm_halfThetaTwo`, `halfLaplaceC_eq_formula`, `differentiableOn_halfLaplaceCExt` | `HalfLineLaplace.lean`, `HalfLineLaplaceAnalyticity.lean` |
| Sec 5 Theorems 5.8–5.10 | `tendsto_halfC_subcrit`, `tendsto_halfC_subcrit_zero`, `tendsto_halfC_supercrit_{zero,small,mid,large}`, `tendsto_halfC_crit_{zero,small,large}` (plus the 3 refutations above) | `HalfLineSubSuperAsymptotics.lean`, `HalfLineCriticalAsymptotics.lean` |
| Sec 6 finite-$N$ Laplace system, Lemmas 6.1–6.3 | `laplaceS_eq`, `laplaceC_zero_eq`, `laplaceC_succ_eq`, `finiteStStSeq_recurrence`, `finiteStSt_unique_sol`, `tendsto_finiteF1_zero_mu`, `tendsto_finiteF2_zero_mu_div` | `FiniteNetworkLaplace.lean`, `FiniteNetworkAlgebra.lean`, `FiniteNetworkBoundaryAsymptotics.lean` |
| Sec 6 Proposition 6.4, Theorem 6.5, Remark | `tendsto_laplaceZeroC_last_{subcrit,supercrit,crit}`, `tendsto_responseProbN_div_{subcrit,supercrit,crit}`, `tendsto_log_responseProbN`, `hasStrongDiscrimination_responseProbN`, `not_hasStrongDiscrimination_of_nonpos_delta`, `not_hasStrongDiscrimination_responseProbN_zero_delta`, `rigorous_strong_discrimination_witness`, `rigorous_detailed_balance_no_discrimination_witness` | `FiniteNetworkMassAsymptotics.lean`, `FiniteNetworkAsymptotics.lean` |
| Sec 7 Renewal PDEs 1–2, boundary matching, scaling | `pde1Residual_steadyState`, `pde1_mass_balance`, `pde2FixedSourceResidual_steadyState`, `pde2DecayRate_lt_one_iff`, `pde2_mass_balance`, `boundaryLayerSol_recurrence`, `tendsto_scaled_critDelta_pde1`, `tendsto_scaled_exp_critDelta_pde2` | `RenewalPDEs.lean` |
| Sec 8.1–8.4 Alternative models & $\Delta \to \infty$ limit | `detachmentCycleRatio_eq_exp`, `tendsto_detachmentSteadySeq_div_exp`, `attachmentCycleRatio_eq_exp`, `tendsto_attachmentSteadySeq_{subcrit,supercrit}`, `dephosphorylationCycleRatio_eq_exp`, `tendsto_dephosphorylationSteadySeq_{subcrit,supercrit}`, `tendsto_lambdaExponent_oneDirectional` | `AlternativeDetachment.lean`, `AlternativeAttachment.lean`, `AlternativeDephosphorylation.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_19983
lake exe axioms --module Papers.arxiv_2508_19983
```

## Formalization Notes

This document records verified statement discrepancies between the compiled source text (`main.tex`, `arXiv:2508.19983v1`, staged version `2` per `00README.json`) of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic proofreading*, and the exact mathematical behavior proved in Lean 4 inside `namespace Papers.arxiv_2508_19983` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### I. Section 5 Half-Line Asymptotics (Standard Lean Axioms)

Three verbatim asymptotic statements in Section 5 of `main.tex` are false as written under the paper's standing parameter assumptions ($\alpha > 0$, $E > 0$, $\sigma \in \mathbb{R}$) and local hypotheses. In each case, a public zero-`sorry` standard-Lean-axioms disproof theorem and standing-hypothesis non-vacuity witness are proved, the verbatim false statement is omitted, and the repaired asymptotic is proved directly.

1. **Theorem 5.9, Item 2 (Eq. (5.27), `main.tex:1499-1502`)**
   - **Written claim**: For $\Delta > \Delta_c$ and $\theta$ with $w_\theta > w_S$, $\lim_{t\to\infty} n_k(t) / \exp(k(\log \varphi(\sqrt{1+\theta^2}) - E)) = 0$ (where $k = \lfloor \theta\tau \rfloor$).
   - **Discrepancy**: For all $\alpha, E > 0$, $\sigma \in \mathbb{R}$, and $\Delta > \Delta_c$, when $\theta > 0$ is sufficiently large so that $w_\theta > w_A$ (and in particular $w_\theta > w_S$), the positive pole $z_A > 0$ dominates, giving $n_k(t) \sim \frac{z_A + e^\sigma}{z_A(z_A - z_S)} e^{z_A t - k E}$, while every natural reading of $\varphi(\sqrt{1 + \theta^2})$ stays in $(0, 1)$, so the ratio diverges to $+\infty$. Moreover, the boundary separating the leading-order regimes is $w_\theta \lessgtr w_0$ rather than $w_S$ (and $w_0 < w_A$ when $\Delta > \Delta_c$).
   - **Lean disproof & non-vacuity**: `Papers.arxiv_2508_19983.halfLine_supercrit_item2_refuted` (`HalfLineSubSuperAsymptotics.lean:1103`) and `Papers.arxiv_2508_19983.halfLine_standing_hypotheses_nonvacuous` (`HalfLineCriticalAsymptotics.lean:769`).
   - **Repaired declarations**: `Papers.arxiv_2508_19983.tendsto_halfC_supercrit_small`, `Papers.arxiv_2508_19983.tendsto_halfC_supercrit_mid` ($w_0 < w_\theta$, normalized by $\exp(k(\log\varphi(\sigma) - E))$), and `Papers.arxiv_2508_19983.tendsto_halfC_supercrit_large` ($w_A < w_\theta$, normalized by $e^{z_A t - k E}$).

2. **Theorem 5.10, Item 1 (Eq. (5.32), `main.tex:1647-1650`)**
   - **Written claim**: For $\Delta = \Delta_c$ and $w_\theta < w_S$, $\lim_{t\to\infty} n_k(t) / e^{-k E} = \overline{n}_S (1 - \frac{1}{2\alpha e^E})$.
   - **Discrepancy**: When $\Delta = \Delta_c$, $z = z_A = 0$ is a double pole of $\hat{n}_k(z)$ (omitted at `main.tex:1674`), producing a linear factor $k = \lfloor \theta\tau \rfloor \to \infty$ in the leading contribution of $h_k(t)$. Thus for all $\alpha, E > 0$, $\sigma \in \mathbb{R}$, $\Delta = \Delta_c$, and $\theta > 0$ with $w_\theta < w_S$, $n_k(t) / e^{-k E} \to +\infty$.
   - **Lean disproof & non-vacuity**: `Papers.arxiv_2508_19983.halfLine_crit_item1_refuted` (`HalfLineCriticalAsymptotics.lean:573`), `Papers.arxiv_2508_19983.halfLine_crit_item1_hypotheses_nonvacuous` (`HalfLineCriticalAsymptotics.lean:614`), and `Papers.arxiv_2508_19983.halfLine_standing_hypotheses_nonvacuous` (`HalfLineCriticalAsymptotics.lean:769`).
   - **Repaired declarations**: `Papers.arxiv_2508_19983.tendsto_halfC_crit_small` ($\lim_{t\to\infty} n_k(t) / (k e^{-k E}) = \overline{n}_S / (\alpha (e^{E+\Delta_c} - 1))$ for $0 < \theta, w_\theta < w_0$) and `Papers.arxiv_2508_19983.tendsto_halfC_crit_zero` ($\theta = 0$).

3. **Theorem 5.10, Item 2 (Eq. (5.33), `main.tex:1651-1654`)**
   - **Written claim**: For $\Delta = \Delta_c$ and $w_\theta > w_S$, $\lim_{t\to\infty} n_k(t) / \exp(k(\log \varphi(w_\theta) - E)) = 0$.
   - **Discrepancy**: For all $\alpha, E > 0$, $\sigma \in \mathbb{R}$, and $\Delta = \Delta_c$, choosing $\theta > 0$ large enough gives $w_\theta > w_0$ (hence $w_\theta > w_S$), where the double pole at $z = 0$ in $\ell_k(t)$ yields $n_k(t) \sim \overline{n}_S t e^{-k E}$, while every natural reading of $\varphi(w_\theta)$ lies in $(0, 1)$, causing the written ratio to diverge to $+\infty$.
   - **Lean disproof & non-vacuity**: `Papers.arxiv_2508_19983.halfLine_crit_item2_refuted` (`HalfLineCriticalAsymptotics.lean:678`) and `Papers.arxiv_2508_19983.halfLine_standing_hypotheses_nonvacuous` (`HalfLineCriticalAsymptotics.lean:769`).
   - **Repaired declaration**: `Papers.arxiv_2508_19983.tendsto_halfC_crit_large` ($\lim_{t\to\infty} n_k(t) / (t e^{-k E}) = \overline{n}_S$ for $0 \le \theta$ and $w_0 < w_\theta$).

- **Downstream status**: No downstream claims in Sections 6–8 depend on the three Section 5 half-line statements above; every downstream result in Sections 6–8 is formalized unconditionally, as Section 6 proves its finite-$N$ Laplace asymptotics independently.

---

### II. Repaired Local Statement Discrepancies

1. **Section 2.1 — Instantaneous vs. Cumulative Probability Conservation (`main.tex:358-374`)**
   - **Discrepancy**: With $R(t) = \alpha e^\Delta n_N(t)$ and $p_{\mathrm{deg}}(t) = -\mu M(t)$, the identity $p_{\mathrm{deg}}(t) + R(t) + M(t) = 1$ fails already at $t = 0$ whenever $\mu > 0$ (giving $1 - \mu \ne 1$). Integrating Eq. (2.5) gives the exact cumulative conservation law.
   - **Counterexample & Repair**: `Papers.arxiv_2508_19983.writtenProbConservation_erratum` and `Papers.arxiv_2508_19983.probConservationN` (`FiniteNetworkODE.lean:684, 650`).

2. **Section 2.3 — Large-$\Delta$ Limit of $\psi_\Delta(\sigma, E)$ (`main.tex:452-455`)**
   - **Discrepancy**: For fixed $\alpha > 0$ and $\sigma, E \in \mathbb{R}$, the display $\lim_{\Delta\to\infty} \psi(\sigma, E) = E$ is inverted; since $\varphi(\sigma) \to e^E$ as $\Delta \to \infty$, $\psi_\Delta(\sigma, E) = E - \log \varphi(\sigma) \to 0$. (The $E$ limit arises in the joint limit $\alpha e^\Delta = \gamma$ of Section 8.4 when $\log(1 + e^\sigma/\gamma) \ge E$.)
   - **Repaired declaration**: `Papers.arxiv_2508_19983.tendsto_psiExponent_atTop_delta` (`Parameters.lean:1083`).

3. **Section 3.1–3.2 — Enlarged ATP/ADP/P ODEs, State Dimension, Conservation Vector $m_2$, and External Fluxes (`main.tex:513-541, 591-594`)**
   - **Discrepancies**:
     - Eq. (3.3) (`main.tex:514-515`) omits incoming/outgoing phosphorylation terms in $dn_k/dt$, writes $n_{k+1} n_T$ instead of $n_{k+1} n_D$ and $e^{(k+1)(E_P-E)} n_P^{k+1} n_S$ instead of $e^{k(E_P-E)} n_P^k n_S$, and omits the $k = N$ upper boundary.
     - Lines 522–525 write $\mathbb{R}^{N+4}$ and $E_S = 1$ in $\mathbf{E}$, whereas $N+1$ complexes plus $4$ reservoirs require $\mathbb{R}^{(N+1)+4}$ and $E_S = 0$ for $e^{-\mathbf{E}}$ to be an equilibrium.
     - Line 536 swaps $n_T$ and $n_D$ in the displayed $m_2$ invariant ($n_T + 2 n_D + n_P + \sum k n_k$ is not conserved out of hydrolysis equilibrium), whereas $m_2 = (0, 1, \dots, N, 2, 1, 1, 0)^T$ yields $2 n_T + n_D + n_P + \sum k n_k$ and total phosphate count is $3 n_T + 2 n_D + n_P + \sum k n_k$.
     - Line 594 misplaces parentheses / omits $e^E$ in the intermediate $J_D^{\mathrm{ext}}$ display, while the final closed form $(1 - e^\Delta)(1 + \alpha e^{-\sigma} \frac{1 - e^{-NE}}{1 - e^{-E}})$ is exact.
   - **Counterexample & Repairs**: `Papers.arxiv_2508_19983.line536_not_conserved` (`ReservoirCompletion.lean:1013`), `enlargedVectorField`, `enlargedVectorField_gibbsEquilibrium`, `m2Conservation`, `phosphateConservation`, and `externalADPFlux_reservoirState_eq` (`ReservoirCompletion.lean`).

4. **Section 4.3 — Critical Formal Response Probability Prefactor (`main.tex:1036`)**
   - **Discrepancy**: In the critical case $\Delta = \Delta_c$, the formal display at `main.tex:1036` writes $p_{\mathrm{res}}(\sigma) \approx \bigl(1 + \frac{e^{N(E-b)}}{N \overline{n}_S}\bigr)^{-1}$, omitting the factor $e^E$ in the numerator. From the critical asymptotic display for $n_N(t)$ at `main.tex:998`, $\alpha e^\Delta n_N(t) \sim e^{-E} N e^{-NE} \overline{n}_S M(t)$, so the inverse response factor carries $e^E / \overline{n}_S$ (also confirmed rigorously in `FiniteNetworkAsymptotics.lean`).
   - **Counterexample & Repair**: `Papers.arxiv_2508_19983.formalRespProbCrit_written_erratum` and `Papers.arxiv_2508_19983.formalRespProbCrit` (`MatchedAsymptotics.lean:1346, 1238`).

5. **Section 5 — Lemma 5.4 (`main.tex:1203-1209`)**
   - **Discrepancy**: The inequalities $|\theta_1(z)| \le 1$ and $|\theta_2(z)| \ge 1$ fail as global bounds on $\mathbb{C}$ (e.g., at $z = z_2$, $|\theta_1(z_2)| = |\theta_2(z_2)| = e^{(\Delta - E)/2}$). They hold strictly on the right half-plane $\{\mathrm{Re}(z) > -e^\sigma\}$ (including $\{\mathrm{Re}(z) \ge 0\}$).
   - **Counterexample & Repairs**: `Papers.arxiv_2508_19983.lem_theta_bound_written_erratum`, `norm_halfThetaOne_lt_one`, and `one_lt_norm_halfThetaTwo` (`HalfLineLaplace.lean:548, 592, 575`).

6. **Section 5 — Lemma 5.7 Analyticity Branch Cut (`main.tex:1295-1300`)**
   - **Discrepancy**: The left branch point is written $z_1 = -e^\sigma - \alpha(e^E + e^\Delta)$ rather than $z_1^* = -e^\sigma - \alpha(e^{E/2} + e^{\Delta/2})^2 < z_1$; for $x \in (z_1^*, z_1)$, $\Omega(x)^2 - 4\alpha^2 e^{E+\Delta} < 0$.
   - **Counterexample & Repairs**: `Papers.arxiv_2508_19983.lem_analyticity_branch_cut_erratum`, `real_disc_nonpos_iff_mem_Icc`, and `differentiableOn_halfLaplaceCExt` (`HalfLineLaplaceAnalyticity.lean:494`).

7. **Section 5 — Residue Displays for $\ell_k(t)$ (`main.tex:1348, 1513, 1664`)**
   - **Discrepancy**: Lines 1348 and 1513 omit the factor $(z_S + e^\sigma)$ in $\mathrm{Res}_{z = z_S} \hat{n}_S(z)$ and omit the resonant double pole $z_A = z_S$ (which occurs for $\Delta < 0$); line 1664 omits the linear $t$-term from the double pole $z_A = 0$ at $\Delta = \Delta_c$.
   - **Repaired declarations**: `bromwichHalfPlaneReal_halfLaplaceEll_subcrit_ne`, `bromwichHalfPlaneReal_halfLaplaceEll_subcrit_eq`, `bromwichHalfPlaneReal_halfLaplaceEll_crit`, and `bromwichHalfPlaneReal_halfLaplaceEll_supercrit` (`HalfLineEllEvaluation.lean`).

8. **Section 5 — Theorem 5.8 at $\theta = 0$ (`main.tex:1320`)**
   - **Discrepancy**: The statement allows $\theta \ge 0$, whereas at $\theta = 0$ ($k = 0$) the boundary layer $h_0(t)$ contributes $A(0)B(0)\overline{n}_S \ne 0$ for $\Delta \ne 0$, so $n_0(t) \to A(0)(1 + B(0))\overline{n}_S$.
   - **Counterexample & Repairs**: `Papers.arxiv_2508_19983.halfLine_subcrit_theta_zero_erratum`, `tendsto_halfC_subcrit` ($\theta > 0$), and `tendsto_halfC_subcrit_zero` ($\theta = 0$) (`HalfLineSubSuperAsymptotics.lean:510, 444, 480`).

9. **Section 5 — Theorem 5.9 at $\theta = 0$ and Threshold (`main.tex:1491-1504`)**
   - **Discrepancies**: At $\theta = 0$, $n_0(t) \to A(0)(1 + B(0))\overline{n}_S \ne A(0)B(0)\overline{n}_S$; and for $\theta > 0$, the transition between $A(0)B(0)\overline{n}_S$ and the saddle/pole regime occurs at $w_\theta \lessgtr w_0$ rather than $w_S$ (see also Section I Item 1 above).
   - **Counterexamples & Repairs**: `Papers.arxiv_2508_19983.halfLine_supercrit_theta_zero_erratum`, `Papers.arxiv_2508_19983.halfLine_supercrit_mid_nonzero_erratum`, and `tendsto_halfC_supercrit_{zero,small,mid,large}` (`HalfLineSubSuperAsymptotics.lean:659, 1042`).

10. **Section 5 — Theorem 5.10 Proof Formulas (`main.tex:1660, 1674, 1696`)**
    - **Discrepancies**: Line 1660 writes $w_0 = w_A = \cosh(E)$ instead of $\cosh((E + \Delta_c)/2)$, line 1696 substitutes $\Delta = E$ into $C(\alpha, E, \Delta)$, and line 1674 misses the double pole at $z = z_A = 0$ (see also Section I Items 2–3 above).
    - **Counterexamples & Repairs**: `Papers.arxiv_2508_19983.critDelta_rescaledWZero_eq`, `Papers.arxiv_2508_19983.critDelta_rescaledWZero_ne_cosh_E_erratum`, and `Papers.arxiv_2508_19983.halfLine_crit_theta_zero_erratum` (`HalfLineCriticalAsymptotics.lean:475, 499, 525`).

11. **Section 6 — Finite-$N$ Laplace System and Lemma 6.2 (`main.tex:1718, 1720, 1763-1775`)**
    - **Discrepancies**:
      - Line 1718 writes $\frac{e^{-NE}-1}{1-e^{-E}} + \mu + e^\sigma$ instead of $1 + S_N(E) + \mu + e^\sigma$ on the LHS of the $\hat{n}_S$ equation.
      - Line 1720 references $\Omega(z)$ without the $+\mu$ degradation shift.
      - Lines 1767–1771 omit the reciprocal in $\hat{n}_S(0)$ and contain sign/index typos in $C_N$ (plus a typographical `0` in `alpha0e^\Delta` at line 1777).
    - **Counterexamples & Repairs**: `Papers.arxiv_2508_19983.writtenLaplaceS_erratum`, `Papers.arxiv_2508_19983.writtenLaplaceC_succ_erratum` (`FiniteNetworkLaplace.lean:1153, 1180`), `Papers.arxiv_2508_19983.lem_exp_stst_N_complete_written_erratum` (`FiniteNetworkAlgebra.lean:1355`), and `laplaceS_eq`, `laplaceC_succ_eq`, `finiteStSt_unique_sol`.

12. **Section 6 — Proposition 6.4 Exponent Sign (`main.tex:1800`)**
    - **Discrepancy**: The supercritical asymptotic for $\hat{n}_N(0)$ writes $e^{-N[E + \log(\varphi(\sigma))]}$ instead of $e^{-N[E - \log(\varphi(\sigma))]}$. Since $\varphi(\sigma) > 1$ for $\Delta > \Delta_c$, the written ratio diverges to $+\infty$.
    - **Counterexamples & Repair**: `Papers.arxiv_2508_19983.tendsto_prop_sec6_written_supercrit_atTop`, `Papers.arxiv_2508_19983.not_tendsto_prop_sec6_written_supercrit`, `Papers.arxiv_2508_19983.prop_sec6_written_supercrit_erratum_witness`, and `tendsto_laplaceZeroC_last_supercrit` (`FiniteNetworkMassAsymptotics.lean:802, 829, 844, 760`).

13. **Section 7 — PDE 1 Steady States and Boundary Condition under $\delta > 0$ (`main.tex:1874-1882`)**
    - **Discrepancy**: PDE 1 and its boundary condition (`main.tex:1874-1877`) specify $\beta > 0$, $\delta > 0$, $L > 1$, and `main.tex:1882` states that steady states behave as $e^{-\lambda x}$ with $\lambda = \frac{\beta+\delta}{\alpha(e^\Delta - e^E)}$ without noting $\delta = 0$. For general $\beta + \delta \ne 0$, the boundary integral of $A e^{-\lambda x}$ equals $\frac{\beta}{\beta+\delta} A (1 - e^{-\lambda L}) \to \frac{\beta}{\beta+\delta} A$, which cannot equal $A = f(\tau, 0)$ for any finite $L \ge 0$ or in the limit $L \to \infty$ whenever $\delta > 0$ and $A \ne 0$. Indeed, every nonnegative steady state of PDE 1 and its boundary condition with $\delta > 0$ has zero total mass and zero boundary values; only the lossless case $\delta = 0$ satisfies the PDE 1 boundary condition in the $L \to \infty$ limit.
    - **Counterexamples & Repairs**: `Papers.arxiv_2508_19983.pde1BoundaryValue_steadyState_ne_of_pos_loss`, `Papers.arxiv_2508_19983.pde1_no_nonzero_nonneg_steadyState_of_pos_loss`, `Papers.arxiv_2508_19983.pde1BoundaryValue_steadyState`, `Papers.arxiv_2508_19983.tendsto_pde1BoundaryValue_steadyState`, and `Papers.arxiv_2508_19983.tendsto_pde1BoundaryValue_steadyState_zero_loss` (`RenewalPDEs.lean:274, 435, 183, 234, 260`).

14. **Section 7 — PDE 2 Advection Sign, Steady-State Prefactor, and Half-Line Normalization (`main.tex:1889, 1894, 1982, 1984`)**
    - **Discrepancies**:
      - In PDE 2 (`main.tex:1889`), the backward difference $N[f(\tau, x - 1/N) - f(\tau, x)]$ converges to $-\partial_x f(\tau, x)$, reversing the written transport sign $-\alpha(1 - e^\Delta)\partial_x f$ to $-\alpha(e^\Delta - 1)\partial_x f$.
      - In line 1894, the stationary solution with $f(0) = 0$ and $\delta = 0$ requires prefactor $\frac{\overline{m}}{\beta - \alpha(e^\Delta - 1)}$ (with $C = -1$) rather than $\overline{m}$, and nonzero steady states satisfy the PDE 2 mass equation (`main.tex:1982`) in the $L \to \infty$ half-line limit rather than at finite $L$ (due to the boundary flux $-\alpha(e^\Delta - 1)f(\tau, L)$). Line 1984 also has an extra factor $N$ in front of the sum for $\partial_\tau m$.
    - **Counterexample & Repairs**: `Papers.arxiv_2508_19983.pde2WrittenResidual_sign_erratum`, `pde2Residual`, `pde2FixedSourceResidual_steadyState`, `tendsto_pde2SourceCoeff_steadyState`, and `pde2_mass_balance` (`RenewalPDEs.lean:759`).

15. **Section 8.1–8.4 — Alternative Models Display Typos, Conservation Series, and Sign Typo (`main.tex:2067-2077, 2095, 2123, 2174`)**
    - **Discrepancies**:
      - Section 8.1 (`main.tex:2042-2045`) states $\tilde{n}_k \sim C \tilde{n}_S e^{\sigma - k(E+\Delta)}$ for a suitable constant $C$, which holds verbatim with $C = e^{-2\sigma}$ (`exists_detachmentSteadySeq_asymptotic_constant`). However, at `main.tex:2077`, the intermediate asymptotic display $n_k^{(p)} \tilde{n}_S + a \psi_k^+ \sim e^{-\sigma - k(\Delta + E)}$ omits the factor $\tilde{n}_S$ (alongside typographical slips $\psi_0^+ = \psi_1^+ = 1$ at `main.tex:2067` and $\hat{n}_1$ at `main.tex:2069`).
      - Sections 8.2–8.3 (the alternative ODE systems at `main.tex:2095` and `main.tex:2123`) write exponentially weighted return sums in $dn_S/dt$ that violate mass conservation and diverge on every nontrivial steady state.
      - Section 8.4 (`main.tex:2174`) writes $e^x = e^{-\Delta} + \frac{e^{\sigma-\Delta}}{\alpha(e^E - 1)}$ for $x = \Delta - \Delta_c$, writing $e^x$ instead of $e^{-x}$.
    - **Counterexamples & Repairs**: `Papers.arxiv_2508_19983.detachmentWrittenLine2077_erratum` (`AlternativeDetachment.lean:1187`), `Papers.arxiv_2508_19983.attachmentWrittenODE_erratum` (`AlternativeAttachment.lean:679`), and `Papers.arxiv_2508_19983.dephosphorylationWrittenODE_erratum` (`AlternativeDephosphorylation.lean:875`), paired with `exists_detachmentSteadySeq_asymptotic_constant` (`AlternativeDetachment.lean:1159`), `tendsto_detachmentSteadySeq_div_exp`, `attachmentSteadySeq_steadyS`, `dephosphorylationSteadySeq_steadyS`, and `tendsto_sub_critDelta_oneDirectional` (`AlternativeDephosphorylation.lean:1093`).

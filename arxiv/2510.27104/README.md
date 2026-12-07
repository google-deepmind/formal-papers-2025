# A Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage Devices in a Multi-AI, Multi-Disease Workflow

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical queueing and probability framework, binormal ROC curve calibrations, and multi-AI, multi-disease trade-off theorems of **`arXiv:2510.27104v1`**.

## Formalization Notes

The notes below record six mathematical statement discrepancies encountered while formalizing `main.tex` (`arXiv:2510.27104v1`), together with how each expression is represented in Lean 4 and the corresponding compiling counterexample theorem in `Papers/arxiv_2510_27104/Exp4AndErrata.lean`.

---

### 1. Within-Group Disease Prevalence vs. Overall Queue Marginal (§2.2, line 108)

- **Compiled source (`arXiv:2510.27104v1`, `main.tex` line 108)**: Section 2.2 displays
  $$\pi_i = \frac{\text{Number of cases with disease } b_i}{\text{Total number of cases in the queue}},$$
  whereas Section 3.2 (lines 214–216, generating group $m_i$ with probability $g_i$ and then disease $b_j$ within that group using $\pi_j$), Section 4.2 (line 265, *"Prevalence within the group"*), Appendix A.1 (lines 453–454, multiplying $g_i \cdot \pi_k$ and writing $1 - \sum_{j \in B_i} \pi_j$), Appendix A.2 (line 475, defining $\pi_j$ as *"the disease prevalence of condition $j$ with respect to images within the group"*), and Appendix A.3 (line 522, writing $\mathbb{P}(\text{diseased } b_j) = g_j \cdot \pi_j$) use $\pi_j$ for the conditional within-group prevalence $\mathbb{P}(\text{diseased } b_j \mid \text{group } m_{\mathrm{grp}(j)})$.
- **Formalization & counterexample**: `TriageWorkflow.prevalence` represents the within-group prevalence $\pi_j$, and `TriageWorkflow.measureReal_diseasedEvent` proves $\mathbb{P}(\text{diseased } b_j) = g_{\mathrm{grp}(j)} \cdot \pi_j$. Whenever $g_{\mathrm{grp}(j)} < 1$ and $\pi_j > 0$, the two quantities differ; `Papers.arxiv_2510_27104.errata_within_vs_overall_prev` verifies on `exp2DefaultWorkflow` that $\mathbb{P}(\text{diseased LVO}) = 3/80 = 0.0375 \neq 1/8 = 0.125 = \pi_{\mathrm{LVO}}$.

---

### 2. Poisson Superposition Arrival Rate vs. Harmonic Subgroup Sum (§3.1.1, Eq. 1, line 136)

- **Compiled source (`arXiv:2510.27104v1`, `main.tex` lines 134–137)**: Section 3.1.1 states that inter-arrival times between AI-positive cases are hyperexponentially distributed and writes Eq. (1) as
  $$\frac{1}{\lambda_{\pm}} = \sum_{i=1}^K \sum_{j \in B_i} \frac{\mathbb{P}(\text{diseased } b_j \mid a_i^{\pm} \text{ subgroup})}{\lambda_i} + \frac{\mathbb{P}(\text{non-diseased} \mid a_i^{\pm} \text{ subgroup})}{\lambda_{\mathrm{ND}}}.$$
  For independent Poisson subgroup streams of rates $\lambda_{\mathrm{sub}} = q_{\mathrm{sub}} \lambda$, the superposition of AI-positive arrivals is a Poisson process with exponential inter-arrival times and additive arrival rate $\lambda_+ = \sum_{i=1}^N p_i^+ \lambda = p_{\mathrm{all}}^+ \lambda$ (consistent with §2.2 line 106, §3.1.4 line 184, and Thompson et al. [4]), whereas the conditional-probability-weighted sum of inverse subgroup rates in Eq. (1) differs strictly from $1/\lambda_+$ (whether the second term uses the group non-diseased arrival rate $\lambda_{\mathrm{ND},\mathrm{grp}(i)} = g_{\mathrm{grp}(i)}(1 - \sum_{j \in B_{\mathrm{grp}(i)}} \pi_j)\lambda$, giving $> 1/\lambda_+$, or the overall queue non-diseased arrival rate $\lambda_{\mathrm{ND}} = (\sum_{g} g_g(1 - \sum_{j \in B_g} \pi_j))\lambda$, giving $< 1/\lambda_+$).
- **Formalization & counterexample**: `TriageWorkflow.allPosArrRate` defines the Poisson superposition rate $\lambda_+ = p_{\mathrm{all}}^+ \lambda$, while `TriageWorkflow.printedEq1InvPosRate` formalizes the verbatim RHS of Eq. (1) using subgroup arrival rates $\lambda_{b_j} = g_{\mathrm{grp}(j)} \pi_j \lambda$ and group non-diseased arrival rates $\lambda_{\mathrm{ND},\mathrm{grp}(i)} = g_{\mathrm{grp}(i)}(1 - \sum_{j \in B_{\mathrm{grp}(i)}} \pi_j)\lambda$. Theorem `Papers.arxiv_2510_27104.errata_eq1_ne_poisson_superposition` proves on `exp1DefaultWorkflow` at $\lambda = 2/75$ ($\rho = 0.8$) that $1/\lambda_+ < \text{printedEq1InvPosRate}$ (and replacing $\lambda_{\mathrm{ND},\mathrm{CTA}} = \frac{3}{10} \cdot \frac{7}{8}\lambda$ by overall $\lambda_{\mathrm{ND}} = (\frac{3}{10} \cdot \frac{7}{8} + \frac{7}{10} \cdot \frac{79}{100})\lambda$ instead yields $< 1/\lambda_+$, likewise strictly unequal to $1/\lambda_+$).

---

### 3. Unweighted vs. Prevalence-Weighted Cumulative Wait-Time Difference (§3.1.2, line 145 vs. line 148)

- **Compiled source (`arXiv:2510.27104v1`, `main.tex` lines 145 & 148)**: In deriving the preemptive hierarchical mean wait-time $\overline{W_{a_i}^+}$ of priority class $a_i^+$ from the cumulative high-priority sets $H = \{a_1, \dots, a_{i-1}\}$ and $L = \{a_1, \dots, a_i\}$, line 145 writes
  $$\overline{W_{a_i}^+} = \overline{W_{a_j=1,\dots,i}^+} - \overline{W_{a_j=1,\dots,i-1}^+} = \overline{W_L^+} - \overline{W_H^+},$$
  before introducing prevalence weighting on line 148:
  $$\overline{W_{a_i}^+} = \frac{\overline{W_L^+} \pi_L^+ - \overline{W_H^+} \pi_H^+}{\pi_{a_i}^+}.$$
  Because $\overline{W_L^+}$ and $\overline{W_H^+}$ denote per-patient mean wait-times over arrival streams of rates $\pi_L^+ \lambda$ and $\pi_H^+ \lambda$ (with $\pi_L^+ = \pi_H^+ + \pi_{a_i}^+$), arrival-weighted conservation gives $\pi_L^+ \overline{W_L^+} = \pi_H^+ \overline{W_H^+} + \pi_{a_i}^+ \overline{W_{a_i}^+}$, matching line 148 rather than the unweighted difference on line 145 whenever $\pi_H^+ > 0$ and $\pi_{a_i}^+ < 1$.
- **Formalization & counterexample**: `TriageWorkflow.preempHierPosWait` formalizes the prevalence-weighted expression of line 148 (with closed form proved in `TriageWorkflow.preempHierPosWait_eq_closed` and conservation proved in `TriageWorkflow.sum_triagePosProb_mul_preempHierPosWait`), while `TriageWorkflow.printedLine145PosWait` formalizes line 145. Theorem `Papers.arxiv_2510_27104.errata_line145_ne_line148` proves strict inequality on `exp2DefaultWorkflow` for priority class $i = 1$ (`AI-SDH`) at $\rho = 0.8$.

---

### 4. Preemptive-Resume vs. Non-Preemptive 2-Class Priority Wait-Time Equations (§3.1.3, Eqs. 2–3, lines 161 & 165)

- **Compiled source (`arXiv:2510.27104v1`, `main.tex` lines 160–166)**: Under Section 3.1.3 (*Non-Preemptive Priority Workflow*), Eqs. (2) and (3) cite Eqs. 2 and 7 of Raicu et al. [1] and display
  $$\overline{W^+} = \frac{1}{\mu_+} \frac{\rho_+}{1 - \rho_+}, \qquad \overline{W^-} = \frac{1}{\mu_-} \frac{\frac{\mu_-}{\mu_+} \cdot \frac{\rho_+}{1 - \rho_+} + \rho}{1 - \rho}.$$
  In Raicu et al. [1], Eqs. 2 and 7 are the **preemptive-resume** 2-class M/M/1 priority wait-time formulas (under which high-priority wait-time $\overline{W^+}$ is independent of low-priority arrivals $\rho_-$), whereas in a **non-preemptive** 2-class priority queue a high-priority arrival must wait for any in-service low-priority case to finish, yielding the $K = 1$ Cobham formulas of Section 3.1.4 Eqs. (4)–(5):
  $$\overline{W_{\mathrm{NP}}^+} = \frac{\lambda_+ V_+ + \lambda_- V_-}{2(1 - \rho_+)}, \qquad \overline{W_{\mathrm{NP}}^-} = \frac{\lambda_+ V_+ + \lambda_- V_-}{2(1 - \rho_+)(1 - \rho_+ - \rho_-)}.$$
  Moreover, Section 5.1 (line 336) reports that in Experiment 1 (where priority and hierarchical protocols coincide) the ratio of preemptive to non-preemptive wait-time differences is $1/\rho = 1.25$ at $\rho = 0.8$, which holds for the non-preemptive Cobham formulas (`TriageWorkflow.preempPrioWaitDiff_div_nonPreempPrioWaitDiff`) and would instead equal $1$ if Eqs. (2)–(3) were used for both disciplines.
- **Formalization & counterexample**: `TriageWorkflow.preempPrioPosWait` and `TriageWorkflow.preempPrioNegWait` formalize the 2-class preemptive-resume formulas (shown definitionally equal to `printedEq2PosWait` and `printedEq3NegWait` in `printedEq2PosWait_eq_preempPrioPosWait` and `printedEq3NegWait_eq_preempPrioNegWait`), while `TriageWorkflow.nonPreempPrioPosWait` and `TriageWorkflow.nonPreempPrioNegWait` formalize the 2-class non-preemptive Cobham wait-times. Theorem `Papers.arxiv_2510_27104.errata_eq2_eq3_ne_nonpreemptive` proves on `exp1DefaultWorkflow` at $\rho = 0.8$ that `printedEq2PosWait ≠ nonPreempPrioPosWait` and `printedEq3NegWait ≠ nonPreempPrioNegWait`.

---

### 5. Table 1 Displayed Fraction vs. Stated SDH Prevalence (§4.2, Table 1, line 280)

- **Compiled source (`arXiv:2510.27104v1`, `main.tex` line 280)**: In Table 1, the SDH prevalence cell writes
  $$\frac{735 + 1368}{3716 + 628} = 0.21.$$
  Arithmetically, $\frac{735 + 1368}{3716 + 628} = \frac{2103}{4344} = \frac{701}{1448} \approx 0.4841 \neq 0.21$ (where $735 + 1368 = 2103$ is the combined ICH cohort count in Savage et al. [2], Table 1, whereas $0.21$ is the SDH prevalence value used throughout §4–§5).
- **Formalization & counterexample**: `sdhPrev` is defined as `21 / 100` (`0.21`) matching the parameter value used in Experiments 1–3, and `Papers.arxiv_2510_27104.errata_tab1_sdh_fraction` verifies $\frac{735 + 1368}{3716 + 628} = \frac{701}{1448} \neq \mathrm{sdhPrev}$.

---

### 6. Hierarchical LVO vs. SDH Savings Comparison Along the AI-SDH ROC Curve (§5.2, line 362)

- **Compiled source (`arXiv:2510.27104v1`, `main.tex` line 362)**: Section 5.2 states:
  *"Note that, at the default AI-LVO operating point, the mean time-savings of LVO patients is always above (and, in some cases, the same as) that of SDH in the hierarchical setting regardless of where the AI-SDH operating point is (middle-right)."*
  Along the calibrated OpenFDA AI-SDH binormal ROC curve at the default AI-LVO operating point ($\mathrm{Se}_{\mathrm{LVO}} = 0.9236$, $\mathrm{Sp}_{\mathrm{LVO}} = 0.9143$) and $\rho = 0.8$, SDH achieves strictly larger mean wait-time savings than LVO ($\Delta W_{\mathrm{SDH}} < \Delta W_{\mathrm{LVO}} < 0$) near $\mathrm{FPR}_{\mathrm{SDH}} = 0.215$, where $\mathrm{Se}_{\mathrm{SDH}}(0.215) > 0.987$.
- **Formalization & counterexample**: `Papers.arxiv_2510_27104.errata_exp2_hier_lvo_not_always_above_sdh` evaluates `exp2SdhRoc (215 / 1000)` at `defaultArrivalRate` ($\rho = 0.8$) using the Gaussian Taylor lower bound `sdhRocCurve_point_gt` ($0.987 < \mathrm{sdhRocCurve}(215 / 1000)$) and proves `(exp2SdhRoc (215 / 1000)).preempHierWaitDiff brainReadTime defaultArrivalRate 1 < (exp2SdhRoc (215 / 1000)).preempHierWaitDiff brainReadTime defaultArrivalRate 0`.

## Source & Attribution

- **Title**: *A Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage Devices in a Multi-AI, Multi-Disease Workflow*
- **Author(s)**: Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, Yee Lam Elim Thompson
- **Copyright**: Copyright © 2025 Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, Yee Lam Elim Thompson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27104 (`arXiv:2510.27104v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical vs. Monte Carlo simulation scope**: All probability derivations (§2, Appendices A.1–A.3), hyperexponential service-time moment identities (§3.1.4), priority and hierarchical M/G/1 and M/M/1 queueing wait-time formulas and conservation laws (§3.1.1–§3.1.4), OpenFDA binormal ROC calibrations (§4.2, Fig. 4), and theoretical trade-off results across Experiments 1–4 (§4.1, §5.1–§5.4) are formalized. Empirical 1,000-trial discrete-event Monte Carlo simulation summary statistics (§3.2, §4.3) are empirical validations of the closed-form queueing formulas rather than separate mathematical theorems.
- **Experiment 4 parameter figure (`images/exp4settings.png`)**: Figure 5 (`main.tex` line 304) references `images/exp4settings.png`, which is omitted from the `arXiv:2510.27104v1` e-print source archive. In `Exp4AndErrata.lean`, Experiment 4 (§4.1.4, §5.4) is formalized both symbolically for arbitrary 5-group, 9-disease workflows (`exp4_condD_accidental_fp_iff`, proving exact accidental false-positive routing by AI-C and AI-E and the necessary and sufficient condition $\Delta W_D < 0 \iff p_{\mathrm{all}}^+ < 1 - \mathrm{Sp}_C \mathrm{Sp}_E$) and on an explicit non-degenerate 5-group, 9-disease, 4-AI workflow instance (`exp4ExampleWorkflow` and `exp4_example_outcomes`).

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2510_27104` and are re-exported by `Papers/arxiv_2510_27104.lean`:

| Module | Source Sections (`arXiv:2510.27104v1`) | Mathematical Content |
|:--- |:--- |:--- |
| `PaperLib/Statistics/Classification/BinormalRoc.lean` | §4.2 (Fig. 4, lines 291–300) | Paper-independent Gaussian CDF $\Phi$, probit quantile $\Phi^{-1}$, unit-variance binormal ROC curve $\Phi(d + \Phi^{-1}(u))$, single-point calibration $d = \Phi^{-1}(\mathrm{Se}) + \Phi^{-1}(\mathrm{Sp})$, strict monotonicity, above-diagonal dominance, and Mann–Whitney–Wilcoxon distributional AUC $\Phi(d/\sqrt{2})$. |
| `Papers/arxiv_2510_27104/Defs.lean` | §2.1–§2.2 | `TriageWorkflow`, finite outcome space `CaseOutcome`, canonical `PMF` (`casePMF`) and probability measure (`caseMeasure`), pairwise disjointness and completeness of priority-class events `triagePosEvent i` and `triageNegEvent`, and cylinder-event probability identities. |
| `Papers/arxiv_2510_27104/ConditionalProbability.lean` | Appendices A.1–A.2 | Closed-form hierarchical priority-class probabilities $p_i^+$, inactive-AI vanishing ($p_i^+ = 0$), cumulative probabilities $\pi_S^+$, $p^- = 1 - \sum_j p_j^+$, and conditional subgroup probabilities $\mathbb{P}(b_j \mid a_i^+)$, $\mathbb{P}(\mathrm{ND} \mid a_i^+)$, $\mathbb{P}(b_j \mid a^-)$, and $\mathbb{P}(\mathrm{ND}, m_g \mid a^-)$ via `ProbabilityTheory.cond`. |
| `Papers/arxiv_2510_27104/SubgroupWaitTime.lean` | Appendix A.3 & §3.1 | Bayes' theorem routing probabilities $\mathbb{P}(a_i^+ \mid b_j)$ and $\mathbb{P}(a^- \mid b_j)$, conditional probability conservation across priority classes, and Bochner conditional expectation identities for diseased, non-diseased, and unconditional mean wait-times. |
| `Papers/arxiv_2510_27104/ReadingTimeMoments.lean` | §3.1.4 | Hyperexponential reading-time distributions as convex mixtures of `ProbabilityTheory.expMeasure`, Bochner integral formulas for first and second moments $S_k, V_k, S_-, V_-$, total-work conservation $\sum_i p_i^+ S_i + p^- S_- = S_{\mathrm{eff}}$ and $\sum_i p_i^+ V_i + p^- V_- = V_{\mathrm{eff}}$, and AI-triage invariance of unconditional moments. |
| `Papers/arxiv_2510_27104/NonPreemptiveQueue.lean` | §2.2, §3.1.3–§3.1.4 | Priority-class arrival rates $\lambda_i = p_i^+ \lambda$ and traffic intensities, FIFO Pollaczek–Khinchine baseline wait-time, non-preemptive hierarchical Cobham wait-times (Eqs. 4–5), Kleinrock's work-conservation law across priority classes and subgroups, 2-class non-preemptive priority wait-times, and single-active-AI equivalence between priority and hierarchical protocols. |
| `Papers/arxiv_2510_27104/PreemptiveQueue.lean` | §3.1.1–§3.1.2, §5.1 | Preemptive-resume 2-class priority wait-times, iterative prevalence-weighted preemptive hierarchical wait-times (line 148) and closed-form product identity $S \cdot (1/((1 - \pi_H^+ \rho)(1 - \pi_L^+ \rho)) - 1)$, arrival-weighted conservation, single-active-AI equivalence, universal equal-mean-service discipline scaling $\Delta W_j^{\mathrm{NP}} = \rho \cdot \Delta W_j^{\mathrm{P}}$ and $1/\rho$ ratio law, plus verbatim printed expressions from Eqs. (1)–(3) and line 145. |
| `Papers/arxiv_2510_27104/BrainParams.lean` | §4.2 (Table 1, Fig. 4, lines 263–300) | Clinical brain CTA/NCCT parameters (`BrainGroup`), OpenFDA 12-device CADt operating points, calibrated binormal ROC curves (`fda_binormal_calibration`), and Gaussian Taylor lower bounds `sdhRocCurve_point_gt` ($0.987 < \mathrm{sdhRocCurve}(0.215)$) and `lvoRocCurve_one_fifth_gt` ($0.97 < \mathrm{lvoRocCurve}(0.2)$). |
| `Papers/arxiv_2510_27104/Exp1Brain.lean` | §4.1.1, §5.1 (lines 321–336, Fig. 6) | Experiment 1 protocol equivalence, closed-form wait-time differences, interior ROC trade-off ($-\Delta W_{\mathrm{LVO}} > \Delta W_{\mathrm{SDH}} > 0$), traffic-intensity monotonicity and $\rho \to 1^-$ divergence, $u = 0.2$ vs. $u = 1$ operating-point bounds (`< 15` min vs. `< 50` min SDH delay, `(20, 25)` min NP-vs-P diff), constant $5/4 = 1.25$ ratio, and high-traffic ratio limit $1$. |
| `Papers/arxiv_2510_27104/Exp2Brain.lean` | §4.1.2, §5.2 (line 340) | Experiment 2 workflow constructors, closed-form preemptive formulas, strict hierarchical-vs-priority trade-off ($\Delta W_{\mathrm{LVO}}^{\mathrm{Hier}} < \Delta W_{\mathrm{LVO}}^{\mathrm{Prio}}$ and $\Delta W_{\mathrm{SDH}}^{\mathrm{Prio}} < \Delta W_{\mathrm{SDH}}^{\mathrm{Hier}}$), and joint default FDA savings ($\Delta W < 0$) across all four regimes. |
| `Papers/arxiv_2510_27104/Exp2TrafficBrain.lean` | §5.2 (line 340, Fig. 7 left) | Experiment 2 default-point traffic-intensity monotonicity of LVO and SDH wait-time savings across all four regimes on $\rho \in (0, 1)$ and $\rho \to 1^-$ divergence to $-\infty$. |
| `Papers/arxiv_2510_27104/Exp2RocBrain.lean` | §5.2 (lines 360–363, Fig. 8) | Experiment 2 AI-SDH ROC priority-protocol flip and IVT crossover $u^* \in (0, 1 - \mathrm{fdaSdhSpec})$ where $\Delta W_{\mathrm{LVO}} = \Delta W_{\mathrm{SDH}}$, SDH savings erosion along the AI-LVO ROC curve, and zero-FPR LVO delay ($\Delta W_{\mathrm{LVO}} > 0$). |
| `Papers/arxiv_2510_27104/Exp3Brain.lean` | §4.1.3, §5.3 (lines 364–367, Fig. 7 right) | Experiment 3 untriaged SAH accidental false-positive routing ($1 - \mathrm{Sp}_{\mathrm{SDH}}$), LVO/SDH wait-time invariance from Experiment 2 across all four regimes, closed-form SAH wait-time differences, default trade-off ($\Delta W_{\mathrm{LVO}}, \Delta W_{\mathrm{SDH}} < 0 < \Delta W_{\mathrm{SAH}}$), and traffic-intensity monotonicity and divergence on $(0, 1)$. |
| `Papers/arxiv_2510_27104/Exp3RocBrain.lean` | §5.3 (lines 368–378, Fig. 9) | Experiment 3 sign reversal of $\Delta W_{\mathrm{SAH}}$ along the AI-SDH ROC curve with IVT zero-crossings $u_{\mathrm{Prio}}^*, u_{\mathrm{Hier}}^* \in (1 - \mathrm{fdaSdhSpec}, 1)$, strict monotonicity of $\Delta W_{\mathrm{SDH}}$ and $\Delta W_{\mathrm{SAH}}$ along the AI-LVO ROC curve across all four regimes, and non-monotone SDH/SAH trade-off along the AI-SDH ROC curve. |
| `Papers/arxiv_2510_27104/Exp4AndErrata.lean` | §4.1.4, §5.4 (lines 407–413, Fig. 13) | Experiment 4 symbolic Group-2 accidental-FP characterization and concrete 5-group, 9-disease, 4-AI instantiation (`exp4ExampleWorkflow`, `exp4_example_outcomes`), plus all six compiling counterexamples for `## Formalization Notes`. |

## Notation & Indexing Conventions

- **0-indexed finite ranks (`Fin N`)**: Source priority ranks $1, \dots, N$ (with $1$ highest priority) are indexed by `Fin N` (`0, ..., N - 1`, with `0` highest priority); accordingly, the Appendix A.3 summation written $\sum_{i=0}^N$ over AI-positive classes on `main.tex` line 533 ranges over `i : Fin N`.
- **Same-group summation index in Appendix A.1**: On `main.tex` line 453, $\sum_{k < i}$ and $\sum_{k > i}$ range over $k \in B_i$ (diseases belonging to the same image group as condition $i$), matching line 448 directly above.
- **Second moments vs. variances in §3.1.4**: In §3.1.4 (Eqs. 4–5), the text refers to $V_k$ and $V_-$ as "variances" while displaying the second moments $\mathbb{E}[X^2] = 2S^2$ of the hyperexponential reading-time distributions; the formalization uses the second moments matching the displayed equations and Cobham's formula.
- **Statement discrepancies**: Six formula and parameter discrepancies in `arXiv:2510.27104v1` — together with compiling counterexamples on `exp1DefaultWorkflow`, `exp2DefaultWorkflow`, and `exp2SdhRoc` — are documented in `## Formalization Notes`.

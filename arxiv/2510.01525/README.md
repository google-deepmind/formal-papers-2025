# On Integer Programming for the Binarized Neural Network Verification Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor discrepancies identified when formalizing Woojin Kim and James Luedtke, *"On Integer Programming for the Binarized Neural Network Verification Problem"* (`arXiv:2510.01525v1`, `main_preprint.tex`), together with Lean 4 counterexamples on concrete binarized neural networks and the amended statements proved in this formalization.

### 1. Output-Layer Superscripts in the Single-IP (`1-IP`) Objective

- **Compiled source location (`arXiv:2510.01525v1`)**: `section2.tex`, Eq. (12a) (`eq:incorpFormObj`, lines 108–113), and `appendix.tex`, Appendix A.2, Eq. (22) (`eq:linObj`, lines 46–53).
- **Note**: In Eq. (12a), the linear objective of the unified `1-IP` formulation is written as
  $$\sum_{t \in N^{L+1} \setminus \{\bar{t}\}} \sum_{i \in N^L} 2(W_{ti}^L - W_{\bar{t}i}^L) v_{ti} + \sum_{t \in N^{L+1} \setminus \{\bar{t}\}} \Big(-\sum_{i \in N^L} (W_{ti}^L - W_{\bar{t}i}^L) + (b_t^L - b_{\bar{t}}^L)\Big) z_t,$$
  using superscript $L$ ($W_{ti}^L, b_t^L$, which are the weights and biases of the last hidden layer $\ell = L$) rather than superscript $L+1$ ($W_{ti}^{L+1}, b_t^{L+1}$, the weights and biases of the output layer $\ell = L+1$ used in $a_t^{L+1}(x^L) - a_{\bar{t}}^{L+1}(x^L)$ at the start of Eq. (22) in Appendix A.2). Lines 48–52 of Appendix A.2 repeat the superscript $L$ and also write $\hat{z}_i$ in place of $\hat{z}_t$ in the second sum of lines 50 and 52.
- **Lean counterexample**: `oneIp_literal_W_L_counterexample` in `Papers/arxiv_2510_01525/IpFormulation.lean` constructs a 1-hidden-layer BNN `literalObjNet` ($L = 1$, layer widths $(2, 2, 2)$, ternary weights in $\{-1, 0, 1\}$, nonzero integer biases) and quantized input `literalInput = ![3 / 4, 1 / 4]` at $q = 4$, $\varepsilon = 1/4$, $p = 1$, target class $\bar{t} = 0$. Across the entire $(1/4)$-perturbation ball, the hidden state is $(0, 1)$ and the output scores are $(4, -3)$, so class $0$ is strictly predicted and $(1/4)$-verified (`verifObj = -7 ≤ 0`). Every feasible `1-IP` solution yields the true verification objective `singleIpObj = -7 ≤ 0`, whereas the literal superscript-$L$ formula `literalSingleIpObj` evaluates to $+1 > 0$.
- **Amended formalization**: `singleIpObj` and `isEpsVerified_iff_singleIpObj_nonpos` in `Papers/arxiv_2510_01525/IpFormulation.lean` use the output-layer parameters $W^{L+1}, b^{L+1}$ (`net.weight (Fin.last (L + 1))` and `net.bias (Fin.last (L + 1))`) and multiplier $z_t$, establishing exact equivalence between `1-IP` and $\varepsilon$-verification for all $q > 0$.

### 2. Quantization-Grid Rounding in the $\ell_\infty$ Input-Layer Subproblem

- **Compiled source location (`arXiv:2510.01525v1`)**: `appendix.tex`, Appendix A.4 (lines 182–183).
- **Note**: For the input-layer ($\ell = 1$) variable-fixing subproblem over $X^0 = \frac{1}{q}\mathbb{Z}_+^{n^0} \cap [0, 1]^{n^0} \cap \{x^0 : \|x^0 - \bar{x}\|_\infty \le \varepsilon\}$, Appendix A.4 specifies setting $x_j^0 = \min(\bar{x}_j + \varepsilon, 1)$ when $c_i W_{ij}^1 = 1$, $x_j^0 = \max(\bar{x}_j - \varepsilon, 0)$ when $c_i W_{ij}^1 = -1$, and $x_j^0 = \bar{x}_j$ when $W_{ij}^1 = 0$. When $q\varepsilon \notin \mathbb{Z}$, $\bar{x}_j \pm \varepsilon$ does not lie on the quantization lattice $\frac{1}{q}\mathbb{Z}_+$ (for $\bar{x}_j \in \frac{1}{q}\mathbb{Z}_+$), so this point can lie outside $X^0$ and strictly exceed the true integer-constrained maximum.
- **Lean counterexample**: `linfty_literal_formula_infeasible_counterexample` in `Papers/arxiv_2510_01525/InputSubproblems.lean` evaluates `linftyCounterexampleNet` ($L = 1$, $q = 2$, $\bar{x} = (1/2, 0) \in \frac{1}{2}\mathbb{Z}_+^2 \cap [0, 1]^2$, $\varepsilon = 1/4$, where $q\varepsilon = 1/2 \notin \mathbb{Z}$) on hidden neuron $0$ with weights $(1, 1)$, bias $0$, and $c = 1$. The unrounded formula `linftyLiteralSol` yields $(3/4, 1/4) \notin \text{quantizedBox } 2\ 2$ and gives objective $1 > 3/4$ (exceeding the fixing threshold $R_0^1 / 2 = 3/4$), whereas the true $\ell_\infty$ maximum over $X^0$ is $1/2 \le 3/4$ and hidden neuron $0$ is fixed to $0$ on every perturbed input.
- **Amended formalization**: `linftyOptSol` and `sSup_linfty_varFix_eq` in `Papers/arxiv_2510_01525/InputSubproblems.lean` replace $\varepsilon$ by the lattice-aligned radius $\delta = \lfloor q\varepsilon \rfloor / q$, proving feasibility in `quantizedBox n q` and exact optimality for all $q > 0$, $\bar{x} \in \frac{1}{q}\mathbb{Z}_+^n \cap [0, 1]^n$, and $\varepsilon \ge 0$.

## Source & Attribution

- **Title**: *On Integer Programming for the Binarized Neural Network Verification Problem*
- **Author(s)**: Woojin Kim, James R. Luedtke
- **Copyright**: Copyright © 2025 Woojin Kim, James R. Luedtke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01525 (`arXiv:2510.01525v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory contains a Lean 4 formalization of Woojin Kim and James Luedtke, *"On Integer Programming for the Binarized Neural Network Verification Problem"* (`arXiv:2510.01525v1`, compiled from `main_preprint.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical definitions, integer programming formulations, polyhedral valid inequalities, closed-form input-layer subproblems, layerwise cut-generation routines, and binary-search perturbation algorithms in `arXiv:2510.01525v1` (Sections 1–5 and Appendices A.1–A.4) are formalized and verified:

- **Binarized neural network model & verification problem** (Section 2): quantized input domain $\frac{1}{q}\mathbb{Z}_+^{n^0} \cap [0, 1]^{n^0}$, ternary weights $W^\ell \in \{-1, 0, 1\}^{n^\ell \times n^{\ell-1}}$, integer biases $b^\ell \in \mathbb{Z}^{n^\ell}$, right-continuous binary step activation $\mathbf{1}_{\mathbb{R}_+}$, $\ell_p$ perturbation balls ($p \in [1, \infty]$), and $\varepsilon$-verification.
- **Linearized & single-IP (`1-IP`) formulations** (Sections 2.1–2.2, Appendices A.1–A.2 & A.4): big-$M$ propagation equivalence (Lemma 1), $\ell_1$/$\ell_\infty$ linear constraints and $\ell_2$ epigraph reformulation, and exact equivalence between the multi-class `Many-IP` and unified `1-IP` formulations (Lemma 2).
- **Single-neuron convex hull** (Section 2.3, Appendix A.3): exact polyhedral characterization of the convex hull of a single biased binary neuron via total unimodularity and Balas disjunctive programming (Theorem 3), plus strict tightness separation witnesses over the big-$M$ relaxation.
- **Layerwise variable fixing & two-variable valid inequalities** (Sections 3.1–3.2, Appendix A.4): propagation equivalence (Lemma 5), valid variable-fixing cuts (Theorem 4), closed-form solutions for the input-layer $\ell_1$, $\ell_\infty$, and two-stage $\ell_2$ subproblems and hidden-layer binary-box subproblems, and two-variable valid inequalities (Theorem 6).
- **Cut-generation, verification, and perturbation-selection algorithms** (Sections 3.3, 4.1, 4.3): `VerifyBnn` (Algorithm 1), `PhaseOneFixVar` (Algorithm 2), `PhaseTwoFixVar` (Algorithm 3), `GenTwoVarIneq` (Algorithm 4), `UpdateInApprox` (Algorithm 5), candidate scoring, inner/outer approximation invariants, tightened `1-IP` equivalence, early-termination certificates, `PerturbationSelection` binary search (Algorithm 6), and the output-margin upper bound $\bar{z}_{\mathrm{UB}}$.

Empirical neural-network training protocols and MIP solver timing tables in Section 4.3 and Appendices A.5–A.6 are computational experiments rather than formal mathematical statements and are outside the scope of formal proof.

## Section-to-Module Mapping

| Source Section (`arXiv:2510.01525v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (BNN model & $\varepsilon$-verification) | `Papers/arxiv_2510_01525/Network.lean` | `binaryStep`, `BinarizedNetwork`, `toMLPSpec`, `quantizedBox`, `lpNorm`, `perturbedInputs`, `IsEpsVerified`, `verifObj`, `witnessNet` |
| Section 2.1.1 & Appendix A.1 (Propagation constraints, Lemma 1) | `Papers/arxiv_2510_01525/IpFormulation.lean` | `IsInputPropLinear`, `IsHiddenPropLinear`, `input_prop_iff_isInputPropLinear`, `hidden_prop_iff_isHiddenPropLinear` |
| Section 2.1.2 & Appendix A.4 ($\ell_2$ epigraph) | `Papers/arxiv_2510_01525/IpFormulation.lean` | `IsInputIpFeasible`, `IsL2EpigraphFeasible`, `lpNorm_two_le_iff_exists_isL2EpigraphFeasible` |
| Section 2.2 & Appendix A.2 (`Many-IP` & `1-IP`, Lemma 2) | `Papers/arxiv_2510_01525/IpFormulation.lean` | `IsOrigIpFeasible`, `IsManyIpFeasible`, `IsSingleIpFeasible`, `singleIpObj`, `isEpsVerified_iff_singleIpObj_nonpos`, `oneIp_literal_W_L_counterexample` |
| Section 2.3 & Appendix A.3 (Single-neuron convex hull, Theorem 3) | `Papers/arxiv_2510_01525/SingleNeuronHull.lean` | `singleNeuronSet`, `singleNeuronHullSet`, `singleNeuronBigMRelaxation`, `singleNeuron_convexHull_eq` |
| Section 3.1 & Appendix A.4 ($\ell_1$, $\ell_\infty$, $\ell_2$ input subproblems) | `Papers/arxiv_2510_01525/InputSubproblems.lean` | `greedyInputBoxMax`, `sSup_l1_varFix_eq`, `linftyOptSol`, `sSup_linfty_varFix_eq`, `exists_twoStage_l2_optimal`, `twoStage_l2_maximal_subset_optimal`, `linfty_literal_formula_infeasible_counterexample` |
| Sections 3.1–3.2 (Theorem 4, Lemma 5, Theorem 6, binary-box fixing) | `Papers/arxiv_2510_01525/LayerwiseCuts.lean` | `IsVarFixed`, `IsTwoVarIneq`, `BinarizedNetwork.propEqui_binary`, `BinarizedNetwork.varFix_input_of_sSup_le`, `BinarizedNetwork.varFix_hidden_of_sSup_le`, `BinarizedNetwork.twoVarIneq_input_of_empty_or_sSup_le`, `BinarizedNetwork.twoVarIneq_hidden_of_empty_or_sSup_le`, `varFixOpt_fixedBinaryBox_eq` |
| Section 2.1.2 ($\ell_1$/$\ell_\infty$ linear constraints) & Section 3.3 (Algorithms 2–5) | `Papers/arxiv_2510_01525/Algorithms.lean` | `IsL1LinearFeasible`, `IsLinftyLinearFeasible`, `StepSoundOuter`, `updateInApprox`, `candidateScore`, `phaseOneFixedCuts`, `phaseTwoFixVar`, `genTwoVarIneq` |
| Section 3.3 (Algorithm 1 `VerifyBnn`) & Sections 4.1, 4.3 (Algorithm 6, $\bar{z}_{\mathrm{UB}}$) | `Papers/arxiv_2510_01525/PerturbationSearch.lean` | `verifyBnnPhaseTwo`, `verifyBnnPhaseTwo_sound`, `IsTightenedSingleIpFeasible`, `verifyBnn_early_true_of_upper_bound`, `pertSelRun`, `BinarizedNetwork.zUB` |

## Formalization Context

Two minor index/rounding discrepancies in the compiled preprint (`arXiv:2510.01525v1`) are documented—together with Lean counterexamples on concrete binarized neural networks and their amended statements—in `## Formalization Notes`.

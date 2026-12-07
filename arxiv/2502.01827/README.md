# Relatively-Secure LLM-Based Steganography via Constrained Markov Decision Processes (`arXiv:2502.01827v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Relatively-Secure LLM-Based Steganography via Constrained Markov Decision Processes* by Yu-Shin Huang, Chao Tian, Krishna Narayanan, and Lizhong Zheng (`arXiv:2502.01827v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Yu-Shin Huang, Chao Tian, Krishna Narayanan, and Lizhong Zheng, *Relatively-Secure LLM-Based Steganography via Constrained Markov Decision Processes* (`arXiv:2502.01827v1`, `Steganography_CMDP.tex`).

### 1. Missing $+\gamma p_1$ Term in Theorem 2 Intermediate Regime (Eq. (32) and Appendix B.1)

- **Source location**: `Steganography_CMDP.tex`, Theorem 2 item 2 (`\label{thm:2-2}`, Eq. (32), line 768) and Appendix B.1 item 2 (line 1256).
- **Note**: In the intermediate regime $b \in [b_l, b_h)$ for $p_0, p_1 \ge \frac{1}{2}$, the source prints
  $$a_0 = a_1 = -M\left(\frac{b}{2} - \mathbf{d}_0^\gamma p_0 - \mathbf{d}_1^\gamma p_1\right),$$
  where $M = \frac{1}{1 - \gamma p_0 + \gamma p_1}$ and $\mathbf{d}_s^\gamma = (1 - \gamma)\mathbf{d}(s)$. Since $\mathbf{d}_0^\gamma + \mathbf{d}_1^\gamma = 1 - \gamma$, the binding total variation constraint $d_0(p_0 - a) + d_1(p_1 - a) = \frac{b}{2}$ with $d_0 = \mathbf{d}_0^\gamma + \gamma a$ and $d_1 = 1 - d_0 = \mathbf{d}_1^\gamma + \gamma(1 - a)$ expands to
  $$\mathbf{d}_0^\gamma p_0 + (\mathbf{d}_1^\gamma + \gamma) p_1 - (1 - \gamma p_0 + \gamma p_1) a = \frac{b}{2},$$
  so the coefficient multiplying $p_1$ is $\mathbf{d}_1^\gamma + \gamma = 1 - \mathbf{d}_0^\gamma$ rather than $\mathbf{d}_1^\gamma$.
- **Formalized counterexample and repair**: `Papers.arxiv_2502_01827.erratum_eq32_printed_formula_infeasible` (`Papers/arxiv_2502_01827/CaseReduction.lean`) evaluates the printed expression on the Figure 4(a) instance `benchmarkSameSideCMDP` ($p_0 = \frac{7}{10}$, $p_1 = \frac{9}{10}$, $\mathbf{d} = (\frac{4}{5}, \frac{1}{5})$, $\gamma = \frac{1}{2}$) at budget $b = \frac{3}{10} \in [\frac{1}{10}, \frac{27}{50}) = [b_l, b_h)$, showing that the printed formula yields $a_{\text{printed}} = \frac{1}{5} < \frac{1}{2}$ and total variation cost $\frac{6}{5} > \frac{3}{10} = b$ (infeasible for $\mathbf{P2}$), whereas `sameSideMiddleAction` in `Papers/arxiv_2502_01827/SameSidePolicy.lean` uses $-M\left(\frac{b}{2} - \mathbf{d}_0^\gamma p_0 - (\mathbf{d}_1^\gamma + \gamma)p_1\right) = \frac{67}{110}$, which is feasible and globally optimal (`sameSideOptimalAction_isP2Optimal`).

### 2. Missing Scaling Factor $M$ in Appendix B.2 Dual Multipliers (Lines 1313–1315 and 1367–1369)

- **Source location**: `Steganography_CMDP.tex`, Appendix B.2 (`\label{pf:thm3}`, lines 1313–1315 and lines 1367–1369).
- **Note**: In the KKT dual multiplier assignments for Theorem 3, regime $b \in [0, b_l')$:
  1. When $|\frac{1}{2} - p_1| \ge |\frac{1}{2} - p_0|$ (lines 1313–1315), the source writes $\alpha_0 = z_1(a_0, a_1) + z_0(a_0, a_1) = -M\Psi_{p_0}(a_1)$, $\alpha_1 = z_1(a_0, a_1)$, and $\beta_0 = -z_0(a_0, a_1)$. Because $z_0(a_0, a_1) + z_1(a_0, a_1) = -(\Phi_+(a_0) - \Phi_-(a_1)) = -\Psi_{p_0}(a_1)$ without $M$, the factor $M = \frac{1}{1 - \gamma p_0 + \gamma p_1}$ is missing from $\alpha_1 = M z_1(a_0, a_1)$ and $\beta_0 = -M z_0(a_0, a_1)$ (required by stationarity Eqs. (50)–(51) when $\beta_1 = 0$, which force $\alpha_0 = \alpha_1 - \beta_0$).
  2. Symmetrically, when $|\frac{1}{2} - p_1| < |\frac{1}{2} - p_0|$ (lines 1367–1369), $\alpha_1 = M z_1(a_0, a_1)$ and $\beta_0 = -M z_0(a_0, a_1)$ require the same scaling factor $M$ so that $\beta_1 = \beta_0 - \alpha_1 = M \Psi_{p_1}(a_0)$ holds.
- **Formalized counterexample and repair**: `Papers.arxiv_2502_01827.erratum_appendixB2_unscaled_multipliers_not_stationary` (`Papers/arxiv_2502_01827/CaseReduction.lean`) verifies on `benchmarkDiffSideCMDP` at $b = \frac{1}{20}$ ($a_0 = \frac{3}{10}$, $a_1 = \frac{307}{370}$, $M = \frac{10}{13} \ne 1$) that $\alpha_0 = -M\Psi_{p_0}(a_1) \ne z_1(a_0, a_1) - (-z_0(a_0, a_1))$, while $\alpha_0 = M z_1(a_0, a_1) - (-M z_0(a_0, a_1))$. `Papers/arxiv_2502_01827/DiffSidePolicy.lean` uses the scaled multipliers $\zeta_s = M z_s(a_0, a_1)$ throughout.

### 3. State-Relabeling Symmetry in the Fourth Quadrant $p_0 > \frac{1}{2} > p_1$ (Section III.B Line 749 and Appendix C Line 1489)

- **Source location**: `Steganography_CMDP.tex`, Section III.B (line 749) and Appendix C (`\label{pf:cor1}`, line 1489).
- **Note**: Section III.B and Appendix C state that the remaining cases $p_0, p_1 \le \frac{1}{2}$ and $p_0 \ge \frac{1}{2} \ge p_1$ reduce to Theorems 2 and 3 by interchanging states `0` and `1`, which transforms $(p_0, p_1) \mapsto (p'_0, p'_1) = (1 - p_1, 1 - p_0)$ (Eqs. (95)–(96)). While $p_0, p_1 \le \frac{1}{2}$ indeed maps to $p'_0, p'_1 \ge \frac{1}{2}$ (Theorem 2), for any instance in the strict fourth quadrant $p_0 > \frac{1}{2} > p_1$ the relabeled parameters satisfy $p'_0 = 1 - p_1 > \frac{1}{2} > 1 - p_0 = p'_1$, remaining in the same quadrant rather than entering Theorem 3's domain $p'_1 \ge \frac{1}{2} > p'_0$.
- **Formalized counterexample**: `Papers.arxiv_2502_01827.erratum_appendixC_swap_preserves_sticky_quadrant` (`Papers/arxiv_2502_01827/CaseReduction.lean`) proves that $p_0 > \frac{1}{2} \wedge p_1 < \frac{1}{2}$ implies $(1 - p_1) > \frac{1}{2} \wedge (1 - p_0) < \frac{1}{2}$ for every `TwoStateStegaCMDP`.

## Source & Attribution

- **Title**: *Relatively-Secure LLM-Based Steganography via Constrained Markov Decision Processes*
- **Author(s)**: Yu-Shin Huang, Chao Tian, Krishna Narayanan, Lizhong Zheng
- **Copyright**: Copyright © 2025 Yu-Shin Huang, Chao Tian, Krishna Narayanan, Lizhong Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01827 (`arXiv:2502.01827v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems in `Papers.arxiv_2502_01827` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **CMDP Formulation and Equivalence of $\mathbf{P1}$, $\mathbf{P2}$, $\mathbf{P3}$** (`Formulation.lean`, `SameSidePolicy.lean`): models the two-state steganography Constrained Markov Decision Process (`TwoStateStegaCMDP`) on `Fin 2`, stationary randomized policies `IsStegaPolicy`, discounted trajectory occupancy measures `occupancyOfPolicy`, the functional occupancy linear program $\mathbf{P1}$, the four-variable deterministic policy problem $\mathbf{P2}$, and the perspective-function convex reparametrization $\mathbf{P3}$ using `TauCeti.realPerspective` and `InformationTheory.pmfShannonEntropyReal`. Proves $(\mathbf{P1}) = (\mathbf{P2}) = (\mathbf{P3})$ and optimality of deterministic Dirac policies (`p1_jensen_reduction`, `p1_eq_p2_optVal`, `p2_eq_p3_optVal`, `concaveOn_p3Objective`, `convexOn_p3TV`, `convex_p3Feasible`; Theorem 1 and Appendix A).
- **KKT Tangent-Line Optimality and Uniqueness** (`DualityCriteria.lean`): establishes global optimality (`p2_isMaxOn_of_dual_certificate`, `p2_isMaxOn_zero_budget`) and strict uniqueness (`p2_unique_max_of_dual_certificate`) of interior deterministic policies via supporting hyperplanes of the binary entropy perspective function, and defines the benchmark instances from Figure 4 (`benchmarkSameSideCMDP`, `benchmarkDiffSideCMDP`).
- **Closed-Form Optimal Policy for $p_0, p_1 \ge \frac{1}{2}$** (`SameSidePolicy.lean`): proves global optimality and strict uniqueness of `sameSideOptimalAction` across all three budget regimes $[0, b_l)$, $[b_l, b_h)$, and $[b_h, \infty)$ (`sameSideOptimalAction_isP2Optimal`, `sameSideOptimalAction_isP1Optimal`, `sameSideOptimalAction_unique_of_pos`, `benchmarkSameSideCMDP_optimal`; Theorem 2 and Appendix B.1), incorporating the repaired intermediate-regime formula documented in `## Formalization Notes`.
- **Closed-Form and Coupled Optimal Policy for $p_0 < \frac{1}{2} \le p_1$** (`DiffSideCoupled.lean`, `DiffSidePolicy.lean`): proves strict monotonicity of $\Phi_+$ and $\Phi_-$, strict bimonotonicity of $m(a_0, a_1)$, and uniqueness of the coupled intermediate set $S_b$ for $b \in [b_l', b_h']$ (`diffSideCoupledSet_singleton`; Appendix B.3), then proves global optimality and strict uniqueness of `diffSideOptimalAction` across $[0, b_l')$, $[b_l', b_h']$, and $(b_h', \infty)$ (`diffSideOptimalAction_isP2Optimal`, `diffSideOptimalAction_isP1Optimal`, `diffSideOptimalAction_unique_of_pos`, `benchmarkDiffSideCMDP_optimal`; Theorem 3 and Appendix B.2).
- **State-Relabeling Symmetry and Quadrant Reduction** (`CaseReduction.lean`): proves exact invariance of $\mathbf{P1}$ and $\mathbf{P2}$ under interchanging states `0` and `1` (`swapStateCMDP`, `p2Feasible_swapStateCMDP_iff`, `isP2Optimal_swapStateCMDP_iff`), establishes the closed-form optimal policy `lowSideOptimalAction` for $p_0, p_1 \le \frac{1}{2}$ (`lowSideOptimalAction_isP2Optimal`, `lowSideOptimalAction_isP1Optimal`, `lowSideOptimalAction_unique_of_pos`; Appendix C), and documents with compiling counterexamples why the strict fourth quadrant $p_0 > \frac{1}{2} > p_1$ maps to itself under state relabeling rather than reducing to Theorem 3 (`## Formalization Notes`).

## Module Organization

| Module | Contents | Source Reference |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_01827/Formulation.lean` | `TwoStateStegaCMDP`, `P1Feasible`, `P2Feasible`, `P3Feasible`, `visitationDist`, Theorem 1 (`p1_eq_p2_optVal`), convexity of $\mathbf{P3}$ | Sections II, III.A, Appendix A |
| `Papers/arxiv_2502_01827/DualityCriteria.lean` | `scaleM`, `auxZ0`, `auxZ1`, KKT optimality and uniqueness criteria, Figure 4 benchmark CMDPs | Section III.B, Appendix B |
| `Papers/arxiv_2502_01827/SameSidePolicy.lean` | `occupancyOfPolicy` flow conservation, `eta0Plus`/`eta0Minus`/`eta1Plus`/`eta1Minus`, Theorem 2 (`sameSideOptimalAction_isP2Optimal`) | Section II.C, Section III.B, Appendix B.1 |
| `Papers/arxiv_2502_01827/DiffSideCoupled.lean` | `phiPlus`, `phiMinus`, `psiZero`, `psiOne`, `diffSideCoupledSet`, singleton theorem (`diffSideCoupledSet_singleton`) | Section III.B, Appendix B.3 |
| `Papers/arxiv_2502_01827/DiffSidePolicy.lean` | Theorem 3 (`diffSideOptimalAction_isP2Optimal`, `diffSideOptimalAction_unique_of_pos`), Figure 4(b) verification | Section III.B, Appendix B.2 |
| `Papers/arxiv_2502_01827/CaseReduction.lean` | `swapStateCMDP`, `lowSideOptimalAction` ($p_0, p_1 \le \frac{1}{2}$), and `## Formalization Notes` counterexamples | Section III.B, Appendix C |
| `Papers/arxiv_2502_01827.lean` | Root module re-exporting all six formalization modules | All sections |

# Data-Driven Stabilization Using Prior Knowledge on Stabilizability and Controllability

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2510.25452v3` (*Data-Driven Stabilization Using Prior Knowledge on Stabilizability and Controllability*) by Amir Shakouri, Henk J. van Waarde, Tren M. J. T. Baltussen, and W. P. M. H. Heemels, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All declarations live inside `namespace Papers.arxiv_2510_25452` on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix, control, and linear-algebra carriers.

## Formalization Notes

Formalized source: Amir Shakouri, Henk J. van Waarde, Tren M. J. T. Baltussen, and W. P. M. H. Heemels, *Data-Driven Stabilization Using Prior Knowledge on Stabilizability and Controllability*, `arXiv:2510.25452v3`, DOI: `10.1109/TAC.2026.3740618`.

- **Theoretical results (Sections II–IV)**: All compiled definitions, lemmas, propositions, theorems, remarks, and counterexamples (Definition 1, Proposition 2, Definition 3, Example 4, Theorem 5, Example 6, Lemma 7, Lemma 8, Lemma 9, Theorem 10, Lemma 12, Lemma 13, Theorem 14, Theorem 15, Proposition 16, Lemma 17, Remark 18 including existence of a non-stabilizable pair in $\Sigma_{\mathcal{D}}$ and $\mathrm{rank}(X_+ - X_-) < n$, and the non-quadratic-stabilizability remark) are formalized and proved under standard Lean axioms.
- **Standing assumptions**: Consistent with the paper's notation (Section I Notation and Section II), where $\mathbb{N}$ denotes positive integers and $\mathcal{D}$ is collected along a trajectory $(u(0),\ldots,u(T-1), x(0),\ldots,x(T))$, the trajectory invariance results (Theorem 10(c), Theorem 10(d), the necessity direction of Theorem 15, and Proposition 16) take trajectory data `(trajStateMinus x T, trajInputMatrix u T, trajStatePlus x T)` and `0 < m`, while the remaining results (Proposition 2, Theorem 5, Theorem 10(a), Theorem 10(b), Theorem 14, the sufficiency direction of Theorem 15, Lemma 17, and Remark 18) are proved for arbitrary data matrices `(Xminus, Uminus, Xplus)`.
- **Numerical three-tank example (Section V)**: `ThreeTankExample.lean` formalizes the `arXiv:2510.25452v3` continuous-time three-tank system `(ex3Ac, ex3Bc)` ($\dot{x}_1 = -0.1 x_1 + u$, $\dot{x}_2 = 0.5 x_3 - u$, $\dot{x}_3 = -0.5 x_3$), its exact zero-order-hold discretization `(ex3AZoh, ex3BZoh)` with closed forms and degree-5 Taylor error bounds, the exact ZOH trajectory `(ex3XZohMinus, ex3Uminus, ex3XZohPlus)` from $x(0) = [0, 0, 0]^\top$ and $u = [1, 1, 1, 0, 1]$ (showing `rank = 2 < 3`, LMI feasibility, and closed-loop Schur stability of `ex3K = [-3.5289, 6.251, 0]` for all consistent stabilizable pairs), and comparison within $10^{-4}$ against the 4-decimal displayed matrices and table (`ex3Apaper`, `ex3Bpaper`, `ex3XminusTable`, `ex3XplusTable`, `ex3ThetaPaper`), noting explicitly that treating the 4-decimal rounded table without rounding tolerance yields an empty consistent set (`sigmaD_ex3Table_eq_empty`). The empirical 1,000-trial Monte Carlo simulation summary (Table I) reports simulation statistics rather than a mathematical theorem and is not formalized.

## Source & Attribution

- **Title**: *Data-Driven Stabilization Using Prior Knowledge on Stabilizability and Controllability*
- **Author(s)**: Amir Shakouri, Henk J. van Waarde, Tren M. J. T. Baltussen, W. P. M. H. Heemels
- **Copyright**: Copyright © 2026 Amir Shakouri, Henk J. van Waarde, Tren M. J. T. Baltussen, W. P. M. H. Heemels (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25452 (`arXiv:2510.25452v3`); DOI: https://doi.org/10.1109/TAC.2026.3740618; arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2510_25452/](Papers/arxiv_2510_25452/) | Formalization modules directory |
| [Defs.lean](Papers/arxiv_2510_25452/Defs.lean) | Trajectory data matrices, `SigmaD`, `SigmaDZero`, `SigmaCont`, `SigmaStab`, informativity (Definitions 1 and 3), conjugation invariance, Kalman controllable decomposition, row-space decomposition |
| [ControllabilityPK.lean](Papers/arxiv_2510_25452/ControllabilityPK.lean) | Pencil controllability (Lemma 7), trace-power spectrum criterion (Lemma 8), Schur stability on rays (Lemma 9), equivalence for $\Sigma_{\mathrm{cont}}$ (Theorem 5), scalar two-input example (Example 6, Figure 1) |
| [LMIStabilization.lean](Papers/arxiv_2510_25452/LMIStabilization.lean) | Data-driven stabilization LMI (Proposition 2, `[van2020data, Lem. 15]`), rank condition (`rank = n`), perturbation and power-invariance lemmas (Lemmas 12 and 13), motivating example (Example 4), failure of common quadratic Lyapunov certificates |
| [RankDeficientPartition.lean](Papers/arxiv_2510_25452/RankDeficientPartition.lean) | Row-space partition and pseudoinverse formula (Lemma 17), sufficiency of range conditions (Theorem 15), reduced-order LMI feasibility and soundness (Proposition 16) |
| [StabilizabilityNecessary.lean](Papers/arxiv_2510_25452/StabilizabilityNecessary.lean) | Openness of Schur stability, necessary conditions (Theorem 10), full-rank equivalence (Theorem 14), full rank-deficient iff characterization (Theorem 15), reduced-order LMI synthesis (Proposition 16), non-stabilizability and unique $B_{\mathrm{true}}$ recovery (Remark 18) |
| [ThreeTankExample.lean](Papers/arxiv_2510_25452/ThreeTankExample.lean) | Three-tank continuous-time model, exact ZOH discretization, Taylor truncation bounds, trajectory rank/range/LMI verification, gain soundness, and 4-decimal table comparison (Section V) |

# Bi-martingale optimal transport and its applications (`arXiv:2510.27451v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Karol Bołbotowski's paper *"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bi-martingale optimal transport and its applications*
- **Author(s)**: Karol Bołbotowski
- **Copyright**: Copyright © 2025 Karol Bołbotowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27451 (`arXiv:2510.27451v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled theorems, propositions, lemmas, corollaries, and analytical/numerical-formulation examples in `bimartingale_arXiv.tex` (`arXiv:2510.27451v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All definitions and theorems live inside `namespace Papers.arxiv_2510_27451` and are stated directly on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ConvexOrder`, `IsMartingaleCouplingMeasure`, `zolotarev2Dist`, `HasOneLipGrad`, `TauCeti.IsCoupling`, `TauCeti.TendstoGamma`, `TauCeti.wassersteinEDist`, `VectorMeasure`).

In Section 7.2 (`ssec:conic`, `ex:conv_dom`), the formalization establishes the exact finite-dimensional convex conic optimization equivalence for arbitrary discrete marginals and power cost $\|z\|^p$ ($p > 1$), computes exact means and second moments for the centered unit square uniform measure $\mu$, the five-point atomic measure $\nu$, and the $121 \times 121$ grid discretization $\mu_{121}$, proves mutual convex-order non-comparability and $\alpha_{\succeq_c}(\nu \mid \mu) \in (-1, 1)$, and notes that the MOSEK interior-point plots and numerical approximations ($Z_2(\mu_{121}, \nu) \approx 0.0233$, $\alpha_{\succeq_c}(\nu \mid \mu_{121}) \approx -0.8898$) in the paper correspond to external numerical optimization runs on the $121 \times 121$ mesh discretization $\mu_{121}$ (similarly for the MOSEK plots in Section 7.3, `ex:stability`, whose exact theoretical stabilization results are proved in full).

## Section-to-Module Map

| Source section | Lean module(s) | Main topics & declarations |
|:--- |:--- |:--- |
| §1.1, §2 (`sec:notation`) | `Basic.lean`, `MeasurePair.lean`, `Foundations.lean`, `VectorProkhorov.lean` | `probMoment`, martingale inner-product tests, vector Radon–Nikodym `vecRnDeriv`, `BimartingaleMeasurePair`, `couplingSpaceQ`, `bimartingalePairs` ($\Gamma Q$), `IsBimartingale`, `erealIntegral`, strict-convexity uniqueness, vector Prokhorov compactness |
| §1.1, §1.3, §5.1 (`thm:RK`, `\eqref{eq:rio}`, `\eqref{eq:Z2_convergence}`) | `ZolotarevBridge.lean`, `ZolotarevInequalities.lean` | Sign bridge for $Z_2$, `(H1)`–`(H3')`, `minDomQuadCost` ($\mathcal{C}$), second-order Kantorovich–Rubinstein identity, Rio–Bołbotowski $Z_2$–$W_2$ bounds, $Z_2 \leftrightarrow W_2$ / weak + second-moment convergence |
| §3 (`sec:M2OT`, `ssec:existence`, `ssec:3-plans`) | `DualMinorants.lean`, `LowerSemicontinuity.lean`, `Existence.lean`, `ThreePlans.lean` | `perspectiveCost`, `m2otFunctional`, `affineDualSup`, weak-* lower semicontinuity & convexity, compactness of sublevels & existence for `(M²OT)`, 3-plan equivalence (`threePlanSet`) |
| §4 (`sec:conv_dom`, `ssec:1D`) | `ConvexDominance1D.lean`, `ConvexDominance.lean` | 1D convex order characterization & universal dominant $\mu \vee \nu$, equivalence between `(M²OT)` and $\mathbb{R}^d$ optimal convex dominance (`convexDominanceInf`), existence, doubling-condition finiteness & counterexample |
| §1.3, §5 (`sec:Zol`, `ssec:RK`, `ssec:Zol_proj`) | `QuadraticBimartingale.lean`, `ZolotarevProjection.lean`, `KernelDiscrepancy.lean` | Quadratic `(M²OT)` duality, $\overline{\Gamma Q}(\mu, \nu)$ and $\overline{\Gamma}(\mu, \nu)$, convex-order characterization (`prop:cvx_order_char`), swap symmetry, 5-way `thm:RK_reinvented`, Zolotarev projection $\Pi_{\succeq_c \mu}(\nu) = \mu \curlyvee \nu$, $\alpha_{\succeq_c}$, conditional kernel Wasserstein discrepancies |
| §1.4, §6 (`sec:MOT`, `ssec:liminf`, `ssec:limsup`) | `GammaApprox.lean`, `RecoverySequence.lean`, `GammaConvergence.lean` | `HasGammaCostGrowth`, `m2otApproxFunctional` ($F_n$), `m2otLimitFunctional` ($F$), well-posedness & equicoerciveness, $\Gamma$-$\liminf$, kernel-glued recovery sequence (`recoveryPair`), admissibility & weak convergence, $\Gamma$-$\limsup$, `TendstoGamma` (`thm:Gamma`), `cor:approx_MOT`, `thm:approx_MOT_intro` |
| §7.1 (`ex:non-uniqueness`) | `NonUniquenessExample.lean` | Planar non-uniqueness of $\Pi_{\succeq_c \mu}(\nu)$ and $\mu \curlyvee \nu$, explicit potential $\overline{u}$ and coupling map $\overline{\zeta}(x, y) = x + y$, $Z_2 = 5/2$, $\mathcal{C} = 5$ |
| §7.2 (`ssec:conic`, `ex:conv_dom`) | `ConicFormulation.lean`, `Examples.lean` | Finite-dimensional convex conic reformulation (`IsConicFeasible`, `sInf_conic_eq_convexDominanceInf`), square vs. five-point example, non-comparability in convex order, $\alpha_{\succeq_c} \in (-1, 1)$, $121 \times 121$ grid second moment |
| §7.3 (`ex:stability`) | `StabilityExample.lean` | Strict uniqueness of optimal planar `(MOT)` plan `stabOptPlan` (cost $2/3$), Brückerhoff–Juillet rotated sequence singleton martingale plans (cost $1$), explicit $W_2$/$Z_2$/$\varepsilon_n$ rates, and full-sequence convergence to `stabOptPlan` |
EOF

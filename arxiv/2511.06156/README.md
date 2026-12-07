# Formalization of `arXiv:2511.06156v4`: A Note on Optimal Product Pricing

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Maximilian Schaller and Stephen Boyd,
*A Note on Optimal Product Pricing* (`arXiv:2511.06156v4`).

## Source & Attribution

- **Title**: *A Note on Optimal Product Pricing*
- **Author(s)**: Maximilian Schaller, Stephen Boyd
- **Copyright**: Copyright © 2026 Maximilian Schaller, Stephen Boyd (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06156 (`arXiv:2511.06156v4`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all theoretical definitions, constructions, structural properties, calculus derivations,
algorithmic minorization/convergence proofs, performance bounds, and counterexamples in Sections 2,
3, and 4 of `arXiv:2511.06156v4`
(`pricing.tex`):

- **Section 2 (Optimal pricing)**: logarithmic fractional price and demand coordinates, polyhedral
  constraint sets (bridged to canonical `Matrix.halfspacePolyhedron` and
  `TauCeti.IsConvexPolyhedron`), convexity and compactness of bounded polyhedra and box sets,
  utility-based demand (Equation (2)) with first-order optimality and implicit derivative
  derivation $D\mathcal{D}(p^{\mathrm{nom}}) = (\nabla^2 U(d^{\mathrm{nom}}))^{-1}$, symmetry and
  negative definiteness of $\operatorname{diag}(r^{\mathrm{nom}}) E^{\mathrm{util}}$, the Product
  Pricing Problem (PPP), smoothness (`ContDiff ℝ ⊤`), difference-of-convex decomposition (bridged to
  `NonsmoothOptimization.IsDC`), non-concavity of the profit objective, and the closed-form global
  solution in the separable diagonal-elasticity case (for both $E_{ii} \le 0$ and arbitrary
  $E_{ii} \in \mathbb{R}$).
- **Section 3 (Price constraints)**: price limits, demand limits, partial pricing,
  inter-price ratio constraints, generalized additive pricing policies ($\pi = C\theta$), parameter
  elasticity $EC$, and affine (hedonic), value-based (Cobb–Douglas), and cost-based markup
  specializations.
- **Section 4 (Solution methods)**: concavity, continuity, global minorization, subproblem
  maximizer attainment, monotone profit ascent, and iterated sequence existence/convergence for
  both the Convex-Concave Procedure (Section 4.1) and Quadratic Minorization-Maximization
  (Section 4.2, including the box-to-demand bounds, L'Hôpital continuity of `qmmBeta` at `0`,
  and sharpness of `expQuadMajorizer` at both $\hat\delta < \delta^{\max}$ and
  $\hat\delta = \delta^{\max}$); the two-product suboptimal local maximum and non-concavity proof
  (Section 4.4); and the concave secant upper bound on globally optimal profit
  using canonical `Real.expSecant` (`PaperLib.Analysis.Convex.ExpEnvelope`).
- **Section 5 (Numerical examples)**: reports empirical CVXPY/SCS/OSQP/IPOPT solver timings and
  numerical plots on synthetic instances and is not formalized.
- **Source notes**: Three minor repairable discrepancies in `pricing.tex` (Section 2.4 line 463,
  Section 2.2 lines 354 & 361, and Section 4.4 lines 792–793) are documented with compiling
  counterexamples and repairs in [`## Formalization Notes`](#formalization-notes) below.

## Module Architecture

| Module | Mathematical Role |
| :--- | :--- |
| [`Problem.lean`](Papers/arxiv_2511_06156/Problem.lean) | Logarithmic price/demand coordinates, `polyhedralPriceSet` (with `Matrix.halfspacePolyhedron` and `TauCeti.IsConvexPolyhedron` bridges), `boxPriceSet`, `profit` smoothness and DC decomposition (`NonsmoothOptimization.IsDC`), separable diagonal-elasticity closed-form solution, Section 3 practical constraints and GAM pricing policies, and box-to-demand bounds (Sections 2–3) |
| [`UtilityDemand.lean`](Papers/arxiv_2511_06156/UtilityDemand.lean) | Utility-based demand maximizer (Equation (2)) on canonical `Optimization.positiveOrthant` (`PaperLib.Optimization.GeometricProgramming.Basic`), first-order optimality, Schwarz symmetry and negative semidefiniteness of $\nabla^2 U$, implicit derivative derivation $D\mathcal{D}(p^{\mathrm{nom}}) = (\nabla^2 U(d^{\mathrm{nom}}))^{-1}$, symmetry and negative definiteness of $\operatorname{diag}(r^{\mathrm{nom}}) E^{\mathrm{util}}$, 2-product witness, and `∇²U(pNom)` evaluation-point discrepancy counterexample (Section 2.2) |
| [`Majorizers.lean`](Papers/arxiv_2511_06156/Majorizers.lean) | CCP surrogate/subproblem concavity, minorization, maximizer existence, monotone ascent, and iterated sequence convergence (`exists_ccp_seq`); QMM `qmmBeta` L'Hôpital continuity, sharp quadratic majorizer `expQuadMajorizer` (both $\hat\delta < \delta^{\max}$ and $\hat\delta = \delta^{\max}$), surrogate/QP concavity, maximizer existence, ascent, and iterated sequence convergence (`exists_qmm_seq`) (Sections 4.1–4.2) |
| [`SecantBound.lean`](Papers/arxiv_2511_06156/SecantBound.lean) | Concave secant relaxation delegating `expSecant` to canonical `Real.expSecant` (`PaperLib.Analysis.Convex.ExpEnvelope`), minimality among concave majorizers, box-induced $\delta + \pi$ bounds, and `profitUpperSurrogate` concavity, attainment, and global upper bound (Section 4.4) |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2511_06156/ExamplesAndErrata.lean) | Two-product suboptimal local maximum and non-concavity on `[-3, 3]^2`, factor-of-5 profit-value discrepancy verification (Section 4.4), joint intended-domain non-vacuity witnesses, and positive self-elasticity counterexample plus full multi-product diagonal repair (Section 2.4) |
| [`../arxiv_2511_06156.lean`](Papers/arxiv_2511_06156/) | Umbrella module `Papers.arxiv_2511_06156` re-exporting all submodules |

## Source Correspondence

All line numbers refer to
`pricing.tex`
(`arXiv:2511.06156v4`).

| Source Section / Equation | Lean Declarations |
| :--- | :--- |
| §2.1 Prices & polyhedral constraints (lines 242–279) | `logPriceChange`, `logPriceChange_eq_sub`, `priceOfLogChange`, `polyhedralPriceSet`, `polyhedralPriceSet_eq_inter_halfspacePolyhedron`, `isConvexPolyhedron_polyhedralPriceSet`, `convex_polyhedralPriceSet`, `isClosed_polyhedralPriceSet`, `isCompact_polyhedralPriceSet`, `boxPriceSet`, `boxPriceSet_eq_polyhedralPriceSet` |
| §2.2 Demand & utility-based elasticity (Equations (1)–(2), lines 280–379) | `logDemandChange`, `logDemandChange_eq_sub`, `demandOfLogChange`, `IsUtilityDemandMaximizer`, `utilityGrad_eq_of_isUtilityDemandMaximizer`, `isSymm_utilityHessian_of_contDiffAt`, `neg_utilityHessian_posSemidef_of_concaveOn`, `jacobian_eq_inv_utilityHessian`, `neg_utilityHessian_posDef_of_utility`, `utilElasticityMatrix`, `negDef_diagonal_mul_utilElasticityMatrix`, `negDef_diagonal_mul_utilElasticityMatrix_of_utility`, `isSymm_diagonal_mul_utilElasticityMatrix_of_utility`, `utilElasticityMatrix_diag_neg`, `exists_nontrivial_utilityDemand_instance`, `counterexample_util_hessian_at_pNom` |
| §2.3–2.4 Profit, PPP, smoothness & DC structure (Equation (3), lines 380–435, 757) | `revenueTerm`, `costTerm`, `profit`, `profit_eq_sub`, `sum_demand_mul_price_sub_cost_eq_profit`, `continuous_profit`, `contDiff_profit`, `convexOn_revenueTerm`, `convexOn_costTerm`, `isDC_profit`, `exists_isMaxOn_profit`, `not_concaveOn_profit_twoProduct` |
| §2.4 Independent prices and demands (lines 436–465) | `clip`, `singleProductProfit`, `isMaxOn_singleProductProfit_of_lt_neg_one`, `isMaxOn_singleProductProfit_of_neg_one_le_le_zero`, `isMaxOn_profit_diagonal`, `counterexample_separable_pos_elasticity`, `isMaxOn_singleProductProfit_of_pos`, `isMaxOn_profit_diagonal_of_any` |
| §3 Practical constraints & pricing policy (§3.1–§3.2, Equation (4), lines 466–613) | `price_bounds_iff_logPriceChange`, `demand_bounds_iff_logDemandChange`, `partialPricing_price_eq_nom`, `interPriceRatio_iff`, `gamDesignMatrix`, `gamPriceChange`, `delta_gamPriceChange`, `affinePolicy_eq_dotProduct`, `valueBasedPriceRatio_eq_prod_rpow`, `costBasedPrice_eq_mul_exp`, `costBasedMarkup_eq_exp` |
| §4.1 Convex-concave procedure (Equation (5), lines 635–680) | `ccpSurrogate`, `ccpSubproblemObj`, `ccpSurrogate_self`, `ccpSurrogate_le_profit`, `concaveOn_ccpSurrogate`, `concaveOn_ccpSubproblemObj`, `exists_isMaxOn_ccpSubproblemObj`, `profit_le_of_ccp_step`, `tendsto_profit_of_ccp_seq`, `exists_ccp_seq` |
| §4.2 Quadratic minorization-maximization (Equations (6)–(7), lines 681–754) | `posPartMatrix`, `negPartMatrix`, `demandUpperBound`, `demandLowerBound`, `mulVec_le_demandUpperBound`, `mulVec_le_min_demandUpperBound`, `qmmBeta`, `half_le_qmmBeta`, `tendsto_qmmBeta_zero`, `continuous_qmmBeta`, `expQuadMajorizer`, `exp_le_expQuadMajorizer`, `expQuadMajorizer_sharp`, `expQuadMajorizer_sharp_eq`, `qmmSurrogate`, `qmmSubproblemObj`, `concaveOn_qmmSurrogate`, `concaveOn_qmmSubproblemObj`, `exists_isMaxOn_qmmSubproblemObj`, `profit_le_of_qmm_step`, `tendsto_profit_of_qmm_seq`, `exists_qmm_seq` |
| §4.4 Local maxima example (lines 776–800) | `twoProductRNom`, `twoProductκNom`, `twoProductE`, `twoProductBox`, `profit_twoProduct_eq`, `exists_suboptimal_localMax_twoProduct`, `not_concaveOn_profit_twoProduct`, `twoProduct_profit_discrepancy` |
| §4.4 Upper bound on optimal profit (lines 802–815) | `expSecant` (`Real.expSecant`), `exp_le_expSecant`, `expSecant_le_of_concaveOn`, `demandPlusPrice_bounds_of_box`, `demandPlusPrice_bounds_of_box_and_demand`, `profitUpperSurrogate`, `concaveOn_profitUpperSurrogate`, `exists_isMaxOn_profitUpperSurrogate`, `profit_le_profitUpperSurrogate`, `profit_le_of_isMaxOn_profitUpperSurrogate` |

## Formalization Notes

Notes on statement discrepancies encountered when formalizing Maximilian Schaller and Stephen
Boyd, *A Note on Optimal Product Pricing* (`arXiv:2511.06156v4`,
`pricing.tex`).

### 1. Downward-Sloping Condition ($E_{ii} \le 0$) in the Separable Closed-Form Solution (Section 2.4, `pricing.tex:463`)

- **Source location**: `pricing.tex`, Section 2.4
  (*Independent prices and demands*, lines 436–465).
- **Statement discrepancy**: In Section 2.2 (line 311), the paper states that it makes no
  structural assumptions on the elasticity matrix $E$, while noting that in almost all practical
  cases $E_{ii} < 0$. In Section 2.4 (lines 443–464), for diagonal $E$ and box constraints
  $\pi_i^{\min} \le \pi_i \le \pi_i^{\max}$, the paper gives the clipped interior stationary
  point when $E_{ii} < -1$ and states (`pricing.tex:463`): *"When $E_{ii} \geq -1$, the solution
  is $\pi_i^\star = \pi_i^{\mathrm{max}}$."*
- **Mathematical explanation**: The single-product profit objective
  $$f_i(\pi_i) = r_i^{\mathrm{nom}} e^{(E_{ii} + 1)\pi_i} - \kappa_i^{\mathrm{nom}} e^{E_{ii}\pi_i}$$
  has derivative
  $$f_i'(\pi_i) = e^{E_{ii}\pi_i}\bigl(r_i^{\mathrm{nom}}(E_{ii} + 1) e^{\pi_i} - \kappa_i^{\mathrm{nom}} E_{ii}\bigr).$$
  When $-1 \le E_{ii} \le 0$ (and $r_i^{\mathrm{nom}}, \kappa_i^{\mathrm{nom}} > 0$), we have
  $E_{ii} + 1 \ge 0$ and $-E_{ii} \ge 0$, so $f_i'(\pi_i) > 0$ everywhere and $f_i$ is indeed
  globally maximized on $[\pi_i^{\min}, \pi_i^{\max}]$ at $\pi_i^{\max}$. However, when
  $E_{ii} > 0$, $f_i'(\pi_i)$ is negative below
  $\log\bigl(\frac{\kappa_i^{\mathrm{nom}} E_{ii}}{r_i^{\mathrm{nom}}(E_{ii} + 1)}\bigr)$ and
  positive above it, so $f_i$ is quasiconvex rather than monotone and attains its maximum on
  $[\pi_i^{\min}, \pi_i^{\max}]$ at one of the two endpoints
  $\arg\max_{\pi \in \{\pi_i^{\min}, \pi_i^{\max}\}} f_i(\pi)$, which can be $\pi_i^{\min}$
  rather than $\pi_i^{\max}$.
- **Counterexample (`ExamplesAndErrata.lean`)**:
  `Papers.arxiv_2511_06156.counterexample_separable_pos_elasticity` verifies that for $n = 1$,
  $r_1^{\mathrm{nom}} = 1$, $\kappa_1^{\mathrm{nom}} = 2$, $E_{11} = 1 \ge -1$, and
  $[\pi_1^{\min}, \pi_1^{\max}] = [-\log 2, 0]$,
  $$f_1(0) = -1 < -\frac{3}{4} = f_1(-\log 2).$$
- **Repaired statements**:
  - `Papers.arxiv_2511_06156.isMaxOn_singleProductProfit_of_neg_one_le_le_zero` and
    `Papers.arxiv_2511_06156.isMaxOn_profit_diagonal` formalize $\pi_i^\star = \pi_i^{\max}$
    under $-1 \le E_{ii} \le 0$.
  - `Papers.arxiv_2511_06156.isMaxOn_singleProductProfit_of_pos` and
    `Papers.arxiv_2511_06156.isMaxOn_profit_diagonal_of_any` establish the sharp endpoint
    maximizer characterization for $E_{ii} > 0$ and arbitrary diagonal $E$.

### 2. Evaluation Point of $\nabla^2 U$ in Utility-Based Demand Linearization (Section 2.2, `pricing.tex:354`, `pricing.tex:361`)

- **Source location**: `pricing.tex`, Section 2.2
  (*Utility-based demand*, lines 330–378, specifically lines 354 and 361).
- **Statement discrepancy**: For $d = \mathcal{D}(p) = \arg\max_{\tilde d} (U(\tilde d) - p^T \tilde d)$,
  `pricing.tex:354` and `pricing.tex:361` write
  $$D\mathcal{D}(p^{\mathrm{nom}}) = \bigl(\nabla^2 U(p^{\mathrm{nom}})\bigr)^{-1}, \qquad
    E^{\mathrm{util}} = \operatorname{diag}(d^{\mathrm{nom}})^{-1}
    \bigl(\nabla^2 U(p^{\mathrm{nom}})\bigr)^{-1} \operatorname{diag}(p^{\mathrm{nom}}),$$
  evaluating the Hessian $\nabla^2 U$ at the nominal price $p^{\mathrm{nom}}$ rather than the
  nominal demand $d^{\mathrm{nom}} = \mathcal{D}(p^{\mathrm{nom}})$.
- **Mathematical explanation**: At an interior maximizer $d = \mathcal{D}(p) > 0$, the first-order
  optimality condition is $\nabla U(\mathcal{D}(p)) = p$. Differentiating with respect to $p$ at
  $p^{\mathrm{nom}}$ by the chain rule yields
  $$\nabla^2 U(d^{\mathrm{nom}}) \, D\mathcal{D}(p^{\mathrm{nom}}) = I, \qquad
    D\mathcal{D}(p^{\mathrm{nom}}) = \bigl(\nabla^2 U(d^{\mathrm{nom}})\bigr)^{-1}.$$
  Because $U : \mathbb{R}_+^n \to \mathbb{R}$ is a function of demand (not price), evaluating
  $\nabla^2 U$ at $p^{\mathrm{nom}}$ fails in general whenever $d^{\mathrm{nom}} \neq p^{\mathrm{nom}}$.
  The qualitative symmetry and negative-definiteness conclusions for
  $\operatorname{diag}(r^{\mathrm{nom}}) E^{\mathrm{util}}$ remain valid once
  $\nabla^2 U$ is evaluated at $d^{\mathrm{nom}}$.
- **Counterexample (`UtilityDemand.lean`)**:
  `Papers.arxiv_2511_06156.counterexample_util_hessian_at_pNom` verifies that for the strictly
  concave, strictly increasing utility $U(d) = \log d$ on $(0, \infty)$ with demand map
  $\mathcal{D}(p) = 1/p$, at $p^{\mathrm{nom}} = 2$ and $d^{\mathrm{nom}} = 1/2$,
  $$D\mathcal{D}(2) = -\frac{1}{4} = \bigl(U''(1/2)\bigr)^{-1} \neq -4 = \bigl(U''(2)\bigr)^{-1}.$$
- **Repaired statements (`UtilityDemand.lean`)**:
  - `Papers.arxiv_2511_06156.jacobian_eq_inv_utilityHessian` proves
    $D\mathcal{D}(p^{\mathrm{nom}}) = (\nabla^2 U(\mathcal{D}(p^{\mathrm{nom}})))^{-1}$ from the
    first-order optimality condition and chain rule.
  - `Papers.arxiv_2511_06156.negDef_diagonal_mul_utilElasticityMatrix_of_utility` proves symmetry,
    negative definiteness of $\operatorname{diag}(r^{\mathrm{nom}}) E^{\mathrm{util}}$, and
    $E^{\mathrm{util}}_{ii} < 0$ directly from concavity and $C^2$ regularity of $U$ at
    $d^{\mathrm{nom}} = \mathcal{D}(p^{\mathrm{nom}})$.

### 3. Factor-of-5 Scaling in Reported Two-Product Profit Values (Section 4.4, `pricing.tex:792`–`793`)

- **Source location**: `pricing.tex`, Section 4.4
  (*Local maxima*, lines 781–794, specifically lines 792–793).
- **Statement discrepancy**: For $n = 2$, $r^{\mathrm{nom}} = (1, 1)$,
  $\kappa^{\mathrm{nom}} = (1, 1/2)$, $E = \begin{bmatrix} -2 & 1 \\ 1 & -2 \end{bmatrix}$, and
  $\mathcal{P} = [-3, 3]^2$, `pricing.tex:791`–`793` state that *"there is a local maximum at
  $\pi = (0.703, 3)$ with profit $1.024$ and a global maximum at $\pi = (3, 0.002)$ with profit
  $2.018$."*
- **Mathematical explanation**: Evaluating the paper's profit formula
  $$P(x, y) = e^{-x + y} - e^{-2x + y} + e^{x - y} - \tfrac{1}{2} e^{x - 2y}$$
  at these two points gives $P(0.703, 3) \approx 5.1190$ and $P(3, 0.002) \approx 10.0901$ —
  exactly $5$ times the reported numbers $1.024$ and $2.018$ (consistent with scaling
  $(r^{\mathrm{nom}}, \kappa^{\mathrm{nom}})$ by $5$ without rescaling the printed objective
  values). The non-unimodality conclusion (a genuine suboptimal local maximum near $(0.703, 3)$
  with strictly smaller profit than the global maximum near $(3, 0.002)$) is unaffected.
- **Verification (`ExamplesAndErrata.lean`)**:
  - `Papers.arxiv_2511_06156.twoProduct_profit_discrepancy` proves
    $P(0.703, 3) > 5$ and $P(3, 0.002) > 10$.
  - `Papers.arxiv_2511_06156.exists_suboptimal_localMax_twoProduct` and
    `Papers.arxiv_2511_06156.not_concaveOn_profit_twoProduct` rigorously establish the suboptimal
    local maximum and non-concavity of $P$ on $[-3, 3]^2$.

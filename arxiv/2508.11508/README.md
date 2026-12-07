# Augmented Lagrangian Solvers for Poroelasticity with Fracture Contact Mechanics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Marius Nevland, Inga Berre, Jakub Wiktor Both, and Eirik Keilegavlen**, *Augmented Lagrangian Solvers for Poroelasticity with Fracture Contact Mechanics*, `arXiv:2508.11508v2` (`Manuscript_Revised.tex`, March 2026).

## Formalization Notes

Source: Marius Nevland, Inga Berre, Jakub Wiktor Both, and Eirik Keilegavlen, *Augmented Lagrangian Solvers for Poroelasticity with Fracture Contact Mechanics*, `arXiv:2508.11508v2` (`Manuscript_Revised.tex`, March 2026).

Two minor statement discrepancies in `Manuscript_Revised.tex` (`arXiv:2508.11508v2`) were identified during formalization and resolved with explicit Lean witnesses and amended theorems.

---

### 1. Asymptotic $c \to \infty$ Convergence of Regularized Complementarity Functions

- **Source location**: Section 3.2 (*The implicit return map method*, `Manuscript_Revised.tex`, line 429, `arXiv:2508.11508v2`).
- **Source statement**: *"Here it directly controls the strength of the regularization, and as $c \to \infty$, the regularized complementarity functions (35a) and (35b) converge to the exact functions (26) and (27)."*
- **Note**: At fixed distinct traction iterates $\bm{\lambda} \ne \bm{\lambda}^{(k)}$, the unscaled regularized complementarity functions $\mathcal{C}_n^{(k)}$ and $\mathcal{C}_\tau^{(k)}$ do not converge pointwise to $\mathcal{C}_n$ and $\mathcal{C}_\tau$ as $c \to \infty$:
  1. On a closed fracture ($[[\bm{u}]]_n = g(\bm{u})$) with strictly compressive normal tractions $\lambda_n^{(k)} = -2 < 0$ and $\lambda_n = -1 < 0$, $\mathcal{C}_n^{(k)}(c) = 1$ whereas $\mathcal{C}_n(c) = 0$ for every $c > 0$, leaving a constant $O(1)$ lag $\mathcal{C}_n^{(k)}(c) - \mathcal{C}_n(c) = \lambda_n - \lambda_n^{(k)} = 1 \ne 0$. Analogously, at zero tangential slip increment $[[\dot{\bm{u}}]]_\tau = \bm{0}$ with positive friction coefficient $\mu = 1/2 > 0$, $\lambda_n = -2 < 0$, and distinct stick tractions inside the Coulomb disk, $\mathcal{C}_\tau^{(k)}(c) - \mathcal{C}_\tau(c) = b(\bm{\lambda}_\tau^{(k)} - \bm{\lambda}_\tau) \ne \bm{0}$ is nonzero and independent of $c$.
  2. Under non-converged interpenetration ($[[\bm{u}]]_n < g(\bm{u})$), $\mathcal{C}_n^{(k)}(c)$ diverges to $+\infty$ as $c \to \infty$.
- **Lean counterexamples** (`Papers/arxiv_2508_11508/ReturnMapSolvers.lean`):
  - `Papers.arxiv_2508_11508.regNormalComplFun_closed_lag_witness`
  - `Papers.arxiv_2508_11508.not_tendsto_regNormalComplFun_sub_normalComplFun_atTop`
  - `Papers.arxiv_2508_11508.not_tendsto_regTangentialComplFun_sub_tangentialComplFun_atTop`
  - `Papers.arxiv_2508_11508.tendsto_regNormalComplFun_atTop_of_lt`
- **Amended statements** (`Papers/arxiv_2508_11508/ReturnMapSolvers.lean`):
  1. **Rescaled $O(1/c)$ function convergence**: after dividing by $c > 0$, $\lvert c^{-1}\mathcal{C}_n^{(k)}(c) - c^{-1}\mathcal{C}_n(c)\rvert \le \lvert \lambda_n - \lambda_n^{(k)}\rvert / c \to 0$ (with common limit $\max(0, -([[\bm{u}]]_n - g(\bm{u})))$) and $\lVert c^{-1}\mathcal{C}_\tau^{(k)}(c) - c^{-1}\mathcal{C}_\tau(c)\rVert \to 0$ as $c \to \infty$ (`tendsto_one_div_mul_regNormalComplFun_sub_atTop`, `tendsto_one_div_mul_regNormalComplFun_atTop`, `tendsto_one_div_smul_regTangentialComplFun_sub_atTop`).
  2. **Painlevé–Kuratowski convergence of the regularized contact zero sets**: for every sequence $c_m \to +\infty$, every $\mu > 0$, and every fixed previous traction pair $\bm{\lambda}^{(k)}$, the zero sets of Equations (35a)–(35b) converge in the Painlevé–Kuratowski sense ($\liminf = \limsup$) to the exact Signorini–Coulomb contact zero set of Equations (26)–(27) (`seqSetLiminf_regContactZeroSet_eq`, `seqSetLimsup_regContactZeroSet_eq`).

---

### 2. Outer-Loop Augmentation Parameter Schedule ($\max$ vs $\min$)

- **Source location**: Section 4.1 (*Main objectives*, `Manuscript_Revised.tex`, line 500, `arXiv:2508.11508v2`), compared with Section 3.2 (*The implicit return map method*, line 429).
- **Source statement**: Section 3.2 states *"Speedup of the outer loop may be achieved by gradually increasing $c$ with increasing outer loop iterations. Since $c$ need not be taken to infinity to obtain convergence, one may define an upper limit for its value and stop the increase once this limit is reached."* Section 4.1 then writes: *"Specifically, if $c$ denotes the starting value, our update strategy is $c^{(k)}=\max(10^3, 10^k \cdot c)$, with $k$ denoting the outer loop iteration of IRM. The value is reset back to $c$ for each new time step."*
- **Note**: Writing $\max(10^3, 10^k \cdot c)$ in place of $\min(10^3, 10^k \cdot c)$ imposes a lower floor of $10^3$ rather than an upper cap of $10^3$: for every tested starting value $c < 10^3$ (such as $10^{-3}, 10^{-2}, 10^{-1}, 1, 10, 10^2$), $c^{(0)} = \max(10^3, c) = 10^3 \ne c$ fails to initialize at $c$ (collapsing all starting values $c \le 10^3$ at $k = 0$), and for every $c > 0$, $\max(10^3, 10^k \cdot c) \to +\infty$ as $k \to \infty$ rather than stopping at $10^3$.
- **Lean counterexamples** (`Papers/arxiv_2508_11508/Benchmarks.lean`):
  - `Papers.arxiv_2508_11508.paperIRMScheduleLiteral_zero_of_lt`
  - `Papers.arxiv_2508_11508.paperIRMScheduleLiteral_zero_eq_of_le`
  - `Papers.arxiv_2508_11508.paperIRMScheduleLiteral_benchmark_counterexamples`
  - `Papers.arxiv_2508_11508.tendsto_paperIRMScheduleLiteral_atTop`
- **Amended statement** (`Papers/arxiv_2508_11508/Benchmarks.lean`):
  - Defining `irmAugmentationSchedule cMax c k := min cMax (10 ^ k * c)` (instantiated with $c_{\max} = 10^3$) starts at $c^{(0)} = c$ whenever $c \le c_{\max}$ (`irmAugmentationSchedule_zero`), is monotonically nondecreasing in $k$ for $c \ge 0$ (`monotone_irmAugmentationSchedule`), obeys the upper cap $c^{(k)} \le c_{\max}$ (`irmAugmentationSchedule_le_cMax`), and stabilizes at $c_{\max}$ after finitely many outer iterations for $c > 0, c_{\max} > 0$ (`exists_irmAugmentationSchedule_eq_cMax`).

## Source & Attribution

- **Title**: *Augmented Lagrangian Solvers for Poroelasticity with Fracture Contact Mechanics*
- **Author(s)**: Marius Nevland, Inga Berre, Jakub Wiktor Both, Eirik Keilegavlen
- **Copyright**: Copyright © 2025–2026 Marius Nevland, Inga Berre, Jakub Wiktor Both, Eirik Keilegavlen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11508v2 (`arXiv:2508.11508v2`, revised March 2026); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, governing equations, solver formulations, equivalence derivations, and analytical mechanisms in Sections 2–4 of `arXiv:2508.11508v2` (`Manuscript_Revised.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture hypotheses, inside `namespace Papers.arxiv_2508_11508`:

- **Mixed-dimensional poroelasticity with Coulomb fracture contact (Section 2)**: dimension-reduced specific volume $\mathcal{V}_i = a_i^{D - d_i}$, interface trace/extension projections, orthogonal normal-tangential decompositions, slightly compressible fluid density, matrix, cubic-law fracture, arithmetic-average intersection, and cubic interface permeabilities, Darcy volumetric and averaged interface fluxes with upstream density weighting, extended Hooke–Biot poroelastic stress bridged to `Elasticity.biotStressField`, matrix porosity, gravitational body force, mixed-dimensional fluid mass and momentum balance residuals, interface force balance and Newton's third law, Signorini nonpenetration complementarity, shear-dilation fracture gap $g(\bm{u}) = \tan(\psi)\lVert[[\bm{u}]]_\tau\rVert$, Coulomb friction with non-negative frictional dissipation, volumetric and hydraulic apertures, and internal/tip boundary conditions.
- **Generalized Newton Method and nonsmooth complementarity calculus (Section 3.1)**: exactness of the Hüeber–Stadler–Wohlmuth normal and tangential complementarity functions for all $c > 0$ and $\mu > 0$ (with sharpness counterexamples at $c \le 0$ and frictionless $\mu = 0$ characterization), augmentation-parameter invariance of solution sets, global Lipschitz continuity and Rademacher Lebesgue almost-everywhere Fréchet differentiability, exact three-regime Clarke generalized Jacobians (`VariationalAnalysis.clarkeJacobian`) of normal complementarity and Hilbert-space tangential complementarity Jacobians, Primal-Dual Active Set (PDAS) linearization equivalence, and GNM iteration properties.
- **Implicit Return Map (IRM / Uzawa) and Return-Map Stabilized Generalized Newton (GNM-RM) (Sections 3.2–3.3)**: Hilbert metric projection variational characterizations and Lipschitz bounds for the Simo–Laursen return maps, max-function fixed-point reformulations, the headline equivalence between IRM outer iterations and regularized complementarity systems (`isIRMStep_iff_regularizedSystemResidual_eq_zero`), graph-to-function single-valuedness (`existsUnique_regComplFun_eq_zero`), implicit Uzawa fixed-point and sequential limit exactness across bounded variable schedules $0 < c_{\min} \le c^{(k)} \le c_{\max}$, Q-linear contraction factor $K_n / (K_n + c)$ on compliant closed contact, asymptotic $c \to \infty$ $1/c$-rescaled and Painlevé–Kuratowski zero-set convergence (`seqSetLiminf_regContactZeroSet_eq`, `seqSetLimsup_regContactZeroSet_eq`), and GNM-RM cone feasibility, local Q-quadratic/Q-superlinear convergence preservation, clipped-stick kink equality, and explicit two-step anti-cycling stabilization (`antiCycling_gnm_two_cycle` vs `antiCycling_gnmrm_two_step_root`).
- **Discretization norms, constitutive hierarchy, solver schedules, and 2D/3D geothermal realizations (Sections 3.4 & 4)**: Section 4 reports numerical experiments executed in PorePy, Gmsh, and PETSc (33,830-cell 2D and 16,405-cell 3D MPFA/MPSA finite-volume meshes solved by GMRES with Schur-complement AMG/ILU($n$) preconditioning). Rather than re-running external mesh software, `Benchmarks.lean` formalizes all mathematical structures and analytical claims underlying Sections 3.4 and 4: cell-volume weighted Euclidean norms and two-sided `PiLp 2` equivalence, the strict constitutive coupling hierarchy across Models A, B, and C under active shear dilation, non-converged aperture cutoff positivity and exact agreement on converged Signorini states, the outer-loop IRM augmentation schedule, Simunek-style adaptive time-stepping and four-halving recomputation termination, Table 3 crystalline geothermal rock constants, 3D boundary-stress anisotropy slip amplification and hydrostatic Phase-1 vs Phase-2 slip thresholds, and concrete non-degenerate 2D and 3D coupled poroelastic-contact realizations satisfying all governing PDE, interface, contact, complementarity, and solver-step conditions simultaneously.

See `## Formalization Notes` for two minor statement discrepancies noted during formalization.

## Section-to-Module Mapping

| Paper section (`Manuscript_Revised.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2.1–2.4 & Section 3 definitions | [`Papers/arxiv_2508_11508/Defs.lean`](Papers/arxiv_2508_11508/Defs.lean) | Mixed-dimensional geometry, conservation and constitutive laws, fracture contact mechanics, complementarity functions, return maps, regularized residuals, and solver predicates |
| Section 3.1 | [`Papers/arxiv_2508_11508/ComplementarityGNM.lean`](Papers/arxiv_2508_11508/ComplementarityGNM.lean) | Complementarity exactness and $c$-invariance, Rademacher a.e. differentiability, Clarke generalized Jacobians, PDAS equivalence, and GNM properties |
| Section 3.2 & Section 3.3 | [`Papers/arxiv_2508_11508/ReturnMapSolvers.lean`](Papers/arxiv_2508_11508/ReturnMapSolvers.lean) | Hilbert projection geometry, IRM ↔ regularized complementarity equivalence, Uzawa limits and contraction rate, asymptotic $c \to \infty$ analysis, and GNM-RM quadratic convergence, kink equality, and anti-cycling |
| Section 3.4 & Section 4 | [`Papers/arxiv_2508_11508/Benchmarks.lean`](Papers/arxiv_2508_11508/Benchmarks.lean) | Cell-volume weighted Euclidean norm, Models A/B/C hierarchy, aperture cutoff consistency, IRM schedule, adaptive time-stepping termination, crystalline rock & 3D stress slip mechanics, and 2D/3D coupled realizations |
| Umbrella export | [`Papers/arxiv_2508_11508.lean`](Papers/arxiv_2508_11508/) | Public re-export of all modules for `Papers.arxiv_2508_11508` |

# Second-Order Energy-Stable Scheme for a Sixth-Order Microemulsion Model (`arXiv:2503.23516`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: Natasha S. Sharma, Giordano Tierra, *"Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model"*, `arXiv:2503.23516v1` (arXiv submitted `2025-03-30`, updated `2025-04-01`; journal version published `2025-07-18`), DOI: https://doi.org/10.1137/24m168060x (`ME_GTCNSS.tex`).

Below we document four mathematical statement and proof discrepancies in Section 3 of `arXiv:2503.23516v1`, together with the compiling counterexamples on canonical Sobolev spaces (`TauCeti.W1p`) and the sharp amended statements proved under standard Lean axioms in `Papers/arxiv-2503.23516/`. Routine formalization hypotheses that are standard or tacit in the numerical-analysis setting (such as finite-measure connected/convex open domains, finite-dimensional conforming finite-element subspaces $\Phi_h, M_h, \Sigma_h \subseteq W^{1,2}(\Omega) \cap L^\infty(\Omega)$, and positive parameters $\beta, \lambda, M, \Delta t > 0$ and $g_2 \ge 0$) are made explicit quietly in theorem signatures and are not listed below unless their omission alters the statement on standard conforming spaces.

---

### 1. Step-$n$ Compatibility in the Discrete Energy Law (Section 3.2, Lemma 3.2)

- **Source location**: `ME_GTCNSS.tex`, lines 478--550 (Lemma 3.2, discrete energy law and discrete mass conservation), together with the initialization on lines 374--381.
- **Note**:
  Lemma 3.2 states that if $1 \in M_h$, any step $(\phi^n, \mu^n, \sigma^n) \mapsto (\phi^{n+1}, \mu^{n+1}, \sigma^{n+1})$ solving the fully discrete scheme satisfies the discrete energy law
  $$\frac{1}{\Delta t}\bigl(E(\phi^{n+1}, \sigma^{n+1}) - E(\phi^n, \sigma^n)\bigr) + M \|\nabla \mu^{n+1/2}\|_{L^2(\Omega)}^2 = 0.$$
  In lines 537--546 of the proof, the third equation of the fully discrete scheme at step $n + 1$ is subtracted from the same variational equation at step $n$:
  $$(\sigma^n, \bar\sigma) = (\nabla \phi^n, \nabla \bar\sigma) \quad \forall\, \bar\sigma \in \Sigma_h.$$
  Along a discrete trajectory, this compatibility holds automatically for every step $n \ge 1$ from the previous step's third equation, but at $n = 0$ the $L^2$-projection initialization $\phi^0 = \Pi_{\Phi_h}\phi_0$, $\sigma^0 = \Pi_{\Sigma_h}(-\Delta \phi_0)$ (lines 374--381) need not satisfy $(\sigma^0, \bar\sigma) = (\nabla \phi^0, \nabla \bar\sigma)$ on $\Sigma_h$. Without step-$n$ compatibility, the left-hand side of the discrete energy law equals the residual
  $$\frac{\lambda}{\Delta t}\bigl((\nabla \phi^n, \nabla \sigma^{n+1/2}) - (\sigma^n, \sigma^{n+1/2})\bigr),$$
  which can be nonzero. (Note also that $1 \in M_h$ is needed only for discrete mass conservation, not for the discrete energy law, and lines 529 and 533 contain minor display omissions of $\beta$ and $\nabla$.)
- **Lean counterexample**:
  `Papers.arxiv_2503_23516.not_fullyDiscrete_energy_law_without_compat` (`Papers/arxiv-2503.23516/Counterexamples.lean`) on the bounded convex 1D domain `unitBox1D` $= (0, 1)$ with finite-dimensional conforming space $\Phi_h = M_h = \Sigma_h = \mathrm{span}\{1\} \subseteq H^1((0,1)) \cap L^\infty((0,1))$ ($1 \in M_h$) and parameters $h_0 = \beta = g_2 = g_0 = \lambda = M = \Delta t = 1$: starting from $(\phi^0, \mu^0, \sigma^0) = (0, 0, 1)$, the state $(\phi^1, \mu^1, \sigma^1) = (0, 0, 0)$ solves `SolvesFullyDiscreteStep`, while the left-hand side of the discrete energy law evaluates to $-\frac{1}{2} < 0$.
- **Amended statements**:
  `fullyDiscrete_energy_law_defect` (exact residual identity), `fullyDiscrete_energy_law` (assuming step-$n$ compatibility), `fullyDiscrete_energy_law_succ` (unconditional for all transitions $n + 1 \mapsto n + 2$ along any `SolvesFullyDiscreteSeq`), and `fullyDiscrete_energy_telescope` (`Papers/arxiv-2503.23516/FullyDiscreteScheme.lean`).

---

### 2. Zero-Mean, Subspace-Inclusion, and Parameter-Sign Hypotheses in the Uniform $L^2$ Bound (Section 3.2, Corollary 3.3)

- **Source location**: `ME_GTCNSS.tex`, lines 557--590 (Corollary 3.3, uniform $L^2$ bound).
- **Note**:
  Corollary 3.3 states that if $E(\phi^0, \sigma^0) \le E_0$, then any solution of the fully discrete scheme satisfies
  $$\|\phi^{n+1}\|_{L^2(\Omega)}^2 \le 2 C_P^4 \lambda^{-1} E_0.$$
  Three hypotheses used in lines 572--589 of the proof are omitted from the statement:
  1. **Zero mean (or mean subtraction)**: line 573 applies the homogeneous Poincaré inequality $\|\phi^{n+1}\|_{L^2} \le C_P \|\nabla \phi^{n+1}\|_{L^2}$, which under Neumann boundary conditions requires $\int_\Omega \phi^{n+1}\,dx = 0$ (ensured by $\int_\Omega \phi^0\,dx = 0$ and $1 \in M_h$, or applied after subtracting the conserved mean when $1 \in \Phi_h$).
  2. **Subspace inclusion $\Phi_h \subseteq \Sigma_h$**: line 574 writes $\|\nabla \phi^{n+1}\|_{L^2}^2 = (\sigma^{n+1}, \phi^{n+1})$ by testing the third equation of the fully discrete scheme with $\bar\sigma = \phi^{n+1}$, which requires $\Phi_h \subseteq \Sigma_h$ (as well as step-$0$ compatibility so the discrete energy law telescopes from $l = 0$).
  3. **Nonnegative $g_0 \ge 0$ for the stated constant $2 C_P^4 \lambda^{-1} E_0$**: line 588 bounds $\frac{\lambda}{2}\|\sigma^{n+1}\|_{L^2}^2 \le E(\phi^{n+1}, \sigma^{n+1}) \le E_0$ by dropping $\int_\Omega (\beta f_0(\phi^{n+1}) + \frac{1}{2} g(\phi^{n+1})|\nabla \phi^{n+1}|^2)\,dx$. When $g_0 < 0$ (the amphiphilic regime studied numerically in Section 4, e.g. $g_0 = -1$ and $g_0 = -4$), $g(\phi)$ can be negative and $E(\phi^0, \sigma^0)$ can itself be strictly negative while $\|\phi^{n+1}\|_{L^2}^2 > 0$.
- **Lean counterexamples** (`Papers/arxiv-2503.23516/Counterexamples.lean`, all on bounded convex 1D intervals with finite-dimensional conforming polynomial subspaces satisfying step-$0$ compatibility and $h_0, \beta, g_2, \lambda, M, \Delta t > 0$):
  - `not_fullyDiscrete_l2_bound_without_zeroMean`: on $(0, 1)$ with $\Phi_h = M_h = \Sigma_h = \mathrm{span}\{1\}$ and $h_0 = \beta = g_2 = g_0 = \lambda = M = \Delta t = 1$, the steady solution $(\phi^n, \mu^n, \sigma^n) = (1, 0, 0)$ has $E(\phi^0, \sigma^0) = 0 = E_0$ while $\|\phi^{n+1}\|_{L^2}^2 = 1 > 2 C_P^4 \lambda^{-1} E_0$ for every $C_P \ge 0$.
  - `not_fullyDiscrete_l2_bound_without_phi_le_sigma`: on $(0, 1)$ with zero-mean $\phi_0(x) = x - \frac{1}{2}$, $\Phi_h = \mathrm{span}\{\phi_0\}$, $M_h = \mathrm{span}\{1, \phi_0\}$, $\Sigma_h = \{0\}$, and $h_0 = 2, \beta = 1, g_2 = 1, g_0 = \frac{215}{672} > 0, M = 1, \Delta t = 1$, the steady sequence $(\phi_0, 0, 0)$ solves `SolvesFullyDiscreteSeq` for all $\lambda > 0$ with $\lambda$-independent initial energy $E_0$, violating $\|\phi^{n+1}\|_{L^2}^2 \le 2 C_P^4 \lambda^{-1} E_0$ for every $C_P \ge 0$ once $\lambda$ is large.
  - `not_fullyDiscrete_l2_bound_with_neg_g0`: on $(0, 1)$ with $S = \mathrm{span}\{1, 4(x - \frac{1}{2})\}$, $\Phi_h = M_h = \Sigma_h = S$, $h_0 = \frac{1}{100}, \beta = 10, g_2 = 1, \lambda = 1, M = 1, \Delta t = 1$, and $g_0 = -\frac{12133}{350} < 0$, the zero-mean steady solution $(\phi_1, 0, 12\phi_1)$ has $E(\phi^0, \sigma^0) < 0 \le 0 = E_0$ while $\|\phi^{n+1}\|_{L^2}^2 = \frac{4}{3} > 0$.
- **Amended statements** (`Papers/arxiv-2503.23516/UniformBounds.lean`):
  `fullyDiscrete_uniform_l2_bound_of_zeroMean`, `fullyDiscrete_uniform_l2_bound_of_zeroMean_convex`, `fullyDiscrete_uniform_l2_bound_sub_mean` (for $g_0 \ge 0$), and `fullyDiscrete_uniform_l2_bound_general_g0` (an unconditional $h$- and $\Delta t$-independent $L^2$ bound valid for arbitrary $g_0 \in \mathbb{R}$, including $g_0 < 0$, derived from the sixth-power coercivity of $f_0$).

---

### 3. Auxiliary Mean Space $\widetilde\Sigma_h$ in Fully Discrete Existence (Section 3.2, Lemma 3.5)

- **Source location**: `ME_GTCNSS.tex`, lines 600--880 (Lemma 3.5, reformulated zero-mean system, applying Temam's acute-angle lemma, Lemma 3.4, on lines 595--598).
- **Note**:
  In lines 620, 648--659, and 681--690, the proof sets $z = \sigma^{n+1} + \sigma^n$ and restricts $z$ to the zero-mean subspace $\widetilde\Sigma_h = \{z \in \Sigma_h : \fint_\Omega z\,dx = 0\}$. However, whenever $1 \in \Sigma_h$, testing the third equation of the fully discrete scheme with $\bar\sigma = 1$ gives $\int_\Omega \sigma^{n+1}\,dx = (\nabla \phi^{n+1}, \nabla 1) = 0$, so $\int_\Omega z\,dx = \int_\Omega \sigma^n\,dx$. Whenever $\int_\Omega \sigma^n\,dx \ne 0$ (for example under $L^2$-projection initialization $\sigma^0 = \Pi_{\Sigma_h}(-\Delta \phi_0)$), no solution of the fully discrete scheme can satisfy $z \in \widetilde\Sigma_h$. Working directly on $\widetilde\Phi_h \times \widetilde M_h \times \Sigma_h$ (without restricting $z$ to zero mean) resolves this for arbitrary $(\phi^n, \mu^n, \sigma^n)$ without needing step-$n$ compatibility or $1 \in \Phi_h$. (In addition, Lemma 3.5 states $1 \in M_h$ implicitly via $\widetilde M_h$, which the amended theorem makes explicit.)
- **Lean counterexamples** (`Papers/arxiv-2503.23516/CounterexamplesExistence.lean`):
  `not_mem_zeroMean_sigmaSum_of_nonzero_mean` and `exists_solvesFullyDiscreteStep_sigmaSum_not_mem_zeroMean`: on `unitBox1D` $= (0, 1)$ with finite-dimensional conforming space $S = \mathrm{span}\{1\}$ and $\sigma^n = 1$, a solution $(\phi^{n+1}, \mu^{n+1}, \sigma^{n+1}) = (1, 0, 0)$ exists, yet every solution satisfies $\sigma^{n+1} + \sigma^n \notin \mathrm{zeroMeanSubmodule}$.
- **Amended statements**:
  `exists_fullyDiscrete_step` and `exists_fullyDiscrete_step_convex` (`Papers/arxiv-2503.23516/Existence.lean`), proving existence for all $h_0, g_0 \in \mathbb{R}$ (including $g_0 < 0$) and arbitrary $(\phi^n, \mu^n, \sigma^n)$ without assuming step-$n$ compatibility or $1 \in \Phi_h$.

---

### 4. Critical Time-Step Equality Proof Gap and Arithmetic Slip in the Iterative Solver (Section 3.3, Lemma 3.6 & Remark 3)

- **Source location**: `ME_GTCNSS.tex`, lines 935--1081 (Lemma 3.6, homogeneous iterative difference system and energy estimate, and Remark 3).
- **Note**:
  Lemma 3.6 (lines 935--939) asserts unique solvability of the linear iterative system when $1 \in \Phi_h$, $\Phi_h \subseteq M_h$, $\Phi_h \subseteq \Sigma_h$, and $\Delta t \le \frac{3\lambda^2}{2|g_0|^3 M}$ ($g_0 \ne 0$; Remark 3 extends to $g_0 = 0$). At the non-strict equality boundary $\Delta t = \frac{3\lambda^2}{2|g_0|^3 M}$ permitted in line 937, the coefficient $\Delta t\,M - \frac{2(\Delta t)^2 |g_0|^3 M^2}{3\lambda^2}$ multiplying $\|\nabla \mu\|_{L^2}^2$ in line 1041 vanishes identically, so $\nabla \mu = 0$ does not follow directly from line 1041 alone (note also the minor arithmetic slip writing $\lambda \|\sigma\|_{L^2}^2$ instead of $\frac{4}{3}\lambda \|\sigma\|_{L^2}^2$ in line 1045). Nevertheless, the statement of Lemma 3.6 remains true at the equality boundary: $\frac{4}{3}\lambda \|\sigma\|_{L^2}^2 \le 0$ forces $\sigma = 0$, testing difference equation (3) at $\bar\sigma = \phi \in \Sigma_h$ gives $\nabla \phi = 0$, testing (1) at $\bar\mu = \phi \in M_h$ gives $\phi = 0$, testing (1) at $\bar\mu = \mu$ then gives $\nabla \mu = 0$, and connectedness plus testing (2) at $1 \in \Phi_h$ gives $\mu = 0$. Moreover, unconditional unique solvability for all $\Delta t > 0$ holds for every $g_0 \ge 0$, generalizing Remark 3's $g_0 = 0$ case.
- **Amended statements and boundary witnesses**:
  `iterative_diff_eq_zero_of_dt_le` (repaired proof covering the equality boundary $\Delta t = \frac{3\lambda^2}{2|g_0|^3 M}$), `iterative_diff_eq_zero_of_nonneg_g0`, and `iterative_step_unique` (`Papers/arxiv-2503.23516/IterativeUniqueness.lean`), together with `existsUnique_iterative_step`, `existsUnique_iterative_step_convex`, `existsUnique_iterative_step_g0_zero`, and the boundary-equality witnesses `iterative_solvable_boundary_dt_witness` (`IterativeSolvability.lean`) and `polyLeSubmodule_one_neg_g0_critical_dt_witness` (`PolynomialScheme.lean`).

## Source & Attribution

- **Title**: *Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model*
- **Author(s)**: Natasha S. Sharma, Giordano Tierra
- **Copyright**: Copyright © 2025 Natasha S. Sharma, Giordano Tierra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23516v1 (`arXiv:2503.23516v1`); DOI: https://doi.org/10.1137/24m168060x; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the mathematical model, continuous PDE analysis (Section 2), and finite-element numerical analysis (Section 3) of `arXiv:2503.23516v1` (`ME_GTCNSS.tex`, submitted `2025-03-30`, updated `2025-04-01`; journal version published `2025-07-18`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.

- **Formalized in full (Sections 2 and 3)**:
  - The Gompper–Schick–Zschocke potential $f_0$, amphiphilic coefficient $g(\phi) = g_2\phi^2 + g_0$, secant difference quotient $\widehat{f_0}'$, continuous free energies $E(\phi)$ and $E(\phi, \sigma)$, classical sixth-order PDE, coupled second-order system, homogeneous Neumann boundary conditions on bounded convex polyhedra (`TauCeti.openPolyhedron`, `TauCeti.polyhedronBox`), continuous energy dissipation, and mass conservation (Section 2).
  - The continuous-in-time, space-discrete finite-element weak formulation on `TauCeti.W1p mu Omega 2` ($H^1(\Omega)$), its energy dissipation law, and mass conservation (Section 3.1).
  - The Crank–Nicolson / secant fully discrete finite-element scheme, discrete energy law and telescoping energy bound, discrete mass conservation, uniform $L^2(\Omega)$ a priori bounds (both in the Poincaré $g_0 \ge 0$ regime and via sixth-power coercivity for arbitrary $g_0 \in \mathbb{R}$), global trajectory existence via finite-dimensional acute-angle solvability (`exists_zero_of_inner_pos_on_sphere`), unique solvability of the Picard-type linear iterative solver (for all $g_0 \ge 0$ and for $g_0 \ne 0$ up to and including $\Delta t = 3\lambda^2 / (2|g_0|^3 M)$), equal-order polynomial finite-element spaces $\mathbb{P}_k \times \mathbb{P}_k \times \mathbb{P}_k$ on $(0, 1)$, and non-constant $\mathbb{P}_1$ joint witnesses (Sections 3.2–3.3).
  - Formalized statement and proof repairs (plus compiling Sobolev counterexamples) for four mathematical discrepancies in Section 3 (documented in `## Formalization Notes`), alongside sharpness theorems illustrating necessity of standing domain connectedness and finite-element finite-dimensionality hypotheses.
- **Outside mathematical theorem scope (Section 4)**:
  Section 4 reports empirical `FreeFem++`, `Paraview`, and `MATLAB` numerical simulations and experimental order-of-convergence (EOC) tables (Table 1 and Figures 1–16) with no mathematical theorems or proofs; those software experiments are not formalized.

## Module Map (`namespace Papers.arxiv_2503_23516`)

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (potentials & algebra) | `Potentials.lean` | `f0`, `f0Deriv`, `f0Secant`, `gCoeff`, `gCoeffDeriv`, `energyDensity`, `f0CoerciveShift`, `half_pow_six_sub_le_f0` |
| Section 2 (energies & classical PDEs) | `Energy.lean` | `freeEnergy`, `freeEnergyOrig`, `freeEnergyOrig_eq_freeEnergy`, `chemPotClassical`, `SolvesSixthOrderClassical`, `SolvesSystemClassical` |
| Section 2 (energy law & mass) | `ContinuousPDE.lean` | `continuous_energy_law`, `continuous_mass_conservation`, `continuous_sixthOrder_energy_law`, `continuous_sixthOrder_mass_conservation`, `continuous_energy_law_polyhedronBox`, `continuous_mass_conservation_polyhedronBox` |
| Section 3 ($H^1$ pairings & integrability) | `SobolevPairings.lean` | `l2Inner`, `l2GradInner`, `freeEnergyW1p`, `mulInfL`, `memLp_top_*`, `integrable_*` |
| Section 3.1 (space-discrete weak system) | `SpaceDiscrete.lean` | `SolvesSpaceDiscreteWeak`, `spaceDiscrete_energy_law`, `spaceDiscrete_mass_conservation`, `unitBox1D` |
| Section 3.2 (scheme & Lemma 3.2) | `FullyDiscreteScheme.lean` | `halfAvg`, `SolvesFullyDiscreteStep`, `SolvesFullyDiscreteSeq`, `SolvesIterativeStep`, `fullyDiscrete_energy_law_defect`, `fullyDiscrete_energy_law`, `fullyDiscrete_energy_law_succ`, `fullyDiscrete_energy_telescope`, `fullyDiscrete_mass_conservation`, `fullyDiscrete_mass_conservation_seq` |
| Section 3.2 (Corollary 3.3 uniform $L^2$) | `UniformBounds.lean` | `fullyDiscrete_uniform_l2_bound_of_zeroMean`, `fullyDiscrete_uniform_l2_bound_of_zeroMean_convex`, `fullyDiscrete_uniform_l2_bound_sub_mean`, `fullyDiscrete_uniform_l2_bound_general_g0` |
| Section 3.2 (Lemma 3.5 existence) | `Existence.lean` | `exists_fullyDiscrete_step`, `exists_fullyDiscrete_step_convex`, `exists_fullyDiscrete_step_unitBox1D_neg_g0_witness` |
| Section 3.3 (difference equation) | `IterativeDifference.lean` | `SolvesIterativeDiff`, `solvesIterativeDiff_sub_of_solvesIterativeStep`, `iterative_diff_energy_identity` |
| Section 3.3 (Lemma 3.6 & Remark 3 uniqueness) | `IterativeUniqueness.lean` | `iterative_diff_eq_zero_of_nonneg_g0`, `iterative_diff_eq_zero_of_dt_le`, `iterative_step_unique` |
| Section 3.3 (Lemma 3.6 & Remark 3 solvability) | `IterativeSolvability.lean` | `existsUnique_iterative_step`, `existsUnique_iterative_step_convex`, `existsUnique_iterative_step_g0_zero` |
| Section 3.3 ($\mathbb{P}_k$ spaces on $(0, 1)$) | `PolyInterval.lean` | `unitIntervalOpens_real_vol`, `w1pOfPoly`, `w1pOfPolyL`, `polySubmodule`, `polyLeSubmodule`, `poly_integration_by_parts_general` |
| Section 3.3 ($\mathbb{P}_k \times \mathbb{P}_k \times \mathbb{P}_k$ scheme & witnesses, Remark 5) | `PolynomialScheme.lean` | `exists_solvesFullyDiscreteSeq`, `equalOrder_scheme_properties`, `equalOrder_energy_and_l2_bounds`, `finrank_polyLeSubmodule`, `polyLeSubmodule_step_and_seq_existence`, `polyLeSubmodule_existsUnique_iterative_step`, `polyLeSubmodule_existsUnique_iterative_step_g0_zero`, `polyLeSubmodule_uniform_l2_bounds`, `polyLeSubmodule_one_joint_witness` |
| Section 3 formalization notes (Lemma 3.2, Corollary 3.3) | `Counterexamples.lean` | `not_fullyDiscrete_energy_law_without_compat`, `not_fullyDiscrete_l2_bound_without_zeroMean`, `not_fullyDiscrete_l2_bound_without_phi_le_sigma`, `not_fullyDiscrete_l2_bound_with_neg_g0` |
| Section 3.2 formalization note (Lemma 3.5) & sharpness | `CounterexamplesExistence.lean` | Note 3: `not_mem_zeroMean_sigmaSum_of_nonzero_mean`, `exists_solvesFullyDiscreteStep_sigmaSum_not_mem_zeroMean`; sharpness: `not_exists_fullyDiscreteStep_polynomials` |
| Section 3.3 sharpness checks (Lemma 3.6 & Remark 3) | `CounterexamplesIterative.lean` | `not_unique_iterativeStep_twoIntervals`, `not_exists_iterativeStep_polynomials` |
| Root module | `Papers/arxiv-2503.23516.lean` | Publicly imports all 16 paper modules |
| Formalization notes documentation | `## Formalization Notes` | Section 3 statement/proof discrepancies, counterexamples, and amended statements |

## Shared Upstream Infrastructure

All theorems are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, reusing:
- `PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity` (`TauCeti.openPolyhedron`, `TauCeti.polyhedronBox`, and Gauss–Green first identity on convex polyhedra),
- `PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale` (`TauCeti.unitIntervalOpens`),
- `PaperLib.Analysis.Sobolev.PoincareQuotient.{Basic,Hilbert,Domains}` (`TauCeti.W1p` zero-mean/constant splitting, orthogonal complementation, quotient/convex Poincaré inequalities, and Neumann Lax–Milgram theory),
- `PaperLib.Topology.FixedPoint.AcuteAngleZero` (`exists_zero_of_inner_pos_on_sphere`), and
- `TauCeti.Analysis.Normed.Module.Homogeneous` (`Continuous.exists_pos_mul_norm_le`).

## Verification

All declarations across the 17 paper modules (and the three supporting `PaperLib.Analysis.Sobolev.PoincareQuotient` leaves) build cleanly with zero `sorry`s, pass `module` and Lean linters, and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

# Goal-Oriented Variational Multiscale Error Estimation for CDR Problems (`arXiv:2505.02946`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the variational multiscale (VMS) and orthogonal subscales (OSGS) goal-oriented a posteriori error estimation theory for convection-diffusion-reaction (CDR) equations from Khan, Codina, and Gravenkamp (`arXiv:2505.02946v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical inaccuracies in `main.tex` (`arXiv:2505.02946v1`) were identified during formalization and are recorded with machine-checked counterexamples and corrected theorems in `Papers/arxiv_2505_02946/`:

1. **Section 4.4 (`main.tex`, unnumbered display after line 543): Typo in the convective supremum denominator of `\|v\|_{B_1}`**
   - **Printed statement**: The paper defines the Verfürth-type trial norm by
     $$\|v\|_{B_1} := \|v\|_{B_2} + \sup_{w \in V} \frac{\langle a \cdot \nabla v, w \rangle}{\|v\|_{B_2}},$$
     writing `\|v\|_{B_2}` in the denominator instead of `\|w\|_{B_2}`.
   - **Why it fails**: Because the supremum is taken over all `w \in V = H^1_0(\Omega)` without normalizing by `\|w\|_{B_2}`, scaling `w \mapsto c w` makes `\langle a \cdot \nabla v, w \rangle / \|v\|_{B_2}` unbounded above whenever `\|v\|_{B_2} > 0` and `\int_\Omega (a \cdot \nabla v) w_0 \, d\mu \neq 0` for some `w_0 \in H^1_0(\Omega)`. Moreover, without `\|w\|_{B_2}` in the denominator, `\|v\|_{B_1}` is not homogeneous of degree `1` in `v` and cannot bound `\langle a \cdot \nabla v, w \rangle` by `\|v\|_{B_1} \|w\|_{B_2}`.
   - **Counterexample**: `Papers.arxiv_2505_02946.not_bddAbove_printed_verfurthConvectiveQuotients` (`Papers/arxiv_2505_02946/FiniteElementInstances.lean`).
   - **Corrected formalization**: `Papers.arxiv_2505_02946.verfurthB1Norm` normalizes by `verfurthB2Norm mu Omega k s w` over `{w : TauCeti.W1p0 mu Omega 2 | w ≠ 0}` (equivalently `verfurthB2Norm mu Omega k s w ≠ 0` when `k > 0`, `s ≥ 0`, and Poincaré holds), restoring homogeneity and establishing the bilinear continuity bound `Papers.arxiv_2505_02946.abs_cdrPrimalForm_le_verfurthB1Norm_mul_verfurthB2Norm` and goal-error bound `Papers.arxiv_2505_02946.abs_cdrQoI_sub_le_verfurthB1Norm_mul_verfurthB2Norm` (`Papers/arxiv_2505_02946/GoalErrorEstimation.lean`).

2. **Sections 4.3–4.4 (`main.tex`, lines 502–512, Eq. (42), and lines 523–530): Unstated element-uniformity condition on `\tau_K` for global `\eta_2 = \eta_1` and `B^*_{\mathrm{stab}}(z_h, v_h) = B_{\mathrm{stab}}(v_h, z_h)`**
   - **Printed statement**: Section 4.3 (`main.tex`, unnumbered display at lines 502–508) writes
     $$\langle \tau P^\perp(\mathcal{R}^* z_h), \mathcal{R} u_h \rangle_h + \langle \mathcal{L}^* z_h, \tau P^\perp(\mathcal{R} u_h) \rangle_h = \langle \mathcal{R}^* z_h, \tau P^\perp(\mathcal{R} u_h) \rangle_h + \langle \mathcal{L}^* z_h, \tau P^\perp(\mathcal{R} u_h) \rangle_h = \langle q, \tau P^\perp(\mathcal{R} u_h) \rangle_h$$
     by invoking the global `L^2`-orthogonality property `\sum_K \langle P^\perp f, g \rangle_K = \sum_K \langle f, P^\perp g \rangle_K` (Eq. (42)), and Section 4.4 (`main.tex`, line 530) similarly invokes Eq. (42) to conclude `B^*_{\mathrm{stab}}(z_h, v_h) = B_{\mathrm{stab}}(v_h, z_h)`.
   - **Why it fails in general**: In Section 2.3 (Eq. (13)), `\tau = \tau_K` is defined element-by-element in terms of the local mesh size `h_K` and local field values, whereas `P^\perp` is the global `L^2(\Omega)` orthogonal projection onto `W_h^\perp`. Because multiplication by a piecewise-constant field `\tau_K` does not commute with the global `L^2(\Omega)` projection `P^\perp` when `\tau_K` varies across elements `K`, `\sum_K \tau_K \langle P^\perp r^*, r \rangle_K` need not equal `\sum_K \tau_K \langle r^*, P^\perp r \rangle_K`.
   - **Counterexample**: `Papers.arxiv_2505_02946.eta2GlobalLp_ne_eta1GlobalLp_of_nonuniform_tau` (`Papers/arxiv_2505_02946/FiniteElementInstances.lean`) exhibits a two-cell partition `(0, 1/2) \cup (1/2, 1)` of `(0, 1)` with `W_h = \mathrm{span}\{1\}`, `q = 1`, `\mathcal{L}_h^* z_h = 0`, and `r(x) = 2x - 1`, where `\eta_2 = 0` while `\eta_1 = (\tau_1 - \tau_0)/4 \neq 0` whenever `\tau_0 \neq \tau_1`.
   - **Corrected formalization**: `Papers.arxiv_2505_02946.eta2GlobalLp_sub_eta1GlobalLp` (`Papers/arxiv_2505_02946/GoalErrorEstimation.lean`) proves the exact general commutator identity
     $$\eta_2 - \eta_1 = \sum_{K \in \mathrm{mesh}} \tau_K \bigl(\langle P^\perp r^*, r \rangle_K - \langle r^*, P^\perp r \rangle_K\bigr),$$
     and `Papers.arxiv_2505_02946.eta2GlobalLp_const_eq_eta1GlobalLp` together with `Papers.arxiv_2505_02946.osgsDualBilinearForm_const_eq_primal` (plus `Papers.arxiv_2505_02946.osgsBrokenDualBilinearForm_const_eq_primal` for realized broken-`C^2` operators) prove `\eta_2 = \eta_1` and `B^*_{\mathrm{stab}}(z_h, v_h) = B_{\mathrm{stab}}(v_h, z_h)` when `\tau_K = \tau_0` is uniform across elements (or equivalently when `P^\perp` is defined with respect to the `\tau`-weighted inner product).

3. **Section 5.1 (`main.tex`, lines 587–594): Analytical solution formula omits the nonzero reaction term `s = 0.1`**
   - **Printed statement**: For the 1D boundary value problem on `\Omega = (0, 1)` with `k = 1`, `s = 0.1`, `a = 1000`, `f = 0`, `u(0) = 1`, and `u(1) = 0`, lines 592–594 state that the exact solution is
     $$u(x) = \frac{1 - e^{-1000(1 - x)}}{1 - e^{-1000}}.$$
   - **Why it fails**: The function `(1 - e^{-1000(1 - x)}) / (1 - e^{-1000})` solves the pure convection-diffusion equation `-u''(x) + 1000 u'(x) = 0` (`s = 0`), not the convection-diffusion-reaction equation `-u''(x) + 1000 u'(x) + 0.1 u(x) = 0`; substituting it into the `s = 0.1` operator leaves a strictly positive residual `0.1 u(x) > 0` on `(0, 1)`.
   - **Counterexample**: `Papers.arxiv_2505_02946.section5_1_printed_formula_nonzero_reaction_residual` (`Papers/arxiv_2505_02946/FiniteElementInstances.lean`).

## Source & Attribution

- **Title**: *A variational multiscale approach to goal-oriented error estimation in finite element analysis of convection-diffusion-reaction equation problems*
- **Author(s)**: Sheraz Ahmed Khan, Ramon Codina, Hauke Gravenkamp
- **Copyright**: Copyright © 2025 Sheraz Ahmed Khan, Ramon Codina, Hauke Gravenkamp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02946 (`arXiv:2505.02946v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_02946/PrimalCDR.lean` | Sections 2.1–2.2 | Strong and adjoint CDR differential operators, weak formulation on `H^1_0(\Omega)`, divergence-free convection skew-symmetry, coercivity, Lax–Milgram well-posedness, one-sided strong-to-weak Green's identity, Galerkin orthogonality, and Céa's lemma |
| `Papers/arxiv_2505_02946/OSGSPrimal.lean` | Sections 2.3–2.4 | VMS direct-sum splitting, `L^2` orthogonal projection `P^\perp`, OSGS stabilization parameter `\tau_K`, one-sided and two-sided element-wise Green's identities (`elemCDRForm_eq_elemInner_cdrAdjointOp`, `elemCDRForm_eq_elemInner_cdrStrongOp`), stabilized primal formulation, static condensation, and skew-symmetric Schur complement |
| `Papers/arxiv_2505_02946/BrokenCDROperators.lean` | Sections 2.3–4.4 | Broken-`C^2` regularity subspace `brokenC2Submodule`, realized element-wise strong/adjoint CDR operators `brokenCdrStrongOp` and `brokenCdrAdjointOp`, differential compatibility predicates (`IsElementwiseStrongCDROp`, `IsElementwiseAdjointCDROp`), coupled broken OSGS primal formulation `IsBrokenOSGSPrimalSolution`, and equivalence with `IsOSGSPrimalSolution` |
| `Papers/arxiv_2505_02946/OSGSDual.lean` | Sections 3.1–3.4 | Linear `L^2` quantity of interest `Q(u) = \langle q, u \rangle`, strong/weak/Galerkin dual CDR problems, primal-dual reciprocity `Q(u) = L(z)`, one-sided element-wise dual Green's identities (`elemCDRDualForm_eq_elemInner_cdrStrongOp`, `elemCDRDualForm_eq_elemInner_cdrAdjointOp`), abstract and broken-`C^2` stabilized OSGS dual formulations (`IsOSGSDualSolution`, `IsBrokenOSGSDualSolution`), and discrete static condensation |
| `Papers/arxiv_2505_02946/GoalErrorEstimation.lean` | Sections 4.1–4.4 | Explicit OSGS goal estimator `\eta_1`, exact dual error representations (weak, OSGS-residual, strong-residual, and broken-`C^2` strong-residual forms), implicit dual OSGS estimator `\eta_2`, global equivalence `\eta_2 = \eta_1` for uniform `\tau`, element-wise commutator identity, abstract and broken-`C^2` stabilized adjoint/QoI identities, and Verfürth-type global norm bounds |
| `Papers/arxiv_2505_02946/FiniteElementInstances.lean` | Section 5 & Formalization notes | Effectivity index `\mathcal{I}_{\mathrm{eff}}`, dual-weighted residual and 2D bilinear `Q_1` SUPG bridges, non-degenerate 1D conforming `P_1` Galerkin and differential-operator OSGS instantiations on `H^1_0((0, 1))` over the two-cell partition `(0, 1/2) \cup (1/2, 1)`, and formal counterexamples |

## Scope

- All analytical definitions, variational formulations, identities, stability estimates, error representations, and estimator equivalence theorems in Sections 2–5 of `arXiv:2505.02946v1` are formalized on canonical Sobolev (`TauCeti.W1p0`, `TauCeti.W1p`), Bochner `L^2`, and finite-element carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical finite-element mesh-convergence plots and benchmark tables in Sections 5.1–5.4 are numerical experiments and are outside the scope of formal proof.
- Minor mathematical inaccuracies identified in the source text during formalization (together with formalized counterexamples and corrected statements) are documented in `## Formalization Notes`.

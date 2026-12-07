# Formalization of `arXiv:2501.16660v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A structure-preserving parametric finite element method with optimal energy stability condition for anisotropic surface diffusion* (`arXiv:2501.16660v1`), verified in `namespace Papers.arxiv_2501_16660` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.

## Formalization Notes

Notes recorded during the Lean 4 formalization of Yifei Li, Wenjun Ying, and Yulin Zhang, *A structure-preserving parametric finite element method with optimal energy stability condition for anisotropic surface diffusion* (`arXiv:2501.16660v1`, `SymPFEM.tex`). See `README.md` for full CC BY 4.0 source attribution.

### 1. Sign of the Tangential Derivative Term in the Wulff Envelope (`SymPFEM.tex`, Section 6.3, Eq. (6.5), lines 686–687, `arXiv:2501.16660v1`)

- **Compiled source statement**: Under the paper's clockwise inclination-angle convention $\boldsymbol{\tau}(\theta) = (\cos\theta, \sin\theta)^T$ and outward unit normal $\boldsymbol{n}(\theta) = (-\sin\theta, \cos\theta)^T$ (`SymPFEM.tex`, Section 1, lines 129 and 133–138), Section 6.3 step (i) (`SymPFEM.tex`, Eq. (6.5), lines 686–687) writes the parametric coordinates of the Wulff envelope as
  $$x(\theta) = -\hat{\gamma}(\theta)\sin\theta - \hat{\gamma}'(\theta)\cos\theta, \qquad y(\theta) = \hat{\gamma}(\theta)\cos\theta + \hat{\gamma}'(\theta)\sin\theta.$$
- **Mathematical note**: Differentiating the Wulff support-line equation $\langle \boldsymbol{x}(\theta), \boldsymbol{n}(\theta)\rangle = \hat{\gamma}(\theta)$ along the envelope tangency condition $\langle \boldsymbol{x}'(\theta), \boldsymbol{n}(\theta)\rangle = 0$ with $\boldsymbol{n}'(\theta) = -\boldsymbol{\tau}(\theta)$ gives $\langle \boldsymbol{x}(\theta), \boldsymbol{\tau}(\theta)\rangle = -\hat{\gamma}'(\theta)$, so
  $$\boldsymbol{x}(\theta) = \hat{\gamma}(\theta)\boldsymbol{n}(\theta) - \hat{\gamma}'(\theta)\boldsymbol{\tau}(\theta) = \bigl(-\hat{\gamma}(\theta)\sin\theta - \hat{\gamma}'(\theta)\cos\theta,\; \hat{\gamma}(\theta)\cos\theta - \hat{\gamma}'(\theta)\sin\theta\bigr)^T,$$
  with $-\hat{\gamma}'(\theta)\sin\theta$ rather than $+\hat{\gamma}'(\theta)\sin\theta$ in $y(\theta)$ (note that the plotted Wulff envelopes in Figures 8–10 follow the standard minus sign).
- **Formalized counterexample and repair**:
  - `Papers.arxiv_2501_16660.inner_printedWulffEnvelope_unitNormal` proves that the literal printed vector `Papers.arxiv_2501_16660.printedWulffEnvelope` satisfies $\langle \boldsymbol{x}_{\mathrm{printed}}(\theta), \boldsymbol{n}(\theta)\rangle = \hat{\gamma}(\theta) + \hat{\gamma}'(\theta)\sin(2\theta)$.
  - `Papers.arxiv_2501_16660.printedWulffEnvelope_threeFold_one_ninth_discrepancy` verifies on the smooth $2\pi$-periodic strictly positive $3$-fold anisotropy $\hat{\gamma}(\theta) = 1 + \frac{1}{9}\cos(3\theta)$ (satisfying both $3\hat{\gamma}(\theta) - \hat{\gamma}(\theta - \pi) \ge 0$ and strict Wulff orientation stability $\hat{\gamma}(\theta) + \hat{\gamma}''(\theta) > 0$ for all $\theta \in \mathbb{R}$) that at $\theta = \pi/4$ the printed formula violates $\langle \boldsymbol{x}(\theta), \boldsymbol{n}(\theta)\rangle = \hat{\gamma}(\theta)$ and differs from the Cahn–Hoffman Wulff envelope.
  - `Papers.arxiv_2501_16660.wulffEnvelope` defines $\boldsymbol{W}_{\hat{\gamma}}(\theta) = \hat{\gamma}(\theta)\boldsymbol{n}(\theta) - \hat{\gamma}'(\theta)\boldsymbol{\tau}(\theta)$, satisfying $\langle \boldsymbol{W}_{\hat{\gamma}}(\theta), \boldsymbol{n}(\theta)\rangle = \hat{\gamma}(\theta)$ (`inner_wulffEnvelope_unitNormal`), $\partial_\theta \boldsymbol{W}_{\hat{\gamma}}(\theta) = -(\hat{\gamma}(\theta) + \hat{\gamma}''(\theta))\boldsymbol{\tau}(\theta)$ (`hasDerivAt_wulffEnvelope`), and yielding stationary weak solutions of `IsWeakSolution` (`isWeakSolution_wulffClosedCurve`).

## Source & Attribution

- **Title**: *A structure-preserving parametric finite element method with optimal energy stability condition for anisotropic surface diffusion*
- **Author(s)**: Yifei Li, Wenjun Ying, Yulin Zhang
- **Copyright**: Copyright © 2025 Yifei Li, Wenjun Ying, Yulin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16660 (`arXiv:2501.16660v1`); DOI: https://doi.org/10.1007/s10915-025-02996-w; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, propositions, and theorems depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Symmetric surface energy matrix and conservative PDE identity (Sections 1–2.1)**:
   - Clockwise planar Frenet frame `unitTangent` and `unitNormal`, circle diffeomorphism `unitNormalAngleEquiv` (`Metric.sphere 0 1 ≃ Real.Angle`, Remark 2.1), symmetric surface energy matrix `surfaceEnergyMatrix` (Definition 2.1), geometric divergence identity $\mu \boldsymbol{n} + \partial_s(\hat{\boldsymbol{Z}}_k(\theta)\partial_s\boldsymbol{X}) = \boldsymbol{0}$ (`weightedCurvature_smul_unitNormal_add_deriv_surfaceEnergyLin`, Theorem 2.1), and strong equivalence with $\partial_t\boldsymbol{X} = (\partial_{ss}\mu)\boldsymbol{n}$ (`conservative_system_iff_strong_evolution`).
2. **Periodic Sobolev spaces, conservative weak formulation, and continuous structure preservation (Sections 2.2–2.3)**:
   - Periodic $H^1$ function spaces `H1Unit`, `PeriodicH1`, and `PeriodicH1Vec` built on `TauCeti.W1p` over $(0,1)$ with continuous trace equality $u(0) = u(1)$ and periodic integration by parts (`PeriodicH1.integral_eval_mul_deriv_eq_neg`).
   - Strong-to-weak integration-by-parts deductions (`weak_deduce_first_ofContDiff`, `weak_deduce_second_ofContDiff`, `isWeakSolutionAt_ofContDiff`), Fréchet differentiability of enclosed area and anisotropic free energy on `PeriodicH1Vec` (`hasDerivAt_enclosedArea`, `hasDerivAt_freeEnergy`), and exact area conservation $A_c(t) = A_c(0)$ and free-energy dissipation $W_c(t) \le W_c(t_1) \le W_c(0)$ for weak solutions (`area_conservation_and_energy_dissipation`, Proposition 2.1).
3. **Conforming piecewise-linear PFEM and fully discrete structure preservation (Section 3)**:
   - Uniform-grid conforming $\mathcal{P}^1$ spaces `femSubmodule` and `periodicFemSubspace` as actual `Submodule`s of `H1Unit` and `PeriodicH1` (`finrank_periodicFemSubspace : Module.finrank ℝ (periodicFemSubspace N) = N`), mass-lumped discrete inner products, midpoint normal $\boldsymbol{n}^{m+1/2}$, SP-PFEM step and trajectory relations (`IsSPPFEMStep`, `IsSPPFEMTrajectory`), exact discrete area conservation $A_c^{m+1} = A_c^m$, and unconditional discrete energy stability $W_c^{m+1} \le W_c^m \le \dots \le W_c^0$ under $3\hat{\gamma}(\theta) - \hat{\gamma}(\theta - \pi) \ge 0$ and $k(\theta) \ge k_0(\theta)$ (`sppfem_area_conservation_and_energy_stability`, `exists_stabilizing_sppfem_structure_preserving`, Theorem 3.1).
4. **Minimal stabilizing function, tight Taylor estimate, and necessity/optimality of $3\hat{\gamma}(\theta) - \hat{\gamma}(\theta - \pi) \ge 0$ (Sections 4–5)**:
   - Tight nonnegative $C^2$ derivative-product bound $|f'(x)y| \le f(x) + \frac{C}{2}y^2$ (`abs_deriv_mul_le_add_half_mul_sq`, Lemma 5.1), auxiliary bound $|Q(\phi,\theta)| \le |P_{A(\theta)}(\phi,\theta) + \hat{\gamma}(\theta)|$ (`abs_auxQ_le_abs_auxP_add`, Lemma 5.2), well-definedness, attainment, and global upper bound $k_0(\theta) \le K(\theta)$ of `minStabilizingFun` (`minStabilizingFun_mem_stabilizingSet`, `minStabilizingFun_le_stabilizingUpperBound`, `bddAbove_range_minStabilizingFun`, Theorem 4.1), local energy estimate (`local_energy_estimate_polar`, `local_energy_estimate_vecAngle`, Theorem 4.2), and matrix-independent necessity and equivalence of $3\hat{\gamma}(\theta) - \hat{\gamma}(\theta - \pi) \ge 0$ across arbitrary real $2 \times 2$ matrix families (`three_mul_sub_shift_pi_nonneg_of_local_energy_estimate`, `exists_local_energy_estimate_iff_three_mul_sub_shift_pi_nonneg`, Remark 4.2).
5. **Analytical benchmark anisotropies, Wulff equilibria, and generalized Winterbottom construction (Section 6)**:
   - $m$-fold / $3$-fold cosine anisotropy (`mFoldAnisotropy`, `threeFoldAnisotropy`), regularized $m$-fold crystalline anisotropy (`regCrystallineAnisotropy`), asymmetric piecewise BGN anisotropy (`piecewiseBgnAnisotropy`, globally $C^1$, piecewise $C^2$, and not $C^2$ at $0$), manifold symmetric-difference measure identity (`toReal_measure_symmDiff`), mesh/area/energy diagnostic indicators (`weightedMeshRatio`, `normalizedAreaLoss`, `normalizedEnergy`), stationary Wulff weak solutions (`wulffEnvelope`, `wulffClosedCurve`, `isWeakSolution_wulffClosedCurve`), and generalized Winterbottom substrate truncation (`IsWinterbottomAdmissibleOrientation`, `fourFold_winterbottom_multi_branch_witness`).
   - Empirical numerical simulation tables/plots in Section 6 and the open-curve solid-state dewetting time-stepping discretization whose algebraic details are omitted in Section 6.3 (`SymPFEM.tex:673`) are not formalized. See `## Formalization Notes` for a sign correction in the printed second coordinate of the Wulff envelope in Section 6.3, Eq. (6.5).

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2501_16660/StabilizingFunction.lean` | $P_\alpha(\phi,\theta)$, $Q(\phi,\theta)$, Lemma 5.1, Lemma 5.2, minimal stabilizing function $k_0(\theta)$, and Theorem 4.1 |
| `Papers/arxiv_2501_16660/SurfaceEnergyMatrix.lean` | Frenet frame, Definition 2.1, Theorem 2.1, Remark 2.1, Theorem 4.2, Remark 4.2, $m$-fold and regularized crystalline anisotropies |
| `Papers/arxiv_2501_16660/FunctionSpaces.lean` | $H^1(\mathbb{I})$, $H_p^1(\mathbb{I})$, $[H_p^1(\mathbb{I})]^2$ on `TauCeti.W1p`, trace continuity, and periodic integration by parts |
| `Papers/arxiv_2501_16660/FiniteElementSpaces.lean` | Uniform-grid conforming $\mathcal{P}^1$ spaces $\mathbb{K}^h \subseteq H^1(\mathbb{I})$ and $\mathbb{K}_p^h \subseteq H_p^1(\mathbb{I})$, nodal linear equivalences, and dimensions |
| `Papers/arxiv_2501_16660/WeakFormulation.lean` | Curve functionals $L$, $s$, $A_c$, $W_c$, weak formulation `(2.15)`, strong-to-weak consistency, and Proposition 2.1 |
| `Papers/arxiv_2501_16660/SPPFEM.lean` | Mass-lumped discrete inner products, midpoint normal $\boldsymbol{n}^{m+1/2}$, SP-PFEM `(3.6)`, and Theorem 3.1 |
| `Papers/arxiv_2501_16660/SPPFEMBenchmarks.lean` | Mesh/area/energy diagnostic ratios, piecewise BGN anisotropy ($C^1 \setminus C^2$), and concrete $N = 3, 4$ polygon witnesses |
| `Papers/arxiv_2501_16660/WulffEquilibria.lean` | Cahn–Hoffman Wulff envelope, stationary Wulff weak solutions, generalized Winterbottom construction, and Eq. (6.5) sign check |
| `Papers/arxiv_2501_16660.lean` | Top-level umbrella module re-exporting all declarations |

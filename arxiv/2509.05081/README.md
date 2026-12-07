# Soliton Surfaces and the Geometry of Integrable Deformations of the $\mathbb{CP}^{N-1}$ Model (`arXiv:2509.05081v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below document nine minor typographical, sign, coefficient, or implicit-domain discrepancies in `current_draft.tex` (`arXiv:2509.05081v1`). Each literal paper expression is proved false via an explicit counterexample theorem in `namespace Papers.arxiv_2509_05081` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and its amended form together with all downstream results is formalized and proved in full. In Section 4 (`Papers/arxiv_2509_05081/InstantonPreservation.lean`), Lagrangians are modeled over first-order jets $L(g, \varphi, \partial\varphi)$ (closed under the algebraic Hilbert stress-tensor flow $\partial_\gamma \mathcal{L} = f(g, T)$ with explicit background-metric contractions $g$).

### 1. Complex-Coordinate Chiral Derivative Identity — Eq. (2.36) (`current_draft.tex`, line 963)

- **Source location**: `current_draft.tex`, line 963 (Section 2.1, Eq. (2.36)).
- **Note**: The paper writes $\partial_- D_+ \phi + \partial_+ D_- \phi + \pi \rho \, \phi = 0$ on-shell, whereas the gauge-covariant identity uses covariant (or opposite) gauge-connection signs, leaving an uncancelled gauge-connection cross term $i(A_+\partial_-\phi + A_-\partial_+\phi)$ in ordinary derivatives $\partial_\mp D_\pm \phi$.
- **Formal counterexample**: `Papers.arxiv_2509_05081.erratum_eq_963_bpst_counterexample` (`Papers/arxiv_2509_05081/CPNComplex.lean`) evaluates $\partial_- D_+ \phi + \partial_+ D_- \phi + \pi \rho \, \phi$ on the smooth $N = 2$ BPST instanton ($s = 1$, $a = 0$, $\Omega = 1$) at $x = (1, 0)$ and proves it is nonzero.
- **Formalization**: Formalized via the exact gauge-covariant chiral identities in `Papers/arxiv_2509_05081/CPNComplex.lean`.

### 2. $T\bar{T}$ Deformed Lagrangian Boundary Limit & Stress-Tensor Seed — Eq. (3.11) (`current_draft.tex`, line 1355)

- **Source location**: `current_draft.tex`, line 1355 (Section 3, Eq. (3.11)).
- **Note**: The paper states $\lim_{\gamma \to 0} \partial_Y \mathcal{L} = 1$ (and uses $T_{\mu\nu} = X_{\mu\nu} - \frac{1}{2} \eta_{\mu\nu} \mathrm{tr}(X)$ as the unweighted seed), whereas for $\mathcal{L}_{\mathrm{seed}} = \frac{1}{2}(Y - K)$, the derivative at $\gamma = 0$ is $\lim_{\gamma \to 0} \partial_Y \mathcal{L} = \frac{1}{2}$.
- **Formal counterexamples**: `Papers.arxiv_2509_05081.tendsto_deriv_Y_ttbarDeformedLagrangian_zero`, `Papers.arxiv_2509_05081.erratum_eq_1355_paper_dLY_ne_seed`, and `Papers.arxiv_2509_05081.erratum_eq_1355_multiplet_counterexample` (`Papers/arxiv_2509_05081/TTbarCPN.lean`).
- **Formalization**: Proved the exact $T\bar{T}$ flow PDE and limit $\frac{1}{2}$ in `Papers/arxiv_2509_05081/TTbarCPN.lean`.

### 3. $T\bar{T}$ Picard Iteration at $O(\gamma^3)$ — Eq. (3.20) (`current_draft.tex`, line 1404)

- **Source location**: `current_draft.tex`, line 1404 (Section 3, Eq. (3.20)).
- **Note**: In the $O(\gamma^3)$ Picard iterate of the $T\bar{T}$-deformed $\mathbb{CP}^{N-1}$ Lagrangian, the coefficient of $Y^4 \gamma^3$ is written as $-\frac{13}{128}$, whereas integrating the Picard recursion gives $-\frac{5}{48}$ (and the exact constrained Taylor expansion to $O(\gamma^3)$ has coefficient $-\frac{3}{16}$ plus $\frac{1}{3} X^2 \gamma^3$).
- **Formal counterexamples**: `Papers.arxiv_2509_05081.erratum_eq_1404_picardL2_diff` ($-\frac{5}{48} \neq -\frac{13}{128}$) and `Papers.arxiv_2509_05081.erratum_eq_1404_taylorL3_diff` ($-\frac{3}{16} \neq -\frac{13}{128}$) (`Papers/arxiv_2509_05081/TTbarCPN.lean`).
- **Formalization**: Exact Picard iterate `picardL2Exact` and $O(\gamma^3)$ Taylor expansion `taylorL3Exact` proved in `Papers/arxiv_2509_05081/TTbarCPN.lean`.

### 4. Deformed $\mathbb{CP}^1$ Soliton Surface Mean Curvature Sign — Eq. (5.43) (`current_draft.tex`, line 2138)

- **Source location**: `current_draft.tex`, line 2138 (Section 5.2.2, Eq. (5.43)).
- **Note**: For the deformed $\mathbb{CP}^1$ soliton surface with unit normal orientation fixing $K = -\frac{1}{2}(z^2 - 1)^2$, the paper omits the minus sign (and $\mathrm{sgn}(\det \Lambda)$ factor) in the mean curvature $H$, writing $H = (z^2 - 1) \frac{\langle v_+, v_-\rangle}{\sqrt{-\frac{1}{2}\mathrm{tr}([v_+, v_-]^2)}}$ rather than $H = -\mathrm{sgn}(\det\Lambda)(z^2 - 1) \frac{\langle v_+, v_-\rangle}{\sqrt{-\frac{1}{2}\mathrm{tr}([v_+, v_-]^2)}}$.
- **Formal counterexample**: `Papers.arxiv_2509_05081.erratum_eq_2138_meanCurvature_counterexample` (`Papers/arxiv_2509_05081/CPNCosetSurface.lean`) exhibits an explicit $\mathbb{CP}^1$ configuration at $z = 0, E' = 0$ with $K = -\frac{1}{2}$ and $H = +\frac{1}{\sqrt{2}} \neq -\frac{1}{\sqrt{2}}$.
- **Formalization**: Proved in `Papers.arxiv_2509_05081.cpnDeformedMeanCurvature_eq` (`Papers/arxiv_2509_05081/CPNCosetSurface.lean`).

### 5. Chiral Coset Current Trace Normalization — Eq. (5.46) (`current_draft.tex`, line 2153)

- **Source location**: `current_draft.tex`, line 2153 (Section 5.3, Eq. (5.46)).
- **Note**: With $j_\pm = \frac{1}{2}(j_0 \mp i j_1)$ and $\langle X, Y \rangle = -\frac{1}{2}\mathrm{tr}(XY)$, the paper equates $\mathrm{tr}((j_\pm^{(2)})^2)$ directly with $(D_\mp \phi)^\dagger (D_\pm \phi)$ without the factor of $-2$: the exact identity is $\mathrm{tr}((j_\pm^{(2)})^2) = -2 (D_\mp \phi)^\dagger (D_\pm \phi) = -T_{\pm\pm}$.
- **Formal counterexample**: `Papers.arxiv_2509_05081.erratum_eq_2153_counterexample` (`Papers/arxiv_2509_05081/CPNCosetSurface.lean`) evaluates both sides on $\phi(x) = (\cos x^0, \sin x^0)$ at $x = 0$, obtaining $-\frac{1}{2} \neq \frac{1}{4}$.
- **Formalization**: Proved in `Papers.arxiv_2509_05081.cpnCoset_trace_pm` (`Papers/arxiv_2509_05081/CPNCosetSurface.lean`).

### 6. Root-$T\bar{T}$ Auxiliary-Field Parameterization — Eq. (5.58) vs. Eq. (B.12) (`current_draft.tex`, lines 2227 and 2764)

- **Source location**: `current_draft.tex`, line 2227 (Section 5.3.1) vs. line 2764 (Appendix B).
- **Note**: Eq. (5.58) in Section 5.3.1 (`current_draft.tex`, line 2227) includes a spurious half-angle factor $\gamma/2$ in the hyperbolic functions ($\cosh(\gamma/2), \sinh(\gamma/2)$), whereas eliminating the auxiliary field $v$ from $E = \tanh(\gamma/2)\sqrt{\nu_2}$ (matching Appendix B, Eq. (B.12), line 2764) yields $\cosh(\gamma)$ and $\sinh(\gamma)$.
- **Formal counterexample**: `Papers.arxiv_2509_05081.rootTT_eq2227_discrepancy` (`Papers/arxiv_2509_05081/SSSMBase.lean`) proves that at $\gamma = 2$, the unscaled and half-angle formulas disagree.
- **Formalization**: Proved in `Papers.arxiv_2509_05081.rootTT_lagrangian_cosh_sinh` (`Papers/arxiv_2509_05081/SSSMBase.lean`).

### 7. Field-Dependent Metric Flatness — Lemma 6.2 (`current_draft.tex`, line 2430)

- **Source location**: `current_draft.tex`, line 2430 (Section 6.1, Lemma 6.2).
- **Note**: Lemma 6.2 claims that vanishing stress tensor $T_{\mu\nu} = 0$ (at a fixed value of $E'$) forces $\nu_2 = 0$ and $h_{\mu\nu} = \eta_{\mu\nu}$. However, $\mathrm{tr}(j_\pm^2) = \mathrm{tr}(v_\pm^2)\bigl(1 + 4 E' \mathrm{tr}(v_+ v_-) + 4 (E')^2 \nu_2\bigr)$, so $T_{\mu\nu} = 0$ also admits the degenerate branch $1 + 4 E' \mathrm{tr}(v_+ v_-) + 4 (E')^2 \nu_2 = 0$ where $\nu_2 \neq 0$ and $h_{\mu\nu} \neq \eta_{\mu\nu}$.
- **Formal counterexample**: `Papers.arxiv_2509_05081.erratum_lemma_6_2_euclidean_counterexample` (`Papers/arxiv_2509_05081/GeometricInterpretation.lean`) constructs an explicit $N = 2$ configuration with $\mathrm{tr}(j_\pm^2) = 0$, regular metric denominator $1 - 4(E')^2\nu_2 = \frac{3}{4} \neq 0$, constant-field AF-SSSM EOM satisfied, $\nu_2 = 16 \neq 0$, and $h \neq \eta$.
- **Repairs**: Two adjusted formulations are proved in `Papers/arxiv_2509_05081/GeometricInterpretation.lean`:
  1. `Papers.arxiv_2509_05081.lemma_6_2_repair_nondegenerate_branch` (assuming the non-degeneracy condition $1 + 4 E' \mathrm{tr}(v_+ v_-) + 4 (E')^2 \nu_2 \neq 0$);
  2. `Papers.arxiv_2509_05081.lemma_6_2_repair_lorentzian_skewAdjoint` (assuming Lorentzian skew-adjoint reality $v_\pm^\dagger = -v_\pm$, real $E' \in \mathbb{R}$, and regular metric denominator $1 - 4 (E')^2 \nu_2 \neq 0$).

### 8. Moving-Frame Tangent Vector Conjugation — Eq. (6.36) (`current_draft.tex`, line 2561)

- **Source location**: `current_draft.tex`, line 2561 (Section 6.2, Eq. (6.36)).
- **Note**: Relating the AF-SSSM worldsheet tangent vector $r_\mu^{\mathrm{AF}} = (\Phi^{\mathrm{AF}})^{-1} \partial_z \Phi^{\mathrm{AF}} = \mathrm{Ad}_{(\Phi^{\mathrm{AF}})^{-1}}(t_\mu^{\mathrm{AF}})$ to the undeformed SSSM worldsheet tangent $r_\nu^{(0)} = (\Phi^{(0)})^{-1} \partial_z \Phi^{(0)}$ via $t_\mu^{\mathrm{AF}} = \sum_\nu \widetilde{\Lambda}_\mu{}^\nu t_\nu^{(0)}$ requires conjugating by $\Phi^{(0)}$ before applying $\widetilde{\Lambda}_\mu{}^\nu$ and then conjugating by $(\Phi^{\mathrm{AF}})^{-1}$:
  $$r_\mu^{\mathrm{AF}} = \mathrm{Ad}_{(\Phi^{\mathrm{AF}})^{-1}}\!\left(\sum_\nu \widetilde{\Lambda}_\mu{}^\nu \mathrm{Ad}_{\Phi^{(0)}}(r_\nu^{(0)})\right).$$
  Because $\Phi^{\mathrm{AF}}$ and $\Phi^{(0)}$ do not in general commute and $\mathrm{Ad}_{\Phi^{(0)}}$ sits inside the $\nu$-sum, pulling $\mathrm{Ad}_{(\Phi^{\mathrm{AF}})^{-1}\Phi^{(0)}}$ outside or omitting the adjoint actions fails.
- **Formal counterexample**: `Papers.arxiv_2509_05081.erratum_eq_2561_counterexample` (`Papers/arxiv_2509_05081/GeometricInterpretation.lean`) provides an explicit diagonal $2 \times 2$ witness refuting the misordered conjugation formulas.
- **Formalization**: Proved in `Papers.arxiv_2509_05081.symTafelTangent_afSSSM_repaired` (`Papers/arxiv_2509_05081/GeometricInterpretation.lean`).

### 9. Positive-Branch Euclidean $\sqrt{T\bar{T}}$ Action Minimization — Section 5.3.1 (`current_draft.tex`, lines 2240–2248)

- **Source location**: `current_draft.tex`, lines 2240–2248 (Section 5.3.1).
- **Note**: On the positive square-root branch $+\sqrt{\rho_2}$ of the Euclidean $\sqrt{T\bar{T}}$ Lagrangian $\mathcal{L}_{\mathrm{Euc}} = \frac{1}{2}\cosh(\gamma)(-s_{+-}) + \frac{1}{2}\sinh(\gamma)\sqrt{\rho_2}$, the claim that instantons ($\rho_2 = 0$) minimize the action relies implicitly on $\gamma \ge 0$ (matching $0 \le \gamma$ in Section 3) so that $\sinh(\gamma) \ge 0$. For any $\gamma < 0$, $\sinh(\gamma) < 0$ flips the $\sqrt{\rho_2}$ contribution negative, so configurations with $\rho_2 > 0$ strictly lower both the pointwise Lagrangian and its integrated action relative to the instanton.
- **Formal counterexample**: `Papers.arxiv_2509_05081.erratum_rootTTEuclid_neg_gamma_counterexample` (`Papers/arxiv_2509_05081/SSSMBase.lean`) proves that for every $\gamma < 0$, $\mathcal{L}_{\mathrm{Euc}}(\gamma, -1, 1) < \mathcal{L}_{\mathrm{Euc}}(\gamma, -1, 0)$ both pointwise and integrated over $[0, 1]$ with respect to Lebesgue measure.
- **Formalization**: Proved with explicit $\gamma \ge 0$, $\rho_2 \ge 0$, and finite-action integrability guards in `Papers.arxiv_2509_05081.rootTTEuclidLagrangian_min_pointwise` and `Papers.arxiv_2509_05081.rootTTEuclidAction_min` (with continuum witness `rootTTEuclidAction_min_witness`, `Papers/arxiv_2509_05081/SSSMBase.lean`).

## Source & Attribution

- **Title**: *Soliton Surfaces and the Geometry of Integrable Deformations of the $\mathbb{CP}^{N-1}$ Model*
- **Author(s)**: Christian Ferko, Michele Galli, Zejun Huang, Gabriele Tartaglino-Mazzucchelli
- **Copyright**: Copyright © 2025 Christian Ferko, Michele Galli, Zejun Huang, Gabriele Tartaglino-Mazzucchelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05081 (`arXiv:2509.05081v1`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical results, algebraic/differential identities, soliton-surface immersion formulas, stress-tensor flows, auxiliary-field sigma model (AF-SSSM) reductions, and geometric frame interpretations of Ferko, Galli, Huang, and Tartaglino-Mazzucchelli (`arXiv:2509.05081v1`). During formalization, nine minor typographical/sign/coefficient/implicit-domain discrepancies in `current_draft.tex` were identified, proved not holding as written via explicit Lean 4 counterexamples, and repaired with full proofs of all downstream results (see `## Formalization Notes`).

All declarations live in `namespace Papers.arxiv_2509_05081` and build on canonical `TauCeti.ComplexProjectiveSpace`, `PaperLib.Topology.ComplexProjectiveSpace`, `PaperLib.Geometry.DifferentialGeometry.ParametricSurface`, and `Mathlib` linear/differential/Lie-algebraic carriers.

## Module Structure

- `Papers/arxiv_2509_05081/CPNModel.lean` — Unit $\mathbb{C}^N$ multiplets, $U(1)$ gauge connection $A_\mu$, covariant derivatives $D_\mu\phi$, Lagrangian, Euler–Lagrange equations of motion, and stress-energy tensor $T^{\mu\nu}$.
- `Papers/arxiv_2509_05081/CPNInstantons.lean` — Topological charge $Q$, Bogomol'nyi energy-charge inequality, self-dual/anti-self-dual instanton equations, and explicit $Q = \pm 1$ BPST instanton configurations.
- `Papers/arxiv_2509_05081/CPNComplex.lean` — Light-cone / complex coordinates $\partial_\pm$, $D_\pm$, $T_{\pm\pm}$, chiral current conservation, and counterexample `erratum_eq_963_bpst_counterexample` for Eq. (2.36) (`current_draft.tex:963`).
- `Papers/arxiv_2509_05081/CPNProjector.lean` — Rank-1 Hermitian projector $P = \phi\phi^\dagger$, canonical bridge to `TauCeti.ComplexProjectiveSpace` and Fubini–Study `lineProjection`, and projector equations of motion.
- `Papers/arxiv_2509_05081/CPNLax.lean` — $\mathfrak{su}(N)$ Noether current $K_\mu = [\partial_\mu P, P]$, Lax pair $L_\pm(z) = \frac{2}{1 \pm z} K_\pm$, and zero-curvature equivalence with the equations of motion.
- `Papers/arxiv_2509_05081/SolitonSurface.lean` — Sym–Tafel immersion $r(z) = \Phi(z)^{-1}\partial_z\Phi(z)$, induced worldsheet metric, monodromy invariance, and $\mathbb{CP}^{N-1}$ soliton surface area element.
- `Papers/arxiv_2509_05081/CP1Surface.lean` — Isometric isomorphism $\mathfrak{su}(2) \simeq \mathbb{R}^3$, Gauss curvature $K = -\frac{1}{2}(1 - z^2)^2$, and mean curvature $H$ for $\mathbb{CP}^1$ soliton surfaces.
- `Papers/arxiv_2509_05081/CP1Parametric.lean` — Real spectral derivative, $SU(2)$ Sym–Tafel immersion, and bridge to `PaperLib.Geometry.DifferentialGeometry.ParametricSurface`.
- `Papers/arxiv_2509_05081/TTbarCPN.lean` — $T\bar{T}$ flow PDE, closed-form deformed Lagrangians, Picard iteration, Cauchy–Schwarz positivity, and counterexamples/repairs `erratum_eq_1355_paper_dLY_ne_seed`, `erratum_eq_1355_multiplet_counterexample`, `erratum_eq_1404_picardL2_diff`, and `erratum_eq_1404_taylorL3_diff`.
- `Papers/arxiv_2509_05081/InstantonPreservation.lean` — $d$-dimensional first-order stress-tensor deformation flow with explicit metric-dependent density $f(g, T)$, first-order and all-orders Taylor recursion for instanton preservation, and non-vacuity witnesses.
- `Papers/arxiv_2509_05081/SSSMBase.lean` — $\mathbb{Z}_2$-graded symmetric Lie algebra $\mathfrak{g}^{(0)} \oplus \mathfrak{g}^{(2)}$, Maurer–Cartan splitting, AF-SSSM EOM/Lax flatness, coset trace collapse, analytic instanton lifting, and Root-$T\bar{T}$ elimination (`rootTT_eq2227_discrepancy`, `erratum_rootTTEuclid_neg_gamma_counterexample`).
- `Papers/arxiv_2509_05081/CPNCosetSurface.lean` — Coset section $A(\phi) \in U(n+1)$, chiral coset traces (`erratum_eq_2153_counterexample`), deformed $\mathbb{CP}^1$ soliton surface curvatures, and mean-curvature sign repair (`erratum_eq_2138_meanCurvature_counterexample`).
- `Papers/arxiv_2509_05081/GeometricInterpretation.lean` — Field-dependent metric $h_{\mu\nu}$, Lemma 6.1 commutator identities, Lemma 6.2 counterexample (`erratum_lemma_6_2_euclidean_counterexample`) + two adjusted formulations, and moving frame $\widetilde{\Lambda}(z)$ (`erratum_eq_2561_counterexample`).

## Summary of Counterexamples and Repairs

All nine minor source discrepancies in `arXiv:2509.05081v1` (`current_draft.tex`) are documented in full detail in `## Formalization Notes` with formal counterexamples and amended theorems:

1. `Papers.arxiv_2509_05081.erratum_eq_963_bpst_counterexample` (`current_draft.tex:963`)
2. `Papers.arxiv_2509_05081.erratum_eq_1355_paper_dLY_ne_seed` / `erratum_eq_1355_multiplet_counterexample` (`current_draft.tex:1355`)
3. `Papers.arxiv_2509_05081.erratum_eq_1404_picardL2_diff` / `erratum_eq_1404_taylorL3_diff` (`current_draft.tex:1404`)
4. `Papers.arxiv_2509_05081.erratum_eq_2138_meanCurvature_counterexample` (`current_draft.tex:2138`)
5. `Papers.arxiv_2509_05081.erratum_eq_2153_counterexample` (`current_draft.tex:2153`)
6. `Papers.arxiv_2509_05081.rootTT_eq2227_discrepancy` (`current_draft.tex:2227` vs. `2764`)
7. `Papers.arxiv_2509_05081.erratum_lemma_6_2_euclidean_counterexample` (`current_draft.tex:2430`)
8. `Papers.arxiv_2509_05081.erratum_eq_2561_counterexample` (`current_draft.tex:2561`)
9. `Papers.arxiv_2509_05081.erratum_rootTTEuclid_neg_gamma_counterexample` (`current_draft.tex:2240–2248`)

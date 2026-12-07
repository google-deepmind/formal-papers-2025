# Surface Nematic Uniformity (`arXiv:2505.06037v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrea Pedrini and Epifanio G. Virga, *Surface Nematic Uniformity* (`arXiv:2505.06037v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Surface Nematic Uniformity*
- **Author(s)**: Andrea Pedrini, Epifanio G. Virga
- **Copyright**: Copyright © 2025 Andrea Pedrini, Epifanio G. Virga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06037 (`arXiv:2505.06037v1`); arXiv cond-mat.soft (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, equations, derivations, and classifications in Sections 2–5 and Appendices A–B of `Surface_uniformity.tex` (`arXiv:2505.06037v1`) under standard Lean axioms:

- **Coordinate-free surface differential calculus (Section 2)**: second- and third-rank skew-symmetrization, axial vectors, surface and covariant curls and divergences, differentiation along surface curves, scalar and vector integrability conditions, positively oriented moving frames, Cartanian gliding laws and connector symmetry, mean and Gaussian curvature from connectors, Darboux frames, spin vectors, orthogonal-congruence Darboux connector representations and geodesic torsion symmetry, Levi-Civita parallel transport ($\gamma' + \kappa_\mathrm{g} = 0$ and tangential spin equivalence), and isothermal charts.
- **Surface nematic uniformity and isometric invariance (Section 3)**: intrinsic splay $S = \mathrm{div}_\mathrm{s}\mathbf{n}$ and signed bend $b_\perp = (\mathbf{n} \times \mathrm{curl}_\mathrm{s}\mathbf{n}) \cdot \mathbf{n}_\perp$, vanishing covariant twist, equivalent formulations of uniformity, $\mathsf{SO}(3)$ frame rotations, surface chain rule, vector integrability reduction, and invariance of uniformity under surface isometries.
- **Analytic characterization and Niv–Efrati condition (Appendix A)**: connector first-order PDEs from vector integrability, necessary condition $b_\perp^2 + S^2 = -K \ge 0$, redundancy of $\nabla_\mathrm{s}\mathbf{n}_\perp$ integrability, and Weingarten inversion.
- **Uniform geodesics and duality (Section 4)**: angular parametrization $(S, b_\perp) = (\cos\alpha, \sin\alpha)$ for $K = -1$, characterization of Levi-Civita parallel transport along geodesics, intrinsic uniform geodesic criterion $\mathbf{t}_\perp \cdot (\nabla_\mathrm{s}\mathbf{t})\mathbf{t}_\perp = \pm 1 \iff \hat{\mathbf{c}} = \pm\mathbf{t}_\perp$, and right/left duality of uniform director fields.
- **Beltrami's pseudosphere and classification of uniform fields (Section 5 & Appendix B)**: isothermal parametrization on $[0, 2\pi] \times (1, +\infty)$, coordinate moving frame and gliding laws, $K = -1$, self-conjugacy of meridians, meridian-conveyed uniform fields and loxodromes, Clairaut geodesic classification, geodesic coordinates $(\varphi, \vartheta)$ and Jacobian invertibility, surface gradient in geodesic coordinates, complete classification $u_0 = \pm\rho + m$ into right and left uniform geodesic families, unique duality for every semicircular geodesic, rim defect angle $\vartheta_0 = \arccos((4\pi^2 - 1)/(4\pi^2 + 1))$, separating meridian limit $\rho \to +\infty$ ($u \to m^\pm$), asymptotic meridian limits $m \to \mp\infty$, and end-to-end joint pseudosphere witnesses.

Background classical theorems mentioned in prose discussion (Chern's local existence of isothermal coordinates, Man–Cohen surface polar decomposition, and Minding's local isometry theorem) are not re-proved here; supplementary numerical plots and animations are outside the formal scope.

## Module Map

- `Papers/arxiv_2505_06037.lean`: root umbrella module exporting all nine modules.
- `Papers/arxiv_2505_06037/Preliminaries.lean`: Section 2.
- `Papers/arxiv_2505_06037/SurfaceUniformity.lean`: Section 3.1.
- `Papers/arxiv_2505_06037/IsometricInvariance.lean`: Section 3.2.
- `Papers/arxiv_2505_06037/AnalyticCharacterization.lean`: Appendix A.
- `Papers/arxiv_2505_06037/UniformGeodesics.lean`: Section 4.
- `Papers/arxiv_2505_06037/Pseudosphere.lean`: Section 5 part 1 & Appendix B.
- `Papers/arxiv_2505_06037/ClairautGeodesics.lean`: Section 5 part 2 & Appendix B.
- `Papers/arxiv_2505_06037/PseudosphereUniformity.lean`: Section 5 part 3 & Appendix B.
- `Papers/arxiv_2505_06037/PseudosphereWitnesses.lean`: End-to-end joint pseudosphere witnesses (Sections 3–5 & Appendices A–B).

## Formalization Notes

Five minor sign, commutation, and seam-extremum discrepancies in `Surface_uniformity.tex` (`arXiv:2505.06037v1`) were identified, formalized with compiling counterexamples on genuine curved surfaces, and repaired for all downstream results:

1. **Duality normal-curl sign (`Surface_uniformity.tex:591`, `arXiv:2505.06037v1`)**:
   - *Source formula*: $-b_\perp = \mathrm{curl}_\mathrm{s}\,\mathbf{n} \cdot \boldsymbol{\nu} = \sin\alpha$.
   - *Clarification*: Under the paper's conventions in `\label{eq:c_1_c_2}` ($c_1 = -b_\perp = \mathrm{curl}_\mathrm{s}\,\mathbf{n} \cdot \boldsymbol{\nu}$) and `\label{eq:c_representation}` ($\mathbf{c} = -\sin\alpha\,\mathbf{n} + \cos\alpha\,\mathbf{n}_\perp$ with $\sin\alpha = b_\perp$), the frame in `\label{eq:n_n_perp_representations}` has spin connector $\mathbf{c} = \pm\mathbf{t}_\perp = -\sin\alpha\,\mathbf{n} + \cos\alpha\,\mathbf{n}_\perp$, giving $\mathbf{c} \cdot \mathbf{n} = -\sin\alpha$.
   - *Formalization*: `Papers.arxiv_2505_06037.duality_splay_and_bend` establishes $-b_\perp = \mathrm{curl}_\mathrm{s}\,\mathbf{n} \cdot \boldsymbol{\nu} = -\sin\alpha$, and `Papers.arxiv_2505_06037.counterexample_duality_curl_sign` exhibits a counterexample to the $+\sin\alpha$ sign on a $K = -1$ saddle surface at $\alpha = \pi/2$ (in `Papers/arxiv_2505_06037/UniformGeodesics.lean`).

2. **Curvature-connector cross-product order in Codazzi PDEs (`Surface_uniformity.tex:914` and `Surface_uniformity.tex:926`, `\label{eq:d_1_pde}` and `\label{eq:d_2_pde}`, `arXiv:2505.06037v1`)**:
   - *Source formulas*: $\mathrm{curl}_\mathrm{s}\mathbf{d}_1 = (\mathbf{c}_\perp \cdot \mathbf{d}_2)\boldsymbol{\nu} - (\mathbf{d}_1 \otimes \mathbf{d}_1 + \mathbf{d}_2 \otimes \mathbf{d}_2)\mathbf{n}_\perp$ and $\mathrm{curl}_\mathrm{s}\mathbf{d}_2 = -(\mathbf{c}_\perp \cdot \mathbf{d}_1)\boldsymbol{\nu} + (\mathbf{d}_1 \otimes \mathbf{d}_1 + \mathbf{d}_2 \otimes \mathbf{d}_2)\mathbf{n}$.
   - *Clarification*: Taking axial vectors of $2\mathrm{skw}((\nabla_\mathrm{s}\mathbf{n})(\nabla_\mathrm{s}\boldsymbol{\nu}) \otimes \boldsymbol{\nu})$ and $2\mathrm{skw}((\nabla_\mathrm{s}\boldsymbol{\nu})^2 \otimes \boldsymbol{\nu})$ yields $-\boldsymbol{\nu} \times ((\mathbf{d}_1 \otimes \mathbf{d}_1 + \mathbf{d}_2 \otimes \mathbf{d}_2)\mathbf{n})$ and $-\boldsymbol{\nu} \times ((\mathbf{d}_1 \otimes \mathbf{d}_1 + \mathbf{d}_2 \otimes \mathbf{d}_2)\mathbf{n}_\perp)$. Commuting $\boldsymbol{\nu} \times \cdot$ past $\mathbf{d}_1 \otimes \mathbf{d}_1 + \mathbf{d}_2 \otimes \mathbf{d}_2$ holds only when $\mathbf{d}_1 \otimes \mathbf{d}_1 + \mathbf{d}_2 \otimes \mathbf{d}_2$ acts as a scalar on the tangent plane (when mean curvature $H = 0$).
   - *Formalization*: `Papers.arxiv_2505_06037.vecIntegrabilityCond_grad_n_iff` and `Papers.arxiv_2505_06037.vecIntegrabilityCond_weingartenMap_iff` state the exact tangential terms, and `Papers.arxiv_2505_06037.exists_uniformField_counterexample_appendixA` refutes the commuted form on a $K = -1$, $H \neq 0$ surface (in `Papers/arxiv_2505_06037/AnalyticCharacterization.lean`).

3. **Conclusion scope of $\mathbf{H} = \nabla_\mathrm{s}\boldsymbol{\nu}$ integrability (`Surface_uniformity.tex:923`, `arXiv:2505.06037v1`)**:
   - *Source prose*: States that applying vector integrability to $\mathbf{H} = \nabla_\mathrm{s}\boldsymbol{\nu}$ yields both $b_\perp^2 + S^2 = -K$ and `\label{eq:d_2_pde}`.
   - *Clarification*: Because $\nabla_\mathrm{s}\boldsymbol{\nu}$ does not involve the spin connector $\mathbf{c}$, its vector integrability condition is equivalent to the two Codazzi PDEs `\label{eq:d_1_pde}` and `\label{eq:d_2_pde}` (`Papers.arxiv_2505_06037.vecIntegrabilityCond_weingartenMap_iff`), whereas $b_\perp^2 + S^2 = -K$ arises from the integrability of $\nabla_\mathrm{s}\mathbf{n}$ (`Papers.arxiv_2505_06037.vecIntegrabilityCond_grad_n_iff` and `Papers.arxiv_2505_06037.nivEfrati_gaussianCurvature_eq`).

4. **Sign in Weingarten inversion (`Surface_uniformity.tex:932`, `arXiv:2505.06037v1`)**:
   - *Source formula*: $\mathbf{n} = (\nabla_\mathrm{s}\boldsymbol{\nu})^{-1}\mathbf{d}_1$ and $\mathbf{n}_\perp = (\nabla_\mathrm{s}\boldsymbol{\nu})^{-1}\mathbf{d}_2$.
   - *Clarification*: From the third gliding law $\nabla_\mathrm{s}\boldsymbol{\nu} = -\mathbf{n} \otimes \mathbf{d}_1 - \mathbf{n}_\perp \otimes \mathbf{d}_2$, applying $\nabla_\mathrm{s}\boldsymbol{\nu}$ to $\mathbf{n}$ and $\mathbf{n}_\perp$ gives $(\nabla_\mathrm{s}\boldsymbol{\nu})\mathbf{n} = -\mathbf{d}_1$ and $(\nabla_\mathrm{s}\boldsymbol{\nu})\mathbf{n}_\perp = -\mathbf{d}_2$, so $\mathbf{n} = -(\nabla_\mathrm{s}\boldsymbol{\nu})^{-1}\mathbf{d}_1$ and $\mathbf{n}_\perp = -(\nabla_\mathrm{s}\boldsymbol{\nu})^{-1}\mathbf{d}_2$.
   - *Formalization*: `Papers.arxiv_2505_06037.HasGlidingLaws.weingartenMap_mulVec_e₁`, `Papers.arxiv_2505_06037.HasGlidingLaws.weingartenMap_mulVec_e₂`, `Papers.arxiv_2505_06037.HasGlidingLaws.eq_e₁_iff_weingartenMap_mulVec_eq_neg_d₁`, and `Papers.arxiv_2505_06037.HasGlidingLaws.eq_e₂_iff_weingartenMap_mulVec_eq_neg_d₂` establish the signed relations, and `Papers.arxiv_2505_06037.exists_uniformField_counterexample_appendixA` refutes the unsigned identity (in `Papers/arxiv_2505_06037/AnalyticCharacterization.lean`).

5. **Rim angle vs. maximum seam mismatch (`Surface_uniformity.tex:842–846`, `arXiv:2505.06037v1`)**:
   - *Source prose*: States that for $m = 0$, the maximum angular mismatch of directors along the singular meridian ($u = 0$ identified with $u = 2\pi$, $v \ge 1$) is attained on the bounding rim $v = 1$ and equals $\vartheta_0 = \arccos\!\left(\frac{4\pi^2 - 1}{4\pi^2 + 1}\right)$ (`fig:uniform_geodesics_a`).
   - *Clarification*: Along $u = 0 \equiv 2\pi$, the right uniform circle through $(2\pi, v)$ with $m = 0$ satisfies $\vartheta(2\pi, v) = \arccos\!\left(\frac{4\pi^2 - v^2}{4\pi^2 + v^2}\right)$, which increases with $v \ge 1$ and takes its *minimum* value $\vartheta_0 < \pi/2$ at the rim $v = 1$. Since the left and right reconstructed directors satisfy $\mathbf{n}(0^+, v) \cdot \mathbf{n}(2\pi^-, v) = -\cos\vartheta(v)$, the oriented vector mismatch $\arccos(\mathbf{n}(0^+, v) \cdot \mathbf{n}(2\pi^-, v)) = \pi - \vartheta(v)$ attains its maximum $\pi - \vartheta_0 > \vartheta_0$ at $v = 1$, whereas the headless director (nematic line-field) mismatch $\arccos|\mathbf{n}(0^+, v) \cdot \mathbf{n}(2\pi^-, v)|$ equals $\vartheta_0$ at $v = 1$ and strictly exceeds $\vartheta_0$ in the interior (attaining $\pi/2 > \vartheta_0$ at $v = 2\pi$).
   - *Formalization*: `Papers.arxiv_2505_06037.rimDefectAngle_le_rightUniformZeroSeamAngle` proves $\vartheta_0 \le \vartheta(v)$ for all $1 \le v$, and `Papers.arxiv_2505_06037.rightUniformZeroSeam_mismatch_counterexample` exhibits the seam mismatch values at $v = 1$ and $v = 2\pi$ (in `Papers/arxiv_2505_06037/PseudosphereUniformity.lean`).

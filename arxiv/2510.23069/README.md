# Effective Numerical Integration on Complex Shaped Elements by Discrete Signed Measures (`arXiv:2510.23069v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `main_arxiv.tex` (`arXiv:2510.23069v1`, compiled lines 53–819; text after `\end{document}` at line 819 is uncompiled and excluded).

### 1. Coefficient of `E_n(f; B)` in the Cumulative Error Estimate

- **Source location**: `main_arxiv.tex` (`arXiv:2510.23069v1`), Section 2, Proposition 2.1 (Eq. (7), lines 216–228) and proof lines 230–245 (with downstream Remark 2.3, Eq. (8), lines 255–260).
- **Note**: The compiled statement (Eq. (7), line 224) and the intermediate unperturbed-sample estimate in its proof (line 233) write the moment-perturbation coefficient of $E_n(f; B)$ as $1$:
  $$
  \left(\|f\|_{L^2_\lambda(B)} + \sqrt{\lambda(B)}\bigl(E_n(f; B) + \|\mathbf{f} - \tilde{\mathbf{f}}\|_\infty\bigr)\right)\|\mathbf{m} - \tilde{\mathbf{m}}\|_2.
  $$
  Letting $p \in \mathbb{P}_n$ achieve $\|f - p\|_{\infty, B} = E_n(f; B)$ and decomposing
  $$
  \langle \mathbf{w} - \tilde{\mathbf{w}}, \mathbf{f} \rangle = \langle \mathbf{w} - \tilde{\mathbf{w}}, \mathbf{p} \rangle + \langle \mathbf{w} - \tilde{\mathbf{w}}, \mathbf{f} - \mathbf{p} \rangle,
  $$
  the first pairing gives $\|p\|_{L^2_\lambda(B)}\|\mathbf{m} - \tilde{\mathbf{m}}\|_2 \le (\|f\|_{L^2_\lambda(B)} + \sqrt{\lambda(B)}\,E_n(f; B))\|\mathbf{m} - \tilde{\mathbf{m}}\|_2$, while the second pairing gives $\|\mathbf{w} - \tilde{\mathbf{w}}\|_1\,\|f - p\|_{\infty, B} \le \sqrt{\lambda(B)}\,E_n(f; B)\,\|\mathbf{m} - \tilde{\mathbf{m}}\|_2$. Combining both contributions yields coefficient `2` rather than `1` in front of $E_n(f; B)$ inside the $\|\mathbf{m} - \tilde{\mathbf{m}}\|_2$ factor:
  $$
  \left(\|f\|_{L^2_\lambda(B)} + \sqrt{\lambda(B)}\bigl(2\,E_n(f; B) + \|\mathbf{f} - \tilde{\mathbf{f}}\|_\infty\bigr)\right)\|\mathbf{m} - \tilde{\mathbf{m}}\|_2.
  $$
- **Counterexample in Lean**: `exists_counterexample_prop_errest_coeff_one` and `not_prop_errest_coeff_one` in `Papers/arxiv_2510_23069/CompressionError.lean` instantiate every standing and local hypothesis on $d = 1$, $n = 0$, $\mu = \lambda$ equal to the Chebyshev measure $dt/\sqrt{1 - t^2}$ on $B = \Omega = [-1, 1]$ ($\lambda(B) = \mu(\Omega) = \pi$), orthonormal basis $p_0 \equiv 1/\sqrt{\pi}$, single Gauss–Chebyshev node $x_0 = 0$ with weight $u_0 = \pi$, unperturbed samples $\tilde{\mathbf{f}} = \mathbf{f}$ ($\|\mathbf{f} - \tilde{\mathbf{f}}\|_\infty = 0$), perturbed moment $\tilde{m}_0 = 2\sqrt{\pi}$ (with exact moment $m_0 = \sqrt{\pi}$), and the continuous tent function $f(t) = \max(0, 1 - 100|t|)$. Here the approximation error exceeds the bound with coefficient `1` (which is at most $\frac{3}{2}\pi + \frac{1}{5}\sqrt{\pi} < 2\pi - \frac{1}{25} \le \left|\int_\Omega f\,d\mu - \langle \tilde{\mathbf{w}}, \tilde{\mathbf{f}} \rangle\right|$).
- **Amended statements and special cases**:
  - `prop_errest_repaired` and `prop_errest_repaired_of_compactSpace` (`Papers/arxiv_2510_23069/CompressionError.lean`) and `splineCheap_errest_repaired_of_box`, `splineCheap_errest_repaired` (`Papers/arxiv_2510_23069/SplineCurvilinear.lean`) prove the amended estimate with `2 * E_n(f; B)` inside the $\|\mathbf{m} - \tilde{\mathbf{m}}\|_2$ term.
  - `prop_errest_coeff_one_of_mtilde_eq` and `prop_errest_coeff_one_of_mem_poly` (`Papers/arxiv_2510_23069/CompressionError.lean`) verify that coefficient `1` holds when $\tilde{\mathbf{m}} = \mathbf{m}$ or when $f|_B \in \mathbb{P}_n$.
  - `remark3_dom_dominating_terms` and `remark3_dom_quadratic_residual` (`Papers/arxiv_2510_23069/CompressionError.lean`) formalize the dominating linear decomposition of Remark 2.3 (Eq. (8)) with the resulting $3\sqrt{\lambda(B)}\,\delta^2$ quadratic residual bound.

### 2. Explicit Integrability and Division-Positivity Hypotheses in Section 2

- **Source location**: `main_arxiv.tex` (`arXiv:2510.23069v1`), Section 2, Theorem 2.1 (lines 106–128) and Corollary 2.1, Eq. (6) (lines 155–158).
- **Note**:
  - In Theorem 2.1, $\mu$ is a finite measure on a possibly unbounded support $\Omega \subseteq \mathbb{R}^d$ (as in Remark 2.2), and the moments $m_j = \int_\Omega p_j(x)\,d\mu$ presuppose polynomial integrability. `thm2_1` (`Papers/arxiv_2510_23069/Compression.lean`) makes this explicit via `hμ_int : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n, Integrable q μ`; whenever $\Omega \subseteq B$ and $B$ is bounded, `integrable_of_isBounded_support` discharges it automatically (as in `cor_christoffel_bound` and `prop_errest_repaired`). Conversely, `isPolyDetermining_support_of_orthonormal`, `card_nodes_ge_of_ortho`, `isFiniteMeasure_of_integrable_polynomialsDegLE`, and `isFiniteMeasure_of_ortho_exact` derive polynomial determination of $B$, $N \le M$, and measure finiteness automatically, so those redundant hypotheses are omitted from `thm2_1`.
  - In Corollary 2.1, Eq. (6), assuming $\omega^2 / \sigma \in L^1(\Omega)$ for $d\mu = \omega\,dx$ and $d\lambda = \sigma\,dx$ implicitly requires $\sigma(x) > 0$ almost everywhere on $\Omega$ where $\omega(x) \neq 0$. Because real division in Lean totalizes `a / 0 = 0`, `cor_absCont_stability` includes the explicit guard `h_pos : ∀ᵐ z ∂(volume.restrict μ.support), ω z ≠ 0 → 0 < σ z`.

### 3. Concrete Geometric Witnesses for $\Omega_1$–$\Omega_4$ in Section 3

- **Source location**: `main_arxiv.tex` (`arXiv:2510.23069v1`), Section 3.1 (lines 305–310) and Section 3.2 (lines 520–543).
- **Note**: The exact numerical vertex, knot, and ball-center coordinates for the numerical examples $\Omega_1$–$\Omega_4$ reside in external `.eps` figures and MATLAB/Python scripts rather than in `main_arxiv.tex`. The formalization instantiates explicit non-degenerate witness domains matching the compiled TeX descriptions:
  - `omega1Witness` and `omega2Witness` (`Papers/arxiv_2510_23069/SplineWitnesses.lean`) realize $\Omega_1$ (nonconvex, 4 linear sides and 1 two-panel cubic spline side) and $\Omega_2$ (convex, 6 linear sides and 1 cubic spline side) as verified `SplineBoundaryCurve` elements.
  - `omega3Set` and `omega4Set` (`Papers/arxiv_2510_23069/QmcCompression.lean`) realize $\Omega_3$ (intersection of the closed unit ball with a nonconvex L-shaped 2-box polyhedral assembly modeling the paper's 20-vertex/30-triangular-facet polyhedron $\cap$ unit ball) and $\Omega_4$ (union of 5 balls of radius $1/2$ centered in $[0,1]^3$), while `isCompact_polyhedronUnion_inter_closedBall`, `volume_frontier_polyhedronUnion_inter_closedBall_eq_zero`, and the Section 3.2 QMC theorems hold for arbitrary finite unions of convex polyhedra intersected with any closed ball.

## Source & Attribution

- **Title**: *Effective numerical integration on complex shaped elements by discrete signed measures*
- **Author(s)**: Laura Rinaldi, Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2025 Laura Rinaldi, Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23069 (`arXiv:2510.23069v1`, submitted 2025-10-27); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory formalizes the theoretical results and geometric quadrature constructions of Laura Rinaldi, Alvise Sommariva, and Marco Vianello (`main_arxiv.tex`, `arXiv:2510.23069v1`, compiled lines 53–819) in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2510_23069`. All Lean declarations are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Boundary of formalization:
- All compiled mathematical statements, estimates, remarks, and geometric quadrature constructions in Sections 2, 3.1, and 3.2 are formalized on measure-theoretic, Euclidean, polynomial, Jordan-contour, and convex-polyhedral carriers, with concrete nonconvex and convex planar spline witnesses (`omega1Witness`, `omega2Witness`) and 3D QMC witnesses (`omega3Set`, `omega4Set`) modeling the geometric configurations described in the compiled TeX (the external `.eps` plot files and MATLAB/Python scripts are not included in the staged source).
- Proposition 2.1 (Eq. (7)) is formalized in amended form (`2 * E_n(f; B)` in the moment-perturbation term) alongside a compiling counterexample refuting coefficient `1`; see `## Formalization Notes`.
- Numerical benchmark tables, CPU timings, and randomized floating-point error plots in Section 3 are empirical experiments and are not formalized as theorem claims.

## Section-to-Module Mapping

| Source section / label | Compiled TeX lines | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2, Theorem 2.1 | 106–144 | `Compression.lean` | `thm2_1`, `thm2_1_moment_system`, `thm2_1_sum_weights`, `isPolyDetermining_support_of_orthonormal`, `card_nodes_ge_of_ortho` |
| Section 2, Corollary 2.1 (Eq. (5), Eq. (6)) | 148–190 | `Compression.lean` | `cor_christoffel_bound_exists_max`, `cor_christoffel_bound`, `cor_absCont_stability` |
| Section 2, Remark 2.1 | 196–199 | `ChebyshevProduct.lean`, `SplineCurvilinear.lean` | `sqrt_boxChristoffelDiag_le`, `sqrt_boxChristoffelDiag_unitSquare_le`, `boxChristoffelDiag_corner_eq`, `remark1_chebyshev_christoffel_bound`, `remark1_unitSquare_christoffel_bound` |
| Section 2, Remark 2.2 | 201–210 | `CompressionError.lean` | `remark2_disjoint_supports` |
| Section 2, Proposition 2.1 (Eq. (7)) | 216–245 | `CompressionError.lean` | `prop_errest_repaired`, `prop_errest_repaired_of_compactSpace`, `prop_errest_coeff_one_of_mtilde_eq`, `prop_errest_coeff_one_of_mem_poly`, `exists_counterexample_prop_errest_coeff_one`, `not_prop_errest_coeff_one` |
| Section 2, Remark 2.3 (Eq. (8)) | 247–260 | `CompressionError.lean` | `remark3_dom_dominating_terms`, `remark3_dom_quadratic_residual` |
| Section 3.1, multivariate Chebyshev & Green tools | 276–302 | `ChebyshevProduct.lean`, `ChebyshevGreen.lean` | `boxChebyshevMeasure`, `boxChebBasisPoly`, `gaussChebBoxNode`, `gaussChebBoxWeight`, `integral_poly_eq_sum_gaussChebBox`, `chebBoxAntideriv`, `curl_zero_chebBoxAntideriv`, `boxChebyshevMeasure_eq_withDensity` |
| Section 3.1, planar spline curvilinear quadrature (Eq. (9)) | 279–302 | `SplineCurvilinear.lean` | `IsSplineBoundaryCurve`, `SplineBoundaryCurve`, `SplineBoundaryCurve.boxMin`, `SplineBoundaryCurve.boxMax`, `splineGreenMoment_eq_momentVec`, `splineCheapWeights`, `splineCheap_exact`, `splineCheap_christoffel_bound`, `splineCheap_absCont_stability`, `splineCheap_errest_repaired` |
| Section 3.1, planar witnesses $\Omega_1, \Omega_2$ | 305–310 | `SplineWitnesses.lean` | `omega1Witness`, `not_convex_omega1Domain`, `omega1Witness_exact`, `omega1Witness_absCont_stability_explicit`, `omega2Witness`, `convex_omega2Domain`, `omega2Witness_exact`, `omega2Witness_absCont_stability` |
| Section 3.2, 3D QMC compression (Eq. (14), Eq. (15)) and $\Omega_3, \Omega_4$ | 503–699 | `QmcCompression.lean` | `qmcMeasure`, `qmcMomentVec`, `qmcCheapWeights`, `qmc3_cheap_exact_and_l1_bound`, `qmc3_christoffel_bound`, `qmc3_error_estimate`, `tendsto_integral_qmcMeasure`, `l1Norm_lebesgue_cheapWeights_le`, `tendsto_stability_ratio_qmcCheapWeights`, `omega3Set`, `omega4Set`, `omega3_qmc_compression_and_convergence`, `omega4_qmc_compression_and_convergence` |

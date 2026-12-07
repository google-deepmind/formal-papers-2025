# Measure Transport via Pseudo-Cones (`arXiv:2503.10449`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rolf Schneider, *"Measure transport via pseudo-cones"* (`arXiv:2503.10449`, `Transport.pseudocones.tex`), proving all definitions, lemmas, and theorems unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the Lean 4 formalization of Rolf Schneider, *"Measure transport via pseudo-cones"* (`arXiv:2503.10449`, `Transport.pseudocones.tex`), two minor statement discrepancies were identified and verified with formal counterexamples. Neither affects the validity of Theorem 1 or Theorem 2.

### 1. Boundary Supporting Points for Dual Directions in $\Omega_{C^\circ} \setminus \omega_K$

- **Source location**: `Transport.pseudocones.tex`, Section 1 (p. 2, line 150) and Section 3 (p. 7, line 349).
- **Note**: Line 150 defines $\alpha_K^* : \Omega_{C^\circ} \setminus \omega_K \to \Omega_C$ by letting $\alpha_K^*(u)$ be the unique $v \in \Omega_C$ for which $u$ is an outer unit normal of $K$ at $\rho_K(v)v$, and line 349 asserts "$x_0 \notin \partial C$, since $u \in \Omega_{C^\circ} \setminus \omega_{K_0}$". However, for $u \in \Omega_{C^\circ} \setminus \omega_K$, the unique normal basepoint $x \in \partial K$ can lie on $\partial C$, in which case $x / \|x\| \in \mathrm{cl}\,\Omega_C \setminus \Omega_C$.
- **Counterexample (`EuclideanSpace ℝ (Fin 2)`)**: Let $C = [0, \infty)^2$ (`Convex.nonnegQuadrantFinTwo`) and $K = \{x \in C : x_0 + x_1 \ge 1\}$ (`Convex.truncatedQuadrantFinTwo`), which is a $C$-pseudo-cone with $\operatorname{dist}(o, K) = 1/\sqrt{2}$. For $u = (-4/5, -3/5) \in \Omega_{C^\circ}$, every $x \in K$ satisfies $\langle x, u \rangle = -\frac{4}{5} x_0 - \frac{3}{5} x_1 \le -\frac{3}{5}(x_0 + x_1) \le -\frac{3}{5}$, with equality if and only if $x = (0, 1) \in \partial C$. Hence $u \in \Omega_{C^\circ} \setminus \omega_K$ is nonsingular, while its unique normal basepoint $x = (0, 1)$ lies on $\partial C$ and $x / \|x\| = (0, 1) \in \mathrm{cl}\,\Omega_C \setminus \Omega_C$. Formalized in `Papers.arxiv_2503_10449.exists_nonsingular_revRadialGaussMap_notMem_omegaCone` (`Papers/arxiv_2503_10449/ReverseRadialGaussMap.lean`).
- **Resolution in Theorem 1**: On $\Omega_{C^\circ} \setminus \omega_K$, $\alpha_K^*(u) = x_K(u) / \|x_K(u)\|$ is well-defined and continuous with values in $\mathrm{cl}\,\Omega_C \subseteq S^{n-1}$ (`Papers.arxiv_2503_10449.revRadialGaussMapSphere`). In the proof of Theorem 1, passing to the limit on $S^{n-1}$ yields $(\alpha_{K_0}^*)_\sharp \mu = \nu$ as Borel measures on $S^{n-1}$. Because $\nu$ is supported on $\Omega_C$, it follows immediately that $\alpha_{K_0}^*(u) \in \Omega_C$ for $\mu$-almost every $u$, so Theorem 1 holds as stated (`Papers.arxiv_2503_10449.gauss_image_transport_pseudoCone` in `Papers/arxiv_2503_10449/GaussImageTransport.lean`).

### 2. Codomain of the Logarithmic Transport Cost

- **Source location**: `Transport.pseudocones.tex`, Section 3 (p. 5, line 266).
- **Note**: Line 266 writes $c : \Omega_{C^\circ} \times \Omega_C \to (0, \infty)$ for $c(u, v) := -\log |\langle u, v \rangle|$, whereas line 270 states that $c$ is nonnegative. When $e_0 \in \Omega_C$ is Soltan's unit axis vector satisfying $-e_0 \in \Omega_{C^\circ}$, $|\langle -e_0, e_0 \rangle| = 1$ gives $c(-e_0, e_0) = -\log 1 = 0$, so the codomain of $c$ is $[0, \infty)$ rather than $(0, \infty)$. Formalized in `Papers.arxiv_2503_10449.exists_logInnerCost_eq_zero` (`Papers/arxiv_2503_10449/KantorovichDuality.lean`). All subsequent arguments in the paper use only $c \ge 0$.

## Source & Attribution

- **Title**: *Measure transport via pseudo-cones*
- **Author(s)**: Rolf Schneider
- **Copyright**: Copyright © 2025 Rolf Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.10449 (`arXiv:2503.10449v2`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, and theorem in `Transport.pseudocones.tex` is formalized in `namespace Papers.arxiv_2503_10449` on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProperCone`, `Convex.IsCPseudoCone`, `Convex.omegaCone`, `Convex.omegaDualCone`, `Convex.pseudoRadialFun`, `Convex.pseudoSupportFun`, `Convex.copolar`, `Convex.TendstoPseudoCone`, `TauCeti.IsCoupling`).
- All declarations compile unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Two minor statement discrepancies identified during formalization (regarding boundary supporting points of pseudo-cones in $\Omega_{C^\circ} \setminus \omega_K$ and the inclusion of $0$ in the codomain $[0, \infty)$ of the logarithmic transport cost $c$) are documented in [Formalization Notes](#formalization-notes); Theorem 1 and Theorem 2 hold in full strength.

## Module Overview

- [`Papers/arxiv_2503_10449.lean`](Papers/arxiv_2503_10449/): top-level module importing the full formalization.
- [`Papers/arxiv_2503_10449/ReverseRadialGaussMap.lean`](Papers/arxiv_2503_10449/ReverseRadialGaussMap.lean): Section 1 — singular dual directions $\omega_K$ (`fullSingularDualDirs`, `Convex.singularDualDirections`), Hausdorff dimension bound $\dim_{\mathcal{H}}(\omega_K) \le \dim E - 2$ (`dimH_singularDualDirections_le`, `dimH_fullSingularDualDirs_le`), reverse radial Gauss map $\alpha_K^*$ (`revRadialGaussMap`), radial recovery, outer normal characterization, continuity on $\Omega_{C^\circ} \setminus \omega_K$ (`continuousOn_revRadialGaussMap`), positive homothety invariance (`revRadialGaussMap_smul_pos`), and the $\mathbb{R}^2$ boundary normal basepoint counterexample (`exists_nonsingular_revRadialGaussMap_notMem_omegaCone`).
- [`Papers/arxiv_2503_10449/PseudoConjugate.lean`](Papers/arxiv_2503_10449/PseudoConjugate.lean): Section 2 — support–radial reciprocities `(1)`–`(2)`, convexification $\langle f \rangle$ `(3)`–`(5)` (`convexify`, `isCPseudoCone_convexify`, `pseudoRadialFun_convexify_le`, `convexify_pseudoRadialFun`, `absPseudoSupportFun_convexify`), pseudo-conjugate involution $f^*$ `(6)`–`(8)` (`pseudoConjugate`, `pseudoConjugate_pseudoConjugate_le`, `pseudoConjugate_pseudoConjugate_eq_iff`, `pseudoConjugate_three`), pseudo-subdifferentials `(9)`–`(10)` (`pseudoSubdiff`, `revPseudoSubdiff`), and Lemma 1 (`mul_pseudoConjugate_ge_inv_abs_inner`, `mul_pseudoConjugate_eq_inv_abs_inner_iff`).
- [`Papers/arxiv_2503_10449/KantorovichDuality.lean`](Papers/arxiv_2503_10449/KantorovichDuality.lean): Section 3 (Equation `(11)` and Theorem 2) — logarithmic transport cost $c(u, v) = -\log |\langle u, v \rangle| \ge 0$ (`logInnerCost`, `ennLogInnerCost`), continuous single-variable upper envelopes (`dualEnvelope`, `primalEnvelope`), primal supremum $S(\mu, \nu)$ (`primalSup`), dual infimum $I(\mu, \nu)$ (`dualInf`), Theorem 2 (`primalSup_eq_dualInf`, `exists_isCoupling_couplingCost_eq_primalSup`, `exists_isDualAdmissible_eq_dualInf`, `kantorovich_duality_max_min`), compact-support admissibility (`exists_integrable_upper_bound_of_compact_support`), and a joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`nonvacuity_kantorovich_duality_finTwo`).
- [`Papers/arxiv_2503_10449/GaussImageTransport.lean`](Papers/arxiv_2503_10449/GaussImageTransport.lean): Section 3 (Equation `(12)`) and Theorem 1 — compact-support transport (`exists_pseudoCone_map_revRadialGaussMap_of_compact_support`), closed-ball pseudo-cone convergence (`TendstoPseudoConeBall`, `tendstoPseudoConeBall_iff_tendstoPseudoCone`), pointwise a.e. convergence `(12)` (`tendsto_revRadialGaussMap_of_tendstoPseudoCone`), Theorem 1 (`gauss_image_transport_pseudoCone`), and a joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`nonvacuity_gauss_image_transport_finTwo`).
- [Formalization Notes](#formalization-notes): formalization notes on two minor statement discrepancies in the source preprint.

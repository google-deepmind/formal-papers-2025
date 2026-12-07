# Formalization of `arXiv:2510.08370`: *Outer length billiards on a large scale*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of all formal definitions, theorems, lemmas,
corollaries, and examples in Peter Albers, Lael Edwards-Costa, and Serge Tabachnikov,
*Outer length billiards on a large scale* (`arXiv:2510.08370`, compiled file `Fourth_v3.tex`),
built on canonical convex-geometric and dynamical carriers from `Mathlib` and `PaperLib` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Outer length billiards on a large scale*
- **Author(s)**: Peter Albers, Lael Edwards-Costa, Serge Tabachnikov
- **Copyright**: Copyright © 2025 Peter Albers, Lael Edwards-Costa, Serge Tabachnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.08370 (`arXiv:2510.08370v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2510_08370.lean`](Papers/arxiv_2510_08370/): Root export module importing all formalization components.
- [`Defs.lean`](Papers/arxiv_2510_08370/Defs.lean): Smooth strictly convex planar ovals (`SupportOval`) parameterized by their
  $2\pi$-periodic $C^2$ support function on `PaperLib.Geometry.Convex.PlanarSupport`, width functions
  (`normalWidth`, `stripWidth`), exterior tangency points and angles, auxiliary circle radius and
  center, the outer length billiard map $F$, circles, ellipses, and segment billiards.
- [`TangentGeometry.lean`](Papers/arxiv_2510_08370/TangentGeometry.lean): Sturm comparison for the support gap function,
  existence and uniqueness of the negative/positive/outgoing exterior tangency angles, ray
  parameterization of $F$, and tangency of the auxiliary circle to the incoming, base, and outgoing
  tangent lines.
- [`GeneratingFunction.lean`](Papers/arxiv_2510_08370/GeneratingFunction.lean): Generating function
  $H(x, x') = |xA| + |Ax'|$ (Section 2), variational critical-point characterization
  (equation `eq:gen`, `deriv_generatingFun_critical_iff`, `deriv_arcGeneratingFun_critical_iff`,
  and circle-tangency characterization `deriv_generatingFun_critical_iff_circle`), normal-angle
  and arc-length parameterizations (`arcLen`, `arcLenInv`, `arcGeneratingFun`), partial
  derivatives and strict monotone twist $\partial^2 H / \partial\alpha\partial\alpha' < 0$
  (Lemma `lm:twist`, equation `eq:twist`).
- [`InvariantAreaForm.lean`](Papers/arxiv_2510_08370/InvariantAreaForm.lean): Jacobian determinant of the normal-angle
  parameterization (`planarDet_tangentIntersect_derivs`), invariant area form proportionality
  $\omega_A = \cot(\varphi/2)(|Ax|^{-1} + |Ax'|^{-1})\,\omega_0$ (Lemma `lm:form`),
  and large-scale radial asymptotic $\lim_{r\to\infty} C_{(r,\psi)} = 4 / w_\gamma(\psi)$
  (Lemma `lm:fforminfty`).
- [`Ellipses.lean`](Papers/arxiv_2510_08370/Ellipses.lean): Integrability of outer length billiards on ellipses — invariance of
  confocal ellipses (Theorem `thm:int`), polar-dual ellipse locus and polar-line tangency
  characterization of auxiliary circle centers (Example `ex:ellipses`,
  `mem_polarDualConfocalEllipseSet_iff_polarLine_tangent`, `polarLine_auxCircleCenter_eq_tangentLine`),
  $\lambda \to \infty$ limit of the confocal invariant measure density,
  and polar dual radial functions of ovals and their Minkowski central symmetrizations
  (Lemma `lm:par`, Corollary `cor:dsymm`).
- [`OvalEstimates.lean`](Papers/arxiv_2510_08370/OvalEstimates.lean): Asymptotic Hamiltonian vector field
  $X_\gamma(x) = -2 w_\gamma(\alpha) e'(\alpha)$, origin-shift stability (Lemma `lm:orig`),
  exterior opening angle bound $\angle AXB \le 4D/|X|$ (Lemma `lm:ang1`), counterexample and
  tangential-projection repair for strip width (Lemma `lm:width`), and obtuse-angle curvature
  estimates (Lemma `lm:ang2`).
- [`FocalApproximation.lean`](Papers/arxiv_2510_08370/FocalApproximation.lean): Tangential distance stability
  $||xq| - |yq|| \le \frac{3}{2} D$ (Lemma `lm:est1`), two-step displacement bound $|xz| \le 5D$
  (Lemma `lm:est2`), $O(1/|F(x)|)$ merging of focal points $(a, b)$ and $(c, d)$ (Lemma `lm:pts`),
  and approximation of $F^2(x)$ by the second iterate of the focal segment billiard
  (Lemma `lm:zw`).
- [`PonceletFlow.lean`](Papers/arxiv_2510_08370/PonceletFlow.lean): Hausdorff distance bound $d_H(E_t, C_t) \le e^{-t}/2$
  between confocal ellipses and circles (Lemma `lm:Hau`), two-step circle Poncelet angular and
  signed-determinant asymptotics (`angle_circlePonceletTwoStep_est`,
  `planarDet_circlePonceletTwoStep_est`, Lemma `lm:Ponc`; Corollary `cor:tan`), and homogeneous
  circle flow approximation (Lemma `lm:lastest`, Corollary `cor:est`).
- [`AsymptoticFlow.lean`](Papers/arxiv_2510_08370/AsymptoticFlow.lean): Forward flow $\Phi_t$ of the $0$-homogeneous
  asymptotic vector field $X_\gamma$, time-$1$ Euler bound $\|\Phi_1(x) - x - X_\gamma(x)\| \le C_X / \|x\|$,
  and exact algebraic step identities for segment outer length billiards.
- [`MainTheorems.lean`](Papers/arxiv_2510_08370/MainTheorems.lean): Large-scale approximation $\|F^2(x) - \Phi_1(x)\| \le C / \|x\|$
  (Theorem `thm:main1`), uniform lower bound and continuity of $X_\gamma$ on balls
  (Lemma `lm:2pts`), and non-existence of $k$-periodic orbits outside a ball of radius $\rho(k, \gamma)$
  (Theorem `thm:main2`).
- [`InvariantCurves.lean`](Papers/arxiv_2510_08370/InvariantCurves.lean): Polar coordinates at infinity $(\alpha, \rho)$ with
  $\rho = 1/r$ (Lemma `lm:app1`), ODE and direct cylinder-map counterexamples, and the
  exactness-repaired Lazutkin normal form coordinate change on the cylinder
  $S^1 \times \mathbb{R}_+$ (Lemma `lm:change`).
- [Formalization Notes](#formalization-notes): Verified mathematical discrepancies in `Fourth_v3.tex` with Lean 4
  counterexamples and sharp repairs.

## Verification Scope

All formal definitions, constructions, and all 24 numbered theorems, lemmas, and corollaries
(together with the Section 1 segment billiard and `ex:ellipses`) in `arXiv:2510.08370`
(`Fourth_v3.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with verified repairs and Lean 4 counterexamples in [Formalization Notes](#formalization-notes) for
Lemmas `lm:width` and `lm:change`.

The following unproved prose applications and external citations in `Fourth_v3.tex` lie outside the
formalized theorem suite:

- **Subsection 4.2 invariant-curve conclusion (`Fourth_v3.tex`, lines 1042–1045)**: after proving
  Lemma `lm:app1` and the exactness-repaired normal form (`lm:change`), the authors conclude the
  existence of invariant curves arbitrarily far from the billiard table by appealing in prose to
  Moser's small twist theorem (cited to Moser and Lazutkin); Moser's small twist theorem itself is
  not formalized here.
- **Section 3 Remark (4) invariant measure (`Fourth_v3.tex`, lines 364–393)**:
  [`tendsto_confocalInvariantDensity_atTop`](Papers/arxiv_2510_08370/Ellipses.lean) formalizes the algebraic density
  $1 / G(x, y)$ and proves its rescaled $\lambda \to \infty$ limit $2 / w_{E_1}(\alpha)$, while
  $F$-invariance of the measure $ds / G(x, y)$ on finite confocal ellipses is cited by the authors
  from Avksentiev (Theorem 1.5) and is not proved here.
- **Informal asymptotic and omitted remarks**: the Section 2 boundary-limit remark
  (`Fourth_v3.tex`, lines 313–320, whose proof is omitted by the authors) and Section 5's informal
  asymptotic discussion of auxiliary circle center drift speeds (`Fourth_v3.tex`, lines 1115–1155,
  explicitly described by the authors as an informal explanation) are not separately formalized,
  while all formal Section 5 statements (`lm:par`, `cor:dsymm`, and `ex:ellipses`) are proved in
  [`Ellipses.lean`](Papers/arxiv_2510_08370/Ellipses.lean).

## Formalization Notes

The following discrepancies were identified while formalizing Peter Albers, Lael Edwards-Costa, and
Serge Tabachnikov, *Outer length billiards on a large scale* (`arXiv:2510.08370`, compiled file
`Fourth_v3.tex`). Each entry records the exact source location, a verified counterexample in Lean 4,
and the sharp repaired theorem formalized in `Papers/arxiv_2510_08370/`.

1. **Lemma `lm:width` (`Fourth_v3.tex`, lines 521–526) — Chord Length vs. Tangential Projection**:
   - *Source statement*: For an oval $\gamma$ with width $w(\alpha)$ and tangency points $A = x(X)$
     and $B = x'(X)$ from $X = r(\cos\alpha, \sin\alpha)$, the paper states
     $$|w(\alpha) - |AB|| \le \frac{C_2}{|x|}.$$
   - *Counterexample*: When $\gamma$ is not a curve of constant width, the tangency points
     $\gamma(\alpha \mp \pi/2)$ on the two support lines parallel to $(\cos\alpha, \sin\alpha)$ do
     not lie on a common perpendicular to those lines, so as $r = |X| \to \infty$ the chord length
     $|AB|$ converges to $\|\gamma(\alpha + \pi/2) - \gamma(\alpha - \pi/2)\|$ rather than the strip
     width $w(\alpha)$. For the $2 \times 1$ ellipse
     $\gamma : x^2/4 + y^2 = 1$ (`SupportOval.ellipse 2 1`) in direction $\alpha = \pi/4$,
     $w(\pi/4) = \sqrt{10} \approx 3.162$, whereas
     $\|\gamma(3\pi/4) - \gamma(-\pi/4)\| = \sqrt{68/5} \approx 3.688$, leaving
     $|w(\pi/4) - |AB|| > 1/2$ for all sufficiently large $r$. Formalized in
     `Papers.arxiv_2510_08370.SupportOval.not_exists_const_stripWidth_sub_dist_tangentPt_le`
     (`Papers/arxiv_2510_08370/OvalEstimates.lean`).
   - *Sharp repair*: Replacing the Euclidean chord length $|AB|$ by the distance between the two
     parallel support lines through $A$ and $B$, namely the tangential projection
     $|\langle B - A, e'(\alpha)\rangle|$ where $e'(\alpha) = (-\sin\alpha, \cos\alpha)$, yields
     $$\left|w(\alpha) - |\langle B - A, e'(\alpha)\rangle|\right| \le \frac{C_2}{r}$$
     with $C_2 = 8\,\mathrm{diam}(\gamma)^2$ for all $r > \mathrm{diam}(\gamma)$. Formalized in
     `Papers.arxiv_2510_08370.SupportOval.exists_const_stripWidth_sub_tangency_proj_le`
     (`Papers/arxiv_2510_08370/OvalEstimates.lean`).

2. **Lemma `lm:change` (`Fourth_v3.tex`, lines 1006–1019) — Periodicity Obstruction on the Cylinder**:
   - *Source statement*: For a smooth map $(u, v) \mapsto (u + f(u)v + O(v^2),\, v + g(u)v^2 + O(v^3))$
     of the cylinder $S^1 \times \mathbb{R}_+$ with $f(u) \neq 0$, the lemma asserts the unconditional
     existence of a smooth change of coordinates $x = a(u) + O(v)$, $y = b(u)v + O(v^2)$ on the
     cylinder bringing the map to $x' = x + y + O(y^2)$, $y' = y + O(y^3)$.
   - *Counterexample*: Solving the leading-order conjugacy equation $b(u)g(u) + b'(u)f(u) = 0$ gives
     $b(u) = b(0)\exp(-\int_0^u g(s)/f(s)\,ds)$, which is $2\pi$-periodic on $S^1$ if and only if
     $\int_0^{2\pi} (g(u)/f(u))\,du = 0$. For the smooth $2\pi$-periodic cylinder map
     $(u, v) \mapsto (u + v, v + v^2)$ ($f(u) = 1$, $g(u) = 1$), any $2\pi$-periodic $C^1$ solution
     satisfies $b(0)(e^{-2\pi} - 1) = 0$, forcing $b \equiv 0$ and degenerating the coordinate
     change; passing to the $v \to 0^+$ limit directly rules out any nondegenerate smooth
     $2\pi$-periodic vertical coordinate $y(u, v) = b(u) v + d(u) v^2 + O(v^3)$ satisfying
     $y' = y + O(y^3)$ on the cylinder. Formalized in
     `Papers.arxiv_2510_08370.not_exists_periodic_normalForm_of_nonzero_integral` and
     `Papers.arxiv_2510_08370.not_exists_cylinder_normalForm_of_nonzero_integral`
     (`Papers/arxiv_2510_08370/InvariantCurves.lean`).
   - *Sharp repair*: Assuming the vanishing mean obstruction $\int_0^{2\pi} (g(u)/f(u))\,du = 0$
     (which holds automatically for area-preserving maps and in particular for the outer length
     billiard map in Lemma `lm:app1`, where $g \equiv 0$), normalizing
     $b(u) = (2\pi / |c_0|)\exp(-\int_0^u (g(s)/f(s))\,ds) > 0$ with
     $c_0 = \int_0^{2\pi} f(s)^{-1}\exp(-\int_0^s (g(t)/f(t))\,dt)\,ds \neq 0$ and
     $a(u) = \int_0^u (b(s)/f(s))\,ds$ yields a $2\pi$-periodic $b > 0$ and a circle
     diffeomorphism satisfying $|a(2\pi) - a(0)| = 2\pi$ and
     $a(u + 2\pi) - a(u) = a(2\pi) - a(0) = \pm 2\pi$ (matching the sign of $f$) that
     conjugates the map to $x' = x + y + O(y^2)$, $y' = y + O(y^3)$. Formalized in
     `Papers.arxiv_2510_08370.exists_cylinder_lazutkin_normalForm`
     (`Papers/arxiv_2510_08370/InvariantCurves.lean`).

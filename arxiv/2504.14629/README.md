# New Geodesic Lines in the Gromov–Hausdorff Class Lying in the Cloud of the Real Line (`arXiv:2504.14629`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Non-Isometry of the Spaces Proposed in Example 1

- **Source location**: `main.tex` (`arXiv:2504.14629`, submitted `2025-04-20`), Section 3 (`Main results`), Example 1 (lines 447–451).
- **Description**: Example 1 aims to illustrate that the assumption $A \subset \mathbb{R}$ in Theorem 4 cannot be relaxed to an arbitrary metric space $A \in [\mathbb{R}]$: specifically, it seeks spaces $A, B \in [\mathbb{R}]$ and $X, Y \in [\Delta_1]$ such that $P = A \times_{\ell^1} X$ and $Q = B \times_{\ell^1} Y$ are isometric ($d_{\mathrm{GH}}(P, Q) = 0$) while $|\operatorname{diam}(X) - \operatorname{diam}(Y)| / 2 > 0$.

  For a fixed $c > 0$, lines 450–451 propose
  $$P = (\mathbb{R} + c) \times_{\ell^1} [0, 1], \qquad Q = \mathbb{R} \times_{\ell^1} ([0, 1] + c),$$
  where $M + c$ denotes a metric space $(M, d_M)$ with all distances between distinct points increased by $c$, and state that *"The spaces $P$ and $Q$ are isometric via the identity mapping, although the difference in the diameters of their bounded factors is equal to $c$."*

  Under the paper's definitions:
  1. For any two points $(r_1, x_1), (r_2, x_2) \in \mathbb{R} \times [0, 1]$, the distance in $P$ is
     $$d_P\bigl((r_1, x_1), (r_2, x_2)\bigr) = \bigl(|r_1 - r_2| + c \cdot \mathbf{1}_{r_1 \ne r_2}\bigr) + |x_1 - x_2|,$$
     whereas the distance in $Q$ is
     $$d_Q\bigl((r_1, x_1), (r_2, x_2)\bigr) = |r_1 - r_2| + \bigl(|x_1 - x_2| + c \cdot \mathbf{1}_{x_1 \ne x_2}\bigr).$$
     Whenever $(r_1 = r_2 \text{ and } x_1 \ne x_2)$ or $(r_1 \ne r_2 \text{ and } x_1 = x_2)$, these two distances differ by $c > 0$. Thus the identity map is not an isometry, and in fact no isometry $P \simeq_i Q$ exists at all (for instance, every distance in $P$ belongs to $[0, 1] \cup [c, \infty)$, whereas $Q$ realizes every distance in $[0, \infty)$ along $\mathbb{R} \times \{0\}$, and for $0 < c \le 1$ the fiber $[0, 1]$ is bounded while $\mathbb{R}$ is unbounded).
  2. Moreover, $d_{\mathrm{GH}}(P, Q) = c/2 > 0$ rather than $0$, so the pair $(P, Q)$ satisfies $d_{\mathrm{GH}}(P, Q) \ge |\operatorname{diam}(X) - \operatorname{diam}(Y)| / 2 = c/2$ with equality rather than violating it.
- **Formalized counterexample**: In [`Papers/arxiv_2504_14629/ProductGeodesics.lean`](Papers/arxiv_2504_14629/ProductGeodesics.lean):
  - `MetricShift M c` formalizes the shifted metric space $M + c$ (`d(x, y) = d_M(x, y) + c` for $x \ne y$ and `0` for $x = y$).
  - `not_isometry_id_example1` proves that the identity map $(\mathbb{R} + c) \times_{\ell^1} [0, 1] \to \mathbb{R} \times_{\ell^1} ([0, 1] + c)$ is not an isometry for any $c > 0$.
  - `isEmpty_isometryEquiv_example1` proves `IsEmpty (Metric.ProdL1 (MetricShift ℝ c) (Set.Icc (0 : ℝ) 1) ≃ᵢ Metric.ProdL1 ℝ (MetricShift (Set.Icc (0 : ℝ) 1) c))` for every $c > 0$.
  - `realizationEGHDist_example1_eq` proves $d_{\mathrm{GH}}((\mathbb{R} + c) \times_{\ell^1} [0, 1], \mathbb{R} \times_{\ell^1} ([0, 1] + c)) = c / 2$.
- **Amended statement & witness**: Taking $A = \mathbb{R} \times_{\ell^1} [0, 1] \in [\mathbb{R}]$, $X = \Delta_1 \in [\Delta_1]$, $B = \mathbb{R} \in [\mathbb{R}]$, and $Y = [0, 1] \in [\Delta_1]$ gives
  $$P = (\mathbb{R} \times_{\ell^1} [0, 1]) \times_{\ell^1} \Delta_1 \simeq_i \mathbb{R} \times_{\ell^1} [0, 1] = Q,$$
  so $d_{\mathrm{GH}}(P, Q) = 0 < 1/2 = |\operatorname{diam}(X) - \operatorname{diam}(Y)| / 2$. This is proved in `exists_repaired_example1` in [`Papers/arxiv_2504_14629/ProductGeodesics.lean`](Papers/arxiv_2504_14629/ProductGeodesics.lean).

## Source & Attribution

- **Title**: *New geodesic lines in the Gromov-Hausdorff class lying in the cloud of the real line*
- **Author(s)**: Ivan N. Mikhailov
- **Copyright**: Copyright © 2025 Ivan N. Mikhailov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14629 (`arXiv:2504.14629v1`, submitted `2025-04-20`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every formalizable definition, proposition, lemma, theorem, corollary, and example in `main.tex` (`arXiv:2504.14629`, `2025-04-20`). All theorems are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero imported megatheorems:

- **Gromov–Hausdorff realizations, correspondences, clouds, and $\ell^1$-products** (`Preliminaries.lean`): formalizes Definitions 1–10, Proposition 1, Theorem 1, Lemmas 1–2, and Theorem 2 on canonical metric-space, correspondence, $\ell^1$-product, scaled-metric, and cloud carriers.
- **Euclidean integer lattice ball asymptotics** (`LatticeBallAsymptotics.lean`): proves the Kang–Sobolev lattice-point counting formula $N(t) = \mathrm{Vol}\,B_1(0) \cdot t^n (1 + o(1))$ as $t \to \infty$ (Theorem 3) directly from Mathlib's unit-cube partition asymptotics and Lebesgue ball volume.
- **$\ell^1$-product lower bounds and geodesic lines in $[\mathbb{R}]$** (`ProductGeodesics.lean`): proves Theorem 4 (`d_GH(A' ×_ℓ¹ X, B ×_ℓ¹ Y) ≥ (diam X - diam Y) / 2`) via the $2n+1$ ladder-betweenness argument (Figures 1–2), Corollaries 1–3, the general unbounded-$A$ geodesic line $A \times_{\ell^1} (tX)$ announced in Section 1, and a formal counterexample and repair for Example 1 (`## Formalization Notes`).
- **Discontinuity of scalar multiplication on $[\mathbb{R}^n]$** (`LatticeDiscontinuity.lean`): proves Theorem 5 (`d_GH(ℤ^n, λ ℤ^n) ≥ 1/2` for all $n \ge 1$ and $\lambda > 1$) and Corollaries 4–5 (discontinuity of scalar multiplication $(A, \lambda) \mapsto \lambda A$ on $[\mathbb{R}^n]$ at every $\lambda_0 > 0$, and discontinuity and non-geodesicity of the curve $\lambda \mathbb{Z}^n$ for $\lambda \in (0, \infty)$).

All declarations live inside `namespace Papers.arxiv_2504_14629` and are re-exported by [`Papers/arxiv_2504_14629.lean`](Papers/arxiv_2504_14629/).

## Section-to-Module Mapping

| Source (`main.tex`, `arXiv:2504.14629`) | Module | Key Lean Declarations |
| --- | --- | --- |
| Sec. 2.1, Defs. 1–6 & Prop. 1 (`\ref{proposition: distGHformula}`) | [`Preliminaries.lean`](Papers/arxiv_2504_14629/Preliminaries.lean) | `openNeighborhood`, `setDist`, `hausdorffDist_eq_sInf_openNeighborhood`, `ghDistReal`, `ghDistReal_eq_sInf_realization`, `isCorrespondence_iff_surjective_fst_snd`, `two_mul_ghDistReal_eq_sInf_distortion` |
| Sec. 2.2, Thm. 1 & Def. 7 | [`Preliminaries.lean`](Papers/arxiv_2504_14629/Preliminaries.lean) | `ghDistReal_self`, `ghDistReal_eq_zero_of_isometryEquiv`, `ghDistReal_comm`, `ghDistReal_triangle`, `InSameCloud`, `inBoundedCloud_iff_boundedSpace` |
| Sec. 2.3, Defs. 8–10, Lem. 1 (`\ref{lemma: cartesianproductofcorrespondences}`), Lem. 2 (`\ref{correctprod}`) | [`Preliminaries.lean`](Papers/arxiv_2504_14629/Preliminaries.lean) | `prodCorrespondence`, `isCorrespondence_prodCorrespondence`, `edistortion_prodCorrespondence_le`, `distortion_prodCorrespondence_le`, `realizationEGHDist_prodL1_le`, `ghDistReal_prodL1_le` |
| Sec. 2.4, Thm. 2 (`\ref{theorem: geodesicinboundedspaces}`) | [`Preliminaries.lean`](Papers/arxiv_2504_14629/Preliminaries.lean) | `realizationEGHDist_scaledMetric_self`, `realizationEGHDist_separationQuotient_scaledMetric_self`, `isGeodesicSegment_boundedCloud_homothety` |
| Sec. 2.4, Thm. 3 (`\ref{theorem: integerpointsinunitball}`) | [`LatticeBallAsymptotics.lean`](Papers/arxiv_2504_14629/LatticeBallAsymptotics.lean) | `EuclidSpace`, `IntLattice`, `latticeBallCard`, `latticeBallCard_div_pow_tendsto`, `latticeBallCard_asymptotic` |
| Sec. 3, Thm. 4 (`\ref{theorem: mainproductinequality}`), unnumbered ladder lemma & Figs. 1–2 | [`ProductGeodesics.lean`](Papers/arxiv_2504_14629/ProductGeodesics.lean) | `realizationEGHDist_prodL1_ge_diam_sub_div_two`, `ghDistReal_prodL1_ge_diam_sub_div_two` |
| Sec. 3, Cor. 1(1)–(2) (`\ref{corollary: productinequalities}`) | [`ProductGeodesics.lean`](Papers/arxiv_2504_14629/ProductGeodesics.lean) | `realizationEGHDist_prodL1_ge_abs_diam_sub_div_two`, `realizationEGHDist_prodL1_real_ge_diam_div_two`, `ghDistReal_prodL1_real_ge_diam_div_two` |
| Sec. 3, Cor. 2 | [`ProductGeodesics.lean`](Papers/arxiv_2504_14629/ProductGeodesics.lean) | `realizationEGHDist_prodL1_scaledMetric_eq`, `realizationEGHDist_prodL1_separationQuotient_scaledMetric_eq` |
| Sec. 1 & Sec. 3, Cor. 3 | [`ProductGeodesics.lean`](Papers/arxiv_2504_14629/ProductGeodesics.lean) | `realL1RayCurve`, `dist_realL1RayCurve`, `isGeodesicSegment_realL1RayCurve`, `isometry_realL1RayCurve_unitSpeed`, `genL1RayCurve`, `dist_genL1RayCurve`, `isGeodesicSegment_genL1RayCurve` |
| Sec. 3, Ex. 1 (counterexample & repair) | [`ProductGeodesics.lean`](Papers/arxiv_2504_14629/ProductGeodesics.lean) | `MetricShift`, `not_isometry_id_example1`, `isEmpty_isometryEquiv_example1`, `realizationEGHDist_example1_eq`, `exists_repaired_example1` |
| Sec. 3, Thm. 5 | [`LatticeDiscontinuity.lean`](Papers/arxiv_2504_14629/LatticeDiscontinuity.lean) | `realizationEGHDist_intLattice_scaledMetric_ge_half`, `ghDistReal_intLattice_scaledMetric_ge_half` |
| Sec. 3, Cor. 4 | [`LatticeDiscontinuity.lean`](Papers/arxiv_2504_14629/LatticeDiscontinuity.lean) | `intLatticeCloud`, `cloudHomothetyRn`, `not_continuousAt_cloudHomothetyRn_one`, `not_continuousAt_cloudHomothetyRn`, `not_continuous_cloudHomothetyRn_uncurried` |
| Sec. 3, Cor. 5 | [`LatticeDiscontinuity.lean`](Papers/arxiv_2504_14629/LatticeDiscontinuity.lean) | `intLatticeRay`, `not_continuousWithinAt_intLatticeRay`, `not_continuousOn_intLatticeRay`, `not_isGeodesicSegment_intLatticeRay` |

# $d$-plane transform: unique and non-unique continuation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the definitions, counterexample constructions, and unique continuation theorems of Divyansh Agrawal and Nisha Singhal, *$d$-plane transform: unique and non-unique continuation* (`arXiv:2502.07249`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *𝑑-plane transform: Unique and non-unique continuation*
- **Author(s)**: Divyansh Agrawal, Nisha Singhal
- **Copyright**: Copyright © 2025 Divyansh Agrawal, Nisha Singhal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07249 (`arXiv:2502.07249v1`); DOI: https://doi.org/10.1090/proc/17262; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For $n \ge 2$ and $0 < d < n$, the $d$-plane transform $\mathcal{R}_d f(\xi)$ integrates a compactly supported smooth function $f \in C_c^\infty(\mathbb{R}^n)$ over an affine $d$-plane $\xi = \sigma + x''$, while the normal operator $\mathcal{N}_d = \mathcal{R}_d^* \mathcal{R}_d$ averages $\mathcal{R}_d f$ over all $d$-planes through $x \in \mathbb{R}^n$ and agrees up to a dimensional sphere-area ratio with convolution against the Riesz kernel $|x|^{-(n-d)}$.

All theorems, propositions, lemmas, and corollaries of the paper are formalized on canonical Euclidean, Grassmannian, Radon-transform, and spherical-harmonic carriers under standard Lean axioms:

- **Even-dimensional $d$-planes (non-unique continuation, Section 2.1 & Section 4.1)**:
  - For odd $n \ge 3$ and any bounded set $U \subset \mathbb{R}^n$, there exists a nontrivial radial $f \in C_c^\infty(\mathbb{R}^n)$ with $f|_U = 0$ and $\mathcal{R} f(\xi) = 0$ for every hyperplane $\xi$ intersecting $U$.
  - For even $0 < d < n$ and any bounded set $U \subset \mathbb{R}^n$, lifting the $(d+1)$-dimensional radial counterexample to $\mathbb{R}^n$ yields a nontrivial $f \in C_c^\infty(\mathbb{R}^n)$ with $f|_U = 0$ and $\mathcal{R}_d f(\xi) = 0$ for every $d$-plane $\xi$ intersecting $U$, and hence $\mathcal{N}_d f|_U = 0$.
  - A second direct proof for $\mathcal{N}_d$ uses polyharmonic Riesz-potential inversion $\mathcal{N}_d((-\Delta)^k u) = c_{n,d} u$ ($d = 2k$) applied to a smooth bump function supported away from $U$.
  - Boundedness of $U$ is essential: if $U$ intersects every affine $d$-plane (for example, an open neighborhood of the coordinate hyperplanes), then $\mathcal{R}_d f = 0$ on planes meeting $U$ implies $f = 0$.
- **Odd-dimensional $d$-planes (unique continuation, Section 2.2 & Section 4.2)**:
  - For odd $0 < d < n$, any open set $U \subseteq \mathbb{R}^n$, and $x_0 \in U$, if $f \in C_c^\infty(\mathbb{R}^n)$ vanishes on $U$ and $\mathcal{N}_d f$ vanishes to infinite order at $x_0$, then $f = 0$ (proved via differential-operator representations of polynomials on the Riesz kernel and Kelvin inversion).
  - Consequently, weak unique continuation holds for $\mathcal{N}_d$ and $\mathcal{R}_d$ in odd dimensions $0 < d < n$, and for the hyperplane Radon transform $\mathcal{R}$ in even dimensions $n \ge 2$ ($d = n - 1$).
  - An independent proof for the even-dimensional hyperplane Radon transform ($n \ge 2$ even) expands $f$ and $\mathcal{R} f$ into spherical harmonics, applies Natterer's slice formula and the Rodrigues identity for Gegenbauer/Chebyshev polynomials, integrates by parts $l$ times, and invokes the radial integral density lemma on $(a, b)$.

## Paper-to-Lean Module Mapping

- **`Papers.arxiv_2502_07249`** ([`Papers/arxiv_2502_07249.lean`](Papers/arxiv_2502_07249/)): Umbrella module re-exporting all five paper modules.
- **`Papers.arxiv_2502_07249.RieszDerivatives`** ([`RieszDerivatives.lean`](Papers/arxiv_2502_07249/RieszDerivatives.lean)): Multi-index partial derivatives (`multiPartialDeriv`), infinite-order vanishing (`VanishesToInfiniteOrderAt`), constant-coefficient differential operators (`applyMultiPDO`), and Lemma 4.1 / Corollary 4.2 (`exists_multiPDO_rieszKernel_monomial`, `exists_multiPDO_rieszKernel_mvPolynomial`).
- **`Papers.arxiv_2502_07249.EvenDimensionRadon`** ([`EvenDimensionRadon.lean`](Papers/arxiv_2502_07249/EvenDimensionRadon.lean)): Odd-dimensional radial Radon inversion and counterexamples (`radonTransform_radialLift_eq`, `exists_radonTransform_counterexample_of_odd_dim`, Theorem 2.3), even-dimensional $d$-plane counterexamples (`exists_dPlaneTransform_counterexample_of_even`, Theorem 2.1), and normal-operator counterexamples (`exists_dPlaneNormal_counterexample_of_even`, Corollary 2.2).
- **`Papers.arxiv_2502_07249.EvenDimensionLaplacian`** ([`EvenDimensionLaplacian.lean`](Papers/arxiv_2502_07249/EvenDimensionLaplacian.lean)): Polyharmonic Riesz-potential inversion (`dPlaneNormal_negLaplacian_iterate_eq`), direct Laplacian proof of Corollary 2.2 (`exists_dPlaneNormal_counterexample_of_even_via_laplacian`), and global uniqueness when $U$ meets every $d$-plane (`coordinateHyperplanesNbhd_meets_all_dPlanes`, `eq_zero_of_dPlaneTransform_eq_zero_of_forall_meets`, Remark 2.4).
- **`Papers.arxiv_2502_07249.OddDimension`** ([`OddDimension.lean`](Papers/arxiv_2502_07249/OddDimension.lean)): Weak and strong unique continuation predicates (`HasWeakUCPDPlane`, `HasStrongUCPDPlane`, `HasWeakUCPNormal`, `HasStrongUCPNormal`, Section 3.2), strong UCP for $\mathcal{N}_d$ (`eq_zero_of_dPlaneNormal_vanishesToInfiniteOrderAt`, Theorem 2.5), weak UCP corollaries for $\mathcal{N}_d$ and $\mathcal{R}_d$, and Theorem 2.7 via $d = n - 1$ (`eq_zero_of_radonTransform_eqOn_open_of_even_via_dPlaneNormal`).
- **`Papers.arxiv_2502_07249.RadonUCP`** ([`RadonUCP.lean`](Papers/arxiv_2502_07249/RadonUCP.lean)): Radial integral density lemma on $(a, b)$ (`eqOn_Ioo_zero_of_integral_one_sub_div_sq_rpow_eq_zero`, `eq_zero_of_integral_one_sub_div_sq_rpow_eq_zero`, Lemma 4.3), independent spherical-harmonic proof of Theorem 2.7 (`eq_zero_of_radonTransform_eqOn_open_of_even_via_sphericalHarmonics`), and intended-domain non-vacuity checks (`intended_domain_nonvacuity_and_nontrivial_slice`).

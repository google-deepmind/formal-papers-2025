# The Cowen–Douglas Class and de Branges–Rovnyak Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emmanuel Fricain and Jaydeb Sarkar, *"The Cowen-Douglas class and de Branges-Rovnyak spaces"* (`arXiv:2504.04068v1`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *The Cowen-Douglas class and de Branges-Rovnyak spaces*
- **Author(s)**: Emmanuel Fricain, Jaydeb Sarkar
- **Copyright**: Copyright © 2025 Emmanuel Fricain, Jaydeb Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04068 (`arXiv:2504.04068v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, and concrete examples in `arXiv:2504.04068v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Cowen–Douglas membership dichotomy (`Papers.arxiv_2504_04068.CowenDouglasClass`)**:
  - Reproducing kernels $k_\omega^b(z) = (1 - \overline{b(\omega)}b(z))/(1 - \bar{\omega}z)$, difference-quotient operators $Q_\omega$, and the rank-one adjoint perturbation formula $X_b^* = S_b - b \otimes S^* b$ in the non-extreme case.
  - **Lemma 2.1 (`lem_Sb_fredholm`)**: For non-extreme $b \in H^\infty_1$ and $\omega \in \mathbb{D}$, $S_b - \omega I$ is Fredholm on $\mathcal{H}(b)$ with $\ker(S_b - \omega I) = \{0\}$, $\mathrm{ran}(S_b - \omega I) = (\mathbb{C}k_\omega^b)^\perp$, $\ker(S_b^* - \overline{\omega}I) = \mathbb{C}k_\omega^b$, and $\mathrm{Ind}(S_b - \omega I) = -1$.
  - **Theorem 1.1 (`thm_cd_class`)**: For $b \in H^\infty_1$, if $b$ is an extreme point of $H^\infty_1$, then $X_b \notin B_n(\Omega)$ for every $n \in \mathbb{N}$ and nonempty open $\Omega \subseteq \mathbb{C}$; if $b$ is non-extreme, then $X_b \in B_1(\mathbb{D})$.
  - **Theorem 2.3 (`thm_sb_star_cd`)**: For every non-extreme $b \in H^\infty_1$, $S_b^* \in B_1(\mathbb{D})$.
- **Curvature invariants & Carathéodory angular derivatives (`Papers.arxiv_2504_04068.CurvatureInvariants`)**:
  - **Theorem 3.1 (`thm_cowen_douglas`)**: Rank-one Cowen–Douglas unitary classification on connected open planar domains via equality of curvatures.
  - **Lemma 3.2 (`lem_calcul_one_add`, `lem_calcul_one_sub`)**: Mixed Wirtinger logarithmic Laplacian identities for $\log(1 + |\varphi(\omega)|^2)$ and $\log(1 - |\varphi(\omega)|^2)$.
  - **Theorem 3.3 (`thm_xb_unitary_equivalence`)**: For non-extreme $b_1, b_2 \in H^\infty_1$ with Pythagorean pairs $(a_1, b_1)$ and $(a_2, b_2)$ and $\Phi_j = b_j / a_j$, $X_{b_1} \cong X_{b_2}$ if and only if $|\Phi_1'(\omega)| / (1 + |\Phi_1(\omega)|^2) = |\Phi_2'(\omega)| / (1 + |\Phi_2(\omega)|^2)$ for all $\omega \in \mathbb{D}$.
  - **Theorem 3.4 (`thm_sb_unitary_equivalent`)**: For non-extreme $b_1, b_2 \in H^\infty_1$, $S_{b_1} \cong S_{b_2}$ if and only if $|b_1'(\omega)| / (1 - |b_1(\omega)|^2) = |b_2'(\omega)| / (1 - |b_2(\omega)|^2)$ for all $\omega \in \mathbb{D}$.
  - **Theorem 4.1 (`thm_cor_adc`)**: For rational non-inner $b_1, b_2 \in H^\infty_1$, $S_{b_1} \cong S_{b_2}$ implies that $b_1$ and $b_2$ have the same Carathéodory angular derivative points on $\mathbb{T}$.
- **Concrete affine-symbol example (`Papers.arxiv_2504_04068.AffineSymbolExample`)**:
  - **Section 5**: For $b_1(z) = (1 + z)/2$ and $b_2(z) = (1 - z)/2$, verifies that both are rational, non-inner, and non-extreme in $H^\infty_1$, $(b_2, b_1)$ and $(b_1, b_2)$ are Pythagorean pairs, $|\Phi_j'(z)|/(1 + |\Phi_j(z)|^2) = 1/(1 + |z|^2)$, $X_{b_1} \cong X_{b_2}$, $\mathcal{H}(b_1) \neq \mathcal{H}(b_2)$ as subspaces of $H^2$ (and $(1 - z)/(1 + z) \notin H^\infty(\mathbb{D})$), $b_1$ has an angular derivative only at $1$ while $b_2$ has one only at $-1$, and $S_{b_1} \not\cong S_{b_2}$.

## Module Mapping

| Source Section | Lean Module |
|:--- |:--- |
| Top-level export | `Papers/arxiv_2504_04068.lean` |
| Sections 1–2 | `Papers/arxiv_2504_04068/CowenDouglasClass.lean` |
| Sections 3–4 | `Papers/arxiv_2504_04068/CurvatureInvariants.lean` |
| Section 5 | `Papers/arxiv_2504_04068/AffineSymbolExample.lean` |

# On Kernels and Covariance Structures in Hilbert Space Gaussian Processes (`arXiv:2511.00142v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Saeed Hashemi Sababe**, *"On Kernels and Covariance Structures in Hilbert Space Gaussian Processes"*, `arXiv:2511.00142v1` (`math.ST`, 2025).

## Formalization Notes

The notes below record five statement discrepancies encountered while formalizing Saeed Hashemi Sababe, *"On Kernels and Covariance Structures in Hilbert Space Gaussian Processes"*, `arXiv:2511.00142v1` (`Hashemi-PAFA-R1.tex`), together with the corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2511_00142`.

---

### 1. Complex Conjugation in the Orthonormal Basis Kernel Expansion (Section 2, Theorem 2.3)

- **Source location (`arXiv:2511.00142v1`)**: `Hashemi-PAFA-R1.tex`, Section 2, Definition 2.2 and Theorem 2.3 (lines 81–97, eqs. at lines 84 and 95).
- **Note**: Definition 2.2 specifies a complex-valued positive definite kernel $K : S \times S \to \mathbb{C}$, while Theorem 2.3 writes the orthonormal basis expansion without conjugation on the second factor:
  $$K(x, y) = \sum_i \phi_i(x) \phi_i(y).$$
  Over $\mathbb{R}$ this unconjugated expansion holds verbatim, whereas over $\mathbb{C}$ a unit-norm phase rotation $\phi_i \mapsto i \phi_i$ preserves orthonormality while negating $\phi_i(x)\phi_i(y)$.
- **Counterexample in Lean**: `Papers.arxiv_2511_00142.exists_complex_scalarRKHS_hilbertBasis_unconjugated_ne` (`Preliminaries.lean`) constructs the scalar RKHS of the constant positive definite kernel $K \equiv 1$ on $S = \mathrm{Unit}$ over $\mathbb{C}$ and the orthonormal basis $b_0 = i K(\cdot, ())$, for which $\sum_j b_j(()) b_j(()) = -1 \neq 1 = K((), ())$.
- **Amended statement in Lean**: `Papers.arxiv_2511_00142.hasSum_hilbertBasis_rkhs_kernel` and `Papers.arxiv_2511_00142.scalarRKHS_eq_tsum_hilbertBasis` (`Preliminaries.lean`) prove $K(x, y) = \sum_i \phi_i(x)\overline{\phi_i(y)}$ over any `RCLike` scalar field $\mathbb{k}$, and `Papers.arxiv_2511_00142.scalarRKHS_eq_tsum_hilbertBasis_real` proves the unconjugated identity over $\mathbb{R}$.

---

### 2. Asymmetric Product Pairing in Theorem 3.2

- **Source location (`arXiv:2511.00142v1`)**: `Hashemi-PAFA-R1.tex`, Section 3, Theorem 3.2 (lines 195–241).
- **Note**: For $K : S \times S \to B(H_1, H_2)$, line 197 writes $\sum_{i,j=1}^n \langle a_i, K(s_i, s_j) a_j \rangle_{H_2} \ge 0$ with $a_i \in H_1$ paired against $K(s_i, s_j) a_j \in H_2$, and line 202 defines $\tilde{K}((s, a, b), (t, c, d)) = \langle b, K(s, t) a \rangle_{H_2}$ on $X = S \times H_1 \times H_2$. Even when $H_1 = H_2 = H$, $\tilde{K}((s, a, b), (s, a, b)) = \langle b, K(s, s) a \rangle_H$ takes negative real values (for instance at $b = -K(s, s) a$), so $\tilde{K}$ is not positive semidefinite and $\|V_s(a, b)\|_{H_{\tilde{K}}}^2 = \langle b, K(s, s) a \rangle_{H_2}$ (line 219) cannot hold on any seminormed space.
- **Counterexamples in Lean**: On $S = \mathrm{Unit}$ and $H_1 = H_2 = \mathbb{C}$ with the positive definite identity kernel $K \equiv I_{\mathbb{C}}$ (`isOperatorPDKernel_const_id`), `Papers.arxiv_2511_00142.not_posSemidef_literalProductScalarKernel_id`, `Papers.arxiv_2511_00142.not_posSemidef_crossProductScalarKernel_id`, and `Papers.arxiv_2511_00142.not_exists_norm_sq_eq_literal_product_inner` (`ContinuityCovariance.lean`) refute positive semidefiniteness of $\tilde{K}$ and existence of any norm-squared realization at $(a, b) = (1, -1)$.
- **Amended statements in Lean**: Following the motivating passage at lines 189–192 (operators acting on the Hilbert product $H_1 \times H_2$, modeled on `WithLp 2 (H₁ × H₂)`), `ContinuityCovariance.lean` proves both:
  1. `norm_product_dilationOp_sq` and `adjoint_product_dilationOp_inducedSection` for an arbitrary positive semidefinite operator kernel $K : S \times S \to B(H_1 \oplus_2 H_2)$; and
  2. `posSemidef_directSumOpKernel`, `norm_dilationOp_directSumOpKernel_sq`, and `adjoint_dilationOp_directSumOpKernel_inducedSection` for the block direct-sum kernel $K_1(s, t) \oplus I_{H_2}$, which recovers line 224's adjoint formula $V_s^* \tilde{K}(\cdot, (t, c, d)) = (K_1(s, t) c, d)$ verbatim.

---

### 3. Cross-Space Norm Inequality in Corollary 3.5 and Example 3.6

- **Source location (`arXiv:2511.00142v1`)**: `Hashemi-PAFA-R1.tex`, Section 3, Corollary 3.5 (lines 409–422, line 412) and Example 3.6 (lines 467–470, line 469).
- **Note**: For $f \in H_{\tilde{K}}$ and $\Sigma_s = V_s V_s^*$ on $H_{\tilde{K}}$, line 412 writes $\|f\|_{H_{\tilde{K}}}^2 \le \|\Sigma_s\| \cdot \|f\|_H^2$, applying $\|\cdot\|_H$ to $f \in H_{\tilde{K}}$ (and line 421 applies $V_s : H \to H_{\tilde{K}}$ to $f$). Moreover, even if $\|f\|_H^2$ is read via line 419 ($\langle f, \Sigma_s f \rangle_{H_{\tilde{K}}} = \|V_s^* f\|_H^2$) as $\|V_s^* f\|_H^2$, a nonzero element $f \in (\mathrm{ran}\, V_s)^\perp = \ker(V_s^*)$ has $\|f\|_{H_{\tilde{K}}}^2 > 0$ while $\|V_s^* f\|_H^2 = 0$.
- **Counterexample in Lean**: For the normalized Kronecker identity kernel $K(s, t) = \delta_{s, t} I_{\mathbb{C}}$ on $S = \mathrm{Fin}\, 2$ and $H = \mathbb{C}$ (`isOperatorPDKernel_kroneckerIdKernel`, `kroneckerIdKernel_diag`), `Papers.arxiv_2511_00142.exists_norm_sq_gt_opNorm_rkhsCovarianceOp_mul_adjoint_sq` (`ContinuityCovariance.lean`) exhibits $f = V_1(1) \in H_{\tilde{K}}$ with $\|f\|_{H_{\tilde{K}}}^2 = 1$ and $\|\Sigma_0\| \cdot \|V_0^* f\|_{\mathbb{C}}^2 = 0$.
- **Amended statements in Lean**: `Papers.arxiv_2511_00142.norm_adjoint_dilationOp_sq_le_opNorm_rkhsCovarianceOp`, `Papers.arxiv_2511_00142.norm_rkhsCovarianceOp_apply_sq_le`, and `Papers.arxiv_2511_00142.norm_dilationOp_sq_le_opNorm_covarianceOp` (`ContinuityCovariance.lean`) establish the sharp bounds $\|V_s^* f\|_H^2 = \mathrm{Re}\,\langle f, (V_s V_s^*) f \rangle_{H_{\tilde{K}}} \le \|V_s V_s^*\| \cdot \|f\|_{H_{\tilde{K}}}^2$, $\|(V_s V_s^*) f\|_{H_{\tilde{K}}}^2 \le \|V_s V_s^*\|^2 \cdot \|f\|_{H_{\tilde{K}}}^2$, and $\|V_s a\|_{H_{\tilde{K}}}^2 \le \|K(s, s)\| \cdot \|a\|_H^2$.

---

### 4. Operator Factor Placement in Theorem 3.7

- **Source location (`arXiv:2511.00142v1`)**: `Hashemi-PAFA-R1.tex`, Section 3, Theorem 3.7 (items (3), (4), (5), and the second equation of item (6), lines 489–506).
- **Note**: With $W_s a = \tilde{K}(\cdot, (s, B_s a)) = V_s(B_s a)$ and $W_s^* \tilde{K}(\cdot, (t, b)) = B_s^* K(s, t) b$, applying $W_s$ (or $W_{s'}$) to a vector $x \in H$ inserts a left factor of $B_s$ (or $B_{s'}$):
  1. Item (3) (line 491) writes $W_s W_s^* \tilde{K}(\cdot, (t, b)) = \tilde{K}(\cdot, (s, B_s^* K(s, t) b))$, omitting the outer $B_s$ factor in $\tilde{K}(\cdot, (s, B_s B_s^* K(s, t) b))$.
  2. Item (4) (lines 494–497) iterates item (3) and likewise omits $B_{s_k}$ before each $B_{s_k}^*$.
  3. Item (5) (line 500) writes $W_{s'} W_s^* \tilde{K}(\cdot, (t, b)) = \tilde{K}(\cdot, (s', B_{s'}^* K(s, t) B_s b))$ instead of $\tilde{K}(\cdot, (s', B_{s'} B_s^* K(s, t) b))$.
  4. Item (6), second equation (lines 504–506), writes $(W_{s_1}^* W_{t_1}) \cdots (W_{s_n}^* W_{t_n}) b = B_{s_1}^* K(s_1, t_1) B_{t_1}^* \cdots K(s_n, t_n) B_{t_n} b$, replacing $B_{t_k}$ by $B_{t_k}^*$ and omitting $B_{s_{k+1}}^*$ between adjacent factors $(B_{s_k}^* K(s_k, t_k) B_{t_k})$.
- **Counterexamples in Lean**: In `ExtendedCompact.lean`, using positive definite scalar identity kernels on $H = \mathbb{C}$ with bounded operators $B_s \in B(\mathbb{C})$:
  - `exists_transformedRkhsCovOp_printed_ne` refutes item (3) as printed ($B = 2 I_{\mathbb{C}}$ gives $4 \neq 2$);
  - `exists_foldr_transformedRkhsCovOp_printed_ne` refutes item (4) as printed ($16 \neq 4$);
  - `exists_transformedDilationOp_comp_adjoint_printed_ne` refutes item (5) as printed ($B_0 = 2 I_{\mathbb{C}}, B_1 = i I_{\mathbb{C}}$ gives $2i \neq -2i$);
  - `exists_foldr_adjoint_transformedDilationOp_printed_ne` refutes the $n$-fold product in item (6) as printed ($B_0 = I_{\mathbb{C}}, B_1 = 2 I_{\mathbb{C}}$ gives $4 \neq 2$).
- **Amended statements in Lean**: `transformedRkhsCovOp_inducedSection`, `foldr_transformedRkhsCovOp_inducedSection`, `fin_foldr_transformedRkhsCovOp_inducedSection`, `transformedDilationOp_comp_adjoint_inducedSection`, and `foldr_adjoint_transformedDilationOp_comp` (`ExtendedCompact.lean`) prove the exact composite identities (while items (1), (2), the two-factor identity $W_s^* W_t b = B_s^* K(s, t) B_t b$ in item (6), and the final unitary isometry/projection statement hold as written).

---

### 5. Positive Semidefiniteness of the $2 \times 2$ Rational Matrix Kernel in Example 3.10

- **Source location (`arXiv:2511.00142v1`)**: `Hashemi-PAFA-R1.tex`, Section 3, Example 3.10 (lines 613–630).
- **Note**: On $H = \mathbb{R}^2$ and $S = \mathbb{R}$, Example 3.10 defines
  $$K(s, t) = \begin{pmatrix} \dfrac{1}{1 + |s - t|} & \dfrac{1}{1 + |s - t|^2} \\[8pt] \dfrac{1}{1 + |s - t|^2} & \dfrac{1}{1 + |s - t|} \end{pmatrix}$$
  and forms $\{V_s\}_{s \in S}$ into $H_{\tilde{K}}$. In the orthogonal basis $(1, 1), (1, -1)$ of $\mathbb{R}^2$, the $(1, -1)$-eigenvalue kernel is $\lambda_-(s, t) = (1 + |s - t|)^{-1} - (1 + |s - t|^2)^{-1}$, which vanishes identically on the diagonal $s = t$ ($\lambda_-(s, s) = 0$) while taking nonzero values off the diagonal (e.g. $\lambda_-(0, 2) = 2/15 \neq 0$). Consequently, $K$ is not a positive definite operator-valued kernel on $\mathbb{R}$.
- **Counterexample in Lean**: `Papers.arxiv_2511_00142.not_posSemidef_rationalSymmKernel` (`ExtendedCompact.lean`) proves `¬ rationalSymmKernel.PosSemidef` by evaluating the two-point quadratic form at $s_1 = 0, s_2 = 2$ with $a_1 = (1, -1), a_2 = (-1, 1) \in \mathbb{R}^2$, obtaining $-8/15 < 0$ (while `isHermitian_rationalSymmKernel`, `isCompactOperator_rationalSymmKernel`, and `rationalSymmKernel_apply_{zero,one}` verify symmetry, compactness, and the matrix action formula at line 627).
- **Amended statement in Lean**: Using Pólya's convexity criterion (`posSemidef_inv_one_add_abs_sub`), `Papers.arxiv_2511_00142.repairedRationalSymmKernel` and `Papers.arxiv_2511_00142.posSemidef_repairedRationalSymmKernel` (`ExtendedCompact.lean`) show that replacing the off-diagonal term by $\rho (1 + |s - t|)^{-1}$ for any $|\rho| \le 1$ yields a symmetric, decaying, positive semidefinite $2 \times 2$ rational matrix kernel whose induced RKHS covariance operators $V_s V_s^*$ are compact (`isCompactOperator_rkhsCovarianceOp_repairedRationalSymmKernel`) and sequentially continuous (`rkhsCovarianceOp_repairedRationalSymmKernel_inducedSection_and_tendsto`).

## Source & Attribution

- **Title**: *On Kernels and Covariance Structures in Hilbert Space Gaussian Processes*
- **Author(s)**: Saeed Hashemi Sababe
- **Copyright**: Copyright © 2025 Saeed Hashemi Sababe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00142 (`arXiv:2511.00142`, formalized version `arXiv:2511.00142v1`, submitted 2025-10-31); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2511.00142v1` (`Hashemi-PAFA-R1.tex`).
- **Coverage**: Every mathematical definition, theorem, corollary, specialization, and worked example in Section 2 (*Preliminaries*) and Section 3 (*Main Theorems*) is formalized inside `namespace Papers.arxiv_2511_00142`, together with concrete infinite-dimensional witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$. Sections 1 (*Introduction*), 4 (*Conclusion*), and 5 (*Open Questions and Future Directions*) consist of prose exposition and qualitative research prompts without formal mathematical statements. Five statement discrepancies in `arXiv:2511.00142v1` are recorded in `## Formalization Notes` alongside compiling counterexamples and sharp amended theorems.

## Section-to-Module Mapping

| Paper Section (`Hashemi-PAFA-R1.tex`) | Lean Module | Principal Formalized Content |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2511_00142.lean` | Public re-export of all modules for `Papers.arxiv_2511_00142` |
| Section 2: *Preliminaries* (lines 70–131) | `Papers/arxiv_2511_00142/Preliminaries.lean` | Operator-valued positive definite kernels (`IsOperatorPDKernel`, polarization equivalence `isOperatorPDKernel_iff_posSemidef` with `Matrix.PosSemidef`), scalar RKHS (`ScalarRKHS`, `scalarSection`, `reproducing_scalarSection`), Hilbert-basis kernel expansions (`hasSum_hilbertBasis_scalarRKHS`, `scalarRKHS_eq_tsum_hilbertBasis_real`), induced scalar kernels (`inducedScalarKernel`, `posSemidef_inducedScalarKernel_iff`), Kolmogorov–Aronszajn factorization $K(s, t) = V_s^* V_t$ (`InducedRKHS`, `dilationOp`, `adjoint_dilationOp_comp_dilationOp`), and normalized covariance projections (`covarianceOp`, `rkhsCovarianceOp`, `isometry_and_projection_of_diag_eq_one`) |
| Section 3 (Part I): *Main Theorems* (lines 132–473) | `Papers/arxiv_2511_00142/ContinuityCovariance.lean` | Strong continuity of $\{V_{s(t)}\}_{t \in [0, 1]}$ along continuous paths in topological spaces (Theorem 3.1, `tendsto_norm_dilationOp_path_sub_zero`), product-Hilbert and $H^n$ operator-valued kernels (Theorem 3.2, `directSumOpKernel`, `inducedScalarKernel_piLp`), the five-part characterization of covariance operators (Theorem 3.3, `covariance_operators_characterization`), normalized projection corollaries and covariance norm bounds (`normalized_covariance_projection_corollary`, `norm_adjoint_dilationOp_sq_le_opNorm_rkhsCovarianceOp`), and the 1D Gaussian kernel example (`gaussianScalarKernel`, `gaussianOpKernel`, `gaussian_example_properties`) |
| Section 3 (Part II): *Main Theorems* (lines 474–631) | `Papers/arxiv_2511_00142/ExtendedCompact.lean` | Transformed dilation families $W_s = V_s B_s$ and iterated operator chains (Theorem 3.7, `transformedDilationOp`, `transformedRkhsCovOp`, `foldr_transformedRkhsCovOp_inducedSection`, `foldr_adjoint_transformedDilationOp_comp`, `extended_family_unitary_isometry_and_projection`), compactness equivalence $V_s V_s^* \text{ compact} \iff K(s, s) \text{ compact}$ and sequential convergence (Theorem 3.8, `isCompactOperator_rkhsCovarianceOp_iff`, `isCompactOperator_rkhsCovarianceOp_and_tendsto`), the $\mathbb{C}^3$ diagonal exponential/Gaussian decay kernel (`diagDecayKernel`), the $\mathbb{R}^2$ rational symmetric matrix kernel (`rationalSymmKernel`, `repairedRationalSymmKernel`), and infinite-dimensional witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$ (`infiniteDimCompactGaussianKernel_joint_witness`, `infiniteDimNormalizedGaussianKernel_joint_witness`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2511_00142
```

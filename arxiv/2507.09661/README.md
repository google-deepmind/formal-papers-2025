# Formalization of `arXiv:2507.09661`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms of Ruben Airapetyan, *On the Method of Partial Fractions with Matrix Coefficients and Applications* (`arXiv:2507.09661`).

## Source & Attribution

- **Title**: *On the Method of Partial Fractions with Matrix Coefficients and Applications*
- **Author(s)**: Ruben Airapetyan
- **Copyright**: Copyright © 2025 Ruben Airapetyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09661 (`arXiv:2507.09661v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, theorem, remark, and worked example in `MatrixPFD3.tex` is formalized in Lean 4 under standard Lean axioms, with all declarations inside `namespace Papers.arxiv_2507_09661`:

1. **Definitions (`Papers/arxiv_2507_09661/Defs.lean`)**:
   - Factored characteristic polynomials `charpolyFactorProd` and cleared-denominator partial fraction basis polynomials `pfdBasisPoly`.
   - Rational-function (`HasResolventPFD`), cleared-denominator polynomial (`HasResolventPolyPFD`), and pointwise (`HasResolventEvalPFD`) formulations of $(sI - A)^{-1} = \sum_{i=1}^k \sum_{j=1}^{r_i} (s - \lambda_i)^{-j} B_{ij}$.
   - Matrix column spaces `colSpace`, generalized eigenvectors `IsGenEigenvector`, ranks `IsGenEigenvectorOfRank`, and chains `IsGenEigenvectorChain`.
   - Real partial fraction decompositions `RealPFDDecomp` with linear poles $(s - a_p)^{-(m+1)}$ and irreducible quadratic poles $((s + \alpha_q)^2 + \beta_q^2)^{-1}$, together with inverse Laplace transform evaluation `RealPFDDecomp.evalExp`.

2. **Section 2 — Resolvent Partial Fractions & Generalized Eigenvector Chains (`Papers/arxiv_2507_09661/ResolventPFD.lean`)**:
   - Linear independence (`pfdBasisPoly_linearIndependent`) and basis property (`pfdBasisPolyBasis`) of the partial fraction polynomials in `Polynomial.degreeLT F (∑ i, r i)`.
   - Equivalence of rational, polynomial, and pointwise resolvent partial fraction decompositions (`hasResolventPFD_iff_hasResolventPolyPFD`, `hasResolventPolyPFD_iff_hasResolventEvalPFD`, `hasResolventPFD_iff_hasResolventEvalPFD`) and existence and uniqueness (`existsUnique_hasResolventPFD`).
   - Coefficient recurrences `(A - λ_i I) B_{i, r_i} = 0` (`resolventPFD_top_coeff_annihilate`), `(A - λ_i I) B_{i, j} = B_{i, j+1}` (`resolventPFD_coeff_recurrence`), and `B_{i, j+1} = (A - λ_i I)^j B_{i, 1}` (`resolventPFD_coeff_pow`).
   - Spectral projector identities (`resolventPFD_sum_proj_eq_one`, `resolventPFD_proj_mul_of_ne`, `resolventPFD_proj_idempotent`, `resolventPFD_colSpace_proj_eq_ker`).
   - Full proofs of Theorem 2.1 `(i)`–`(v)` (`theorem_2_1_i` through `theorem_2_1_v`, combined in `theorem_2_1`), Remark 2.2 (`remark_2_2`), and an unconditional non-diagonalizable witness (`theorem_2_1_nonvacuous`).

3. **Section 3 — Matrix Exponential & Unilateral Laplace Transform (`Papers/arxiv_2507_09661/MatrixExponential.lean`)**:
   - Differentiation and initial-value uniqueness for $e^{tA}$ and $e^{tA} y_0$ (`hasDerivAt_exp_smul_left`, `hasDerivAt_exp_smul_right`, `hasDerivAt_exp_smul_mulVec`, `eq_exp_smul_of_hasDerivAt`, `eq_exp_smul_mulVec_of_hasDerivAt`).
   - Unilateral Laplace transform identities on $(0, \infty)$ for $e^{at}$, $\frac{t^m}{m!} e^{at}$, $e^{-\alpha t} \cos(\beta t)$, and $e^{-\alpha t} \sin(\beta t)$ (`laplace_exp`, `laplace_pow_mul_exp`, `laplace_exp_cos`, `laplace_exp_sin`).
   - General Section 3 evaluation identity `realPFDDecomp_evalExp_eq_exp`: for any `RealPFDDecomp` $D$ of $(sI - A)^{-1}$, $D.\mathrm{evalExp}(t) = e^{tA}$ for all $t \in \mathbb{R}$.

4. **Worked Examples (`Papers/arxiv_2507_09661/Examples.lean`)**:
   - **Example 2.3**: $3 \times 3$ complex matrix with triple eigenvalue $\lambda = 2$, resolvent partial fraction coefficients $B_1, B_2, B_3$, recurrences, and the three generalized eigenvector chains (`ex23_charpoly`, `ex23_hasResolventPolyPFD`, `ex23_hasResolventPFD`, `ex23_recurrence`, `ex23_chain_col0`, `ex23_chain_col1`, `ex23_chain_col2`, and explicit vector identities `ex23_chain_col{0,1,2}_vectors`).
   - **Example 3.1**: $2 \times 2$ real matrix with distinct eigenvalues $2, 3$ and $e^{tA} = e^{2t} B_1 + e^{3t} B_2$ (`ex31_charpoly`, `ex31Decomp`, `ex31_evalExp`, `ex31_exp`).
   - **Example 3.2**: $2 \times 2$ real matrix with complex conjugate eigenvalues $\pm 3i$ and $e^{tA} = \cos(3t) B_1 + \frac{1}{3}\sin(3t) B_2$ (`ex32_charpoly`, `ex32Decomp`, `ex32_evalExp`, `ex32_exp`).
   - **Example 3.3**: $3 \times 3$ real matrix with characteristic polynomial $(s - 1)^2 (s + 1)$, matrix exponential $e^{tA}$, and initial value problem solution (`ex33_charpoly`, `ex33Decomp`, `ex33_evalExp`, `ex33_exp`, `ex33_ivp`).
   - **Example 3.4**: $3 \times 3$ real matrix with characteristic polynomial $(s + 2)(s^2 + 4s + 13)$, matrix exponential $e^{tA}$, and general ODE solution (`ex34_charpoly`, `ex34Decomp`, `ex34_evalExp`, `ex34_exp`, `ex34_general_sol`, `ex34_line454_sign_counterexample`).

## Formalization Notes

- **Example 3.4, `MatrixPFD3.tex:454` (`arXiv:2507.09661`)**: In expanding $\mathbf{y}(t) = e^{tA}[C_1, C_2, C_3]^{\mathsf{T}}$ from the matrix exponential on lines 441–442, the coefficient vector of $C_3 e^{-2t}\cos(3t)$ is printed as $[0, 0, -1]^{\mathsf{T}}$, whereas the third column of $B_2$ in lines 437 and 441 is $[0, 0, 1]^{\mathsf{T}}$. Evaluating the printed $C_3$ basis trajectory at $t = 0$ gives $[0, 0, -1]^{\mathsf{T}}$ instead of $e^{0 \cdot A}[0, 0, 1]^{\mathsf{T}} = [0, 0, 1]^{\mathsf{T}}$; this is recorded under standard Lean axioms in `Papers.arxiv_2507_09661.ex34_line454_sign_counterexample`. The corrected general solution with $[0, 0, 1]^{\mathsf{T}}$ is formalized in `Papers.arxiv_2507_09661.ex34Sol`, and `Papers.arxiv_2507_09661.ex34_general_sol` proves $\mathbf{y}(0) = [c_1, c_2, c_3]^{\mathsf{T}}$, $\mathbf{y}'(t) = A\mathbf{y}(t)$, and $e^{tA}[c_1, c_2, c_3]^{\mathsf{T}} = \mathbf{y}(t)$ for all $c_1, c_2, c_3, t \in \mathbb{R}$.

## Module Map

- `Papers/arxiv_2507_09661.lean` — Top-level module importing all submodules.
- `Papers/arxiv_2507_09661/Defs.lean` — Core definitions for field and real resolvent partial fraction decompositions, column spaces, generalized eigenvectors, and chains.
- `Papers/arxiv_2507_09661/ResolventPFD.lean` — Section 2 partial fraction existence/uniqueness, recurrences, spectral projections, Theorem 2.1, Remark 2.2, and non-vacuity witness.
- `Papers/arxiv_2507_09661/MatrixExponential.lean` — Section 3 unilateral Laplace transform identities, ODE uniqueness, and `realPFDDecomp_evalExp_eq_exp`.
- `Papers/arxiv_2507_09661/Examples.lean` — Worked Examples 2.3, 3.1, 3.2, 3.3, and 3.4.
- `Papers/arxiv_2507_09661/formalization.yaml` — Machine-readable formalization metadata (`v0.4`).

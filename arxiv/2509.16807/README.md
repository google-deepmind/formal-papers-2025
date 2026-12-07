# Isometric Copies of $\ell_\infty^n$ in $\ell_\infty^N$ (`arXiv:2509.16807`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancies and implicit boundary/totalization guards observed when formalizing Beata Deręgowska, Simon Foucart, and Barbara Lewandowska, *"When is a subspace of $\ell_\infty^N$ isometrically isomorphic to $\ell_\infty^n$?"* (`arXiv:2509.16807`, compiled source `Codim_v3.tex`).

### 1. Missing nondegeneracy condition $\Delta^k_\ell \ne 0$ in the $m = 2$ criterion (`Codim_v3.tex`, lines 345--353)

- **Source statement**: In the *Prelude* (`Codim_v3.tex`, lines 345--353), given linearly independent $f, g \in V^\perp$ and $\Delta^k = f_k g - g_k f$ for $k = 1, \dots, N$, the text states that $V \cong \ell_\infty^{N-2}$ if and only if there exist indices $k \ne \ell$ such that
  $$\max\{\|\Delta^k\|_1, \|\Delta^\ell\|_1\} \le 2|\Delta^k_\ell|.$$
- **Note**: Without requiring $\Delta^k_\ell \ne 0$ (equivalently $\det(F_{\{k, \ell\}}) \ne 0$, which ensures $\{k, \ell\}$ cuts out an invertible $2 \times 2$ row submatrix for $h(\{k, \ell\})^k = \Delta^\ell / \Delta^\ell_k$), the backward implication does not hold: if $f_k = g_k = f_\ell = g_\ell = 0$, then $\Delta^k = \Delta^\ell = 0$, so $\max\{\|\Delta^k\|_1, \|\Delta^\ell\|_1\} = 0 \le 2|\Delta^k_\ell|$ holds trivially regardless of whether $V \cong \ell_\infty^{N-2}$.
- **Counterexample**: [`counterexample_deltaVec_missing_nondegeneracy`](Papers/arxiv_2509_16807/Witnesses.lean) constructs the $4$-dimensional subspace $V = \{f, g\}^\perp \subseteq \ell_\infty^6$ cut out by the linearly independent vectors $f = (0, 0, 1, 1, 1, 1)$ (`errataDeltaVec₁`) and $g = (0, 0, 0, 1, 3, 7)$ (`errataDeltaVec₂`). The pair $(k, \ell) = (0, 1)$ satisfies $k \ne \ell$ and $\max\{\|\Delta^0\|_1, \|\Delta^1\|_1\} \le 2|\Delta^0_1|$ (with both sides equal to $0$), yet every pair $(k, \ell)$ having $\Delta^k_\ell \ne 0$ fails the inequality, so $V \not\cong \ell_\infty^4$, $d(V, \ell_\infty^4) > 1$, and $\lambda(V) > 1$.
- **Amended formalization**: [`twoColMatrix_isometricallyIsomorphic_linfty_iff`](Papers/arxiv_2509_16807/LowCodimension.lean), [`isometricallyIsomorphic_linfty_fin_two_iff`](Papers/arxiv_2509_16807/LowCodimension.lean), and [`deltaVec_condition_basis_independent`](Papers/arxiv_2509_16807/LowCodimension.lean) include the explicit hypothesis `deltaVec f g k l ≠ 0`.

### 2. Ambient vs. relative row index in the Laplace expansion sign (`Codim_v3.tex`, line 455)

- **Source statement**: In *The main result* (`Codim_v3.tex`, line 455), for $S \subseteq \{1, \dots, N\}$ of cardinality $m$ with $\det(F_S) \ne 0$ and $k \in S$, the Laplace expansion of $h(S)^k_i$ along the row indexed by $k$ is written as
  $$h(S)^k_i = \frac{1}{\det(F_S)} \sum_{j=1}^m (-1)^{k+j} f^j_i \det(F_{S \setminus \{k\}}^{[1:m] \setminus \{j\}}).$$
  (The same expression appears inside $|\cdot|$ on line 536 in the proof of Lemma 1, where the overall sign does not affect the absolute value.)
- **Note**: In the $m \times m$ row-submatrix $F_S$, Laplace expansion along the row corresponding to $k \in S$ uses $(-1)^{r(k)+j}$, where $r(k) \in \{1, \dots, m\}$ is the sorted position of $k$ within $S$, rather than the ambient row index $k \in \{1, \dots, N\}$. Whenever $k$ and $r(k)$ have opposite parity, $(-1)^{k+j}$ produces the negative of $h(S)^k_i$.
- **Counterexample**: [`counterexample_laplace_ambient_index_sign`](Papers/arxiv_2509_16807/Witnesses.lean) takes $N = 3$, $m = 2$, $F = [e_0, e_2]$ (`errataLaplaceMatrix`), and $S = \{0, 2\}$ (`errataLaplaceSet`), where $F_S = I_2$ has $\det(F_S) = 1 \ne 0$ and $h(S)^2_2 = 1$, while the ambient-index Laplace formula evaluates to $-1 \ne 1$ in both $0$-based indexing (`(-1)^(2 + j)`) and $1$-based indexing (`(-1)^((2 + 1) + (j + 1))`).
- **Amended formalization**: [`intrinsicBasisVec_eq_laplace_sum`](Papers/arxiv_2509_16807/IntrinsicBasis.lean) replaces the ambient index $k$ in the sign exponent with `rowIndexPos S hS k hk`.

### 3. Implicit nondegeneracy ($\det(F_S) \ne 0$) and nontriviality ($n \ge 1$) guards in Theorem 1 (`Codim_v3.tex`, lines 418, 474--486)

- **Nondegeneracy guard $\det(F_S) \ne 0$**: Theorem 1 item (i) (`Codim_v3.tex`, lines 479--480) asks for an index set $S$ of size $m$ such that $\|h(S)^k\|_1 \le 2$ for all $k \in S$, implicitly assuming $\det(F_S) \ne 0$ so that $h(S)^k$ (`Codim_v3.tex`, line 444) is well-defined and forms a basis of $V^\perp$. Because Lean totalizes division by zero (`x / 0 = 0`), [`isometricallyIsomorphic_linfty_iff_of_cols`](Papers/arxiv_2509_16807/MainResults.lean), [`isometricallyIsomorphic_linfty_iff`](Papers/arxiv_2509_16807/MainResults.lean), [`isometricallyIsomorphic_linfty_tfae_of_cols`](Papers/arxiv_2509_16807/MainResults.lean), and [`isometricallyIsomorphic_linfty_tfae`](Papers/arxiv_2509_16807/MainResults.lean) explicitly require `(rowSubmatrix F S hS).det ≠ 0` in item (i). [`counterexample_det_totalization_guard`](Papers/arxiv_2509_16807/Witnesses.lean) verifies that omitting this guard makes $\|h(S)^k\|_1 = 0 \le 2$ hold vacuously on singular minors even when $V \not\cong \ell_\infty^{N-m}$.
- **Dimension guard $1 \le n$ for $d(V, \ell_\infty^n) = 1$ and $\lambda(V) = 1$**: In `Codim_v3.tex` (lines 391, 403), the inequalities $d(V, W) \ge 1$ and $\lambda(V) \ge 1$ implicitly assume $V \ne \{0\}$ ($n \ge 1$). In the degenerate case $n = 0$ ($V = \{0\}$), item (i) and $V \cong \ell_\infty^0$ hold while $d(\{0\}, \ell_\infty^0) = 0 \ne 1$ and $\lambda(\{0\}) = 0 \ne 1$ ([`witness_n_zero_degenerate`](Papers/arxiv_2509_16807/Witnesses.lean)). Accordingly, the 4-way TFAE theorems [`isometricallyIsomorphic_linfty_tfae_of_cols`](Papers/arxiv_2509_16807/MainResults.lean) and [`isometricallyIsomorphic_linfty_tfae`](Papers/arxiv_2509_16807/MainResults.lean) explicitly assume `1 ≤ n`, while the isometric-isomorphism equivalences [`isometricallyIsomorphic_linfty_iff_of_cols`](Papers/arxiv_2509_16807/MainResults.lean) and [`isometricallyIsomorphic_linfty_iff`](Papers/arxiv_2509_16807/MainResults.lean), as well as [`projectionConstant_eq_one_iff_banachMazurDist_eq_one`](Papers/arxiv_2509_16807/MainResults.lean) ($\lambda(V) = 1 \iff d(V, \ell_\infty^n) = 1$), hold unconditionally for all $n \ge 0$.

## Source & Attribution

- **Title**: *When is a subspace of $\ell_\infty^N$ isometrically isomorphic to $\ell_\infty^n$?*
- **Author(s)**: Beata Deregowska, Simon Foucart, Barbara Lewandowska
- **Copyright**: Copyright © 2025 Beata Deregowska, Simon Foucart, Barbara Lewandowska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16807 (`arXiv:2509.16807v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory formalizes the compiled LaTeX preprint `Codim_v3.tex` (`arXiv:2509.16807`; no `arxiv_metadata.json` is included in the source bundle, and `SOURCE_LICENSE.txt` records the preprint metadata above) in Lean 4 (`v4.36.0`, `module` system) inside `namespace Papers.arxiv_2509_16807`.

- **Axioms and completeness**: Every definition, lemma, and theorem from the compiled preprint is formalized without `sorry` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external axiomatic pillars.
- **Discrepancies and guards noted**: Two minor statement discrepancies and the implicit $\det(F_S) \ne 0$ / $1 \le n$ boundary guards in `Codim_v3.tex` are recorded in `## Formalization Notes`, illustrated by compiling Lean witnesses and counterexamples in `Papers.arxiv_2509_16807.Witnesses`, and formalized in the main modules.

## Module & Section Map

- [`IntrinsicBasis.lean`](Papers/arxiv_2509_16807/IntrinsicBasis.lean) (*Prelude* / *Notation* / intrinsic basis setup):
  - Ambient space $\ell_\infty^N$ (`PiLp ∞ (fun _ : Fin N ↦ ℝ)`), finite $\ell_1/\ell_\infty$ norms (`l1Norm`, `linfNorm`), orthogonal complements (`orthoComplement`), matrix zero-set subspaces (`subspaceOfCols`), and codimension duality (`finrank_orthoComplement_add_finrank`, `finrank_subspaceOfCols_add_eq`, `exists_basisMatrix_of_finrank_add_eq`).
  - Row and complementary-row submatrices (`rowSubmatrix`, `complRowSubmatrix`, `principalSubmatrix`), positional index map (`rowIndexPos`), and intrinsic basis `(h(S)^k, k ∈ S)` (`intrinsicBasisVec`, `intrinsicBasisMatrix`), together with `H(S) = F F_S⁻¹` (`intrinsicBasisMatrix_eq_mul_inv`), `F = H(S) F_S` (`eq_intrinsicBasisMatrix_mul_rowSubmatrix`), basis independence (`intrinsicBasisVec_basis_independent`), position-indexed Laplace expansion (`intrinsicBasisVec_eq_laplace_sum`), Kronecker-delta identities (`intrinsicBasisVec_apply_mem_eq_ite`), linear independence (`linearIndependent_intrinsicBasisVec`), expansion `f = ∑ k ∈ S, f_k h(S)^k` (`eq_sum_intrinsicBasisVec`), and `maxIntrinsicL1Norm_sub_one_eq_maxRowL1Norm`.
- [`MainResults.lean`](Papers/arxiv_2509_16807/MainResults.lean) (*Banach–Mazur distances and projection constants*, *The main result*):
  - Operator-matrix norm correspondence (`projMatrix`, `piLpCLM_projMatrix`, `norm_projMatrix_eq`) and the Hahn–Banach bound $\lambda(V) \le d(V, \ell_\infty^n)$ (`projectionConstant_le_banachMazurDist`).
  - Lemma 1 (`banachMazurDist_le_max_intrinsicL1Norm`): $d(V, \ell_\infty^n) \le \max\{1, \max_{k \in S} \|h(S)^k\|_1 - 1\}$ whenever $\det(F_S) \ne 0$.
  - Lemma 2 (`proj_factorization_exists_det_ne_zero`, `maxIntrinsicL1Norm_sub_one_le_of_proj`, `maxIntrinsicL1Norm_sub_one_le_of_minimal_proj`): Cauchy–Binet selection of $S$ with $\det(F_S) \ne 0$ and $\det(I - P_S^S) \ne 0$, yielding $\max_{k \in S} \|h(S)^k\|_1 - 1 \le 1 + (\lambda(V) - 1)\|(I - P_S^S)^{-1}\|$.
  - Theorem 1 (`isometricallyIsomorphic_linfty_iff_of_cols`, `isometricallyIsomorphic_linfty_iff`, `isometricallyIsomorphic_linfty_tfae_of_cols`, `isometricallyIsomorphic_linfty_tfae`, `projectionConstant_eq_one_iff_banachMazurDist_eq_one`): equivalence of $\|h(S)^k\|_1 \le 2$ for all $k \in S$ (with $\det(F_S) \ne 0$), $V \cong \ell_\infty^n$, $d(V, \ell_\infty^n) = 1$, and $\lambda(V) = 1$ (for $1 \le n$, with the isometric-isomorphism and $\lambda(V) = 1 \iff d(V, \ell_\infty^n) = 1$ equivalences holding unconditionally for all $n \ge 0$).
- [`LowCodimension.lean`](Papers/arxiv_2509_16807/LowCodimension.lean) (*Prelude* specializations $m = 1, 2$ and line 458):
  - $m = 1$ Blatter–Cheney hyperplane characterization (`subspaceOfCols_colMatrix_isometricallyIsomorphic_linfty_iff`, `hyperplane_isometricallyIsomorphic_linfty_iff`).
  - $m = 2$ intrinsic vectors `deltaVec`, basis-change scaling (`deltaVec_linear_comb_eq_det_mul`), $h(S)^k = \Delta^\ell / \Delta^\ell_k$ (`intrinsicBasisVec_twoColMatrix_eq_deltaVec_div`), repaired $\Delta^k_\ell$ criterion with $\Delta^k_\ell \ne 0$ (`twoColMatrix_isometricallyIsomorphic_linfty_iff`, `isometricallyIsomorphic_linfty_fin_two_iff`, `deltaVec_condition_basis_independent`), and direct proof of the unconditional Baronti–Papini characterization (`isometricallyIsomorphic_linfty_fin_two_baronti_papini`).
- [`Witnesses.lean`](Papers/arxiv_2509_16807/Witnesses.lean):
  - Concrete nontrivial intended-domain witnesses (`witness_hyperplane_pos`, `witness_hyperplane_neg`, `witness_codimTwo_pos`), degenerate $n = 0$ and $\det(F_S) = 0$ totalization-guard witnesses (`witness_n_zero_degenerate`, `counterexample_det_totalization_guard`), and compiling counterexamples (`counterexample_deltaVec_missing_nondegeneracy`, `counterexample_laplace_ambient_index_sign`).

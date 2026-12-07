# Derivative of the Truncated Singular Value and Eigen Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Naumann, *Derivative of the truncated singular value and eigen decomposition* (`arXiv:2511.14651`, submitted November 18, 2025).

## Formalization Notes

The following five minor formula typos appear in the compiled LaTeX source (`main.tex`, `arXiv:2511.14651`, November 18, 2025). Each item is verified by a compiling Lean 4 counterexample on concrete complex matrices in `Papers/arxiv_2511_14651/WitnessesAndErrata.lean` and repaired in the corresponding summary or derivation theorem.

1. **Section 2.3, Summary formula for $\widetilde{\mathrm{d}V}_1$ (`main.tex`, line 338)**
   - **Note**: Line 338 writes
     $$\widetilde{\mathrm{d}V}_1 = F \circ \left(S U^\dagger \mathrm{d}A V + V^\dagger \mathrm{d}A^\dagger U S\right) + \frac{1}{2} S^{-1} \circ \frac{1}{2}\left(U^\dagger \mathrm{d}A V - V^\dagger \mathrm{d}A^\dagger U\right),$$
     using a $+$ sign on the diagonal gauge term matching $\widetilde{\mathrm{d}U}_1$ (line 337). Because $\widetilde{\mathrm{d}V}_1$ is anti-Hermitian ($\widetilde{\mathrm{d}V}_1^\dagger = -\widetilde{\mathrm{d}V}_1$, line 291), adding the same diagonal term to both $\widetilde{\mathrm{d}U}_1$ and $\widetilde{\mathrm{d}V}_1$ gives $\mathbb{1}_t \circ (\widetilde{\mathrm{d}U}_1 + \widetilde{\mathrm{d}V}_1^\dagger) = 0$ instead of the line 305 relation $\mathbb{1}_t \circ (\widetilde{\mathrm{d}U}_1 + \widetilde{\mathrm{d}V}_1^\dagger) = S^{-1} \circ \frac{1}{2}(U^\dagger \mathrm{d}A V - V^\dagger \mathrm{d}A^\dagger U)$.
   - **Counterexample and formalization**: `erratum_line338_plus_sign_fails` (and `svdSquare_paper_plus_gauge_defect`) exhibits a $2 \times 2$ complex truncated SVD with $\mathrm{d}A = \operatorname{diag}(i, 0)$ where the literal $+$ sign violates line 305. Symmetric gauge splitting requires a $-$ sign in `svdSummaryV1Symm` (`svdSquare_repaired_gauge_sum`, `svdSquare_reconstructs_dA`).

2. **Section 2.4, Identity matrix subscript in the wide ($n < m$) formula for $V_\top V_\top^\dagger \mathrm{d}V$ (`main.tex`, lines 419 and 442)**
   - **Note**: For $n < m$ with $V \in \mathbb{C}^{m \times t}$ and $V_\perp \in \mathbb{C}^{m \times (r-t)}$, lines 419 and 442 write $\left(\mathbb{1}_n - V V^\dagger - V_\perp V_\perp^\dagger\right) \mathrm{d}A^\dagger U S^{-1}$. Since $V V^\dagger, V_\perp V_\perp^\dagger \in \mathbb{C}^{m \times m}$ (cf. line 410), the identity matrix has dimension $m \times m$ ($\mathbb{1}_m$) rather than $n \times n$ ($\mathbb{1}_n$).
   - **Counterexample and formalization**: `erratum_line419_442_wide_projector_nonzero` verifies on a $2 \times 3$ wide truncated SVD that $(1 : \mathrm{Matrix}\,(\mathrm{Fin}\,3)\,(\mathrm{Fin}\,3)\,\mathbb{C}) - V_0 V_0^\dagger - V_{\perp 0} V_{\perp 0}^\dagger = V_{\top 0} V_{\top 0}^\dagger \neq 0$, and `svdNonSquare_vTop_proj_dV_eq_one_sub` / `svdNonSquareDVWide` use $\mathbb{1}_m$.

3. **Section 2.5, Extraneous $V_\perp$ factor in the four-block decomposition of $\mathrm{d}A$ (`main.tex`, line 470)**
   - **Note**: Line 470 writes $+ U U^\dagger \mathrm{d}A V_\perp (\mathbb{1}_m - V V^\dagger)$ in the four-block decomposition of $\mathrm{d}A = (U U^\dagger + (\mathbb{1}_n - U U^\dagger)) \mathrm{d}A (V V^\dagger + (\mathbb{1}_m - V V^\dagger))$. The factor $V_\perp \in \mathbb{C}^{m \times (r-t)}$ is extraneous (and dimensionally incompatible with $\mathbb{1}_m - V V^\dagger \in \mathbb{C}^{m \times m}$ whenever $r - t \neq m$).
   - **Counterexample and formalization**: `erratum_line470_cross_block_nonzero` exhibits a $2 \times 2$ truncated SVD with $t = 1$, $r - t = 1$ where $V_\perp$ has shape $2 \times 1$ and the true cross block $U U^\dagger \mathrm{d}A (\mathbb{1}_m - V V^\dagger)$ is non-zero (`svdIter_dA_split_four_blocks`).

4. **Section 2.5, Completeness projectors and identity subscript in the discarded-space identities (`main.tex`, lines 504 and 506)**
   - **Note**: Line 504 writes $U_\perp U_\perp^\dagger = \mathbb{1}_n - U U^\dagger$ and $V_\perp V_\perp^\dagger = \mathbb{1}_m - V V^\dagger$, omitting the orthogonal-complement projectors $U_\top U_\top^\dagger$ (for $n > m$) and $V_\top V_\top^\dagger$ (for $n < m$) from Section 2.1 (line 180). In addition, line 506 writes $A (\mathbb{1}_n - V V^\dagger)$ with subscript $n$ instead of $m$ for $A \in \mathbb{C}^{n \times m}$ and $V \in \mathbb{C}^{m \times t}$.
   - **Counterexample and formalization**: `erratum_line504_506_non_square_projector_fails` verifies on a $3 \times 2$ tall truncated SVD that $U_{\perp 0} U_{\perp 0}^\dagger \neq \mathbb{1}_3 - U_0 U_0^\dagger$ while $U_{\perp 0} S_{\perp 0} V_{\perp 0}^\dagger = (\mathbb{1}_3 - U_0 U_0^\dagger) A = A (\mathbb{1}_2 - V_0 V_0^\dagger)$ holds unconditionally (`svdIter_discarded_eq`), and constrained Sylvester uniqueness (`existsUnique_svdIter_sylvester_u_ext_of_orth`, `existsUnique_svdIter_sylvester_v_ext_of_orth`) accounts for $U_\top, V_\top$.

5. **Section 3.2, Missing $\bar{x}_{mk}^{-1}$ factor on $\widetilde{\mathrm{d}x}_{2_{mk}}$ in the gauge-fixed diagonal entry (`main.tex`, line 620)**
   - **Note**: Solving $\mathrm{d}x_{mk} = \sum_l \bar{x}_{ml} \widetilde{\mathrm{d}x}_{1_{lk}} + \widetilde{\mathrm{d}x}_{2_{mk}} = 0$ (line 619) for $\widetilde{\mathrm{d}x}_{1_{kk}}$ yields
     $$\widetilde{\mathrm{d}x}_{1_{kk}} = -\frac{1}{\bar{x}_{mk}} \left(\sum_{l \neq k} \bar{x}_{ml} \widetilde{\mathrm{d}x}_{1_{lk}} + \widetilde{\mathrm{d}x}_{2_{mk}}\right),$$
     whereas line 620 writes $-\left(\frac{1}{\bar{x}_{mk}} \sum_{l \neq k} \bar{x}_{ml} \widetilde{\mathrm{d}x}_{1_{lk}} + \widetilde{\mathrm{d}x}_{2_{mk}}\right)$, omitting the factor $\bar{x}_{mk}^{-1}$ in front of $\widetilde{\mathrm{d}x}_{2_{mk}}$.
   - **Counterexample and formalization**: `erratum_line620_missing_factor_fails` verifies on a $2 \times 2$ non-Hermitian truncated EVD with $\bar{x}_{0,0} = 2$ and $\widetilde{\mathrm{d}x}_{2_{0,0}} = 4$ that the unscaled formula gives $\mathrm{d}x_{0,0} = -4 \neq 0$, whereas `evdDxTilde1_diag_eq` gives $\widetilde{\mathrm{d}x}_{1_{0,0}} = -2$ and $\mathrm{d}x_{0,0} = 0$.

## Source & Attribution

- **Title**: *Derivative of the truncated singular value and eigen decomposition*
- **Author(s)**: Jan Naumann
- **Copyright**: Copyright © 2025 Jan Naumann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.14651 (`arXiv:2511.14651v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, summary formulas, reconstruction theorems, uniqueness theorems, non-degenerate matrix witnesses, and formalization notes counterexamples from Sections 2 and 3 of `arXiv:2511.14651` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3.3 notes that degenerate eigenvalues require second-order differentials $\mathrm{d}^2 A$ and are outside the scope of the paper.

## Module Structure

All declarations live in `namespace Papers.arxiv_2511_14651` and are re-exported from `Papers/arxiv_2511_14651.lean`:

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2511_14651.MatrixDerivatives` | Sections 2.2–2.5, 3.2 | Entrywise matrix curve calculus over `ℝ`, real-to-complex diagonal embeddings and inverses, Hadamard diagonal/off-diagonal masks, and Sylvester–Hadamard inverse-difference kernels |
| `Papers.arxiv_2511_14651.TruncatedSVDBasic` | Sections 2.1–2.2 | Semi-unitary and block truncated SVD definitions (`IsTruncatedSVD`), block reconstruction, full-to-truncated equivalence, and six-term first-order differential identities |
| `Papers.arxiv_2511_14651.TruncatedSVDSquare` | Sections 2.1 (Square), 2.3 | Square completeness relations (`U Uᴴ + U_⊥ U_⊥ᴴ = 1`, `V Vᴴ + V_⊥ V_⊥ᴴ = 1`) and four-block projected differential equations |
| `Papers.arxiv_2511_14651.TruncatedSVDSquareSummary` | Section 2.3 (Summary) | Symmetric-gauge summary formulas for $\mathrm{d}S$, $\mathrm{d}U$, $\mathrm{d}V$, full $\mathrm{d}A$ reconstruction, and diagonal gauge-sign verification |
| `Papers.arxiv_2511_14651.TruncatedSVDNonSquare` | Sections 2.1 (Non-square), 2.4 | Tall ($n > m$) and wide ($n < m$) orthogonal-complement extensions (`IsTallTruncatedSVD`, `IsWideTruncatedSVD`) and six-block projected differential derivations |
| `Papers.arxiv_2511_14651.TruncatedSVDNonSquareSummary` | Section 2.4 (Summary) | Asymmetric-gauge summary formulas and full $\mathrm{d}A$ reconstruction theorems for tall and wide truncated SVDs |
| `Papers.arxiv_2511_14651.TruncatedSVDIterative` | Section 2.5 | Discarded-space elimination $U_\perp S_\perp V_\perp^\dagger = (\mathbb{1}_n - U U^\dagger) A = A (\mathbb{1}_m - V V^\dagger)$, coupled equations, Sylvester equations for $\widetilde{\mathrm{d}U}_2$ and $\widetilde{\mathrm{d}V}_2$, and constrained Sylvester uniqueness |
| `Papers.arxiv_2511_14651.TruncatedSVDIterativeSummary` | Section 2.5 (Summary) | Asymmetric-gauge summary formulas and full $\mathrm{d}A$ reconstruction theorems for iterative truncated SVD solvers |
| `Papers.arxiv_2511_14651.TruncatedEVD` | Section 3 (3.1–3.2) | Block truncated EVD (`IsTruncatedEVD`), gauge-fixing transformation $\Gamma$, eigenvalue derivative $\mathrm{d}\lambda$, two-part eigenvector differential split, gauge-fixed diagonal entry formula, and constrained Sylvester uniqueness |
| `Papers.arxiv_2511_14651.WitnessesAndErrata` | Sections 2–3 | Concrete complex-matrix witnesses for joint hypothesis satisfiability and compiling counterexamples for the five formula discrepancies in `## Formalization Notes` |

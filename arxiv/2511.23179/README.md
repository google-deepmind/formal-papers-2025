# Bases of Lebesgue spaces formed by neural networks (`arXiv:2511.23179v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bases of Lebesgue spaces formed by neural networks*
- **Author(s)**: Vladimir Kulbatov, Jan Lang, Cornelia Schneider, Jan Vybíral
- **Copyright**: Copyright © 2025–2026 Vladimir Kulbatov, Jan Lang, Cornelia Schneider, Jan Vybíral (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23179v1 (`arXiv:2511.23179v1`, 2025); published in *Journal of Fourier Analysis and Applications* (2026), DOI: https://doi.org/10.1007/s00041-026-10308-5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate lemmas, propositions, theorems, and corollaries in
`arXiv:2511.23179v1` (`arxive.tex`) are formalized in Lean 4 under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
extra axioms.

## Formalization Notes

All compiled definitions, lemmas, propositions, theorems, and corollaries in `arxive.tex`
formalize without mathematical discrepancies, with the following minor generalizations and
ordering conventions:

- `prop_1_3`, `prop_sincos`, `thm_Rn`, and `thm_Riesz_n` are proved for all `n : ℕ` (including
  `n = 0`), strictly generalizing the paper's `n ≥ 1` hypothesis.
- For general dimension `n`, `prop_sincos` and `thm_Rn` formalize rectangular convergence via
  Pringsheim rectangular exhaustion (`IsExhaustionSchauderSeq ℝ (rnRectBox n)`), and in dimension
  `n = 1` `r1SchauderBasis` / `isSchauderSeq_r1Seq` additionally establish the sequential Schauder
  basis property of $\mathcal{R}_1$ in the ordering
  `1, √3 C_1, √3 S_1, √3 C_2, √3 S_2, ...`.
- For the general-dimension tensor-product hat system $\{S_{\mathbf{k}}\}_{\mathbf{k} \in (\mathbb{N}^+)^n}$,
  `cor_mvHat_squareOrder_schauderBasis` uses `mvSquareOrderEquiv n : ℕ ≃ (Fin n → ℕ+)` obtained
  by iterating the 2-dimensional square ordering `squareOrderEquiv` (which specializes at `n = 2` to
  the exact 2-dimensional square ordering).

## Module Map

- `Papers/arxiv-2511.23179.lean` — top-level export module importing all paper submodules.
- `Papers/arxiv-2511.23179/Defs.lean` — piecewise-linear sawtooth generators $\mathcal{C}, \mathcal{S}$,
  hat generator $S$, dilates, multivariate systems $\mathcal{R}_n$ and $S_{\mathbf{k}}$, sine
  families, and transfer coefficients $\tau_k, \tau_{\mathbf{k}}$.
- `Papers/arxiv-2511.23179/SchauderDefs.lean` — `IsSchauderSeq`, `IsSchauderSeqPNat`,
  `IsPringsheimSchauderSeq`, `IsExhaustionSchauderSeq`, equivalence with Mathlib's `SchauderBasis`,
  continuous-linear-equivalence transfer, and Neumann-series Riesz-basis stability.
- `Papers/arxiv-2511.23179/InnerProducts.lean` — CRT evaluation of $\langle \mathcal{C}_j, \mathcal{S}_k \rangle$,
  $\langle \mathcal{C}_j, \mathcal{C}_k \rangle$, $\langle \mathcal{S}_j, \mathcal{S}_k \rangle$
  (`lem21`) and spectral equality of the finite Gram matrices $G_N^{\mathcal{C}}$ and $G_N^{\mathcal{S}}$
  (`spectrum_gramC_eq_spectrum_gramS`, `charpoly_gramC_eq_charpoly_gramS`,
  `eigenvalues_gramC_eq_eigenvalues_gramS`).
- `Papers/arxiv-2511.23179/UnivariateBases.lean` — explicit sine coefficients (`prop_1_5`),
  Neumann-series invertible transfer operator (`lemma_2_2_6`), $L^q(0, 1)$ Schauder basis for
  $(S_j)_{j \in \mathbb{N}^+}$ (`thm_8_0_7_6`), and univariate Riesz constants
  `rieszLowerConst` ($> 0.5787$) and $3/2$ (`thm_Riesz_1`).
- `Papers/arxiv-2511.23179/MultivariatePringsheim.lean` — multivariate Pringsheim Fourier sine
  expansion (`prop_1_3`), multivariate transfer operator (`lemma_2_2_6_prime`), Pringsheim
  Schauder basis for $(S_{\mathbf{k}})$ in dimensions $n \in \{1, 2, 3\}$ (`thm_123`), and failure
  of the Neumann-dominance inequality for $n \ge 4$ (`not_tail_lt_mvTau_one_of_four_le`).
- `Papers/arxiv-2511.23179/TensorProductBases.lean` — tensor product operators `lpTensorCLM` on
  $L^q(\mu_1 \otimes \mu_2)$, square-ordered product Schauder bases
  (`prop_tensor_schauderBasis_finTwo`, `prop_tensor_schauderBasisPNat_finTwo`), and extension of
  the multivariate hat Schauder basis to all dimensions $n \ge 1$
  (`cor_mvHat_squareOrder_schauderBasis`).
- `Papers/arxiv-2511.23179/TrigInnerBases.lean` — orthonormal basis of $L^2((0, 1)^n)$
  (`thm_sincos_inner`) and Pringsheim rectangular Schauder basis of $L^q((0, 1)^n)$
  (`prop_sincos`) for the inner-product trigonometric system.
- `Papers/arxiv-2511.23179/InnerProductBases.lean` — Pringsheim rectangular Schauder basis of
  $L^q((0, 1)^n)$ for $\mathcal{R}_n$ (`thm_Rn`), sequential Schauder basis of $L^q(0, 1)$ for
  $\mathcal{R}_1$ (`r1SchauderBasis`, `isSchauderSeq_r1Seq`), and dimension-free Riesz basis
  bounds `rieszLowerConst` ($> 0.5787$) and $3/2$ in $L^2((0, 1)^n)$ (`thm_Riesz_n`,
  `isRieszBasis_r1Family`).
- Supporting reusable harmonic-analysis library:
  `PaperLib/Analysis/HarmonicAnalysis/RectangularFourier.lean` (arbitrary box projections and
  Pringsheim rectangular $L^p$ convergence on finite-dimensional unit tori under standard Lean axioms).

## Statement-to-Declaration Correspondence

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Definition (Schauder basis, Section 1) | `IsSchauderSeq`, `IsSchauderSeqPNat`, `isSchauderSeq_iff_exists_schauderBasis` |
| Lemma 2.1 (Gram inner products) | `lem21_calC_calS`, `lem21_calC_calC`, `lem21_calS_calS`, `lem21` |
| Theorem (Section 2.2, Gram matrix spectra) | `charpoly_gramC_eq_charpoly_gramS`, `eigenvalues_gramC_eq_eigenvalues_gramS`, `spectrum_gramC_eq_spectrum_gramS` |
| Proposition (Section 2.3, $\tau_k$ formula) | `tau_odd`, `tau_even`, `prop_1_5` |
| Lemma (Section 2.3, univariate transfer $T$) | `lemma_2_2_6`, `hatTransferCLE` |
| Theorem (Section 2.3, univariate $(S_j)$ Schauder basis) | `thm_8_0_7_6`, `hatSchauderBasis`, `isSchauderSeq_hatDilateLp` |
| Theorem (Section 2.3, univariate Riesz constants) | `thm_Riesz_1`, `rieszLowerConst_decimal_bounds`, `half_lt_rieszLowerConst` |
| Remark (Section 3.1, Pringsheim Schauder basis) | `IsPringsheimSchauderSeq` |
| Proposition (Section 3.1, multivariate sine expansion) | `prop_1_3`, `isPringsheimSchauderSeq_mvSineLp` |
| Lemma (Section 3.1, multivariate transfer $T$) | `lemma_2_2_6_prime`, `mvHatTransferCLE_of_tail_lt` |
| Theorem (Section 3.1, $(S_{\mathbf{k}})$ for $n \in \{1, 2, 3\}$) | `thm_123`, `not_tail_lt_mvTau_one_of_four_le` |
| Proposition (Section 3.2, tensor product Schauder basis) | `prop_tensor_schauderBasis_finTwo`, `prop_tensor_schauderBasisPNat_finTwo`, `schauderBasisProd` |
| Corollary (Section 3.2, $(S_{\mathbf{k}})$ for all $n \ge 1$) | `cor_mvHat_squareOrder_schauderBasis`, `mvHatSquareSchauderBasis`, `isSchauderSeq_mvHatLp_mvSquareOrderEquiv` |
| Theorem (Section 3.3, orthonormal trigonometric basis) | `thm_sincos_inner`, `trigInnerHilbertBasis` |
| Proposition (Section 3.3, trigonometric Schauder basis) | `prop_sincos`, `isExhaustionSchauderSeq_trigInnerFamily` |
| Theorem (Section 3.3, $\mathcal{R}_n$ Schauder basis) | `thm_Rn`, `isExhaustionSchauderSeq_rnFamily`, `r1SchauderBasis`, `isSchauderSeq_r1Seq` |
| Theorem (Section 3.3, $\mathcal{R}_n$ Riesz constants) | `thm_Riesz_n`, `isRieszBasis_rnFamily`, `isRieszBasis_r1Family` |

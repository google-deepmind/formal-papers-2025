# Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction in Column-Size (`arXiv:2502.11467v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Naoki Takeshita and Masaaki Imaizumi, *Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction in Column-Size* (`arXiv:2502.11467v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction in Column-Size*
- **Author(s)**: Naoki Takeshita, Masaaki Imaizumi
- **Copyright**: Copyright © 2025 Naoki Takeshita, Masaaki Imaizumi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11467 (`arXiv:2502.11467v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live in `namespace Papers.arxiv_2502_11467` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every formalizable definition, lemma, proposition, theorem, and worked example in `arXiv:2502.11467v1` is formalized (Section 7 contains qualitative discussion of parameter counts and positional encodings without separate theorem environments, while the explicit $n$-independent parameter count bound is formalized directly in `TransformerNetwork.paramCount_le_of_hasBoundedHiddenDim` and Theorem 1):

- **Notation & Combinatorics (Section 1.3, Appendix A Lemmas 1–2)**:
  - Matrix/vector operations (`zeroMatrix`, `onesMatrix`, `matrixCol`, `permuteCols`, `padMatrix`, `padVec`), unit-cube predicates (`InUnitCube`, `VecInUnitCube`), monomials and degrees (`vecMonomial`, `multiIndexDeg`), and lexicographical vector order (`vecLexLt`).
  - Binomial identities (`sum_choose_eq_two_pow`, `choose_le_two_pow`, Lemma 1) and weak-composition counts (`card_weakCompositions_eq_choose`, `card_weakCompositionsLe_eq_choose`, Lemma 2).
- **Neural Network & Transformer Architectures (Section 2.1 Definitions 1–2, Section 5.1 & Appendix C Lemma 5)**:
  - ReLU feed-forward neural networks (`ReLUFNN`, width, depth) and multi-head Transformers with column-wise softmax attention layers and residual feed-forward layers (`colSoftmax`, `AttentionLayer`, `FeedForwardLayer`, `TransformerBlock`, `TransformerNetwork`, `signedError`).
  - Architectural invariants enforcing $h = 1$ (`IsSingleHead`), $r \le D$ and $m \le D$ (`HasBoundedHiddenDim`), at most one non-identity attention layer (`HasAtMostOneAttnLayer`), and $n$-independent total scalar parameter bounds (`paramCount`, `paramCount_le_of_hasBoundedHiddenDim`).
  - Realization of any depth-$L$, width-$\le N$ ReLU FNN on non-negative inputs by a single-head pure-feed-forward Transformer network of width $2N$, depth $L$, and bounded hidden dimensions (`exists_transformerNetwork_of_reluFNN`, `exists_transformerNetwork_of_reluFNN_width_le`, Lemma 5).
- **Symmetric & Monomial Column-Symmetric Polynomials (Section 2.2 Definitions 3–4, Section 4.1 Definitions 5–6 & Examples 3–4, Section 7 Lemma 6, Appendix A Lemma 3)**:
  - Vector permutation-invariant polynomials (`IsPermInvariant`, `IsSymmetricPoly` via `MvPolynomial.IsSymmetric`, `IsSymmetricDegPoly`) and matrix column-symmetric polynomials (`IsColPermInvariant`, `IsColSymmetricPoly`, `IsColSymmetricDegPoly`, `IsColSymmetricExactDegPoly`), including the $L^\infty$ norm identity on $[0, 1]^{d \times n}$ for non-negative-coefficient polynomials (`evalMatrixPoly_onesMatrix`, `abs_evalMatrixPoly_le_onesMatrix_of_inUnitCube`, `sSup_abs_evalMatrixPoly_eq_onesMatrix`).
  - Rank-$r$ monomial column-symmetric polynomials (`monomialColSym`, `monomialColSymPoly`), their recursive product expansion (`monomialColSym_snoc`, Lemma 6), degree-bounded tuple count bounds (`card_rankedMultiIndexTuples_le`, `sum_card_rankedMultiIndexTuples_le`), and basis generation of all column-symmetric polynomials (`exists_linearCombination_monomialColSymPoly`, `exists_nonneg_expansion_monomialColSym`, Lemma 3).
- **Sawtooth Product & Column-Wise Monomial Approximation (Section 4 Proposition 1, Sections 5.1–5.3 Lemma 7, Appendix B Lemma 4)**:
  - Iterated sawtooth functions (`sawtoothOne`, `sawtooth`), dyadic shift identity (`sawtooth_eq_sawtoothOne_shift`, Lemma 4), explicit 1-layer ReLU decomposition (`sawtooth_eq_sum_relu`), quadratic approximation (`approxSq`, `approxSq_sub_sq_eq`, `approxSq_sub_sq_bounds`, Lemma 7), midpoint convexity (`approxSq_midpoint_le`), and polarized product approximations (`approxMulRaw`, `approxMul`).
  - Explicit depth-$L$ ReLU FNN constructions of Figures 5 and 6 (`approxSqFNN` of width $2^{k+1}-1 < 2N$ and `approxMulRawFNN` of width $3(2^{k+1}-1) < 6N$, where $k = \lfloor \log_2 N \rfloor$) and width-$12N$, depth-$L$ Transformer realization via Lemma 5 (`exists_approxMulRaw_transformerNetwork_width_twelve_mul`), together with reusable `HasBoundedHiddenDim`-certified parallel multiplication stages (`parallelMulStage`).
  - Column-wise monomial Transformer network $\mathrm{TF}_0$ of width $12 s d^s N$ and depth $\le (s - 1)(L + 1)$ (`exists_monomial_transformerNetwork`, `exists_monomial_transformerNetwork_width_eq`, Proposition 1).
- **Rank-1, Higher-Rank, and Universal Approximation (Section 3 Theorem 1, Section 3.1 Examples 1–2, Section 4.2 & Sections 6–8 Propositions 2–3)**:
  - Single-head attention Transformer $\mathrm{TF}_1$ of width $12 s d^s N$ and depth $\le (s - 1)(L + 1) + 1$ approximating all rank-$1$ monomial column-symmetric polynomials (`exists_rankOne_monomialColSym_transformerNetwork`, `exists_rankOne_monomialColSym_transformerNetwork_width_eq`, Proposition 2).
  - Pure-feed-forward Transformer $\mathrm{TF}_2$ of width $12 (2d)^s N$ and depth $\le (s - 1)(L + 2)$ inductively approximating all higher-rank monomial column-symmetric polynomials up to rank $s$ (`exists_higherRank_monomialColSym_transformerNetwork`, `exists_higherRank_monomialColSym_transformerNetwork_width_eq`, Proposition 3).
  - Main universal approximation theorem (`exists_transformer_approx_colSymmetricPoly`, `exists_transformer_approx_colSymmetricPoly_of_posSupportCoeffs`, `exists_transformer_approx_colSymmetricPoly_sSup`, `exists_transformer_approx_colSymmetricPoly_of_posSupportCoeffs_sSup`, Theorem 1): every degree-$s$ column-symmetric polynomial $P$ with positive coefficients and $\max_{\boldsymbol{X} \in [0, 1]^{d \times n}} |P(\boldsymbol{X})| \le 1$ is approximated on $[0, 1]^{d \times n}$ within $8^s N^{-L}$ (both pointwise and in $L^\infty$ supremum norm) by a single-head Transformer network of width $12 \cdot (2d)^s N$, depth $\le 2sL + 3s$, bounded hidden dimensions ($r \le D, m \le D$), at most one non-identity attention layer, and $n$-independent parameter count.
  - Worked examples from Section 3.1 (`exists_transformer_approx_ex1Poly` and `exists_transformer_approx_ex1NonConstPoly` for Example 1; `exists_transformer_approx_ex2Poly` for Example 2).

## Formalization Notes

All main results in Naoki Takeshita and Masaaki Imaizumi, *Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction in Column-Size* (`arXiv:2502.11467v1`) — Theorem 1, Propositions 1–3, Lemmas 1–7, and Example 2 — hold as stated. Two minor arithmetic/notational points in the worked example in Section 3.1 are noted below:

1. **Section 3.1, Example 1 (`main.tex:263`, `arXiv:2502.11467v1`) — numerical evaluation of the width bound at $d = n = s = 2$**:
   - **Source text**: Evaluates the Theorem 1 width bound $12 \cdot (2d)^s N$ at $d = 2, s = 2$ as $16N$.
   - **Discrepancy**: Substituting $d = 2$ and $s = 2$ into $12 \cdot (2d)^s N$ yields $12 \cdot 4^2 N = 192N$ rather than $16N$ (the leading factor $12$ was omitted; $(2d)^s N = 16N$). For every $N \ge 1$, $192N \ne 16N$.
   - **Formalization**: `Papers/arxiv-2502.11467/UniversalApprox.lean` proves the general Example 1 theorem `exists_transformer_approx_ex1Poly` with the exact width $12 \cdot (2d)^s N$, together with `ex1_width_d2_s2` ($12 \cdot (2 \cdot 2)^2 N = 192 N$) and the discrepancy witness `ex1_width_d2_s2_ne_sixteen` ($12 \cdot (2 \cdot 2)^2 N \ne 16 N$ for $N > 0$).

2. **Section 3.1, Example 1 (`main.tex:250-254`, `arXiv:2502.11467v1`) — constant term in the displayed expansion of $f_1(\boldsymbol{X})$**:
   - **Source text**: Defines $f_1(\boldsymbol{X})$ as the polynomial consisting of all terms of degree at most $s$ with coefficient $1$, bounds the number of terms by $\binom{dn + s}{s} \le (dn + 1)^s$, and displays $14$ non-constant terms for $d = n = s = 2$.
   - **Clarification**: Including the degree-$0$ constant term $1 = \prod_{i, j} x_{ij}^0$ gives $\binom{2 \cdot 2 + 2}{2} = 15$ terms, whereas omitting the constant term gives the $14$ displayed terms; both $14$ and $15$ satisfy $\le \binom{dn + s}{s} \le (dn + 1)^s = 25$, so the approximation error bound $(8(dn + 1))^s N^{-L} = 1600 N^{-L}$ holds in both cases.
   - **Formalization**: `Papers/arxiv-2502.11467/UniversalApprox.lean` formalizes both `ex1Poly` (all terms of degree $\le s$, with `evalMatrixPoly_ex1Poly_onesMatrix` proving $f_1(\boldsymbol{1}_{d \times n}) = \binom{dn + s}{s} \le (dn + 1)^s$ and `exists_transformer_approx_ex1Poly`) and `ex1NonConstPoly` (all terms of degree $1 \le \deg \le s$, with `ex1NonConstPoly_d2_n2_s2_eval` proving the exact $14$-term expansion and `exists_transformer_approx_ex1NonConstPoly`).

## Module Map

- `Papers/arxiv-2502.11467.lean` — Root umbrella importing all 12 paper modules.
- `Papers/arxiv-2502.11467/Defs.lean` — Notation (Section 1.3) and combinatorial bounds (Appendix A Lemmas 1–2).
- `Papers/arxiv-2502.11467/Transformer.lean` — ReLU FNN and Transformer definitions (Section 2.1 Definitions 1–2), `HasBoundedHiddenDim`, `HasAtMostOneAttnLayer`, `paramCount`, and `signedError`.
- `Papers/arxiv-2502.11467/FNNToTransformer.lean` — ReLU FNN-to-Transformer realization (Section 5.1 & Appendix C Lemma 5).
- `Papers/arxiv-2502.11467/SymmetricPolynomials.lean` — Vector and matrix column-symmetric polynomials (Section 2.2 Definitions 3–4), $L^\infty$ norm identity (Section 3), monomial column-symmetric polynomials (Section 4.1 Definitions 5–6, Examples 3–4), and recursive product identity (Section 7 Lemma 6).
- `Papers/arxiv-2502.11467/BasisExpansion.lean` — Rank-$r$ multi-index tuple counting bounds (Section 7.1) and basis expansion (Appendix A Lemma 3 & Section 8).
- `Papers/arxiv-2502.11467/SawtoothApprox.lean` — Sawtooth functions, dyadic shift identity (Appendix B Lemma 4), quadratic and product approximations (Sections 5.1–5.3 Lemma 7), Figures 5–6 ReLU FNNs (`approxSqFNN`, `approxMulRawFNN`), and Lemma 5 width-$12N$ depth-$L$ realization.
- `Papers/arxiv-2502.11467/InPlaceStages.lean` — In-place $\mathrm{ReLU}$ and upper-capping Transformer stages.
- `Papers/arxiv-2502.11467/ParallelMulStage.lean` — Parallel depth-$L$ sawtooth multiplication and linear-readout stage with scratch reset.
- `Papers/arxiv-2502.11467/MonomialApprox.lean` — Column-wise monomial, rank-$1$, and recursive higher-rank approximations and uniform error bounds.
- `Papers/arxiv-2502.11467/MonomialNetwork.lean` — Column-wise monomial network $\mathrm{TF}_0$ (Section 4 Proposition 1).
- `Papers/arxiv-2502.11467/RankNetworks.lean` — Rank-$1$ single-attention network $\mathrm{TF}_1$ (Section 4.2 & Section 6 Proposition 2) and inductive higher-rank network $\mathrm{TF}_2$ (Section 4.2 & Section 7 Proposition 3).
- `Papers/arxiv-2502.11467/UniversalApprox.lean` — Composed network $\mathrm{TF}_1 \circ \mathrm{TF}_2$ with output feed-forward layer, main universal approximation theorem (Section 3 & Section 8 Theorem 1), and worked examples (Section 3.1 Examples 1–2).

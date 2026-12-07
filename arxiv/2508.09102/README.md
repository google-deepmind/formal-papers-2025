# Covariance as a commutator (`arXiv:2508.09102`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Covariance as a commutator* (`arXiv:2508.09102`, `math.ST`) by Carlos García Meixide.

## Formalization Notes

This document records three literal statement discrepancies identified during the Lean 4 formalization of Carlos García Meixide, *Covariance as a commutator* (`arXiv:2508.09102`, `arxiv.tex`), together with the corresponding counterexamples in `Papers/arxiv_2508_09102/Errata.lean` and the repaired formalization across `Papers/arxiv_2508_09102/`. All counterexamples and amended theorems are verified under **standard Lean axioms**.

### 1. Pointwise Multiplication Is Not Closed on $L^2(P)$ (`arxiv.tex:55, 93`)

- **Compiled source claim**: Section 1 (`arxiv.tex:55`) and Section 2 (`arxiv.tex:93`) introduce $H = L^2(P)$ and denote by $\otimes : H \times H \to H$ the pointwise product $(f, g) \mapsto fg$, and later evaluate $T(XY)$ and $(TX)(TY)$ as elements of $H$ for arbitrary $X, Y \in L^2(P)$.
- **Note**: On an unbounded probability space, $L^2(P)$ is not closed under pointwise multiplication, so $(f, g) \mapsto fg$ does not take values in $L^2(P)$ without stronger integrability (such as $X, Y \in L^4(P)$ or boundedness) or an $L^1(P)$ codomain for $P(XY)$.
- **Formal counterexample**: `Papers.arxiv_2508_09102.erratum_l2_not_closed_under_mul` constructs the geometric probability measure $P(\{n\}) = \frac{3}{4} \cdot 4^{-n}$ on $\mathbb{N}$ and the observable $X(n) = (3/2)^n$, proving $X \in L^2(P)$ while $X \cdot X \notin L^2(P)$.
- **Formal repair**:
  - In `HilbertDecomposition.lean`, `prop_cov_lp2` interprets $P(XY)$ via the $L^1(P)$ Bochner integral for all $X, Y \in L^2(P)$, `prop_prod_cent_ae` gives the almost-everywhere identity for all $X, Y \in L^2(P)$, and `prop_prod_cent_hilbert` takes values in $L^2(P)$ under $X, Y \in L^4(P)$.
  - In `PathwiseEIC.lean`, `DominatedEIC.lean`, `CommutatorAlgebra.lean`, and `JacobiIdentity.lean`, all $L^2(P)$-valued operator identities are established in full both for bounded measurable observables on `probMeasureModel 𝒳` and for arbitrary $X, Y \in L^4(P)$ on `dominatedBoundedModel P`, alongside the pointwise a.e. Jacobi identity `thm_jacobi_ae` for arbitrary $X, Y \in L^2(P)$.

### 2. Quotient Descent for Literal $T_H = \mathrm{Id}_H - \eta \circ P$ (`arxiv.tex:120–129`)

- **Compiled source claim**: In Remark 1 ("Parameters as quotient classes", `arxiv.tex:120–129`), $H / \ker P \simeq \eta(\mathbb{R})$ is formed by identifying $X \sim Y \iff X - Y \in \ker P$, and the centering operator is defined on equivalence classes by $T([X]) := X - PX$, yielding $T(X) = T(PX)$.
- **Note**: For the literal Hilbert-space linear operator $T_H = \mathrm{Id}_H - \eta \circ P : L^2(P) \to L^2(P)$, $X$ and $\eta(PX)$ represent the same class in $H / \ker P$, yet $T_H(\eta(PX)) = 0$ whereas $T_H(X) \neq 0$ whenever $X$ is non-constant a.e. Hence $X \mapsto T_H(X)$ does not factor through $H / \ker P$.
- **Formal counterexample**: `Papers.arxiv_2508_09102.erratum_remark_quotient_not_wellDefined` proves on the symmetric Bernoulli law `symmBoolProb` on `Bool` (`errata_nonvacuity_symmBernoulli`) that `[boolVarX] = [eta (expFunctional boolVarX)]` in $H / \ker P$, `centerOp symmBoolProb boolVarX ≠ centerOp symmBoolProb (eta ...)`, and no map $T_{\mathrm{quot}} : (H / \ker P) \to H$ agrees with `centerOp` on representatives.
- **Formal repair**: Distinguishing Hilbert-space centering `centerOp` ($T_H$ on random variables $L^2(P)$) from pathwise efficient-influence-curve differentiation `totalCenterOp` ($T_{\mathrm{EIC}}$ on functionals $Q \mapsto \mathbb{E}_Q[F(Q)]$) resolves Remark 1 cleanly: `totalCenterOp_constRV_eq_etaOp_expOp` proves $T_{\mathrm{EIC}}(X) = T_{\mathrm{EIC}}(\eta(P X))$ because both differentiate $Q \mapsto \mathbb{E}_Q[X]$, and `scalarCanonicalGradient_centered_sq_mean_eq_var_dominated` establishes the quotient invariance in Example 1 ("Variance", `arxiv.tex:150`).

### 3. Literal $T_H(\eta(c)) = 0$ Refutes Literal Hilbert Readings of Proposition 4, Corollary 1, Corollary 2, and Lemma 1 (`arxiv.tex:203–251`)

- **Compiled source claim**: Under the identification $T(X) = T(PX)$, Proposition 4 (`arxiv.tex:207`) asserts $[T, P](X, Y) = (T(PX), T(PY)) = (X - \mu_X, Y - \mu_Y)$; Corollary 1 (`arxiv.tex:219`) asserts $T(PX)T(PY) + T(PX\,PY) = T(P(XY)) + \mathrm{Cov}_P(X, Y)$; Corollary 2 (`arxiv.tex:229`) asserts $T(PX)T(PY) = T(\mathrm{Cov}_P(X, Y)) + \mathrm{Cov}_P(X, Y)$; and Lemma 1 line 2 (`arxiv.tex:248`) evaluates $[P, [\otimes, T]](X, Y) = \mathrm{Cov}_P(X, Y) - (TX)(TY) + T(PX\,PY)$ using $M(\eta(\ell x), \eta(\ell y))$ from `arxiv.tex:159`.
- **Note**: Whenever $T$ is interpreted literally as the Hilbert linear operator $T_H = \mathrm{Id}_H - \eta \circ P$ acting on constants $\eta(c) \in \eta(\mathbb{R})$, one has $T_H(\eta(c)) = 0$. Consequently $[T_H, P](X, Y) = (0, 0)$, the LHS of the first two corollaries vanishes while the RHS equals $\eta(\mathrm{Cov}_P(X, Y))$, and $[P, [\otimes, T_H]](X, Y) = \eta(\mathrm{Cov}_P(X, Y))$ differs from the claimed expression by $(T_H X)(T_H Y)$ (while the literal Jacobi sum in `thm_jacobi_literal` collapses trivially as $-\eta(\mathrm{Cov}) + \eta(\mathrm{Cov}) + 0 = 0$).
- **Formal counterexamples**: On `symmBoolProb` with `boolVarX` and `boolVarY` (`cov_boolVarXY = 1`), `Papers/arxiv_2508_09102/Errata.lean` proves:
  - `Papers.arxiv_2508_09102.erratum_prop_cent_exp_literal` (Proposition 4, `arxiv.tex:203–209`)
  - `Papers.arxiv_2508_09102.erratum_cor_leibniz_literal` (Corollary 1, `arxiv.tex:218–220`)
  - `Papers.arxiv_2508_09102.erratum_cor_cov_literal` (Corollary 2, `arxiv.tex:228–230`)
  - `Papers.arxiv_2508_09102.erratum_lem_pieces_literal` (Lemma 1, `arxiv.tex:242–251`)
- **Formal repair**: Interpreting $T$ as the pathwise EIC operator `totalCenterOp` on observable functionals $F : \mathrm{Measure}\,\mathcal{X} \to \mathcal{X} \to \mathbb{R}$ gives the exact Leibniz rule for `etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)` and proves every downstream result faithfully on both `probMeasureModel 𝒳` and `dominatedBoundedModel P`: `prop_cent_exp_*`, `cor_leibniz_*`, `cor_cov_*`, `lem_pieces_*`, and `thm_jacobi_*`, with `nonvacuity_jacobi_symmBernoulli` confirming that all three nested commutators are simultaneously nonzero and sum to zero.

## Source & Attribution

- **Title**: *Covariance as a commutator*
- **Author(s)**: Carlos García Meixide
- **Copyright**: Copyright © 2025 Carlos García Meixide (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09102 (`arXiv:2508.09102v1`); arXiv math.ST (2025-08-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem and counterexample in `Papers.arxiv_2508_09102` is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external axioms.

All compiled definitions, propositions, examples, corollaries, lemmas, and the Jacobi identity in `arxiv.tex` (Sections 1–3; Section 4 is prose discussion) are formalized. Three literal statement discrepancies in the manuscript—pointwise multiplicative non-closure of $L^2(P)$, failure of quotient descent for literal Hilbert centering $T_H = \mathrm{Id}_H - \eta \circ P$, and vanishing of $T_H(\eta(c))$ on embedded scalar parameters—are proved as explicit counterexamples in `Papers/arxiv_2508_09102/Errata.lean` (documented in `## Formalization Notes`) and repaired via pathwise efficient-influence-curve differentiation (`HasPathwiseDerivativeAt` / `canonicalGradient`) in two settings:

1. **Bounded measurable observables** on the full nonparametric model `probMeasureModel 𝒳`.
2. **General $L^4(P)$ (and $L^2(P)$) observables** on the dominated bounded-likelihood model `dominatedBoundedModel P` (and almost-everywhere $L^2(P)$ for `thm_jacobi_ae`).

## Module Map

- `Papers/arxiv_2508_09102.lean` — Top-level entry module exporting all submodules in `Papers.arxiv_2508_09102`.
- `Papers/arxiv_2508_09102/HilbertDecomposition.lean` — Hilbert-space operators `oneLp`, `eta`, `expFunctional`, `centerOp`, orthogonal decomposition `prop_decomposition_*`, quotient isomorphisms `paramQuotientEquiv*`, $L^2(P)$ covariance commutator `prop_cov_lp2`, product–centering commutator `prop_prod_cent_ae` / `prop_prod_cent_hilbert`, and literal collapse `thm_jacobi_literal`.
- `Papers/arxiv_2508_09102/Errata.lean` — Explicit counterexamples (`erratum_l2_not_closed_under_mul`, `erratum_remark_quotient_not_wellDefined`, `erratum_prop_cent_exp_literal`, `erratum_cor_leibniz_literal`, `erratum_cor_cov_literal`, `erratum_lem_pieces_literal`) and the non-degenerate Bernoulli law `symmBoolProb` (`errata_nonvacuity_symmBernoulli`).
- `Papers/arxiv_2508_09102/PathwiseEIC.lean` — Scalar canonical gradient bridge `scalarFun1` / `scalarCanonicalGradient`, algebraic pathwise differentiation rules (linearity and the Leibniz rule `tendsto_diff_quot_mul`), and nonparametric EIC formulas for means, second moments, variance, products of means, and covariance on `probMeasureModel 𝒳`.
- `Papers/arxiv_2508_09102/DominatedModel.lean` — The dominated bounded-likelihood model `dominatedBoundedModel P` and proof that its tangent space `semiparametricTangentSpace (dominatedBoundedModel P) P` equals all of `zeroMeanL2 P`.
- `Papers/arxiv_2508_09102/DominatedEIC.lean` — Dominated-convergence pathwise derivative of the mean functional (`tendsto_mean_diff_quot_dominated`) and explicit EIC formulas for general $L^2(P)$ / $L^4(P)$ observables, including variance and covariance.
- `Papers/arxiv_2508_09102/CommutatorAlgebra.lean` — Functional statistical operators (`constRV`, `etaOp`, `expOp`, `mulOp`, `totalCenterOp`), resolution `totalCenterOp_constRV_eq_etaOp_expOp`, functional commutators (`commExpMul`, `commMulCenterFun`, `commMulCenterLp`, `commCenterExp`), and amended versions of Proposition 2, Proposition 3, Proposition 4, Corollary 1, and Corollary 2 in both models.
- `Papers/arxiv_2508_09102/JacobiIdentity.lean` — Nested commutators (`nestedCommCenterExpMul`, `nestedCommExpMulCenter`, `nestedCommMulCenterExp`), Lemma 1 (`lem_pieces_probMeasureModel`, `lem_pieces_dominated`), Theorem 1 (`thm_jacobi_probMeasureModel`, `thm_jacobi_dominated`, `thm_jacobi_ae`), and joint non-vacuity witnesses (`nonvacuity_jacobi_symmBernoulli`, `nonvacuity_var_fin3`).

## Source Mapping (`arxiv.tex`)

| Paper item | Line(s) | Lean declaration(s) |
|:--- |:--- |:--- |
| Proposition 1 (Hilbert decomposition) | `L95–L109` | `prop_decomposition_orthogonal`, `prop_decomposition_isCompl`, `prop_decomposition_unique`, `expFunctional_eq_inner_one` |
| Remark 1 (Parameters as quotient classes) | `L111–L130` | `paramQuotientEquiv`, `paramQuotientEquivReal`, `quotient_mk_eq_eta_expFunctional`, `totalCenterOp_constRV_eq_etaOp_expOp` (and `erratum_remark_quotient_not_wellDefined`) |
| Example 1 (Variance) | `L133–L151` | `scalarCanonicalGradient_sq_mean_*`, `scalarCanonicalGradient_mean_sq_*`, `scalarCanonicalGradient_var_*`, `scalarCanonicalGradient_centered_sq_mean_eq_var_dominated`, `nonvacuity_var_fin3` |
| Definition 1 (Commutators) and $PT = 0$ | `L163–L173` | `commExpMul`, `commMulCenterFun`, `commMulCenterLp`, `commCenterExp`, `expFunctional_centerOp`, `expFunctional_totalCenterOp_eq_zero` |
| Proposition 2 (Covariance as a commutator) | `L176–L186` | `prop_cov_lp2`, `prop_cov_functional` |
| Proposition 3 (Product–centering commutator) | `L190–L200` | `prop_prod_cent_ae`, `prop_prod_cent_hilbert`, `prop_prod_cent_probMeasureModel`, `prop_prod_cent_dominated` |
| Proposition 4 (Centering–expectation commutator) | `L203–L213` | `prop_cent_exp_probMeasureModel`, `prop_cent_exp_dominated` (and `erratum_prop_cent_exp_literal`) |
| Corollary 1 (Leibniz corollary) | `L218–L225` | `cor_leibniz_probMeasureModel`, `cor_leibniz_dominated` (and `erratum_cor_leibniz_literal`) |
| Corollary 2 (Covariance EIC corollary) | `L228–L236` | `cor_cov_probMeasureModel`, `cor_cov_dominated`, `totalCenterOp_cov_eq_sub_*`, `scalarCanonicalGradient_cov_*` (and `erratum_cor_cov_literal`) |
| Lemma 1 (Nested brackets) | `L242–L251` | `lem_pieces_probMeasureModel`, `lem_pieces_dominated` (and `erratum_lem_pieces_literal`) |
| Theorem 1 (Jacobi identity) | `L254–L260` | `thm_jacobi_probMeasureModel`, `thm_jacobi_dominated`, `thm_jacobi_ae`, `nonvacuity_jacobi_symmBernoulli` |

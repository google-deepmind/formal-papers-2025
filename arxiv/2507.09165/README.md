# Factorization-free Orthogonal Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations and algorithms of Kang, Han, Groudiev, and Yang (`arXiv:2507.09165`, 2025), verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. All declarations live inside `namespace Papers.arxiv_2507_09165` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.SymmFrobenius`, `ProperCone.psdCone`, `IsHermitian`, `cfc`, `Polynomial.IsOdd`, `Polynomial.degreeLE`, `Lagrange.interpolate`).

## Formalization Notes

### 1. Sign of the Eigenvalue-Feasibility Terms in the KKT Residual (`sections/evaluation.tex`, lines 107–115)

- **Source location**: `sections/evaluation.tex`, lines 107–115 (`arXiv:2507.09165`).
- **Literal source formula**:
  $$\eta := \max \left\{
      \frac{\lVert \mathcal{A} X - b \rVert_2}{1 + \lVert b \rVert_2},\;
      \frac{\lVert \mathcal{A}^* y + S - C \rVert_{\mathrm{F}}}{1 + \lVert C \rVert_{\mathrm{F}}},\;
      \frac{\lvert \langle C, X \rangle - b^\top y \rvert}{1 + \lvert \langle C, X \rangle \rvert + \lvert b^\top y \rvert},\;
      \frac{\min\{0, \lambda_{\min}(X)\}}{1 + \lVert b \rVert_2},\;
      \frac{\min\{0, \lambda_{\min}(S)\}}{1 + \lVert C \rVert_{\mathrm{F}}}
  \right\}.$$
- **Note**: The first three arguments of the outer $\max$ are always nonnegative, whereas the fourth and fifth arguments $\frac{\min\{0, \lambda_{\min}(X)\}}{1 + \lVert b \rVert_2}$ and $\frac{\min\{0, \lambda_{\min}(S)\}}{1 + \lVert C \rVert_{\mathrm{F}}}$ are always nonpositive. As written, the outer $\max$ absorbs both eigenvalue terms into the nonnegative residual surrogate (`literalKktResidual_eq_etaSurrogate` in [AdmmKkt.lean](Papers/arxiv_2507_09165/AdmmKkt.lean)), so $\eta = 0$ can occur even when $X$ or $S$ has strictly negative eigenvalues.
- **Compiling Lean counterexample**: `Papers.arxiv_2507_09165.literalKktResidual_indefinite_fin_two_counterexample` in [AdmmKkt.lean](Papers/arxiv_2507_09165/AdmmKkt.lean) constructs an SDP instance with $n = 2$, $m = 1$, linearly independent $A_0 = I_2$, $b = 0$, $C = I_2$, and the indefinite triple $X = \mathrm{diag}(1, -1)$, $y = 1$, $S = 0$, verifying:
  - $\mathcal{A} X = b$, $\mathcal{A}^* y + S = C$, and $\langle C, X \rangle - b^\top y = 0$;
  - $X \notin \mathbb{S}^2_+$ and `¬ IsSdpKkt A b C X y S`;
  - `literalKktResidual A b C X y S = 0`, whereas the intended nonnegative violation residual `kktResidual A b C X y S` equals `1`.
- **Amended formalization**: `Papers.arxiv_2507_09165.kktResidual` in [AdmmKkt.lean](Papers/arxiv_2507_09165/AdmmKkt.lean) replaces $\min\{0, \lambda_{\min}(\cdot)\}$ by $\max\{0, -\lambda_{\min}(\cdot)\} = \lvert \min\{0, \lambda_{\min}(\cdot)\} \rvert$, and `Papers.arxiv_2507_09165.kktResidual_eq_zero_iff_isSdpKkt` proves that `kktResidual A b C X y S = 0 ↔ IsSdpKkt A b C X y S`.

## Source & Attribution

- **Title**: *Factorization-free Orthogonal Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering*
- **Author(s)**: Shucheng Kang, Haoyu Han, Antoine Groudiev, Heng Yang
- **Copyright**: Copyright © 2025 Shucheng Kang, Haoyu Han, Antoine Groudiev, Heng Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09165 (`arXiv:2507.09165v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Boundaries

- **Formalized under standard Lean axioms**:
  - Spectral orthogonal projection onto the PSD cone (`psdConeProj`), equivalence with `(ProperCone.psdCone n).proj` and `cfc frelu`, Higham's Frobenius argmin/uniqueness, spectral diagonalization formulas, the matrix-sign identity $\frac{1}{2} X (I + \mathrm{sign}(X))$, rescaled matrix filtering bounds, and Bernstein's $\Omega(1/d)$ lower bound for `frelu` on $[-1, 1]$.
  - Odd polynomial Haar space `oddDegreeLE d` on `Polynomial.IsOdd`, de la Vallée Poussin lower bound, odd Chebyshev alternation characterization, global uniqueness of `bestOddApproximant`, and the odd Remez reference system with interlacing residual roots, Step 3 subinterval signed-extremum selection, and single-point / multipoint exchange monotonicity (Appendix A).
  - Stage I sequential Remez (`seqRemezFilters`), interval-positivity and image invariants, and the full minimax optimality proof (Theorem 1).
  - Stage II composite ReLU objective `compReluLoss`, discretized grid error `gridUniformError`, explicit single- and half-precision quintic filters (Tables 1–2), damping schedules, and `3T + 1`-GEMM Paterson–Stockmeyer evaluation equivalence.
  - Parlett's Residual Norm Theorem, Theorem 2 spectral norm upper bound, Rayleigh-Ritz shift optimality, Algorithm 2 (`compositeFilterProj`), relative Frobenius error bounds, and concrete `Fin 2` non-vacuity / sharpness witnesses.
  - Frobenius symmetrization, primal–dual SDP formulation, Gram invertibility under linear independence, three-step ADMM fixed-point = KKT equivalence, approximate-projection perturbation bounds, KKT residual characterization, and a `Fin 2` counterexample documenting a sign discrepancy in the literal KKT residual display (`## Formalization Notes`).
- **Outside scope**: floating-point (`FP16`/`FP32`/`FP64`) IEEE rounding analysis, CUDA/GPU hardware timing benchmarks (B200/H100), numerical execution of Stage II non-convex gradient descent, and the empirical validity of 20-step Lanczos Ritz heuristics outside Theorem 2's closest-eigenvalue hypothesis.

## Module-to-Section Map

| Module | Paper Source | Key Declarations |
|:--- |:--- |:--- |
| [MatrixNorms.lean](Papers/arxiv_2507_09165/MatrixNorms.lean) | §1, §2.4 (`eq:comp:sign`) | `frelu`, `freluIcc`, `signPaper`, `frobNorm`, `l2OpNorm`, `infOpNorm`, norm equivalences, `cfc` bounds |
| [SpectralProjection.lean](Papers/arxiv_2507_09165/SpectralProjection.lean) | §1, §2 (`eq:intro:psdcone-proj`, `eq:matrix-sign`) | `psdConeProj`, `psdConeProj_argmin`, `psdConeProj_eq_half_mul_one_add_cfc_signPaper`, `compPolyList`, `compPolyList_isOdd`, Bernstein $\Omega(1/d)$ lower bound |
| [OddPolynomials.lean](Papers/arxiv_2507_09165/OddPolynomials.lean) | §2.1, App. A (`app:eq:minimax`) | `oddDegreeLE`, `oddDegreeLEEquivDegreeLT`, Haar uniqueness, `bestOddError`, odd de la Vallée Poussin, sign reduction |
| [OddAlternation.lean](Papers/arxiv_2507_09165/OddAlternation.lean) | App. A (`app:eq:minimax`, `thm:comp:minimax`) | `bestOddError_eq_norm_iff_isOddEquioscillatingOn`, `existsUnique_bestOddApproximant`, `bestOddApproximant` |
| [OddRemez.lean](Papers/arxiv_2507_09165/OddRemez.lean) | App. A (`app:alg:remez`), §2.1 | `oddRemezBarycentricWeight`, `existsUnique_oddRemezSystem`, `exists_oddRemez_roots`, `oddRemezSubinterval`, `exists_oddRemezMultipointStep`, `abs_oddRemezLevel_lt_of_multipoint_exchange`, `exists_oddRemezExchange_lt_abs`, `oddRemez_eq_bestOddApproximant_iff` |
| [SequentialRemez.lean](Papers/arxiv_2507_09165/SequentialRemez.lean) | §2.1 (`alg:comp:seq-remez`, `thm:comp:minimax`) | `bestOddApproximant_one_degOne`, `image_bestOddApproximant_one_eq_Icc`, `seqRemezFilters`, `compSignError_seqRemezFilters_le`, `compSignError_seqRemezFilters_eq_minimax` |
| [StageTwoFilters.lean](Papers/arxiv_2507_09165/StageTwoFilters.lean) | §2.2–2.4, Tables 1–2 | `compReluMinimaxError`, `compReluLoss`, `gridUniformError`, `stageOneSingleCoeffs`, `stageTwoSingleCoeffs`, `stageOneHalfCoeffs`, `stageTwoHalfCoeffs`, `evalCompositeOddDegFive`, `evalCompositeOddDegFiveDamped` |
| [ResidualBounds.lean](Papers/arxiv_2507_09165/ResidualBounds.lean) | §2.4 (`thm:comp:upper-bound`, `alg:comp:run-time`), §3.1 | `exists_abs_eigenvalues₀_sub_le_norm_sub_smul`, `l2OpNorm_le_sqrt_add_norm_sq_sub_smul`, `rayleighShift`, `ritzNormBound`, `compositeFilterProj`, `relFrobError_algorithmTwo_le` |
| [SdpSymmetrization.lean](Papers/arxiv_2507_09165/SdpSymmetrization.lean) | §3.1 (`A_sym`), §3.2 (`eq:exp:sdp`) | `symmetrize`, `frobenius_norm_sub_symmetrize_le`, `sdpForwardCLM`, `sdpGramMatrix`, `posDef_sdpGramMatrix_of_linearIndependent`, `IsSdpKkt` |
| [AdmmKkt.lean](Papers/arxiv_2507_09165/AdmmKkt.lean) | §3.2 (`eq:exp:admm-three-step`, `η`) | `admmStep`, `admmStep_fixedPoint_iff_isSdpKkt`, `admmFilterStep`, `abs_inner_admmFilterStep_le`, `kktResidual`, `literalKktResidual_indefinite_fin_two_counterexample` |

## Verification

Build the full target and audit axioms with:

```bash
lake build
lake exe axioms --module Papers.arxiv_2507_09165
```

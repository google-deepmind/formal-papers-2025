# Formalization of *Polynomial vector fields in $\mathbb{C}^\infty$ determining differentiation of hyperelliptic functions of any genus* (`arXiv:2512.14605`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: E. Yu. Bunkova, *Polynomial vector fields in $\mathbb{C}^\infty$ determining differentiation of hyperelliptic functions of any genus* (`arXiv:2512.14605`, `PolyVecFields.tex`).

None.

## Source & Attribution

- **Title**: *Polynomial vector fields in $\mathbb{C}^\infty$ determining differentiation of hyperelliptic functions of any genus*
- **Author(s)**: E. Yu. Bunkova
- **Copyright**: Copyright © 2025 E. Yu. Bunkova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14605 (`arXiv:2512.14605v1`); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, explicit operator identities, and both main theorems of E. Yu. Bunkova's paper `arXiv:2512.14605` (`PolyVecFields.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Direct-limit space $\mathbb{C}^\infty = \lim_{\rightarrow} \mathbb{C}^{3g}$ and polynomial vector fields** (`DirectLimitSpace.lean`, `Defs.lean`, `Commutator.lean`): models the finite-dimensional stages $\mathbb{C}^{3g}$, their zero-padding inclusions, the direct-limit space $\mathbb{C}^\infty$ equipped with its final (direct limit) topology, continuous polynomial evaluation, the derivations $\mathcal{D}_k$ ($k$ odd) on $R[b_{i,2j-1}]$ and in `TauCeti.derivationLieAlgebra`, stage ideal stabilization, and the resulting continuous polynomial vector fields on $\mathbb{C}^\infty$ and $\mathbb{C}^{3g}$.
2. **Commutativity of the operators $\mathcal{D}_k$** (`Commutator.lean`, Theorem `\label{comthm}`): proves $[\mathcal{D}_1, \mathcal{D}_k] = 0$, the cubic double-sum symmetries, and $[\mathcal{D}_k, \mathcal{D}_l] = 0$ for all odd natural numbers $k, l$ over any commutative ring $R$ (and specialized to $\mathbb{C}$), together with commutation of directional derivatives along the corresponding polynomial vector fields on $\mathbb{C}^\infty$ and $\mathbb{C}^{3g}$.
3. **Annihilation of the invariant polynomials $\lambda_{2j+2}$** (`Invariants.lean`, Theorem `\label{invthm}`): constructs the formal Laurent generating series ${\bf b}_1(\xi), {\bf b}_2(\xi), {\bf b}_3(\xi)$ and ${\bf m}(\xi) = \xi^{-1} + \sum_{j=1}^\infty \lambda_{2j+2} \xi^j$, proves the defining generating relation and uniqueness of $\lambda_{2j+2}$, lifts $\mathcal{D}_k$ coefficientwise via `LaurentSeries.coeffDerivation`, and proves $\mathcal{D}_k({\bf m}(\xi)) = 0$ and $\mathcal{D}_k(\lambda_{2j+2}) = 0$ for all odd $k$ and $j \ge 1$ over any commutative $\mathbb{Q}$-algebra $R$ (and $4 \lambda_{2j+2}$ over any commutative ring $R$), together with vanishing directional derivatives along the polynomial vector fields and explicit formulas for $\lambda_4$ and $\lambda_6$ over $\mathbb{C}$.

The paper uses the convention $\mathbb{N} = \{1, 2, \dots\}$ for the summation index $j$ in ${\bf m}(\xi) = \xi^{-1} + \sum_{j=1}^\infty \lambda_{2j+2} \xi^j$; in Lean this is expressed explicitly with `j : ℕ` and `hj : 0 < j`.

## Module Structure & Source Mapping

All paper declarations live inside `namespace Papers.arxiv_2512_14605` and are re-exported by `Papers/arxiv_2512_14605.lean`.

| Paper section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1: $\mathbb{C}^\infty = \lim_{\rightarrow} \mathbb{C}^{3g}$ and direct limit topology | `Papers/arxiv_2512_14605/DirectLimitSpace.lean` | `C3`, `transitionMap`, `CInf`, `stageIncl`, `stageTrunc`, `continuous_iff_continuous_comp_stageIncl`, `isClosedEmbedding_stageIncl`, `evalCInf`, `continuous_evalCInf`, `vectorFieldStage`, `vectorField`, `continuous_vectorField`, `hasDerivAt_evalCInf_vectorField` |
| Section 1 (`\eqref{D1}`–`\eqref{D3}`) & Section 2 (`\eqref{D4}`–`\eqref{D5}`): coordinates & derivations $\mathcal{D}_k$ | `Papers/arxiv_2512_14605/Defs.lean` | `Coord`, `CoordPoly`, `bGen`, `bOdd`, `derivOne`, `derivMode`, `derivOp`, `derivOpLie`, `derivOne_bOdd_*`, `derivOp_bOdd_*`, `derivOp_bOdd_zero_one`, `derivOp_bOdd_one_one`, `stageIdeal`, `derivOp_mem_stageIdeal` |
| Section 2 (`\label{S1}`, `\eqref{D6}`–`\eqref{D12}`, Theorem `\label{comthm}`): $[\mathcal{D}_k, \mathcal{D}_l] = 0$ | `Papers/arxiv_2512_14605/Commutator.lean` | `polyVecFieldStage`, `polyVecField`, `continuous_polyVecField`, `derivOp_derivOne_bOdd_two`, `derivOne_derivOp_bOdd_two`, `commutator_derivOne_derivOp`, `doubleSumExpr_symm`, `doubleSum_D11_symm`, `doubleSum_D12_symm`, `commutator_derivMode`, `comthm`, `comthm_complex`, `commutator_derivOpLie`, `evalCInf_commutator_polyVecField`, `evalC3_commutator_polyVecFieldStage` |
| Section 1 (`\eqref{L1}`) & Section 3 (`\label{S2}`, `\eqref{U1}`–`\eqref{U3}`, Theorem `\label{invthm}`): $\mathcal{D}_k(\lambda_{2j+2}) = 0$ | `Papers/arxiv_2512_14605/Invariants.lean` | `SeriesPoly`, `bSeries`, `genRelRHS`, `fourLambdaPoly`, `lambdaPoly`, `mSeries`, `four_mul_mSeries_eq`, `lambdaPoly_unique`, `seriesDerivOne_bSeries_*`, `seriesDerivMode_bSeries_*`, `seriesDerivOp_mSeries`, `invthm`, `invthm_complex`, `invthm_fourLambda`, `hasDerivAt_evalCInf_lambdaPoly`, `hasDerivAt_evalC3_lambdaPoly`, `lambdaPoly_one_complex`, `lambdaPoly_two_complex` |

## Supporting Library Module

* `PaperLib.RingTheory.LaurentSeries.CoeffDerivation` (`PaperLib/RingTheory/LaurentSeries/CoeffDerivation.lean`): paper-independent coefficientwise lifts `HahnSeries.coeffDerivation`, `PowerSeries.coeffDerivation`, and `LaurentSeries.coeffDerivation` of `R`-derivations together with their Lie algebra homomorphisms.

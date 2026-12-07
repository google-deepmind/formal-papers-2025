# Multiplicative Operators on Analytic Function Spaces (`arXiv:2512.05798v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of **Kanha Behera, Junming Liu, and P. Muthukumar**,
*"Multiplicative operators on analytic function spaces"*, `arXiv:2512.05798v1` (submitted
2025-12-05).

## Formalization Notes

The notes below record one statement discrepancy identified while formalizing
Kanha Behera, Junming Liu, and P. Muthukumar, *"Multiplicative operators on analytic function
spaces"*, `arXiv:2512.05798v1` (`Multiplicative_operators_5-12-2025.tex`).

### 1. Section 6, Theorem 6.1 (`\label{Aconjugcompop}`, lines 730–775) — Nonzero Hypothesis `g ≠ 0`

- **Source location (`arXiv:2512.05798v1`)**: `Multiplicative_operators_5-12-2025.tex`, Section 6,
  Theorem 6.1 (`\label{Aconjugcompop}`, lines 730–741; proof on lines 742–775).
- **Source statement**: Condition (ii) of Theorem 6.1 asks that "there exists $g \in \mathcal{A}$
  and a univalent function $\psi$ analytic on $\mathbb{D}$ such that $\psi g \in \mathcal{A}$",
  without requiring $g \neq 0$.
- **Mathematical note**: Without $g \neq 0$, taking $g = 0$ and $\psi(z) = z$ satisfies condition
  (ii) automatically on every normed space $\mathcal{A}$ of analytic functions on $\mathbb{D}$
  (since $\psi g = 0 \in \mathcal{A}$). In the proof on lines 763–765, $(\psi \circ \varphi)$ is
  recovered on $\mathbb{D} \setminus S$ by dividing $(\psi \circ \varphi)(g \circ \varphi)$ by
  $g \circ \varphi$, which requires $g \circ \varphi \not\equiv 0$ (and when $T g = 0$, $g \neq 0$
  ensures that the zero set of $g$ in $\mathbb{D}$ is countable so that every $T f$ has countable
  range on $\mathbb{D}$ and is therefore constant).
- **Formalized counterexample**: In `Papers/arxiv_2512_05798/GeneralSetting.lean`, let
  `EvenHInftySubspace` be the closed Banach subspace of even bounded analytic functions
  $f \in H^\infty(\mathbb{D})$ satisfying $f(-z) = f(z)$ for all $z \in \mathbb{D}$ (containing all
  even monomials $z^{2n}$), and let `evenShiftOp` be the bounded linear operator of norm at most $1$
  given by
  $$(T f)(z) = f\!\left(\sqrt{\frac{z^2 - 1/4}{2}}\right), \qquad z \in \mathbb{D}.$$
  Because $f$ is even, $T f$ is well-defined, bounded, even, and holomorphic across $\mathbb{D}$,
  all point evaluations $K_x$ ($x \in \mathbb{D}$) are continuous, condition (ii) without $g \neq 0$
  holds via $g = 0$ and $\psi(z) = z$, and $T^* K_x = K_{w_x}$ for every $x \in \mathbb{D}$ (with
  exceptional set $S = \emptyset$ and $w_x = ((x^2 - 1/4)/2)^{1/2} \in \mathbb{D}$). Nevertheless,
  `not_isCompositionOp_evenShiftOp` and `exists_counterexample_aconjugcompop_zero_g` prove that $T$
  is not a composition operator $C_\varphi$: testing on $f_2(z) = z^2$ would force
  $\varphi(z)^2 = (z^2 - 1/4)/2$ on $\mathbb{D}$, whose right-hand side has a simple zero at
  $z = 1/2 \in \mathbb{D}$.
- **Amended statement and downstream impact**: Adding `g ≠ 0` to condition (ii) yields the
  equivalence `Papers.arxiv_2512_05798.isCompositionOp_iff_dual_maps_eval_outside_countable` in
  full generality (covering both $T g \neq 0$ and $T g = 0$). All subsequent results in Section 6
  (Proposition 6.7 `\label{subspalgcons}`, Corollary 6.8 `\label{almultopsubsp}`, and Remark 6.9
  `\label{remonCowen}`) hold unchanged: in Corollary 6.8, any nonzero operator $T \neq 0$ on
  $\psi \mathcal{A}$ supplies an element $u \in \psi \mathcal{A}$ with $T u \neq 0$, hence $u \neq 0$
  with $z u \in \psi \mathcal{A}$.

## Source & Attribution

- **Title**: *Multiplicative operators on analytic function spaces*
- **Author(s)**: Kanha Behera, Junming Liu, P. Muthukumar
- **Copyright**: Copyright © 2025 Kanha Behera, Junming Liu, P. Muthukumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05798 (`arXiv:2512.05798v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks across
Sections 1–7 of `arXiv:2512.05798v1` (`Multiplicative_operators_5-12-2025.tex`)
are formalized inside `namespace Papers.arxiv_2512_05798` and exported through
`Papers/arxiv_2512_05798.lean`. Every declaration is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms,
and zero unproved conjecture hypotheses.

One statement discrepancy in Section 6, Theorem 6.1 — making $g \neq 0$
explicit in condition (ii), accompanied by a counterexample on the Banach space of even functions in
$H^\infty(\mathbb{D})$ when $g = 0$ is permitted — is documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section & Source Labels | Lean Module(s) | Key Formalized Results |
|:--- |:--- |:--- |
| **Section 1: Introduction** | `Basic.lean` | `IsAnalyticSelfMap`, `IsAnalyticDiskSpace`, `IsAlmostMultiplicative`, `IsAlmostMultiplicativeFunctional`, `IsCompositionOp`, `IsCompositionOp.isAlmostMultiplicative`, `map_const_one_eq`, `apply_eval_polynomial_of_isAlmostMultiplicative` |
| **Section 2: Revisiting Schwartz's result** | `HardyAndDiskAlgebra.lean` | `exists_multiplicative_not_compOp_hInfty_of_mem_sphere`, `exists_multiplicative_not_compOp_hInfty`, `eq_hInftyCompOp_of_multiplicative`, `multiplicative_diskAlgebra_dichotomy`, `memDiskHardySpace_diskLogOneSub`, `tendsto_hardyLogTaylorPoly`, `isAlmostMultiplicative_iff_isCompositionOp_diskHardySpace`, `isAlmostMultiplicative_iff_exists_compOp_diskHardySpace` |
| **Section 3: Multiplicative operators on $B_p$** | `Basic.lean`, `BesovCore.lean`, `BesovOne.lean`, `BesovBoundary.lean`, `ClassicalSpaces.lean` | `isAlmostMultiplicative_iff_isCompositionOp_of_dense_polynomials`, `AnalyticBesovSpace`, `AnalyticBesovOneSpace`, `AnalyticBesovSpace.toBlochCLM`, `AnalyticBesovSpace.norm_monomial_div_rpow_eq_beta`, `AnalyticBesovSpace.exists_poly_seq_besov_norm_bdd_eval_unbounded`, `isAlmostMultiplicative_iff_isCompositionOp_analyticBesovSpace` |
| **Section 4: Multiplicative operators on $\mathcal{B}$** | `BlochSpaceCore.lean`, `LittleBlochCore.lean`, `ClassicalSpaces.lean` | `LittleBlochSpace`, `dense_range_ofPolynomial_littleBloch`, `satisfiesLittleBloch_iff_forall_diskBlochCompOp`, `bddAbove_one_sub_sq_mul_norm_bloch`, `exists_bloch_sub_eq_mul_sub`, `isAlmostMultiplicative_iff_exists_littleBlochCompOp`, `isAlmostMultiplicative_iff_isCompositionOp_diskBlochSpace` |
| **Section 5: Multiplicative operators on $A^p_\alpha$** | `ClassicalSpaces.lean` | `norm_monomial_weightedBergman_rpow_eq_beta`, `integral_monomial_weightedBergman_rpow_eq_mul_beta`, `tendsto_norm_monomial_weightedBergman_atTop`, `isAlmostMultiplicative_iff_isCompositionOp_diskWeightedBergmanSpace`, `isAlmostMultiplicative_iff_exists_compOp_diskWeightedBergmanSpace` |
| **Section 6: General setting** | `Basic.lean`, `BesovCore.lean`, `ClassicalSpaces.lean`, `HardyAndDiskAlgebra.lean`, `GeneralSetting.lean` | `isCompositionOp_iff_dual_maps_eval_outside_countable`, `EvenHInftySubspace`, `exists_counterexample_aconjugcompop_zero_g`, `IsAlgebraicallyConsistent`, `AnalyticBesovSpace.integrable_besov_weight_norm_rpow`, `AnalyticBesovSpace.mem_besov_mul_of_isBoundedHolomorphicOn`, `MultiplierSubspace`, `isAlgebraicallyConsistent_multiplierSubspace`, `isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace`, `not_separatesPoints_multiplierSubspace_of_two_zeros`, `remark_cowen_twoZeroSymbol_hardy`, `remark_cowen_twoZeroSymbol_littleBloch`, `remark_cowen_twoZeroSymbol_analyticBesov`, `remark_cowen_twoZeroSymbol_weightedBergman` |
| **Section 7: Duhamel multiplicative operators** | `DuhamelCore.lean`, `Duhamel.lean` | `duhamelProduct`, `deriv_duhamelProduct_eq`, `norm_blochDuhamelMul_le`, `IsDuhamelBanachAlgebra`, `IsDuhamelMultiplicative`, `DuhamelBlochAlgebra`, `duhamelLittleBlochSubalgebra`, `isClosed_duhamelLittleBlochSubalgebra`, `DuhamelLittleBlochAlgebra`, `apply_zero_eq_zero_of_isDuhamelMultiplicative`, `not_isDuhamelMultiplicative_sq`, `isDuhamelMultiplicative_of_linear`, `isDuhamelMultiplicative_iff_exists_linear`, `isDuhamelMultiplicative_blochCompOp_iff`, `isDuhamelMultiplicative_littleBlochCompOp_iff` |

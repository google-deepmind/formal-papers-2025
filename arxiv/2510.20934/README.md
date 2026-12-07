# On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum (`arXiv:2510.20934v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum*
- **Author(s)**: Felipe Gonçalves, João Paulo Ferreira
- **Copyright**: Copyright © 2026 Felipe Gonçalves, João Paulo Ferreira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20934 (`arXiv:2510.20934v1`); DOI: https://doi.org/10.1112/mtk.70139; Mathematika (Rank #218)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This directory formalizes `SFE.tex` (`arXiv:2510.20934v1`) in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven
assumptions or custom axioms. All numerical inequalities for sextic radial Bessel integrals cited in
the paper as computer-algebra computations are proved in Lean by combining Grozev–Rahman cardinal
Bessel quadrature series, certified interval enclosures for Taylor/Hankel Bessel evaluations and
$J_1$ zeros, and explicit WKB, Riccati, and Virial oscillatory bounds.

### Source-to-Lean Correspondence (`SFE.tex`)

| Source item | LaTeX label | Lean declaration(s) (`namespace Papers.arxiv_2510_20934`) | Module |
|:--- |:--- |:--- |:--- |
| Optimal constant $C_{\mathrm{opt}}$ & Conjecture 1 | `\label{Conjecture}`, `\label{Inequalityofratios}` | `circleExtSharpConst`, `circleExtOptConst`, `circleFourierExt_one_ratio_eq`, `SharpCircleExtensionConjecture`, `sharpCircleExtensionConjecture_iff_horizon`, `circleExtOptConst_eq_of_conjecture` | `MainTheorem.lean` |
| Theorem 1 (sharp extension inequality & extremizers for $q > 3$) | `\label{Lacunarycaseq>3}`, `\label{SharpInequality}` | `sharp_circleFourierExt_lacunary`, `sharp_circleFourierExt_lacunary_ratio`, `sharp_circleFourierExt_geomSpec`, `exists_strict_sharp_circleFourierExt_lam4` | `MainTheorem.lean` |
| Sextic Bessel & Plancherel expansions | `\label{FormulaEmanuelDiogo}`, `\label{Norma}` | `MeasureTheory.integral_norm_pow_six_circleFourierExt_circleTrigPoly_eq_re_sum`, `MeasureTheory.integral_norm_sq_circleTrigPoly_cube` | `MainDecomp.lean` (via `PaperLib.Analysis.Fourier.CircleExtension.Expansion`) |
| Definition 2 ($P(3)$-sets, $P(3)$ points, exceptions) | `\label{DefP(3)set}` | `IsUniqueP3Point`, `IsTrivialP3Point`, `IsP3Point`, `IsP3Set`, `p3Points`, `p3Exceptions`, `isP3Point_iff_xor` | `Defs.lean` |
| Definition 3 ($P(2)$-sets & $P(2)$ property of $A_{\lambda, q}$) | `\label{DefP(2)set}` | `IsUniqueP2Point`, `IsTrivialP2Point`, `IsP2Point`, `IsP2Set`, `isP2Point_iff_xor`, `IsLacunaryThree`, `lacunarySpec`, `isP2Set_lacunarySpec` | `Defs.lean` |
| Lemma 4 (classification of $A_E^3$) | `\label{P3exceptions}`, `\label{DescriptionOfExceptions}` | `ExistsExceptionEqOne`, `ExistsExceptionEqTwo`, `p3Exceptions_nonempty_iff`, `mem_p3Exceptions_cases`, `mem_p3Exceptions_iff_exists_two_rep3` | `Exceptions.lean` |
| Example 5 ($A_4$ and $A_5$ exception sets) | Section 2 Example | `lam4`, `lam5`, `isLacunaryThree_lam4`, `isLacunaryThree_lam5`, `p3Exceptions_lam5`, `p3Exceptions_lam4` | `ExceptionStructure.lean` |
| Remark 6 (interval enclosure & repeated summand in $A_E^3$) | `\label{Nodoublerepetition}` | `exists_lt_abs_lt_of_mem_p3Exceptions`, `exists_not_nodup_of_mem_p3Exceptions` | `Exceptions.lean` |
| Lemma 7 (global lower bounds on $F(n_1, n_2, n_3)$) | `\label{BoundsforF}` | `sexticF_one_zero_zero`, `sexticF_zero_zero_gt_five`, `sexticF_zero_zero_ge_five`, `sexticF_zero_zero_eq_five_iff`, `sexticF_self_zero_gt_794`, `sexticF_self_zero_gt_108`, `sexticF_self_gt_32`, `sexticF_pair_gt_10`, `sexticF_pair_lacunary_gt_132`, `sexticF_distinct_gt_18`, `sexticF_distinct_lacunary_gt_21` | `SexticBounds.lean` |
| Lemma 8 (1001-node Grozev–Rahman quadrature error $< 10^{-2}$) | `\label{Lema8}` | `sexticQuadApprox`, `sexticDiag_sub_sexticQuadApprox_gt_zero`, `sexticDiag_sub_sexticQuadApprox_lt`, `sexticQuadApprox_gap_lt` | `QuadratureTail.lean` |
| Section 3 decomposition & Systems (7)–(11) | `\label{BoundforSe}`, `\label{Sistematrivial}`–`\label{System5}` | `basic_ineq_param`, `sum_triv_l6Term_le`, `sum_exc_l6Term_le`, `integral_norm_pow_six_circleFourierExt_circleTrigPoly_deficit_of_bounds`, `sexticFRequiredBounds_of_isLacunaryThree` | `MainDecompTriv.lean`, `MainDecompExc.lean`, `MainDecomp.lean`, `SexticBounds.lean` |

## Module Overview

- `Defs.lean`: Sumsets, unordered representations, $P(2)$/$P(3)$ sets and exceptions, and symmetric
  lacunary spectra $A_{\lambda, q}$ with constant $> 3$.
- `ExceptionCases.lean`, `Exceptions.lean`, `ExceptionStructure.lean`: Classification of $P(3)$
  exceptions $A_E^3$, the base-$4$/base-$5$ examples, and the structural partition
  $A_E^3 = A_1^3 \cup A_2^3$.
- `QuadratureTail.lean`: Definition of `sexticF` and `sexticQuadApprox`, and proof of the 1001-node
  quadrature error bound $0 < \mathcal{I}(k, m, n) - \widetilde{\mathcal{I}}(k, m, n) < 10^{-2}$
  for $\max\{k, m, n\} \le 532$.
- `BesselEval.lean`, `BesselCert.lean`, `SmallIntegrals.lean`, `QuadCertCheck.lean`,
  `QuadCertNodesA.lean`–`QuadCertNodesK.lean`, `QuadCert.lean`: Certified interval-arithmetic
  evaluation of $J_0$, $J_1$, $j_{1, r}$, forward recurrence / sub-turning Riccati nodal bounds, and
  verified quadrature sums up to order $64$.
- `SexticBounds.lean`: Proof of all five parts (a)–(e) of the global `sexticF` lower bounds across
  all orders in $\mathbb{N}^3$.
- `MainDecompHelpers.lean`, `MainDecompBuckets.lean`, `MainDecompTriv.lean`, `MainDecompExc.lean`,
  `MainDecomp.lean`: Section 3 decomposition of $S_{\mathrm{P}(3)} + S_E$ and quantitative
  trigonometric-polynomial spectral deficit bound.
- `MainTheorem.lean`: Formalization of the $d = 2$ sharp extension conjecture and proof of the main
  sharp extension inequality and constant-extremizer characterization via Fatou approximation.

# Projective Delineability for Single Cell Construction (`arXiv:2508.00512`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all
mathematical definitions, lemmas, theorems, and single-cell projection soundness results from
*Projective Delineability for Single Cell Construction* (`arXiv:2508.00512`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top
of `Mathlib` and `TauCeti`.

## Source & Attribution

- **Title**: *Projective Delineability for Single Cell Construction*
- **Author(s)**: Jasper Nalbach, Lucas Michel, Erika Ábrahám, Christopher W. Brown, James H. Davenport, Matthew England, Pierre Mathonet, Naïm Zénaïdi
- **Copyright**: Copyright (c) 2025 the author(s) (`\copyrightyear{2025}`)
- **Source**: https://arxiv.org/abs/2508.00512 (`arXiv:2508.00512v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All results are stated over `MvPolynomial (Fin (i + 1)) ℝ` (generalizing `ℚ[x₁, ..., x_{i+1}]`
and extending `i ∈ ℕ_{>0}` to all `i ∈ ℕ`, as well as omitting redundant `HasLevel` or
analytic-submanifold hypotheses wherever a theorem holds for arbitrary `p` or connected `R`)
using canonical upstream carriers:

- Real projective line `ℙ = ℝ ∪ {∞}` modeled by `OnePoint ℝ` with analytic charts
  `OnePoint.affineChart` and `OnePoint.invChart` from `Mathlib` and `TauCeti`.
- Connected and simply connected `d`-dimensional real-analytic submanifolds modeled by
  `TauCeti.IsAnalyticSubmanifold`, `IsConnected`, and `SimplyConnectedSpace`.
- Polynomial ambient order `MvPolynomial.orderAt`, sign-invariance `TauCeti.SignInvariant`,
  discriminant-order analytic delineation `TauCeti.exists_analytic_delineation_of_orderAt_discr_eq`,
  and resultant/Cauchy-integral root-cluster factorization from `Mathlib` and `TauCeti`.

The empirical benchmark study in Section 5 (`tbl:results`, `fig:evaluation`) is experimental and
contains no mathematical theorems.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2508_00512.lean](Papers/arxiv_2508_00512/) | Root export umbrella |
| [CyclicOrder.lean](Papers/arxiv_2508_00512/CyclicOrder.lean) | Cyclic ordering `[t₁, t₂, t₃]` / `[t₁, ..., t_k]` on `OnePoint ℝ`, topological openness/closure of cyclically ordered triples, connectedness permanence, and Lemma 4.1 (`thm:ordering:pdeltrans`) |
| [Defs.lean](Papers/arxiv_2508_00512/Defs.lean) | Last-variable polynomial views (`toLastVarPoly`, `fiberPoly`, `degLast`, `ldcfLast`, `discLast`, `resLast`, `coeffLast`), binary forms `homogenizeBinary`, projective roots and multiplicities, sections/sectors, `RealDelineation` (`def:delineability`), and `ProjDelineation` (`def:pdel`) |
| [SignInvariance.lean](Papers/arxiv_2508_00512/SignInvariance.lean) | Lemma 3.1 (`thm:del:pdel`), Lemma 3.2 (`thm:del:pdelopt`), Theorem 4.1 (`thm:invariant:pdel`), and Theorem 2.3 (`thm:invariant`) |
| [Delineability.lean](Papers/arxiv_2508_00512/Delineability.lean) | Shift-and-reverse projective coordinate chart `mobiusFromInv` / `shiftReversePoly`, Theorem 2.1 (`thm:delineable`), and Theorem 3.1 (`thm:pdel`) |
| [ResultantLifting.lean](Papers/arxiv_2508_00512/ResultantLifting.lean) | Resultant preservation under shift-and-reverse, analytic root-cluster factorization, Theorem 3.2 (`thm:ordering:pdel`), and Theorem 2.2 (`thm:irordering`) |
| [SingleCell.lean](Papers/arxiv_2508_00512/SingleCell.lean) | Simply connectedness and analytic submanifold structure of locally cylindrical lifted cells (Basu–Pollack–Roy Prop. 5.3), `SymbolicInterval`, `CyclicTransClosure`, Algorithm 1 (`alg:scc`) and Algorithm 2 (`alg:modifications`) soundness, Line 837 witness, and worked examples (`fig:pdel:pdel`, `ex:scc` + Section 4) |

## Mapping from Source Paper to Lean

| Source Item (`main.tex`) | Lean Declaration(s) (in `namespace Papers.arxiv_2508_00512`) |
| :--- | :--- |
| Definition `def:delineability` (`main.tex:441-453`) | `RealDelineation`, `IsDelineable`, `IsRealRootFn`, `IsAnalyticDelineable` |
| Theorem 2.1 `thm:delineable` (`main.tex:458-462`) | `analyticDelineable_and_orderInvariant_sections` |
| Theorem 2.2 `thm:irordering` (`main.tex:471-476`) | `realRootFn_eq_of_orderInvariant_res`, `realRootFn_lt_of_orderInvariant_res` |
| Theorem 2.3 `thm:invariant` (`main.tex:485-497`) | `signInvariant_sectorBetween_of_delineable`, `signInvariant_sectorBelow_of_delineable`, `signInvariant_sectorAbove_of_delineable`, `signInvariant_sectionGraph_of_delineable`, `signInvariant_cylinderSet_of_delineable` |
| Algorithm 1 `alg:scc` (`main.tex:499-541`) | `SymbolicInterval`, `alg_scc_step_sound` |
| Example `ex:scc` & Section 4 (`main.tex:594-600, 720-725`) | `example_scc_enlarged_cell_signInvariant` |
| Cyclic order on `ℙ` (`main.tex:612-613`) | `CyclicOrder3`, `CyclicOrder4`, `CyclicOrderFin` |
| Binary forms & projective roots (`main.tex:617-619`) | `homogenizeBinary`, `IsProjRoot`, `projRootMultiplicity`, `isProjRoot_coe_iff`, `isProjRoot_infty_iff_lt`, `projRootMultiplicity_infty` |
| Definition `def:pdel` (`main.tex:626-638`) | `ProjDelineation`, `IsProjectivelyDelineable`, `IsProjRootFn`, `IsAnalyticProjectivelyDelineable` |
| Figure 3 `fig:pdel:pdel` (`main.tex:655`) | `fig3_projectivelyDelineable_on_univ` |
| Locally cylindrical cells simply connected (`main.tex:661`) | `simplyConnectedSpace_sectionGraph`, `simplyConnectedSpace_sectorBetween`, `simplyConnectedSpace_sectorBelow`, `simplyConnectedSpace_sectorAbove`, `simplyConnectedSpace_cylinderSet`, `isAnalyticSubmanifold_*` |
| Theorem 3.1 `thm:pdel` (`main.tex:663-666`) | `analyticProjectivelyDelineable_and_orderInvariant_sections` |
| Lemma 3.1 `thm:del:pdel` (`main.tex:669-672`) | `isDelineable_of_projectivelyDelineable_of_signInvariant_ldcf` |
| Lemma 3.2 `thm:del:pdelopt` (`main.tex:676-683`) | `isDelineable_of_projectivelyDelineable_of_no_realRoots` |
| Theorem 3.2 `thm:ordering:pdel` (`main.tex:688-692`) | `projRootFn_eq_of_orderInvariant_res`, `projRootFn_ne_of_orderInvariant_res` |
| Theorem 4.1 `thm:invariant:pdel` (`main.tex:769-794`) | `signInvariant_sectorBetween_of_projectivelyDelineable`, `signInvariant_sectorBelow_of_projectivelyDelineable`, `signInvariant_sectorAbove_of_projectivelyDelineable`, `signInvariant_sectionGraph_of_projectivelyDelineable`, `signInvariant_cylinderSet_of_projectivelyDelineable` |
| Lemma 4.1 `thm:ordering:pdeltrans` (`main.tex:806-812`) | `cyclicOrder4_on_of_sample`, `ne_of_cyclicOrder4_sample` |
| Algorithm 2 `alg:modifications` (`main.tex:826-844`) | `CyclicTransClosure`, `CyclicTransClosure.ne_forall`, `alg_modifications_step_sound` |

## Formalization Notes

- **Algorithm 2, Line 837 (`main.tex:837`, `arXiv:2508.00512`)**: The pseudocode loop for
  polynomials with no real roots at the sample point writes
  `for each p ∈ P_i s.t. rroots(p(s_{[i-1]}, x_i)) = ∅ and ldcf_{x_i}(p) ≠ 0: P := P ∪ { ldcf_{x_i}(p) }`,
  citing Lemma 3.2 (`thm:del:pdelopt`). As stated in Lemma 3.2 (`main.tex:678`) and the prose
  summary (`main.tex:847`), the leading coefficient `ldcf_{x_i}(p)` can be omitted when it is
  nonzero *at the sample* (`ldcf_{x_i}(p)(s_{[i-1]}) ≠ 0`), and must be added in the
  complementary case `ldcf_{x_i}(p)(s_{[i-1]}) = 0`. If the condition were read literally as
  evaluating `ldcf_{x_i}(p)(s_{[i-1]}) ≠ 0` (the negation of the intended guard) and omitting
  `ldcf` when `ldcf_{x_i}(p)(s_{[i-1]}) = 0`, then `p(x₁, x₂) = x₁ x₂ - 1` on `R = ℝ` at
  sample `s = (0, 0)` has `rroots(p(0, x₂)) = ∅`, constant `disc_{x₂}(p) = 1`, polynomial
  `ldcf_{x₂}(p) = x₁ ≠ 0` vanishing at `s₁ = 0`, and changes sign on `ℝ × ℝ` (`p(0, 0) = -1`
  versus `p(1, 2) = 1`). This witness is formalized in
  `Papers.arxiv_2508_00512.alg_modifications_line837_counterexample`, and
  `Papers.arxiv_2508_00512.alg_modifications_step_sound` formalizes the intended sharp guard
  `MvPolynomial.eval s_base (ldcfLast p) = 0`, using Lemma 3.2 (`thm:del:pdelopt`) whenever
  `MvPolynomial.eval s_base (ldcfLast p) ≠ 0`.

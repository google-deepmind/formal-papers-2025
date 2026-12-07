# Conservation Laws of Nonlinear PDEs Arising in Elasticity and Acoustics (`arXiv:2512.13062v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All formal discrepancies below refer to the compiled source `Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex` of Willy Hereman and Rehana Naz (`arXiv:2512.13062v2`). Each discrepancy is verified with a compiling formal check or counterexample and paired with its adjusted formulation in `Papers/arxiv_2512_13062/Errata.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Section 3.1, line 637 (prose immediately before `(\ref{kam-(2.18)-(2.17)-weightssimple})`)**:
   - *Source text*: To obtain the simplest strictly positive weights, the prose states "we take $W(D_r) = 1$ and $W(D_t) = n$", before displaying `W(D_r) = n + 1`, `W(D_t) = 1`, `W(\sigma) = 1`, `W(u) = n`, `W(\beta) = 2` in `(\ref{kam-(2.18)-(2.17)-weightssimple})`.
   - *Formal verification & repair*: Choosing `W(D_r) = 1, W(D_t) = n` in `(\ref{kam-(2.18)-(2.17)-generalweights})` at `n = 2` forces `W(\sigma) = -1/2 < 0`, violating `W(\sigma) > 0`; the intended minimal assignment is `W(\sigma) = 1, W(u) = n`, which yields `(\ref{kam-(2.18)-(2.17)-weightssimple})`. Formally verified in `Papers.arxiv_2512_13062.erratum_scaling_weights_line637` (`Errata.lean`).

2. **Section 3.2, lines 692 and 698 (`Table 1`, `\ref{kam-(2.18)-(2.17)-conslaw3-table-Tr-n1}`)**:
   - *Source text*: For `n = 1` (`W(r) = -2`, `W(t) = -1`, `W(\sigma) = 1`, `W(u) = 1`), Row 1 prints rank `1` for the constant coefficient `1 = r^0 t^0`, and Row 3 prints rank `1` for the differential terms `\sigma^2, \sigma u, u^2`.
   - *Formal verification & repair*: The coefficient `1` has rank `0`, and `\sigma^2, \sigma u, u^2` have rank `2` (so that their products with `t`, of rank `-1`, have total rank `1`). Formally verified in `Papers.arxiv_2512_13062.erratum_table1_ranks_lines692_698` (`Errata.lean`).

3. **Section 3.2, lines 801 and 804 (`\ref{euleru-on-P}`)**:
   - *Source text*: The expanded formula for `\mathcal{E}_u P` prints `c_1 / r` instead of `c_2 / r` (line 801) and `4 \delta c_8 \sigma u_{tt}` instead of `4 \delta r c_8 \sigma u_{tt}` (line 804).
   - *Formal verification & repair*: Downstream uniqueness (`c_1 = \dots = c_{11} = 0`) is unaffected because `c_1 = 0` and `c_8 = 0` follow from `\mathcal{E}_\sigma P \equiv 0`. The exact coefficient mismatches on `candidateDrTrOnSystemN1` at `r = 2` are verified in `Papers.arxiv_2512_13062.erratum_euleru_lines801_804` (`Errata.lean`).

4. **Section 3.2, line 942 (`\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n}`)**:
   - *Source text*: The flux formula for arbitrary `n` prints an extra factor of `2` in the second term:
     `T^t = -\frac{r}{2 (n + 1) \delta} \left( (\beta + \sigma^2)^{n+1} - 2 (n + 1) \delta^2 (u_t^2 - 2 u u_{tt}) \right)`,
     contrasting with `(\ref{kam-(2.18)-(2.17)-conslaw3})` (line 494) and the `n = 1` result `(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n1})` (line 833), which both have `(n + 1) \delta^2 (u_t^2 - 2 u u_{tt})`.
   - *Formal verification & repair*: On any `C^3` solution `(\sigma, u)` of the Kambapalli system (`r \ne 0, \delta \ne 0`), the literal line-942 flux `paper942Tt` has total divergence defect `-r \delta u u_{ttt}` (`erratum_conslaw3_Tt_line942_general_defect`), and fails on an explicit polynomial Kambapalli solution `(\sigma, u)` at `(r, t) = (1, 1)` with divergence `-21 / 2 \ne 0` (`erratum_conslaw3_Tt_line942_counterexample`). The sharp conservation law without the spurious factor of `2` is proved in `Papers.arxiv_2512_13062.conslaw3_isConservationLawRT` (`ScalingHomogeneity.lean`).

## Source & Attribution

- **Title**: *Conservation laws of nonlinear PDEs arising in elasticity and acoustics in Cartesian, cylindrical, and spherical geometries*
- **Author(s)**: Willy Hereman, Rehana Naz
- **Copyright**: The authors. Distributed under a Creative Commons Attribution 4.0 International License
- **Source**: https://arxiv.org/abs/2512.13062 (`arXiv:2512.13062v2`); DOI: https://doi.org/10.46298/ocnmp.17124; *Open Communications in Nonlinear Mathematical Physics*, Special Issue in honour of George W Bluman (December 25, 2025) ocnmp:17124
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 2–6 of `arXiv:2512.13062v2` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external postulates:

- **Section 2 (`CylindricalModels.lean`)**: The Kambapalli et al. (2014) and Magan et al. (2020) cylindrical shear-wave PDE systems, all six conservation laws (`(2.18)-(2.17)-conslaw1`–`3` and `(3.6)-(3.7)-conslaw1`–`3`), the eliminated stress wave equations, and explicit polynomial non-vacuity solutions.
- **Section 3 (`ScalingHomogeneity.lean`, `Errata.lean`)**: Two-parameter scaling symmetry and weight system, candidate density construction (`Table 1`, `n = 1`), divergence-equivalence identity, on-system substitution, Euler operators (`\mathcal{E}_\sigma`, `\mathcal{E}_u`) and coefficient uniqueness (`c_1 = \dots = c_{11} = 0`), homotopy operator reconstruction (`(1+1)`-dimensional interval integral over `[0, 1]`), and the arbitrary-`n` conservation law. Verified source discrepancies from Section 3 are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes` and `Errata.lean`.
- **Section 4 (`MultiplierSystem.lean`, `MultiplierUniqueness.lean`, `StressWaveModels.lean`)**: Parameterized generalized cylindrical system for arbitrary `C^2` constitutive laws `F(\sigma)` (which Table 2 surveys from the elasticity literature), elimination of `u`, the 11-equation multiplier determining system, the off-shell characteristic divergence identity, full `C^2` uniqueness of the 3-parameter multiplier family (`genMultiplier1`, `genMultiplier2`), Table 3 conservation laws, and all rows of Table 4 for the generalized stress wave equation and its Kambapalli/Magan specializations.
- **Section 5 (`KZK.lean`)**: Cartesian and generalized radial (cylindrical `m = 1/2` and spherical `m = 1`) Khokhlov–Zabolotskaya–Kuznetsov (KZK) equations, overdetermined multiplier determining systems, full `C^2` multiplier classification (`\Lambda = \phi + t \psi`), characteristic divergence identities, conservation laws, explicit nonlinear (`p_t`- and `(p^2)_{tt}`-active) traveling-wave solutions, and infinite linearly independent conservation-law families via harmonic polynomials.
- **Section 6 (`Westervelt.lean`, `WesterveltFamilies.lean`)**: Cartesian (`1D`, `2D`, `3D`, `nD`) and radial (`m = 0, 1/2, 1`) Westervelt-type equations, physical-to-generalized reduction, overdetermined multiplier classification in 2D and 3D, all 12 rows of Tables 5 and 6, affine finite-dimensionality in `1` spatial dimension versus infinite linearly independent conservation-law families in `n \ge 2` spatial dimensions, and explicit nonlinear (`F'' \ne 0`) witnesses.

## Module Map

| Module | Mathematical Content |
|:--- |:--- |
| `Papers/arxiv_2512_13062.lean` | Public entrypoint re-exporting all 10 formalization modules |
| `Papers/arxiv_2512_13062/Defs.lean` | Partial derivative operators, `ContDiff` predicates, mixed-partial symmetry, conservation-law predicates |
| `Papers/arxiv_2512_13062/CylindricalModels.lean` | Section 2 Kambapalli and Magan cylindrical shear-wave systems, conservation laws, wave equations |
| `Papers/arxiv_2512_13062/ScalingHomogeneity.lean` | Section 3 scaling invariance, weight system, Table 1 candidate, Euler & homotopy operators, general-`n` law |
| `Papers/arxiv_2512_13062/Errata.lean` | Formal counterexamples and adjusted formulations for Section 3 typographical/statement discrepancies |
| `Papers/arxiv_2512_13062/MultiplierSystem.lean` | Subsection 4.1 combined system, 11 multiplier equations, Table 3 conservation laws |
| `Papers/arxiv_2512_13062/MultiplierUniqueness.lean` | Subsection 4.1 off-shell characteristic identity and `C^2` uniqueness of 3-parameter multipliers |
| `Papers/arxiv_2512_13062/StressWaveModels.lean` | Subsection 4.2 Table 4 conservation laws for generalized, Kambapalli, and Magan stress wave PDEs |
| `Papers/arxiv_2512_13062/KZK.lean` | Section 5 Cartesian and radial KZK equations, multiplier systems, uniqueness, and infinite families |
| `Papers/arxiv_2512_13062/Westervelt.lean` | Section 6 `1D`–`nD` and radial Westervelt equations, Table 5 and Table 6 conservation laws |
| `Papers/arxiv_2512_13062/WesterveltFamilies.lean` | Section 6 2D/3D multiplier uniqueness, 1D vs `n \ge 2` dichotomy, nonlinear infinite families |

All modules compile under `Papers.arxiv_2512_13062` with zero `sorry`s and standard Lean axioms.

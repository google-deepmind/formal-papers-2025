# Formalization of `arXiv:2505.07461v3`: Chern-Simons Potentials of Higher-Dimensional Pontryagin Densities

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Onur Ayberk Çakmak and Özgür Sarıoğlu, *"Chern-Simons potentials of higher-dimensional Pontryagin densities"* (`arXiv:2505.07461v3`), formalized inside `namespace Papers.arxiv_2505_07461` on top of canonical `Mathlib` and `TauCeti` differential-form and matrix carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Onur Ayberk Çakmak and Özgür Sarıoğlu, *"Chern-Simons potentials of higher-dimensional Pontryagin
densities"*, `arXiv:2505.07461v3` (`arXiv_V03.tex`), together with
both the formalized counterparts and concrete smooth-manifold counterexamples verified under
standard Lean axioms.

---

### 1. Normalization Factor in the $D = 4$ Transgression Relation (Section 1, Eqs. (1.7)–(1.8))

- **Source location**: `arXiv:2505.07461v3`, Section 1 (`arXiv_V03.tex`, lines 187–193,
  Equations (1.7)–(1.8)).
- **Source statement**: Equations (1.7)–(1.8) write
  $$\mathrm{ch}_{2}(F) = \mathrm{d}\,\mathcal{K}_{3}(A), \qquad
    \mathcal{K}_{3}(A) = \mathrm{Tr}\!\left(A \wedge \mathrm{d}A + \frac{2}{3}\,A \wedge A \wedge A\right),$$
  while Equation (1.5) (`arXiv_V03.tex`, line 163) defines
  $$\mathrm{ch}_{2}(R) = -\frac{1}{8\pi^{2}}\,\mathrm{Tr}(R \wedge R)$$
  for $R = \mathrm{d}\omega + \omega \wedge \omega$.
- **Mathematical note**: Differentiating $\mathcal{K}_{3}(A)$ yields the normalized Pontryagin
  density $\mathcal{P}_{4}(A) = \mathrm{Tr}(F \wedge F)$ (matching Section 2, Equation (2.2),
  and Table 3), so $\mathrm{ch}_{2}(F)$ and
  $\mathrm{d}\,\mathcal{K}_{3}(A)$ differ by the normalization factor $-1/(8\pi^{2})$:
  $$\mathrm{ch}_{2}(F) = -\frac{1}{8\pi^{2}}\,\mathrm{d}\,\mathcal{K}_{3}(A).$$
- **Formalized counterexamples and amended statements**:
  - Counterexamples on the $4$-dimensional smooth manifold `DarbouxSpace 2` with smooth
    $\mathrm{Mat}_{2}(\mathbb{R})$- and $\mathrm{Mat}_{2}(\mathbb{C})$-valued connection $1$-forms
    (`Papers/arxiv_2505_07461/EuclideanExamples.lean`):
    `Papers.arxiv_2505_07461.erratum_eq_1_7_real_counterexample` and
    `Papers.arxiv_2505_07461.erratum_eq_1_7_complex_counterexample`.
  - Amended identities (`Papers/arxiv_2505_07461/PontryaginDensity.lean` and
    `Papers/arxiv_2505_07461/EuclideanExamples.lean`):
    `Papers.arxiv_2505_07461.mextDerivₗ_csPotential3`,
    `Papers.arxiv_2505_07461.chernCharacterTwoReal_eq_csPotential3`, and
    `Papers.arxiv_2505_07461.chernCharacter_two_eq_complexCsPotential3`.

---

### 2. Graded Leibniz Signs in the Binary-Sequence Flip Step (Appendix B, Step 2)

- **Source location**: `arXiv:2505.07461v3`, Appendix B (`arXiv_V03.tex`, lines 981–986,
  Step 2).
- **Source statement**: After replacing the selected `'0'` ($\mathrm{d}\omega$) with `'1'`
  ($\omega$) to form the total-derivative candidate, Step 2 states in prose that *"each `'1'` is
  converted to a `'0'` one at a time and the resulting term is subtracted from the total derivative
  term $\mathrm{d}(\dots)$"*, writing for the illustrative sequence $110110$:
  $$110110 \stackrel{1,1}{=} \mathrm{d}(111110) - 011110 - 101110 - 111010 - 111100.$$
- **Mathematical note**: Because `'1'` represents a $1$-form $\omega$ of odd exterior degree $1$
  while `'0'` represents a $2$-form $\mathrm{d}\omega$ of even exterior degree $2$, differentiating
  a product word by the graded Leibniz rule introduces the Koszul sign $(-1)^{\deg(\text{prefix})}$
  (consistent with Section 2 Equation (2.12), Section 3 Equation (3.3), and Appendix A). For the
  specific illustrative word $110110$, the two odd correction words satisfy
  $\mathrm{Tr}(101110) + \mathrm{Tr}(111010) = 0$ by graded cyclic symmetry, so the traced display
  identity for $110110$ holds (`Papers.arxiv_2505_07461.ungradedStep2_holds_on_110110`). In
  general, however, subtracting every `'1' \mapsto '0'` flip with a uniform $-1$ coefficient does
  not hold when an odd-prefix flip fails to cancel: on the $D = 8$, $\{\bar{3}, 1\}$ word $00011$
  ($(\mathrm{d}\omega)^{3} \wedge \omega^{2}$, cf. Appendix A line 826), graded Leibniz gives
  $+10001 - 10010$ rather than $-10001 - 10010$.
- **Formalized counterexample and amended statement**:
  - Counterexample on the $8$-dimensional smooth manifold `DarbouxSpace 4` with an explicit
    non-abelian $\mathrm{Mat}_{2}(\mathbb{R})$-valued smooth connection $1$-form
    (`Papers/arxiv_2505_07461/ErrataCounterexamples.lean`):
    `Papers.arxiv_2505_07461.erratum_appB_step2_counterexample`.
  - Repaired graded symbolic integration-by-parts operator and differential-form soundness theorem
    (`Papers/arxiv_2505_07461/SymbolicIBP.lean`):
    `Papers.arxiv_2505_07461.symbolicIBP` and
    `Papers.arxiv_2505_07461.evalFormWord_symbolicIBP`.

---

### 3. Independent Total-Derivative Equation Count for $D = 12$, $(\bar{4}, 2)$ (Section 3, Table 2)

- **Source location**: `arXiv:2505.07461v3`, Section 3, Table 2 and Footnote 4
  (`arXiv_V03.tex`, lines 500–501).
- **Source statement**: For $D = 12$, $(\bar{a}, n - a) = (\bar{4}, 2)$, Table 2 records
  $\widetilde{m}^{\{\bar{4}, 2\}} = 12$, $m^{\{\bar{4}, 2\}} = 4$, and $8$ redundant equations,
  with Footnote 4 noting: *"The number of independent total derivative terms for this configuration
  seems to be 5. However, there is an additional relation between four of them given in (3.11).
  Hence, the real number of independent terms is reduced to 4."*
- **Mathematical note**: As displayed in the six-entry column vector of Equation (3.10)
  (`arXiv_V03.tex`, lines 593–598), applying integration by parts across
  $S_{\mathrm{dist}}^{\{\bar{4}, 2\}}$ produces **6** distinct cyclic $11$-form potential orbits
  $u_{1}, \dots, u_{6}$ (the first row $(3, 3, -1, 4, 1, 0)$ of $K^{\{\bar{4}, 2\}}$ in Equation
  (3.10) has five nonzero entries because $u_{6}$ has already been eliminated using the four-term
  exactness relation Equation (3.11), $-\mathrm{d}u_{2} + \mathrm{d}u_{3} - \mathrm{d}u_{4} +
  \mathrm{d}u_{6} = 0$). Equation (3.11) is the unique linear dependence among
  $\mathrm{d}u_{1}, \dots, \mathrm{d}u_{6}$, so the subspace spanned by these six total-derivative
  $12$-form functionals has dimension $6 - 1 = 5$ (leaving $12 - 5 = 7$ redundant equations).
- **Formalized counterexample and amended statements**:
  - Smooth-form linear-independence and dimension-$5$ theorem on the $12$-dimensional smooth
    manifold `DarbouxSpace 6` with $\mathrm{Mat}_{12}(\mathbb{R})$-valued smooth connections
    (`Papers/arxiv_2505_07461/ErrataCounterexamples.lean`):
    `Papers.arxiv_2505_07461.linearIndependent_d12TotalDeriv_first_five`,
    `Papers.arxiv_2505_07461.erratum_table2_d12_sector_4_2_rank_five`, and
    `Papers.arxiv_2505_07461.not_exists_four_spanning_d12TotalDeriv`.
  - Complete symbolic verification of all 15 rows of Table 2 from $D = 4$ to $D = 12$
    (`Papers/arxiv_2505_07461/SymbolicIBP.lean`):
    `Papers.arxiv_2505_07461.table2_D4_to_D12`.

## Source & Attribution

- **Title**: *Chern-Simons potentials of higher-dimensional Pontryagin densities*
- **Author(s)**: Onur Ayberk Çakmak, Özgür Sarıoğlu
- **Copyright**: Copyright © 2025 Onur Ayberk Çakmak, Özgür Sarıoğlu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07461 (`arXiv:2505.07461v3`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

The umbrella module [Papers/arxiv_2505_07461.lean](Papers/arxiv_2505_07461/) re-exports the following 10 modules under `namespace Papers.arxiv_2505_07461`:

1. [`AlgebraForm.lean`](Papers/arxiv_2505_07461/AlgebraForm.lean) — Normed `ℝ`- and `ℂ`-algebra cyclic trace structures (`CyclicTrace`, `ComplexCyclicTrace`, instantiated on `Matrix ι ι ℝ` and `Matrix ι ι ℂ`), degree transport (`castForm`), $d^2 = 0$ (`mextDerivₗ_twice`), associative wedge product (`formWedge`, graded Leibniz rule), wedge powers (`formPow`), graded cyclic trace symmetry (`trForm_wedge_comm`, `trForm_wedge_cycle`), vanishing of $\mathrm{Tr}(\omega^{2n})$ (`trForm_formPow_oneForm_even_eq_zero`), and odd-power vanishing for skew-symmetric curvature forms (`trForm_formPow_skew_odd_eq_zero`).
2. [`PontryaginDensity.lean`](Papers/arxiv_2505_07461/PontryaginDensity.lean) — Connection curvature $R = d\omega + \omega^2$ (`curvatureForm`), Bianchi identity (`mextDerivₗ_curvatureForm`), normalized Pontryagin density $\mathcal{P}_{2n} = \mathrm{Tr}(R^n)$ (`pontryaginDensity`), Chern-Weil closedness $d\mathcal{P}_{2n} = 0$ (`mextDerivₗ_pontryaginDensity`), complex Chern characters $\mathrm{ch}_k(F)$ (`chernCharacter`, `chernCharacter_scaled_eq_tr`, `chernCharacter_two_eq`), `D = 4` Pontryagin forms `p_1(R)` and `p_2(R)` (`pontryaginClassTwo_eq_zero_of_finrank_eq_four`), and `D = 4` Chern-Simons potential $\mathcal{K}_3$ (`csPotential3`, `mextDerivₗ_csPotential3`, `chernCharacterTwoReal_eq_csPotential3`).
3. [`CharacteristicClasses.lean`](Papers/arxiv_2505_07461/CharacteristicClasses.lean) — Closedness of complex and real Chern characters (`mextDerivₗ_chernCharacter`, `mextDerivₗ_chernCharacter_two`, `mextDerivₗ_chernCharacterTwoReal`, `mextDerivₗ_pontryaginClassOne`), the commutative graded `ℝ`-algebra of even smooth forms (`EvenSmoothForm`), matrix entry extraction (`matrixEntryForm`, `pontryaginClassOne_eq_sum_matrixEntryForm`), $4 \times 4$ skew-symmetric Cayley–Pfaffian–Newton determinant identities (`det_skew_fin_four`, `det_one_add_skew_fin_four`), and the total Pontryagin class expansion $\mathcal{P}(R) = \det(I + R/(2\pi)) = 1 + p_1(R) + p_2(R)$ (`totalPontryaginClass`, `pontryaginClassTwo_eq_detCurvatureForm4`, `totalPontryaginClass_eq_sum_four`, `totalPontryaginClass_fourManifold`).
4. [`BlockPermutations.lean`](Papers/arxiv_2505_07461/BlockPermutations.lean) — Binary block words `BlockWord n` ($E_n = \mathrm{codeSet}\ n$, Eq. (B.2)), permutation sets $P^{\{\bar{a}, n-a\}}$ (`permSet`, Eq. (2.4)), cyclic equivalence $\stackrel{\mathrm{cyc}}{\sim}$ (`BlockCycEquiv`), minimum-decimal canonical orbit representatives (`canonBlockWord`, `distinctPermSet`, Eq. (2.7)), Table 1 orbit-cardinality multisets for $4 \le D \le 16$ (`table1_D4` through `table1_D16`) and $D = 8, 12$ examples (`example_D8_a2`, `example_D12_orbitCards`), binomial sums (`sum_distinctPermSet_cycOrbitCard`, `sum_range_sum_distinctPermSet_cycOrbitCard`), and orbit-sum decomposition of $\mathcal{P}_{2n}$ (`pontryaginDensity_eq_sum_permSet`, `pontryaginDensity_eq_orbitSum`, Eq. (2.11)).
5. [`Transgression.lean`](Papers/arxiv_2505_07461/Transgression.lean) — Connection-power exterior-derivative helpers (`mextDerivₗ_formPow_conn_two` through `mextDerivₗ_formPow_conn_six`), all-even-dimension Chern-Simons potential $\mathcal{K}_{2n-1}$ (`csTransgressionForm`), general transgression theorem $d\mathcal{K}_{2n-1} = \mathcal{P}_{2n}$ for all $n \ge 1$ (`mextDerivₗ_csTransgressionForm`, Eqs. (3.12)–(3.13)), and exact-form gauge ambiguity (`mextDerivₗ_csTransgressionForm_add_exact`, Section 4).
6. [`SymbolicIBP.lean`](Papers/arxiv_2505_07461/SymbolicIBP.lean) — Atomic `(dω, ω)` differential-form words (`FormAtom`), even/odd `ω`-run parity (`IsEvenFormWord`, `IsOddFormWord`, Eq. (2.3)), binary block duplication (`duplicateBlocks`, `evalFormWord_duplicateBlocks`), signed cyclic shift law (`evalFormWord_append_comm`, Appendix B Step 3), symbolic integration-by-parts operator $\stackrel{i,j}{=}$ (`nthGroupDwSplit`, `symbolicIBP`, `symbolicIBPAt`) with differential-form soundness (`evalFormWord_symbolicIBP`), worked examples (`example_ibp_2_2_split`/`_form`, `example_redundant_ibp_symbolic`/`_form`, `example_step3_10100`, `example_step3_10111`, `example_step2_110110`), all 15 rows of Table 2 for $4 \le D \le 12$ (`tildeM`, `sectorPotentialOrbits`, `sectorIndepEqCount`, `table2_D4_to_D12`), and the matrix IBP/nullspace-elimination framework (`SectorIBPSystem`, `csPotentialFromSectors`, `symbolicIBP_transgression`, Eqs. (3.4)–(3.9)).
7. [`SectorSystemsD8.lean`](Papers/arxiv_2505_07461/SectorSystemsD8.lean) — Explicit `D = 8` (`n = 4`) permutation sets (`permSet_four_*`), canonical distinct sets (`distinctPermSet_four_*`), orbit sizes (`cycOrbitCard_four_*`, `cycOrbit_four_three`), concrete `SectorIBPSystem` instantiations for all four sectors `a = 4, 3, 2, 1` (`appBSectorSystem4` through `appBSectorSystem1`), sector transgressions (`sector_transgression_*`), assembly via `symbolicIBP_transgression` (`appBAllSectors`, `appBCsPotential7`, `mextDerivₗ_appBCsPotential7`), and agreement with explicit $\mathcal{K}_7$ and `csTransgressionForm` (Appendix A).
8. [`ExplicitPotentials.lean`](Papers/arxiv_2505_07461/ExplicitPotentials.lean) — Explicit Table 3 Chern-Simons potentials (`csPotential5`, `csPotential7`, `csPotential9`, `csPotential11`) for `D = 6, 8, 10, 12`, exact gauge-equivalence formulas relating each to `csTransgressionForm` (exact agreement in `D = 6, 8`; explicit exact differences in `D = 10, 12`), transgression theorems `mextDerivₗ_csPotential5`..`11`, the `D = 12, \{\bar{4}, 2\}` matrix row and four-term total-derivative relation (`d12_sector_4_2_row1`, `d12_sector_4_2_deriv_rel`, Eqs. (3.10)–(3.11)), and the Appendix A `D = 8` sector identities, expansion of $\mathcal{P}_8$ (`appB_P8_expansion`), and entrywise/traced index cyclic shifts (`appB_index_shift_entrywise`, `appB_index_equivalence`, Eq. (A.2)).
9. [`EuclideanExamples.lean`](Papers/arxiv_2505_07461/EuclideanExamples.lean) — Smooth Darboux coordinate and symplectic forms on `DarbouxSpace m` (`darbouxCoordForm`, `darbouxOneForm`, `liouvilleForm`, `symplecticTwoForm`), top-power non-vanishing `(symplecticTwoForm m)^{∧ m} ≠ 0` (`formPow_symplecticTwoForm_ne_zero`), an intended-domain `D = 6` smooth `Matrix (Fin 3) (Fin 3) ℝ` connection `genericAffineConn6` jointly witnessing non-abelianity, metric-incompatible non-skew curvature, $\mathcal{P}_6(\omega) \ne 0$, and $d\mathcal{K}_5(\omega) = \mathcal{P}_6(\omega) \ne 0$ (`genericAffineConn6_joint_nonvacuity`), and real/complex `4`-manifold counterexamples for Eq. (1.7) (`erratum_eq_1_7_real_counterexample`, `erratum_eq_1_7_complex_counterexample`).
10. [`ErrataCounterexamples.lean`](Papers/arxiv_2505_07461/ErrataCounterexamples.lean) — Graded exterior differentiation on form words (`mextDerivₗ_evalFormWord`), analysis of the prose Step 2 ungraded flip rule (`ungradedFlipTerms`, `ungradedStep2_holds_on_110110`, `ungradedStep2_discrepancy_00011`) and `D = 8` `DarbouxSpace 4` counterexample (`erratum_appB_step2_counterexample`), and the `D = 12` `DarbouxSpace 6` smooth-form rank-`5` proof for the six total-derivative functionals in sector `(\bar{4}, 2)` (`linearIndependent_d12TotalDeriv_first_five`, `erratum_table2_d12_sector_4_2_rank_five`, `not_exists_four_spanning_d12TotalDeriv`).

## Mathematical Scope

All mathematical claims, algebraic/combinatorial definitions, Tables 1–3, worked calculations, `D = 4..12` explicit potentials, all-even-dimension `D = 2n ≥ 2` transgression theorems, symbolic IBP soundness, and non-vacuity/formalization notes counterexamples from `arXiv:2505.07461v3` are formalized on canonical `TauCeti.SmoothForm`, `Matrix`, and `DFinsupp` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms or conjectures. Table 4 in Section 3 reports empirical equation counts for $14 \le D \le 32$ from the authors' external MATLAB implementation (`https://github.com/CaesarSilvae/pontryagin-calc.git`).

Three statement discrepancies identified in `arXiv:2505.07461v3` are documented with verified counterexamples and repaired counterparts in `## Formalization Notes`:
- Missing $-1/(8\pi^2)$ normalization factor between $\mathrm{ch}_2(F)$ and $d\mathcal{K}_3(A)$ in Eqs. (1.7)–(1.8);
- Omission of graded Leibniz alternating signs $(-1)^{\deg}$ in the prose rule of Appendix B, Step 2;
- Independent total-derivative count in Table 2, `D = 12, (\bar{4}, 2)` (`5` independent functionals among the `6` terms of Eq. (3.10) modulo Eq. (3.11), rather than `4`).

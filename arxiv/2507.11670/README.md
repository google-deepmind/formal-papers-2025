# Integrable Discretisations of the Noncommutative NLS Equation (`arXiv:2507.11670v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of S. Konstantinou-Rizos and P. Xenitidis,
*"Integrable discretisations of the noncommutative NLS equation"* (`arXiv:2507.11670v1`).

## Source & Attribution

- **Title**: Integrable discretisations of the noncommutative NLS equation
- **Authors**: S. Konstantinou-Rizos and P. Xenitidis
- **Copyright**: Copyright © 2025 S. Konstantinou-Rizos and P. Xenitidis (retained under the
  Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2507.11670 (`arXiv:2507.11670v1`, submitted 15 July 2025,
  updated 17 July 2025; `Noncommutative_NLS.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without warranties
  of any kind, express or implied, as set forth in Section 5 of the Creative Commons Attribution
  4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2507_11670/` and
  `Papers/arxiv_2507_11670.lean`, together with this `README.md`, constitute an AI-generated
  mathematical formalization adapted from the source preprint `arXiv:2507.11670v1`.
  No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, corollaries, and algebraic and
differential derivations in Sections 1–5 of `arXiv:2507.11670v1` inside
`namespace Papers.arxiv_2507_11670` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external megatheorems:

1. **Noncommutative Division Rings, Derivations, Lattice Shifts, and Darboux Matrices**
   (`Basic.lean`, `DarbouxMatrices.lean`, Sections 1–2):
   - Center $C(\mathfrak{R})$ (`Subring.center R`) and associative-ring commutator `⁅x, y⁆`
     (`mem_center_comm`, `lie_eq_zero_iff`, `lie_of_mem_center_left`, `lie_of_mem_center_right`).
   - Woodall's noncommutative resolvent identities
     $\bm{x}(1 + \bm{y}\bm{x})^{-1} = (1 + \bm{x}\bm{y})^{-1}\bm{x}$ (`mul_one_add_mul_inv`,
     `mul_add_one_inv`), $1 + \bm{x}\bm{y} \ne 0 \iff 1 + \bm{y}\bm{x} \ne 0$
     (`one_add_mul_ne_zero_iff`), and complementary resolvent identities
     (`one_sub_one_add_mul_inv_mul`, `one_sub_mul_one_add_mul_inv`) over `[DivisionRing R]`.
   - Entrywise $2 \times 2$ matrix differentiation (`mapMatrix`, `mapMatrix_mul`,
     `derivation_map_inv`) built on canonical `RingDerivation` from
     `PaperLib.RingTheory.Derivation.RingDerivation.Basic`.
   - Discrete shift operators $\mathcal{S}$ (`shiftS`) and $\mathcal{T}$ (`shiftT`) on
     $\mathbb{Z} \times \mathbb{Z}$, difference operators `diffS` and `diffT`, and exact
     characterizations of first integrals (`diffT_eq_zero_iff_exists`, `diffS_eq_zero_iff_exists`).
   - Continuous zero-curvature operator and Darboux/Bäcklund frameworks (Definitions 1 and 2,
     `IsContLaxSolution`, `zeroCurvature`, `IsZeroCurvature`, `IsContDarbouxPair`,
     `isZeroCurvature_iff_of_isContDarbouxPair`, `IsContBaecklund`, `IsContAutoBaecklund`) and
     discrete quad Lax/Darboux/Bäcklund frameworks (Definitions 3 and 4, `IsDiscreteLaxSolution`,
     `IsDiscreteLaxCompatible`, `IsDiscreteDarboux`, `isDiscreteLaxCompatible_iff_of_isDiscreteDarboux`,
     `IsDiscreteBaecklund`, `IsDiscreteAutoBaecklund`).
   - Explicit Schur-complement inverses and `IsUnit` theorems for all $2 \times 2$ Darboux and Lax
     matrices (`darbouxMatM`, `ayLaxMat`, `darbouxMatK`, `darbouxMatMDege`, `darbouxMatKDege`).

2. **Continuous Noncommutative NLS Equation and Darboux–Bäcklund Transformations**
   (`ContinuousLax.lean`, `ContinuousTheorem1Ansatz.lean`, `ContinuousTheorem1.lean`,
   `ContinuousCorollaries.lean`, Sections 1 & 3):
   - Spatial and temporal Lax matrices $\mathrm{U}(\bm{p}, \bm{q}; \lambda)$ (`nlsLaxU`) and
     $\mathrm{V}(\bm{p}, \bm{q}; \lambda)$ (`nlsLaxV`), zero-curvature equivalence
     (`isZeroCurvature_nlsLax_iff`) with `IsNoncommNLSSolution` (`isNoncommNLSSolution_iff_div`),
     commutative reduction to Eq. (1) (`IsCommNLSSolution`, `isNoncommNLSSolution_comm_iff`), and
     left/right scaling invariance (Section 3, Footnote 2: `isNoncommNLSSolution_scale_left`,
     `isNoncommNLSSolution_scale_right`).
   - Full Theorem 1 classification (`theorem1_rankOne_darboux_classification`) from the general
     rank-1 linear ansatz $\mathrm{M}(\lambda) = \lambda \mathrm{M}^{(1)} + \mathrm{M}^{(0)}$
     (`contLinearDarbouxM`, `contLinearDarbouxM_intertwine_nlsLaxU_iff`, spectral coefficients
     Eqs. (23a)–(23c), (24), (25)), branch normalizations into the two non-degenerate families
     (`darbouxMatM_intertwine_nlsLaxU_iff`, Eqs. (19a)–(19b);
     `darbouxMatK_intertwine_nlsLaxU_iff`, Eqs. (20a)–(20b)) and two degenerate families
     (`darbouxMatMDege_intertwine_nlsLaxU_iff`, Eqs. (21a)–(21b);
     `darbouxMatKDege_intertwine_nlsLaxU_iff`, Eqs. (22a)–(22b)), plus `Quaternion ℝ`
     non-vacuity witnesses for all four cases.
   - First-integral commutator identities $\partial_x(\bm{f} - \bm{p}\tilde{\bm{q}}) =
     2[\bm{f}, \bm{p}\tilde{\bm{q}}]$ (`dx_sub_mul_of_isContDarbouxBT10`) and
     $\partial_x(\bm{g} - \bm{q}\tilde{\bm{p}}) = 2[\bm{g}, \bm{q}\tilde{\bm{p}}]$
     (`dx_sub_mul_of_isContDarbouxBT01`), Corollary 1 reduced systems (`IsReducedContBT10`,
     `darbouxMatM_reduced_intertwine_nlsLaxU_iff`, `IsReducedContBT01`,
     `darbouxMatK_reduced_intertwine_nlsLaxU_iff`), full temporal Darboux characterizations
     (`IsReducedContBT10Temporal`, `IsReducedContBT01Temporal`,
     `isContDarbouxPair_darbouxMatM_reduced_iff`, `isContDarbouxPair_darbouxMatK_reduced_iff`), and
     Corollary 2 auto-Bäcklund covariance (`isNoncommNLSSolution_iff_of_isReducedContBT10`,
     `isContAutoBaecklund_nls_of_reducedBT10`, `isNoncommNLSSolution_iff_of_isReducedContBT01`,
     `isContAutoBaecklund_nls_of_reducedBT01`) with `Quaternion ℝ` witnesses.

3. **Integrable Discretisations, Adler–Yamilov System, and Noncommutative Discrete Toda**
   (`DiscreteNLS.lean`, `AdlerYamilovToda.lean`, Section 4):
   - Bianchi quad compatibility (Eq. (28), Eqs. (29a)–(29d):
     `darbouxMatM_compat_iff_isDisNLSLaxSys`), quartic elimination (Eq. (30):
     `disNLSLaxSys_elim_eq`), Proposition 1 equivalences for systems (33a)–(33d) and
     (34a)–(34d) (`IsDisNLSSys1`, `IsDisNLSSys2`, lattice forms `IsDisNLSSys1Lattice`,
     `IsDisNLSSys2Lattice`), conservation law (35)
     (`conservation_law_of_isDisNLSSys1`, `conservation_law_of_isDisNLSSys2`,
     `lattice_conservation_law_of_isDisNLSSys1`, `lattice_conservation_law_of_isDisNLSSys2`), and
     first integrals in Propositions 2 and 3 (`first_integral_T_of_isDisNLSSys1`,
     `first_integral_S_of_isDisNLSSys1`, `first_integral_S_of_isDisNLSSys2`,
     `first_integral_T_of_isDisNLSSys2`, plus lattice forms).
   - Noncommutative Adler–Yamilov system (Eqs. (40a)–(40b): `IsAdlerYamilovQuad`,
     `isAdlerYamilovQuad_iff_right`, `IsAdlerYamilovSystem`), Theorem 2 Lax representation
     (`isAdlerYamilovQuad_iff_ayLaxMat_compat`,
     `isAdlerYamilovSystem_iff_isDiscreteLaxCompatible`), Corollary 3 embedding
     (`isDisNLSSys1Lattice_of_isAdlerYamilovSystem`, `isDisNLSSys2Lattice_of_isAdlerYamilovSystem`),
     and scaling symmetries (`isAdlerYamilovSystem_scale`, `isAdlerYamilovSystem_scale_right`).
   - Noncommutative discrete Toda Lax system (Eqs. (43a)–(43e): `IsTodaLaxSys`,
     `todaLax_compat_iff_isTodaLaxSys`, `isTodaLaxSys_iff_f_eq`), potential expressions `todaF` and
     `todaF01`, 5-point discrete Toda equation (Eq. (46): `IsNoncommDiscreteToda`,
     `isDiscreteLaxCompatible_toda_iff_isNoncommDiscreteToda`,
     `exists_todaLax_compatible_iff_isNoncommDiscreteToda`), and exponential reduction to the
     classical discrete Toda equation (Eq. (47): `IsCommDiscreteToda`,
     `isNoncommDiscreteToda_exp_iff_isCommDiscreteToda`) with `Quaternion ℝ` witnesses.

4. **Auto-Bäcklund Transformations for the Noncommutative Adler–Yamilov System**
   (`BaecklundAYAnsatz.lean`, `BaecklundAY.lean`, Section 5):
   - General linear Darboux ansatz (Eqs. (48a)–(48b), Eqs. (49a)–(49f): `ayGenLinearDarbouxB`,
     `ayGenLinearDarbouxB_intertwine_iff`, `ayDiagDarbouxB_intertwine_iff_isAYGenDarbouxSys`),
     Case 1 and Case 2 potential systems (`IsAYPotentialBT1`, `IsAYPotentialBT2`) and commutator
     identities (`diffS_p_qtilde_sub_A_of_isAYPotentialBT1Lattice`,
     `diffT_p_qtilde_sub_A_of_isAYPotentialBT1Lattice`, `lie_zero_of_isAYBaecklundStep1`,
     `lie_zero_of_isAYBaecklundStep2`), Proposition 4 rank-1 lattice classification
     (`ayGenLinearDarbouxB_lattice_rankOne_classification`) and equivalences
     (`ayDarbouxB1_lattice_intertwine_iff_isAYBaecklund1`,
     `ayDarbouxB2_lattice_intertwine_iff_isAYBaecklund2`), preservation of discrete Lax
     compatibility (`isDiscreteLaxCompatible_iff_of_isAYBaecklund1`,
     `isDiscreteLaxCompatible_iff_of_isAYBaecklund2`), full auto-Bäcklund theorems
     (`isAdlerYamilovSystem_iff_of_isAYBaecklund1`, `isAdlerYamilovSystem_iff_of_isAYBaecklund2`),
     and `Quaternion ℝ` non-vacuity witnesses.

## Formalization Notes

Two minor typographical discrepancies in `arXiv:2507.11670v1` (`Noncommutative_NLS.tex`)
were identified during verification and resolved with explicit `Quaternion ℝ` counterexamples and
repaired statements (all downstream results hold cleanly on the repaired forms):

1. **Section 3, Equation (17) (`Noncommutative_NLS.tex:287`, `arXiv:2507.11670v1`) — signs of the cubic terms**:
   - Printed display (17) writes
     $\bm{p}_t = \frac{1}{2}\bm{p}_{xx} + 4\bm{p}\bm{q}\bm{p}$,
     $\bm{q}_t = -\frac{1}{2}\bm{q}_{xx} - 4\bm{q}\bm{p}\bm{q}$
     (`Papers.arxiv_2507_11670.IsPrintedEq12`), whereas expanding the zero-curvature matrix
     $\partial_t \mathrm{U} - \partial_x \mathrm{V} + \mathrm{U}\mathrm{V} - \mathrm{V}\mathrm{U} = 0$
     of the Lax pair (16) (lines 258–284) and taking the commutative limit
     (1) (line 84) both give
     $\bm{p}_t = \frac{1}{2}\bm{p}_{xx} - 4\bm{p}\bm{q}\bm{p}$,
     $\bm{q}_t = -\frac{1}{2}\bm{q}_{xx} + 4\bm{q}\bm{p}\bm{q}$
     (`Papers.arxiv_2507_11670.IsNoncommNLSSolution`).
   - Both directions of the inequivalence between zero curvature for (16) and `IsPrintedEq12` are
     witnessed over `Quaternion ℝ` by
     `Papers.arxiv_2507_11670.exists_quaternion_isZeroCurvature_not_isPrintedEq12` and
     `Papers.arxiv_2507_11670.exists_quaternion_isPrintedEq12_not_isZeroCurvature`; the exact
     equivalence and commutative reduction are proved in
     `Papers.arxiv_2507_11670.isZeroCurvature_nlsLax_iff`,
     `Papers.arxiv_2507_11670.isNoncommNLSSolution_iff_div`, and
     `Papers.arxiv_2507_11670.isNoncommNLSSolution_comm_iff`.

2. **Section 5, Proposition 4, Case 2, Equation (55) (`Noncommutative_NLS.tex:823`, `arXiv:2507.11670v1`) — diagonal entries of $\mathrm{B}^{(0)}$**:
   - In Case 2 ($\bm{\alpha} = 0$, $\bm{\delta} = 1$), printed display (55) places
     $\bm{q}\tilde{\bm{p}} + \epsilon$ at $(0, 0)$ and $1$ at $(1, 1)$ in $\mathrm{B}^{(0)}$
     (`Papers.arxiv_2507_11670.ayDarbouxB2Printed`), whereas solving the coefficient system
     (49a)–(49f) (lines 753–762) corresponding to the auto-Bäcklund system
     (56a)–(56b) (lines 837–842) uniquely requires $1$ at $(0, 0)$ and
     $\bm{q}\tilde{\bm{p}} + \epsilon$ at $(1, 1)$ (`Papers.arxiv_2507_11670.ayDarbouxB2`).
   - `Papers.arxiv_2507_11670.exists_quaternion_isAYBaecklundStep2_not_printedDarboux` exhibits a
     noncommutative `Quaternion ℝ` solution satisfying `IsAYBaecklundStep2` and Darboux
     intertwining for `ayDarbouxB2` while failing intertwining for `ayDarbouxB2Printed`; the
     repaired Case 2 theorems are proved in
     `Papers.arxiv_2507_11670.ayDarbouxB2_intertwine_iff_isAYBaecklundStep2`,
     `Papers.arxiv_2507_11670.ayDarbouxB2_lattice_intertwine_iff_isAYBaecklund2`, and
     `Papers.arxiv_2507_11670.isAdlerYamilovSystem_iff_of_isAYBaecklund2`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2507.11670v1`) | Lean 4 Module |
| :--- | :--- |
| Section 2 (Preliminaries, Definitions 1–4, Woodall identities) | `Papers/arxiv_2507_11670/Basic.lean` |
| Shared $2 \times 2$ Darboux/Lax matrices & Schur-complement inverses | `Papers/arxiv_2507_11670/DarbouxMatrices.lean` |
| Sections 1 & 3 (Continuous NLS Lax pair, symmetries, Eq. (17) note) | `Papers/arxiv_2507_11670/ContinuousLax.lean` |
| Section 3 (Theorem 1 spectral decomposition & rank-1 classification) | `Papers/arxiv_2507_11670/ContinuousTheorem1Ansatz.lean`, `ContinuousTheorem1.lean` |
| Section 3 (First integrals, Corollaries 1 & 2, temporal Darboux) | `Papers/arxiv_2507_11670/ContinuousCorollaries.lean` |
| Section 4.1 (Discrete NLS systems, Propositions 1–3, Figure 2) | `Papers/arxiv_2507_11670/DiscreteNLS.lean` |
| Sections 4.2–4.3 (Adler–Yamilov Theorem 2, Corollary 3, discrete Toda) | `Papers/arxiv_2507_11670/AdlerYamilovToda.lean` |
| Section 5 (AY rank-1 ansatz, potential systems, Proposition 4, Eq. (55) note) | `Papers/arxiv_2507_11670/BaecklundAYAnsatz.lean`, `BaecklundAY.lean` |
| Paper root umbrella | `Papers/arxiv_2507_11670.lean` |

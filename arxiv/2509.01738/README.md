# Formalization of `arXiv:2509.01738v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization of Andreas Fring, *"A Calogero Model with root string representatives of infinite order Coxeter orbits"* (`arXiv:2509.01738v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2509_01738`.

## Formalization Notes

The notes below record the five minor printed-formula discrepancies identified during the formalization of Andreas Fring, *"A Calogero Model with root string representatives of infinite order Coxeter orbits"* (`arXiv:2509.01738v1`, J. Phys.: Conf. Ser. 3152, 012001 (2025)), in `AffineWeyl.tex`. Each discrepancy admits an explicit counterexample proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with an adjusted formulation that validates all downstream results in the paper.

---

### 1. Closed orbit formula for the affine Coxeter element (Eq. (16), `AffineWeyl.tex:159`)

- **Preprint statement (Eq. (16), `AffineWeyl.tex:159`)**: The $\alpha_0$ coefficient in Eq. (16) prints
  $$\frac{1}{4}\left[2r + 2m + q(2r - 2m - q)(-1)^k + 4(r - l + m - n + r)k + 2qk^2\right],$$
  omitting the addition sign `+` between $q$ and $(2r - 2m - q)(-1)^k$ and duplicating $+r$ inside $4(r - l + m - n + r)k$.
- **Counterexamples**: Evaluated on the affine simple root $\alpha_0 = (0, 1, 0, 0, 0)$ (verified in `affineRealRoots` via `Papers.arxiv_2509_01738.rootVec_zero_one_zero_zero_zero_mem_affineRealRoots`), the printed expression `Papers.arxiv_2509_01738.paperAffOrbitClosed` gives $\frac{1}{2}\alpha_0 \neq \alpha_0$ at $k = 0$ and fails at $k = 1$:
  - `Papers.arxiv_2509_01738.affineCoxeter_zpow_zero_rootVec_ne_paperAffOrbitClosed`
  - `Papers.arxiv_2509_01738.affineCoxeter_zpow_one_rootVec_ne_paperAffOrbitClosed`
  - Exact discrepancy identity: `Papers.arxiv_2509_01738.paperAffOrbitClosed_eq_add_error`
- **Formalization**: Restoring the `+` sign after $q$ and removing the duplicate $+r$ gives
  $$\frac{1}{4}\left[2r + 2m + q + (2r - 2m - q)(-1)^k + 4(r - l + m - n)k + 2qk^2\right],$$
  defined in `Papers.arxiv_2509_01738.affOrbitClosed` and proved equal to $\sigma^k(\alpha)$ for all $k, q, r, l, m, n \in \mathbb{Z}$ in `Papers.arxiv_2509_01738.affineCoxeter_zpow_rootVec_eq_affOrbitClosed` (and over $\mathbb{Z}$ via `Papers.arxiv_2509_01738.affineCoxeter_zpow_rootVec`).

---

### 2. Closed orbit formula for the hyperbolic Coxeter element (`AffineWeyl.tex:291`)

- **Preprint statement (`AffineWeyl.tex:291`)**: While equation (29) (`AffineWeyl.tex:243`) correctly writes the fifth spectral term of $\hat{a}(k)$ as $M_5 \lambda_5^k$ with $\lambda_5 = -1$, the displayed matrix-product orbit formula at `AffineWeyl.tex:291` prints
  $$\hat{\sigma}^k(\alpha) = (\alpha_{-1}, \alpha_0, \alpha_1, \alpha_2, \alpha_3) \cdot (M_1 \lambda_1^k + M_1^* \lambda_2^k + M_+ \lambda_+^k + M_- \lambda_-^k + M_5) \cdot (q, r, l, m, n)^\intercal,$$
  omitting the factor $\lambda_5^k = (-1)^k$ on $M_5$. Minor typographical slips also occur at `AffineWeyl.tex:296–297` ($\beta_i$ written in place of $\alpha_i$) and `AffineWeyl.tex:300` (a trailing `+` inside $q + 4r - 3l + 4m - 3n+$).
- **Counterexample**: For odd $k$ and $l \neq n$, the printed expression `Papers.arxiv_2509_01738.paperHypOrbitClosed` differs from $\hat{\sigma}^k(\alpha)$ by $\frac{1 - (-1)^k}{2}(l - n)(\alpha_1 - \alpha_3)$. Evaluated at $k = 1$ on $\alpha_1 = (0, 0, 1, 0, 0)$ (verified in `extRealRoots` via `Papers.arxiv_2509_01738.rootVec_zero_zero_one_zero_zero_mem_extRealRoots`), this gives:
  - `Papers.arxiv_2509_01738.hyperbolicCoxeter_zpow_one_rootVec_ne_paperHypOrbitClosed`
  - Exact error identity and agreement characterization: `Papers.arxiv_2509_01738.paperHypOrbitClosed_eq_add_error`, `Papers.arxiv_2509_01738.hyperbolicCoxeter_zpow_rootVec_eq_paperHypOrbitClosed_of_even`, and `Papers.arxiv_2509_01738.hyperbolicCoxeter_zpow_rootVec_eq_paperHypOrbitClosed_iff` (agreement holds if and only if $k$ is even or $l = n$).
- **Formalization**: Restoring $\lambda_5^k M_5 = (-1)^k M_5$ in `Papers.arxiv_2509_01738.hypSpectralMat` and `Papers.arxiv_2509_01738.hypOrbitClosed` yields `Papers.arxiv_2509_01738.hyperbolicCoxeter_zpow_rootVec_eq_hypOrbitClosed` for all $k, q, r, l, m, n \in \mathbb{Z}$, together with the explicit $k = -2, -1, 1, 2$ formulas (`Papers.arxiv_2509_01738.hyperbolicCoxeter_zpow_neg_two_rootVec`, `Papers.arxiv_2509_01738.hyperbolicCoxeter_zpow_neg_one_rootVec`, `Papers.arxiv_2509_01738.hyperbolicCoxeter_rootVec`, `Papers.arxiv_2509_01738.hyperbolicCoxeter_sq_rootVec`).

---

### 3. Dual coordinate action of $\sigma_0$ and kinetic-energy invariance (Eqs. (31)–(32), `AffineWeyl.tex:318–332`)

- **Preprint statement (Eqs. (31)–(32), `AffineWeyl.tex:318–332`)**: The coordinate formula printed for $\sigma_0(q)$ at lines 318–320 (`Papers.arxiv_2509_01738.paperCoordSigma0`) omits $q_6 \to q_6$ and adds a center-of-mass shift $-(q_2 + q_3)(1, 1, 1, 1, 0, 0)$ relative to the Lorentzian Weyl reflection $\sigma_0(q) = q - (\alpha_0 \cdot q)\alpha_0$ (`Papers.arxiv_2509_01738.weylRefl 1 q`, which sends $(q_1, q_2, q_3, q_4, q_5, q_6) \mapsto (q_4 - q_6, q_2, q_3, q_1 + q_6, q_1 - q_4 + q_5 + q_6, q_6)$); the same shift propagates to the printed Coxeter action $\sigma(q)$ at lines 327–328 (`Papers.arxiv_2509_01738.paperCoordCoxeter`). Because $(1, 1, 1, 1, 0, 0)$ is Lorentz-orthogonal to every simple root, `paperCoordSigma0` preserves all root pairings (`Papers.arxiv_2509_01738.lorentzForm_rootCombReal_paperCoordSigma0`) and `paperCoordCoxeter` agrees with `affineCoxeter` on both `calogeroPotentialTrig` and `calogeroPotentialSeries`. However, line 332 asserts that substituting $q \to p$ into Eqs. (31)–(32) preserves the kinetic energy $H_{\mathrm{kin}} = \frac{1}{2} p \cdot p$, which fails for `paperCoordSigma0`.
- **Counterexample**:
  - `Papers.arxiv_2509_01738.paperCoordSigma0_eq_sub` and `Papers.arxiv_2509_01738.paperCoordCoxeter_eq_sub`
  - `Papers.arxiv_2509_01738.kineticEnergy_paperCoordSigma0_ne` at $p = (0, 1, 1, -2, 0, 0)$ (where $H_{\mathrm{kin}}(p) = 3$ while $H_{\mathrm{kin}}(\sigma_0^{\mathrm{printed}}(p)) = 7$)
  - Exact invariance locus: `Papers.arxiv_2509_01738.kineticEnergy_paperCoordSigma0_eq_iff` (holds if and only if $p_2 + p_3 = 0$ or $p_2 + p_3 = p_1 + p_4$)
- **Formalization**: Using the true orthogonal dual reflection `Papers.arxiv_2509_01738.weylRefl 1` (explicit coordinates `Papers.arxiv_2509_01738.weylRefl_one_coord`) preserves `kineticEnergy` for all $p \in \mathbb{R}^6$ (`Papers.arxiv_2509_01738.kineticEnergy_weylRefl` and `Papers.arxiv_2509_01738.kineticEnergy_apply_of_mem_affineWeylSubgroup`) as well as all root pairings and potentials.

---

### 4. Generator transformation table for $\sigma_3$ on $V_{ij}^s$ and $V_{ij}^c$ (`AffineWeyl.tex:368–369`)

- **Preprint statement (`AffineWeyl.tex:368–369`)**: In the table of generator actions on $V_{ij}^s$ and $V_{ij}^c$, lines 368–369 print $\sigma_3$ as swapping $V^s \leftrightarrow V^c$ in addition to permuting indices $3 \leftrightarrow 4$ (e.g., $V_{12}^s \to V_{12}^c$). However, $\sigma_3$ (`weylRefl 4`, coordinate map `weylRefl_four_coord`) acts solely by $q_3 \leftrightarrow q_4$ with no $q_6$ shift, so it preserves the $V^s$ and $V^c$ types separately while permuting particle indices $3 \leftrightarrow 4$. (Because $V_{ij} = V_{ij}^s + V_{ij}^c$ is symmetric in $s$ and $c$, the combined potential invariance holds in both forms.)
- **Counterexample**: Evaluated on the regular witness `Papers.arxiv_2509_01738.regularConfigExample`:
  - `Papers.arxiv_2509_01738.potSin_zero_one_weylRefl_four_ne_potCos` (proving `potSin 0 1 (weylRefl 4 regularConfigExample) ≠ potCos 0 1 regularConfigExample`).
- **Formalization**: Exact `weylRefl 4` transformation rules `Papers.arxiv_2509_01738.potSin_zero_one_weylRefl_four` through `Papers.arxiv_2509_01738.potCos_two_three_weylRefl_four` (preserving $V^s$ and $V^c$ types under $3 \leftrightarrow 4$), from which affine Weyl invariance `Papers.arxiv_2509_01738.calogeroPotentialTrig_apply_of_mem_affineWeylSubgroup` follows directly.

---

### 5. Infinite-coordinate limit prefactor as $q_6 \to \pm\infty$ (`AffineWeyl.tex:377–382`)

- **Preprint statement (`AffineWeyl.tex:377–382`)**: Line 378 prints
  $$\lim_{q_6 \to \pm\infty} V(q) = 2g \sum_{1 \le i < j \le 4} \frac{1}{(x_i - x_j)^2}$$
  (also writing $x_i$ for $q_i$). Because $\frac{\pi^2}{4 q_6^2} V_{ij}^s(q) \to (q_i - q_j)^{-2}$ while $\frac{\pi^2}{4 q_6^2} V_{ij}^c(q) \to 0$ as $q_6 \to \pm\infty$, the true limiting prefactor is $g$ rather than $2g$.
- **Counterexamples**: For every $g \neq 0$ and any configuration $q$ with pairwise distinct first four coordinates (and concretely at $g = 1$ on `regularConfigExample`):
  - Trigonometric potential: `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialTrig_two_mul_atTop`, `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialTrig_two_mul_atBot`, `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialTrig_regularConfigExample_atTop`, `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialTrig_regularConfigExample_atBot`.
  - Root-string series potential: `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialSeries_two_mul_atTop`, `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialSeries_two_mul_atBot`, `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialSeries_regularConfigExample_atTop`, `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialSeries_regularConfigExample_atBot`.
- **Formalization**: True limit theorems with prefactor $g$ (`Papers.arxiv_2509_01738.a3CalogeroPotential`):
  - `Papers.arxiv_2509_01738.tendsto_calogeroPotentialTrig_atTop` and `Papers.arxiv_2509_01738.tendsto_calogeroPotentialTrig_atBot`
  - `Papers.arxiv_2509_01738.tendsto_calogeroPotentialSeries_atTop` and `Papers.arxiv_2509_01738.tendsto_calogeroPotentialSeries_atBot`
  - Note: `Papers.arxiv_2509_01738.tendsto_two_mul_calogeroPotentialTrig_atTop` and `Papers.arxiv_2509_01738.tendsto_two_mul_calogeroPotentialTrig_atBot` verify the $2g$ limit for $2 V(q)$, matching the full affine root sum `affineRealRootPotential = 2 * affinePosRootPotential`.

## Source & Attribution

- **Title**: *A Calogero Model with root string representatives of infinite order Coxeter orbits*
- **Author(s)**: Andreas Fring
- **Copyright**: Copyright © 2025 Andreas Fring (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01738v1 (`arXiv:2509.01738v1`); DOI: https://doi.org/10.1088/1742-6596/3152/1/012001; J. Phys.: Conf. Ser. 3152, 012001 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers 100% of the mathematical definitions, constructions, computations, and theorems in Sections 1–3 of `AffineWeyl.tex` (`arXiv:2509.01738v1`), formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using Mathlib's `CoxeterMatrix`, `Matrix`, `Polynomial`, and `Trigonometric` libraries together with `PaperLib.GroupTheory.AffineWeyl.Cartan` (`AffineWeyl.affineCartanA`) and `PaperLib.Analysis.SpecialFunctions.Polygamma` (`Real.polygamma_one_one_sub_add`). (Section 4 consists of concluding prose and future directions with no formal theorem claims.)

Five minor typographical/formula discrepancies in `AffineWeyl.tex` are logged in `## Formalization Notes`, each accompanied by a formal counterexample theorem and a sharp amended theorem under standard Lean axioms, with every downstream theorem in the paper proved in full:

1. **Affine Coxeter closed orbit (Eq. (16), `AffineWeyl.tex:159`)**: missing `+` after `q` and duplicate `+ r` in the $\alpha_0$ coefficient — disproved by `Papers.arxiv_2509_01738.affineCoxeter_zpow_zero_rootVec_ne_paperAffOrbitClosed` and `Papers.arxiv_2509_01738.affineCoxeter_zpow_one_rootVec_ne_paperAffOrbitClosed`; repaired by `Papers.arxiv_2509_01738.affOrbitClosed` and `Papers.arxiv_2509_01738.affineCoxeter_zpow_rootVec_eq_affOrbitClosed`.
2. **Hyperbolic Coxeter closed orbit (`AffineWeyl.tex:291`)**: omitted $\lambda_5^k = (-1)^k$ factor on $M_5$ (plus minor typos at lines 296–297 and 300) — disproved at odd $k$ by `Papers.arxiv_2509_01738.hyperbolicCoxeter_zpow_one_rootVec_ne_paperHypOrbitClosed`; repaired by `Papers.arxiv_2509_01738.hypOrbitClosed` and `Papers.arxiv_2509_01738.hyperbolicCoxeter_zpow_rootVec_eq_hypOrbitClosed`.
3. **Printed dual coordinate map $\sigma_0(q)$ (Eqs. (31)–(32), `AffineWeyl.tex:318–332`)**: differs from the true orthogonal reflection `weylRefl 1 q` by a root-orthogonal center-of-mass shift (preserving all root pairings and potentials, but breaking kinetic-energy invariance) — disproved by `Papers.arxiv_2509_01738.kineticEnergy_paperCoordSigma0_ne`; repaired by `Papers.arxiv_2509_01738.weylRefl 1` (`Papers.arxiv_2509_01738.kineticEnergy_weylRefl`).
4. **Action of $\sigma_3$ on $V_{ij}^s$ and $V_{ij}^c$ (`AffineWeyl.tex:368–369`)**: swaps $V^s \leftrightarrow V^c$ instead of permuting particle indices $3 \leftrightarrow 4$ alone — disproved by `Papers.arxiv_2509_01738.potSin_zero_one_weylRefl_four_ne_potCos`; repaired by `Papers.arxiv_2509_01738.potSin_zero_one_weylRefl_four` through `Papers.arxiv_2509_01738.potCos_two_three_weylRefl_four`.
5. **Infinite-coordinate limit prefactor (`AffineWeyl.tex:377–382`)**: prints $2g$ instead of $g$ as $q_6 \to \pm\infty$ — disproved for both trigonometric and series potentials by `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialTrig_two_mul_atTop` / `_atBot` and `Papers.arxiv_2509_01738.not_tendsto_calogeroPotentialSeries_two_mul_atTop` / `_atBot`; repaired by `Papers.arxiv_2509_01738.tendsto_calogeroPotentialTrig_atTop` / `_atBot` and `Papers.arxiv_2509_01738.tendsto_calogeroPotentialSeries_atTop` / `_atBot`.

## Module Map

| Module | Contents & Key Declarations |
|:--- |:--- |
| [`Papers/arxiv_2509_01738.lean`](Papers/arxiv_2509_01738/) | Top-level umbrella importing all eight submodules. |
| [`RootSystem.lean`](Papers/arxiv_2509_01738/RootSystem.lean) | $(4+2)$ Lorentzian form (`lorentzForm`), simple roots and null root (`simpleRoot`, `nullRoot`), extended and affine Cartan matrices (`cartanExt`, `cartanAff` bridged to `AffineWeyl.affineCartanA`), Diophantine norm-$2$ equation (`diophantineQuad`, `extRealRoots`, `affineRealRoots`), Weyl reflections (`weylRefl`), Weyl subgroups (`affineWeylSubgroup`, `hyperbolicWeylSubgroup`), and Coxeter presentations (`coxeterMatrixExt`, `coxeterMatrixAff`, `coxeterHomExt`, `coxeterHomAff`). |
| [`AffineCoxeter.lean`](Papers/arxiv_2509_01738/AffineCoxeter.lean) | Affine Coxeter element $\sigma = \sigma_2\sigma_0\sigma_1\sigma_3$ (`affineCoxeter`), $\mathrm{SL}_5(\mathbb{Z})$ matrix $M$ (`affineCoxeterMat`, `affineCoxeterMatUnit`), $4\times 4$ & $5\times 5$ characteristic polynomials and four-step recurrence (`affineCoxeterMat_four_step`), unique $(A, B, C, D)$ decomposition (`affMat_abcd_unique`, `affineCoxeterMatUnit_zpow_eq_abcd`), infinite order (`not_isOfFinOrder_affineCoxeter`), and Note 1 disproof + adjusted formulation (`affOrbitClosed`). |
| [`RootStrings.lean`](Papers/arxiv_2509_01738/RootStrings.lean) | Six infinite root strings $\gamma_0, \dots, \gamma_5$ (`rootString`, `pCoeff`), Coxeter orbit characterizations for $\gamma_0..\gamma_3$, reflected-orbit realizations and non-single-orbit proofs for $\gamma_4, \gamma_5$ (`not_exists_orbit_rootString_four`, `not_exists_orbit_rootString_five`), the full $48$-entry Table 1 action law and worked reflection chain (`affineCoxeter_rootString_two_even`), $\sigma_i(\Delta) = \Delta$ (`image_weylRefl_succ_affineRealRoots`), and bijections `signedRootStringEquiv` and `posRootStringEquiv`. |
| [`HyperbolicCoxeter.lean`](Papers/arxiv_2509_01738/HyperbolicCoxeter.lean) | Hyperbolic Coxeter element $\hat{\sigma} = \sigma_{-1}\sigma_2\sigma_0\sigma_1\sigma_3$ (`hyperbolicCoxeter`), $\mathrm{GL}_5(\mathbb{Z})$ matrix $\hat{M}$, characteristic polynomial $X^5 - 3X^3 - 3X^2 + 1$, five-step recurrence, nested-radical eigenvalues (`hypLambda1`, `hypLambda2`, `hypLambdaPlus`, `hypLambdaMinus`, `hypLambda5`), infinite order (`not_isOfFinOrder_hyperbolicCoxeter`), spectral matrices and exact all-$k \in \mathbb{Z}$ decomposition (`hyperbolicCoxeterMatUnit_zpow_eq_spectral`), Note 2 disproof + repair (`hypOrbitClosed`), and explicit $k = \pm 1, \pm 2$ formulas. |
| [`TrigonometricPotential.lean`](Papers/arxiv_2509_01738/TrigonometricPotential.lean) | Lorentzian kinetic energy (`kineticEnergy`), coordinate Weyl actions and regular locus (`regularConfigExample`), Note 3 (`paperCoordSigma0`, `kineticEnergy_paperCoordSigma0_ne`), bilateral cosecant/secant Mittag-Leffler series (`hasSum_one_div_add_intCast_sq`, `hasSum_one_div_add_half_add_intCast_sq`), closed trigonometric potential and Hamiltonian (`calogeroPotentialTrig`, `calogeroHamiltonianTrig`), Note 4 (`potSin_zero_one_weylRefl_four_ne_potCos`), full `affineWeylSubgroup` invariance, $q_6 \to \pm\infty$ limit to `a3CalogeroPotential`, and Note 5 disproofs. |
| [`RootStringSeries.lean`](Papers/arxiv_2509_01738/RootStringSeries.lean) | Root-string series potentials $V_j(q)$ (`rootStringPotential`, `calogeroPotentialSeries`, `calogeroHamiltonianSeries`), worked $V_2(q)$ pairing and even/odd series evaluation (`rootStringPotential_two_eq`), closed evaluations of all six $V_j$, equivalence `calogeroPotentialSeries_eq_calogeroPotentialTrig`, full `affineWeylSubgroup` invariance, the 12 `affineCoxeter` generator rules and agreement with `paperCoordCoxeter`, and $q_6 \to \pm\infty$ limits + Note 5 series disproofs. |
| [`RootSpacePotential.lean`](Papers/arxiv_2509_01738/RootSpacePotential.lean) | Infinitude of `affineRealRoots`, `affinePosRealRoots`, `extRealRoots`, `affineWeylSubgroup`, and `hyperbolicWeylSubgroup`; general root-space Calogero potentials and Hamiltonians (`rootSpacePotential`, `hyperbolicCalogeroPotential`, `affineRealRootPotential`, `affinePosRootPotential`) with Weyl invariance; joint `Fin 6 × ℤ` and root-set summability; bijective root-string summation (`affinePosRootPotential_eq_tsum_rootString`), factor-$2$ relation (`affineRealRootPotential_eq_two_mul_affinePosRootPotential`), and bridges to `calogeroPotentialSeries` and `calogeroPotentialTrig`. |
| [`LevelDecomposition.lean`](Papers/arxiv_2509_01738/LevelDecomposition.lean) | Positive Diophantine sum (`posDiophantineRoots`, `posDiophantineRootsAtLevel`) and hyperbolic $q_0 = 0$ slice non-invariance under $\sigma_{-1}$ (`calogeroPotentialTrig_weylRefl_zero_levelZeroWitness_ne`); affine level-$r$ partition (`affLevelRoots`, `affLevelPotential`) with exact cardinalities ($6$ at $r = 0$, $12$ at $r + 1$), non-invariance of level $0$ under $\sigma_0$, level-sum convergence (`hasSum_affLevelPotential_affinePosRootPotential`, `hasSum_affLevelPotential_calogeroPotentialSeries`), and lowest-level coincidence (`affLevelRoots_zero_eq_rootString_set`, `affLevelPotential_zero_eq_rootString_sum`). |

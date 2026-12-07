# Hidden $sl(2)-$Symmetry of the Generalized Landau-Zener Vibronic Model (`arXiv:2502.21145v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of L. M. Nieto and S. Zarrinkamar, *"Hidden $sl(2)-$Symmetry of the Generalized Landau-Zener Vibronic Model"* (`arXiv:2502.21145v1`; *Annals of Physics* **480**, 170126, 2025).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in L. M. Nieto and S. Zarrinkamar, *"Hidden $sl(2)-$Symmetry of the Generalized Landau-Zener Vibronic Model"* (`arXiv:2502.21145v1`), together with Lean 4 counterexamples and amended formulations.

### 1. Gaussian-gauge sign in the first coupled equation (Section 2, Eq. (8))

- **Printed statement**: After substituting $\psi_{1,2}(z) = e^{-z^2/2} y_{1,2}(z)$ into the dimensionless coupled system (Eq. (6)), Eq. (8) prints
  $$\frac{1}{2}\frac{d^2 y_1}{dz^2} - z\frac{dy_1}{dz} - \frac{V}{\hbar\Omega} y_2 + \left((F_2 - F_1)\left(\frac{1}{\hbar m \Omega^3}\right)^{1/2} z + E_1\right) y_1 = 0,$$
  with $+F z$ multiplying $y_1$.
- **Note**: Substituting $\psi_1''(z) = e^{-z^2/2}(y_1'' - 2 z y_1' + (z^2 - 1) y_1)$ into $-\frac{1}{2}\psi_1'' + (\frac{1}{2} z^2 + F z - E_1 - \frac{1}{2})\psi_1 + v\psi_2 = 0$ and multiplying by $-e^{z^2/2}$ reverses the sign of $+F z$, yielding $(-F z + E_1) y_1$ instead of $(+F z + E_1) y_1$.
- **Repair & counterexample (`Papers/arxiv_2502_21145/VibronicModel.lean`)**:
  - `IsGaussianVibronicSol` uses `-F * z + E₁` and is proved equivalent to `IsDimlessVibronicSol` (`isDimlessVibronicSol_iff_isGaussianVibronicSol`).
  - `exists_isDimlessVibronicSol_not_isPaperLine222` exhibits an exact solution ($F = E_1 = E_2 = v = 1$, $y_1(z) = 1$, $y_2(z) = -z + 1$) satisfying `IsDimlessVibronicSol` via `gaussianGauge` while giving a counterexample to `IsPaperLine222VibronicSol`.

### 2. Decoupled fourth-order operator (Section 2, Eq. (9))

- **Printed statement**: Eq. (9) defines the decoupled fourth-order operator as
  $$\widehat{H}_4 y_1 = \frac{1}{4} y_1^{(4)} - z y_1^{(3)} + \left[z^2 + \frac{F}{2} z + \left(\frac{E_1}{2} + \frac{E_2}{2} - 1\right)\right] y_1'' + \left[-F z^2 + z(1 - E_2 - E_1)\right] y_1' + \left[F E_2 z + (E_1 E_2 - v^2)\right] y_1 = 0.$$
- **Note**: Three discrepancies arise from propagating the $+F z$ sign from Eq. (8) and omitting the commutator terms generated when $L_2 = \frac{1}{2}\partial_z^2 - z\partial_z + E_2$ differentiates $(-F z + E_1) y_1$ in $L_1 y_1 = \frac{1}{2} y_1'' - z y_1' + (-F z + E_1) y_1$:
  1. The $y_1''$ coefficient has $-\frac{F}{2} z$ rather than $+\frac{F}{2} z$.
  2. The $y_1'$ coefficient is $F z^2 + z(1 - E_2 - E_1) - F$ (sign reversal on $F z^2$ plus $-F$ from differentiating $-F z y_1$ twice inside $\frac{1}{2}(L_1 y_1)''$).
  3. The $y_1$ coefficient is $-F(E_2 - 1) z + (E_1 E_2 - v^2)$ (sign reversal plus $+F z$ from $-z(L_1 y_1)'$).
- **Repair & counterexample (`Papers/arxiv_2502_21145/VibronicModel.lean`)**:
  - `vibronicQuarticOp` and `vibronicQuarticPolyOp` formalize the exact product $L_2 L_1 - v^2$ (`vibronicSecondOpAnalytic_vibronicFirstOpAnalytic`, `vibronicQuarticPolyOp_eq_comp`), proving full equivalence with `IsVibronicSol` when $V \neq 0$ (`isVibronicSol_iff_vibronicQuarticOp`).
  - `exists_isVibronicSol_paperBeforeTransOp_ne_zero` constructs a physical `IsVibronicSol` solution ($\hbar = m = \Omega = 1, F_1 = -1, F_2 = 0, V = 1, E = 3/2, y_1 = 1, y_2 = -z + 1$) satisfying `vibronicQuarticOp = 0` identically while giving a counterexample to `paperBeforeTransOp = 0` for both $+F$ and $-F$.

### 3. Exceptional energy quantization (Section 3.2, Eqs. (20)–(23))

- **Printed statement**: Using Eq. (9) and Eq. (20), Eqs. (21)–(23) give $E_2 = n$ and $\epsilon = (n + 1) - b^2 / 2 = k - b^2 / 2$ for the $n$-th polynomial level ($n = 0, 1, 2, \dots$).
- **Note**: Substituting the true remainder polynomials (`vibronicRemP₄`, `vibronicRemP₃`, `vibronicRemP₂`) into Zhang's algebraizability criterion $c_1 = -n[(n - 1)a_3 + b_2]$ (Eq. (18)) with $b_2 = F$, $a_3 = 0$, and $c_1 = -F(E_2 - 1)$ yields $-F(E_2 - 1) = -n F$, i.e. $F(n + 1 - E_2) = 0$. For $F \neq 0$, the algebraic quantization condition is
  $$E_2 = n + 1, \qquad \epsilon = (n + 2) - \frac{b^2}{2} \quad (n = \deg y_1 \ge 0).$$
  Because $y_2 = v^{-1} L_1 y_1$ has degree $\deg y_1 + 1 \ge 1$ whenever $F \neq 0$ and $v \neq 0$, the printed $n = 0$ level $E_2 = 0$ ($\epsilon = 1 - b^2 / 2$) admits no nontrivial polynomial solutions, and the $E_2 = 1$ ($\epsilon = 2 - b^2 / 2$) solution has $\deg y_1 = 0$ rather than $1$. (This aligns with the comparison index $k = n + 2$ starting at $k \ge 2$ for polynomial $y_1$ when $F, v \neq 0$.)
- **Repair & counterexample (`Papers/arxiv_2502_21145/HiddenSymmetry.lean`)**:
  - `vibronicRemainder_isQesAlgebraizable_iff`, `vibronicQuarticPolyOp_mapsTo_degreeLT_iff`, `dimlessE₂_eq_add_one_iff_epsilon`, `E₂_eq_natDegree_add_one_of_isGaussianVibronicSol_poly`, and `not_isGaussianVibronicSol_poly_of_E₂_zero` establish the exact $E_2 = n + 1$ spectrum and degree rigidity.
  - `exists_paperEnergyFormula_no_poly_sol` exhibits $\hbar = m = \Omega = 1, F_1 = -1, F_2 = 0, V = 1$ where $E_2 = 0$ has no nonzero polynomial kernel element of `vibronicQuarticPolyOp` and no nontrivial polynomial `IsGaussianVibronicSol`, while at $E_2 = 1$ every nontrivial polynomial solution satisfies `y₁.natDegree = 0`.

### 4. Omitted quotient and pole denominators in the general Bethe ansatz (Section 4, Eq. (25))

- **Printed statement**: Eq. (25) prints the left-hand side of Zhang's (2012) general second-order Bethe ansatz identity as
  $$-c_0 - \sum_{i=1}^n \mathrm{Res}\left[\frac{\widehat{H}_{QES}\, y}{y}, z = z_i\right] = \cdots$$
- **Note**: Both the normalized differential quotient $\frac{\widehat{H}_{QES}\, y(z)}{y(z)}$ and the pole denominators $\frac{1}{z - z_i}$ inside the sum over residues are omitted (cf. Y.-Z. Zhang, *J. Phys. A* **45**, 065206, 2012).
- **Repair & counterexample (`Papers/arxiv_2502_21145/BetheAnsatz.lean`)**:
  - `eval_secondOrderBethe_ansatz_div_nodal` and `eval_secondOrderBethe_div_nodal_generalForm` establish the exact meromorphic identity with $\frac{(P_4 y'' + P_3 y' + P_2 y)(z)}{y(z)} - c_0 - \sum_{i \in s} \frac{\mathrm{Res}_i}{z - r_i}$.
  - `exists_paperGeneralForm_omitted_denom_counterexample` proves both that `paperBrokenGeneralFormLHS` can equal the right-hand side identically for all $z$ while the ODE $P_4 y'' + P_3 y' + P_2 y = 0$ fails, and that at $(P_4, P_3, P_2, y) = (0, 1, X, X)$ and $z = 1$, the printed LHS evaluates to $-1$ whereas the RHS evaluates to $1$ (while the corrected meromorphic identity holds for all $w \neq 0$).

### 5. Fourth-order Bethe ansatz quotient, residues, and parameter restriction (Section 4, Eqs. (26)–(28))

- **Printed statement**: Propagating Eq. (9), Eqs. (26)–(27) replace the $y_1''$ bracket by $z^2 + \frac{F}{2} z + (\frac{E_1}{2} + \frac{E_2}{2} - 1)$, print $-F z^2 + z(1 - E_2 - E_1)$ without $-F$ in Eqs. (26)–(27) (including the $n = 1$ example following Eq. (27)), print $+F E_2 z$ in Eq. (26), and print
  $$v^2 - E_1 E_2 = -F \sum_{i=1}^n z_i + n(n - 1) + n(1 - E_2 - E_1)$$
  in Eq. (28).
- **Note**: For the true decoupled operator `vibronicQuarticPolyOp`, the quotient `eval_vibronicQuarticPolyOp_div_nodal` has $-\frac{F}{2} z$, $+F z^2 + z(1 - E_2 - E_1) - F$, and $-F(E_2 - 1) z$; each Bethe residue (`vibronicQuarticBetheResidue`) includes the constant shift $-F$ and inverted signs on $F$; and the parameter restriction (`vibronicQuarticPolyOp_nodal_eq_zero_iff`) has $+F \sum_{i \in s} r_i$ rather than $-F \sum_{i=1}^n z_i$.
- **Repair & counterexample (`Papers/arxiv_2502_21145/BetheAnsatz.lean`)**:
  - `vibronicQuarticPolyOp_nodal_eq`, `eval_vibronicQuarticPolyOp_div_nodal`, `eval_vibronicQuarticPolyOp_div_nodal_sub_residues`, `vibronicQuarticPolyOp_nodal_eq_zero_iff`, and `vibronicQuarticBetheResidue_singleton` provide the corrected fourth-order Bethe ansatz identities and equivalence.
  - `exists_paperBetheResidue_restrict_discrepancy` evaluates the exact `n = 1` physical solution at $F = 3, E_1 = -1, E_2 = 2, v = 1, z_1 = 1$, where `vibronicQuarticPolyOp (X - 1) = 0`, showing both that the printed `paperQuarticBetheResidue` fails to vanish and that `v ^ 2 - E₁ * E₂ ≠ paperBetheRestrictRHS`.

## Source & Attribution

- **Title**: *Hidden $sl(2)-$Symmetry of the Generalized Landau-Zener Vibronic Model*
- **Author(s)**: L. M. Nieto, S. Zarrinkamar
- **Copyright**: Copyright © 2025 L. M. Nieto, S. Zarrinkamar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.21145 (`arXiv:2502.21145v1`); DOI: https://doi.org/10.1016/j.aop.2025.170126; Ann. Phys. 480, 170126 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, coordinate and gauge transformations, fourth-order decoupling equivalences, hidden `sl(2)` Lie-algebraic decompositions, exceptional-spectrum characterizations, fourth-order Bethe ansatz equations, Schwartz / $L^2(\mathbb{R})$ eigenfunction constructions, and concrete $n = 0, 1$ exact solutions in Sections 2–4 of `arXiv:2502.21145v1` are formalized and verified in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Sections 1 and 5 are non-theorem introduction and outlook prose, and the source contains no figures or tables.

During formalization, five statement/equation discrepancies in `arXiv:2502.21145v1` were identified (stemming from a Gaussian-gauge sign flip, omitted product-rule commutator terms in the fourth-order decoupling, the resulting $n \mapsto n + 1$ shift in the exceptional energy relation, and omitted factors in the general second-order Bethe ansatz formula). Each is proved false as literally printed by an explicit compiling counterexample and replaced by the sharp corrected statement; see `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers.arxiv_2502_21145`)

- [`Papers/arxiv_2502_21145.lean`](Papers/arxiv_2502_21145/) — root export umbrella importing all three paper modules.
- [`Papers/arxiv_2502_21145/VibronicModel.lean`](Papers/arxiv_2502_21145/VibronicModel.lean) — Section 2: coupled two-state vibronic Schrödinger system (`IsVibronicSol`), translation `shiftTransform` (`IsShiftedVibronicSol`), rescaling `scaleTransform` (`IsDimlessVibronicSol`), Gaussian gauge `gaussianGauge` (`IsGaussianVibronicSol`), dimensionless shorthands (`dimlessF`, `dimlessE₁`, `dimlessE₂`, `dimlessV`), smoothness bootstrap (`isFourTimesDiff_of_isGaussianVibronicSol`), and fourth-order operator decoupling (`vibronicQuarticOp`, `vibronicQuarticPolyOp`, `isVibronicSol_iff_vibronicQuarticOp`, `vibronicQuarticPolyOp_eq_comp`), plus counterexamples to Eqs. (8) and (9).
- [`Papers/arxiv_2502_21145/HiddenSymmetry.lean`](Papers/arxiv_2502_21145/HiddenSymmetry.lean) — Section 3: Turbiner–Zhang `sl(2)` realization and QES normal form (`sl2Generators_relations`, `qesSecondOrderOp_preserves_degreeLT`, `qesSecondOrderOp_normal_form`), hidden `sl(2)` decomposition of `vibronicQuarticPolyOp` (`vibronicQuarticPolyOp_eq_qes_decomposition`), algebraizability criterion `F * ((n : 𝕜) + 1 - E₂) = 0` (`vibronicRemainder_isQesAlgebraizable_iff`, `vibronicQuarticPolyOp_mapsTo_degreeLT_iff`), exceptional energy spectrum (`bParam`, `epsilonEnergy`, `dimlessE₂_eq_add_one_iff_epsilon`, `dimlessE₂_swap_eq_add_one_iff_epsilon`), polynomial-degree rigidity (`E₂_eq_natDegree_add_one_of_isGaussianVibronicSol_poly`, `not_isGaussianVibronicSol_poly_of_E₂_zero`), and the Section 3 formalization note witness (`exists_paperEnergyFormula_no_poly_sol`).
- [`Papers/arxiv_2502_21145/BetheAnsatz.lean`](Papers/arxiv_2502_21145/BetheAnsatz.lean) — Section 4: second-order Bethe ansatz bridges (`secondOrderBethe_ansatz_poly_eq`, `eval_secondOrderBethe_div_nodal_generalForm`, `secondOrderBethe_ansatz_eq_zero_iff`) and counterexample to omitted factors in Eq. (25) (`exists_paperGeneralForm_omitted_denom_counterexample`), fourth-order vibronic Bethe residues and restriction (`vibronicQuarticBetheResidue`, `vibronicQuarticBethePoly`, `vibronicQuarticPolyOp_nodal_eq`, `eval_vibronicQuarticPolyOp_div_nodal`, `vibronicQuarticPolyOp_nodal_eq_zero_iff`, `exists_paperBetheResidue_restrict_discrepancy`), Schwartz/$L^2(\mathbb{R})$ lifting (`gaussianPolySchwartz`, `vibronicSchwartzState`, `memLp_vibronicSchwartzState`, `isVibronicSol_vibronicSchwartzState_of_nodal`), and concrete exact physical witnesses (`vibronic_witness_n_zero`, `vibronic_witness_n_one`).

### Supporting General Modules (`PaperLib`)

- `PaperLib.Algebra.Lie.QuasiExactSolvability` — Weyl commutation on `R[X]`, Turbiner–Zhang `sl(2)` differential realization (`IsSl2Triple`, `LieAlgebra.SpecialLinear.sl`), invariance of `Polynomial.degreeLT K (n + 1)`, Zhang's second-order algebraization theorem, and `M_X ∂_X^(k+1) = J₀ ∂_X^k + (n/2) ∂_X^k`.
- `PaperLib.Algebra.Polynomial.BetheAnsatz` — higher nodal residue sums (`nodalSecondSum`, `nodalThirdSum`, `nodalFourthSum`), characteristic-free cyclic vanishing and moment sums, partial-fraction identities for `derivative^[k] (Lagrange.nodal s r)`, and Zhang's (2012) second-order Bethe ansatz equivalence.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2502_21145
lake exe axioms --module Papers.arxiv_2502_21145
```

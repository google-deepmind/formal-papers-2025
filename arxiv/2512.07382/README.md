# Formalization of `arXiv:2512.07382v2` (Polyanin)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrei D. Polyanin, *Two-dimensional nonlinear Schrödinger equations with
potential and dispersion given by arbitrary functions: Reductions and exact solutions*
(`arXiv:2512.07382v2`; published in *Open Journal of Mathematical Sciences* 10 (2026), 173–194,
DOI: `10.30538/oms2026.0279`).

## Source & Attribution

- **Title**: *Two-dimensional nonlinear Schrödinger equations with potential and dispersion given by arbitrary functions: Reductions and exact solutions*
- **Author(s)**: Andrei D. Polyanin
- **Copyright**: Copyright © 2026 Andrei D. Polyanin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.07382 (`arXiv:2512.07382v2`); Open Journal of Mathematical Sciences 10 (2026), 173–194; doi:10.30538/oms2026.0279
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source file: `Polyanin_arXiv_2026.03.02v2.tex` (`arXiv:2512.07382v2`).

### 1. Sign Discrepancy in Section 4.3 Semi-Inverse Formula `(eq91*)` and Examples 9–10

1. **Equation `(eq91*)` (`Polyanin_arXiv_2026.03.02v2.tex:1026`)**
   - **Compiled statement**: Solving ODE `(e02)` (`:1014`),
     $$\rho^{-1}(\rho h'_\rho)'_\rho - C_1 r + r g(r) = 0, \qquad h = r f(r),$$
     for $g$, equation `(eq91*)` writes
     $$g = C_1 + \rho^{-1}(\rho h'_\rho)'_\rho r^{-1}.$$
   - **Discrepancy and repair**: Rearranging `(e02)` gives a minus sign on the radial operator term:
     $$g = C_1 - \rho^{-1}(\rho h'_\rho)'_\rho r^{-1}.$$
   - **Formalization**: `Papers.arxiv_2512_07382.eq91star_counterexample` exhibits a concrete
     solution-profile witness ($f \equiv 1$, $C_1 = 0$, $h(\rho) = \rho^2 + 1$, $r = h$,
     $g(r) = 4 r^{-1}$) satisfying the compiled formula `(eq91*)` on $\rho > 0$ whose residual in
     `(e02)` at $\rho = 1$ is $8 \neq 0$, giving a counterexample to `(e02)`, `SolvesRadialPolarSystem`,
     `SolvesRadialNLSE2D`, and `SolvesNLSE2DOn`. The repaired semi-inverse statement is proved in
     `Papers.arxiv_2512_07382.radialTimePeriodic_semiInverse_repaired_polar` and
     `Papers.arxiv_2512_07382.radialTimePeriodic_semiInverse_repaired`.

2. **Example 9, Equation `(eq93xx)` (`Polyanin_arXiv_2026.03.02v2.tex:1042,1047`; Example 6 in `v1`)**
   - **Compiled statement**: With $h(\rho) = a\rho^2 + b$ (so $\rho^{-1}(\rho h'_\rho)'_\rho = 4a$),
     the text applies `(eq91*)` to obtain $g(r) = C_1 + 4 a r^{-1}$.
   - **Discrepancy and repair**: Under the corrected sign in `(e02)`, the compatible potential is
     $g(r) = C_1 - 4 a r^{-1}$.
   - **Formalization**: `Papers.arxiv_2512_07382.example9_counterexample` refutes the compiled
     formula ($a = b = 1$, $f \equiv 1$, $C_1 = 0$, residual $8 \neq 0$ at $\rho = 1$), while
     `Papers.arxiv_2512_07382.example9_repaired` and
     `Papers.arxiv_2512_07382.example9_repaired_witness` verify the repaired potential.

3. **Example 10, Equation `(eq93)` (`Polyanin_arXiv_2026.03.02v2.tex:1069,1074`; Example 7 in `v1`)**
   - **Compiled statement**: With $h(\rho) = (a\rho^2 + b)^{-1}$ (so
     $\rho^{-1}(\rho h'_\rho)'_\rho = 4a h^2 - 8ab h^3$), the text applies `(eq91*)` to obtain
     $g(r) = C_1 + 4 a r f^2(r) - 8 a b r^2 f^3(r)$.
   - **Discrepancy and repair**: Under the corrected sign in `(e02)`, both dispersion-dependent
     terms reverse sign, giving $g(r) = C_1 - 4 a r f^2(r) + 8 a b r^2 f^3(r)$.
   - **Formalization**: `Papers.arxiv_2512_07382.example10_counterexample` refutes the compiled
     formula ($a = 1$, $b = 0$, $f \equiv 1$, $C_1 = 0$, residual $8 \neq 0$ at $\rho = 1$), while
     `Papers.arxiv_2512_07382.example10_repaired` and
     `Papers.arxiv_2512_07382.example10_repaired_witness` verify the repaired potential.

### 2. Boundary Behavior of `(eq600)` and 1D Operator Typo in `(eq51)` (`v2` Additions)

1. **Condition `(eq600)` at $h = 0$ and Decay Limits (`Polyanin_arXiv_2026.03.02v2.tex:426,504,539,706`)**
   - **Compiled statement**: Condition `(eq600)` requires $f \ge 0$, $f'_r \ge 0$, and $f \not\equiv 0$
     on $r \ge 0$. Line `504` (and line `706`) states that under `(eq600)` and $h \ge 0$, the implicit
     relation $r f(r) = h$ defines a single-valued function $r$; line `539` (and line `614`) asserts
     under `(eq600)` that $r(x) \to 0$ as $x \to \pm\infty$ in Examples 1 and 3.
   - **Discrepancy and repair**: For every $h > 0$, `(eq600)` (together with continuity of $f$) indeed
     guarantees a unique solution $r > 0$ (`Papers.arxiv_2512_07382.eq600_existsUnique_of_pos`,
     used in `example1_amplitude_exists_unique` through `example8_amplitude_exists_unique`) and
     a unique strict maximum at $-q/k$ (`example1_soliton_qualitative_eq600`). However, if $f$
     vanishes on an initial interval $[0, a]$ ($a > 0$), e.g. the $C^2$ dispersion
     $f(r) = \max(0, r - 1)^3$, then at $h = 0$ every $r \in [0, 1]$ satisfies $r f(r) = 0$
     (`Papers.arxiv_2512_07382.eq600_zero_counterexample`), and in Example 1 `(eq08ad)` the
     unique positive amplitude satisfies $r(x) \to 1 \neq 0$ as $x \to \infty$
     (`Papers.arxiv_2512_07382.example1_eq600_limit_counterexample`). Both uniqueness at $h = 0$
     (`eq600_existsUnique_iff_of_nonneg`) and decay to $0$ (`example1_soliton_qualitative`,
     `example2_soliton_qualitative`, `example3_soliton_qualitative`,
     `example7_soliton_qualitative`, `example8_soliton_qualitative`) hold sharply when `(eq600)` is
     strengthened by $f(r) > 0$ for $r > 0$.

2. **Example 4, Equation `(eq51)` (`Polyanin_arXiv_2026.03.02v2.tex:640–643`)**
   - **Compiled statement**: Using the 2D ansatz `(new01)` ($r = r(x)$, $\varphi = A t + B y + C$)
     and potential `(eq102)` $g(r) = A - a k^2 r^{-1} + (B^2 + k^2) f(r)$, equation `(eq51)` prints
     the 1D spatial equation $i u_t + [f(|u|)u]_{xx} + [A - a k^2 |u|^{-1} + (B^2 + k^2) f(|u|)] u = 0$.
   - **Discrepancy and repair**: With the 2D Laplacian $\Delta[f(|w|)w]$ of `(eq00b)`, the $y$-term
     $[f(|w|)w]_{yy} = -B^2 f(r) w$ cancels $B^2 f(|w|) w$, so `(new01)` solves the 2D NLSE for all
     $A, B, C$ (`Papers.arxiv_2512_07382.example4_solvesNLSE2D`). In the literally printed 1D
     equation `(eq51)` omitting $[f(|u|)u]_{yy}$, the PDE residual equals $B^2 r_0(x) f(r_0(x))$
     (`Papers.arxiv_2512_07382.example4_eq51_iff`), so `(eq51)` holds if and only if
     $B = 0$ or $f(r_0(x)) = 0$ and fails otherwise (`Papers.arxiv_2512_07382.example4_eq51_counterexample`).

3. **Example 5, Degenerate Case $C_2 = 0$ (`Polyanin_arXiv_2026.03.02v2.tex:660–672`)**
   - Nondegenerate equianharmonic invariants $C_2 \neq 0$ are formalized via `Real.weierstrassP`
     (`example5_weierstrass_second_deriv`, `example5_weierstrass_solvesNLSE2DOn`,
     `example5_weierstrass_witness`), while the degenerate limit $C_2 = 0$ ($g_2 = g_3 = 0$) is
     formalized via the rational limit $h(x) = \frac{6}{a (x + C_1)^2}$
     (`example5_degenerate_second_deriv`, `example5_degenerate_solvesNLSE2DOn`,
     `example5_degenerate_witness`).

### 3. Minor Notation Typos in Compiled `v2` Text (Not Affecting Mathematical Claims)

- Line `354`: `[f(|w|)w]_{yy} = [(h_y + i h \varphi_y) e^{i\varphi}]_x = ...` writes subscript `_x` instead of `_y` in the intermediate expression.
- Line `424`: Prose calls $f = f(r)$ "the potential function" when stating dispersion conditions `(eq600)`.
- Line `457`: Prose writes `and \beta B^2 > \gamma` right before listing all three cases `>`, `<`, and `=`.
- Line `893`: Prose writes $2t u'_z$ for $2t r'_z$.
- Line `918`: Prose cites `(eq03)` instead of `(x03)`.
- Line `1255`: Equation `(new07)` writes $r = r(x, y)$, $\varphi = At + \xi(x, y)$ in the polar-coordinate Section 4.7 while describing the polar analogue of `(new05)` in $(\rho, \theta)$.

## Scope & Module Inventory

All declarations live in `namespace Papers.arxiv_2512_07382` and are proved strictly under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no
additional axioms.

The formalization covers all compiled mathematical definitions, symmetries, coordinate
transformations, reductions, qualitative soliton statements, power-law elementary families,
Weierstrass elliptic solutions, Bessel/modified-Bessel closed-form solutions, and exact quadrature
solutions in Sections 2, 3, and 4 of `Polyanin_arXiv_2026.03.02v2.tex` (`arXiv:2512.07382v2`).

- `Papers/arxiv_2512_07382/Defs.lean`: Partial derivative operators (`pdx`, `pdy`, `pdt`),
  `laplacian2D`, `Δ` bridge on `EuclideanSpace ℝ (Fin 2)`, `radialOp`, `polarWave`, and global
  and domain-restricted PDE solution predicates (each bundling pointwise `t`-differentiability and
  spatial `C^2` regularity) for `(eq00a)`, `(eq00b)`, `(eq04)`, `(eq04ab)`, `(eq01b)`, `(eq01c)`,
  and `(eq04b)`.
- `Papers/arxiv_2512_07382/SymmetriesAndTransform.lean`: Section 2.1 Euclidean formulation,
  parametric semi-inverse setup `(eqxx)`, symmetries `(eq00c)` (`w₁`, `w₂`) and `(eq00cc)` (`w₃`),
  Section 2.2 polar-wave transformation `(eq02)`–`(eq04)`, and Remark 2 conservation law.
- `Papers/arxiv_2512_07382/CartesianSolitons.lean`: Sections 3.1–3.2 constant-amplitude traveling
  waves `(eq05ab)`, one-coordinate stationary reductions `(new01)`–`(new02)`, first integrals and
  quadratures `(eq06*****)`–`(eq06******)`, power-law explicit elementary families (`β B² > γ`,
  `β B² < γ`, `β B² = γ`), and Remarks 3–4.
- `Papers/arxiv_2512_07382/CartesianSemiInverse.lean`: Section 3.3 semi-inverse method
  `(eq90)`–`(eq91)`, differential constraint `(eq200)`–`(eq201)`, `(eq600)` implicit solvability
  analysis and boundary counterexamples, Examples 1–2 (`(eq08aa)`–`(eq08dd)`, `(eq500)`),
  Example 3 Gaussian and power-law solitons (`(eq400)`–`(eq420)`), Example 4 periodic trig family
  (`(eq100)`–`(eq102)`) and `(eq51)` analysis, and Example 5 Weierstrass `℘` (`(eq900)`) and
  degenerate rational family.
- `Papers/arxiv_2512_07382/CartesianTwoVarSolitons.lean`: Section 3.4 two-coordinate stationary
  reductions `(eq05*)`–`(eq05**)`, Example 6 Helmholtz families (`trigTrig`, `trigHyp`, `hypHyp`,
  radial `J₀/Y₀/I₀/K₀`, and polar `J_n/Y_n/I_n/K_n` with punctured-plane Cartesian lifts),
  Examples 7–8 traveling-profile solitons (`(nn01)`–`(nn02)`, `(e100)`), and Remark 5 `(new05)`.
- `Papers/arxiv_2512_07382/CartesianTimeDep.lean`: Section 3.5 generalized separable quadratic-phase
  solutions `(eqq02)`–`(ad06)` (all four cases `1°`–`4°`), Section 3.6 functional separation
  `(x02)`–`(x07)`, and Section 3.7 traveling-wave ODE reduction `(new10)`–`(new12)` (with
  pointwise differentiability/`C^2` regularity bundled in `SolvesQuadPhaseODEOn` and
  `SolvesTravelingWaveODEOn`).
- `Papers/arxiv_2512_07382/PolarTransform.lean`: Section 4.1 polar coordinate transformation
  `(eq04ab)`, Section 4.2 radial reductions `(eq01b)`, `(eq01c)`, `(eq04b)` and Cartesian lifting,
  and Section 4.7 two-dimensional reductions `(new07)`–`(new09)` (with matching regularity).
- `Papers/arxiv_2512_07382/PolarStationary.lean`: Section 4.3 `(e01)`–`(e02)`, counterexamples and
  repaired solutions for `(eq91*)`, Example 9 `(eq93xx)`, and Example 10 `(eq93)`, Example 11
  Bessel/modified-Bessel solutions (`J₀`, `Y₀`, `I₀`, `K₀`), Section 4.6 `(nn20)`–`(nn21)`,
  Example 12 (`J_ν`, `Y_ν`, `I_ν`, `K_ν` plus punctured-plane `SolvesNLSE2DOn` lifts for
  `C₂ = ±n`), Remark 7 `(nn22)` angular periodicity and rotation invariance, and Remark 8
  `(nn23)`–`(nn24)`.
- `Papers/arxiv_2512_07382/PolarRadialNonstationary.lean`: Sections 4.4 and 4.5 nonstationary radial
  solutions `(eq05b)`–`(eq08b)`, Remark 6, and `(eq09b)`–`(eq10f)` (with pointwise
  differentiability bundled in `SolvesRadialQuadPhaseODEOn`).

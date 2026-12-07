# Some Novel Aspects of the Plane Pendulum in Classical Mechanics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Avinash Khare and Avadh Saxena, *Some Novel Aspects of the Plane Pendulum in Classical Mechanics* (`arXiv:2512.12169v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during formalization of Avinash Khare and Avadh Saxena, *Some Novel Aspects of the Plane Pendulum in Classical Mechanics* (`arXiv:2512.12169v1`, `pendulum4.tex`), together with the corresponding Lean 4 counterexample theorems and sharp amended theorems in `namespace Papers.arxiv_2512_12169`.

### 1. Section III — First Anharmonic Plane Pendulum (`θ_{tt} = -a θ + b θ^3`)

1. **`Eq. (1.24)` (period of Solution VI)**:
   - **Source text**: States `T(n) = 4 K(n) √(48 n / ((1 - √n)^2 a A^2))`.
   - **Note**: Because `b A^2 = 8 √n β^2 / (1 - √n)^2` and `b = a / 6`, the exact scale relation is `β^2 = (1 - √n)^2 a A^2 / (48 √n)`, so the numerator under the radical is `48 √n` rather than `48 n`.
   - **Lean verification**: Counterexample [`solutionVI_eq124_counterexample`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean) (`n = 1 / 4`, `β = 1`, `A = √(384 / 17)`); amended theorem [`solutionVI_periodic`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean).

2. **`Eq. (1.26)` (two-kink superposition for Solution VI)**:
   - **Source text**: Identifies `B = √n / (1 - √n)` with `n sn^2(Δ, n) / dn^2(Δ, n)` via `sn^2(Δ, n) = 1 / √n` and writes the prefactor denominator as `|b|`.
   - **Note**: For `0 < n < 1`, `1 / √n > 1` exceeds the real range `[-1, 1]` of `sn(Δ, n)`, so no real shift `Δ ∈ ℝ` satisfies `B = n sn^2(Δ, n) / dn^2(Δ, n)`; furthermore, algebraically `A dn^2(Δ, n) / (2 sn(Δ, n)) = √(2 n) β / √b`, so the denominator is `√b` rather than `|b|`.
   - **Lean verification**: [`solutionVI_no_real_shift`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean), [`solutionVI_two_kink_coeff`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean), and [`solutionVI_two_kink`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean).

3. **`Eqs. (1.29)–(1.31)` (Solution VII)**:
   - **Source text**: `Eq. (1.29)` states `2 b A^2 = β^2` for `θ(t) = A √n sn(β t, n) / (1 + dn(β t, n))`, leading to `A^2 = 6 / (2 - n)` in `Eq. (1.30)` and `T(n) = 4 K(n) √(3 / (a A^2))` in `Eq. (1.31)`.
   - **Note**: Differentiating `θ(t)` yields `2 b A^2 = n β^2` (missing factor `n` on the right-hand side of `Eq. (1.29)`), so `A^2 = 6 n / (2 - n)` and `T(n) = 4 K(n) √(3 n / (a A^2))`.
   - **Lean verification**: Counterexample [`solutionVII_eq129_counterexample`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean); amended theorems [`solutionVII_ode`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean), [`solutionVII_pendulum_amplitude`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean), and [`solutionVII_periodic`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean).

4. **`Eqs. (1.33)–(1.35)` (Solution VIII)**:
   - **Source text**: `Eq. (1.33)` states `2 b A^2 = β^2` for `θ(t) = A √n cn(β t, n) / (D + dn(β t, n))` (`D^2 = 1 - n`), leading to `A^2 = 6 / (2 - n)` in `Eq. (1.34)` and `T(n) = 4 K(n) √(3 / (a A^2))` in `Eq. (1.35)`.
   - **Note**: Differentiating `θ(t)` yields `2 b A^2 = n β^2` (missing factor `n` in `Eq. (1.33)`), so `A^2 = 6 n / (2 - n)` and `T(n) = 4 K(n) √(3 n / (a A^2))`.
   - **Lean verification**: Counterexample [`solutionVIII_eq133_counterexample`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean); amended theorems [`solutionVIII_ode`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean), [`solutionVIII_pendulum_amplitude`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean), and [`solutionVIII_periodic`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean).

5. **`Eqs. (1.37)–(1.39)` (Solution IX)**:
   - **Source text**: States `2 b A^2 = (D^2 - 1) β^2`, `2 b B^2 = (D^2 - 1 + n) β^2`, and `a = (1 - 2 n) β^2 / 2` with `D > 1` for `θ(t) = √n (A cn(β t, n) + i B sn(β t, n)) / (D + dn(β t, n))`, propagating into `Eqs. (1.38)` and `(1.39)`.
   - **Note**: Those are the defocusing-sign conditions; for the focusing equation `θ_{tt} = -a θ + b θ^3` (`Eq. (1.5)`) with real `A, B, a, b > 0`, the exact relations require `0 < D^2 < 1 - n`, `2 b A^2 = (1 - D^2) β^2`, `2 b B^2 = (1 - D^2 - n) β^2`, and `a = (2 - n) β^2 / 2`.
   - **Lean verification**: Counterexample [`solutionIX_eq137_counterexample`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean); amended theorems [`solutionIX_ode`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean), [`solutionIX_pendulum_amplitude`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean), and [`solutionIX_periodic`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean).

6. **`Eqs. (1.41)–(1.42)` (Solution X)**:
   - **Source text**: `Eq. (1.41)` writes `2 b n A^2 = (D^2 - 1 + n) β^2` for `θ(t) = √n (A sn(β t, n) + i B cn(β t, n)) / (D + dn(β t, n))`, propagating an extra `n` into the denominator of `Eq. (1.42)`.
   - **Note**: Because `θ(t)` already carries an overall `√n` factor, the exact ODE relation is `2 b A^2 = (D^2 - 1 + n) β^2`, giving `A^2 = 6 (D^2 - 1 + n) / (2 - n)`.
   - **Lean verification**: Counterexample [`solutionX_eq141_counterexample`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean); amended theorems [`solutionX_ode`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean) and [`solutionX_pendulum_amplitude`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean).

### 2. Appendix A — Second Anharmonic Plane Pendulum (`θ_{tt} = -a θ + b θ^3 - d θ^5`)

7. **`Eqs. (A5)–(A7)` (Solution I)**:
   - **Source text**:
     - `Eq. (A5)` writes `(D - 1) a = ((4 + n) D + 4 - 5 n) β^2`, `(D - 1) b A^2 = (D (2 D - n) - 2 (1 - n)) β^2`, and `(D - 1) d A^4 = (3 / 4) (D - 1) (D^2 + (1 - n)) β^2`.
     - `Eq. (A6)` writes `(12 - 5 n) D^4 - 2 n D^3 + (13 n^2 + 54 n - 64) D^2 + 62 n (1 - n) D + (52 - 57 n) (1 - n) = 0` and states that `D = 2` yields roots `n ∈ (0, 1)`.
     - `Eq. (A7)` writes `A^2 = 6 (2 D^2 - D n - 2 (1 - n)) / ((4 + n) D + 4 - 5 n)`.
   - **Note**:
     - In `Eq. (A5)`, the left-hand prefactor is `(D + 1)` (with `4 (D + 1) a` in the first relation) and the third factor is `D^2 - (1 - n)` rather than `D^2 + (1 - n)`.
     - Under the true ODE relations, `b^2 / (a d) = 10 / 3` is equivalent to `8 (2 D^2 - D n - 2 (1 - n))^2 = 5 ((4 + n) D + 4 - 5 n) (D - 1) (D^2 - (1 - n))`, which is strictly positive for all `D > 1` and `0 ≤ n ≤ 1` (so no Solution I exists for `Eq. (A1)` with `a, b, d > 0`); moreover, at `D = 2` the verbatim `Eq. (A6)` polynomial evaluates to `8 ≠ 0` at `n = (27 - √681) / 6`.
     - In `Eq. (A7)`, the numerator prefactor is `24` rather than `6`.
   - **Lean verification**: Counterexamples [`secondAnharmonicSolI_paper_eqA5_erratum`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), [`paper_eqA6_D2_erratum`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), and [`secondAnharmonicSolI_paper_eqA7_erratum`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean); non-existence and amended theorems [`secondAnharmonicSolI_ode`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), [`secondAnharmonicSolI_quartic_iff`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), [`secondAnharmonicSolI_no_pendulum_constraint`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), and [`secondAnharmonicSolI_amplitude_repaired`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean).

8. **`Eqs. (A9)–(A11)` (Solution II)**:
   - **Source text**:
     - `Eq. (A9)` writes `(D + 1) a = ((4 n + 1) D + 4 n - 5) β^2`.
     - `Eq. (A10)` writes `(8 + 4 n - 24 n^2) D^2` for the quadratic `D^2` coefficient and states that `D ≥ 4` is required for `0 < n < 1`.
     - `Eq. (A11)` writes `A^2 = 6 (2 n D^2 - D + 2 (1 - n)) / ((4 + n) D + 4 n - 5)`.
   - **Note**:
     - In `Eq. (A9)`, the left-hand side is `4 (D + 1) a`.
     - In `Eq. (A10)`, the `D^2` coefficient is `(3 + 24 n - 24 n^2) D^2`; while `1 < D ≤ 3` admits no root, `D = 7 / 2 < 4` already yields a valid root `n = (197 + √10585) / 1080 ∈ (0, 1)`.
     - In `Eq. (A11)`, the numerator prefactor is `24` rather than `6` and the denominator begins with `(4 n + 1) D` rather than `(4 + n) D`.
   - **Lean verification**: Counterexamples [`secondAnharmonicSolII_paper_eqA9_erratum`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), [`secondAnharmonicSolII_paper_eqA10_erratum`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), [`paper_eqA10_D2_erratum`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), [`secondAnharmonicSolII_D_seven_halves_exists`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), and [`secondAnharmonicSolII_paper_eqA11_erratum`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean); amended theorems [`secondAnharmonicSolII_ode`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), [`secondAnharmonicSolII_quartic_iff`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean), and [`secondAnharmonicSolII_amplitude_repaired`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean).

### 3. Appendix B — First Anharmonic Hyperbolic Plane Pendulum (`θ_{tt} = -a θ - b θ^3`)

9. **`Eqs. (B10)`, `(B14)`, `(B21)`, `(B39)` (periods of Solutions II, III, V, VII)**:
   - **Source text**: States `T(n) = 4 K(n) √(6 / (a A^2))` in `Eqs. (B10)`, `(B14)`, `(B21)` and `T(n) = 4 K(n) √(6 (D^2 - 1) / (a A^2))` in `Eq. (B39)`.
   - **Note**: Because `2 b A^2 = β^2` (or `2 b A^2 = (D^2 - 1) β^2`) and `b = a / 6`, we have `a A^2 = 3 β^2` (or `a A^2 = 3 (D^2 - 1) β^2`), so the factor inside the radical is `3` rather than `6` (the verbatim periods are off by `√2`).
   - **Lean verification**: Counterexamples [`hypSolII_eqB10_counterexample`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean), [`hypSolIII_eqB14_counterexample`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean), [`hypSolV_eqB21_counterexample`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean), and [`hypSolVII_eqB39_counterexample`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean); amended theorems [`hypSolII_periodic`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean), [`hypSolIII_periodic`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean), [`hypSolV_periodic`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean), and [`hypSolVII_periodic`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean).

10. **`Eqs. (B18)–(B20)` (Solution V)**:
    - **Source text**: `Eq. (B18)` writes `θ(t) = A dn(β t, n) + B √m cn(β t, n)`, and `Eqs. (B19)–(B20)` claim this solves the defocusing equation `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) with `a = (1 + n) β^2 / 2 > 0`.
    - **Note**: The modulus parameter is `√n` (not `√m`), and `θ(t) = A dn(β t, n) + B √n cn(β t, n)` satisfies the focusing equation `θ_{tt} = +a θ - b θ^3`, never the defocusing equation `θ_{tt} = -a θ - b θ^3` when `a ≠ 0` and `A ≠ 0`.
    - **Lean verification**: Disproof and counterexample [`hypSolV_not_defocusingCubic`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean) and [`hypSolV_eqB19_counterexample`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean); amended theorem [`hypSolV_ode_repaired`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean).

11. **`Eq. (B27)` (real two-kink superposition for Solution VI)**:
    - **Source text**: Writes `θ(t) = (2 √n / (a √(1 + n - 6 √n))) (sn(β t + Δ, n) + sn(β t - Δ, n))` using `B = √n / (1 - √n) = n sn^2(Δ, n) / dn^2(Δ, n)`.
    - **Note**: For `0 < n < 1`, `n sn^2(Δ, n) / dn^2(Δ, n) = √n / (1 - √n)` requires `sn^2(Δ, n) = 1 / √n > 1`, which has no solution `Δ ∈ ℝ`; no real shift `Δ` satisfies `Eq. (B27)`.
    - **Lean verification**: [`hypSolVI_no_real_delta`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean) and counterexample [`hypSolVI_eqB27_counterexample`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean).

12. **`Eqs. (B44)–(B46)` (Solution IX)**:
    - **Source text**: `Eq. (B44)` writes `2 b n A^2 = (1 - D^2 - n) β^2` for `θ(t) = √n (A sn(β t, n) + i B cn(β t, n)) / (D + dn(β t, n))`, propagating an extraneous `n` into `Eqs. (B45)–(B46)`, and `Eq. (B46)` additionally writes `6` instead of `3` under the radical.
    - **Note**: The true relation is `2 b A^2 = (1 - D^2 - n) β^2`, giving `A^2 = 6 (1 - D^2 - n) / (2 - n)` and `T(n) = 4 K(n) √(3 (1 - D^2 - n) / (a A^2))`.
    - **Lean verification**: Counterexample [`hypSolIX_eqB46_counterexample`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean); amended theorems [`hypSolIX_ode`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean), [`hypSolIX_pendulum_amplitude_repaired`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean), and [`hypSolIX_periodic`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean).

13. **`Eqs. (B48)–(B50)` (Solution X)**:
    - **Source text**: `Eq. (B48)` writes `2 b n B^2 = (D^2 + n - 1) β^2` for `θ(t) = √n (A cn(β t, n) + i B sn(β t, n)) / (D + dn(β t, n))`, while `Eqs. (B49)–(B50)` copy-paste `(1 - D^2 - n)` and an extra factor `n` from Solution IX (`A^2 = 6 (1 - D^2 - n) / (n (2 - n))` and `T(n) = 4 K(n) √(6 (1 - D^2 - n) / (n a A^2))`).
    - **Note**: The true relations are `2 b B^2 = (D^2 - 1 + n) β^2`, `A^2 = 6 (D^2 - 1) / (2 - n)`, and `T(n) = 4 K(n) √(3 (D^2 - 1) / (a A^2))` (for `D > 1`, `1 - D^2 - n < 0` makes the verbatim radicand in `Eq. (B50)` strictly negative).
    - **Lean verification**: Counterexamples [`hypSolX_eqB48_counterexample`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean), [`hypSolX_eqB49_counterexample`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean), and [`hypSolX_eqB50_counterexample`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean); amended theorems [`hypSolX_ode`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean), [`hypSolX_pendulum_amplitude_repaired`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean), and [`hypSolX_periodic`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean).

14. **`Eq. (B56)` (two-pulse superposition for Solution XI)**:
    - **Source text**: Writes `θ(t) = (2 / a) √(3 / (6 √(1 - n) - (2 - n))) (dn(β t - K(n)/2, n) - dn(β t + K(n)/2, n))`.
    - **Note**: Because `A^2 = 48 (1 - √(1 - n))^2 / (√(1 - n) (6 √(1 - n) - (2 - n)))` is independent of `a`, the exact two-pulse superposition prefactor is `± 2 √3 / √(6 √(1 - n) - (2 - n))` without the extraneous `1 / a` factor.
    - **Lean verification**: Counterexample [`hypSolXI_eqB56_counterexample`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean); amended theorem [`hypSolXI_two_pulse_repaired`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean).

## Source & Attribution

- **Title**: *Some Novel Aspects of the Plane Pendulum in Classical Mechanics*
- **Author(s)**: Avinash Khare, Avadh Saxena
- **Copyright**: Copyright © 2025 Avinash Khare, Avadh Saxena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12169 (`arXiv:2512.12169v1`); arXiv nlin.PS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2512_12169` and are exported via [`Papers/arxiv_2512_12169.lean`](Papers/arxiv_2512_12169/):

- [`Papers/arxiv_2512_12169/Equations.lean`](Papers/arxiv_2512_12169/Equations.lean): Governing differential equations (`Eqs. (1)–(21), (33), (1.3)–(1.5), (2.1), (A1)–(A2), (B1)–(B2)`), Jacobi elliptic parameter conventions (`m = k^2`), discrete symmetries, scaling laws, `m = 0` trigonometric and `m → 1⁻` hyperbolic limits, and Appendix C identities (`Eqs. (C1)–(C12)`).
- [`Papers/arxiv_2512_12169/AnsatzConnections.lean`](Papers/arxiv_2512_12169/AnsatzConnections.lean): Sections IIa–IIb (`Eqs. (4)–(31)`), including forward and inverse half-angle and hyperbolic ansatz transformations connecting the static sine-Gordon (`SG`), static sinh-Gordon (`SHG`), plane pendulum, inverted pendulum, and hyperbolic plane pendulum equations, together with the 5 exact real/complex solutions of `Eq. (3)` and 4 exact solutions of `Eq. (19)` and their correspondence equivalences.
- [`Papers/arxiv_2512_12169/QuarterAngleSolutions.lean`](Papers/arxiv_2512_12169/QuarterAngleSolutions.lean): Section IIc (`Eqs. (32)–(47)`), including the quarter-angle transformation `θ(t) = 4 arctan(w(t))` (`Eq. (32)`), the rational-polynomial master equation `Eq. (33)`, and the 5 exact real, imaginary, and PT-invariant solutions (`Eqs. (34)–(47)`).
- [`Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean`](Papers/arxiv_2512_12169/FirstAnharmonicPendulum.lean): Section III (`Eqs. (1.1)–(1.51)`), covering the harmonic approximation, the cubic Duffing truncation `θ_{tt} = -a θ + b θ^3` (`Eq. (1.5)`), all 12 exact real and complex PT-invariant solutions (`Solutions I–XII`), period formulas, and the two-kink superposition identity (`Eq. (1.25)`).
- [`Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean`](Papers/arxiv_2512_12169/EllipticAndSecondAnharmonic.lean): Section IV (`Eqs. (2.1)–(2.11)`) and Appendix A (`Eqs. (A1)–(A11)`), covering the elliptic pendulum `θ_{tt} = -a sn(θ, m) / dn(θ, m)`, its `m = 0` and `m → 1⁻` limits, small-angle Taylor expansion (`Eq. (2.4)`), isochronism at `m = 1 / 2` (`Eq. (2.7)`), parameter transfers for `m < 1 / 2` and `m > 1 / 2` (`Eqs. (2.8)–(2.11)`), and the quintic Duffing truncation (`Appendix A`, `Solutions I–II`).
- [`Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean`](Papers/arxiv_2512_12169/HyperbolicFirstAnharmonic.lean): Appendix B (`Eqs. (B1)–(B42)`), covering the hyperbolic plane pendulum harmonic approximation, the defocusing cubic Duffing truncation `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`), Solutions I–VIII, period formulas, `n → 1⁻` and `t → ±∞` limits, and the Jacobi addition identity `Eq. (B26)`.
- [`Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean`](Papers/arxiv_2512_12169/HyperbolicRationalSolutions.lean): Appendix B (`Eqs. (B43)–(B56)`), covering Solutions IX–XI, exact `a > 0` parameter thresholds, period and half-period formulas, and the two-pulse `dn` superposition (`Eqs. (B55)–(B56)`).

## Scope & Verification

All theorems in `Papers.arxiv_2512_12169` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`. Where formulas in `arXiv:2512.12169v1` contain typographical or sign slips that fail under the paper's standing assumptions, `## Formalization Notes` documents each discrepancy alongside its Lean counterexample theorem and sharp amended theorem.

# Smoothness of Solutions to the Telegraph Equation on the Half-Line

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey A. Simonov, *"Smoothness of solutions to the initial-boundary value problem for the telegraph equation on the half-line with a locally summable potential"*, `arXiv:2503.09397` (`arXiv:2503.09397v1`, submitted 2025-03-12).

All definitions, intermediate lemmas, propositions, theorems, remarks, and corollaries of the paper are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or `sorry`s, under namespace `Papers.arxiv_2503_09397` and exported via `Papers/arxiv_2503_09397.lean`. Two minor intermediate formula discrepancies in displayed equations of `main.tex` are formally disproved by explicit counterexamples and repaired cleanly in the formalization without affecting any lemma, theorem, or corollary statement; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Smoothness of solutions to the initial-boundary value problem for the telegraph equation on the half-line with a locally summable potential*
- **Author(s)**: Sergey A. Simonov (St. Petersburg Department of Steklov Mathematical Institute of the Russian Academy of Sciences; Alferov Academic University of the Russian Academy of Sciences)
- **Copyright**: Copyright © 2025 Sergey A. Simonov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09397v1 (`arXiv:2503.09397v1`, submitted 2025-03-12); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

The formalization uses canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers throughout:

- State vector space $\mathbb{C}^n$: `EuclideanSpace ℂ (Fin n)` (`Vec n`), matrix potential values `Matrix (Fin n) (Fin n) ℂ` (`Mat n`) acting via `Matrix.toEuclideanCLM` (`OpMat n`).
- Inner and finite-horizon $L^2$ spaces: `Lp (Vec n) 2 (volume.restrict (Ioi 0))` (`HalfLineL2 n`), `Lp (Vec n) 2 (volume.restrict (Ioo 0 T))` (`IntervalL2 n T`), and `Lp (kerLMax hq) 2 (volume.restrict (Ioo 0 T))` (`OuterSpaceL2 hq T`).
- Weak derivatives and Sobolev spaces: `TauCeti.HasWeakLineDerivOn`, classical/weak $W^2_1([a, b]; \mathbb{C}^n)$ (`IsInW21On`, `HasClassicalW21DerivsOn`), and Hilbert Sobolev space $\mathcal{H}^2([0, T]; \mathbb{C}^n)$ (`IntervalH2 n T`).
- Unbounded operators, Friedrichs extension, and Vishik boundary triple: `LinearPMap`, `PaperLib.Analysis.UnboundedOperator.{EssentialSelfAdjoint,Friedrichs}` (`LMinOp`, `L0Op`, `LMaxOp`, `LFriedrichs`, `Gamma1`, `Gamma2`, `lambdaCLE`, `LambdaTCLE`).
- Invertibility of $I + A^T_{\mathcal{L}}$ on $L^2((0, T); \mathbb{C}^n)$: `PaperLib.Analysis.IntegralEquation.Volterra.L2` (`volterraUpperL2L`, `oneAddVolterraUpperL2CLE`, `inv_one_add_volterraUpperL2L_eq_sub_add_sub`), proved for continuous-kernel Volterra operators of arbitrary norm via factorial Neumann series decay.

## Result Correspondence

| Paper Result (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Vishik boundary triple $(\mathcal{K}; \Gamma_1, \Gamma_2)$, $\lambda$, $\Lambda^T$, $\alpha^T \leftrightarrow \alpha^T_{\mathrm{v}}$ | `Gamma1`, `Gamma2`, `lambdaCLE`, `LambdaTCLE`, `isAlphaSolutionOn_iff_isAlphaVSolutionOn`, `isAlphaSolutionOn_unique` | `BoundaryTriple.lean` |
| Goursat kernel $v = v_0 + \tilde v$, $w = w_0 + \tilde w$, Neumann existence & uniqueness | `vOp`, `vtOp`, `eq_vOp_of_eq_vZeroOp_add_vStepOp`, `wOp`, `wtOp`, `continuousOn_wOp`, `norm_wOp_le`, `vtXi`, `vtEta`, `wtT`, `wtX` | `GoursatKernel.lean`, `GoursatRegularity.lean` |
| Convolution integrability (Lemma 1, lines 447–449) | `lemma_convolution`, `integrableOn_q_conv_Icc`, `integrableOn_q_shear_dx_Icc`, `integrableOn_q_shear_dt_Icc` | `ConvolutionLemma.lean` |
| $L^1$ regularity & wave identity for $\tilde w$ (Lemma 2, lines 521–531) | `lemma_wt_regularity`, `wtT_sub_diag_eq_integral_wtTT`, `wtX_sub_zero_left_eq_integral_wtXX`, `integrableOn_sq_integral_norm_wtXX` | `WavePhysicalFTC.lean`, `WaveRegularity.lean` |
| Non-existence of classical PDE for discontinuous $q$ (Remark 1, lines 533–535) | `remark_nowhere_classical_wave_eq` | `NowhereClassicalWave.lean` |
| Telegraph Duhamel solution $u^{f_{\mathrm{v}}}_{\beta}$ (Theorem 1, lines 537–553) | `theorem_solution_on`, `theorem_solution` | `TelegraphSolution.lean` |
| Strong $\mathcal{H}$-differentiability $\dot u^{f_{\mathrm{v}}}_{\beta} = (u^{f_{\mathrm{v}}}_{\beta})_t$ (Lemma 3, lines 638–640) | `hasDerivWithinAt_uBetaVec_on`, `hasDerivAt_uBetaVec`, `lemma_3` | `SmoothWaves.lean` |
| Equivalence $u^{f_{\mathrm{v}}}_{\beta}$ solves $\alpha^T_{\mathrm{v}}$ (Theorem 2, lines 630–632) | `theorem_2_on`, `theorem_2` | `SmoothWaves.lean` |
| Closure $\overline{W^T} : \mathcal{F}^T \xrightarrow{\sim} \mathcal{U}^T$ and $\mathcal{U}^T = L^2((0,T); \mathbb{C}^n)$ (Corollary 1, lines 679–681) | `WOp_isClosable`, `WOp_closure_eq`, `WTClosureCLE`, `reachableSubspace_eq_halfLineCutoffSubmodule`, `corollary_1` | `Corollary1.lean` |
| Control operator isomorphism $W^T_{\mathrm{v}}$ in $\mathcal{H}^2([0,T]; \mathbb{C}^n)$ (Theorem 3, lines 691–693) | `WT_vH2CLE`, `theorem_isomorphism` | `SobolevIsomorphism.lean` |
| Joint non-vacuity witness across Theorems 1, 2, 3, Lemma 3, and Corollary 1 | `joint_nonvacuity_witness` | `Corollary1.lean` |

## Module Map

- `Defs.lean` — Core carriers, $L_{1,\mathrm{loc}}$ / $L^2$ / Hermitian potential predicates, $W^2_1$ and $\mathcal{H}^2$ Sobolev spaces, and smooth controls.
- `GoursatKernel.lean` — Characteristic/physical Goursat Volterra equation $v = v_0 + Vv$, uniform Neumann convergence, and $w = w_0 + \tilde w$.
- `GoursatRegularity.lean` — First-order derivatives $v_\xi, v_\eta, \tilde v_\xi, \tilde v_\eta, \tilde w_t, \tilde w_x$ and integral representations.
- `GoursatSecondDeriv.lean` — Second-order characteristic/physical derivatives $\tilde v_{\xi\xi}, \tilde v_{\eta\eta}, \tilde w_{tt}, \tilde w_{xx}$, continuous remainder $\widehat w$, and repaired Eq. (28).
- `CarathODE.lean` — Carathéodory ODE existence, uniqueness, Gronwall bounds, Lagrange identity, and $W^2_1$ characterizations.
- `SchrodingerOperator.lean` — Preminimal, closed minimal, and maximal Schrödinger operators ($L_{\min}$, $L_0$, $L_{\max}$) and Naimark's adjoint theorem $L_0^* = L_{\max}$.
- `PovznerWienholtz.lean` — Compact cutoff energy estimates, Friedrichs extension $L$ with domain $\mathrm{Dom}\,L_{\max} \cap \{y(0)=0\}$, and $\mathrm{Dom}\,L_0$.
- `BoundaryTriple.lean` — Finite-dimensional kernel $\mathcal{K} = \ker L_{\max}$, Vishik's boundary triple $(\mathcal{K}; \Gamma_1, \Gamma_2)$, $\lambda$, $\Lambda^T$, and $\alpha^T / \alpha^T_{\mathrm{v}}$ energy uniqueness.
- `ConvolutionLemma.lean` — Fubini-based $L^1$ estimates for shear-quadratic convolutions (Lemma 1).
- `WavePhysicalFTC.lean` — Physical FTC identities for $\tilde w_t$ and $\tilde w_x$, plus a.e. slicewise second derivatives.
- `WaveRegularity.lean` — Strong measurability, Lemma 2, and finite $b_3 < \infty$ bound on $\int_0^T (\int_x^T \|\tilde w_{xx}(x, s)\|\,ds)^2\,dx$.
- `NowhereClassicalWave.lean` — Remark 1 counterexample for piecewise-constant discontinuous $q$.
- `TelegraphSpatialDeriv.lean` — Finite-horizon smooth controls, Duhamel formula `uBeta`, spatial derivatives $u_x, u_{xx}$, and spatial FTC.
- `TelegraphSolution.lean` — Time derivatives $u_t, u_{tt}$, two-fold integration by parts, and Theorem 1.
- `H2Embedding.lean` — Interval reflection $Y^T$, Sobolev embedding $\mathcal{H}^2([0,T]; \mathbb{C}^n) \hookrightarrow C^1([0,T]; \mathbb{C}^n)$, and causal potential cutoff.
- `SobolevSmoothing.lean` — Square extension of $w(x, s)$, $L^2$ invertibility (`WT_vL2CLE`), Banach space $C^1([0,T]; \mathbb{C}^n)$, and $L^2 \to C \to C^1$ smoothing.
- `SobolevIsomorphism.lean` — Step 3 smoothing $C^1 \to \mathcal{H}^2$, truncated Neumann inversion of $I + A^T$, Theorem 3, and counterexamples for the two intermediate-formula discrepancies.
- `SmoothWaves.lean` — `HalfLineL2` embedding `uBetaVec`, $\mathcal{H}$-valued Taylor bound, Lemma 3, and Theorem 2.
- `ControlSpace.lean` — Isometric zero extension $L^2((0,T); \mathbb{C}^n) \hookrightarrow L^2((0,\infty); \mathbb{C}^n)$, density of $\dot{\mathcal{F}}^T_{\mathrm{v}}$ and $\dot{\mathcal{F}}^T$, and locally summable $W^T_{\mathrm{v}}$ (`WT_vL2CLE_loc`).
- `Corollary1.lean` — Unbounded operators $W^T_{\mathrm{v}}$ and $W^T$, closure isomorphism $\overline{W^T} : \mathcal{F}^T \xrightarrow{\sim} \mathcal{U}^T$, $\mathcal{U}^T = L^2((0,T); \mathbb{C}^n)$, Corollary 1, and joint non-vacuity witness.

## Formalization Notes

Formalization target: Sergey A. Simonov, *"Smoothness of solutions to the initial-boundary value problem for the telegraph equation on the half-line with a locally summable potential"*, `main.tex` (`arXiv:2503.09397`, `arXiv:2503.09397v1`, submitted 2025-03-12).

No theorem, lemma, remark, or corollary statement in the paper is affected; both discrepancies below occur solely in intermediate displayed expressions during proofs and are formally disproved and repaired under standard Lean axioms.

### 1. Integration limits and matrix multiplication order in $\tilde w_{tt}$ (Eq. (28), `main.tex:399-400, 411-431`)

- **Compiled source (`main.tex`, lines 399–400 and 417–422, `arXiv:2503.09397v1`)**:
  In Eq. (28) for $\tilde w_{tt}(x, t)$, the first two quadratic terms inside $\frac{1}{8}(\cdots)$ are printed as
  $$q\!\left(\frac{t + x}{2}\right)\int_{t}^{\frac{t+x}{2}} q(\tau)\,d\tau - q\!\left(\frac{t - x}{2}\right)\int_0^t q(\tau)\,d\tau,$$
  with integration limit $t$ in place of $x$ (arising from substituting $\frac{\eta - \xi}{2} = x$ in lines 399–400 as $t$). In addition, lines 399–400 and 417–422 write $q(\cdot) \int q(\tau)\,d\tau$ instead of $\bigl(\int q(\tau)\,d\tau\bigr) q(\cdot)$, reversing non-commuting matrix multiplication relative to Eqs. (26) and (27).
- **Counterexample witness (standard Lean axioms)**:
  `Papers.arxiv_2503_09397.erratum_w_tt_eq_counterexample` (`Papers/arxiv_2503_09397/SobolevIsomorphism.lean`) proves for every $n \ge 1$ that the constant potential $q(\tau) = I$ satisfies all standing assumptions (`IsLocallySummablePotential`, `IsHermitianPotential`, and `IsPositiveDefiniteL0`), yet the literal right-hand side `wttLiteralPaperRHS q x t` differs from the exact second derivative `wtTT q x t` by $\frac{x - t}{4} I \neq 0$ for $0 \le x < t$ (failing equality at $(x, t) = (0, 2)$ and a.e. failing $\partial_t^2 \tilde w(0, t)$ on $(0, \infty)$).
- **Repair**:
  `wtTT` and `wtTT_eq` in `GoursatSecondDeriv.lean` replace the limit $t$ with $x$ and preserve the left-acting order $q(\tau) \cdot (\cdots)$ from Eqs. (26) and (27), yielding the exact Fubini--FTC identities in `WavePhysicalFTC.lean` and Theorem 1 in `TelegraphSolution.lean`.

### 2. Sign error in $(A^T f_{\mathrm{v}})''(x)$ (Theorem 3 proof, `main.tex:724-742`)

- **Compiled source (`main.tex`, lines 740–741, `arXiv:2503.09397v1`)**:
  In the proof of Theorem 3, the displayed formula for $(A^T f_{\mathrm{v}})''(x)$ has a minus sign before the final integral term:
  $$-\int_x^T \left(\frac{q\bigl(\frac{s + x}{2}\bigr) - q\bigl(\frac{s - x}{2}\bigr)}{4}\right) f_{\mathrm{v}}'(s)\,ds$$
  instead of a plus sign ($+$). Integrating by parts $\int_x^T w_0(x, s) f_{\mathrm{v}}(s)\,ds$ and differentiating twice in $x$ produces $+$, matching the sign in the proof of Theorem 1 (`main.tex`, line 607).
- **Counterexample witness (standard Lean axioms)**:
  `Papers.arxiv_2503_09397.erratum_AT_second_deriv_sign_counterexample` (`Papers/arxiv_2503_09397/SobolevIsomorphism.lean`) proves for every $n \ge 1$ and $T = 2$ that the potential $q(\tau) = (1 + \tau) I$ satisfies `IsLocallySummablePotential`, `IsHermitianPotential`, `IsPositiveDefiniteL0`, and `IsL2PotentialOn 2 q`, and $f_{\mathrm{v}}(s) = s e_0$ defines an element $u \in \mathcal{H}^2([0, 2]; \mathbb{C}^n)$, yet `ATSecondDerivLiteralPaperRHS` differs from the actual second weak derivative of $A^T u$ by $\frac{x(2 - x)}{2} e_0 \neq 0$ a.e. on $(0, 2)$.
- **Repair**:
  `AC1SecondDeriv` and `AC1SecondDeriv_eq_repaired_main` in `SobolevIsomorphism.lean` use the repaired $+$ sign (via exact change-of-variables integrals in `AC1SecondDeriv`), leaving the boundedness and isomorphism statement of Theorem 3 (`theorem_isomorphism`) completely intact.

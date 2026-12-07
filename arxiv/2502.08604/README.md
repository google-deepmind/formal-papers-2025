# Formalization of `arXiv:2502.08604v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gaspard Ohlmann, *Scattering of Rational Solutions to the Half-Wave Maps Equation* (`arXiv:2502.08604v2`, math.AP, 2025-02-27; source: `Final.tex`).

All declarations in `Papers.arxiv_2502_08604` compile with zero `sorry` placeholders under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and no extra axioms. Six minor source omissions and sign/limit typos identified during formalization are documented with explicit counterexamples and amended statements in [Formalization Notes](#formalization-notes).

## Formalization Notes

This section records six minor mathematical omissions and sign/limit typos identified in Gaspard Ohlmann, *Scattering of Rational Solutions to the Half-Wave Maps Equation*, `arXiv:2502.08604v2` (`Final.tex`). Each item is paired with zero-`sorry` counterexample theorem(s) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_2502_08604/Errata.lean`](Papers/arxiv_2502_08604/Errata.lean) (`namespace Papers.arxiv_2502_08604`) and sharp amended formulation(s) proved in the main formalization modules.

---

### 1. Sub-unit target speed condition in the creation theorem

- **Source location**: `Final.tex:303–316` and `Final.tex:1011–1025` (Section 3 approximate initial condition lemma), `arXiv:2502.08604v2`.
- **Note**: Theorem `\ref{thm:creationForN}` assumes only that target speeds $\omega_1, \dots, \omega_N \in \mathbb{R}$ are pairwise distinct ($\omega_j \neq \omega_k$ for $j \neq k$), without requiring $|\omega_j| < 1$. However, for any 1-soliton rational solution of `(HWM-S)`, the algebraic constraints $|\mathbf{m}_0| = 1$, $\mathbf{s}_1 \cdot \mathbf{s}_1 = 0$, and $\mathbf{s}_1 \cdot (\mathbf{m}_0 + \bar{\mathbf{s}}_1 / (x_1 - \bar{x}_1)) = 0$ force the pole velocity $\dot{x}_1(t)$ to be real and satisfy $|\dot{x}_1(t)| < 1$ (`singleSoliton_poleVelocity_real_and_lt_one` in `Defs.lean`). Hence no solution can track a target speed with $|\omega_1| \ge 1$ within small $\varepsilon > 0$.
- **Formalized counterexample**: `Papers.arxiv_2502_08604.errata_creationForN_unit_speed` (`Errata.lean`), taking $N = 1$, $\omega_0 = 2$, and $\varepsilon = 1/2$.
- **Formalization**: Hypothesis `hω_lt : ∀ j, |ω j| < 1` is added in `Papers.arxiv_2502_08604.lemma_approx_initial_condition` and `Papers.arxiv_2502_08604.theorem_creationForN` (`Creation.lean`), under which both results hold in full.

---

### 2. Pole-velocity ordering hypothesis for immediate monotone separation

- **Source location**: `Final.tex:953–979` (Section 2.3 Corollary of `Proposition \ref{scattering}`), `arXiv:2502.08604v2`.
- **Note**: The Corollary in Section 2.3 asserts that $\alpha_0 = D - 16 N S / \nu > 0$ at $t = 0$ (or $t_0$) suffices for global evolution governed directly by `Proposition \ref{scattering}` — in particular, immediate linear separation $|\operatorname{Re}(x_j(t)) - \operatorname{Re}(x_k(t))| \ge D + (\nu/2) t$ for all $t \ge 0$. When two well-separated poles initially move toward one another ($\operatorname{Re}(x_0(0)) < \operatorname{Re}(x_1(0))$ while $\operatorname{Re}(\dot{x}_0(0)) > \operatorname{Re}(\dot{x}_1(0))$), `α₀ > 0` can still hold, yet $|\operatorname{Re}(x_0(t)) - \operatorname{Re}(x_1(t))|$ strictly decreases on $(0, \delta)$ instead of growing above $D$.
- **Formalized counterexample**: `Papers.arxiv_2502_08604.errata_corollary_localAlpha_needs_sameOrder` (`Errata.lean`), constructing explicit constraint-satisfying 2-soliton initial data with $D = 40$, $\nu = 8/5 > 0$, $\alpha_0 \ge 20 > 0$, and $\frac{d}{dt}\big|_{t=0^+} (\operatorname{Re}(x_1(t)) - \operatorname{Re}(x_0(t))) = -8/5 < 0$.
- **Formalization**:
  1. `Papers.arxiv_2502_08604.corollary_localAlpha` and `Papers.arxiv_2502_08604.theorem_localCondition_ordered` (`LocalExistence.lean`) include the ordering condition `SameOrderAsSpeeds m₀ s₀ x₀` so that `Proposition \ref{scattering}` applies from $t = t_0$.
  2. Independently, the main local theorem `\label{thm:localCondition}` (`Final.tex:266–299`) *does* hold unconditionally without `SameOrderAsSpeeds` (poles may first approach and pass each other before scattering as $t \to +\infty$), and is proved in full without `SameOrderAsSpeeds` in `Papers.arxiv_2502_08604.theorem_localCondition` (`SystematicScattering.lean`) via Gershgorin–Rouché eigenvalue separation on the Lax matrix `L(t₀)`.

---

### 3. Distinct asymptotic speeds in the scattering equivalence $(C_1) \iff (C_2) \iff (C_3)$

- **Source location**: `Final.tex:419–447` (Section 2.1 equivalence Lemma), `arXiv:2502.08604v2`.
- **Note**: Condition $(C_1)$ requires linear pole separation $|x_j(t) - x_k(t)| \ge \eta t$ ($\eta > 0$, $j \neq k$), which forces distinct asymptotic speeds. As written in Section 2.1, $(C_2)$ and $(C_3)$ omit $v_j \neq v_k$ ($j \neq k$). Consequently, a multi-soliton traveling wave with common velocity $v_1 = v_2 = 0$ and distinct poles satisfies $(C_3)$ and $(C_2)$ while keeping $|x_0(t) - x_1(t)|$ constant, violating $(C_1)$.
- **Formalized counterexample**: `Papers.arxiv_2502_08604.errata_C2_not_imp_C1` (`Errata.lean`), using the 2-soliton Blaschke traveling wave at velocity $0$ with poles $i, 2i$.
- **Formalization**: `ScatteringConditionC2Distinct` and `ScatteringConditionC3Distinct` (`ScatteringConditions.lean`) require `Function.Injective v`, and `scattering_conditions_equiv` / `scattering_conditions_equiv_global` establish $(C_1) \iff (C_{2,\mathrm{distinct}}) \iff (C_{3,\mathrm{distinct}})$.

---

### 4. Sign in the boxed asymptotic spin matrix formula

- **Source location**: `Final.tex:1775–1844` (Section 4.2 Theorem, boxed displays at `Final.tex:1815` and `1820`), `arXiv:2502.08604v2`.
- **Note**: The two boxed formulas for the asymptotic spin matrix $R_j^+ = R_j^-$ carry a leading minus sign (`- (E₁, …, E_N) ℋ [P] E_{jj} [P]⁻¹ F`), whereas the proof calculation in the same section (`Final.tex:1851, 1979, 2010`) produces a `+` sign (because $X(t) - x I$ already appears in $(x I - X(t))^{-1} = -(X(t) - x I)^{-1}$).
- **Formalized counterexample**: `Papers.arxiv_2502_08604.errata_scatteringMap_boxed_sign` (`Errata.lean`), evaluating the 1-soliton stationary Blaschke solution ($P = I_1$, $v = 0$, $a = i$) and proving `pauliC (s 0 0) = asymptoticSpinMat hsol P 0` and `pauliC (s 0 0) ≠ -asymptoticSpinMat hsol P 0`.
- **Formalization**: `asymptoticSpinMat` and `Papers.arxiv_2502_08604.theorem_scatteringMap_identity` (`ScatteringMap.lean`) use the corrected `+` sign matching the proof and the residue expansion.

---

### 5. Uniform upper bound on pole imaginary parts in Lemma `isolated`

- **Source location**: `Final.tex:2792–2811` (Appendix C), `arXiv:2502.08604v2`.
- **Note**: Lemma `\ref{isolated}` considers an arbitrary rational function $F(t,x)$ in $\dot{H}^{1/2}(\mathbb{R})$ with bounded spins and an isolated pole $x_{i_0}(t_p)$ ($|x_{i_0}(t_p) - x_j(t_p)| \ge \delta$), asserting $\langle A_{i_0}, A_{i_0}\rangle \to 0$ along a subsequence whenever $\|F\|_{\dot{H}^{1/2}} \to 0$. Without a uniform upper bound on $\operatorname{Im}(x_{i_0}(t_p))$, the pole can escape vertically to $+i\infty$, shrinking the $\dot{H}^{1/2}$ norm as $\pi / \operatorname{Im}(x_{i_0})^2 \to 0$ while the spin $A_{i_0}$ remains constant and nonzero.
- **Formalized counterexample**: `Papers.arxiv_2502_08604.errata_isolated_unbounded_im` (`Errata.lean`), taking $K = 1$, constant nonzero spin $c(p, 0) = (1, i, 0)$, and pole $z(p, 0) = (p + 1) i$.
- **Formalization**: `Papers.arxiv_2502_08604.lemma_isolated` and `Papers.arxiv_2502_08604.lemma_isolated_pauliC` (`IsolatedPoleDecay.lean`) include `hM : ∀ p, (z p i₀).im ≤ M`. Along any rational HWM solution, this upper bound holds automatically because $\sum_j \operatorname{Im}(x_j(t))$ is conserved (`sum_pole_im_const` in `Defs.lean`). In Corollary `\ref{bij}` (`Final.tex:2889–2906`), `lemma_isolated` is applied only to the fixed target poles $y_k$, so `corollary_bij_of_seq`, `corollary_bij`, and `corollary_bij_ratSolPerturb` require no upper bound on $\operatorname{Im}(x_j(t))$.

---

### 6. Spins-to-zero theorem in Appendix C (`Final.tex:2934–3006`)

- **Source location**: `Final.tex:2934–3006` (Appendix C Theorem), `arXiv:2502.08604v2`.
- **Note**: Three aspects of the standalone final theorem of Appendix C require clarification:
  1. The statement and proof displays (`Final.tex:2942, 2986, 2996`) write $t \to 0$, which is a typo for $t \to +\infty$ as used in the proof (`Final.tex:2980`, "for $t$ large enough").
  2. Unlike the preceding Appendix C theorem (`Final.tex:2662–2689`), this statement does not assume that $\mathbf{m}$ solves `(HWM)`. Indeed, for any nontrivial ($N > 0$) rational solution of `(HWM)`, $\|\mathbf{m}(t) - \mathbf{m}_0\|_{\dot{H}^{1/2}}$ is strictly positive and conserved in time (`homSobolevNorm_ratSolPerturb_half_const`, `homSobolevNorm_ratSolPerturb_half_pos`, `not_tendsto_sobolev_zero_of_pos` in `SobolevToCoeffs.lean`), so the premise $\|\mathbf{m}(t) - \mathbf{m}_0\|_{\dot{H}^{1/2}} \to 0$ is impossible for every $N > 0$ HWM solution.
  3. For general (non-HWM) rational functions satisfying $X(t) = U(t)[X(0) + t L(0)] U^{-1}(t)$ with bounded spins $A_j$, the literal statement (with $t \to +\infty$) fails for two independent reasons: (a) if $L(0)$ has an eigenvalue with positive imaginary part, a pole can escape vertically ($\operatorname{Im}(x_1(t)) = t + 1 \to +\infty$) so $\|\mathbf{m}(t) - \mathbf{m}_0\|_{\dot{H}^{1/2}} \to 0$ with constant nonzero spin; (b) even when $L(0)$ is Hermitian with real eigenvalues, $U(t)$ is unitary with $U(0) = I$, $\operatorname{Im}(x_j(t)) = 1$ is constant, the poles are pairwise distinct for all $t \in \mathbb{R}$, and all spins are everywhere nonzero and nilpotent, a repeated eigenvalue of $L(0)$ allows two poles to collide asymptotically ($x_1(t) - x_0(t) \to 0$) with opposite constant nonzero spins whose $\dot{H}^{1/2}$ contributions cancel (`Final.tex:3003` regroups poles with bounded differences, which only forces the sum of colliding residues to vanish).
- **Formalized counterexamples**:
  - `Papers.arxiv_2502_08604.errata_sobolevToZero_unbounded_im` (`Errata.lean`): $N = 1$, $X_0 = L_0 = [i]$, $U(t) = I_1$, $x_0(t) = (t + 1) i$ ($t \ge 0$), constant nonzero spin $(1, i, 0)$.
  - `Papers.arxiv_2502_08604.errata_sobolevToZero_colliding_poles` (`Errata.lean`): $N = 3$, Hermitian $L_0$ with real eigenvalues $\{0, 0, 1\}$, unitary $U(t)$ with $U(0) = I_3$, diagonal $X_0 = \operatorname{diag}(i, i - 1, i + 1)$, constant $\operatorname{Im}(x_j(t)) = 1$, strictly distinct poles $x_0(t) = i$, $x_1(t) = i + (t - \sqrt{t^2 + 4})/2 \to i$, $x_2(t) = i + (t + \sqrt{t^2 + 4})/2$, and everywhere-nonzero nilpotent spins $s_0(t) = s_*$, $s_1(t) = -s_*$, $s_2(t) = (1 + t^2)^{-1} s_*$.
- **Formalization**: Three non-vacuous results are proved in `SobolevToCoeffs.lean`:
  1. `Papers.arxiv_2502_08604.theorem_sobolevToZero_implies_spinsToZero_of_sep` and `Papers.arxiv_2502_08604.theorem_sobolevToZero_implies_spinsToZero_of_sep_ratSolPerturb` (under bounded $\operatorname{Im}(x_j)$ and eventual uniform pole separation).
  2. `Papers.arxiv_2502_08604.theorem_sobolevToZero_implies_spinsToZero_of_distinctRealEigenvalues` (under $X(t) = U(t)[X_0 + t L_0] U(t)^{-1}$ with $L_0$ diagonalizable and pairwise distinct real eigenvalues, with unconditional non-vacuity witness `Papers.arxiv_2502_08604.exists_nonvacuous_sobolevToZero_distinctRealEigenvalues`).
  3. `Papers.arxiv_2502_08604.not_tendsto_sobolev_zero_of_pos` (via `homSobolevNorm_ratSolPerturb_half_const` and `homSobolevNorm_ratSolPerturb_half_pos`, showing that $\dot{H}^{1/2} \to 0$ cannot occur for any $N > 0$ rational HWM solution).

## Source & Attribution

- **Title**: *Scattering of Rational Solutions to the Half-Wave Maps Equation*
- **Author(s)**: Gaspard Ohlmann
- **Copyright**: Copyright © 2025 Gaspard Ohlmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08604 (`arXiv:2502.08604v2`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Paper Results Mapped to Lean 4

Every compiled definition, lemma, proposition, theorem, and corollary in `Final.tex` is formalized in `namespace Papers.arxiv_2502_08604`:

| Source Section / Label | Mathematical Result | Lean 4 Declaration(s) |
| --- | --- | --- |
| Sec. 1.1 (`HWM-S`, `HWM-M`, `CM-S`, `CM-M`, `CONS-S`, `CONS-M`) | Rational $N$-soliton ansatz, constraints, HWM equivalence with Calogero–Moser spin/pole ODEs, $\sum_j \dot{x}_j$ & $\sum_j \operatorname{Im}(x_j)$ conservation, Blaschke traveling waves | `IsRationalHWMSolutionOn`, `SatisfiesConstraints`, `isRationalHWMSolutionOn_iff_ode`, `sum_pole_im_const`, `isRationalHWMSolution_blaschkeTravelingWave` (`Defs.lean`) |
| Sec. 1.1 (`defLBMatsuno`, `LaxMatsuno`, `defS`, `propMatsuno`) | Half-spin factorization, Lax pair $L'=[B,L]$, $S'=[B,S]$, $X'=L+[B,X]$, explicit resolvent & doubled-matrix formulas | `halfSpinE`, `halfSpinXi`, `laxL`, `laxB`, `laxS`, `laxX`, `laxU`, `isLaxPairAt_laxL`, `laxL_eq_conj`, `laxX_eq_conj`, `doubled_explicit_formula` (`LaxPair.lean`) |
| Sec. 1.2 | Unconditional local scattering criterion $\nu(t_0) > 0, \alpha(t_0) > 0 \implies$ non-singular spectrum & scattering in $H^r, \dot{H}^r$ ($r \ge 0$) | `theorem_localCondition` (`SystematicScattering.lean`); ordered case `theorem_localCondition_ordered` (`LocalExistence.lean`) |
| Sec. 1.2 & Sec. 3 | Creation of global forward scattering $N$-solitons tracking arbitrary distinct speeds $|\omega_j| < 1$ (repaired; see `## Formalization Notes`) | `lemma_approx_initial_condition`, `exists_exact_initial_condition`, `theorem_creationForN` (`Creation.lean`) |
| Sec. 1.2 & Sec. 4.1 | Non-singular spectrum $\implies$ $\alpha(t_0) > 0$, bounded spins, $(C_3)$, and scattering in $H^r, \dot{H}^r$ ($r \ge 0$) | `lemma_poles`, `lemma_spins`, `theorem_systematicScattering` (`SystematicScattering.lean`) |
| Sec. 1.2 & Sec. 4.2 | Triviality of the scattering map and explicit asymptotic spin/pole formulas (repaired `+` sign; see `## Formalization Notes`) | `theorem_scatteringMap_identity`, `theorem_scatteringTrivial` (`ScatteringMap.lean`) |
| Sec. 1.2 & Sec. 5.3 | Absence of scattering to a traveling wave ($\dot{H}^{1/2}$ and matrix-coefficient transfer from $+\infty$) | `theorem_coeffScatterTrav`, `theorem_scatterTrav_of_profile`, `theorem_scatterTrav` (`TravelingWaveScattering.lean`) |
| Sec. 2.1 (`\label{C3}`, Lemma `(C₁)⇔(C₂)⇔(C₃)`) | Scattering conditions and equivalence with distinct asymptotic speeds (repaired; see `## Formalization Notes`) | `ScatteringConditionC1`, `ScatteringConditionC2Distinct`, `ScatteringConditionC3Distinct`, `scattering_conditions_equiv` (`ScatteringConditions.lean`) |
| Sec. 2.2 & App. B (`scalar`, `technical`) | Exact $\dot{H}^{1/2}$ pairings, $L^2 / \dot{H}^k / H^r / \dot{H}^r$ scattering of rational tails | `lemma_scalar`, `homSobolevNorm_ratSolPerturb_half_sq` (`SobolevNorms.lean`, `SobolevScattering.lean`), `proposition_scattering_sobolev` (`SobolevScattering.lean`) |
| Sec. 2.3 (`\label{scattering}`, Corollary) | Bootstrap global existence and monotone pole separation under `SameOrderAsSpeeds` (repaired; see `## Formalization Notes`) | `proposition_scattering`, `corollary_localAlpha` (`LocalExistence.lean`) |
| Sec. 5.1–5.2 | Positive Cauchy Gramian, real diagonalizability of $L(t)$, and characterizations `(PT) ⇔ (CT) ⇔ (L)` | `cauchyGram_pos`, `exists_real_diag_laxL`, `proposition_diag`, `lemma_LCT_forward`, `proposition_PTCT`, `theorem_PTL` (`TravelingWaves.lean`) |
| App. C (`\label{isolated}`, Theorems) | Isolated pole decay (repaired `Im(z) ≤ M`), coefficient bijection, $\dot{H}^{1/2}$ convergence $\implies$ coefficient convergence, $\dot{H}^{1/2}$ conservation along HWM solutions, and non-vacuous spins-to-zero theorems (repaired; see `## Formalization Notes`) | `lemma_isolated`, `corollary_bij`, `corollary_bij_ratSolPerturb` (`IsolatedPoleDecay.lean`), `theorem_sobolevToCoeffs_cases`, `theorem_sobolevToCoeffs_distinctEigenvalues`, `homSobolevNorm_ratSolPerturb_half_const`, `not_tendsto_sobolev_zero_of_pos`, `theorem_sobolevToZero_implies_spinsToZero_of_sep`, `theorem_sobolevToZero_implies_spinsToZero_of_distinctRealEigenvalues` (`SobolevToCoeffs.lean`) |
| App. D | Local matrix characterizations $\mathcal{H}_1(t), \mathcal{H}_2(t) \implies (PT)$ | `PropH1`, `PropH2`, `lemma_H1_H2_imp_PT` (`TravelingWaves.lean`) |

## Canonical Shared Carriers & Library Reuse

This formalization builds directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Pauli matrices & 3D cross product**: `TauCeti.pauli` (`TauCeti.LinearAlgebra.Matrix.Pauli`) and `crossProduct` (`Mathlib.LinearAlgebra.CrossProduct`).
- **Sobolev, Bessel, and Fourier spaces**: `BesselPotentialSpace` (`Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace`), `MeasureTheory.Lp.homSobolevNorm` / `MemHomSobolev` (`PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev`), `PaperLib.Analysis.FrequencyEnvelope.{BesselMultiplier,HardyAlgebra}`, `TauCeti.Analysis.Sobolev.BesselPotential.Postcomp`, `TauCeti.Analysis.Distribution.TemperedDistribution.Lp`, `TauCeti.Analysis.Fourier.LpSpace`.
- **ODEs, linear algebra, and complex analysis**: `Matrix.IsLaxPairAt` (`PaperLib.Analysis.ODE.LaxPair`), `Matrix.gershgorinRowDisk` / `Matrix.isUnit_add_and_linfty_opNorm_inv_le` (`PaperLib.Analysis.Matrix.Perturbation`), `Matrix.invCauchySubMatrix` / `Matrix.inv_cauchySubMatrix` (`PaperLib.LinearAlgebra.Determinant.CauchyInverse`), `TauCeti.rouche` (`TauCeti.Analysis.Complex.Conformal.Rouche`), `TauCeti.Analysis.Analytic.ZeroCount`, `TauCeti.Analysis.ODE.{Caratheodory,GlobalSolution,Gronwall}`.

## Module Map

- [`Papers/arxiv_2502_08604.lean`](Papers/arxiv_2502_08604/) — Umbrella module exporting all 16 paper modules below.
- [`Defs.lean`](Papers/arxiv_2502_08604/Defs.lean) — Complexified Pauli isomorphism, rational ansatz, constraints, Calogero–Moser ODEs, conserved quantities, Blaschke traveling waves.
- [`LaxPair.lean`](Papers/arxiv_2502_08604/LaxPair.lean) — Half-spin factorization, Lax matrices `laxL`/`laxB`/`laxS`/`laxX`, unitary evolution `laxU`, explicit resolvent and doubled-matrix formulas, `HasNonSingularSpectrum`, reality of eigenvalues.
- [`SobolevNorms.lean`](Papers/arxiv_2502_08604/SobolevNorms.lean) — Fourier transforms of $(x - z)^{-k}$, exact $L^2$/$\dot{H}^r$ residue integrals, `lemma_scalar`, derivative $L^2$ bounds.
- [`SobolevBridges.lean`](Papers/arxiv_2502_08604/SobolevBridges.lean) — $L^2$, $\dot{H}^r$, and `BesselPotentialSpace` (`H^{r}`) embeddings `ratSolNegLp`, `ratSolPerturbLp`, `ratSolPerturbBessel`, Hilbert-transform half-Laplacian identities.
- [`SobolevScattering.lean`](Papers/arxiv_2502_08604/SobolevScattering.lean) — Exact $\dot{H}^{1/2}$ pairings (`homSobolevNorm_ratSolNeg_half_sq`, `homSobolevNorm_ratSolPerturb_half_sq`) and `proposition_scattering_sobolev` in $H^r$ and $\dot{H}^r$ ($r \ge 0$).
- [`ScatteringConditions.lean`](Papers/arxiv_2502_08604/ScatteringConditions.lean) — Conditions $(C_1)$, $(C_2)$, $(C_3)$ and distinct-speed equivalence `scattering_conditions_equiv`.
- [`LocalCondition.lean`](Papers/arxiv_2502_08604/LocalCondition.lean) — `localAlpha`, `SameOrderAsSpeeds`, bootstrap a priori bounds, and global constraint preservation.
- [`LocalExistence.lean`](Papers/arxiv_2502_08604/LocalExistence.lean) — Carathéodory ODE continuation, `proposition_scattering`, `corollary_localAlpha`, `theorem_localCondition_ordered`.
- [`Creation.lean`](Papers/arxiv_2502_08604/Creation.lean) — Approximate initial data, Banach contraction fixed-point solver, and `theorem_creationForN`.
- [`SystematicScattering.lean`](Papers/arxiv_2502_08604/SystematicScattering.lean) — Asymptotic pole separation (`lemma_poles`), spin boundedness (`lemma_spins`), `theorem_systematicScattering`, and unconditional `theorem_localCondition` via Gershgorin–Rouché.
- [`ScatteringMap.lean`](Papers/arxiv_2502_08604/ScatteringMap.lean) — Bidirectional ($t \to \pm\infty$) scattering map identity (`theorem_scatteringMap_identity`) and `theorem_scatteringTrivial`.
- [`IsolatedPoleDecay.lean`](Papers/arxiv_2502_08604/IsolatedPoleDecay.lean) — Repaired `lemma_isolated`, `corollary_bij`, and `corollary_bij_ratSolPerturb`.
- [`SobolevToCoeffs.lean`](Papers/arxiv_2502_08604/SobolevToCoeffs.lean) — Appendix C coefficient-convergence theorems (distinct speeds, equal speeds, distinct Lax eigenvalues), $\dot{H}^{1/2}$ norm conservation (`homSobolevNorm_ratSolPerturb_half_const`), `not_tendsto_sobolev_zero_of_pos`, and the non-vacuous spins-to-zero theorems (`theorem_sobolevToZero_implies_spinsToZero_of_sep`, `theorem_sobolevToZero_implies_spinsToZero_of_distinctRealEigenvalues`).
- [`TravelingWaves.lean`](Papers/arxiv_2502_08604/TravelingWaves.lean) — Positive Cauchy Gramian, spectral diagonalizability of `laxL`, and traveling-wave characterizations (`proposition_diag`, `lemma_LCT_forward`, `proposition_PTCT`, `theorem_PTL`, `lemma_H1_H2_imp_PT`).
- [`TravelingWaveScattering.lean`](Papers/arxiv_2502_08604/TravelingWaveScattering.lean) — Coefficient and $\dot{H}^{1/2}$ transfer-from-$+\infty$ non-scattering theorems (`theorem_coeffScatterTrav`, `theorem_scatterTrav`).
- [`Errata.lean`](Papers/arxiv_2502_08604/Errata.lean) — Seven verified counterexamples under standard Lean axioms (`errata_*`) corresponding to the six items in [Formalization Notes](#formalization-notes).

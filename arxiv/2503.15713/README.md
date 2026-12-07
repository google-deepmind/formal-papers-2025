# Formalization of `arXiv:2503.15713v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy* by Sergey Dyachenko and Dmitry E. Pelinovsky (`arXiv:2503.15713v1`).

## Source & Attribution

- **Title**: *Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy*
- **Author(s)**: Sergey Dyachenko, Dmitry E. Pelinovsky
- **Copyright**: Copyright © 2025 Sergey Dyachenko, Dmitry E. Pelinovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.15713 (`arXiv:2503.15713v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical statements and proofs are formalized in Lean 4 (`namespace Papers.arxiv_2503_15713`) on the canonical $2\pi$-periodic Sobolev Hilbert spaces `UnitAddTorus.PeriodicSobolev 1 (2 * Real.pi) m` (`Hper m`) and checked strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

* **Formalized analytical content (Sections 2–4 & analytical Section 5)**:
  * Pseudo-differential operators $\partial_u$, $\mathcal{H}$, $K = -\mathcal{H}\partial_u$, and zero-mean pseudoinverse $K^{-1}_0$, Sobolev multiplication algebra, Agmon embedding $H^2_{\mathrm{per}}(\mathbb{T}) \hookrightarrow C^0(\mathbb{T})$, Leibniz rule, and integration by parts (`FourierOperators.lean`, `AlgebraAndProduct.lean`).
  * Conformal-variable conserved quantities (`massFunctional`, `ZeroMeanConstraint`, `horizMomentum`, `vertMomentum`, `complexMomentum`, `hamiltonianEnergy`), traveling-frame potential decomposition $\psi = -c\mathcal{H}\eta + \zeta$ (Eq. (10), Section 2.2), Babenko's equation (`IsBabenkoSolution`, Eq. (12), Section 2.3), action functional $\Lambda_c(\eta)$ (Eq. (13)), and wave invariants $\mathcal{P}(c)$, $\mathcal{H}(c)$, $\mathcal{E}(c)$ (Eqs. (21)–(22), Section 3) (`ConservedQuantities.lean`).
  * Linearized operators $\mathcal{M}$, $\mathcal{M}^*$, $\mathcal{L}$ (Eq. (15), Section 2.4), co-periodic spectral stability problem `IsSpectralEigenvalueReal` / `IsSpectralEigenvalueComplex` (Eqs. (17)–(18)), kernel eigenfunctions (Remark 3, Section 2.4), $\lambda \ne 0$ orthogonality conditions for both real and complex eigenvalues (Eq. (35) in Remark 6, Section 3: `orth_conditions_of_eigenfunction_complex`, `orth_conditions_of_eigenfunction`), Stokes-normalized inverse `kInvStokes`, and full Section 5.3 quadratic pencil equivalences for both real and complex $\lambda \ne 0$ (`quadratic_pencil_iff`, `isSpectralEigenvalueReal_iff_quadratic_pencil`, `quadratic_pencil_complex_iff`, `isSpectralEigenvalueComplex_iff_quadratic_pencil`) (`LinearizedOperators.lean`).
  * Time-dependent Babenko system (Eq. (2), Section 2), conservation of mass (Eq. (3)) and horizontal momentum (Eq. (4)), exact vertical-momentum balance and Bernoulli gauge repair (Section 2.1; see [Formalization Notes](#formalization-notes)), Hamiltonian energy conservation (Eq. (9)), traveling-frame reduction (Eq. (11), Section 2.2), Fréchet linearization (Eq. (14), Section 2.4), and separation of variables (`TimeEvolution.lean`).
  * Fredholm index-$0$ decomposition of $\mathcal{L}$ under `NonStagnation`, Fredholm alternative, and bordered bounded orthogonal pseudoinverse $\mathcal{L}^{-1}_0$ under Assumption 2 (Section 3, `IsSimpleTranslationalKernel`) (`BabenkoFredholm.lean`).
  * Smooth wave branch `StokesWaveBranch` (Assumption 1, Section 2.3), speed derivatives (Eq. (20)), critical determinant $\mathcal{D}(c) = \mathcal{P}'(c)$ (Eq. (28)), $\mathcal{H}'(c) = c\mathcal{P}'(c)$, stability threshold (Definition 1, Section 3; `theorem_crit_threshold`), **Theorem 1** (Section 3; `theorem_crit`, algebraic multiplicity $\ge 6$), and symmetry Jordan independence (Remark 7, Section 3) (`InstabilityCriterion.lean`).
  * Closed parity submodules and Fourier projections (`ParitySubspaces.lean`), conformal Hardy identity and explicit bounded invertibility of $\mathcal{M}$, $\mathcal{M}^*$, and block operator $B$ (Remark 4, Section 3; `ConformalHardy.lean`).
  * Normal form coefficient $\mathcal{B}$ (Eq. (36) in Theorem 2, Section 4), 6-dimensional Jordan basis independence and length-4 Jordan chain obstruction ($J_4(0) \oplus J_2(0)$, Remark 7, Section 3; `jordan_six_indep`, `no_jordan_chain4_of_normalFormB_ne_zero`), fixed-space bordered Lyapunov–Schmidt operator `bifurcationOp`, bounded invertibility at $\sigma = 0$ (`BifurcationOperator.lean`), joint operator continuity (`BifurcationContinuity.lean`), scalar bifurcation equation `bifScalar` (Eq. (40), Section 4; `BifurcationScalar.lean`), Puiseux asymptotics (Eq. (37)), **Theorem 2** (Section 4; `theorem_bif`), steepness bifurcation theorem (Remark 9, Section 4; `theorem_bif_steepness`), and explicit non-vacuity checks (`NormalForm.lean`).
* **Paper assumptions & Section 2.1 repair**:
  * Assumption 1 (Section 2.3, `StokesWaveBranch`) and Assumption 2 (Section 3, `IsSimpleTranslationalKernel`) from `main.tex` are carried explicitly as theorem hypotheses.
  * Section 2.1 (`main.tex:205-224`) omits dynamic Bernoulli gauge fixing when asserting conservation of vertical momentum $Q(\psi, \eta)$ (Eq. (6)) and deriving Eq. (8) from Eq. (2); this is disproved as stated in `vertMomentum_not_conserved_of_timeBabenko` and repaired via `timeBabenkoAddEq_iff` (see [Formalization Notes](#formalization-notes)).
  * In the proof display of Theorem 2 at `main.tex:681`, $v_3 = \lambda_1^3(\tilde{v}_2 - \alpha)$ has a typographical $\tilde{v}_2$ where the next-order equation Eq. (39) (`main.tex:688`) requires $\tilde{v}_3$; `BifurcationScalar.lean` (`bifU0`) uses $\tilde{v}_3 - \alpha$ consistently (see [Formalization Notes](#formalization-notes)).
* **Outside analytical scope (background citation, schematics, and numerics)**:
  * Section 2 (`main.tex:179-189`) cites Dyachenko et al. (1996) and Locke & Pelinovsky (2025, Appendix A) for deriving Eq. (2) from the free-surface Euler equations in physical coordinates (Eq. (1)) and takes Eq. (2) as the starting point of the paper.
  * Section 5 (`main.tex:722-806`), Table 1, Figures 2–4, and the schematic numerical curves of Figure 1 (`main.tex:125-130` & Remark 9, `main.tex:715-718`) report MPFR/MPC/FFT/MINRES numerical computations; the analytical quadratic pencil equivalence (Section 5.3) and steepness criterion of Remark 9 (Section 4) are formalized in `LinearizedOperators.lean` and `theorem_bif_steepness`, while numerical table values and plots are not part of the Lean proofs.

## Formalization Notes

This section records mathematical adjustments and clarifications encountered when formalizing the source preprint `main.tex` (`arXiv:2503.15713v1`) in Lean 4.

### 1. Vertical Momentum Conservation and Dynamic Bernoulli Gauge Fixing (`main.tex:205-224`)

* **Source location**: `main.tex:205-224` (`arXiv:2503.15713v1`, Section 2.1, Eq. (2), Eq. (6), and Eq. (8)).
* **Note**: At line 205, the paper states that under the zero-mean constraint $M(\eta) = 0$ (Eq. (5)), the vertical momentum
  $$Q(\psi, \eta) = \oint \psi(1 + K\eta)\, du$$
  (Eq. (6)) is conserved by the second equation of system Eq. (2), and at line 219 infers the Hilbert-transformed equation Eq. (8) by applying $\mathcal{H}$ with $\mathcal{H}^2 = -\mathrm{Id}$ in the space of zero-mean $2\pi$-periodic functions. However, Eq. (2) is invariant under the time-dependent spatially constant gauge shift $\psi(u, t) \mapsto \psi(u, t) + \psi_0(t)$ (Remark 3, Section 2.4, `main.tex:347`), which adds $\psi_0'(t)$ to $\frac{d}{dt} Q(\psi, \eta)$ (since $\frac{1}{2\pi}\oint (1 + K\eta)\, du = 1$) and adds a nonzero spatially constant Fourier mode to the left-hand side of Eq. (8). Thus Eq. (2) together with $M(\eta) = 0$ determines Eq. (8) and conserves $Q(\psi, \eta)$ only up to fixing the spatially constant Bernoulli gauge of $\psi$.
* **Formalization and repair**:
  * `Papers.arxiv_2503_15713.vertMomentum_not_conserved_of_timeBabenko` (`Papers/arxiv_2503_15713/TimeEvolution.lean`) proves under standard Lean axioms that the smooth family $(\eta(t), \psi(t)) = (0, t)$ satisfies `ZeroMeanConstraint` ($M(\eta) = 0$) and `IsTimeBabenkoSolution` (Eq. (2)) for all $t \in \mathbb{R}$, while $\frac{d}{dt} Q(\psi, \eta) = 1 \ne 0$.
  * `Papers.arxiv_2503_15713.hasDerivAt_vertMomentum_eq` and `Papers.arxiv_2503_15713.timeBabenkoAddEq_iff` (`Papers/arxiv_2503_15713/TimeEvolution.lean`) prove the exact balance identity for $\frac{d}{dt} Q(\psi, \eta)$ and show that, under `timeBabenkoEq2 = 0` and `ZeroMeanConstraint`, Eq. (8) holds if and only if $\frac{d}{dt} Q(\psi, \eta) = 0$.
  * `Papers.arxiv_2503_15713.hasDerivAt_hamiltonianEnergy_of_timeBabenkoAdd` and `Papers.arxiv_2503_15713.hasDerivAt_hamiltonianEnergy_of_timeBabenko` prove conservation of the Hamiltonian energy $H(\psi, \eta)$ (Eq. (9)) cleanly under this Bernoulli gauge condition.

### 2. Typographical Index in the Proof of Theorem 2 (`main.tex:681`)

* **Source location**: `main.tex:681` (`arXiv:2503.15713v1`, Section 4, proof of Theorem 2).
* **Note**: At the order $\mathcal{O}(\epsilon\sqrt{\epsilon})$ in the proof of Theorem 2, the displayed solution of Eq. (38) is printed as $v_3 = \lambda_1^3(\tilde{v}_2 - \alpha)$, where $\tilde{v}_2$ is a typographical slip for $\tilde{v}_3$ (the next-order system Eq. (39) at `main.tex:688` uses $\tilde{v}_3 - \alpha$).
* **Formalization**: `Papers.arxiv_2503_15713.bifU0` (`Papers/arxiv_2503_15713/BifurcationScalar.lean`) consistently uses `v3 - α • constOne 1`.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2503_15713.lean](Papers/arxiv_2503_15713/) | Top-level umbrella re-exporting all 13 submodules |
| [FourierOperators.lean](Papers/arxiv_2503_15713/FourierOperators.lean) | `Hper`, parity predicates, `derivOp`, `hilbertOp`, `kOp`, `kInv0`, Fourier solvability |
| [AlgebraAndProduct.lean](Papers/arxiv_2503_15713/AlgebraAndProduct.lean) | Agmon $H^2_{\mathrm{per}} \hookrightarrow C^0$ embedding, `mulOp0`, `mulOp1`, Leibniz rule, integration by parts |
| [ConservedQuantities.lean](Papers/arxiv_2503_15713/ConservedQuantities.lean) | Conserved functionals, traveling potential, Babenko residual, action, wave invariants |
| [LinearizedOperators.lean](Papers/arxiv_2503_15713/LinearizedOperators.lean) | `mOp`, `mAdjOp`, `lOp`, spectral predicates, complex/real orthogonality conditions, `kInvStokes`, quadratic pencils |
| [TimeEvolution.lean](Papers/arxiv_2503_15713/TimeEvolution.lean) | Time evolution, conservation laws, vertical-momentum gauge counterexample & repair, linearization |
| [BabenkoFredholm.lean](Papers/arxiv_2503_15713/BabenkoFredholm.lean) | `NonStagnation`, Fredholm index-$0$ proof, Fredholm alternative, pseudoinverse `lInv0` |
| [InstabilityCriterion.lean](Papers/arxiv_2503_15713/InstabilityCriterion.lean) | `StokesWaveBranch`, `criticalDeterminant`, Jordan chains, `theorem_crit_threshold`, `theorem_crit` |
| [ParitySubspaces.lean](Papers/arxiv_2503_15713/ParitySubspaces.lean) | `evenSubmodule`, `oddSubmodule`, orthogonal parity projections, parity lemmas for `kInv0`/`lInv0` |
| [ConformalHardy.lean](Papers/arxiv_2503_15713/ConformalHardy.lean) | Conformal Hardy identity, bounded inverses `mInvOp`, `mAdjInvOp`, `blockBOp` invertibility |
| [BifurcationOperator.lean](Papers/arxiv_2503_15713/BifurcationOperator.lean) | `normalFormB`, `jordan_six_indep`, `no_jordan_chain4_of_normalFormB_ne_zero`, `BifurcationDom`/`Cod`, `bifurcationOp` |
| [BifurcationContinuity.lean](Papers/arxiv_2503_15713/BifurcationContinuity.lean) | Joint continuity and openness of invertibility for `bifurcationOp` and `.inverse` |
| [BifurcationScalar.lean](Papers/arxiv_2503_15713/BifurcationScalar.lean) | Eigenfunction reconstruction, `bifX0`, `bifG`, `bifScalar`, continuity at `(c₀, 0)` |
| [NormalForm.lean](Papers/arxiv_2503_15713/NormalForm.lean) | `theorem_bif_normalForm`, `theorem_bif` (Theorem 2), `theorem_bif_steepness` (Remark 9), non-vacuity |

## Verification

Build, lint, module-system, and axiom-audit commands from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2503_15713
lake exe axioms --module Papers.arxiv_2503_15713
```

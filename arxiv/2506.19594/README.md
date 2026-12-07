# Numerical Solution of Quantum Landau–Lifshitz–Gilbert Equation (`arXiv:2506.19594v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper *"Numerical solution of quantum
Landau–Lifshitz–Gilbert equation"* by Vahid Azimi-Mousolou and Davoud Mirzaei (`arXiv:2506.19594v1`).

## Formalization Notes

The notes below record three typographical discrepancies identified in the compiled LaTeX source of
Vahid Azimi-Mousolou and Davoud Mirzaei, *"Numerical solution of quantum Landau–Lifshitz–Gilbert
equation"*, `arXiv:2506.19594v1` (`main_doc.tex`), together with
their compiling Lean 4 theorems and repairs in `namespace Papers.arxiv_2506_19594`.

---

### 1. Section 6, Equation (6.3) (`\label{rho_exact}`, `main_doc.tex:393-396`, `arXiv:2506.19594v1`)

#### Compiled Source Statement

For a rank-1 pure initial density matrix $\rho_0$, Equation (6.3) prints the exact solution of the
quantum Landau–Lifshitz–Gilbert equation (2.1) as:
$$\rho(t) = \frac{\exp\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)\rho_0 \exp\left(\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)}{\mathrm{Tr}\left(\exp\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)\rho_0 \exp\left(\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)\right)}, \qquad \tilde{H} = \left(\frac{1 - \mathrm{i}\kappa}{1 + \kappa^2}\right)H.$$

#### Discrepancy Explanation

For a Hermitian Hamiltonian $H^* = H$ and nonzero damping parameter $\kappa \in \mathbb{R} \setminus \{0\}$,
the complex-scaled operator $\tilde{H} = \frac{1 - \mathrm{i}\kappa}{1 + \kappa^2}H$ is not
Hermitian (`Papers.arxiv_2506_19594.not_isHermitian_dampedHamiltonian`): its conjugate transpose
is
$$\tilde{H}^* = \left(\frac{1 + \mathrm{i}\kappa}{1 + \kappa^2}\right)H \neq \tilde{H}.$$
In the printed display of Equation (6.3), the right exponential factor in both the numerator and the
trace denominator is written with $\tilde{H}$ rather than $\tilde{H}^*$, i.e., as the matrix inverse
$U(t)^{-1} = \exp\left(\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)$ of
$U(t) = \exp\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)$ rather than its Hermitian adjoint
$U(t)^* = \exp\left(\frac{\mathrm{i}}{\hbar}\tilde{H}^* t\right)$ (cf. Liu et al., *Phys. Rev. Lett.*
**133**, 266704 (2024), Eq. (7)).

When the right factor is taken literally as $\exp\left(\frac{\mathrm{i}}{\hbar}\tilde{H}t\right) = U(t)^{-1}$:
1. By cyclicity of the trace, the denominator is identically
   $\mathrm{Tr}(U(t)\rho_0 U(t)^{-1}) = \mathrm{Tr}(\rho_0) = 1$ for all $t \in \mathbb{R}$
   (`Papers.arxiv_2506_19594.trace_printedExactNumerator`).
2. The time derivative at $t = 0$ is
   $$\dot{\rho}_{\mathrm{printed}}(0) = \frac{\mathrm{i}}{\hbar}[\rho_0, \tilde{H}] = \frac{\mathrm{i}(1 - \mathrm{i}\kappa)}{\hbar(1 + \kappa^2)}[\rho_0, H]$$
   (`Papers.arxiv_2506_19594.hasDerivAt_printedExactSolution_zero`), which is not Hermitian
   whenever $\hbar \neq 0$, $\kappa \neq 0$, and $[\rho_0, H] \neq 0$
   (`Papers.arxiv_2506_19594.not_isHermitian_printedExactSolution_deriv_zero`) and does not
   satisfy the q-LLG equation (2.1) at $t = 0$
   (`Papers.arxiv_2506_19594.not_isQLLGRate_printedExactSolution_deriv_zero` and
   `Papers.arxiv_2506_19594.not_isQLLGTrajectory_printedExactSolution`).

#### Compiling Counterexample and Amended Theorem in Lean 4

- **Literal printed definition**: `Papers.arxiv_2506_19594.printedExactNumerator` and
  `Papers.arxiv_2506_19594.printedExactSolution` in `Papers/arxiv_2506_19594/ExactSolution.lean`.
- **Counterexample on the paper's Section 6 two-spin benchmark system**:
  `Papers.arxiv_2506_19594.not_isQLLGTrajectory_twoSpinBenchmark_printedExactSolution`
  instantiates the two-spin ($n = 2$) Heisenberg–DMI–Zeeman benchmark system from Section 6
  (`main_doc.tex:363,375,399-400`: $\hbar = 0.658$, $\kappa = 0.5$, $J = 1$,
  $D_{21} = -D_{12} = (0, 0, 0.4)$, $B = (1, 0, 0)$, $\mu_B = 5.8 \times 10^{-2}$, $g = 2$, and
  rank-1 initial state $\rho_0 = \ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1} = \ket{01}\bra{01}$) and
  proves that `printedExactSolution` fails to satisfy `IsQLLGTrajectory` (and
  `Papers.arxiv_2506_19594.exists_nonvacuous_rankOne_qllg_setting` proves joint non-vacuity of
  all standing hypotheses).
- **Amended exact solution**: `Papers.arxiv_2506_19594.rankOneExactSolution` replaces the right
  exponential factor by its Hermitian adjoint
  $U(t)^* = \left(\exp\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)\right)^*$:
  $$\rho(t) = \frac{U(t)\,\rho_0\,U(t)^*}{\mathrm{Tr}\left(U(t)\,\rho_0\,U(t)^*\right)}.$$
  Theorems `Papers.arxiv_2506_19594.isRankOneDensityMatrix_rankOneExactSolution`,
  `Papers.arxiv_2506_19594.isQLLGTrajectory_rankOneExactSolution`, and
  `Papers.arxiv_2506_19594.isQLLGTrajectory_rankOneExactSolution_twoSpinBenchmark` prove under
  standard Lean axioms that for any Hermitian Hamiltonian $H$, $\hbar \neq 0$,
  $\kappa \in \mathbb{R}$, and rank-1 pure initial density matrix $\rho_0$, the amended formula
  remains a rank-1 pure density matrix for all $t \in \mathbb{R}$ and solves the continuous-time
  q-LLG equation (2.1).

---

### 2. Section 6, Pauli Matrices Group Membership (`main_doc.tex:363`, `arXiv:2506.19594v1`)

#### Compiled Source Statement

Line 363 of `main_doc.tex` states: *"where $\sigma_x, \sigma_y, \sigma_z\in \mathrm{SU}(2)$ (the
special unitary matrices of size 2) are the Pauli matrices."*

#### Discrepancy Explanation and Lean 4 Resolution

While the Pauli matrices $\sigma_x, \sigma_y, \sigma_z$ are Hermitian, traceless, and unitary
($\sigma_v \in \mathrm{U}(2)$), each has determinant $\det(\sigma_v) = -1 \neq 1$, so none of them
belongs to the special unitary group $\mathrm{SU}(2)$ (they lie in $\mathrm{U}(2) \setminus
\mathrm{SU}(2)$, whereas the phase-shifted matrices $-\mathrm{i}\sigma_v$ lie in $\mathrm{SU}(2)$).
In `Papers/arxiv_2506_19594/SpinModel.lean`, `Papers.arxiv_2506_19594.det_pauliMatrix`,
`Papers.arxiv_2506_19594.pauliMatrix_mem_unitaryGroup`,
`Papers.arxiv_2506_19594.not_mem_specialUnitaryGroup_pauliMatrix`, and
`Papers.arxiv_2506_19594.neg_I_smul_pauliMatrix_mem_specialUnitaryGroup` verify these properties.
All spin-operator and Hamiltonian constructions (`spinOp`, `spinHamiltonian`) depend only on the
Pauli matrices themselves, not on $\det(\sigma_v) = 1$.

---

### 3. Section 6, 16-Spin Dimension and Basis-Index Typos (`main_doc.tex:422-423,496`, `arXiv:2506.19594v1`)

#### Compiled Source Statement

- `main_doc.tex:422-423`: In the paragraph discussing the 16-spin cluster ($n = 16$) with initial
  state $\rho_0 = \ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1}$, the text prints: *"Note that here $\rho_0$
  is a rank-1 density matrix of dimension $2^{9}\times 2^{9}$ with entries
  $\rho_0(i,j) = \delta_{i,171}\,\delta_{171,j}$"*.
- `main_doc.tex:496`: *"In contrast, for the 16-spin system ($n=9$ with periodic boundary
  condition)..."*

#### Discrepancy Explanation and Lean 4 Resolution

For a 16-spin system ($n = 16$), the Hilbert-space dimension is $2^{16} = 65536$ (not $2^9 = 512$),
and in big-endian 1-based computational-basis indexing the state $\ket{\mathrm{AF}_1}$ has index
$21846$ ($0$-based binary `0101010101010101₂` $= 21845$), whereas dimension $2^9 \times 2^9$ and
1-based index $171$ ($0$-based binary `010101010₂` $= 170$) correspond to $n = 9$ spins. In
`Papers/arxiv_2506_19594/SpinModel.lean`, `Papers.arxiv_2506_19594.spinConfigToNat_afConfig_nine_one`,
`Papers.arxiv_2506_19594.oneBasedIndex_afConfig_nine_one`,
`Papers.arxiv_2506_19594.spinConfigToNat_afConfig_sixteen_one`, and
`Papers.arxiv_2506_19594.card_spinConfig_sixteen_ne_nine` formalize both the $n = 9$ and
$n = 16$ indices and separate the Hilbert-space cardinalities.

## Source & Attribution

- **Title**: Numerical solution of quantum Landau–Lifshitz–Gilbert equation
- **Authors**: Vahid Azimi-Mousolou, Davoud Mirzaei
- **Copyright**: Copyright © 2025 Vahid Azimi-Mousolou, Davoud Mirzaei (retained under the source license)
- **Source**: https://arxiv.org/abs/2506.19594 (`arXiv:2506.19594v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2506_19594.lean` and `Papers/arxiv_2506_19594/*.lean`, together with this `README.md`, are an AI-generated formalization adapted from the preprint `arXiv:2506.19594v1`, translating its mathematical definitions, numerical schemes, and theorems into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized declarations live in `namespace Papers.arxiv_2506_19594` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and
zero open-conjecture hypotheses:

- **Section 2 (q-LLG Equation & Continuous Conservation Laws)**: Density-matrix invariance using
  `Matrix.IsDensityMatrix` (`PaperLib.InformationTheory.QuantumEntropy.Gibbs`), commutator
  identities, the implicit q-LLG rate equation
  $$\dot{\rho} = \frac{\mathrm{i}}{\hbar}[\rho, H] + \mathrm{i}\kappa[\rho, \dot{\rho}],$$
  preservation of Hermiticity via a Gronwall/clopenness argument, conservation of all matrix-power
  traces $\mathrm{Tr}(\rho(t)^m)$ ($\frac{d}{dt}\mathrm{Tr}(\rho(t)^m) = 0$), invariance of the
  characteristic polynomial and sorted eigenvalues $\lambda_k(\rho(t))$ (Eq. (2.2)), unitary
  conjugacy $\rho(t) = U \rho(0) U^*$, and preservation of positive semidefiniteness and
  `Matrix.IsDensityMatrix`.
- **Section 3 (Standard ODE Form & Diagonal Sylvester Reduction)**: Equivalence to the standard
  form $(I - \mathrm{i}\kappa\rho)\dot{\rho} + \dot{\rho}(\mathrm{i}\kappa\rho) =
  \frac{\mathrm{i}}{\hbar}[\rho, H]$, reduction to $(I + S)X - XS = D$ under a unitary spectral
  decomposition $\rho = V\Lambda V^*$ with $S = -\mathrm{i}\kappa\Lambda$ and
  $D = \frac{\mathrm{i}}{\hbar}V^*[\rho, H]V$, non-vanishing of the Cauchy-like denominators
  $1 - \mathrm{i}\kappa(\lambda_j - \lambda_\ell) \neq 0$, unique componentwise division solution
  $X_{j,\ell} = D_{j,\ell}/(1 + s_j - s_\ell)$, Hermiticity and tracelessness of $X$, and
  basis-independence of the explicit vector field $f(\rho) = V X V^*$.
- **Section 4 (Explicit Runge–Kutta Schemes)**: Explicit Euler, explicit one-step schemes, and
  general $s$-stage explicit Runge–Kutta schemes built on `ButcherTableau` (`PaperLib`) including
  `forwardEulerTableau` and `classicalRK4Tableau` (`_root_.classicRK4Tableau`), proofs of Theorem 4.1
  (Hermiticity preservation) and Theorem 4.2 (trace preservation), and proof of strict purity
  growth $\mathrm{Tr}(\rho_1^2) = \mathrm{Tr}(\rho_0^2) + h^2\mathrm{Tr}(f(\rho_0)^2)$ together
  with non-conservation of higher matrix-power traces, failure of positive semidefiniteness, and
  emergence of a negative eigenvalue under explicit Euler for pure states (instantiated on the
  Section 6 two-spin benchmark for all $h \neq 0$ and at $h = 0.02$).
- **Section 5 (Structure-Preserving Conservative Runge–Kutta Solvers)**: Isospectral projection
  $\tilde{z} \mapsto \tilde{V}\Lambda_0\tilde{V}^*$, canonical and increasing-order sorted unitary
  selectors (`canonicalEigenUnitary`, `ascendingEigenUnitary`), the modified $s$-stage conservative
  RK scheme (Eq. (5.1)) and its conservative Euler specialization, and proof of Theorem 5.1
  (Hermiticity, unitary similarity $\rho_k = W_k \rho_0 W_k^*$, characteristic polynomial and
  spectrum conservation, positive semidefiniteness, all matrix-power traces
  $\mathrm{Tr}(\rho_k^m) = \mathrm{Tr}(\rho_0^m)$, and `Matrix.IsDensityMatrix` invariance),
  specialized to conservative RK4 on $n$-spin systems, the $n = 2$ benchmark at $h = 0.02$, and the
  16-spin triangular torus.
- **Section 6 & Appendix A (Spin Model, Observables, Concurrence & Exact Rank-1 Solution)**:
  Single-qubit Pauli matrices (bridged to `QuantumInformation.pauli{X,Y,Z}Mat` and `TauCeti.pauli`),
  $n$-site spin operators (Eq. (6.2)), Heisenberg–DMI–Zeeman Hamiltonian (Eq. (6.1)) and proof of
  Hermiticity under $D_{ij} = -D_{ji}$, the 6-regular 16-spin periodic triangular lattice
  `triangularTorus16` (Figure 1, quotient-compatible with `SimpleGraph.triangularLatticeGraph`)
  with perpendicular in-plane DMI vectors, initial states $\ket{\mathrm{AF}_1}, \ket{\mathrm{AF}_2},
  \ket{\mathrm{GHZ}}, \ket{W}$ and mixed state $\rho(0)$ via `QuantumInformation.ketbraMatrix`,
  expectation values and magnetization observables $M_v$, reduced two-spin partial trace
  $\rho_{kl}$ via `TauCeti.QuantumSpin.partialTrace` (with positivity, trace preservation, and
  lattice translation invariance), Wootters concurrence $C(\rho)$ via `CFC.sqrt` and exact initial
  concurrence evaluations (for $\ket{\mathrm{AF}_1}$, $\frac{1}{2}\ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1}
  + \frac{1}{2}\ket{\mathrm{AF}_2}\bra{\mathrm{AF}_2}$, and $\frac{1}{2}\frac{I}{2^n} +
  \frac{1}{2}\ket{W}\bra{W}$ at $n = 2$ and $n \ge 8$), and the continuous-time exact rank-1 q-LLG
  solution (Section 6, Eq. (6.3)).

See `## Formalization Notes` for three typographical discrepancies in `arXiv:2506.19594v1`: the missing right
Hermitian adjoint in printed Equation (6.3) (disproved on the two-spin benchmark and proved in its
repaired adjoint form), the `SU(2)` determinant remark at `main_doc.tex:363`, and the $n = 9$ vs.
$n = 16$ dimension/index typos at `main_doc.tex:422-423,496`. Empirical multi-step convergence
and trajectory plots in Figures 2–9 of Section 6 are numerical simulation illustrations (the paper's
MATLAB `svd`-based experiments) and are not claimed as formal theorems beyond the proved
structural, single-step failure, concurrence, and analytical trajectory results above.

## Section-to-Module Mapping

| Paper Section | Lean Module | Primary Contents |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2506_19594/QLLGEquation.lean` | Density matrices (`Matrix.IsDensityMatrix`), commutator identities, `IsQLLGRate`, `IsQLLGTrajectory`, Hermiticity preservation, trace-power conservation $\frac{d}{dt}\mathrm{Tr}(\rho^m) = 0$, spectrum conservation (`charpoly`, `eigenvalues₀`), positivity preservation |
| Section 3 | `Papers/arxiv_2506_19594/StandardForm.lean` | Standard-form equivalence (3.1), spectral reduction, diagonal Sylvester equation (3.3), non-vanishing denominators, unique componentwise division solution (3.4), Hermiticity and tracelessness of $X$, basis-independent vector field $f(\rho) = V X V^*$ (3.5) |
| Sections 4 & 6 | `Papers/arxiv_2506_19594/ExplicitRungeKutta.lean` | Euler, one-step, and $s$-stage explicit RK schemes (4.1) on `ButcherTableau` (`forwardEulerTableau`, `classicalRK4Tableau`), Theorem 4.1 (Hermiticity), Theorem 4.2 (trace), explicit Euler purity growth, higher-trace failure, and negative-eigenvalue loss on pure states and the two-spin benchmark |
| Sections 5 & 6 | `Papers/arxiv_2506_19594/ConservativeRungeKutta.lean` | Isospectral projection, `canonicalEigenUnitary`, `ascendingEigenUnitary`, modified conservative RK scheme (5.1), Theorem 5.1 (unitary similarity, `charpoly`, `eigenvalues₀`, positivity, trace-power, and `IsDensityMatrix` invariance), conservative RK4 on $n$-spin, two-spin, and 16-spin torus systems |
| Section 6 & Fig. 1 | `Papers/arxiv_2506_19594/SpinModel.lean` | Pauli matrices (`QuantumInformation.pauli*`, `TauCeti.pauli`), `SU(2)` formalization note check, site spin operators (6.2), Heisenberg–DMI–Zeeman Hamiltonian (6.1), 16-spin `triangularTorus16` and in-plane DMI, pure/mixed states via `ketbraMatrix`, `spinConfigToNat` and $n=9$/$n=16$ formalization notes checks |
| Section 6 & App. A | `Papers/arxiv_2506_19594/ObservablesAndConcurrence.lean` | Expectation values $\mathrm{Tr}[A\rho]$, magnetization $M_v$, reduced two-spin partial trace $\rho_{kl}$ via `TauCeti.QuantumSpin.partialTrace`, torus translation invariance, Wootters concurrence (`concurrenceHermitian`, `CFC.sqrt`, `woottersConcurrence`), initial two-spin and $W$-mix concurrence proofs |
| Section 6 (Eq. (6.3)) | `Papers/arxiv_2506_19594/ExactSolution.lean` | Damped Hamiltonian $\tilde{H}$, propagator $U(t)$, disproof of the literal printed Eq. (6.3) on the two-spin benchmark, `IsRankOneDensityMatrix`, proof of the repaired exact rank-1 solution $\rho(t) = \mathrm{Tr}(U(t)\rho_0 U(t)^*)^{-1} U(t)\rho_0 U(t)^*$, joint non-vacuity witness |
| Umbrella | `Papers/arxiv_2506_19594.lean` | Re-exports all seven modules |

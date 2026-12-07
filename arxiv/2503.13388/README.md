# A Mathematical Model for a Universal Digital Quantum Computer (`arXiv:2503.13388v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every mathematical definition, lemma, proposition, theorem, corollary, and
concrete 3-qubit quantum circuit construction in `arXiv:2503.13388v5`, proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_13388`.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`article_v5.tex` of Antonio Falcó, Daniela Falcó--Pomares, and
Hermann G. Matthies, *"A mathematical model for a universal digital quantum computer with an
application to the Grover-Rudolph algorithm"* (`arXiv:2503.13388v5`), together with the
corresponding Lean 4 counterexamples and amended statements in `namespace
Papers.arxiv_2503_13388`. All counterexamples and repairs are proved under standard Lean axioms.

---

### 1. Hilbert–Schmidt Norm of a Rank-One Outer Product (Sections 2.1.2 & 2.1.3)

- **Source location**: `article_v5.tex` (`arXiv:2503.13388v5`), Section 2.1.2, line 368, and
  Section 2.1.3, line 414.
- **Source statement**: Line 368 writes $\|\ket{\Psi}\bra{\Psi}\|_{\mathrm{HS}} = \|\Psi\|$ for
  $\Psi \in \mathbb{H}_N$, and line 414 writes $\|\ket{u}\bra{u}\|_{\mathrm{HS}} = \|u\|$ for a
  nonzero vector $u \in \mathbb{H}_N$.
- **Mathematical note**: Since
  $\mathrm{tr}((\ket{\Psi}\bra{\Psi})^\star (\ket{\Psi}\bra{\Psi})) = \langle \Psi \mid \Psi
  \rangle^2 = \|\Psi\|^4$, the Hilbert–Schmidt (Frobenius) norm satisfies
  $\|\ket{\Psi}\bra{\Psi}\|_{\mathrm{HS}} = \|\Psi\|^2$, which equals $\|\Psi\|$ if and only if
  $\|\Psi\| \in \{0, 1\}$.
- **Lean counterexample**: `Papers.arxiv_2503_13388.hsNorm_ketBra_self_ne_norm_counterexample`
  (`AlgebraicProbability.lean`), exhibiting a nonzero vector $\Psi \in \mathbb{C}^2$ with
  $\|\ket{\Psi}\bra{\Psi}\|_{\mathrm{HS}} \ne \|\Psi\|$.
- **Formalization**: `Papers.arxiv_2503_13388.hsNorm_ketBra_self` proves
  $\|\ket{\Psi}\bra{\Psi}\|_{\mathrm{HS}} = \|\Psi\|^2$ for all $\Psi$, and
  `Papers.arxiv_2503_13388.hsNorm_ketBra_self_of_norm_eq_one` recovers
  $\|\ket{\Psi}\bra{\Psi}\|_{\mathrm{HS}} = 1 = \|\Psi\|$ when $\|\Psi\| = 1$.

---

### 2. Normalization and Ambient Dimension in the Bernoulli Observable Example (Section 2.1.4)

- **Source location**: `article_v5.tex` (`arXiv:2503.13388v5`), Section 2.1.4, lines 554–575.
- **Source statement**: For $A = \ket{u}\bra{u} \in \mathcal{M}_1(\mathbb{M}_N(\mathbb{C}))$ (where
  $\mathcal{M}_1(\mathbb{M}_N(\mathbb{C}))$ denotes the set of rank-one matrices, requiring $u \ne
  0$ on lines 399–416 without fixing $\|u\| = 1$), the example states $\sigma(A) = \{0, 1\}$ and
  $P_{\{A = 1\}} = \frac{1}{\|u\|^2}\ket{u}\bra{u}$.
- **Mathematical note**: Because $A u = \|u\|^2 u$, the nonzero eigenvalue of $A = \ket{u}\bra{u}$
  is $\|u\|^2$ rather than $1$ whenever $\|u\| \ne 1$ (and $0 \in \sigma(A)$ requires $N \ge 2$).
  When $\|u\| \ne 1$, $1 \notin \sigma(A)$ and $P_{\{A = 1\}} = 0 \ne
  \frac{1}{\|u\|^2}\ket{u}\bra{u}$.
- **Lean counterexample**: `Papers.arxiv_2503_13388.bernoulli_nonunit_counterexample`
  (`QuantumLaws.lean`), verifying on $N = 2$ with $u = (2, 0)^\top$ that $A = \ket{u}\bra{u}$ has
  rank $1$ while $1 \notin \sigma(A)$ and $P_{\{A = 1\}} = 0 \ne \frac{1}{\|u\|^2}\ket{u}\bra{u}$.
- **Formalization**: `Papers.arxiv_2503_13388.bernoulli_quantumLaw_of_ne_zero` proves the spectral
  projector and Born law at eigenvalue $\|u\|^2$ (and at $0$ for $N \ge 2$) for arbitrary $u \ne
  0$, and `Papers.arxiv_2503_13388.bernoulli_quantumLaw` proves $\sigma(A) = \{0, 1\}$ and the
  Bernoulli law under $\|u\| = 1$ and $N \ge 2$.

---

### 3. Computational-Basis Alignment and Non-Degeneracy of QPU / UDQC Observables (Sections 3.1, 3.3 & 4)

- **Source location**: `article_v5.tex` (`arXiv:2503.13388v5`), Section 3.1, lines 647–664 and
  725–773; Section 3.3, Example 1, lines 918–926; Section 4, Theorem 4.1
  (lines 1072–1081) and Theorem 4.6 (lines 1286–1293).
- **Source statement**: A single-qubit QPU is defined as an arbitrary Hermitian matrix $A \in
  \mathbb{M}_2(\mathbb{C})$ with spectral decomposition $A = U (\lambda_0 \ket{0}\bra{0} + \lambda_1
  \ket{1}\bra{1}) U^\star$ ($\lambda_0 \le \lambda_1$, lines 647–655), and an $n$-qubit QPU / UDQC
  is defined from arbitrary single-qubit Hermitian factors $A_1, \dots, A_n$ (lines 725–728,
  873–884). Subsequent formulas write $P_{\{A = \lambda_z\}} = \ket{z}\bra{z}$ (line 658),
  $\mathbb{P}_\rho(A = \lambda_{\mathbf{z}}) = \prod_{k=1}^n |\langle z_k \mid \psi_k\rangle|^2$
  (line 769), $\mathbb{P}_{\mathcal{N}_{\rho_0}(I_N)}(A = \lambda_{b_n(0)}) = 1$ with $0$ for $k \ne
  0$ (lines 920–925), and computational-basis Born laws in Theorems 4.1 and 4.6.
- **Mathematical note**:
  1. When an observable has degenerate eigenvalues ($\lambda_0 = \lambda_1$, e.g. $A_0 = I_2$),
     $P_{\{A = \lambda_0\}} = I_2 \ne \ket{0}\bra{0}$ and $\mathbb{P}_{\mathcal{N}_{\rho_0}(U)}(A =
     \lambda_0) = 1$ for *every* unitary $U$, so non-degenerate dyadic laws such as $(1/2, 1/2)$
     cannot be realized by any quantum circuit.
  2. When $\lambda_0 < \lambda_1$ and $U \in \mathrm{U}(2)$ is not diagonal in the computational
     basis (e.g. Pauli-$X$ eigenstates), $P_{\{A = \lambda_z\}} = U \ket{z}\bra{z} U^\star \ne
     \ket{z}\bra{z}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_13388.singleQubit_degenerate_counterexample` (`QuantumProcessorModel.lean`)
  - `Papers.arxiv_2503_13388.singleQubit_pauliX_counterexample` (`QuantumProcessorModel.lean`)
  - `Papers.arxiv_2503_13388.example1_rotated_obs_counterexample` (`QuantumProcessorModel.lean`)
  - `Papers.arxiv_2503_13388.grover_rudolph_degenerate_udqc_counterexample`
    (`GroverRudolphCircuit.lean`)
- **Formalization**: `Papers.arxiv_2503_13388.singleQubit_spectralEvent_conj` proves $P_{\{A =
  \lambda_z\}} = U \ket{z}\bra{z} U^\star$ whenever $\lambda_0 < \lambda_1$; computational-basis
  projectors and distinct computational eigenvalues $\lambda_{b_n(k)}$ are captured by
  `UniversalDigitalQuantumComputer.IsComputationalNonDegenerate` (satisfied concretely for all $n$
  by `canonicalUDQC n` with $\lambda_{b_n(k)} = 2^k$,
  `isComputationalNonDegenerate_canonicalUDQC`), under which Example 1 (`example1_udqc_identity_law`),
  Example 2 (`example2_powersOfTwo_quantumLaw`), Theorem 4.6 (`grover_rudolph_trig_circuit`), and
  Theorem 4.1 (`grover_rudolph`, `grover_rudolph_canonicalUDQC`) hold in full.

---

### 4. Control-Bit Tuple Length in Lemma 4.9 (Section 4.2.1)

- **Source location**: `article_v5.tex` (`arXiv:2503.13388v5`), Section 4.2.1, lines 1412 and
  1425–1427 (Lemma 4.9).
- **Source statement**: For $2 \le \ell \le n$ and $\mathbf{z} \in \mathbb{Z}_2^{n - \ell + 1}$,
  states that $I_{2^{\ell - 1}} \otimes \mathsf{CC}_{\mathbf{z}}^{(1)} \in
  \mathrm{Emb}(\mathrm{U}(2), \mathrm{U}(2^n))$ (while line 1415 indexes the complementary sum over
  $\mathbf{z}' \in \mathbb{Z}_2^{n - \ell}$, and line 1524 writes $I_{2^{n - \ell}} \otimes
  \mathsf{CC}_{\mathbf{z}}^{(1)}$).
- **Mathematical note**: Because $\mathsf{CC}_{\mathbf{z}}^{(1)}$ acts on $|\mathbf{z}| + 1$ qubits,
  taking $\mathbf{z} \in \mathbb{Z}_2^{n - \ell + 1}$ alongside the left factor $I_{2^{\ell - 1}}$
  gives total dimension $2^{\ell - 1} \cdot 2^{(n - \ell + 1) + 1} = 2^{n + 1} \ne 2^n$.
- **Lean counterexample**: `Papers.arxiv_2503_13388.kronecker_dim_mismatch_controlGates1`
  (`ControlledQuantumGates.lean`).
- **Formalization**: Both consistent indexings into $\mathrm{Emb}(\mathrm{U}(2), \mathrm{U}(2^n))$ are
  formalized and proved: `Papers.arxiv_2503_13388.prefixControlGateEmbedding` ($I_{2^j} \otimes
  \mathsf{CC}_w^{(1)}$ for $j \in \mathrm{Fin}\;n$ and $w \in \mathbb{Z}_2^{n - 1 - j}$, matching
  $I_{2^{\ell - 1}}$ with $\mathbf{z} \in \mathbb{Z}_2^{n - \ell}$ on line 1415, as well as
  $I_{2^{n - \ell}} \otimes \mathsf{CC}_w^{(1)}$ on line 1524 via $j = n - \ell$) and
  `Papers.arxiv_2503_13388.prefixControlGateEmbedding_shift` ($I_{2^{\ell - 2}} \otimes
  \mathsf{CC}_{\mathbf{z}}^{(1)}$ for $2 \le \ell \le n$ and $\mathbf{z} \in \mathbb{Z}_2^{n - \ell
  + 1}$).

---

### 5. Exact Quantum Circuit Length $2^n - 1$ When Rotation Angles Vanish (Sections 3.4 & 4.2)

- **Source location**: `article_v5.tex` (`arXiv:2503.13388v5`), Section 3.4, lines 1020–1028, vs.
  Section 4, lines 1076, 1290, and 1526 (Theorems 4.1 and 4.6).
- **Source statement**: Section 3.4 defines a quantum circuit $(U_\ell, \dots, U_1)$ of length
  $\ell$ for $U \in \mathrm{U}(N)$ by requiring $U = I_N \iff \ell = 0$, $U_j \in \mathrm{QG}(N)
  \setminus \{I_N\}$ for all $j$, and $U_{j+1} U_j \ne I_N$ for $1 \le j \le \ell - 1$. Theorems 4.1
  and 4.6 (and the proof conclusion on line 1526) claim that the $(2^n - 1)$-gate product of
  controlled $\mathsf{R}(\theta_w)$ rotations has exact quantum circuit length $N - 1 = 2^n - 1$ for
  arbitrary angle families $\theta_w$ / arbitrary normalized nonnegative densities $\varrho$.
- **Mathematical note**: Since $\mathsf{R}(0) = I_2$, any stage gate with $\theta_w = 0$ equals
  $I_{2^n}$ (as noted in Section 4.3, line 1571, where $\theta_1 = \theta_{10} = \theta_{01} = 0$
  reduces the $n = 3$ rotation circuit from $7$ gates to $4$ gates). In particular, when $\theta =
  0$ identically, every gate in the unreduced $(2^n - 1)$-gate rotation list equals $I_{2^n}$ and
  their product is $I_{2^n}$, which cannot be represented by a non-empty `IsQuantumCircuit`.
- **Lean counterexample**: `Papers.arxiv_2503_13388.rotUnitary_zero_not_isQuantumCircuit`
  (`GroverRudolphCircuit.lean`).
- **Formalization**:
  1. Replacing $\mathsf{R}(\alpha)$ on $\mathrm{U}(2)$ by the single-qubit Householder reflection
     $\widetilde{\mathsf{R}}(\alpha) = \begin{bmatrix}\cos\alpha & \sin\alpha \\ \sin\alpha &
     -\cos\alpha\end{bmatrix} \in \mathrm{U}(2)$ (`reflRotUnitary`) preserves the action
     $\widetilde{\mathsf{R}}(\alpha)\ket{0} = \cos\alpha\ket{0} + \sin\alpha\ket{1}$ while ensuring
     $\widetilde{\mathsf{R}}(\alpha) \ne I_2$, adjacent non-cancellation, and total product $\ne
     I_{2^n}$ for *every* angle family $\theta$, establishing exact circuit length $2^n - 1$ for all
     angle families and all normalized nonnegative integrable densities in
     `isQuantumCircuit_groverCircuitGates_reflRot`, `grover_rudolph_trig_circuit`, and
     `grover_rudolph`.
  2. For literal $\mathsf{R}(\alpha)$ gates when all angles lie in $(0, \pi / 2]$, exact circuit
     length $2^n - 1$ is proved in `isQuantumCircuit_groverCircuitGates_rot_of_mem_Ioc`,
     `grover_rudolph_trig_circuit_rot_of_mem_Ioc`, and `grover_rudolph_rot_of_mem_Ioc`.
  3. For reduced literal $\mathsf{R}(\alpha)$ gate lists at arbitrary angles, circuit length $\le
     2^n - 1$ is proved in `grover_rudolph_trig_circuit_rot_le` and `grover_rudolph_rot_le`.

---

### 6. Angle Evaluations in the 3-Qubit Powers-of-Two Circuit (Section 4.3)

- **Source location**: `article_v5.tex` (`arXiv:2503.13388v5`), Section 4.3, lines 1560, 1569, and
  1593.
- **Source statement**: For the piecewise-constant density $\varrho$ of Section 4.3 with dyadic
  masses $1/3$ at $k \in \{1, 2, 4\}$ (preparing $\frac{1}{\sqrt{3}}(\ket{100} + \ket{010} +
  \ket{001})$), line 1560 writes $\theta = \arccos\sqrt{2/3} = \pi / 6$, line 1569 writes
  $\theta_0 = \arccos\sqrt{(\int_0^{1/4}\varrho)/(\int_0^{1/2}\varrho)} = \pi / 2$, and line 1593
  writes the 4-gate circuit using $\mathsf{R}(\pi/2)$ at $\theta_0$ and $\mathsf{R}(\pi/6)$ at
  $\theta$.
- **Mathematical note**: Since $\cos(\pi / 6) = \sqrt{3}/2$, $\arccos\sqrt{2/3} \ne \pi / 6$; and
  since $(\int_0^{1/4}\varrho)/(\int_0^{1/2}\varrho) = (1/3)/(2/3) = 1/2$, the exact angle is
  $\theta_0 = \arccos(1/\sqrt{2}) = \pi / 4 \ne \pi / 2$. Evaluating the literal circuit printed on
  line 1593 gives probability $0 \ne 1/3$ at $k = 1$ ($\ket{100}$) because $\cos(\pi/2) = 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_13388.arccos_sqrt_two_div_three_ne_pi_div_six`
    (`GroverRudolphDensities.lean`)
  - `Papers.arxiv_2503_13388.groverAngle_powersOfTwoDensity_zero_ne_pi_div_two`
    (`GroverRudolphDensities.lean`)
  - `Papers.arxiv_2503_13388.powersOfTwo_literal_circuit_counterexample`
    (`GroverRudolphCircuit.lean`)
- **Formalization**: `Papers.arxiv_2503_13388.groverAngle_powersOfTwoDensity_nil` and
  `Papers.arxiv_2503_13388.groverAngle_powersOfTwoDensity_zero` compute the exact angles
  $\theta = \arccos\sqrt{2/3}$ and $\theta_0 = \pi / 4$, and
  `Papers.arxiv_2503_13388.powersOfTwo_repaired_circuit` proves that the resulting 4-gate circuit
  `powersOfTwoCircuitGates` has exact circuit length $4$, maps $\ket{b_3(0)}$ to
  $\frac{1}{\sqrt{3}}(\ket{b_3(1)} + \ket{b_3(2)} + \ket{b_3(4)})$, and reproduces all eight dyadic
  integrals of `powersOfTwoDensity`.

---

### 7. State Subscript in the Tent-Density Law Display (Section 4.4)

- **Source location**: `article_v5.tex` (`arXiv:2503.13388v5`), Section 4.4, line 1621.
- **Source statement**: Writes $\mathbb{P}_{\rho_0}(\mathsf{A} = \lambda_{b_3(k)}) =
  \int_{k/2^3}^{(k+1)/2^3} \varrho(x)\,dx$ for $0 \le k \le 7$ with subscript $\rho_0$ rather than
  the evolved state $\mathcal{N}_{\rho_0}(\mathsf{U})$.
- **Mathematical note**: Under the initial state $\rho_0 = \ket{000}\bra{000}$,
  $\mathbb{P}_{\rho_0}(\mathsf{A} = \lambda_{b_3(0)}) = 1 \ne 1/32 = \int_0^{1/8} \varrho(x)\,dx$.
- **Lean counterexample**: `Papers.arxiv_2503_13388.tentDensity_initialState_law_ne`
  (`GroverRudolphCircuit.lean`).
- **Formalization**: `Papers.arxiv_2503_13388.tentDensity_grover_rudolph_circuit` proves that the
  7-gate circuit `tentCircuitGates` (expanded explicitly in `tentCircuitGates_eq_explicit` to match
  the Section 4.4 circuit diagram) produces the exact evolved law
  $\mathbb{P}_{\mathcal{N}_{\rho_0}(\mathsf{U})}(\mathsf{A} = \lambda_{b_3(k)}) =
  \int_{k/8}^{(k+1)/8} \varrho(x)\,dx = (1/32, 3/32, 5/32, 7/32, 7/32, 5/32, 3/32, 1/32)_k$.

## Source & Attribution

- **Title**: *A mathematical model for a universal digital quantum computer with an application to the Grover-Rudolph algorithm*
- **Author(s)**: Antonio Falcó, Daniela Falcó--Pomares, Hermann G. Matthies
- **Copyright**: Copyright © 2025 Antonio Falcó, Daniela Falcó--Pomares, Hermann G. Matthies (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13388 (`arXiv:2503.13388v5`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers Section 2 (algebraic probability spaces, Hilbert–Schmidt inner
  product, unique density-matrix representation of states, rank-stratified density matrices,
  spectral theorem, extreme points of the state space, quantum random variables, events, Born laws,
  and unitary conjugation invariance), Section 3 and Appendices A–B (single-qubit and $n$-qubit
  QPUs, Liouville–von Neumann ODE existence/uniqueness/rank-invariance, Universal Digital Quantum
  Computers, elementary quantum gates, universal dictionaries, $\binom{N}{2}$ two-level unitary
  synthesis, and quantum circuits), and Section 4 (dyadic trigonometric integral decomposition,
  controlled unitary embeddings, Theorems 4.1 and 4.6 on Grover–Rudolph circuit synthesis, the
  Section 4.3 powers-of-two 3-qubit circuit, and the Section 4.4 tent-density 3-qubit circuit and
  circuit diagram).
- **Non-theorem empirical simulation plot**: In Section 4.4 (lines 1695 and 1716–1726), the preprint
  also displays an empirical 2048-shot Qiskit `qasm_simulator` histogram approximating the
  theoretical dyadic integrals $(1/32, 3/32, 5/32, 7/32, 7/32, 5/32, 3/32, 1/32)$; the exact output
  distribution of the 7-gate quantum circuit is proved symbolically in
  `tentDensity_grover_rudolph_circuit`, while stochastic simulator sampling plots are outside
  theorem scope.
- **Source statement notes**: Minor hypothesis and arithmetic clarifications (with compiling
  counterexamples and proved repairs) are documented in `## Formalization Notes`.

## Canonical Shared Foundations Reused

- `Matrix.IsDensityMatrix` (`PaperLib.InformationTheory.QuantumEntropy.Gibbs`)
- `QuantumInformation.IsDensityOperator`, `QuantumInformation.IsProjectiveMeasurement`,
  `QuantumInformation.bornFinsupp`, `QuantumInformation.IsDensityOperator.bornPMF`
  (`PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement`)
- `TauCeti.StarPositiveFunctional` (`TauCeti.Analysis.StarAlgebra.GNS.Basic`)
- `Matrix.frobeniusInnerProductSpace` (`TauCeti.Analysis.Matrix.Frobenius`)
- `Matrix.UnitaryGroup.exists_expUnitary_eq` (`TauCeti.Analysis.Matrix.UnitaryGroup.Connected`)
- `Matrix.blockSucc`, `Matrix.unitaryProdBlockSucc`, `Matrix.UnitaryGroup.sum`
  (`TauCeti.LinearAlgebra.Matrix.BlockSucc`, `TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block`,
  `TauCeti.LinearAlgebra.Matrix.UnitaryGroup.CornerBlock`)
- `Matrix.unitaryGroup`, `Matrix.kronecker`, `NormedSpace.exp`, `IntervalIntegrable`,
  `intervalIntegral` (`Mathlib`)

## Module Map

| Module | Paper sections | Contents |
|:--- |:--- |:--- |
| [`AlgebraicProbability.lean`](Papers/arxiv_2503_13388/AlgebraicProbability.lean) | Sec. 2.1–2.1.3 | Algebraic states (`IsAlgebraicState`), classical `(Ω, ℱ, P)` expectation states, Hilbert–Schmidt Riesz theorem (`state_density_matrix`), fixed-rank strata, spectral theorem (`svd_spectral_theorem`), extreme-point characterization of pure states (`extremePoints_isDensityMatrix_eq_densityMatrixOfRank_one`). |
| [`QuantumLaws.lean`](Papers/arxiv_2503_13388/QuantumLaws.lean) | Sec. 2.1.4 | Quantum random variables (`IsQuantumRandomVariable`), spectral event projectors (`spectralEvent`), Born probability laws (`quantumLaw`), Bernoulli & general finite-spectrum laws, unitary conjugation invariance (`unitary_invariance_quantumLaw`). |
| [`UnitaryEmbeddings.lean`](Papers/arxiv_2503_13388/UnitaryEmbeddings.lean) | Sec. 3.4, App. B | Unitary group embeddings (`UnitaryEmbedding`), elementary quantum gates (`elementaryQuantumGates`), quantum & universal dictionaries (`IsQuantumDictionary`, `IsUniversalDictionary`), corner embeddings `upEmbedding`, `downEmbedding`, `twoLevelEmbedding`. |
| [`UniversalDictionary.lean`](Papers/arxiv_2503_13388/UniversalDictionary.lean) | Sec. 3.4, App. B | Axis-reduction lemma (`reduction_to_first_axis`), inductive factorization of $\mathrm{U}(N)$ into $\binom{N}{2}$ elementary gates (`universal_dictionary_extended`, `general_universal_dictionary`, `universal_dictionary`), quantum circuits (`IsQuantumCircuit`, `exists_isQuantumCircuit`). |
| [`LiouvilleDynamics.lean`](Papers/arxiv_2503_13388/LiouvilleDynamics.lean) | Sec. 3.2, App. A | Boundedness and Hilbert–Schmidt self-adjointness of $[H, \cdot]$ (`commutatorHilbertCLM_isSelfAdjoint`), existence, uniqueness, and rank-stratified invariance of the Liouville–von Neumann ODE (`liouville_von_neumann`), skew-Hermitian exponential surjectivity (`unitaryGroup_eq_exp_skewAdjoint`). |
| [`TrigonometricDecomposition.lean`](Papers/arxiv_2503_13388/TrigonometricDecomposition.lean) | Sec. 3.1, Sec. 4.1 | Little-endian binary equivalence (`binaryEquiv`), dyadic interval splitting (`binaryEquiv_two_mul`, `sum_integral_dyadicPoint_eq`, `binaryEquiv_drop`), Grover–Rudolph angle parameters (`groverAngle`), recursive trigonometric product theorem (`rudolph_grover_proposition`). |
| [`QuantumProcessorModel.lean`](Papers/arxiv_2503_13388/QuantumProcessorModel.lean) | Sec. 3.1–3.4 | Kronecker product properties 1–7, single-qubit and $n$-qubit QPUs (`IsSingleQubitQPU`, `IsNQubitQPU`), Universal Digital Quantum Computers (`UniversalDigitalQuantumComputer`, `canonicalUDQC`), Examples 1 & 2, wire embeddings (`wireEmbedding`), non-universality of $\mathcal{W}_{2^n}$ (`not_isUniversalDictionary_wireDictionary`). |
| [`GroverRudolphDensities.lean`](Papers/arxiv_2503_13388/GroverRudolphDensities.lean) | Sec. 4.3–4.4 | Powers-of-two step density (`powersOfTwoDensity`) and piecewise-linear tent density (`tentDensity`), dyadic integrals, and exact Grover–Rudolph angle evaluations. |
| [`ControlledQuantumGates.lean`](Papers/arxiv_2503_13388/ControlledQuantumGates.lean) | Sec. 3.3–3.4, Sec. 4.2.1 | Rank-one control projectors (`controlProjGate`), controlled unitary embeddings (`controlGateEmbedding`), CNOT gate (`cnotGate`), identity-tensored prefix control embeddings (`prefixControlGateEmbedding`), rotation & reflection gates (`rotUnitary`, `reflRotUnitary`). |
| [`GroverRudolphCircuit.lean`](Papers/arxiv_2503_13388/GroverRudolphCircuit.lean) | Sec. 4, Sec. 4.2–4.4 | Inductive Grover–Rudolph stage & circuit synthesis (`groverStageGates`, `groverCircuitGates`), Theorems 4.6 & 4.1 (`grover_rudolph_trig_circuit`, `grover_rudolph`, `grover_rudolph_canonicalUDQC`), repaired Section 4.3 4-gate circuit (`powersOfTwo_repaired_circuit`), and Section 4.4 7-gate tent-density circuit (`tentCircuitGates_eq_explicit`, `tentDensity_grover_rudolph_circuit`). |

## Main Theorem Correspondence

| Paper statement (`article_v5.tex`) | Description | Primary Lean declaration(s) |
|:--- |:--- |:--- |
| Theorem 2.2 (Sec. 2.1.3) | Unique density-matrix representation of states on $\mathbb{M}_N(\mathbb{C})$ | `state_density_matrix` |
| Theorem 2.3 (Sec. 2.1.3) | Spectral decomposition of Hermitian matrices & orthogonal spectral projections | `svd_spectral_theorem` |
| Unlabelled (Sec. 2.1.3, lines 441–446) | Extreme points of $\mathcal{S}(\mathbb{M}_N(\mathbb{C}))$ equal rank-one pure states | `extremePoints_isDensityMatrix_eq_densityMatrixOfRank_one` |
| Theorem 2.9 (Sec. 2.1.4) | Unitary conjugation invariance of the law of $A$ | `unitary_invariance_quantumLaw` |
| Proposition A.1 (App. A) | Boundedness and Hilbert–Schmidt self-adjointness of $[H, \cdot]$ | `commutatorCLM_isBoundedLinearMap`, `commutatorHilbertCLM_isSelfAdjoint` |
| Theorem 3.3 (Sec. 3.2, App. A) | Existence, uniqueness, and rank-stratified invariance for the Liouville–von Neumann ODE | `liouville_von_neumann`, `liouville_von_neumann_unique` |
| Lemma B.2 (App. B) | Reduction of a nonzero vector in $\mathbb{C}^N$ ($N \ge 3$) to $\mathbb{R}_{>0} e_0$ by $N - 1$ elementary gates | `reduction_to_first_axis` |
| Proposition B.3 (App. B) | Inductive two-level unitary factorization in $\mathrm{U}(N)$ | `universal_dictionary_extended` |
| Theorem B.1, Theorem 3.8 (Sec. 3.4, App. B) | Exact $\binom{N}{2}$-gate universality of $\mathrm{QG}(N)$ and quantum circuit existence | `general_universal_dictionary`, `universal_dictionary`, `isUniversalDictionary_elementaryQuantumGates`, `exists_isQuantumCircuit` |
| Lemma 4.3, Corollary 4.4, Lemma 4.5 (Sec. 4.1) | Binary doubling/truncation identities and dyadic interval integral splitting | `binaryEquiv_two_mul`, `binaryEquiv_two_mul_add_one`, `binaryEquiv_two_mul_add_two`, `sum_integral_dyadicPoint_eq`, `binaryEquiv_drop` |
| Theorem 4.2 (Sec. 4.1) | Recursive trigonometric product decomposition of dyadic integrals | `rudolph_grover_proposition`, `exists_grover_rudolph_angles` |
| Lemma 4.7, Lemma 4.9 (Sec. 4.2.1) | Unitary embeddings $\mathsf{CC}_{\mathbf{z}}^{(\ell)}$ and $I_{2^j} \otimes \mathsf{CC}_w^{(1)}$ | `controlGateEmbedding`, `prefixControlGateEmbedding`, `prefixControlGateEmbedding_shift` |
| Theorem 4.6 (Sec. 4.2) | Synthesis of a $(2^n - 1)$-gate quantum circuit realizing $\prod_j \mathsf{T}_{z_j}^2(\theta)$ | `grover_rudolph_trig_circuit`, `grover_rudolph_trig_circuit_rot_of_mem_Ioc`, `grover_rudolph_trig_circuit_rot_le` |
| Theorem 4.1 (Sec. 4) | Grover–Rudolph $(2^n - 1)$-gate quantum circuit encoding $\int_{k/2^n}^{(k+1)/2^n} \varrho(x)\,dx$ | `grover_rudolph`, `grover_rudolph_canonicalUDQC`, `grover_rudolph_rot_of_mem_Ioc`, `grover_rudolph_rot_le` |
| Sec. 4.3 & Sec. 4.4 | Concrete 3-qubit quantum circuits for the powers-of-two and tent densities | `powersOfTwo_repaired_circuit`, `tentCircuitGates_eq_explicit`, `tentDensity_grover_rudolph_circuit` |

# Advance Sharing for Stabilizer-Based Quantum Secret Sharing Schemes (`arXiv:2502.06247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mamoru Shibata, *Advance sharing for stabilizer-based quantum secret
sharing schemes* (`arXiv:2502.06247v1`, `arXiv.tex`).

All compiled definitions, constructions, lemmas, theorems, remarks, and explicit seven-qubit
examples in `arXiv.tex:1-418` (0 figures) are formalized inside `namespace Papers.arxiv_2502_06247`
with zero `sorry`s and verified **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems and zero open-conjecture axioms. Two minor
statement discrepancies in the preprint (`arXiv.tex:183` and `arXiv.tex:386, 388, 393`) are
explicitly refuted, repaired, and propagated across all downstream results; see
[Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Advance sharing for stabilizer-based quantum secret sharing schemes*
- **Author(s)**: Mamoru Shibata
- **Copyright**: Copyright © 2025 Mamoru Shibata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06247 (`arXiv:2502.06247v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Upstream Reuse

- **Formalized scope**:
  - Section 2.1 (`arXiv.tex:96-128`): prime-dimension shift/phase matrices $X_p, Z_\omega$,
    multi-qudit Pauli operators $M(\vec{a}\mid \vec{b})$, Pauli group $E_n$, symplectic projection
    $f : E_n \to \mathbb{F}_p^{2n}$, commutative stabilizers $S$, compatible characters $\chi$,
    and stabilizer codespaces $Q(S, \chi)$ of complex dimension $p^{n - \dim f(S)}$.
  - Sections 2.2–2.3 (`arXiv.tex:130-196`): symplectic shortening $C_{(s)}^{(J)}$ and puncturing,
    shortened/restricted stabilizers $S_{(s)}^{(J)}$ and $S_{(s)}^{(\overline{J})}$,
    $\dim f(S)_{(s)}^{(\overline{J})} + \ell + k = |J|$, isometric stabilizer encoders,
    Lemma 2 (`Proving`, `arXiv.tex:186-196`), qualified and forbidden sets, Eq. (2)
    (`arXiv.tex:150-152`), Ogawa complement duality (`arXiv.tex:154`), and Lemma 1 (`junbi`,
    Eq. (4), `arXiv.tex:161-169`) for EAQECC advance sharing.
  - Section 3 (`arXiv.tex:198-247`): Example 1 (`ex_one`), proving $J = \{5, 6, 7\}$ is
    qualified, $\overline{J} = \{1, 2, 3, 4\}$ is forbidden, yet $\overline{J}$ is not EAQECC
    advance shareable ($1 + 8 = 9 \ne 6$), together with the `arXiv.tex:183` statement-discrepancy
    refutation and repair.
  - Section 4 (`arXiv.tex:249-402`): unitary-transformation advance sharing scheme ($U_J$,
    initial state $|\Phi_J\rangle$, Eq. (12)–(13)), the Main Theorem proving a share subset $A$
    is unitarily advance shareable if and only if $A$ is forbidden, Remark 1 EAQECC parameter
    identities for the punctured code, and Example 2 (`ex_stabilizer`) constructing explicit
    orthonormal bases, stabilizer encoder, $U_J$, and $|\Phi_J\rangle$ (including the
    `arXiv.tex:386, 388, 393` qubit-ordering refutations and repairs).
- **Upstream carriers reused**:
  - `TauCeti.symplecticForm`, `TauCeti.symplecticDual`, `TauCeti.symplecticHull`,
    `TauCeti.eaqeccLogicalDim`, `TauCeti.eaqeccEbits`
    (`PaperLib.InformationTheory.Coding.Hull`)
  - `TauCeti.shorten`, `TauCeti.puncture`, `TauCeti.finrank_shorten_add_finrank_puncture_compl`
    (`TauCeti.InformationTheory.Coding.Puncture.Basic`)
  - `TauCeti.symplecticDual_symplecticDual`, `TauCeti.isRefl_symplecticForm`,
    `TauCeti.nondegenerate_symplecticForm` (`TauCeti.InformationTheory.Coding.Duality`)
  - `Matrix.quditShift`, `Matrix.quditPhase`, `WeylHeisenberg.rootOfUnity`
    (`PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg`)
  - `Matrix.piKronecker` (`PaperLib.InformationTheory.QuantumEntropy.Multipartite`)
  - `CStarMatrix`, `QuantumChannel`, `CStarMatrix.IsDensityMatrix`, `CStarMatrix.pureState`,
    `QuantumChannel.ofSchrodingerKraus`, `QuantumChannel.partialTraceLeft`,
    `QuantumChannel.partialTraceRight`, `QuantumChannel.kronecker`, `QuantumChannel.replace`,
    `Matrix.partialTraceLeft`, `Matrix.partialTraceRight`
    (`PaperLib.InformationTheory.QuantumChannel.Tensor`)

## Module Map

- [Papers/arxiv_2502_06247.lean](Papers/arxiv_2502_06247/): Top-level public export module.
- [PauliOperators.lean](Papers/arxiv_2502_06247/PauliOperators.lean): Shift/phase matrices $X_p, Z_\omega$, multi-qudit
  Pauli operators $M(\vec{a} \mid \vec{b})$, symplectic commutation relation, and
  Hilbert–Schmidt orthonormal basis.
- [QuantumSubsystem.lean](Papers/arxiv_2502_06247/QuantumSubsystem.lean): Bipartite index/Hilbert splits, `ketTensor`,
  `ketBra`, reindexing/marginal CPTP channels, and Bell states.
- [PauliStabilizer.lean](Papers/arxiv_2502_06247/PauliStabilizer.lean): Pauli group $E_n$, symplectic projection $f$,
  stabilizers $S$, compatible characters $\chi$, codespaces $Q(S, \chi)$, and
  $\dim Q(S, \chi) = p^{n - \dim f(S)}$.
- [SymplecticShortening.lean](Papers/arxiv_2502_06247/SymplecticShortening.lean): Symplectic shortening and puncturing,
  duality, restricted/shortened stabilizers $S_{(s)}^{(J)}$ and $S_{(s)}^{(\overline{J})}$,
  repaired $\dim Q(S_{(s)}^{(J)}) = p^\ell$, and $\dim f(S)_{(s)}^{(\overline{J})} + \ell + k = |J|$.
- [StabilizerEncoding.lean](Papers/arxiv_2502_06247/StabilizerEncoding.lean): Isometric stabilizer encoders, encoding
  channels, and Lemma 2 (`Proving`).
- [SecretSharing.lean](Papers/arxiv_2502_06247/SecretSharing.lean): Operational qualified/forbidden sets, Eq. (2),
  and Ogawa complement duality.
- [EaqeccAdvanceSharing.lean](Papers/arxiv_2502_06247/EaqeccAdvanceSharing.lean): EAQECC advance sharing protocol,
  Lemma 1 (`junbi`, Eq. (4)), and necessity of forbidden sets.
- [UnitaryAdvanceSharing.lean](Papers/arxiv_2502_06247/UnitaryAdvanceSharing.lean): Initial state $|\Phi_J\rangle$,
  unitary $U_J$, Eq. (13), Main Theorem (advance shareable $\iff$ forbidden), and Remark 1.
- [ExampleOne.lean](Papers/arxiv_2502_06247/ExampleOne.lean): Seven-qubit Example 1 (`ex_one`) separating forbidden sets
  from EAQECC advance shareable sets, plus `arXiv.tex:183` refutations and repair.
- [ExampleTwo.lean](Papers/arxiv_2502_06247/ExampleTwo.lean): Seven-qubit Example 2 (`ex_stabilizer`) character $\chi$,
  access structure, explicit bases $\{|\varphi_{\overline{J}}(u)\rangle\}$ and
  $\{|\phi_J(u,v)\rangle\}$, codewords $\{|\Psi_v\rangle\}$, and stabilizer encoder.
- [ExampleTwoUnitary.lean](Papers/arxiv_2502_06247/ExampleTwoUnitary.lean): Explicit unitary $U_J$, initial state
  $|\Phi_J\rangle$, Eq. (13), unitary advance shareability for Example 2, and `arXiv.tex:386,
  388, 393` refutations and repairs.

## Source Correspondence

| Source label (`arXiv.tex`) | Lean declaration(s) in `Papers.arxiv_2502_06247` |
| :--- | :--- |
| Sec. 2.1 (`arXiv.tex:99-128`): $X_p, Z_\omega, E_n, f, Q(S)$ | `quditPhaseMat`, `pauliWord`, `pauliWord_mul_comm`, `pauliGroup`, `pauliToSymplectic`, `IsStabilizer`, `IsCompatibleChar`, `exists_isCompatibleChar`, `stabilizerCodespace`, `finrank_stabilizerCodespace` |
| Sec. 2.2 (`arXiv.tex:146-152`, Eq. (2)): qualified set condition | `symplecticShorten`, `IsQualifiedSymplectic`, `IsQualifiedSet`, `isQualifiedSet_iff_isQualifiedSymplectic` |
| Sec. 2.2 (`arXiv.tex:154`): Ogawa complement duality | `IsForbiddenSet`, `isForbiddenSet_iff_isQualifiedSet_compl` |
| Sec. 2.2, Lemma 1 (`junbi`, Eq. (4), `arXiv.tex:161-169`) | `eaqeccPrepChannel`, `IsEaqeccAdvanceShareable`, `isEaqeccAdvanceShareable_iff`, `isEaqeccAdvanceShareable_implies_isForbiddenSet` |
| Sec. 2.3 (`arXiv.tex:178-184`, `arXiv.tex:183` repaired) | `shortenedStabilizer`, `finrank_stabilizerCodespace_shortened` (literal statement refuted by `exOne_erratum_line183_disproof`) |
| Sec. 2.3, Lemma 2 (`Proving`, `arXiv.tex:186-196`) | `IsStabilizerEncoder`, `exists_stabilizerEncoder`, `orthonormalBasis_qualified`, `codeword_eq_sum_tensor_of_isQualifiedSymplectic` |
| Sec. 3, Example 1 (`ex_one`, `arXiv.tex:204-247`) | `exOneGen`, `exOneS`, `exOneJ`, `exOneA`, `exOne_isQualifiedSet`, `exOne_isForbiddenSet`, `exOne_not_isEaqeccAdvanceShareable`, `exOne_nonvacuity_witness` |
| Sec. 4 (`arXiv.tex:249-306`, Eq. (12)–(13) & Main Theorem) | `advanceInitialState`, `advanceUnitary`, `codeword_eq_unitary_advanceInitialState`, `IsUnitaryAdvanceShareable`, `isUnitaryAdvanceShareable_iff_isForbiddenSet` |
| Sec. 4, Remark 1 (`arXiv.tex:307-310`) | `symplecticHull_symplecticPuncture_eq_symplecticShorten`, `eaqeccLogicalDim_symplecticPuncture`, `eaqeccEbits_symplecticPuncture`, `eaqeccEbits_symplecticPuncture_le`, `finrank_shortened_codespace_compl` |
| Sec. 4, Example 2 (`ex_stabilizer`, `arXiv.tex:312-402`) | `exTwoChi`, `exTwoPhiBar`, `exTwoPhiJ`, `exTwoPsi`, `exTwo_isStabilizerEncoder`, `exTwoUnitary`, `exTwoInitialState`, `exTwo_eq13`, `exTwo_eq13_channel`, `exTwo_isUnitaryAdvanceShareable`, `exTwo_codeword0_repaired`, `exTwo_codeword1_repaired`, `exTwo_initialState_repaired` |

## Formalization Notes

Two minor repairable statement discrepancies were encountered in `arXiv.tex` (`arXiv:2502.06247v1`) and are formally refuted, repaired, and propagated across all downstream proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Shortened Codespace Dimension Parameter (`arXiv.tex:183`, Section 2.3)

- **Compiled source statement** (`arXiv.tex:183-184`, `arXiv:2502.06247v1`): After defining $S_{(s)}^{(J)} = f^{-1}(f(S)_{(s)}^{(J)})$, the preprint writes $\ell = \dim Q(S_{(s)}^{(J)})$ and indexes a basis of $Q(S_{(s)}^{(J)})$ by $\vec{u}_\ell \in \mathbb{F}_p^\ell$.
- **Discrepancy**: Because $S_{(s)}^{(J)}$ is a stabilizer subgroup of $E_{n - |J|}$ whose symplectic image $f(S)_{(s)}^{(J)}$ has dimension $r = \dim_{\mathbb{F}_p} f(S)_{(s)}^{(J)}$, the complex dimension of $Q(S_{(s)}^{(J)})$ is $p^\ell$ rather than $\ell$, where $\ell = |\overline{J}| - \dim_{\mathbb{F}_p} f(S)_{(s)}^{(J)}$. All subsequent uses in the paper—the basis index set $\mathbb{F}_p^\ell$ (`arXiv.tex:184`), the normalization $1/\sqrt{p^\ell}$ in Lemma 2 (`Proving`, `arXiv.tex:193`), Eq. (12) (`arXiv.tex:282`), and Example 2 (`arXiv.tex:339-343`, where $\ell = 1$ and $\dim_{\mathbb{C}} Q(S_{(s)}^{(J)}) = 2$)—use $\dim_{\mathbb{C}} Q(S_{(s)}^{(J)}) = p^\ell$.
- **Lean 4 refutations** (under standard Lean axioms, with standing-hypothesis non-vacuity verified by `Papers.arxiv_2502_06247.exOne_nonvacuity_witness`):
  - `Papers.arxiv_2502_06247.exOne_erratum_line183_disproof`: on the Example 1 stabilizer `exOneS`, trivial character `1`, and qualified set `exOneJ = {4, 5, 6}`, $\ell = 4 - 3 = 1 \ne 2 = \dim_{\mathbb{C}} Q(S_{(s)}^{(J)}, 1)$.
  - `Papers.arxiv_2502_06247.exOne_erratum_line183_basis_card_ne`: setting $\ell := \dim_{\mathbb{C}} Q(S_{(s)}^{(J)}, 1) = 2$ gives $2^\ell = 4 \ne 2$.
  - `Papers.arxiv_2502_06247.not_forall_ell_eq_finrank_shortened_codespace`: refutes the universal equality $|J^c| - \dim_{\mathbb{F}_p} f(S)_{(s)}^{(J)} = \dim_{\mathbb{C}} Q(S_{(s)}^{(J)}, \chi)$.
- **Repair**: Set $\ell = |\overline{J}| - \dim_{\mathbb{F}_p} f(S)_{(s)}^{(J)}$ so $\dim_{\mathbb{C}} Q(S_{(s)}^{(J)}) = p^\ell$ (`Papers.arxiv_2502_06247.finrank_stabilizerCodespace_shortened`, specialized in `Papers.arxiv_2502_06247.exOne_shortened_codespace_dim_repaired`). All downstream results in `StabilizerEncoding.lean`, `SecretSharing.lean`, `UnitaryAdvanceSharing.lean`, and Examples 1–2 hold under this repair.

### 2. Qubit Ordering in Explicit States of Example 2 (`arXiv.tex:386, 388, 393`, Section 4)

- **Compiled source statements** (`arXiv.tex:360, 386, 388, 393`, `arXiv:2502.06247v1`): At `arXiv.tex:360`, $U_J$ is defined to send $\ket{\vec{u}_1}\ket{0}\ket{\vec{v}_1} \mapsto \ket{\phi_J(\vec{u}_1, \vec{v}_1)}$ (matching Eq. (12)–(13) at `arXiv.tex:282, 286`), whereas the second terms of the displays at `arXiv.tex:386, 388, 393` swap the first two ancilla qubits, writing $\ket{010}$, $\ket{011}$, and $\ket{01}$ instead of $\ket{100}$, $\ket{101}$, and $\ket{10}$.
- **Discrepancy**: Under the explicit matrix `exTwoUnitary` of `arXiv.tex:363-380`, $U_J\ket{010} \ne \ket{\phi_J(1, 0)}$ and $U_J\ket{011} \ne \ket{\phi_J(1, 1)}$, so $(I \otimes U_J)$ applied to the literal displays at `arXiv.tex:386, 388, 393` does not yield $\ket{\Psi_0}$ or $\ket{\Psi_1}$.
- **Lean 4 refutations** (under standard Lean axioms):
  - `Papers.arxiv_2502_06247.exTwo_codeword0_erratum` (`arXiv.tex:386`)
  - `Papers.arxiv_2502_06247.exTwo_codeword1_erratum` (`arXiv.tex:388`)
  - `Papers.arxiv_2502_06247.exTwo_initialState_erratum` (`arXiv.tex:393, 398`)
- **Repair**: Replace $\ket{010}$, $\ket{011}$, and $\ket{01}$ by $\ket{100}$, $\ket{101}$, and $\ket{10}$ so the ancilla matches $\ket{\vec{u}_1}\ket{0}$ as required by `arXiv.tex:282, 360`. Verified in `Papers.arxiv_2502_06247.exTwo_codeword0_repaired`, `Papers.arxiv_2502_06247.exTwo_codeword1_repaired`, `Papers.arxiv_2502_06247.exTwo_initialState_repaired`, `Papers.arxiv_2502_06247.exTwo_eq13_basis`, `Papers.arxiv_2502_06247.exTwo_eq13`, and `Papers.arxiv_2502_06247.exTwo_eq13_channel`.

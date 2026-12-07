# Establishing a Pre-Logical Setting in a Quantum Model of Psychoanalytic Theory (`arXiv:2511.04708v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, Basic Logic reflection equations, spin-$1/2$
Bloch-sphere and Pauli-matrix algebra, and propositions of Battilotti and Lauro Grotto
(`arXiv:2511.04708v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

- **Title**: *Establishing a pre-logical setting in a quantum model of psychoanalytic theory*
- **Authors**: Giulia Battilotti, Rosapia Lauro Grotto
- **Formalized Version**: `arXiv:2511.04708v1` (`giuliarosa.tex`)

---

### 1. Normalization Factor in the Pauli Matrix Commutation Relation (Subsection 5.3, Line 562)

- **Source Location**: `giuliarosa.tex` (`arXiv:2511.04708v1`),
  Section 5 (*Shifting from pre-logic to logic*), Subsection 5.3
  (*More on duality*), line 562.
- **Compiled Statement**:
  > *"As a final remark we would like to consider the three commutation relations, that quantum
  > mechanics summarizes by the unique equality $[\sigma_i, \sigma_j] = \pm \dfrac{i}{2}\sigma_k$,
  > where $i, j, k$ is any permutation of $x, y, z$."*
- **Note**:
  In Section 4 (`giuliarosa.tex`, lines 348–351, 385, 400, 408, 455), $\sigma_X, \sigma_Y, \sigma_Z$
  are characterized as the standard $2 \times 2$ complex Hermitian unitary Pauli matrices with
  eigenvalues $\pm 1$ ($\sigma_Z$ as the linear combination of the up/down basis projectors,
  $\sigma_X$ as the off-diagonal real unitary matrix switching the eigenvectors of $\sigma_Z$, and
  $\sigma_Y$ as the off-diagonal unitary matrix with purely imaginary entries):
  $$\sigma_X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \quad
    \sigma_Y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}, \quad
    \sigma_Z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}.$$
  For these matrices, $\sigma_X \sigma_Y = i \sigma_Z$ and $\sigma_Y \sigma_X = -i \sigma_Z$, so the
  commutator $[\sigma_i, \sigma_j] = \sigma_i \sigma_j - \sigma_j \sigma_i$ carries the factor
  $\pm 2 i$ rather than $\pm \frac{i}{2}$:
  $$[\sigma_i, \sigma_j] = \pm 2 i \sigma_k.$$
  The factor $\pm \frac{i}{2}\sigma_k$ arises when taking the commutator of the normalized
  spin-$1/2$ operators $S_a = \frac{1}{2}\sigma_a$ (with $\hbar = 1$), which satisfy
  $$[S_i, S_j] = \frac{1}{4}[\sigma_i, \sigma_j] = \pm \frac{i}{2}\sigma_k = \pm i S_k.$$
- **Lean Counterexample**:
  In `Papers.arxiv_2511_04708.BlochSpinModel` (under standard Lean axioms):
  - `Papers.arxiv_2511_04708.lie_pauliX_pauliY_ne_half_I_smul_pauliZ`:
    $$[\sigma_X, \sigma_Y] \neq \frac{i}{2}\sigma_Z.$$
  - `Papers.arxiv_2511_04708.lie_pauliX_pauliY_ne_neg_half_I_smul_pauliZ`:
    $$[\sigma_X, \sigma_Y] \neq -\frac{i}{2}\sigma_Z.$$
- **Amended Statements Formalized**:
  In `Papers.arxiv_2511_04708.BlochSpinModel`, both the unitary Pauli commutator identity and the
  normalized spin-$1/2$ commutator identity are proved for all permutations $(i, j, k)$ of
  $(x, y, z)$:
  - `Papers.arxiv_2511_04708.lie_pauliByAxis_eq`:
    for any pairwise distinct axes $i, j, k \in \{x, y, z\}$,
    $\varepsilon_{i j k} \in \{1, -1\}$ and
    $[\sigma_i, \sigma_j] = 2 i \varepsilon_{i j k} \sigma_k = \pm 2 i \sigma_k$.
  - `Papers.arxiv_2511_04708.lie_spinHalfByAxis_eq`:
    for the normalized spin-$1/2$ operators $S_a = \frac{1}{2}\sigma_a$ and any pairwise distinct
    axes $i, j, k \in \{x, y, z\}$,
    $[S_i, S_j] = \varepsilon_{i j k} \frac{i}{2} \sigma_k = \pm \frac{i}{2} \sigma_k$.

## Source & Attribution

- **Title**: *Establishing a pre-logical setting in a quantum model of psycho-analytic theory*
- **Author(s)**: Giulia Battilotti, Rosapia Lauro Grotto
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.04708 (`arXiv:2511.04708v1`); arXiv physics.soc-ph (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, Basic Logic reflection equations, spin-$1/2$ operator decompositions,
and Propositions 1–4 of `arXiv:2511.04708v1` are formalized on canonical shared carriers
(`TauCeti.pauli`, `TauCeti.pauliCoord`, `Matrix.kronecker`, `Matrix.partialTraceRight`,
`Matrix.partialTraceLeft`, `Matrix.IsDensityMatrix`, `Ring.lie`, `Matrix.vecMulVec`, and
`ClosureOperator`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and
zero external megatheorem axioms or unproven conjecture hypotheses:

- **Section 2 (*Coherence conditions*)**:
  - Intensional infinite singletons $(\forall x \in V) A(x) \equiv (\exists x \in V) A(x)$
    (Eq. (1)), both relative to an intensional formula family
    (`IsInfiniteSingletonOn`) and over all predicates (`IsInfiniteSingleton`), contrasted with
    extensional singletons $z \in D \vdash z = u$ (Eq. (2),
    `IsExtensionalSingletonBy`, `IsExtensionalSingleton`).
  - Formal proofs of the displacement principle (`displacement_of_isInfiniteSingletonOn`,
    `displacement_of_isInfiniteSingleton`), identity collapse under arbitrary predicates
    (`eq_of_mem_of_isInfiniteSingleton`), intensional separation on nontrivial and explicitly
    infinite domains with indistinguishable elements
    (`exists_isInfiniteSingletonOn_not_isExtensionalSingletonBy`,
    `exists_infinite_isInfiniteSingletonOn_not_isExtensionalSingletonBy`), and condensation in the
    symmetric mode (`condensation_of_no_exclusion`).
  - Basic Logic reflection definitions of the object-language quantifiers $\forall, \exists$
    (Eqs. (3)–(4)) and the parametric
    omega-quantifiers $\forall_\omega, \exists_\omega$ over closed terms (Eqs. (5)–(6)),
    finite-domain conjunction/disjunction
    specializations, and **Proposition 1**, proved both in predicate semantics
    (`forallDom_iff_forallOmega_forall_iff`) and in the abstract sequent calculus
    (`QuantifierReflectionCalculus.forall_equiv_forallOmega_iff`), together with both positive and
    separating `QuantifierReflectionCalculus` instantiations
    (`exists_quantifierReflectionCalculus_forall_equiv_forallOmega`,
    `exists_quantifierReflectionCalculus_not_forall_equiv_forallOmega`).
- **Section 3 (*Quantum model and modal projector*)**:
  - Irreversibility of the spin measurement sequent
    $(\forall x \in D_d) A(x) \vdash (\forall_\omega t \in D_d) A(t)$ when the pure-state domain is
    not exhausted by closed terms (`forallDom_imp_forallOmega`,
    `exists_forallOmega_and_not_forallDom_of_not_subset`).
  - The Bloch-sphere model (Subsection 3.2) and Figure 1 (`IMG_1054.jpeg`): computational basis
    kets $|\uparrow\rangle, |\downarrow\rangle$, cardinal states
    $\frac{|\uparrow\rangle \pm |\downarrow\rangle}{\sqrt{2}}$ and
    $\frac{|\uparrow\rangle \pm i|\downarrow\rangle}{\sqrt{2}}$ with exact `blochKet` angle
    identities, general Bloch-sphere pure state $|\Psi_s(0)\rangle$ with polar angle $\alpha$ and
    azimuthal angle $\beta$ (`blochKet`, `blochVec`, `vecMulVec_blochKet_eq_blochProjUp`,
    `spinObservable_mulVec_blochKet`), directional spin observables
    $\sigma_d = d_x \sigma_X + d_y \sigma_Y + d_z \sigma_Z$ (`spinObservable` via `TauCeti.pauli`),
    antipodal spectral eigenprojectors $P_{\uparrow_d}, P_{\downarrow_d}$ (`blochProjUp`,
    `blochProjDown`, `spinObservable_mul_blochProjUp_of_unit`,
    `spinObservable_mul_blochProjDown_of_unit`), and the full Bloch-ball ↔ $2 \times 2$
    density-matrix bijection (`isDensityMatrix_blochState_iff`,
    `existsUnique_blochState_of_isDensityMatrix`, `blochState_mul_self_eq_iff`,
    `blochState_eq_convex_comb`).
  - Direction independence of the maximally mixed state
    $\perp = \frac{1}{2} P_{\downarrow_d} + \frac{1}{2} P_{\uparrow_d} = \frac{1}{2} I_2$
    (`half_blochProjDown_add_half_blochProjUp`, `isDensityMatrix_maximallyMixedState`), purity,
    swap invariance, and $\mathrm{SU}(2)$ rotational invariance of the two-qubit singlet state
    $1 = \frac{1}{\sqrt{2}}(|\uparrow\downarrow\rangle - |\downarrow\uparrow\rangle)$
    (`isDensityMatrix_singletDensity`, `singletDensity_mul_singletDensity`,
    `singletDensity_submatrix_swap`, `kronecker_self_mulVec_singletKet`,
    `kronecker_self_conj_singletDensity`), and the involutive position-switching duality $*$
    between $\perp$ and $1$ (`KleinianPosition.dual`).
  - The Basic Logic reflection equation $\square \Gamma \vdash \square A \equiv
    \square \Gamma \vdash A$ (Eq. (7), `IsModalProjector`), its S4
    necessity laws including idempotence $\square \square A = \square A$ (Eq. (8),
    `IsModalProjector.box_box_eq`, `isModalProjector_iff_s4`), and its equivalence
    with Mathlib's `ClosureOperator (OrderDual F)` (`IsModalProjector.toDualClosureOperator`,
    `isModalProjector_of_dualClosureOperator`).
- **Section 4 (*Components of the modality and their interpretations*)**:
  - Infinite and finite interpretations of $\square$ (Eqs. (9)–(11)),
    equivalence of the Heisenberg and Schrödinger pictures (`expectation_conjTranspose_mul_mul`),
    directional operators $\square_d$ (Eq. (12), `boxDir`), and **Proposition 2**
    ($\square_d A = \square \square_d A$), proved concretely (`modalBox_boxDir_eq`) and abstractly
    via uniqueness and minimality of closed directional reflection solutions
    (`IsModalProjector.box_eq_of_directional_reflection`,
    `IsModalProjector.directional_reflection_box_eq_self_iff_least`,
    `IsModalProjector.existsUnique_closed_of_directional_reflection`).
  - Unique real Pauli decomposition $\hat{O} = \alpha I + \beta_x \sigma_X + \beta_y \sigma_Y +
    \beta_z \sigma_Z$ of any $2 \times 2$ complex Hermitian matrix (Eq. (13),
    `pauliCoord_sub_pauliCoeffI`, `eq_pauliComb_of_isHermitian`,
    `existsUnique_pauliComb_of_isHermitian`).
  - Decompositions of $\sigma_Z = P_\uparrow - P_\downarrow$,
    $\sigma_X = Q_{\downarrow\uparrow} + Q_{\uparrow\downarrow}$, and
    $\sigma_Y = i Q_{\downarrow\uparrow} - i Q_{\uparrow\downarrow}$ in terms of basis projectors
    and transition antiprojectors, together with the characterization of the real $xz$-plane of the
    Bloch sphere (`expectation_pauliY_blochKet_eq_zero_iff`).
  - **Proposition 3** (non-contradiction $\square A, \square_n A \vdash \perp$) proved via
    infinite-singleton identity collapse (`modal_nonContradiction_of_isInfiniteSingleton`) and via
    quantum projector and general Pauli eigenvector incompatibility
    (`quantum_nonContradiction_projUp_projDown`, `quantum_nonContradiction_blochProj_of_unit`,
    `quantum_nonContradiction_pauliZ_pauliX`, `quantum_nonContradiction_pauliByAxis`),
    probability-simplex spin outcome distributions $D_t$ (cardinality 1 or 2) and orthogonal swaps
    $D_t^\perp$ (`SpinStats.IsProbDist`, `SpinStats.outcomeDomain_finite_card`, `SpinStats.perp`,
    `bornStats_isProbDist_of_unit`, `bornStats_blochKet`, `bornStats_pauliX_mulVec`), neurotic
    negation $\neg \square A \equiv \square_n A$ (Eq. (14)), and intuitionistic
    double-negation finitization (`doubleNeg_box_eq_finitePart`, `box_imp_doubleNeg_box`,
    `exists_doubleNeg_box_and_not_box`, `exists_doubleNeg_box_and_not_box_spinStats`).
  - The irreal rejection witness $e$ and para-infinite impossibility operator $\cancel{\square}$
    over the failure domain $N$ (Eq. (15), `boxImpossible`, `defimp_iff`).
- **Section 5 (*Shifting from pre-logic to logic*)**:
  - Duality equations for existential quantification and the possibility operator $\Diamond$
    (Subsection 5.1, Eqs. (16)–(19), `IsModalPossibility`,
    `isModalPossibility_iff_isModalProjector_toDual`, `IsModalPossibility.toClosureOperator`,
    `isModalPossibility_iff_closure`, `modalDia`, `isModalPossibility_modalDia`,
    `modalDia_iff_not_modalBox_not`, `existsDom_imp_dia_iff_not_mem_or`,
    `existsDom_imp_dia_iff_mem_and`), and the equivalence between $\square \neq \Diamond$ and $T$
    not being an infinite singleton
    (`exists_forallDom_not_iff_existsDom_iff_not_isInfiniteSingleton`).
  - Integration from missing items on a null domain $N_t = \emptyset$ through existential
    dualization and symmetric-mode universalization on an intensional infinite singleton $D_t$ to
    the finite conjunction $\Gamma \vdash A(\beta_1) \wedge \dots \wedge A(\beta_n)$
    (`integration_to_finite_conjunction`, `exists_integration_to_finite_conjunction_nontrivial`).
  - **Proposition 4** (excluded middle $1 \vdash \neg \Diamond A, \Diamond A$ /
    $1 \vdash \cancel{\square} A, \Diamond A$) in dual modal logic
    (`isModalPossibility_dual_of_isModalProjector`, `modal_excludedMiddle_dual`,
    `excludedMiddle_boxImpossible_not_or_existsDom`,
    `excludedMiddle_of_isInfiniteSingleton_failure`) and in the two-qubit singlet partial-trace
    model (`partialTraceRight_singletDensity`, `partialTraceLeft_singletDensity`,
    `singlet_excludedMiddle_quantum_interpretation`), together with the Pauli and spin-$1/2$
    Lie commutation relations (`lie_pauliByAxis_eq`, `lie_spinHalfByAxis_eq`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2511.04708v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 Coherence by infinite singletons (Eqs. (1)–(2)) | `Papers.arxiv_2511_04708.InfiniteSingletons` | `IsInfiniteSingletonOn`, `IsInfiniteSingleton`, `IsExtensionalSingletonBy`, `displacement_of_isInfiniteSingleton`, `eq_of_mem_of_isInfiniteSingleton`, `exists_isInfiniteSingletonOn_not_isExtensionalSingletonBy`, `exists_infinite_isInfiniteSingletonOn_not_isExtensionalSingletonBy`, `condensation_of_no_exclusion` |
| §2.2 Looking for the right amount of coherence (Eqs. (3)–(6); Proposition 1) | `Papers.arxiv_2511_04708.InfiniteSingletons` | `forallDom`, `existsDom`, `forallOmega`, `existsOmega`, `defforall_iff`, `defexists_iff`, `defforallomega_iff`, `defexistsomega_iff`, `forallDom_iff_forallOmega_forall_iff`, `QuantifierReflectionCalculus`, `QuantifierReflectionCalculus.forall_equiv_forallOmega_iff`, `exists_quantifierReflectionCalculus_not_forall_equiv_forallOmega` |
| §3.1–3.2 Infinite singletons, quantum spins, and the Bloch sphere (Subsection 3.2, Figure 1) | `Papers.arxiv_2511_04708.BlochSpinModel` | `ketUp`, `ketDown`, `ketPlusX`, `ketMinusX`, `ketPlusY`, `ketMinusY`, `blochKet`, `blochVec`, `spinObservable`, `blochProjUp`, `blochProjDown`, `isDensityMatrix_blochState_iff`, `existsUnique_blochState_of_isDensityMatrix`, `maximallyMixedState`, `half_blochProjDown_add_half_blochProjUp`, `singletKet`, `singletDensity`, `kronecker_self_mulVec_singletKet`, `KleinianPosition` |
| §3.3 Introducing the modal projector (Eqs. (7)–(8)) | `Papers.arxiv_2511_04708.ModalProjector` | `IsModalProjector`, `IsModalProjector.toDualClosureOperator`, `IsModalProjector.box_le`, `IsModalProjector.le_box_box`, `IsModalProjector.box_box_eq`, `isModalProjector_iff_s4`, `modalBox`, `isModalProjector_modalBox` |
| §4 Components of the modality (Eqs. (9)–(13); Proposition 2) | `Papers.arxiv_2511_04708.ModalProjector`, `Papers.arxiv_2511_04708.BlochSpinModel` | `boxTotalInf`, `defmodinf_iff`, `defmodfinh_iff`, `expectation_conjTranspose_mul_mul`, `boxDir`, `defmodfin_iff`, `modalBox_boxDir_eq`, `IsModalProjector.directional_reflection_box_eq_self_iff_least`, `IsModalProjector.existsUnique_closed_of_directional_reflection`, `pauliComb`, `eq_pauliComb_of_isHermitian`, `existsUnique_pauliComb_of_isHermitian` |
| §4.1–4.3 Infinite, positive, negative, and irreal cases (Subsection 4.2, Eqs. (14)–(15); Proposition 3) | `Papers.arxiv_2511_04708.ModalProjector`, `Papers.arxiv_2511_04708.BlochSpinModel` | `pauliZ_eq_projUp_sub_projDown`, `pauliX_eq_antiProjDownUp_add_antiProjUpDown`, `pauliY_eq_I_smul_antiProjDownUp_sub_I_smul_antiProjUpDown`, `modal_nonContradiction_of_isInfiniteSingleton`, `quantum_nonContradiction_pauliByAxis`, `SpinStats.IsProbDist`, `SpinStats.outcomeDomain_finite_card`, `SpinStats.perp`, `bornStats_pauliX_mulVec`, `doubleNeg_box_eq_finitePart`, `boxImpossible`, `defimp_iff` |
| §5.1–5.3 Duality, integration, excluded middle, and Pauli commutators (Subsection 5.1, Eqs. (16)–(19); Proposition 4) | `Papers.arxiv_2511_04708.ModalProjector`, `Papers.arxiv_2511_04708.BlochSpinModel` | `IsModalPossibility`, `IsModalPossibility.toClosureOperator`, `modalDia`, `isModalPossibility_dual_of_isModalProjector`, `exists_forallDom_not_iff_existsDom_iff_not_isInfiniteSingleton`, `integration_to_finite_conjunction`, `modal_excludedMiddle_dual`, `excludedMiddle_boxImpossible_not_or_existsDom`, `partialTraceRight_singletDensity`, `singlet_excludedMiddle_quantum_interpretation`, `lie_pauliByAxis_eq`, `lie_spinHalfByAxis_eq` |

# Formalization of `arXiv:2512.18642v1`: Hidden Quantum Markov Model Framework for Entanglement and Topological Order in the AKLT Chain

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During formalization of `HQMM_associated_with_AKLT.tex`
(`arXiv:2512.18642v1`), four mathematical statement discrepancies were identified in the compiled
preprint. Each discrepancy below is accompanied by a machine-checked counterexample theorem in Lean 4
under all standing assumptions of the paper, together with the amended formulation used in the
formalization.

### 1. Emission Transition Expectation and Its Stinespring Isometry (Eq. (14), line 488; line 520)

- **Source text**: Lemma 3.3 defines $W: \mathcal{H}_{1/2} \to \mathcal{H}_{1/2} \otimes
  \mathcal{H}_1$ by $W\xi = \sum_{k \in \{+,0,-\}} A_k \xi \otimes \lvert k \rangle$
  (Eq. (11), `obsIsometry`) and states in Eq. (14) (line 488) that
  $$\mathcal{E}_{O,H}(X \otimes Y) = W^\dagger (X \otimes Y) W =
  \sum_{k,k'} \langle k' \rvert Y \lvert k \rangle A_k X A_{k'}^\dagger,$$
  while line 520 of the proof computes $W Z W^\dagger = \sum_{k,k'} A_k Z A_{k'}^\dagger \otimes
  \lvert k \rangle\langle k' \rvert$ (Eq. (15)).
- **Note**: For $W\xi = \sum_k A_k \xi \otimes \lvert k \rangle$, direct matrix evaluation
  gives $W^\dagger (X \otimes Y) W = \sum_{k,k'} \langle k \rvert Y \lvert k' \rangle A_k^\dagger
  X A_{k'}$ and $W Z W^\dagger = \sum_{k,k'} A_k Z A_{k'}^\dagger \otimes \lvert k \rangle\langle
  k' \rvert$, whereas the dual channel Eq. (15) ($\sum_{k,k'} A_k^\dagger Z A_{k'}
  \otimes \lvert k \rangle\langle k' \rvert$) and downstream Theorem 3.4 / Corollary 3.5 /
  Theorem 5.1 require the map $(X \otimes Y) \mapsto \sum_{k,k'} \langle k \rvert Y \lvert k'
  \rangle A_k X A_{k'}^\dagger$ (`akltEmissionExpectation`).
- **Counterexamples (`TransitionChannels.lean`)**:
  - `exists_obsIsometry_ne_eq_EOH_rhs`: for $X = I_2$ and $Y = E_{01}$, the $(1,0)$ entry of
    $W^\dagger (X \otimes Y) W$ is $\sqrt{2}/3$, whereas the literal right-hand side of Eq. (14)
    gives $-\sqrt{2}/3$.
  - `exists_obsIsometry_ne_akltEmissionExpectation` and
    `exists_akltEmissionExpectation_ne_eq_EOH_rhs`: at $X = I_2, Y = E_{01}$,
    `stinespringMap obsIsometry (X ⊗ₖ Y)`, `akltEmissionExpectation (X ⊗ₖ Y)`, and the literal
    swapped-index expression of Eq. (14) are pairwise distinct.
  - `exists_obsIsometry_dual_ne_eq_EOH_dual`: at $Z = E_{00}$, $W Z W^\dagger$ differs from the
    dual formula $\sum_{k,k'} A_k^\dagger Z A_{k'} \otimes \lvert k \rangle\langle k' \rvert$ in
    the $((1,0),(1,0))$ entry.
- **Formalization**: Formalize $\mathcal{E}_{O,H}$ as `stinespringMap emissionIsometry` using the
  adjoint-Kraus isometry $\widetilde{W}\xi = \sum_k A_k^\dagger \xi \otimes \lvert k \rangle$
  (`emissionIsometry`). This yields exact consistency across
  `akltEmissionExpectation_kronecker`, `adjointMap_akltEmissionExpectation`, and
  `akltEmissionDual_eq`.

### 2. Row- vs. Column-Index Convention in AKLT Covariance (Eq. (7), lines 274 and 775)

- **Source text**: Lines 274 and 775 state the covariance relation
  $$\sum_{k'} \rho(g)_{k k'} A_{k'} = \pi(g) A_k \pi(g)^\dagger$$
  with $\rho(g)_{kk'} = \langle k \rvert \rho(g) \lvert k' \rangle$, whereas line 814 in the proof
  of Theorem 5.1 invokes the transposed index sum $\sum_m \rho(g)_{m k} A_m = \pi(g) A_k
  \pi(g)^\dagger$.
- **Note**: For the physical spin-$1$ representation $\rho: \mathrm{SU}(2) \to
  \mathrm{U}(3)$ (`spin1RepOfSO3.comp TauCeti.SU2.toSO3`) satisfying line 814, the row-sum
  formula of Eq. (7) fails whenever $\rho(g)$ is not symmetric.
- **Counterexample (`SymmetryProtection.lean`)**:
  - `exists_eq_Cov_row_counterexample`: for the $\mathrm{SU}(2)$ $y$-rotation by $\pi/2$ and
    $k = 0$, the $(0,0)$ entry of $\sum_{k'} \rho(g)_{0 k'} A_{k'}$ is $-1/\sqrt{6}$, while
    $(\pi(g) A_0 \pi(g)^\dagger)_{00} = +1/\sqrt{6}$.
- **Formalization**: State covariance using the column sum $\sum_m \rho(g)_{m k} A_m =
  \pi(g) A_k \pi(g)^\dagger$ (`unitary_akltMatrix_covariant`, `su2_akltMatrix_covariant`,
  `d2_akltMatrix_covariant`), matching line 814 of the proof of Theorem 5.1.

### 3. Swapped Matrix Elements in Eq. (20) (line 771)

- **Source text**: Line 771 repeats Eq. (14) as
  $$\mathcal{E}_{O,H}(Z \otimes Y) = \sum_{k,k'} \langle k' \rvert Y \lvert k \rangle A_k Z
  A_{k'}^\dagger.$$
- **Note**: Because the physical indices $(k, k')$ are transposed relative to `akltMatrix`,
  the resulting literal operator (`akltEmissionLiteralText`) is not $G$-equivariant in the sense
  of Theorem 5.1.
- **Counterexample (`SymmetryProtection.lean`)**:
  - `exists_eq_EOH2_equivariance_counterexample`: for $g = \mathrm{diag}(e^{i\pi/4},
    e^{-i\pi/4}) \in \mathrm{SU}(2)$, $Z = I_2$, and $Y = E_{01}$, the $(1,0)$ entries of
    $\mathcal{E}_{\mathrm{lit}}(\pi(g) Z \pi(g)^\dagger \otimes \rho(g) Y \rho(g)^\dagger)$ and
    $\pi(g) \mathcal{E}_{\mathrm{lit}}(Z \otimes Y) \pi(g)^\dagger$ are $-i\sqrt{2}/3$ and
    $+i\sqrt{2}/3$, respectively.
- **Formalization**: Using `akltEmissionExpectation` ($\sum_{k,k'} \langle k \rvert Y \lvert k' \rangle
  A_k Z A_{k'}^\dagger$) yields exact equivariance (`akltEmissionExpectation_equivariant` and its
  $\mathrm{SU}(2)$, $\mathrm{SO}(3)$, and $D_2$ specializations).

### 4. Non-Equivariance of the Forward Transition Map $E_{X,Y}$ (Section 5, line 783)

- **Source text**: Line 783 states that the composite forward transition map
  $E_{X,Y}(Z) = \mathcal{E}_H(\mathcal{E}_{O,H}(X \otimes Y) \otimes Z)$ satisfies
  $$E_{\rho(g)X\rho(g)^\dagger, \rho(g)Y\rho(g)^\dagger}(\pi(g)Z\pi(g)^\dagger) =
  \pi(g)E_{X,Y}(Z)\pi(g)^\dagger.$$
- **Note**: In addition to writing $\rho(g)$ rather than $\pi(g)$ on $X \in
  \mathcal{B}(\mathcal{H}_{1/2})$, even replacing the first argument by $\pi(g) X \pi(g)^\dagger$
  does not yield equivariance: the virtual encoding isometry $V = \lvert \Psi^- \rangle\langle
  \uparrow \rvert + \lvert \Psi^+ \rangle\langle \downarrow \rvert$ projects onto the
  two-dimensional subspace $\mathrm{span}\{\lvert \Psi^- \rangle, \lvert \Psi^+ \rangle\}$, which
  does not intertwine $\pi(g) \otimes \pi(g)$ with $\pi(g)$ for non-trivial rotations about the
  $z$-axis (which fix $\lvert \Psi^\pm \rangle$ differently from $\sigma^z$ or mix singlet and
  triplet sectors).
- **Counterexample (`SymmetryProtection.lean`)**:
  - `exists_forwardMap_equivariance_counterexample`: for the $\pi$-rotation $g_z \in D_2$
    ($\pi(g_z) = \sigma^z$) with $X = \sigma^z$, $Y = I_3$, and $Z = I_2$,
    $(E_{\pi(g_z)X\pi(g_z)^\dagger, \rho(g_z)Y\rho(g_z)^\dagger}(\pi(g_z)Z\pi(g_z)^\dagger)) =
    -\frac{1}{3}\sigma^x \neq +\frac{1}{3}\sigma^x = \pi(g_z) E_{X,Y}(Z) \pi(g_z)^\dagger$.
- **Scope note**: Theorem 5.1 itself only claims equivariance for
  $\mathcal{E}_{O,H}$ (Eq. (21)) and its dual $\mathcal{E}_{O,H}^*$ (line 840), both of which hold
  as proved in `SymmetryProtection.lean`.

## Source & Attribution

- **Title**: *A Hidden Quantum Markov model framework for Entanglement and Topological Order in the AKLT Chain*
- **Author(s)**: Abdessatar Souissi, Amenallah Andolsi
- **Copyright**: Copyright © 2025 Abdessatar Souissi, Amenallah Andolsi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18642 (`arXiv:2512.18642v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic constructions, lemmas, propositions, theorems,
corollaries, and mathematical remarks in the compiled LaTeX source
`HQMM_associated_with_AKLT.tex` (`arXiv:2512.18642v1`), proved
strictly inside `namespace Papers.arxiv_2512_18642` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero unproved
conjecture hypotheses.

Four mathematical formula/statement discrepancies identified in the source preprint are documented
with machine-checked counterexample witnesses and repairs in
`## Formalization Notes`. In addition, two minor typographical/normalization details are handled as
follows:

- In Corollary 3.5, Eq. (18) prints a stray prime on $A_{k'_\ell}^\dagger$ inside
  the single sum $\sum_{k_1,\dots,k_n}$; we formalize the diagonal functional (`k' = k`) matching
  the proof (`akltHQMM_hiddenMarginal_piKronecker_eq_sum`,
  `akltHQMM_hiddenMarginal_piKronecker_eq_markov`).
- In Remark 4.2, the decoding transition expectation $\mathcal{E}_H$ (`akltHiddenExpectation`) is
  unital rather than trace-preserving on the four-dimensional algebra
  ($\mathrm{Tr}(\mathcal{E}_H(I_4)) = 2$); we prove both exact trace and entropy preservation on
  operators supported in the Bell subspace (`trace_and_vonNeumannEntropyBits_akltHiddenExpectation_of_supported`)
  and the reduced-entropy property of the normalized Choi state $2 J(\mathcal{E}_H)$
  (`choiState_akltHiddenExpectation_normalized`).

## Module Map

- [`Papers/arxiv_2512_18642.lean`](Papers/arxiv_2512_18642/): root import module exporting the
  complete formalization.
- [`Defs.lean`](Papers/arxiv_2512_18642/Defs.lean): transition expectations (`IsTransitionExpectation`), quantum states
  (`IsQuantumState`), general finite-chain HQMM generative triplets (`HiddenQuantumMarkovChain`),
  spin-$1/2$ and spin-$1$ operators, AKLT MPS matrices (`akltMatrix`), periodic MPS vector
  (`akltPeriodicVector`), Clebsch–Gordan triplet projector (`tripletProj`), AKLT transfer channel
  (`akltChannel`), and virtual/emission Stinespring isometries (`virtualIsometry`, `obsIsometry`,
  `emissionIsometry`).
- [`TransitionChannels.lean`](Papers/arxiv_2512_18642/TransitionChannels.lean): Stinespring complete positivity, unitality,
  and Hilbert–Schmidt duality; spin-$1$ $\mathfrak{su}(2)$ commutation and Casimir identities;
  Clebsch–Gordan spin-$2$ bond projector and exact AKLT Hamiltonian eigenvector equation
  (`akltHamiltonian_mulVec_akltPeriodicVector`); bi-stochasticity, Pauli spectrum, and geometric
  decay of `akltChannel` (`akltChannel_iterate`); Lemma 3.1, Remark 3.2, Lemma 3.3, the AKLT HQMM
  triplet `akltHQMM`, stationary trace state `akltTraceState`, and counterexamples for the Eq. (14) /
  line-520 emission discrepancies.
- [`MarkovDecomposition.lean`](Papers/arxiv_2512_18642/MarkovDecomposition.lean): complete positivity and unitality of the
  $n$-step HQMM chain map (`isTransitionExpectation_chainMap`), joint and marginal quantum states,
  product-observable recursion (`jointState_piKronecker`), Theorem 3.4 (`akltHQMM_jointState_piKronecker`),
  Corollary 3.5 hidden quantum Markov chain (`akltHQMM_hiddenMarginal_piKronecker_eq_markov`) and
  observable marginal (`akltHQMM_observableMarginal_piKronecker`), plus concrete two-site and
  three-site hidden-memory witnesses (`exists_nonfactorizing_observableMarginal`,
  `observableMarginal_three_site_memory`).
- [`EntanglementDynamics.lean`](Papers/arxiv_2512_18642/EntanglementDynamics.lean): Choi–Jamiołkowski state (`choiState`),
  base-$2$ von Neumann entropy (`vonNeumannEntropyBits`), two-dimensional Bell subspace
  (`bellSubspace`, `finrank_bellSubspace`), Theorem 4.1 (`choiState_akltEncodingChannel`,
  `vonNeumannEntropyBits_choiReducedRef`, `vonNeumannEntropyBits_choiReducedOut`, `thm_entropy`)
  proving $S(\rho_R) = S(\rho_B) = 1$ ebit saturation, and Remark 4.2 (`vonNeumannEntropyBits_akltEncodingChannel`,
  `coherentInfo_choiState_akltEncodingChannel`).
- [`SymmetryProtection.lean`](Papers/arxiv_2512_18642/SymmetryProtection.lean): unitary spherical basis change
  (`sphericalBasisChange`), physical spin-$1$ representation `spin1RepOfSO3`, exact $\mathrm{U}(2)$
  and $\mathrm{SO}(3)$ AKLT MPS covariance (`unitary_akltMatrix_covariant`, `su2_akltMatrix_covariant`),
  projective spin-$1/2$ $\mathrm{SO}(3)$ representation (`so3ProjectiveRep`) with non-trivial class
  in `TauCeti.schurMultiplier ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)`, Theorem 5.1 and dual
  channel equivariance (`akltEmissionExpectation_equivariant`, `akltEmissionDual_equivariant`),
  dihedral $D_2$ projective representation (`d2VirtualRep`) with SPT index $\theta = -1$
  (`d2VirtualMat_sptIndex`) and non-trivial class in `TauCeti.schurMultiplier ℂ D2`, and
  counterexamples for Eq. (7), Eq. (20), and line-783 forward-map equivariance.

## Source Correspondence

| Source Reference (`HQMM_associated_with_AKLT.tex`, `arXiv:2512.18642v1`) | Lean 4 Declaration(s) |
|:--- |:--- |
| §2.1 (Eqs. (1)–(2)) | `IsTransitionExpectation`, `IsQuantumState`, `HiddenQuantumMarkovChain`, `isTransitionExpectation_chainMap`, `isQuantumState_jointState`, `jointState_piKronecker` |
| §2.2 (Eqs. (3)–(5), Figure 1) | `akltMatrix`, `akltPeriodicVector`, `spin1X_comm_spin1Y`, `spin1_casimir`, `tripletProj_conjTranspose_mul`, `akltHamiltonian_mulVec_akltPeriodicVector` |
| §2.2 (Eq. (6)) | `akltChannel`, `isQuantumChannel_akltChannel`, `isUnitalMap_akltChannel`, `akltChannel_eq`, `akltChannel_iterate` |
| §2.2 (Eq. (7), $D_2$ SPT index $\theta = -1$) | `spin1RepOfSO3`, `unitary_akltMatrix_covariant`, `so3ProjectiveRep_cohomologyClass_ne_zero`, `d2VirtualMat_sptIndex`, `d2VirtualRep_cohomologyClass_ne_zero` |
| §3 Lemma 3.1 (Eqs. (10), (12)–(13)) & Remark 3.2 | `virtualIsometry`, `akltHiddenExpectation`, `akltEncodingChannel`, `isTransitionExpectation_akltHiddenExpectation`, `adjointMap_akltHiddenExpectation`, `akltHiddenExpectation_comp_akltEncodingChannel` |
| §3 Lemma 3.3 (Eqs. (11), (14)–(15)) | `emissionIsometry`, `akltEmissionExpectation`, `akltEmissionDual`, `isTransitionExpectation_akltEmissionExpectation`, `akltEmissionExpectation_kronecker`, `adjointMap_akltEmissionExpectation`, `akltEmissionDual_eq` |
| §3 Theorem 3.4 (Eqs. (16)–(17)) | `akltCoeffMatrix`, `akltCoeffFunctional`, `akltHQMM_chainMap_piKronecker`, `akltHQMM_jointState_piKronecker` |
| §3 Corollary 3.5 (Eqs. (18)–(19)) | `akltHiddenForward`, `akltHQMM_hiddenMarginal_piKronecker_eq_sum`, `akltHQMM_hiddenMarginal_piKronecker_eq_markov`, `akltHQMM_observableMarginal_piKronecker`, `exists_nonfactorizing_observableMarginal`, `observableMarginal_three_site_memory` |
| §4 Theorem 4.1 & Remark 4.2 | `choiState`, `vonNeumannEntropyBits`, `bellSubspace`, `finrank_bellSubspace`, `choiState_akltEncodingChannel`, `vonNeumannEntropyBits_choiReducedRef`, `vonNeumannEntropyBits_choiReducedOut`, `thm_entropy`, `vonNeumannEntropyBits_akltEncodingChannel`, `coherentInfo_choiState_akltEncodingChannel` |
| §5 Theorem 5.1 (Eq. (21), dual) | `akltEmissionExpectation_equivariant`, `akltEmissionDual_equivariant`, `su2_akltEmissionExpectation_equivariant`, `so3_akltEmissionExpectation_equivariant`, `d2_akltEmissionExpectation_equivariant` |

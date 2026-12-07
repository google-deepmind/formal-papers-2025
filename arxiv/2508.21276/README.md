# Finite Entropy Sums in Quantum Field Theory (`arXiv:2508.21276v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Van Raamsdonk, *Finite entropy sums in quantum field theory* (`arXiv:2508.21276v1`), inside `namespace Papers.arxiv_2508_21276` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Mark Van Raamsdonk, *Finite entropy sums in quantum field theory*, `arXiv:2508.21276v1`
(`https://arxiv.org/abs/2508.21276`).

Below are three minor statement discrepancies observed in the compiled LaTeX source
(`main.tex`), together with the corresponding Lean 4 counterexamples
and amended theorems in `namespace Papers.arxiv_2508_21276` proved under standard Lean axioms.

### 1. Sign in the Second Equality of Lemma 3.4 (`\label{lem:Eaction}`, `main.tex:334`)

- **Compiled statement**: With $\hat{\chi}_e \equiv \frac{1}{2}(\chi_e - \chi_\emptyset)$
  (`main.tex:327`), Lemma 3.4 (`main.tex:334`) writes
  $$(\mathcal{E} T)_e = 2^{n-1}(\hat{T}(\emptyset) - \hat{T}(e)) = (\hat{\chi}_e, T).$$
- **Note**: By Proposition 3.2 (`(\chi_\sigma, T) = 2^n \hat{T}(\sigma)`),
  $$(\hat{\chi}_e, T) = \frac{1}{2}\bigl((\chi_e, T) - (\chi_\emptyset, T)\bigr)
  = 2^{n-1}(\hat{T}(e) - \hat{T}(\emptyset)) = -(\mathcal{E} T)_e.$$
  For instance, on $G = K_2$ (`(⊤ : SimpleGraph (Fin 2))` = `SimpleGraph.completeGraph (Fin 2)`) with $e = \{0, 1\}$ and
  $T = [\{0\}]$, $(\mathcal{E} T)_e = 1$ whereas $(\hat{\chi}_e, T) = -1$. Because Theorem 3.3 uses only vanishing $(\hat{\chi}_e, T) = 0 \iff (\mathcal{E} T)_e = 0$
  and linear span, all basis and dimension statements in Theorem 3.3 are unaffected.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2508_21276.exists_cutLinearMap_ne_inner_edgeFourierDiff`
  - Amended identity: `Papers.arxiv_2508_21276.cutLinearMap_apply_eq_neg_inner_edgeFourierDiff`
    (alongside `Papers.arxiv_2508_21276.cutLinearMap_apply_eq_fourierCoeff`)

### 2. Two-Vertex Case in Proposition 3.12 (`main.tex:522–527`)

- **Compiled statement**: Proposition 3.12 (`main.tex:522–524`) states that for any vertex ordering,
  the family consisting of (1) $T_0$, (2) $T_{\{i\}}$ for all vertices $i \in V$, (3)
  $T_{\{i\}, \{j\}}$ for all non-edges $\{i, j\}$, and (4)
  $T_{\sigma_1, \sigma_2, \sigma \setminus (\sigma_1 \cup \sigma_2)}$ for $|\sigma| \ge 3$ forms a
  basis of $\mathcal{T}_G$.
- **Note**: When $|V| = 2$ (say $V = \{0, 1\}$), $\{1\} = \{0\}^c$, so
  $T_{\{1\}} = [\{1\}] - [\{0\}] = -T_{\{0\}}$. Consequently, the $2^2 - |E|$ vectors in the family
  are linearly dependent and span a proper subspace of $\mathcal{T}_G$ (omitting e.g.
  $T_\emptyset = [\emptyset] - [V]$). In the proof (`main.tex:526–527`), orthogonality to all
  singleton vectors $T_{\{i\}}$ gives $2\tilde{T}(\{i\}) + \sum_{j \sim i} \tilde{T}(\{i, j\}) = C$
  for $C = \sum_k \tilde{T}(\{k\}) + \sum_{e \in E} \tilde{T}(e)$, and summing over $i \in V$ yields
  $(|V| - 2) C = 0$, which forces $C = 0$ if and only if $|V| \ne 2$ (whereas Lemma 3.9 also had
  orthogonality to $T_\emptyset$, which directly gives $C = 0$ for all $|V|$).
- **Lean declarations**:
  - Counterexamples at $|V| = 2$:
    `Papers.arxiv_2508_21276.orderedInfoVec_singleton_one_eq_neg_zero`,
    `Papers.arxiv_2508_21276.not_linearIndependent_orderedInfoVec_fin2`,
    `Papers.arxiv_2508_21276.span_orderedInfoVec_ne_top_fin2`
  - Repaired basis and necessary-and-sufficient condition (`Fintype.card V ≠ 2`):
    `Papers.arxiv_2508_21276.orderedInfoBasis`,
    `Papers.arxiv_2508_21276.linearIndependent_orderedInfoVec_iff`

### 3. Parity Typo in Condition `ii)` of Proposition 4.6 (`\label{prop:adjacent}`, `main.tex:639`)

- **Compiled statement**: Proposition 4.6 (`main.tex:634–641`) characterizes when a collection
  $\{\sigma_i\}$ of $m$ mutually disjoint subsets is $I_E$-adjacent as a disjunction of two clauses,
  where clause `i)` (`main.tex:637`) begins `"$m$ is even"` and clause `ii)` (`main.tex:639`) also
  reads `"$m$ is even and there exists $I \in \mathcal{I}_H$ intersecting each of $\{\sigma_i\}$ and
  another region $\tau$ disjoint from each $\sigma_i$."`
- **Note**: Clause `ii)` is a typographical repetition of `"$m$ is even"` where `"$m$ is odd"` is
  intended, as carried out explicitly in the proof (`main.tex:642–645`: *"For odd $m$, ... This $I$
  intersects all $\sigma_i$ in the even case and all $\sigma_i$ plus $\tau$ in the odd case"*). For
  $m = 3$ on four vertices $\{0, 1, 2, 3\}$ with a single 4-way intersection $I = \{0, 1, 2, 3\}$,
  the disjoint singletons $\{0\}, \{1\}, \{2\}$ are $I_E$-adjacent via $\alpha = I \in I_E$ even
  though $m = 3$ is odd.
- **Lean declarations**:
  - Counterexample at $m = 3$:
    `Papers.arxiv_2508_21276.exists_odd_family_evenIntersectionAdjacent`
  - Repaired characterization:
    `Papers.arxiv_2508_21276.isEvenIntersectionAdjacent_iff_even_or_odd`

## Source & Attribution

- **Title**: *Finite entropy sums in quantum field theory*
- **Author(s)**: Mark Van Raamsdonk
- **Copyright**: Copyright © 2025 Mark Van Raamsdonk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21276 (`arXiv:2508.21276v1`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Canonical Carriers

Given a partition of a Cauchy surface into $n = |V|$ elementary spatial regions indexed by a finite vertex type `V`, formal linear combinations of region entanglement entropies form the $2^n$-dimensional real inner product space $\mathcal{T}_{\mathbb{R}}$, formalized on `EuclideanSpace ℝ (Finset V)`. Codimension-one shared boundaries between regions define an adjacency graph `G : SimpleGraph V`, while higher-codimension corner loci define an intersection hypergraph `H : Hypergraph V` (linked to `SimpleGraph.toUniformHypergraph` on `TauCeti.UniformHypergraph`). In Section 5, the $n$-qubit spin system associated with $G$ is formalized on the complex Hilbert space `EuclideanSpace ℂ (Finset V)` with continuous linear operators `EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V)`. Subset Möbius inversion uses `IncidenceAlgebra.mu` from `PaperLib.Combinatorics.Enumerative.IncidenceAlgebra`.

## Module Map

- `Papers/arxiv_2508_21276.lean`: Top-level umbrella importing all twelve submodules.
- `Papers/arxiv_2508_21276/GraphCuts.lean` (Section 2): Indicator orthonormal basis `{[σ]}`, graph cut map `cutMap`, edge indicator vectors `edgeIndicator`, safe entropy subspace `safeSubspace` ($\mathcal{T}_G$) defined by cut-sum cancellation, characteristic edge vectors `charVec`, and cut linear map `cutLinearMap` ($\mathcal{E}$) with `safeSubspace G = LinearMap.ker (cutLinearMap G)`.
- `Papers/arxiv_2508_21276/BooleanTransforms.lean` (Sections 3.1 & 3.2): Boolean Fourier basis `fourierBasis` ($\chi_\sigma$), Fourier transform `fourierCoeff` ($\hat{T}(\sigma)$), subset Möbius basis `moebiusBasis` ($\mu_\sigma$), and Möbius transform `moebiusCoeff` ($\tilde{T}(\sigma)$).
- `Papers/arxiv_2508_21276/GraphFourierBasis.lean` (Section 3.1): Fourier-coefficient formula for $\mathcal{E} T$, orthogonal Fourier basis `safeFourierBasis` and dimension $2^{|V|} - |E|$ of $\mathcal{T}_G$, edge-difference basis `orthogonalFourierBasis` of $\mathcal{T}_G^\perp$, and worked three-vertex path example `path3Graph`.
- `Papers/arxiv_2508_21276/InformationGenerators.lean` (Sections 1, 3.2 & 6): Empty-set vector `emptyInfoVec` ($T_0$), complement differences `complDiffVec` ($T_\sigma$), mutual informations `mutualInfoVec` ($T_{\sigma,\tau}$), tripartite informations `tripartiteInfoVec` ($T_{\sigma,\tau,\upsilon}$), identity $T_{\sigma,\tau,\upsilon} = T_{\sigma,\tau} + T_{\sigma,\upsilon} - T_{\sigma,\tau\cup\upsilon}$, and kernel inclusion $\mathcal{T}_G^* \le \ker \mathcal{E}$.
- `Papers/arxiv_2508_21276/InformationBasis.lean` (Section 3.2): Subset Möbius orthogonal-complement inclusion $(\mathcal{T}_G^*)^\perp \le (\ker \mathcal{E})^\perp$ (`orthogonal_infoSubspace_le_orthogonal_ker_cutLinearMap`) and spanning theorem $\mathcal{T}_G^* = \mathcal{T}_G$ (`infoSubspace_eq_safeSubspace`).
- `Papers/arxiv_2508_21276/OrderedInformationBasis.lean` (Section 3.2): Ordered information basis `orderedInfoBasis` of $\mathcal{T}_G$ for `Fintype.card V ≠ 2`, together with the $|V| = 2$ counterexample and necessary-and-sufficient condition `linearIndependent_orderedInfoVec_iff`.
- `Papers/arxiv_2508_21276/HypergraphIntersections.lean` (Sections 4 & 4.1): Hypergraph intersection set `hypergraphIntersections` ($\mathcal{I}_H$), bipartitions `IsBipartition`, bipartition indicators `bipartitionIndicator` ($g_{a,b}$), hypergraph safe subspace `hypergraphSafeSubspace` ($\mathcal{T}_H$), and subset-even Fourier characterization.
- `Papers/arxiv_2508_21276/HypergraphFourierBasis.lean` (Section 4.1): Even intersection-subset family `evenIntersectionSubsets` ($I_E$), zero-mode `hypergraphFourierZeroVector`, orthogonal Fourier basis `hypergraphSafeFourierBasis`, dimension $2^{|V|} - |I_E| + 1$, and simple-graph specialization.
- `Papers/arxiv_2508_21276/HypergraphInformation.lean` (Section 4.2): $\alpha$-oddness and $I_E$-adjacency, parity-split intersection characterization `isEvenIntersectionAdjacent_iff_even_or_odd` (and mutual/tripartite specializations), 2-section skeleton graph `hypergraphSkeletonGraph`, and equality `hypergraphInfoGeneratorSet H = infoGeneratorSet G ∩ hypergraphSafeSubspace H`.
- `Papers/arxiv_2508_21276/TwoFourHypergraph.lean` (Section 4.2): Explicit $(2,4)$-hypergraph `twoFourHypergraph` proving $\dim \mathcal{T}_H^* \le 2^{|V|-1} + 1 < 2^{|V|} - \binom{|V|}{2} - \binom{|V|}{4} = \dim \mathcal{T}_H$ and strict subspace inclusion $\mathcal{T}_H^* < \mathcal{T}_H$ for all $|V| \ge 6$.
- `Papers/arxiv_2508_21276/QubitGroundSpace.lean` (Section 5): $n$-qubit computational basis `qubitOrthonormalBasis`, uniform state `allPlusState` ($|\Omega\rangle$), opposite-spin projectors `oppositeSpinProj` ($P_{ij}$), edge states `edgeQubitState`, ground space `qubitSafeSubspace` ($\mathcal{H}_0^G$), complexification correspondence with $\mathcal{T}_G$, and `ker (edgeQubitMap G) = qubitSafeSubspace G`.
- `Papers/arxiv_2508_21276/QubitHamiltonian.lean` (Section 5): Positive semidefinite graph Hamiltonian `qubitHamiltonian` ($H_G = \mathcal{O}_G^\dagger \mathcal{O}_G = 2^{|V|} \sum_{e \in E} P_e P_\Omega P_e$), single-qubit Pauli operators `qubitPauliX`/`Y`/`Z`, commuting transverse factors `transversePlusProd`, Pauli Hamiltonian `pauliHamiltonian` ($H_G^{\mathrm{Pauli}} = 2 H_G$), and ground-space theorem `ker (pauliHamiltonian G) = qubitSafeSubspace G`.

## Scope

All discrete graph, Boolean/Möbius transform, hypergraph, and $n$-qubit definitions, lemmas, propositions, theorems, worked examples, and combinatorial remarks in Sections 2–5 of `arXiv:2508.21276v1` (together with the tripartite-to-mutual-information identity in Sections 1 and 6, item 3) are formalized in Lean 4 under standard Lean axioms. Continuum quantum field theory UV divergence and zero-angle corner heuristics (Section 1, the opening motivation of Section 2, and Remark 4.11) and the operator-algebraic discussion of type-III von Neumann algebra modular operators, the split property, and Araki relative entropy (Section 6, items 1–2) motivate these finite-region combinatorial structures and lie outside the discrete formalization scope. Three minor statement discrepancies in Lemma 3.4, Proposition 3.12 ($|V| = 2$), and Proposition 4.6 (clause `ii)` parity typo) are documented with explicit counterexamples and amended theorems in `## Formalization Notes`.

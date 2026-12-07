# Tensor-Tensor Products, Group Representations, and Semidefinite Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Tensor-Tensor Products, Group Representations, and Semidefinite
Programming* by Alex Dunbar and Elizabeth Newman (`arXiv:2507.12729v1`, 2025-07-17).

## Source & Attribution

- **Title**: *Tensor-Tensor Products, Group Representations, and Semidefinite Programming*
- **Author(s)**: Alex Dunbar, Elizabeth Newman
- **Copyright**: Copyright © 2025 Alex Dunbar, Elizabeth Newman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.12729 (`arXiv:2507.12729v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every declaration in `Papers.arxiv_2507_12729` is proved without `sorry` and
  depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical coverage**: All compiled mathematical definitions, lemmas, propositions, theorems,
  corollaries, algebraic identities, and worked examples across Sections 2–5, Algorithm 2 and the
  relative max-norm metric in Section 6, and Appendix B are formalized in
  `namespace Papers.arxiv_2507_12729`. Empirical CVXPY tensor-completion experiments and plots in
  Section 6 (Sections 6.1–6.2) and the NumPy/SciPy transformation construction table in Appendix A
  are computational benchmarks rather than mathematical theorems and are not formalized.
- **Errata**: Four local discrepancies in the compiled preprint (`arXiv:2507.12729v1`) were
  identified and resolved with formal counterexamples and sharp repairs; see
  [Formalization Notes](#formalization-notes).

## Module Structure

Entrypoint: [`Papers/arxiv-2507.12729.lean`](Papers/arxiv_2507_12729/) (`import Papers.arxiv_2507_12729`).

| Module | Paper Section | Contents |
|---|---|---|
| [`Notation.lean`](Papers/arxiv_2507_12729/Notation.lean) | §2 | Frontal slices, tubes, `mode3Prod`, facewise operations, `bdiag`, tubal $\star_M$-algebra (`TubeAlg`), DFT / circulant $t$-product, $\mathbb{F}_M \cong \mathbb{F}_I$ (Proposition 2.1), squares in $\mathbb{R}_M$ (Lemma 2.2). |
| [`TensorProduct.lean`](Papers/arxiv_2507_12729/TensorProduct.lean) | §2, App. B | $\star_M$-product, matricization, matrix mimetic algebra ($\star_M$-transpose and $\star_M$-symmetry), tensor inner product, and inner-product identities (Lemma 2.10). |
| [`TensorSVD.lean`](Papers/arxiv_2507_12729/TensorSVD.lean) | §2 | Matrix SVD helpers, existence and ordering of $\star_M$-SVD (Theorem 2.8, eq. (2.11)), $\star_M$-rank (Definition 2.9), literal set-cardinality and symmetric-SVD counterexamples, and spectral / PSD repairs. |
| [`SemidefiniteBasics.lean`](Papers/arxiv_2507_12729/SemidefiniteBasics.lean) | §3 | $\star_M$-PSD tensors, $M$-dependence witness, convex cone structure, matrix representative (Proposition 3.2), transform-domain slices (Proposition 3.3), f-diagonal characterization (Lemma 3.4), $\star_M$-principal minors (Proposition 3.6), eigentubes (Proposition 3.7), and zero-slice necessity counterexample. |
| [`SemidefiniteProgram.lean`](Papers/arxiv_2507_12729/SemidefiniteProgram.lean) | §3 | $\star_M$-PSD square root (Proposition 3.5), $M$-SDP definition, matrix SDP and LP special cases, block-diagonal reformulation, independent slice decoupling (Proposition 3.9), and feasible-region dependence on $M$. |
| [`SymmetryAdapted.lean`](Papers/arxiv_2507_12729/SymmetryAdapted.lean) | §4.1 | Schur's lemma (Lemma 4.1), totally real representations and complexification characterization, Maschke/isotypic symmetry-adapted bases, and symmetry-adapted block matrices. |
| [`Equivariance.lean`](Papers/arxiv_2507_12729/Equivariance.lean) | §4.2 | Mode-3 group action, cyclic $t$-product equivariance, full $\star_M$-equivariance, nonabelian obstruction (Corollary 4.3), equivariant tube subspace $W_\rho$, and the $S_3$ permutation representation example. |
| [`InvariantSDP.lean`](Papers/arxiv_2507_12729/InvariantSDP.lean) | §4.3 | Invariant matrix SDPs, linear equality encoding of $W_\rho$, equivariant $M$-SDPs yielding invariant matrix SDPs (Theorem 4.4), and the $S_2$ Hadamard example (Example 4.2) with formal counterexamples and repairs. |
| [`MSOS.lean`](Papers/arxiv_2507_12729/MSOS.lean) | §5.1 | Folding operator, $M$-SOS polynomials and Gram tensors, SOS certificates, canonical degree-bounded monomial vector of length $\binom{k+d}{d}$, and group-invariant SOS quadratic forms. |
| [`MSOSExamples.lean`](Papers/arxiv_2507_12729/MSOSExamples.lean) | §5.1 | $S_3$ orthogonal $M$-SOS quadratic form example with explicit three-squares expansion and $S_3$-invariance, and the $S_2$ multiplicity-two counterexample. |
| [`Completion.lean`](Papers/arxiv_2507_12729/Completion.lean) | §5.2, §6 | $\star_M$-nuclear norm, matrix nuclear norm primal-dual SDPs, $M$-SDP formulation (Proposition 5.2), low-rank tensor completion, tubally sparse decoupling, and relative max-norm error. |

## Formalization Notes

Source: Alex Dunbar and Elizabeth Newman, *Tensor-Tensor Products, Group Representations, and
Semidefinite Programming*, `arXiv:2507.12729v1` (2025-07-17).

The discrepancies below were identified in the compiled preprint text under all standing
hypotheses. Each item is accompanied by a formally verified counterexample (where applicable) and
sharp repair under standard Lean axioms in `Papers/arxiv-2507.12729/`.

### 1. Ones-vector length in tensor matricization (§2, Tensor Matricization)

- **Compiled statement**: For $\mathcal{X} \in \mathbb{F}_M^{n_2 \times 1}$, the text writes
  $x = \mathrm{mat}_I(\mathcal{X})\mathbb{1}_{n_2 n_3} \in \mathbb{F}^{n_2 n_3}$.
- **Issue**: By the tensor matricization definition in §2, $\mathrm{mat}_I(\mathcal{X})$ has
  dimensions $n_2 n_3 \times n_3$, so right-multiplication requires $\mathbb{1}_{n_3}$ rather
  than $\mathbb{1}_{n_2 n_3}$ whenever $n_2 \neq 1$.
- **Repair**: Formalized with $\mathbb{1}_{n_3}$ in
  `Papers.arxiv_2507_12729.stackVec_eq_matM_one_mulVec`
  (`Papers/arxiv-2507.12729/TensorProduct.lean`), recovering the exact stacked vectorization $x$
  and the matricized $\star_M$-product identity in `Papers.arxiv_2507_12729.stackVec_starMProd`.

### 2. Set cardinality versus index count in $\star_M$-rank (§2, Definition 2.9)

- **Compiled statement**: Definition 2.9 writes
  $\mathrm{rank}_{\star_M}(\mathcal{A}) = \#\{\mathcal{S}_{i,i,:} \mid \mathcal{S}_{i,i,:} \neq \mathbf{0} \text{ for } i \in [\min(n_1, n_2)]\}$.
- **Counterexample**: As a set of tubes (rather than a set of indices), equal nonzero singular
  tubes collapse to a single element. For $M = I_2 \in \mathrm{GL}_2(\mathbb{R})$ and
  $\mathcal{A} = \mathcal{I}_I \in \mathbb{R}^{2 \times 2 \times 2}$ with $\star_I$-SVD
  $\mathcal{U} = \mathcal{S} = \mathcal{V} = \mathcal{I}_I$, the literal tube set has cardinality
  $1$, whereas the intended $\star_M$-rank is $2$. Verified in
  `Papers.arxiv_2507_12729.exists_starMId_literalRankSetCard_ne_starMRank`
  (`Papers/arxiv-2507.12729/TensorSVD.lean`).
- **Repair**: Counting the index set
  $\#\{i \in [\min(n_1, n_2)] \mid \mathcal{S}_{i,i,:} \neq \mathbf{0}\}$ matches the maximum
  transformed-slice matrix rank (`Papers.arxiv_2507_12729.starMRank`,
  `starMRank_eq_sup_rank`, `starMRank_eq_card_nonzero_singularTube`).

### 3. Symmetric $\star_M$-SVD with $\mathcal{U} = \mathcal{V}$ (§2, Remark 2.1 after eq. (2.11))

- **Compiled statement**: Remark 2.1 following eq. (2.11) states that if
  $\mathcal{A}$ is $\star_M$-symmetric, then one can take $\mathcal{U} = \mathcal{V}$ in the
  $\star_M$-SVD $\mathcal{A} = \mathcal{U} \star_M \mathcal{S} \star_M \mathcal{V}^H$ (where the
  transformed singular slices $\widehat{\mathcal{S}}_{:,:,k}$ have nonnegative diagonal entries).
- **Counterexample**: For $n = n_3 = 1$, $M = 1 \in \mathrm{O}_1(\mathbb{R})$, and the
  $\star_M$-symmetric tensor $\mathcal{A} = -1$, no decomposition
  $\mathcal{A} = \mathcal{U} \star_M \mathcal{S} \star_M \mathcal{U}^H$ exists with
  $\star_M$-orthogonal $\mathcal{U}$ and nonnegative transformed diagonal $\widehat{\mathcal{S}}$.
  Verified in `Papers.arxiv_2507_12729.exists_starMHermitian_real_no_same_unitary_svd`
  (`Papers/arxiv-2507.12729/TensorSVD.lean`).
- **Repair**: Formalized in two sharp versions in `Papers/arxiv-2507.12729/TensorSVD.lean`:
  1. For any $\star_M$-Hermitian tensor (with invertible $M$), there exists a $\star_M$-spectral
     decomposition $\mathcal{A} = \mathcal{U} \star_M \mathcal{D} \star_M \mathcal{U}^H$ with
     $\star_M$-unitary $\mathcal{U}$ and real (possibly negative) transformed diagonal entries
     (`Papers.arxiv_2507_12729.exists_starM_spectral_of_isStarMHermitian`).
  2. When every transformed frontal slice $(\mathcal{A} \times_3 M)_{:,:,k}$ is positive
     semidefinite (in particular, when $\mathcal{A} \in \mathrm{PSD}_M^n$ for orthogonal $M$), one
     can take $\mathcal{U} = \mathcal{V}$ with nonnegative ordered singular values
     (`Papers.arxiv_2507_12729.exists_starMSVD_of_slicewise_posSemidef_of_isUnit`,
     `Papers.arxiv_2507_12729.exists_starMSVD_of_slicewise_posSemidef`).

### 4. Group action description in the $S_2$ Hadamard SDP example (§4.3, Example 4.2)

Two statements in the closing paragraph of Example 4.2 misidentify how
$\hat{\rho}(\sigma) = I_2 \otimes \rho(\sigma)$ acts on the variables and on the transform-domain
block-diagonal matrix:

1. **Variable-permutation claim**: The text states that $\hat{\rho}$ acts as the coordinate
   permutation $(x_i, y_i) \mapsto (x_{g(i)}, y_{g(i)})$ for $g \in S_2$ and leaves the feasible
   region invariant. However, for $\sigma = (0\ 1)$, the tensor with $(x_1, x_2, y_1, y_2) =
   (2, 0, 2, 0)$ satisfies $\mathcal{X} \succeq_H 0$, whereas its permuted image $(0, 2, 0, 2)$ has
   second transformed frontal slice $\mathrm{diag}(-\sqrt{2}, -\sqrt{2}) \not\succeq 0$. Verified
   in `Papers.arxiv_2507_12729.exInvariantTensor_two_zero_psd_not_perm_psd` and
   `Papers.arxiv_2507_12729.exists_exInvariantTensor_psd_not_perm_psd`
   (`Papers/arxiv-2507.12729/InvariantSDP.lean`).
   - **Repair**: As in Theorem 4.4, $\hat{\rho}(g) = I_2 \otimes \rho(g)$
     acts by matrix conjugation on the spatial multiplication representative
     `kronMatRep hadamard2 X`, fixing every feasible matrix pointwise and yielding an invariant
     matrix SDP (`Papers.arxiv_2507_12729.symMatrixAction_kronLiftRep_kronMatRep_exInvariantTensor`,
     `Papers.arxiv_2507_12729.isInvariantMatrixSDP_exInvariantTensor_kronMatRep`).

2. **Action on $\mathrm{bdiag}(\widehat{\mathcal{X}})$**: The text states literally that the
   transform-domain block-diagonal matrix $\mathrm{bdiag}(\widehat{\mathcal{X}})$ is invariant
   under $\hat{\rho}(\sigma) = I_2 \otimes \rho(\sigma)$. At $(x_1, x_2, y_1, y_2) = (3, 1, 2, 0)$,
   $\mathcal{X} \succeq_H 0$ holds, yet $\mathrm{bdiag}(\widehat{\mathcal{X}})$ is fixed neither
   under conjugation by $I_2 \otimes \rho(\sigma)$ nor under conjugation by
   $\rho(\sigma) \otimes I_2$. Verified in
   `Papers.arxiv_2507_12729.exInvariantTensor_three_one_two_zero_bdiag_not_kronLift_invariant` and
   `Papers.arxiv_2507_12729.exists_exInvariantTensor_psd_bdiag_not_kronLift_invariant`
   (`Papers/arxiv-2507.12729/InvariantSDP.lean`).
   - **Repair**: Passing from `kronMatRep hadamard2 X` to `bdiag (mode3Prod X hadamard2)`
     conjugates by $I_2 \otimes H^\top$ and swaps tensor factors via `Equiv.prodComm`, sending
     $I_2 \otimes \rho(\sigma)$ to $(H \rho(\sigma) H^\top) \otimes I_2 =
     \mathrm{diag}(1, -1) \otimes I_2$. Under this conjugated representation,
     $\mathrm{bdiag}(\widehat{\mathcal{X}})$ is pointwise invariant and
     the transform-domain $M$-SDP in Example 4.2 is an invariant matrix SDP
     (`Papers.arxiv_2507_12729.bdiag_mode3Prod_eq_submatrix_prodComm_kronMatRep`,
     `Papers.arxiv_2507_12729.symMatrixAction_diagonal_one_neg_one_bdiag_exInvariantTensor`,
     `Papers.arxiv_2507_12729.isInvariantMatrixSDP_exInvariantTensor_bdiag`).

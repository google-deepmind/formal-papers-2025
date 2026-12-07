# Formalization of `arXiv:2506.15636`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kenta Kasai, *"Quantum Error Correction Exploiting Degeneracy to Approach
the Hashing Bound"* (`arXiv:2506.15636v1`, compiled from `main.tex`
together with `notation.tex`, `matrix.tex`, `blue_row.tex`, `blue_matrix.tex`, `red_matrix.tex`,
and `factor_graph.tex`).

## Source & Attribution

- **Title**: *Quantum Error Correction Exploiting Degeneracy to Approach the Hashing Bound*
- **Author(s)**: Kenta Kasai
- **Copyright**: Copyright © 2025 Kenta Kasai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15636 (`arXiv:2506.15636v1`); DOI: https://doi.org/10.1109/tit.2026.3747884; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Empirical Boundaries

- **Mathematical coverage**: Formalizes all compiled definitions, constructions, intermediate
  lemmas, theorems, examples, and algorithmic soundness/correctness guarantees (Sections II–VII
  and Appendices A–E), including permutation matrices and affine/circulant subgroups, block cycles
  and Fossorier's girth-12 bound, companion-matrix binary expansions and CSS distance, Pauli/CSS
  degeneracy and Hilbert-space state restoration, depolarizing hashing bound and finite-field Joint
  Belief Propagation, UTCBC theorems and $L \times L$ cycle submatrices, APM construction criteria and
  Table II witnesses ($P = 384$ over $\mathbb{F}_4$ and $P = 6500$ over $\mathbb{F}_{256}$),
  non-binary congruence systems $(A_{01}, B_{01}, A_2, B_2)$, Algorithm 4 cycle-set estimation, and
  Algorithm 5 post-processing soundness and state restoration.
- **Empirical and simulation boundaries** (not formalized as mathematical theorems):
  - Monte Carlo frame-error-rate simulations over depolarizing channels (the ISIT comparison figure
    in `Trapping_Rainbaw_QC_J2_Lxx_Pxx_GF256.eps`, `main.tex:2043–2052`; the long-block comparison
    figure in `Trapping_Rainbaw_QC_J2_L6_Plong_GF256.eps`, `main.tex:2325–2334`; Section VII.B,
    `main.tex:2318–2358`).
  - Empirical per-iteration decoding trajectory counts (the full decoding statistics table in
    `decoding_stats_table.tex`).
  - Randomized Markov/sampling outer trial loops and hardware completion observations in
    Algorithms 1–3 (`main.tex:1560–1585`, `1629–1678`, `2307–2314`); the deterministic acceptance
    predicates, single-step descent invariants, exact full-rank probability $(1 - 1/(q - 1))^P$,
    and concrete code witnesses are formalized.
  - Exhaustive numerical cycle-weight histograms (the cycle weight-distribution table in Section
    VII.C, `main.tex:2389–2466`); the length-12 UTCBC non-contribution theorem, square-submatrix
    rank dichotomy, and cycle-subcode CSS distance upper bounds are formalized.
- **Source discrepancies**: Compiled-source statement discrepancies encountered and repaired during
  formalization are documented with compiling counterexamples in
  [Formalization Notes](#formalization-notes).

## Module Map (18 Modules)

All declarations live strictly in `namespace Papers.arxiv_2506_15636` and are re-exported by the
root module `Papers/arxiv_2506_15636.lean`.

| Module | Paper Coverage & Key Formalized Results |
| :--- | :--- |
| [`PermutationMatrix.lean`](Papers/arxiv_2506_15636/PermutationMatrix.lean) | Sec. II.A–C: permutation matrices (`Matrix.permMatrixHom`), inverse-commutativity (Lemma 1), affine/circulant subgroups $\mathcal{A}_P, \mathcal{Q}_P$, Example 1, `expandPermArray`, `tannerGraph` (bipartite, biregular, girth $\ge 4$). |
| [`BlockCycle.lean`](Papers/arxiv_2506_15636/BlockCycle.lean) | Sec. II.D: `BlockCycle`, composite permutations, closed/open/TCBC predicates, Tanner-cycle/girth equivalence, Example 2 (concrete TCBC), and Theorem 1 (Fossorier's $2 \times 3$ commuting/circulant girth-12 bound). |
| [`CompanionField.lean`](Papers/arxiv_2506_15636/CompanionField.lean) | Apps. A–B: coordinate maps `coordVecV`/`coordVecW`, companion and transpose-companion ring embeddings `companionRep`/`companionTransposeRep`, explicit $\mathbb{F}_4$, $\mathbb{F}_8$, $\mathbb{F}_{256}$ realizations, and the Appendix A coordinate example correction. |
| [`BinaryBlockExpansion.lean`](Papers/arxiv_2506_15636/BinaryBlockExpansion.lean) | Sec. III.C, Sec. VII.C & App. C: `expandVecV`/`expandVecW`, `expandCompanionX`/`expandCompanionZ`, Theorem 2, and directional/overall CSS distances (`cssDist`, `cssMinDist`). |
| [`PauliCSS.lean`](Papers/arxiv_2506_15636/PauliCSS.lean) | Sec. VI.A–B: `pauliStringOp`, Pauli quotient isomorphism (`pauliQuotientMulEquiv`), `cssCodeSpace` & dimension $2^{n - \mathrm{rank} H_X - \mathrm{rank} H_Z}$, degenerate recovery TFAE, Hilbert-space state restoration, `IsLogicalCSSResidual`, and swapped-syndrome disproof. |
| [`DepolarizingPosterior.lean`](Papers/arxiv_2506_15636/DepolarizingPosterior.lean) | Sec. VI.A, VI.C–D: quantum hashing bound (`PaperLib.InformationTheory.Coding.CoveringRate`), binary/$\mathbb{F}_q$ depolarizing posterior factorizations, and repaired binary–nonbinary syndrome/recovery equivalences. |
| [`JointBeliefPropagation.lean`](Papers/arxiv_2506_15636/JointBeliefPropagation.lean) | Sec. VI.D–E: finite-field Joint BP message updates (`JointBPState`, `jointBPRound`), hard-decision convergence, the Section VI.D factor-graph example (`factor_graph.tex`), and diagnostic sets $K_{\mathrm{err}}^{(\ell)}, K_d^{(\ell)}, I_{\mathrm{err}}^{(\ell)}, I_d^{(\ell)}$. |
| [`ProtographCycles.lean`](Papers/arxiv_2506_15636/ProtographCycles.lean) | Sec. III.A & Sec. IV.A (first half): Requirement 1 (`IsOrthogonalProtographPair`, 4-way TFAE, Table I), Def. 1, Example 3 ($P = 8$), Theorem 3 UTCBCs (`utcbcBlockCycleX`/`Z`), Example 4 grids, and $L = 8$ counterexample (`erratum1_utcbc_open_and_mulVec_ne_zero`). |
| [`ProtographTannerCycles.lean`](Papers/arxiv_2506_15636/ProtographTannerCycles.lean) | Sec. IV.A (second half): Requirement 2 (`composedFuncSet`, `IsPairwiseDisjointPermSet`), singleton disproof, distinct UTCBC rows, Theorem 4 ($L \times L$ cycle submatrices and `utcbcTannerWalkX`/`Z`), and Example 6. |
| [`APMConstruction.lean`](Papers/arxiv_2506_15636/APMConstruction.lean) | Sec. V.A–B: dihedral block-cycle equivalence, Guiding Properties 1–2, APM Criteria (a)–(c) (`SatisfiesAPMCriteria`), Alg. 1 `AcceptsPartialAPMList`, and Table II $P = 384$ girth-12 certification (`tableII384F`, `tableII384G`). |
| [`NonbinaryCongruence.lean`](Papers/arxiv_2506_15636/NonbinaryCongruence.lean) | Sec. III.B, Sec. IV.B, Sec. V.C & App. D: support matching, edge vectors, primitive discrete log, $16 \times 48$ Example 5 orthogonality, $2 \times 2$-regular determinant/kernel dichotomy, $A_{01}, B_{01}, A_2, B_2$, and App. D necessity. |
| [`CycleSubcode.lean`](Papers/arxiv_2506_15636/CycleSubcode.lean) | Sec. IV.B, App. E, Sec. V.C–D & Sec. VII.C: Theorem 5, Property 3 (`HasFullRankUTCBCTwo`) & App. E equivalence, Alg. 2–3 soundness/descent & caption disproof, exact full-rank probability $(1 - 1/(q - 1))^P$, distance upper bounds & `squareMatrix_rank_dichotomy`. |
| [`CycleSetEstimation.lean`](Papers/arxiv_2506_15636/CycleSetEstimation.lean) | Sec. VI.E–F: size-$3P$ UTCBC set $\mathcal{C}^{(2L)}$, Table II $P = 6500$ $6 \times 6$ trapped $\underline{u}(1)$ submatrix, girth $\ge 10$ pairwise intersection $\le 1$, and Alg. 4 (`estimateCycleSet`/`X`) exact recovery for $u \le 2$. |
| [`PostProcessingSystem.lean`](Papers/arxiv_2506_15636/PostProcessingSystem.lean) | Sec. VI.G: column-partition linear system (Section VI.G), `postProcessRecon`, active check rows `activeCycleRows`, and counting bound $\lvert I(\mathcal{C}) \rvert \le \lvert K(\mathcal{C}) \rvert \le u L$. |
| [`PostProcessing.lean`](Papers/arxiv_2506_15636/PostProcessing.lean) | Sec. VI.G: cycle-subcode direct sum under pairwise-disjoint check rows, single-cycle and multi-cycle Algorithm 5 (`postProcessStep`, `postProcessStepOfHist`) soundness, detectable failure, and Hilbert-space restoration. |
| [`CodeWitnessAndErrata.lean`](Papers/arxiv_2506_15636/CodeWitnessAndErrata.lean) | Sec. VII.A, Sec. III.B & Sec. IV.B: proposed $P = 6500$, $\mathbb{F}_{256}$ parameters `[[312000, \ge 104000]]`, full $16 \times 48$ Example 5 matrix verification (`matrix.tex`), blue/red submatrices, and blue-cycle orientation disproof. |
| [`TableII384Witness.lean`](Papers/arxiv_2506_15636/TableII384Witness.lean) | Sec. V & VI.F–G: concrete Table II $P = 384$, $\mathbb{F}_4$ witness (`witness384Gamma`, `witness384Delta`, `[[4608, \ge 1536]]`, Property 3) and `witness384_joint_intended_domain_witness` (jointly inhabiting nonzero CSS codeword, $u = 2$ trapping, Algs. 4–5, and state restoration). |
| [`TableII384Errata.lean`](Papers/arxiv_2506_15636/TableII384Errata.lean) | Sec. VI.G: concrete `witness384` counterexamples for overlapping $\underline{u}(2)$ cycles (`{(2, 0), (2, 25)}`) causing a logical CSS residual and for Algorithm 5's swapped syndrome-check guards. |

## Upstream Dependencies

- `Mathlib` (finite fields, matrices, polynomials, bipartite simple graphs, linear algebra, finite probability)
- `TauCeti.InformationTheory.Coding.{GeneratorParityCheck,MinimumDistance.Basic}` (linear codes, parity-check codes, Euclidean duals, Hamming norm)
- `PaperLib.Algebra.HypergeometricGroupsDynamics.CompanionMatrix` (companion matrix algebra)
- `PaperLib.LinearAlgebra.QuantumInformation.PauliGroup` (multi-qubit Hilbert spaces `QubitSpace`, Pauli operators `pauliX`/`pauliZ`)
- `PaperLib.InformationTheory.Coding.CoveringRate` (Shannon entropy and quantum CSS hashing bound)

## Verification

On a frozen workspace commit:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2506_15636
lake exe axioms --module Papers.arxiv_2506_15636
```

## Formalization Notes

### Compiled Source Statement Discrepancies and Repairs (`arXiv:2506.15636`)

All references below refer to the compiled LaTeX source of Kenta Kasai, *"Quantum Error
Correction Exploiting Degeneracy to Approach the Hashing Bound"* (`arXiv:2506.15636v1`,
`main.tex` and included companion files). Every item documents a
mathematical discrepancy under the source paper's standing assumptions, verified with a compiling
Lean 4 counterexample theorem and a repaired formulation under standard Lean axioms.

1. **Appendix A Coordinate Example (`main.tex:2514`)**
   - **Source statement**: For $e = 8$ and primitive polynomial $x^8 + x^4 + x^3 + x^2 + 1$ over
     $\mathbb{F}_2$, the example writes $\underline{v}(\alpha^8) = (1, 0, 1, 1, 0, 0, 0, 0)^\top$.
   - **Discrepancy**: From $\alpha^8 + \alpha^4 + \alpha^3 + \alpha^2 + 1 = 0$ over $\mathbb{F}_2$,
     $\alpha^8 = 1 + \alpha^2 + \alpha^3 + \alpha^4$, so the $\alpha^4$ coordinate (index $4$) is
     $1$, giving $\underline{v}(\alpha^8) = (1, 0, 1, 1, 1, 0, 0, 0)^\top$.
   - **Lean verification**: Disproof [`gf256_coordVecV_gen_pow_eight_ne`](Papers/arxiv_2506_15636/CompanionField.lean) and
     exact value [`gf256_coordVecV_gen_pow_eight`](Papers/arxiv_2506_15636/CompanionField.lean).

2. **Swapped CSS Syndrome Matching Equations (`main.tex:1749`, Section VI.A Step 2)**
   - **Source statement**: After measuring $(\underline{s} = H_Z \underline{x},\;
     \underline{t} = H_X \underline{z})$, Step 2 requires the noise estimate
     $(\hat{\underline{x}} \mid \hat{\underline{z}})$ to satisfy
     $H_X \hat{\underline{z}} = \underline{s}$ and $H_Z \hat{\underline{x}} = \underline{t}$.
   - **Discrepancy**: $H_X$ and $H_Z$ are transposed between the two equations. Whenever the
     true syndromes $\underline{s}$ and $\underline{t}$ differ, the swapped equations reject exact
     noise recovery $(\hat{\underline{x}}, \hat{\underline{z}}) = (\underline{x}, \underline{z})$.
     The consistent condition is $H_Z \hat{\underline{x}} = \underline{s}$ and
     $H_X \hat{\underline{z}} = \underline{t}$.
   - **Lean verification**: Orthogonal CSS counterexample
     [`css_syndrome_swapped_erratum_counterexample`](Papers/arxiv_2506_15636/PauliCSS.lean) and repaired equivalence
     [`css_syndrome_eq_iff_mulVec_add_eq_zero`](Papers/arxiv_2506_15636/PauliCSS.lean).

3. **Swapped $\underline{v}/\underline{w}$ Binary–Nonbinary Mapping (`main.tex:1878–1893`, Section VI.D)**
   - **Source statement**: Sets $\underline{v}(\xi_j) = x_j$, $\underline{w}(\zeta_j) = z_j$,
     $\underline{v}(\sigma_i) = \underline{s}_i$, and $\underline{w}(\tau_i) = \underline{t}_i$
     while asserting $H_\Delta \underline{\xi} = \underline{\sigma} \iff H_Z \underline{x} =
     \underline{s}$ and $H_\Gamma \underline{\zeta} = \underline{\tau} \iff H_X \underline{z} =
     \underline{t}$.
   - **Discrepancy**: Because $H_X$ uses companion matrices $A(\gamma_{ij})$ (intertwining with
     $\underline{v}$) and $H_Z$ uses transposed companion matrices $A(\delta_{ij})^\top$
     (intertwining with $\underline{w}$), the equivalences fail on orthogonal $\mathbb{F}_8$
     matrices under the stated pairing. Pairing $x = \underline{w}(\underline{\xi}), s =
     \underline{w}(\underline{\sigma})$ and $z = \underline{v}(\underline{\zeta}), t =
     \underline{v}(\underline{\tau})$ restores exact equivalence.
   - **Lean verification**: $\mathbb{F}_8$ counterexample
     [`binary_nonbinary_syndrome_swapped_erratum_counterexample`](Papers/arxiv_2506_15636/DepolarizingPosterior.lean) and
     repaired equivalence [`binary_nonbinary_syndrome_equiv`](Papers/arxiv_2506_15636/DepolarizingPosterior.lean).

4. **Missing $L \in \{4, 6\}$ Hypothesis in Theorem 3 for $j = 2$ (`main.tex:1058–1095`)**
   - **Source statement**: Asserts for general $L$ (under Requirement 1 alone) that $\underline{u}(j)$
     is a totally closed block cycle in $\hat{H}_X$ and $\hat{H}_Z$ for every $j \in \{0, 1, 2\}$.
   - **Discrepancy**: In the proof (`main.tex:1085–1086`), $g_j g_{j - L/2}^{-1} = g_j g_j^{-1}$
     holds modulo $L/2$ for every even $L \ge 4$; what fails for $J = 2, j = 2, L \ge 8$ is the
     commutativity step (`main.tex:1091–1095`), which swaps $f_\ell^{-1} g_{j - \ell}$ and
     $f_\ell g_{j - (\ell + 1)}^{-1}$. Requirement 1 (Section III.A) for $J = 2$ only
     guarantees $f_\ell$ commutes with $g_{-\ell + \delta}$ for $\lvert \delta \rvert \le 1$, so
     commutativity at offset $\delta \equiv j \pmod{L/2}$ holds for $j = 2$ only when
     $L \in \{4, 6\}$ (as reflected at `main.tex:1095, 1098–1099`). For $J = 2, L = 8, P = 5$,
     affine permutations `erratum1F`, `erratum1G` satisfy Requirement 1 yet $\underline{u}(2)$ is
     open in both $\hat{H}_X$ and $\hat{H}_Z$ and $\hat{H}_Z \underline{h}_{2,0} \neq \underline{0}$.
   - **Lean verification**: Counterexample [`erratum1_utcbc_open_and_mulVec_ne_zero`](Papers/arxiv_2506_15636/ProtographCycles.lean),
     general $j \in \{0, 1\}$ theorems [`isTotallyClosed_utcbcBlockCycleX_zero`](Papers/arxiv_2506_15636/ProtographCycles.lean)
     and [`isTotallyClosed_utcbcBlockCycleX_one`](Papers/arxiv_2506_15636/ProtographCycles.lean), and repaired $m = 3$
     ($L = 6$) theorem [`isTotallyClosed_utcbcBlockCycleX_three`](Papers/arxiv_2506_15636/ProtographCycles.lean).

5. **Requirement 2 Set-Based Non-Intersection Formulation (`main.tex:1190–1198`)**
   - **Source statement**: Defines $\mathcal{F} = \{f_{\ell-k} \circ g_{-(\ell-j)}\}$ as a set
     of permutations and requires every pair of distinct elements $h \neq h' \in \mathcal{F}$ to be
     pointwise disjoint ($h(j) \neq h'(j)$ for all $j$).
   - **Discrepancy**: Because $\mathcal{F}$ is a set rather than an indexed family, setting
     $f_\ell = g_\ell = \mathrm{id}$ yields $\mathcal{F} = \{\mathrm{id}\}$, which satisfies the
     stated pairwise disjointness vacuously for every $m \ge 2$, yet produces girth $4$ and
     non-distinct UTCBC check rows ($2 < 2m$ active rows). Requiring injectivity/disjointness
     over distinct index triples `(ℓ, j, k)` (or directly girth $\ge 2L$ / `HasDistinctUTCBCRows`)
     gives the intended conclusion.
   - **Lean verification**: Counterexample
     [`erratum2_composedFuncSet_singleton_and_girth_four`](Papers/arxiv_2506_15636/ProtographTannerCycles.lean) and
     distinct-row property [`HasDistinctUTCBCRows`](Papers/arxiv_2506_15636/ProtographTannerCycles.lean).

6. **Algorithm 2 Caption Contradiction (`main.tex:1630`)**
   - **Source statement**: The caption reads *"Construction of $H_\Gamma$ such that
     $A_2 \log \underline{\gamma} = \underline{0}$ and $A_2 \log \underline{\gamma}$ is nonzero
     in all entries"*.
   - **Discrepancy**: For every $P \ge 1$, the same vector $A_2 \log \underline{\gamma}$ cannot
     simultaneously be $\underline{0}$ and nonzero in every coordinate; line 2 and `main.tex:1615`
     show the intended orthogonality constraint is $A_{01} \log \underline{\gamma} = \underline{0}$.
   - **Lean verification**: Impossibility theorem [`erratum_alg2_caption_false`](Papers/arxiv_2506_15636/CycleSubcode.lean)
     and corrected Algorithm 2 step invariants
     [`algHGammaStep_fullRankUTCBCTwoX`](Papers/arxiv_2506_15636/CycleSubcode.lean),
     [`algHGammaStep_zeroEntryCount_le`](Papers/arxiv_2506_15636/CycleSubcode.lean), and
     [`algHGammaStep_mulVec_eq_zero`](Papers/arxiv_2506_15636/CycleSubcode.lean).

7. **Random Nonzero Edge-Label Full-Rank Probability (`main.tex:1681–1682`; cf. `main.tex:1619`)**
   - **Source statement**: While `main.tex:1619` states that each entry of
     $A_2 \log \underline{\gamma}$ becomes zero with probability $1/(q - 1)$, `main.tex:1681–1682`
     subsequently states that under independent uniform random $\mathbb{F}_q$-valued labels, a
     single $\underline{u}(2)$ cycle has full rank with probability $1 - 1/q$, and all $P$ cycles
     simultaneously have full rank with probability $(1 - 1/q)^P$.
   - **Discrepancy**: Consistent with `main.tex:1619`, because labels in $H_\Gamma$ are nonzero
     entries in $\mathbb{F}_q^\times$ (equivalently $\log \underline{\gamma}_{\mathrm{f}} \in
     \mathbb{Z}_{q-1}^F$ in Algorithm 2), there are $q - 1$ equally likely choices per coordinate,
     so the exact probabilities are $1/(q - 1)$, $1 - 1/(q - 1)$, and $(1 - 1/(q - 1))^P$, which are
     strictly smaller than $1 - 1/q$ and $(1 - 1/q)^P$ for every $q > 2$ and $P \ge 1$.
   - **Lean verification**: Exact probabilities
     [`prob_congruenceMatrixA2_row_ne_zero`](Papers/arxiv_2506_15636/CycleSubcode.lean),
     [`prob_congruenceMatrixA2_row_eq_zero`](Papers/arxiv_2506_15636/CycleSubcode.lean),
     [`prob_congruenceMatrixA2_all_ne_zero`](Papers/arxiv_2506_15636/CycleSubcode.lean), and inequality
     [`erratum_fullRankProb_lt`](Papers/arxiv_2506_15636/CycleSubcode.lean).

8. **Section VII.C Characteristic-2 Determinant-vs-Rank Criterion (`main.tex:2382–2385, 2390`)**
   - **Source statement**: For length-16 ($2(L + 2) = 16$, $8 \times 8$) cycle submatrices in a code
     of standing row weight $L = 6$ over $\mathbb{F}_{256}$, `main.tex:2382–2385, 2390` states
     that *"we computed the determinant of the corresponding submatrix. This determinant is either
     $L$ or $L - 1$."* (corresponding to $0$ versus $q - 1$ nonzero codewords).
   - **Discrepancy**: Two conflations appear together: `main.tex:2382–2383, 2390` conflates the
     $\mathbb{F}_{256}$-valued determinant with integer matrix rank, and writes $L$ and $L - 1$
     (the standing row weight $L = 6$) rather than the $8 \times 8$ length-16 submatrix dimension
     $M = L + 2 = 8$ versus $M - 1 = 7$. Over characteristic $2$, the literal threshold pair
     $(L, L - 1) = (6, 5)$ satisfies $((6 : \mathbb{N}) : F) = 0$ and $((6 - 1 : \mathbb{N}) : F)
     = 1$ (and similarly $(8, 7)$ equals $(0, 1)$), whereas for any $M \times M$ square submatrix
     $S$, full rank versus rank deficiency is governed by $\det S \neq 0 \iff \mathrm{rank}(S) = M$
     and $\det S = 0 \iff \mathrm{rank}(S) < M$ (yielding $0$ versus $q - 1$ nonzero kernel
     vectors when $\mathrm{rank}(S) \ge M - 1$).
   - **Lean verification**: General $M$-vs-$(M - 1)$ rank dichotomy
     [`squareMatrix_rank_dichotomy`](Papers/arxiv_2506_15636/CycleSubcode.lean) and characteristic-2 disproof
     [`erratum_rank_vs_det_char_two`](Papers/arxiv_2506_15636/CycleSubcode.lean) (proving `((6 : ℕ) : F) = 0`,
     `((6 - 1 : ℕ) : F) = 1`, and `S.det = 0 ↔ S.rank < Fintype.card κ`).

9. **Example 5 Blue UTCBC Null-Space Containment Swap (`main.tex:1451–1458`, `blue_row.tex`, `blue_matrix.tex`)**
   - **Source statement**: For Example 5's blue cycle $\tilde{C}$ in $H_\Delta$ (`blue_matrix.tex`)
     and blue row $\underline{h}_{0,7}^\top$ of $H_\Gamma^{(0)}$ (`main.tex:1453`, `blue_row.tex`,
     with $H_\Delta \underline{h}_{kr}^\top = \underline{0}$ at `main.tex:1457`), `main.tex:1452`
     writes *"Consequently, $N(\tilde{C}; H_\Gamma)$ is a subspace of $C_\Delta^\perp$."*
   - **Discrepancy**: Cross-checking against Example 5's explicit $16 \times 48$ matrices
     (`matrix.tex`), `blue_row.tex` is row $(0, 7)$ of $H_\Gamma$ and `blue_matrix.tex` is the
     corresponding $6 \times 6$ submatrix of $H_\Delta$, so the null space spanned by
     $\underline{h}_{0,7}$ is $N(\tilde{C}; H_\Delta) = \mathrm{span}\{\underline{h}_{0,7}\} \le
     C_\Gamma^\perp$, rather than `main.tex:1452`'s swapped containment $N(\tilde{C}; H_\Gamma) \le
     C_\Delta^\perp$. Indeed $\underline{h}_{0,7} \cdot \underline{h}_{0,7} = \alpha^{12} \neq 0$
     (so $\underline{h}_{0,7} \notin C_\Delta^\perp$) and $N(\tilde{C}; H_\Gamma) = \{\underline{0}\}$.
   - **Lean verification**: Full $16 \times 48$ Example 5 matrix check and counterexample
     [`erratum_blueExample_swapped_matrices`](Papers/arxiv_2506_15636/CodeWitnessAndErrata.lean).

10. **Compound Multi-Cycle $\underline{u}(2)$ Logical Error Without Check-Row Disjointness (`main.tex:2234–2236`)**
    - **Source statement**: Concludes from individual-cycle degeneracy ($N(\tilde{C}; H_\Delta) \le
      C_\Gamma^\perp$ for $\underline{u}(0), \underline{u}(1)$ and $N(\tilde{C}; H_\Delta) =
      \{\underline{0}\}$ for $\underline{u}(2)$) that whenever the trapped cycle set $\mathcal{C}$
      is correctly estimated, the post-processed residual $\hat{\underline{\xi}} + \underline{\xi}$
      necessarily lies in $C_\Gamma^\perp$ (even for compound $u \ge 2$ cycle sets).
    - **Discrepancy**: On the Table II $P = 384$, $\mathbb{F}_4$ witness satisfying Property 3, the
      two-cycle set $\mathcal{C} = \{(2, 0), (2, 25)\} \subseteq \underline{u}(2)$ shares $Z$-check
      row $(1, 122)$, is recovered exactly by Algorithm 4 with $u = 2$, and admits a nonzero
      codeword $\underline{\eta}$ (`err10Eta`) supported on $K(\mathcal{C})$ in $\ker H_\Delta$
      lying outside $C_\Gamma^\perp$, causing a logical CSS residual. Adding pairwise disjointness
      of active check rows among distinct cycles in $\mathcal{C}$ restores direct-sum decomposition
      of `cycleSubcode` and multi-cycle Algorithm 5 soundness.
    - **Lean verification**: Counterexample
      [`erratum_overlapping_utcbcTwo_logical_error`](Papers/arxiv_2506_15636/TableII384Errata.lean) and repaired
      check-row-disjoint multi-cycle soundness
      [`cycleSubcode_cycleSetCols_le_dual_of_pairwise_disjoint_rows`](Papers/arxiv_2506_15636/PostProcessing.lean) and
      [`postProcessStep_sound_of_pairwise_disjoint_rows`](Papers/arxiv_2506_15636/PostProcessing.lean).

11. **Algorithm 5 Swapped Syndrome Mismatch Guards (`main.tex:2260, 2270`, Algorithm 5 lines 9 & 18)**
    - **Source statement**: Line 9 triggers X-noise post-processing when
      $H_\Gamma \hat{\underline{\xi}}^{(\ell)} \neq \underline{\sigma}$, and line 18 triggers
      Z-noise post-processing when $H_\Delta \hat{\underline{\zeta}}^{(\ell)} \neq \underline{\tau}$.
    - **Discrepancy**: Because `main.tex:18` loads `algpseudocode` without `[noend]` (numbering
      `\EndIf` lines), the termination condition is line 6
      ($H_\Delta \hat{\underline{\xi}}^{(\ell)} = \underline{\sigma}$ and
      $H_\Gamma \hat{\underline{\zeta}}^{(\ell)} = \underline{\tau}$), while lines 9 and 18 swap
      $H_\Gamma$ and $H_\Delta$. On the Table II $P = 384$, $\mathbb{F}_4$ witness, taking
      $\underline{\xi} = \underline{0}, \underline{\zeta} = \underline{0}$ and
      $\hat{\underline{\xi}}$ equal to row $(0, 0)$ of $H_\Delta$ passes the swapped guard
      $H_\Gamma \hat{\underline{\xi}} = \underline{0}$ despite $(H_\Delta \hat{\underline{\xi}})_{(1,243)}
      = \alpha \neq 0$, and symmetrically for $H_\Gamma$. The repaired guards check
      $H_\Delta \hat{\underline{\xi}}^{(\ell)} \neq \underline{\sigma}$ and
      $H_\Gamma \hat{\underline{\zeta}}^{(\ell)} \neq \underline{\tau}$.
    - **Lean verification**: Counterexample
      [`erratum_alg5_swapped_syndrome_check`](Papers/arxiv_2506_15636/TableII384Errata.lean) and repaired decoder
      [`postProcessStep`](Papers/arxiv_2506_15636/PostProcessing.lean).

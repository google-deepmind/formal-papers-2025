# Details on the distribution co-orbit space $\mathcal{H}^{\infty}_w$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolas Hauschka, Peter Balazs, and Lukas Köhldorfer,
*Details on the distribution co-orbit space $\mathcal{H}^{\infty}_w$* (`arXiv:2502.07378v1`,
submitted 2025-02-11, `SAMPTA.tex`).

## Scope

All compiled definitions, propositions, lemmas, theorems, corollaries, and remarks of
`arXiv:2502.07378v1` (`SAMPTA.tex`, Sections 2 and 3) are formalized in Lean 4 and verified
completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero custom axioms:

- **Section 2 (Preliminaries, `SAMPTA.tex` lines 177–224)**:
  - Weighted sequence spaces $\ell_w^\infty(X; \mathbb{C})$ (`WeightedLInfty`), linear isometric
    equivalence with `lp (fun _ : X ↦ ℂ) ∞` (`weightedLInftyEquivLp`), and Banach space
    completeness (`instCompleteSpaceWeightedLInfty`).
  - Dual pairs $(\mathcal{T}, V)$ with respect to a non-degenerate sesquilinear pairing
    (`SesqDualPair`), the locally convex Hausdorff $\sigma(\mathcal{T}, V)$-topology
    (`WeakSigma`), metrizability when $V$ admits a countable Hamel basis
    (`WeakSigma.metrizableSpace_of_countable_basis`), the separated uniform completion
    $\overline{\mathcal{T}}$ (`WeakSigmaCompletion`), unique continuous linear extensions of
    coordinate functionals (`extFunctional`, `extFunctional_unique`), and the induced
    sesquilinear pairing `extSesqForm` with non-degeneracy in the first slot
    (`extSesqForm_nondegenerate_left`).
  - Frames (`IsFrame`), analysis and synthesis operators (`analysisOp`, `synthesisOp`),
    unconditional series expansion $D_\psi c = \sum_{k \in X} c_k \psi_k$ (`synthesisOp_hasSum`,
    `synthesisOp_apply`) and surjectivity of $D_\psi$ (`synthesisOp_surjective`), self-adjointness,
    positivity, coercivity, and bounded invertibility of the frame operator $S_\psi = D_\psi C_\psi$
    (`frameOp`, `isSelfAdjoint_frameOp`, `isPositive_frameOp`, `frameOpEquiv`), the canonical
    dual frame $\tilde{\psi}_k = S_\psi^{-1} \psi_k$ (`canonicalDualFrame`,
    `isFrame_canonicalDualFrame`), the frame reconstruction formulas (Equation (2.1),
    `frame_reconstruction_left`, `frame_reconstruction_right`), general dual frame pairs
    (`IsDualFrame`), and the cross Gram operator $G_{\tilde{\psi}, \psi} = C_{\tilde{\psi}} D_\psi$
    on $\ell^2(X)$ (`crossGramL2`, `crossGramL2_apply`).
- **Section 3 (Details on the topologies on $\mathcal{H}^\infty_w$, `SAMPTA.tex` lines 247–510)**:
  - Standing assumptions `(1)–(2)` (`IsDualFrame ψ dual` and `HasBoundedCrossGram dual ψ w`),
    weighted row-summability (`HasBoundedCrossGram.summable_row_inv`,
    `HasBoundedCrossGram.tsum_row_inv_le`), the test space $\mathcal{H}^{00}$ (`H00`), its
    norm-density in $\mathcal{H}$ (`dense_H00`), the dual pair $(\mathcal{H}, \mathcal{H}^{00})$
    (`sesqDualPair_dualPairForm`), and existence of a countable Hamel basis of $\mathcal{H}^{00}$
    (`exists_countable_basis_H00`; see `## Formalization Notes`).
  - Distribution co-orbit space $\mathcal{H}_w^\infty \subseteq \overline{\mathcal{H}}$
    (`CoOrbitInfty`), restricted sesquilinear pairing (`coOrbitSesqForm`,
    `coOrbitSesqForm_nondegenerate_left`), coefficient operator $C_{\tilde{\psi}}:
    \mathcal{H}_w^\infty \to \ell_w^\infty$ (Definition 3.1, `coeffOp`), injectivity
    (Proposition 3.2, `coeffOp_injective`), induced norm and linear isometry
    (Corollary 3.3, `coeffOpIsometry`), approximation by norm-bounded sequences in
    $\mathcal{H}_w^\infty \cap \mathcal{H}$ in the $\sigma(\mathcal{H}_w^\infty,
    \mathcal{H}^{00})$-topology (Proposition 3.4, `exists_normBounded_weakStar_tendsto`),
    norm-to-weak* convergence (Theorem 3.5, `tendsto_weakStar_of_tendsto_norm`), and the
    orthonormal basis separation witness on $\ell^2(\mathbb{N})$ (Remark 3.6,
    `remark_3_6_weakStar_not_norm`).
  - Completeness of $\mathcal{H}_w^\infty$: membership $\psi_l \in \mathcal{H}_w^\infty$
    (Lemma 3.7, `frameToCoOrbitInfty`), $\ell^1$-domination for cross-Gram sums (Lemma 3.8,
    `summable_dominator_inner_prod`), restriction of $G_{\tilde{\psi}, \psi}$ to the identity on
    $\mathrm{ran}(C_{\tilde{\psi}})$ (Theorem 3.9, `crossGram_comp_coeffOp`), characterization
    of $\mathrm{ran}(C_{\tilde{\psi}})$ as $\{\alpha \in \ell_w^\infty:
    G_{\tilde{\psi}, \psi} \alpha = \alpha\}$ (Lemma 3.10,
    `mem_range_coeffOp_of_crossGram_fixed`), linear isometric isomorphism
    $\mathcal{H}_w^\infty \simeq_{\mathrm{li}} \{\alpha \in \ell_w^\infty:
    G_{\tilde{\psi}, \psi} \alpha = \alpha\}$ (Theorem 3.11, `coeffOpEquivFixed`), and Banach
    space completeness of $\mathcal{H}_w^\infty$ (Theorem 3.12, `isClosed_fixedSubmodule`,
    `completeSpace_coOrbitInfty`).

## Module Guide

| Module | Paper Section | Key Declarations |
|---|---|---|
| `Papers.arxiv_2502_07378.Preliminaries` | Section 2 (`SAMPTA.tex`, lines 177–200) | `IsPosWeight`, `WeightedLInfty`, `weightedLInftyEquivLp`, `SesqDualPair`, `WeakSigma`, `WeakSigmaCompletion`, `extFunctional`, `extSesqForm`, `extSesqForm_nondegenerate_left` |
| `Papers.arxiv_2502_07378.Frames` | Section 2.2 (`SAMPTA.tex`, lines 201–224) | `IsFrame`, `analysisOp`, `synthesisOp`, `synthesisOp_hasSum`, `frameOp`, `frameOpEquiv`, `canonicalDualFrame`, `frame_reconstruction_left`, `frame_reconstruction_right`, `IsDualFrame`, `crossGramL2` |
| `Papers.arxiv_2502_07378.CoOrbitInfty` | Section 3 (`SAMPTA.tex`, lines 247–510) | `HasBoundedCrossGram`, `H00`, `dense_H00`, `exists_countable_basis_H00`, `CoOrbitInfty`, `coeffOp`, `coeffOp_injective`, `coeffOpIsometry`, `exists_normBounded_weakStar_tendsto`, `tendsto_weakStar_of_tendsto_norm`, `frameToCoOrbitInfty`, `summable_dominator_inner_prod`, `crossGram_comp_coeffOp`, `mem_range_coeffOp_of_crossGram_fixed`, `coeffOpEquivFixed`, `completeSpace_coOrbitInfty` |
| `Papers.arxiv_2502_07378.Examples` | Remark 3.6 (`SAMPTA.tex`, lines 341–344) & Section 3 line 258 | `stdBasis`, `isDualFrame_stdBasis`, `hasBoundedCrossGram_stdBasis`, `remark_3_6_weakStar_not_norm`, `redundantFrame`, `not_linearIndependent_redundantFrame` |
| `Papers.arxiv_2502_07378` | Root export | Re-exports all four modules above |

## Formalization Notes

### 1. Linear Independence of the Dual Frame in $\mathcal{H}^{00}$ (`SAMPTA.tex`, Section 3, line 258)

- **Source location**: `SAMPTA.tex` (`arXiv:2502.07378v1`, submitted
  2025-02-11), Section 3, line 258:
  > *"Now let $\mathcal{H}^{00}:= \mathrm{span}(\tilde{\psi}_k)_{k \in X} =
  > D_{\tilde{\psi}}(c_{00})$. ... Note, that the dual frame $\tilde{\psi}$ is a countable Hamel
  > basis for $\mathcal{H}^{00}$."*
- **Note**: A general frame $(\psi_k)_{k \in X}$ and its dual frame
  $(\tilde{\psi}_k)_{k \in X}$ are allowed to be overcomplete (redundant), in which case the family
  $(\tilde{\psi}_k)_{k \in X}$ is linearly dependent and therefore is not a Hamel basis of
  $\mathcal{H}^{00}$ (though a countable subset of $\{\tilde{\psi}_k : k \in X\}$ always forms a
  countable Hamel basis of $\mathcal{H}^{00}$, which suffices for the metrizability of
  $\sigma(\mathcal{H}, \mathcal{H}^{00})$).
- **Lean counterexample**: In `Papers/arxiv_2502_07378/Examples.lean`, consider
  $\mathcal{H} = \mathbb{C}$, $X = \mathrm{Fin} 2$, unit weight $w(k) = 1$, and the tight
  redundant frame $\psi_0 = \psi_1 = \tilde{\psi}_0 = \tilde{\psi}_1 = 1/\sqrt{2}$
  (`redundantFrame`). The theorems `isDualFrame_redundantFrame` and
  `hasBoundedCrossGram_redundantFrame` verify both standing assumptions `(1)–(2)` of Section 3,
  while `not_linearIndependent_redundantFrame` proves `¬ LinearIndependent ℂ redundantFrame`.
- **Formalized statement**: In `Papers/arxiv_2502_07378/CoOrbitInfty.lean`,
  `exists_countable_basis_H00` proves that for any countable index set $X$ and any family
  $(\tilde{\psi}_k)_{k \in X}$, there exists a countable subset $s \subseteq
  \mathrm{range}(\tilde{\psi})$ forming a Hamel basis of $\mathcal{H}^{00}$.

## Source & Attribution

- **Title**: *Details on the distribution co-orbit space $\mathcal{H}^{\infty}_w$*
- **Author(s)**: Nikolas Hauschka, Peter Balazs, Lukas Köhldorfer
- **Copyright**: Copyright © 2025 Nikolas Hauschka, Peter Balazs, Lukas Köhldorfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07378 (`arXiv:2502.07378v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

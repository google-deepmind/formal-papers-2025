# Extensions of Operator-Valued Kernels on $\mathbb{F}^{+}_{d}$

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of James Tian, *Extensions of Operator-Valued Kernels on $\mathbb{F}^{+}_{d}$* (`arXiv:2510.10935v3`).

## Formalization Notes

Checked against `arXiv:2510.10935v3`. All main statements and proofs in Sections 1–4 are formalized faithfully with no mathematical discrepancies against this version; the following minor formalization conventions and generalizations are noted:

1. **Projection-based compressed shift construction (Lemma 2.2 and Theorem 3.1)**:
   In `arXiv:2510.10935v3`, Lemma 2.2 defines the operators $C_i$ on the algebraic span $D_{N-2} = \mathrm{span}\{V_\alpha u : \alpha \in \Lambda_{N-2},\, u \in H\}$, extends them by continuity to $H_K^{(N-2)}$, and sets $B_i := C_i P_{N-2} \in \mathcal{L}(H_K^{(N-1)})$. The Lean formalization follows this exact construction via `interiorShiftOnDouble` and `interiorShift` in [`KolmogorovModel.lean`](Papers/arxiv_2510_10935/KolmogorovModel.lean). As a self-contained remark, `piecewise_interiorShift_not_well_defined` in [`KolmogorovModel.lean`](Papers/arxiv_2510_10935/KolmogorovModel.lean) illustrates why this projection-based construction is necessary rather than defining $B_i$ piecewise on generators of $D_{N-1}$.

2. **Explicit $N \ge 1$ convention in Theorems 3.1 and 3.2**:
   Theorems 3.1 and 3.2 implicitly assume $N \ge 1$ so that the empty word $\emptyset$ belongs to the interior $\Lambda_{N-1}$ and $V_\emptyset \in H_K^{(N-1)}$. The Lean statements (`exists_interiorExtension_with_cuntzToeplitz`, `nonempty_interiorExtensions`, `exists_boundaryExtension_with_cuntzToeplitz`, `nonempty_boundaryExtensions`) make this standing convention explicit via `(hN : 1 ≤ N)`. For $N = 1$, `doubleInteriorWords d 1 = ∅` matches the paper's convention $\Lambda_{-1} = \emptyset$, $H_K^{(-1)} = \{0\}$.

3. **Minor generalizations**:
   - In Lemma 2.2 and Corollary 2.3, `interiorShiftOnDouble`, `interiorShift`, `isColumnContraction_interiorShift`, `interiorDensity`, and `shiftedKernel_eq_interiorCanonVec_adjoint_comp_interiorDensity` assume shift dominance only on $\Lambda_{N-2}$ (`IsShiftDominatedOn (doubleInteriorWords d N) K`), slightly generalizing the paper's hypothesis $K_\Sigma \le K$ on $\Lambda_{N-1}$.
   - In Theorem 3.2, `exists_boundaryExtension_with_cuntzToeplitz` and `nonempty_boundaryExtensions` omit the redundant hypothesis $K_\Sigma \le K$ on $\Lambda_{N-1}$ because it follows automatically from shift consistency (`isShiftDominatedOn_of_isShiftConsistent`).
   - In Lemma 3.4, `hausdorffKernel` and its positive-definiteness and shift-dominance theorems are formalized for an arbitrary complex Hilbert space $H$, specializing to the scalar case $H = \mathbb{C}$.

## Source & Attribution

- **Title**: *Extensions of Operator-Valued Kernels on $\mathbb{F}^{+}_{d}$*
- **Author(s)**: James Tian
- **Copyright**: Copyright © 2025 James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10935v3 (`arXiv:2510.10935v3`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Version

- **Source version**: `arXiv:2510.10935v3`.
- **Mathematical scope**: Covers all compiled mathematical statements in Sections 1–4 of `arXiv:2510.10935v3` for bounded linear operator-valued kernels $K : \Lambda_N \times \Lambda_N \to \mathcal{L}(H)$ on an arbitrary complex Hilbert space $H$:
  - Section 2: Problem (E1)–(E3), Definition 2.1 ($E_{\mathrm{int}}(K)$ and $E_{\mathrm{bd}}(K)$), Lemma 2.2, Corollary 2.3, Definition 2.4, and Remark 2.5.
  - Section 3: Theorem 3.1, Theorem 3.2, Remark 3.3, and Lemma 3.4.
  - Section 4: Example 4.1, Remark 4.2, and Example 4.3.
- **Axioms & supporting theorems**: Verified in Lean 4 with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no extra axioms. In particular, the multivariable Frazho–Bunce–Popescu isometric dilation theorem is proved in [`PaperLib/Analysis/OperatorDilation/RowContraction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OperatorDilation/RowContraction.lean) (`OperatorDilation.frazhoBuncePopescu_dilation`), and the classical Hausdorff moment theorem is imported via `PaperLib.Analysis.CompletelyMonotone.HausdorffMoment`.

## Module Map

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Supporting multivariable dilation theory | [`PaperLib/Analysis/OperatorDilation/RowContraction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OperatorDilation/RowContraction.lean) | `IsColumnContraction`, `IsRowIsometry`, `wordOp`, `RowDilationSpace`, `frazhoBuncePopescu_dilation`, `isColumnContraction_of_isRowIsometry_coextension` |
| Section 2: free monoid, p.d. kernels, $K_\Sigma \le K$, Def. 2.1 | [`Preliminaries.lean`](Papers/arxiv_2510_10935/Preliminaries.lean) | `FreeWord`, `ballWords`, `interiorWords`, `doubleInteriorWords`, `sphereWords`, `IsPosDefKernelOn`, `IsPosDefKernel`, `isPosDefKernelOn_iff_matrixPosSemidef`, `shiftedKernel`, `IsShiftDominatedOn`, `IsInteriorExtension`, `IsBoundaryExtension`, `interiorExtensions`, `boundaryExtensions` |
| Section 2: Lemma 2.2, Cor. 2.3, Def. 2.4, Rem. 2.5 | [`KolmogorovModel.lean`](Papers/arxiv_2510_10935/KolmogorovModel.lean) | `KolmogorovSpace`, `canonVec`, `interiorSpace`, `doubleInteriorSpace`, `doubleInteriorProj`, `interiorShiftOnDouble`, `interiorShift`, `isColumnContraction_interiorShift`, `interiorDensity`, `shiftedKernel_eq_interiorCanonVec_adjoint_comp_interiorDensity`, `IsShiftConsistentFor`, `IsShiftConsistent`, `isShiftDominatedOn_of_isShiftConsistent`, `interior_step_of_interior_boundary_pairing`, `eq_of_interior_boundary_pairing`, `doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity`, `piecewise_interiorShift_not_well_defined` |
| Section 3: Theorem 3.1 and Theorem 3.2 | [`ExtensionTheorems.lean`](Papers/arxiv_2510_10935/ExtensionTheorems.lean) | `cuntzToeplitzKernel`, `HasCuntzToeplitzRealization`, `isPosDefKernel_cuntzToeplitzKernel`, `isInteriorExtension_cuntzToeplitzKernel_of_coextension`, `exists_interiorExtension_with_cuntzToeplitz`, `nonempty_interiorExtensions`, `exists_boundaryExtension_with_cuntzToeplitz`, `nonempty_boundaryExtensions` |
| Section 3: Remark 3.3 and Lemma 3.4 | [`HausdorffMoment.lean`](Papers/arxiv_2510_10935/HausdorffMoment.lean) | `freeWordOneEquivNat`, `freeWordOneMulEquiv`, `hausdorffMoment`, `hausdorffKernel`, `hausdorffKernel_isPosDefKernel`, `hausdorffKernel_isShiftDominated`, `hausdorffKernel_isPosDefKernelOn_ballWords`, `hausdorffKernel_isShiftDominatedOn_interiorWords`, `nonHankelCounterexample`, `nonHankelCounterexample_not_hankel_on_ballWords`, `nonHankelCounterexample_not_hausdorff_interiorExtension`, `mulCoordOp`, `hausdorffEmbed`, `hausdorffKernel_eq_adjoint_embed_comp_mulCoordOp`, `exists_measure_and_selfAdjoint_contraction_of_completelyMonotone_hankel`, `exists_measure_boundaryExtension_of_completelyMonotone_hankel` |
| Section 4: Example 4.1, Remark 4.2, Example 4.3 | [`Examples.lean`](Papers/arxiv_2510_10935/Examples.lean) | `ex1Vec`, `ex1Kernel`, `ex1Kernel_matrix_eq_diagonal`, `shiftedKernel_ex1Kernel_matrix_eq_diagonal`, `ex1Shift`, `sum_adjoint_comp_ex1Shift_eq`, `ex1InteriorEquiv`, `ex1_isShiftConsistent`, `ex1_exists_interiorExtension`, `ex1_exists_boundaryExtension`, `ex1_interiorSpace_eq_top`, `ex2Vec`, `ex2Kernel`, `ex2Kernel_matrix_eq_diagonal`, `shiftedKernel_ex2Kernel_matrix_eq_diagonal`, `ex2_exists_interiorExtension`, `ex2_not_isShiftConsistent`, `ex2_canonVec_not_mem_interiorSpace`, `ex2_interiorSpace_lt_top`, `ex2Kernel_mem_boundaryExtensions` |
| Umbrella re-export | [`../arxiv_2510_10935.lean`](Papers/arxiv_2510_10935/) | Re-exports all five paper submodules (`Papers.arxiv_2510_10935`) |
| Formalization notes | `## Formalization Notes` | Explicit $N \ge 1$ convention and minor generalizations relative to `arXiv:2510.10935v3` |

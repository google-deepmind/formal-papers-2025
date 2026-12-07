# Formalization of *An Isometric Embedding of the $\ell^\infty$ product space of two bounded subspaces of the Gromov-Hausdorff Space into the Gromov-Hausdorff Space* (`arXiv:2502.19746`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All definitions, propositions, theorems, and corollaries of the source preprint are formalized directly without mathematical divergences. All paper-specific declarations are placed in `namespace Papers.arxiv_2502_19746` (with `open GromovHausdorff` for Mathlib and `PaperLib` symbols).

## Source & Attribution

- **Title**: An Isometric Embedding of the $\ell^\infty$ product space of two bounded subspaces of the Gromov-Hausdorff Space into the Gromov-Hausdorff Space
- **Author**: Takuma Byakuno
- **Copyright**: Dedicated to the public domain by the author (2025) via CC0 1.0.
- **Source**: [https://arxiv.org/abs/2502.19746](https://arxiv.org/abs/2502.19746) (`arXiv:2502.19746v1`, 2025-02-26; source file `GHBs2GHBs.tex`)
- **Source Paper License**: [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is made available under CC0 1.0 without warranties of any kind (Section 4(b) of [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2502.19746.lean` and `Papers/arxiv-2502.19746/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, propositions, theorems, corollaries, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all definitions, propositions, theorems, and corollaries of Byakuno (`arXiv:2502.19746`, `GHBs2GHBs.tex`) unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorem axioms and assuming no open conjectures:

1. **Gromov–Hausdorff Preliminaries and Real-Line Embedding (Section 1 & Section 2)**: Relational images $R[A]$ and inverses $R^{-1}$, metric correspondences $\mathrm{GHC}(X, Y)$ and distortion $\mathrm{dis}(R)$, equivalence with Mathlib's `GromovHausdorff.ghDist`, isometry characterization of `GromovHausdorff.GHSpace`, $2$-Lipschitz continuity of diameter (`Papers.arxiv_2502_19746.lipschitzWith_ghDiam`), uniform diameter bounds on bounded subspaces, the diameter subspaces $\mathcal{M}_{\le r}$ (`Papers.arxiv_2502_19746.ghBall`) and $\mathcal{B}(r)$ (`Papers.arxiv_2502_19746.ghSphere`), and the isometric embedding of bounded subsets of $\mathbb{R}$ via $[0, 2\max\{x, 0\}]$.
2. **Sum Space Construction and Theorem 1.3 (Section 1 & Section 3)**: For $r > 0$ and $n \ge 1$, the glued compact metric space $\mathfrak{S}_{r,n}(X) = X_0 \sqcup \bigsqcup_{k=1}^n X_k$ (`Papers.arxiv_2502_19746.GHSumCarrier`), exact diameter $\mathrm{diam}(\mathfrak{S}_{r,n}(X)) = 5rn$, the upper bound via diagonal correspondence gluing, and the four-step rigidity proof on low-distortion correspondences (`dis(R) < 2r`) yielding the isometric embedding $\mathfrak{S}_{r,n} : (\mathcal{M}_{\le r})^n \to \mathcal{B}(5rn)$ (`Papers.arxiv_2502_19746.isometry_ghSumSphere`, `Papers.arxiv_2502_19746.dist_ghSum_eq_sup`), together with the degenerate $n = 0$ case (`Papers.arxiv_2502_19746.exists_isometry_power_ghBall_to_ghSphere`).
3. **Product Corollaries (Corollaries 1.4–1.5) and $\ell^\infty(\mathbb{R}^n)$ Embedding (Proposition 1.2, Section 1 & Section 3)**: Isometric embeddability into `GHSpace` of the $\ell^\infty$ product $\mathcal{X} \times \mathcal{Y}$ of any two bounded subspaces of `GHSpace` (`Papers.arxiv_2502_19746.exists_isometry_prod_to_ghSpace_of_isBounded`), the $\ell^\infty$ product $X \times Y$ of any two GH-embeddable bounded metric spaces (`Papers.arxiv_2502_19746.exists_isometry_prod_to_ghSpace_of_isometry`), and all bounded subsets of $\ell^\infty(\mathbb{R}^n)$ (`Papers.arxiv_2502_19746.exists_isometry_to_ghSpace_of_isBounded_chebyshev` and `exists_isometry_to_ghSpace_of_isBounded_piLpTop`) via induction on $n$ from the real-line case, alongside concrete non-degenerate witnesses on `ghBall 1` and `ghBall 2`. (Section 1's open Problem 1.1 asking whether all compact metric spaces embed into $\mathcal{M}$ is noted as background context rather than a theorem.)

## Module Structure & Source Correspondence

| Module | Source Location (`GHBs2GHBs.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2502.19746/Preliminaries.lean`](Papers/arxiv_2502_19746/Preliminaries.lean) | §1 (lines 113–118, 138–142, 162), §2 (lines 165–206) | `Papers.arxiv_2502_19746.relImage`, `relInv`, `ghSpace_characterization`, `ghDiam`, `lipschitzWith_ghDiam`, `ghBall`, `ghSphere`, `ghDist_Icc_zero_eq`, `exists_isometry_to_ghSpace_of_isBounded_real` |
| [`Papers/arxiv-2502.19746/SumSpace.lean`](Papers/arxiv_2502_19746/SumSpace.lean) | §2 (lines 204–206), §3 (lines 212–262) | `Papers.arxiv_2502_19746.GHSumCarrier`, `ghSum`, `diam_univ_ghSumCarrier`, `ghDiam_ghSum`, `ghSumSphere`, `dist_ghSum_le` |
| [`Papers/arxiv-2502.19746/Rigidity.lean`](Papers/arxiv_2502_19746/Rigidity.lean) | §1 Theorem 1.3 (lines 136–150), §3 Steps 1–4 (lines 264–405) | `Papers.arxiv_2502_19746.ghSumBaseMap`, `ghSumBlockPerm`, `ghSumBlockPerm_eq_one`, `ghSumBlockSlice`, `dist_le_dist_ghSum`, `dist_ghSum_eq_sup`, `isometry_ghSumSphere`, `exists_isometry_power_ghBall_to_ghSphere` |
| [`Papers/arxiv-2502.19746/Corollaries.lean`](Papers/arxiv_2502_19746/Corollaries.lean) | §1 Proposition 1.2 (lines 130–133, 162), Corollaries 1.4–1.5 (lines 152–161), §3 (lines 407–414) | `Papers.arxiv_2502_19746.exists_isometry_prod_to_ghSphere_of_isBounded`, `exists_isometry_prod_to_ghSpace_of_isBounded`, `exists_isometry_prod_to_ghSpace_of_isometry`, `exists_isometry_to_ghSpace_of_isBounded_chebyshev`, `exists_isometry_to_ghSpace_of_isBounded_piLpTop`, `dist_ghSum_unit_Icc_witness` |
| [`Papers/arxiv-2502.19746.lean`](Papers/arxiv_2502_19746/) | Paper umbrella re-exporting all modules | Re-exports all modules above |

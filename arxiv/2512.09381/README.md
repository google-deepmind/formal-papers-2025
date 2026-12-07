# Finite axiomatization of $\mathbf{GL}\times\mathbf{S5}$ and $\mathbf{Grz}\times\mathbf{S5}$

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Finite axiomatization of $\textbf{GL}\times\textbf{S5}$ and $\textbf{Grz}\times\textbf{S5}$*
- **Author(s)**: Guram Bezhanishvili, Mashiath Khan
- **Copyright**: Copyright © 2025 Guram Bezhanishvili, Mashiath Khan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09381 (`arXiv:2512.09381v4`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the entire mathematical content of Bezhanishvili and Khan (`arXiv:2512.09381v4`, Sections 2–5) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms. All declarations live inside `namespace Papers.arxiv_2512_09381` and are re-exported by `Papers/arxiv_2512_09381.lean`.

In particular, the formalization proves from first principles:

1. **Product logics, monadic modal logics, and Casari correspondence** (Sections 2–3): products with $\mathbf{S5}$, left/right commutativity, depth and finite-depth formulas $bd_n$, clean clusters, the Casari correspondence on $\mathbf{MGrz}$-frames, and failure of product matching for $\mathbf{Grz}$ and $\mathbf{Grz}[n]$ ($n \ge 2$).
2. **Horn axiomatizability, local tabularity, and finite-depth axiomatizations** (Section 3): Fine's canonicity on canonical 2-frames via $\aleph_0$-saturated elementary extensions, product matching for Horn axiomatizable unimodal logics ($\mathbf{L} \times \mathbf{S5} = [\mathbf{L}, \mathbf{S5}]$, including $\mathbf{K}, \mathbf{K4}, \mathbf{S4}, \mathbf{S5}, \mathbf{GL}[n]$), local tabularity of $\mathbf{MGrz}[n]$ and $\mathbf{MGL}[n]$ via uniform finite p-morphic images, finite-depth splitting translations, and $\mathbf{Grz}[n] \times \mathbf{S5} = \mathbf{M}^+\mathbf{GrzB}[n]$ for all $n \ge 1$.
3. **Selective filtration with bounded depth** (Section 4): canonical model construction, Fine–Esakia maximality and strong maximality, selective filtration for $\mathbf{MGrz}$, $\mathbf{MGrzB}$, $\mathbf{M}^+\mathbf{GrzB}$, and $\mathbf{MGLB}$, Truth Lemmas, $E$-skeleton poset and chain bounds, and uniform depth bounds $2^{2|S|+1}$ (for $\mathbf{MGrzB}$) and $2^{|S|+1}$ (for $\mathbf{M}^+\mathbf{GrzB}$ and $\mathbf{MGLB}$).
4. **Finite model property, decidability, main axiomatizations, and one-variable fragments** (Section 5): FMP for $\mathbf{MGrzB}$, $\mathbf{M}^+\mathbf{GrzB}$, and $\mathbf{MGLB}$; computable (and primitive recursive / `ComputablePred`) decidability of all three logics; finite axiomatizations $\mathbf{GL} \times \mathbf{S5} = \mathbf{MGLB}$ and $\mathbf{Grz} \times \mathbf{S5} = \mathbf{M}^+\mathbf{GrzB}$; faithful splitting embedding $\mathbf{M}^+\mathbf{GrzB} \hookrightarrow \mathbf{MGLB}$; Kripke bundle semantics for full first-order modal logic and the Wajsberg translation criterion; and one-variable fragment axiomatizations of $\mathbf{Q}^+\mathbf{GrzB}$, $\mathbf{QGLB}$, $\mathbf{Q}^+\mathbf{GrzB}[n]$, and $\mathbf{QGLB}[n]$.

## Section-to-Module Map

| Paper section | Lean module(s) | Key results |
|:--- |:--- |:--- |
| Section 2 (`Preliminaries`) | `Syntax.lean`, `Frames.lean`, `Semantics.lean` | `Formula`, `TwoFrame`, `KripkeFrame.prod`, `productLogic`, `IsProductMatching`, `monadicExt`, `monadicBarcanExt`, `DepthLe`, `validOnFrame_bd_iff` |
| Section 3 (`Axiomatizing Grz[n] x S5`) | `Frames.lean`, `Semantics.lean`, `FiniteDepthCompleteness.lean`, `LocalTabularity.lean`, `ProductUnraveling.lean`, `HornProductMatching.lean` | `validOnFrame_casariFormula_iff`, `not_isProductMatching_grz`, `isProductMatching_horn`, `isProductMatching_gl_withDepth`, `isLocallyTabular_mgrz_withDepth`, `isLocallyTabular_mgl_withDepth`, `mem_mplusgrzb_withDepth_iff_splitTrans`, `productLogic_grz_withDepth_eq_mplusgrzb` |
| Section 4 (`Selective filtration`) | `CanonicalModel.lean`, `SelectiveFiltrationSteps.lean`, `SelectiveFiltration.lean`, `SelectiveFiltrationMGrz.lean`, `SelectiveFiltrationGL.lean` | `exists_canonicalQ_mem_smaxSet`, `exists_horzWitness`, `exists_vertWitness`, `exists_lCommWitness`, `exists_rCommWitness`, `mgrz_selectiveFiltration_finite`, `sfFrame_truthLemma`, `sfFrame_skeleton_chain_le`, `sfFrame_cluster_chain_le`, `sfFrame_depthLe`, `sfGLFrame_truthLemma`, `sfGLFrame_depthLe` |
| Section 5 (`FMP and axiomatization`) | `FmpDecidability.lean`, `PredicateBundles.lean`, `MainTheorems.lean` | `hasFMP_mgrzb`, `hasFMP_mplusgrzb`, `hasFMP_mglb`, `decidablePred_mgrzb`, `computablePred_derives_mgrzb`, `isProductMatching_gl`, `productLogic_grz_eq_mplusgrzb`, `mem_mplusgrzb_iff_splitTrans_mem_mglb`, `validOnFrame_iff_validOnBundle_wajsbergTrans`, `axiomatizesOneVarFragment_of_criterion`, `axiomatizesOneVarFragment_mplusgrzb_qPlusGrzB`, `axiomatizesOneVarFragment_mglb_qGLB`, `axiomatizesOneVarFragment_mplusgrzb_withDepth`, `axiomatizesOneVarFragment_mglb_withDepth` |

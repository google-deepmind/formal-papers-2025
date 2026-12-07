# The Permutation Dimension of the Klein 4-Group (`arXiv:2507.11469`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The permutation dimension of the Klein 4-group*
- **Author(s)**: Henry Harman
- **Copyright**: Copyright © 2026 Henry Harman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11469 (`arXiv:2507.11469v2`); DOI: https://doi.org/10.1007/s10468-026-10424-2; Algebras and Representation Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2507_11469` are formalized in Lean 4 (`v4.36.0`) and proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or axiomatized external theorems.

The formalization covers every compiled definition, construction, lemma, proposition, theorem, corollary, and proof in `Klein_ppdim.tex` (Sections 1–4):

- **Permutation dimension & general bounds (Sections 1 and 3.B)**: `IsPermModule`, `PermResolution`, `ppdim`, `HasPermDimLE`, `globalPpdim`, Maschke's vanishing theorem `globalPpdim_eq_zero_of_neZero_card`, and subadditivity on finite products/direct sums (`ppdim_pi_le`, `ppdim_directSum_le`).
- **Structure of `k[V₄]` in characteristic `2` (Section 2.A)**: isomorphism `k[G] ≃ₐ k[a,b]/⟨a², b²⟩` (`kleinTruncatedAlgEquiv`), local Artinian Frobenius properties, coincidence of projective, injective, and free modules, uniqueness of the simple module `k` and projective indecomposable `k[G]`.
- **Indecomposable modules & Kronecker pencil classification (Section 2.B)**: explicit constructions, indecomposability, and pairwise non-isomorphism of `TrivialMod`, `RegMod`, `MMod n` (`M_{2n+1}`), `WMod n` (`W_{2n+1}`), `EPolyMod f n` (`E_{f,n}`), and `EInfMod n` (`E_{∞,n}`), together with completeness and irredundancy (`thm_class_complete_irredundant`) over arbitrary fields of characteristic `2`, and finite-dimensional Krull–Schmidt decomposition (`klein_finiteDim_directSum_indec`).
- **Duality, Heller shifts, and dimension `0` and `1` (Sections 2.C–2.E, 3.A)**: `k`-linear duals (`lem:dual`), Nakayama/essential-surjection head criterion (`kleinHeadMkQ_isEssentialSurjection`), explicit Heller shifts `Ω`, the 5 indecomposable permutation modules (`dim0_classification`, `isPermModule_iff_directSum_dim0`), and explicit length-`1` resolutions (`DimensionOneResolutions`).
- **Global upper bound & minimality (Sections 3.B, 4.A–4.C, 1)**: explicit length-`2` resolutions yielding `globalPpdim_le_two`, classification of indecomposable submodules of projective-free permutation modules (`thm_pfsub_indec` / `thm_pfsub`), cokernel computations (`coker_et_ePolyMod`, `coker_einf_eInfMod`, `coker_et1_ePolyMod`, `coker_*_wMod`), Heller-shift short exact sequences (`lem_essPerm`, `lem_snake`, `cor_SES`), minimality (`thm_ppdim2_*`), `thm_glppdim` (`globalPpdim k G = 2`), `ppdim_eq_one_iff_isDimOneIndec`, `thm_main`, and the closing remark `rem_open_no_dim_two`.

**External background note**: In Section 1 of the source paper, Walsh's theorem `ppdim_k(C_p) = p - 2` (`arXiv:2504.11841`) is cited purely as motivational background for prime cyclic groups, and Balmer–Gallauer's theorem (`Duke Math. J.`, 2023) is cited for general finite groups; neither external result is formalized here, as finite permutation dimension (`≤ 2`) for `k[V₄]` is proved directly and unconditionally via explicit resolutions.

## Canonical Upstream Dependencies

The formalization builds on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `Mathlib.GroupTheory.SpecificGroups.KleinFour` (`IsKleinFour`), `Mathlib.RepresentationTheory.{Basic,FDRep}`, `Mathlib.Algebra.Polynomial.Module.AEval`
- `TauCeti.RepresentationTheory.{AsModule,OfModule,Maschke,FDRep.Basic}`, `TauCeti.RingTheory.KrullSchmidt.{Indecomposable,DirectSum}`, `TauCeti.Algebra.Module.{Projective.Top,ProjectiveCover.Basic,ProjectiveCover.Existence,Injective.Frobenius,Dual.Indecomposable}`
- `PaperLib.RepresentationTheory.Modular.PPermutation.Basic` (`MulAction.IsPPermutationModule`), `PaperLib.LinearAlgebra.Projective.Kaplansky`, `PaperLib.RepresentationTheory.FDRep.Frobenius`, `PaperLib.RingTheory.Semiartinian.Basic`

## Module Map

- [Papers/arxiv_2507_11469.lean](Papers/arxiv_2507_11469/) — root umbrella module exporting all 17 submodules.
- [PermDimension.lean](Papers/arxiv_2507_11469/PermDimension.lean) — `IsPermModule`, `PermResolution`, `ppdim`, `HasPermDimLE`, `globalPpdim`, Maschke vanishing, product bound.
- [KleinAlgebra.lean](Papers/arxiv_2507_11469/KleinAlgebra.lean) — `k[V₄] ≃ₐ k[a,b]/⟨a², b²⟩`, local Artinian Frobenius properties, simple and projective indecomposable characterizations.
- [Indecomposables.lean](Papers/arxiv_2507_11469/Indecomposables.lean) — `TrivialMod`, `RegMod`, `MMod`, socles, and indecomposability via local endomorphism rings.
- [WIndecomposables.lean](Papers/arxiv_2507_11469/WIndecomposables.lean) — `WMod`, socle dimension, and indecomposability.
- [EvenIndecomposables.lean](Papers/arxiv_2507_11469/EvenIndecomposables.lean) — `EPolyMod`, `EMod`, `EInfMod`, equivalence `E_{∞,n} ≃ E_{t,n}` up to generator swap, and indecomposability.
- [IndecIrredundancy.lean](Papers/arxiv_2507_11469/IndecIrredundancy.lean) — pairwise non-isomorphism across all six indecomposable families.
- [Duality.lean](Papers/arxiv_2507_11469/Duality.lean) — `k`-linear dual modules and duality involutions on indecomposables.
- [PermutationDimZero.lean](Papers/arxiv_2507_11469/PermutationDimZero.lean) — Hom-specification criteria and classification of indecomposable permutation modules (`dim0_classification`).
- [HellerShifts.lean](Papers/arxiv_2507_11469/HellerShifts.lean) — essential surjections, Nakayama/head criterion, projective covers, and explicit Heller shifts `Ω`.
- [DimensionOneResolutions.lean](Papers/arxiv_2507_11469/DimensionOneResolutions.lean) — self-duality of permutation modules (`isPermModule_dualEquivSelf`) and explicit dimension-one resolutions (`IsDimOneIndec`).
- [PencilSplitting.lean](Papers/arxiv_2507_11469/PencilSplitting.lean) — Kronecker pencil splitting (Cases 1, 2, 3a, and duality reduction).
- [PencilsAndClassification.lean](Papers/arxiv_2507_11469/PencilsAndClassification.lean) — completion of the Kronecker pencil classification (`thm_class_complete_irredundant`) and finite-dimensional Krull–Schmidt decomposition.
- [GlobalDimBound.lean](Papers/arxiv_2507_11469/GlobalDimBound.lean) — direct-sum bound, explicit length-`2` resolutions, and `globalPpdim_le_two`.
- [ProjFreeSubmodules.lean](Papers/arxiv_2507_11469/ProjFreeSubmodules.lean) — projective-free permutation modules, kernel-sum calculations, `thm_pfsub`, and `M₃`/`M₅` embeddings.
- [Cokernels.lean](Papers/arxiv_2507_11469/Cokernels.lean) — submodule exclusions, unique socle-line inclusions, and cokernel equivalences in `E_{t,n}`, `E_{t+1,n}`, `E_{∞,n}`, and `W_{2n+1}`.
- [EssentialAndSnake.lean](Papers/arxiv_2507_11469/EssentialAndSnake.lean) — essential permutation covers (`lem_essPerm`), snake lemma on projective covers (`lem_snake`), and Heller-shift short exact sequences (`cor_SES`).
- [MinimalityAndMain.lean](Papers/arxiv_2507_11469/MinimalityAndMain.lean) — minimality theorems (`thm_ppdim2_*`), `thm_glppdim`, `ppdim_eq_one_iff_isDimOneIndec`, `thm_main`, and `rem_open_no_dim_two`.

## Verification

- Built and checked in Lean 4 (`v4.36.0`) via `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2507_11469'`, and `lake exe axioms --module 'Papers.arxiv_2507_11469'`.
- See `## Formalization Notes` for source statement notes (`None.`).

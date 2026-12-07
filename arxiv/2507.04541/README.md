# Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oksana Bezushchak and Iryna Kashuba, *"Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables"* (`arXiv:2507.04541`).

## Source & Attribution

- **Title**: *Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables*
- **Author(s)**: Oksana Bezushchak, Iryna Kashuba
- **Copyright**: Copyright © 2025 Oksana Bezushchak, Iryna Kashuba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04541 (`arXiv:2507.04541v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, corollary, and theorem of `new_paper1-3.tex` (`arXiv:2507.04541`) is formalized in `namespace Papers.arxiv_2507_04541` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the two open automorphism conjectures of Section 6 defined as explicit `Prop` predicates (`BezushchakKashubaWInfAutomorphismConjecture` and `BezushchakKashubaWXAutomorphismConjecture`).

Countably many polynomial variables are indexed by `ℕ` (`0`-based: `x_0, x_1, ...` rather than `1`-based `x_1, x_2, ...`), so the `n`-variable Lie subalgebras `Wn F n` and `slN F n` use `Finset.range n` (`Fin n`), yielding an isomorphic presentation of the entire ascending hierarchy.

## Main Theorems

| Paper reference | Lean declaration | Statement |
|:--- |:--- |:--- |
| Theorem 1 | `theo1_derivations_wInf` | Every derivation `d : LieDerivation F (WInf F) (WInf F)` is the restriction of `x ↦ ⁅x, a⁆` for some `a : WFin F`. |
| Theorem 2 | `theo2_derivations_wFin` | Every derivation `d : LieDerivation F (WFin F) (WFin F)` is inner (`∃ a : WFin F, inner a = d`). |
| Theorem 3 | `theo3_derivations_wX` | Every derivation `d : LieDerivation F (WX F) (WX F)` is inner (`∃ a : WX F, inner a = d`). |
| Conjecture 1 (Sec. 6) | `BezushchakKashubaWInfAutomorphismConjecture` | Open conjecture: every Lie automorphism of `WInf F` (`CharZero F`) is conjugation by some `φ : AutFinPolyX F`. |
| Conjecture 2 (Sec. 6) | `BezushchakKashubaWXAutomorphismConjecture` | Open conjecture: every Lie automorphism of `WX F` (`CharZero F`) is conjugation by some `φ : PolyX F ≃ₐ[F] PolyX F`. |

## Module Map

### Paper Modules (`Papers/arxiv_2507_04541/`)

- [`Defs.lean`](Papers/arxiv_2507_04541/Defs.lean): Polynomial ring `PolyX`, formal power series `SeriesX`, derivation Lie algebra `WX`, subalgebras `Wn`, `WInf`, `WFin`, `glInf`, `slN`, `slInf`, isomorphism `slEquivSlN`, formal module `Wtilde`, canonical embeddings `toWtilde`, `WtildeX`, `WtildeFin`, `eulerVec`, and fundamental commutator equations.
- [`SlInfModules.lean`](Papers/arxiv_2507_04541/SlInfModules.lean): Lemma 1 (`lemma1_cartesianSum_isLocallyFinite`), homogeneous degree submodules `WtildeDeg`, Lemma 2 (`lemma2_slN_isLocallyFinite`), Corollary 1 (`cor1_slInf_isLocallyFinite`), Lemma 3 (`lemma3_slN_centralizer`), Corollary 2 (`cor2_slInf_centralizer`), and vanishing of first cohomology in Lemmas 4–6 (`lemma4_firstCohomology_slN_eq_zero`, `lemma5_firstCohomology_slInf_deg_eq_zero`, `lemma6_firstCohomology_slInf_eq_zero`).
- [`DerivationsWX.lean`](Papers/arxiv_2507_04541/DerivationsWX.lean): Lemma 12 (`lemma12_preserves_compl_subalgebra`), formal antiderivative `antiderivVar`, Lemma 13 (`lemma13_preserves_divisibility`), reduction step `theo3_of_restrict_wInf_inner`, subgroup `AutFinPolyX`, conjugation automorphisms `conjWX` and `conjWInf`, and Section 6 automorphism conjectures.
- [`DerivationsWInf.lean`](Papers/arxiv_2507_04541/DerivationsWInf.lean): Lemma 7 (`lemma7_slInf_maps_into_wtildeX`), Lie subalgebra `LSub`, Lemma 8 (`lemma8_firstCohomology_lSub_eq_zero`), Lemma 9 (`lemma9_slInf_maps_into_wtildeFin`), Lemma 10 (`lemma10_eq_zero_of_restrict_lSub_eq_zero`), Theorem 1 (`theo1_derivations_wInf`), Lemma 11 (`lemma11_centralizer_wInf_in_wtilde`), Theorem 2 (`theo2_derivations_wFin`), and Theorem 3 (`theo3_derivations_wX`).
- [`Cohomology.lean`](Papers/arxiv_2507_04541/Cohomology.lean): Chevalley–Eilenberg `firstCohomology` vanishing forms (`lemma4_firstCohomology_slN_subsingleton`, `lemma5_firstCohomology_slInf_deg_subsingleton`, `lemma6_firstCohomology_slInf_subsingleton`, `lemma8_firstCohomology_lSub_subsingleton`), subalgebra characterizations (`slInf_eq_derived_glInf`, `lSub_toSubmodule_eq_sup`, `lemma10_eq_zero_of_vanish_partial_and_glInf`), strict hierarchy `wInf_lt_wFin` and `wFin_lt_wX`, outer derivation witness `exists_outer_derivation_wInf`, and `swap01_mem_autFinPolyX`.

### Reusable Library Extensions (`PaperLib/Algebra/Lie/`)

- `PaperLib.Algebra.Lie.SpecialLinear.KillingForm`: Nondegeneracy (`killingForm_sl_nondegenerate_of_isUnit`) and the Killing property (`isKilling_sl_of_isUnit`, `isKilling_sl`) for `LieAlgebra.SpecialLinear.sl n R`, built on `PaperLib.Algebra.Lie.DynkinIndex`.
- `PaperLib.Algebra.Lie.OuterDerivation.LocallyFinite`: `LieModule.IsLocallyFinite`, PBW polynomial-annihilation criterion, products/direct sums of finitely many finite-dimensional module types, and ascending-chain closure.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`.

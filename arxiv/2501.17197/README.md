# A Classification of the Isomorphism Types of Indecomposable and Simple Modules that Refines the Green Theory in Finite Group Modular Representation Theory

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Classification of the Isomorphism Types of Indecomposable and Simple Modules that Refines the Green Theory in Finite Group Modular Representation Theory*
- **Author(s)**: Morton E. Harris
- **Copyright**: Copyright © 2026 Morton E. Harris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17197 (`arXiv:2501.17197v5`, `equivalence.tex`); arXiv math.RT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Namespace**: `Papers.arxiv_2501_17197`

## Formalization Notes

None.

## Overview

This formalization covers all definitions, properties, propositions, theorems, and remarks of
Morton E. Harris's paper refining Green theory for finitely generated indecomposable and simple
`KG`-modules in prime characteristic `p`.

Let `G` be a finite group, `Φ` a field of prime characteristic `p`, `F = primeSubfield Φ` its prime
subfield of order `p`, and `Δ` the family of finite subfields of `Φ`. For each subfield `K ≤ Φ`,
let `ITI(KG)` and `ITS(KG)` denote the sets of isomorphism classes of finite-dimensional
indecomposable and simple `KG`-modules (modeled on Mathlib's `Rep K G` with `[Module.Finite K M]`,
`CategoryTheory.Indecomposable`, and `CategoryTheory.Simple`). For `W ∈ ITI(FG)`, the associated
family `ℰ(W)` consists of all pairs `(K, V)` with `K ∈ Δ` and `V ∈ ITI(KG)` such that `V` is a
direct summand of `W ⊗_F K`.

When `Φ = F̄` is an algebraic closure of `F`, the main theorems construct canonical surjections
`Γ : ITI(ΦG) → ITI(FG)` and `Σ : ITS(ΦG) → ITS(FG)` partitioning `ITI(ΦG)` and `ITS(ΦG)` into
disjoint nonempty fibers whose members share Green vertices, sources (up to normalizer conjugation
and base change), and Green correspondents, and yield the cardinality formula
`|ITS(ΦG)| = ∑_{W ∈ ITS(FG)} |Σ⁻¹(W)|`.

## Module Map

| Module | Paper Items | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2501_17197/Defs.lean) | Setup, `ITI`, `ITS`, `I(Ω(G))`, `↑`, `ℰ(W)`, twisting, Green invariants on `ITI` | `primeSubfield`, `repBaseChange`, `repRestrictScalars`, `repAutTwist`, `ITI`, `ITS`, `ITI.autTwist`, `IΩ`, `Uparrow`, `ESet` |
| [`GaloisDecomp.lean`](Papers/arxiv_2501_17197/GaloisDecomp.lean) | Galois-orbit decomposition, semisimplicity, relative projectivity & Green source/correspondent base change | `repRestrictScalarsBaseChangeIso`, `repAutTwistBaseChangeIso`, `repBaseChangeRestrictScalarsIso`, `simple_of_retract_repRestrictScalars_of_simple`, `isSemisimple_repBaseChange_of_simple_of_isGalois`, `simple_of_retract_repBaseChange_of_simple`, `exists_normalizerConj_retract_baseChange_source`, `retract_baseChange_greenCorrespondent` |
| [`Descent.lean`](Papers/arxiv_2501_17197/Descent.lean) | Property **(1)**, finite-subfield descent, **Theorem 2**, retract/iso descent | `finite_subfield_closure_of_isAlgebraic`, `exists_finite_subfield_descent_of_isRelProjective`, `theorem2_finite_field_descent_rep`, `theorem2_finite_field_descent`, `exists_finite_subfield_retract_descent`, `exists_finite_subfield_iso_descent` |
| [`BasicProperties.lean`](Papers/arxiv_2501_17197/BasicProperties.lean) | Properties **(2)–(8)**, **Proposition 1**, algebraic Noether–Deuring, **Proposition 3** | `uparrow_iff_retract_res`, `eSet_nonempty`, `exists_iso_biproduct_res_of_mem_eSet`, `property5_eSet_fiber_eq_autOrbit`, `mem_eSet_iff_of_uparrow`, `property7_of_mem_eSet`, `tfae_simple_eSet`, `proposition1_greenCorrespondence_bijective`, `retract_of_retract_baseChange_of_isAlgebraic`, `proposition3_component_descent` |
| [`AbsoluteIndec.lean`](Papers/arxiv_2501_17197/AbsoluteIndec.lean) | **Remark 4** & full-field descent | `remark4_absolutely_simple`, `remark4_absolutely_indecomposable`, `exists_finite_subfield_descent_full`, `exists_finite_subfield_iso_descent_full` |
| [`MainTheorems.lean`](Papers/arxiv_2501_17197/MainTheorems.lean) | **Remark 5**, **Theorem 6**, **Theorem 7**, **Remark 8**, Non-vacuity | `remark5_simple_eSet`, `gammaMap`, `theorem6_existsUnique`, `theorem6_gamma_vertex_source_greenCorr`, `theorem6_gamma_fiber_nonempty`, `theorem6_gamma_partition`, `sigmaMap`, `theorem7_sigma_existsUnique`, `theorem7_sigma_vertex_source_greenCorr`, `theorem7_sigma_fiber_nonempty`, `theorem7_sigma_partition`, `finite_ITS`, `remark8_card_ITS_formula`, `nonvacuity_S3_char2` |

## Upstream Mathematical Carriers

- Finite-dimensional group representations: `Rep K G` (`Mathlib.RepresentationTheory.Rep.Basic`),
  `CategoryTheory.Indecomposable`, `CategoryTheory.Simple`, `CategoryTheory.Retract`.
- Green correspondence, vertices, sources, and Krull–Schmidt decompositions:
  `PaperLib.RepresentationTheory.Modular.GreenCorrespondence`.
- Base change and irreducibility of representations:
  `TauCeti.RepresentationTheory.BaseChange`, `TauCeti.RepresentationTheory.Irreducible`,
  `TauCeti.RepresentationTheory.Simple.Basic`.
- Jordan–Hölder theorem for composition series:
  `Mathlib.Order.JordanHolder`, `Mathlib.RingTheory.FiniteLength`.

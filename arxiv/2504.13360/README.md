# Formalization of `arXiv:2504.13360v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical content of Section 2 of Răzvan Diaconescu's article *In between myth and reality: AI for math -- a case study in category theory* (`arXiv:2504.13360v1`, `AIcat.tex`). Every definition and theorem in this formalization is proved without `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *In between myth and reality: AI for math -- a case study in category theory*
- **Author(s)**: Răzvan Diaconescu
- **Copyright**: Copyright © 2025 Răzvan Diaconescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.13360 (`arXiv:2504.13360v1`); arXiv cs.AI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The mathematical content of `AIcat.tex` resides in Section 2 (*The problem and its solution*, lines 186–322):

- **Section 2.1 (`\label{inc-sys-dfn}`, `AIcat.tex:205–228`)**: Inclusion systems $(\mathcal{I}, \mathcal{E})$ on a category $\mathcal{C}$, formalized via the shared `CategoryTheory.MorphismProperty.IsInclusionFactorization` typeclass (`PaperLib/CategoryTheory/MorphismProperty/InclusionSystem.lean`), together with `Papers.arxiv_2504_13360.isInclusionFactorization_paper_iff` equating it with multiplicative classes $\mathcal{I}$ and $\mathcal{E}$, thinness and object-antisymmetry of $\mathcal{I}$, and strict unique $(\mathcal{E}, \mathcal{I})$-factorization for every morphism.
- **Section 2.2 (`\label{prob-sec}`, `AIcat.tex:240–322`)**: Every cospan of abstract inclusions $(i_1, i_2)$ that admits a pullback admits a strictly unique pullback consisting of abstract inclusions. The formalization reproduces every step of the paper's proof inside `Papers.arxiv_2504_13360`:
  1. Given a pullback cone $c_0 = (f_1, f_2)$ over $(i_1, i_2)$, factor $f_1 = e_1 \mathbin{;} i'_1$ (`factorFst`).
  2. Obtain the unique diagonal filler $h$ with $e_1 \mathbin{;} h = f_2$ and $h \mathbin{;} i_2 = i'_1 \mathbin{;} i_1$ (`diagonalFiller`, `diagonalFiller_fac_left`, `diagonalFiller_fac_right`, `diagonalFiller_uniq`).
  3. Prove $h \in \mathcal{I}$ by factoring $h$ and invoking strict uniqueness of $(\mathcal{E}, \mathcal{I})$-factorizations (`diagonalFiller_mem_incl`).
  4. Verify that $(i'_1, h)$ forms a pullback cone over $(i_1, i_2)$ (`inclusivePullbackCone`, `inclusivePullbackCone_isLimit`) using the mediating morphism $g \mathbin{;} e_1$ and the monomorphism property of abstract inclusions (`IsInclusionFactorization.mono_of_inc`, `mono_diagonalFiller`).
  5. Prove strict uniqueness of limit pullback cones with projections in $\mathcal{I}$ (`pullbackCone_eq_of_isLimit_of_mem_incl`) via left cancellation of $\mathcal{I}$ and object-antisymmetry, yielding `existsUnique_inclusive_pullback_of_isLimit`, `existsUnique_inclusive_pullbackCone`, `existsUnique_inclusive_isPullback`, `inclusive_isPullback_eq`, and `inclusive_isPullback_legs_uniq`.
- **Non-vacuity and sharpness**: `exists_noninclusive_pullbackCone_and_unique_inclusive` constructs a universe-polymorphic example in the category of subsets of `ULift.{u} (Fin 4)` where a non-inclusive pullback cone coexists with the strictly unique inclusive pullback cone.

Sections 1, 3, 4, and Appendices A–B of `AIcat.tex` consist of experimental framing, analyses of o3-mini and Grok-3 transcripts, and recommendations, containing no additional mathematical claims asserted by the author.

## Module & File Map

- `Papers/arxiv_2504_13360/Pullbacks.lean`: Faithful formalization of Section 2 (`\label{inc-sys-dfn}` and `\label{prob-sec}`) inside `namespace Papers.arxiv_2504_13360` built on `CategoryTheory.MorphismProperty.IsInclusionFactorization`.
- `Papers/arxiv_2504_13360/SubsetWitness.lean`: Universe-polymorphic subset inclusion system and non-vacuity/sharpness witness inside `namespace Papers.arxiv_2504_13360`.
- `Papers/arxiv_2504_13360.lean`: Root entry module re-exporting `Papers.arxiv_2504_13360.Pullbacks` and `Papers.arxiv_2504_13360.SubsetWitness`.
- `## Formalization Notes`: Formalization notes / formalization notes (`None.`).
- `Papers/arxiv_2504_13360/formalization.yaml`: Machine-readable formalization metadata (`v0.4`).

## Verification

Build, lint, module-system, and axiom checks for the formalization:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2504_13360'
```

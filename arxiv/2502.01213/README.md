# Characterization of Lie centralizable mappings on $\mathcal{B}(\mathcal{X})$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Behrooz Fadaee, Hoger Ghahramani, and Ayyoub Majidi, *Characterization
of Lie centralizable mappings on $\mathcal{B}(\mathcal{X})$* (`arXiv:2502.01213`, arXiv math.FA,
2025).

## Source & Attribution

- **Title**: *Characterization of Lie centralizable mappings on B(X)*
- **Author(s)**: Behrooz Fadaee, Hoger Ghahramani, Ayyoub Majidi
- **Copyright**: Copyright © 2025 Behrooz Fadaee, Hoger Ghahramani, Ayyoub Majidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01213 (`arXiv:2502.01213v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, claims, lemmas, corollaries, and main theorems of
`main.tex` (`arXiv:2502.01213`, 2025-02-03) on Mathlib's canonical
bounded operator algebra `X →L[ℂ] X` (`Complex` Banach space `X`) and `TauCeti`'s idempotent
corner submodule `TauCeti.cornerSubmodule ℂ`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

In particular, Section 3's invocation of Brešar's characterization of additive commuting maps on
prime rings is proved self-containedly under standard Lean axioms for `X →L[ℂ] X` via rank-one
Peirce decompositions (`exists_scalar_add_central_of_isCommutingFun`), so no external axioms or
assumptions beyond standard Lean axioms are used.

All formalization declarations live inside `namespace Papers.arxiv_2502_01213` and are re-exported
from [`Papers/arxiv_2502_01213.lean`](Papers/arxiv_2502_01213/).

## Source-to-Module Mapping

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1 definitions: Lie centralizer, $(\mathbf{L}_w)$, non-trivial idempotent | `IsLieCentralizer`, `isLieCentralizer_iff_right`, `IsLieCentralizableAt`, `IsNontrivialIdempotent` | [`Defs.lean`](Papers/arxiv_2502_01213/Defs.lean) |
| Section 3 commuting maps & Lemma `banach` | `IsCommutingFun`, `isCommutingFun_of_forall_isUnit`, `isCommutingFun_of_isLieCentralizableAt_center_isUnit` | [`Defs.lean`](Papers/arxiv_2502_01213/Defs.lean) |
| Section 2 Peirce setup, corner units, `Z(U₂₂) = ℂ P₂`, primality | `exists_dual_smulRight_mul_eq_zero_of_closure_range_ne_univ`, `IsCornerUnit`, `exists_isCornerUnit_add_isCornerUnit`, `exists_eq_smul_of_mem_u22_commute`, `center_continuousLinearMap_eq_bot` | [`PeirceTools.lean`](Papers/arxiv_2502_01213/PeirceTools.lean) |
| Section 2 Claims `l21`–`l28` | `claim_u22_commute_map_u11`, `claim_u11_commute_map_u22`, `claim_map_u12_corners`, `claim_map_u21_corner`, `claim_exists_central_u11`, `claim_exists_central_u22`, `claim_exists_central_u21`, `claim_exists_scalar_sub_central` | [`ImageTheorem.lean`](Papers/arxiv_2502_01213/ImageTheorem.lean) |
| Theorem `image` (non-dense range) | `isLieCentralizableAt_iff_of_closure_range_ne_univ` | [`ImageTheorem.lean`](Papers/arxiv_2502_01213/ImageTheorem.lean) |
| Corollary `zero` ($W = 0$) | `isLieCentralizableAt_zero_iff` | [`ImageTheorem.lean`](Papers/arxiv_2502_01213/ImageTheorem.lean) |
| Corollary `idempotent` (non-trivial idempotent $P$) | `isLieCentralizableAt_of_isNontrivialIdempotent_iff` | [`ImageTheorem.lean`](Papers/arxiv_2502_01213/ImageTheorem.lean) |
| Section 3 Brešar commuting map structure & $\xi \neq 0$ case | `exists_scalar_add_central_of_isCommutingFun`, `isLieCentralizableAt_smul_one_iff_of_ne_zero`, `offDiagScalarMap` | [`CommutingBresar.lean`](Papers/arxiv_2502_01213/CommutingBresar.lean) |
| Theorem `invertible` ($W = \xi I$) & Abstract unified theorem | `isLieCentralizableAt_smul_one_iff`, `isLieCentralizableAt_iff_of_closure_range_ne_univ_or_eq_smul_one` | [`InvertibleTheorem.lean`](Papers/arxiv_2502_01213/InvertibleTheorem.lean) |
| Intended-domain witnesses ($\ell^2(\mathbb{N}, \mathbb{C})$ shifts & non-linear additive map) | `isNontrivialIdempotent_l2RightShift_mul_left`, `closure_range_two_smul_one_l2`, `conjOffDiagAdd` | [`InvertibleTheorem.lean`](Papers/arxiv_2502_01213/InvertibleTheorem.lean) |

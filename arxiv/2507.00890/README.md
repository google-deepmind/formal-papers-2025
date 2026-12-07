# Formalization of *Une remarque sur l'invariant de Arf* (`arXiv:2507.00890`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All compiled statements in `Arf.tex` (`arXiv:2507.00890`,
Alexis Marin, *Une remarque sur l'invariant de Arf*) are mathematically sound and formalized
faithfully without modification.

## Source & Attribution

- **Title**: *Une remarque sur l'invariant de Arf*
- **Author(s)**: Alexis Marin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.00890 (`arXiv:2507.00890v1`); arXiv math.NT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of every definition, lemma, proposition, and theorem in Alexis
Marin's *Une remarque sur l'invariant de Arf* (`arXiv:2507.00890`, compiled source
`Arf.tex`). No extra axioms, external pillars, or conjectures are
assumed.

Marin constructs the Arf invariant of finite-dimensional nonsingular (polar-regular) quadratic
forms over an arbitrary field $k$ of characteristic $2$ without change-of-basis calculations:
over a perfect field $K$ of characteristic $2$, every $b$-Lagrangian $L$ has a Wu vector $\omega$
well-defined modulo $L$, whose quadratic value $q(\omega)$ modulo the Artin–Schreier image
$\mathcal{P}(K)$ depends only on the Witt class of $q$ and defines an isomorphism
$\mathrm{Parf} : W_q(K) \xrightarrow{\sim} K / \mathcal{P}(K)$; for a general field $k$ of
characteristic $2$, passing to a perfect closure $\iota : k \hookrightarrow K$ and pulling back
along the purely inseparable isomorphism $[\iota]: k / \mathcal{P}(k) \xrightarrow{\sim}
K / \mathcal{P}(K)$ yields $\mathrm{Arf} : W_q(k) \twoheadrightarrow k / \mathcal{P}(k)$ and
recovers the classical symplectic-basis formula $\sum_i q(e_i) q(f_i) \bmod \mathcal{P}(k)$.

## Module Map

- [`Papers/arxiv_2507_00890.lean`](Papers/arxiv_2507_00890/): public umbrella exporting the paper's
  formalization under `namespace Papers.arxiv_2507_00890`.
- [`Papers/arxiv_2507_00890/PerfectField.lean`](Papers/arxiv_2507_00890/PerfectField.lean):
  - **Section 1 (Lemme 0)**: `lemme0`, `lemme0_mk`, `lemme0_symm_mk_algebraMap` — invariance of the
    Artin–Schreier cokernel `Field.ArtinSchreierCoker k p` under purely inseparable extensions.
  - **Section 2 (*Vocabulaire du formalisme de Witt*)**:
    `polarWittClass_eq_iff_exists_neutral_prod_equivalent` — equivalence between Marin's
    monoid-quotient Witt relation and `QuadraticForm.PolarWittGroup`.
  - **Section 3 (*Formes quadratiques sur un corps parfait de caractéristique 2*)**:
    `polarBilin_isAlt_of_charTwo`, `exists_polarLagrangian_of_charTwo`, `invFrobenius`,
    `sqrtQuadraticLinearMap`, `IsWuVector`, `exists_isWuVector`, `isWuVector_iff_sub_mem`,
    `apply_add_of_isWuVector`, **Lemme 1** (`lemme1`), `exists_common_isWuVector`,
    `parfModelForm`, and the **Proposition** (`parf`, `parf_polarWittClass_eq_of_isWuVector`,
    `parf_polarWittClass_parfModelForm`).
- [`Papers/arxiv_2507_00890/ArfInvariant.lean`](Papers/arxiv_2507_00890/ArfInvariant.lean):
  - **Section 4 (*L'invariant de Arf*)**: `arfVia`, `arf`, `arfVia_comm_diagram`, `arfVia_unique`,
    `arfVia_eq_arf`, `arf_comm_diagram`, explicit symplectic Wu vector `symplecticWuVector`,
    `isWuVector_symplecticWuVector`, `charFreeBaseChange_symplecticWuVector`, **Théorème de Arf**
    (`arf_polarWittClass_eq_sum_symplectic`, `arf_symplectic_sum_independent`, `arf_surjective`,
    `arf_identifies_with_perfectClosure_baseChange`, `theoreme_de_arf`), compatibility with the
    Clifford-algebra Arf invariant (`arf_polarWittClass_eq_arfInvariant`), and non-vacuity
    witnesses over `ZMod 2` and the imperfect field `RatFunc (ZMod 2)`.

## Supporting Reusable Library Modules

The formalization builds on `Mathlib`, `TauCeti`, and three general characteristic-free algebraic
library modules in `PaperLib`:

- `PaperLib.FieldTheory.PurelyInseparable.ArtinSchreier`: functoriality and purely inseparable
  invariance of `Field.ArtinSchreierCoker k p` (in arbitrary prime characteristic $p$) and pure
  inseparability of `PerfectClosure k p`.
- `PaperLib.LinearAlgebra.QuadraticForm.PolarNeutral`: polar-regular quadratic forms, quadratic
  Lagrangians, neutral spaces, characteristic-free hyperbolic plane splitting, Witt decomposition,
  and neutral cancellation.
- `PaperLib.FieldTheory.QuadraticForm.CharFreeWitt`: characteristic-free quadratic Witt group
  `QuadraticForm.PolarWittGroup K`, scalar extension, Springer odd-degree injectivity, comparison
  with `TauCeti.WittRing K` for $\mathrm{char}(K) \neq 2$, and $2$-torsion in characteristic $2$.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_00890'
lake exe axioms --module 'Papers.arxiv_2507_00890'
```

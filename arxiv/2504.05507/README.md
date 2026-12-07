# On the structure of modular lattices -- Axioms for gluing (`arXiv:2504.05507v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dale R. Worley's preprint *On the structure of modular lattices -- Axioms
for gluing* (`arXiv:2504.05507v1`, compiled source
`glue-axioms.v1.tex`), establishing the
canonical equivalences among the baseline, minimal, and maximal axiom systems for polytone and
monotone lattice gluings.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Dale R.
Worley's preprint *On the structure of modular lattices -- Axioms for gluing* (`arXiv:2504.05507v1`,
compiled source `glue-axioms.v1.tex`),
alongside compiling genuine-lattice counterexamples in [`LocalFiniteness.lean`](Papers/arxiv_2504_05507/LocalFiniteness.lean)
and sharp hypothesis repairs in [`ChainIndependence.lean`](Papers/arxiv_2504_05507/ChainIndependence.lean).

### Omitted Local Finiteness / Interval Finiteness in Section 4 Chain-Independence Statements

In Section 4 of `arXiv:2504.05507v1`, Definition `def:polytone-min` includes axiom `(PS1⁻)` (the
skeleton lattice $S$ is locally finite with finite covers, `IsLffc S`). However, four standalone
intermediate results preceding Theorem `th:axioms-min` omit `(PS1⁻)` and interval finiteness from
their stated hypotheses while relying on them in their arguments:

#### 1. Lemmas `lem:chain-indep-meet` and `lem:chain-indep-join` (`glue-axioms.v1.tex`, lines 695--774)

- **Note**: Lemma 4.4 (`lem:chain-indep-meet`) and Lemma 4.5 (`lem:chain-indep-join`)
  assume only that $(\omega_{x,y})_{x \lessdot y}$ is a system of partial bijections satisfying
  `(PS6⁻∧)` (respectively `(PS6⁻∨)`), without assuming local finiteness of $S$ or finiteness of
  closed intervals $[a, b]$. Their proof performs induction on $[a, b]$ ordered by inclusion and
  selects a saturated chain from $x_1 \vee y_1$ to $b$, both of which can fail when $[a, b]$ is
  infinite.
- **Counterexamples (`LocalFiniteness.lean`)**:
  - `InfiniteSpineCoatom` is a bounded lattice formed by an ascending spine `spine n` ($n \in \mathbb{N}$),
    coatoms `coatom n` above `spine k` for $k \le n$, and top element `top`, with constant
    `Bool × Bool` blocks (`IsFmc`) and cover maps `spineOmega` that equal the coordinate swap
    `prodSwap` on `coatom n ⋖ top` for odd $n$ and `PEquiv.refl` on all other covers.
  - Under `spineOmega`, all minimal axioms except `(PS1⁻)` hold (`IsFmc`, `(PS3⁻)`, `(PS6⁻∧)`,
    `(PS7⁻∧)`, `(PS8⁻∨)`), yet the two saturated chains `chainEven0` (`spine 0 ⋖ coatom 0 ⋖ top`)
    and `chainOdd1` (`spine 0 ⋖ spine 1 ⋖ coatom 1 ⋖ top`) evaluate to `PEquiv.refl` and `prodSwap`
    respectively (`counterexample_lem_chain_indep_meet`).
  - Dualizing via `omegaDual spineOmega` on `InfiniteSpineCoatomᵒᵈ` preserves `(PS2⁻)`, `(PS3⁻)`,
    `(PS7⁻∧)`, and `(PS8⁻∨)` while turning `(PS6⁻∧)` into `(PS6⁻∨)`, giving a counterexample to the un-repaired
    `lem:chain-indep-join` (`counterexample_lem_chain_indep_join`).
- **Repairs (`ChainIndependence.lean`)**: `chainEvalBetween_eq_of_ps6MinusMeet` and
  `chainEvalBetween_eq_of_ps6MinusJoin` establish chain independence assuming `(Set.Icc a b).Finite`,
  with `IsLffc S` corollaries `IsLffc.chainEvalBetween_eq_of_ps6MinusMeet` and
  `IsLffc.chainEvalBetween_eq_of_ps6MinusJoin`.

#### 2. Definition `def:phi-from-omega` and Lemma `lem:phi-from-omega` (`glue-axioms.v1.tex`, lines 780--800)

- **Note**: Definition 4.6 (`def:phi-from-omega`) defines $\phi_x^y$ for any $x \le y$
  by evaluating $\omega$ along an arbitrarily chosen saturated chain from $x$ to $y$, stating only
  `(PS6⁻)` as hypothesis (and Lemma 4.7, `lem:phi-from-omega`, inherits this definition under only
  `(PS3⁻)` and `(PS6⁻)`). Without `(PS1⁻)` (or interval finiteness), the value may depend on the
  chosen saturated chain, and a saturated chain from $x$ to $y$ need not exist at all.
- **Counterexamples (`LocalFiniteness.lean`)**:
  - `counterexample_def_phi_from_omega_nonunique` verifies that on `InfiniteSpineCoatom` with
    `spineOmega`, `(PS2⁻)`, `(PS3⁻)`, `(PS6⁻)`, `(PS7⁻∧)`, and `(PS8⁻∨)` all hold, yet no single
    partial bijection agrees with all saturated chains from `spine 0` to `top`.
  - `counterexample_def_phi_from_omega_nonexistent` shows that on `WithTop ℕ` with constant
    `Bool × Bool` blocks and constant identity cover maps `withTopOmega`, `(PS2⁻)`, `(PS3⁻)`,
    `(PS6⁻∧)`, `(PS6⁻∨)`, `(PS7⁻∧)`, and `(PS8⁻∨)` all hold and $(0 : \mathbb{N}) \le \top$, yet
    no saturated chain joins $0$ to $\top$.
- **Repairs (`ChainIndependence.lean`)**: `phiFromOmega` and `isPartialLatticeIso_phiFromOmega`
  explicitly require `IsLffc S` (`(PS1⁻)`).

#### 3. Lemma `lem:phi-concat` (`glue-axioms.v1.tex`, lines 802--807)

- **Note**: Lemma 4.8 (`lem:phi-concat`) states $\phi_x^z = \phi_y^z \circ \phi_x^y$
  for all $x \le y \le z$ assuming only `(PS6⁻)`. Without `(PS1⁻)`, even if one fixes an arbitrary
  saturated chain for each comparable pair $x \le y$, the resulting maps need not satisfy
  concatenation compatibility.
- **Counterexample (`LocalFiniteness.lean`)**: `counterexample_lem_phi_concat` proves that for *any*
  family of maps $(\phi_{x,y})_{x \le y}$ on `InfiniteSpineCoatom` obtained by choosing a saturated
  chain per comparable pair and evaluating `spineOmega` along it, there exist $x \le y \le z$
  violating $\phi_{x,z} = \phi_{y,z} \circ \phi_{x,y}$.
- **Repair (`ChainIndependence.lean`)**: `phiFromOmega_trans` proves the concatenation identity under
  `IsLffc S` (`(PS1⁻)`) and `(PS6⁻)`.

Theorem `th:axioms-min` and its supporting lemmas (`lem:PS11-mm-stronger` through
`lem:gamma-from-xi`) assume the full minimal axioms (which include `(PS1⁻)`), so they hold as
stated without additional hypotheses.

## Source & Attribution

- **Title**: *On the structure of modular lattices -- Axioms for gluing*
- **Author(s)**: Dale R. Worley
- **Copyright**: Copyright © 2025 Dale R. Worley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05507 (`arXiv:2504.05507v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: This formalization covers all definitions, lemmas, and theorems in
  Sections 2--5 of `arXiv:2504.05507v1` (lattice properties, Bandelt's tolerance theory, ordered
  tolerances, partial bijections, the baseline/minimal/maximal gluing axiom systems, monotone
  systems, chain independence, cover-closure lemmas, tolerance recovery, and the main equivalence
  theorems), together with concrete non-degenerate `Fin 3` and `Bool × Bool` witnesses.
  Background references cited in Section 1 only for context (such as the glued sum-lattice
  construction and $\hat{0}$-preservation in `arXiv:2502.08934`, or Herrmann's Theorem 7.2 remark
  that the skeleton need not be modular) are outside the scope of this formalization. The two
  illustrative proof figures (`fig:cim` and `fig:jfc`) serve only as visual diagrams for arguments
  fully specified in the text and are formalized directly without external image assets.
- **Explicit hypothesis repairs & minor typographic notes**: Four Section 4 statements in
  `arXiv:2504.05507v1` (`lem:chain-indep-meet`, `lem:chain-indep-join`, `def:phi-from-omega`, and
  `lem:phi-concat`, together with `lem:phi-from-omega` inheriting `def:phi-from-omega`) omit an
  explicit local finiteness / interval finiteness hypothesis; see `## Formalization Notes` for the
  compiling lattice counterexamples and amended statements. Unambiguous typographic slips in
  `glue-axioms.v1.tex` (e.g., `x_n = y_n = b` for `x_n = y_m = b` in `lem:chain-indep-join`, a
  stray `\circ` in `(PS6⁻∨)`, `x \ S` for `x \in S` in `lem:phi-from-omega`, and index slips in the
  proofs of `th:axioms-min` and `lem:phi-extended`) are normalized to their intended mathematical
  expressions.

## Module Overview

- [`PaperLib/Order/Lattice/Tolerance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Lattice/Tolerance.lean)
  (`PaperLib.Order.Lattice.Tolerance`): Reusable universe-polymorphic theory of lattice
  tolerances (`Order.LatticeTolerance`), comparable relations `tolLe` / `tolGe`, congruence
  embeddings (`LatticeCon.toLatticeTolerance`), Bandelt's lemma (`convex`, `rel_iff_sup_inf`,
  `rel_sup_of_le_inf`, `rel_inf_of_sup_le`, `rel_all_of_rel_sup`, `rel_all_of_rel_inf`), ordered
  tolerances (`Order.OrderedTolerance`), the canonical bijection
  `Order.LatticeTolerance.orderedToleranceEquiv`, and the non-transitive `Fin 3` witness
  `Order.finThreeChainTolerance`.
- [`PartialMaps.lean`](Papers/arxiv_2504_05507/PartialMaps.lean): `IsLffc` (`def:lffc`), `IsFmc` (`def:fmc`), tolerance
  interval helpers, `PEquiv` domain/image/dual calculus, and partial lattice isomorphisms
  `IsPartialLatticeIso` (`(PS3)`).
- [`SaturatedChains.lean`](Papers/arxiv_2504_05507/SaturatedChains.lean): Saturated chains
  `SatChain S := RelSeries {(x, y) : S × S | x ⋖ y}`, cover evaluation `chainEval` and
  `chainEvalBetween`, concatenation (`lem:concat`), existence of saturated chains in finite
  intervals / `IsLffc` lattices, and order-dual reversal `SatChain.dual`.
- [`AxiomSystems.lean`](Papers/arxiv_2504_05507/AxiomSystems.lean): `BaselinePolytoneSystem` (`(PS1)`--`(PS9)`),
  `MonotonePolytoneSystem` (`(MS)`), `BaselinePolytoneSystem.phiExt` (`def:phi-extended`), minimal
  cover-map predicates (`SatisfiesPS3Minus`, `SatisfiesPS6MinusMeet`, `SatisfiesPS6MinusJoin`,
  `SatisfiesPS6Minus`, `SatisfiesPS7MinusMeet`, `SatisfiesPS8MinusJoin`, `SatisfiesMSCover`),
  `MinimalPolytoneSystemMeet`, `MinimalPolytoneSystemJoin`, `MinimalPolytoneSystem`,
  `MaximalPolytoneSystem` (`(PS1⁺)`--`(PS9⁺)`), and order-dual equivalences.
- [`ChainIndependence.lean`](Papers/arxiv_2504_05507/ChainIndependence.lean): Repaired chain-independence theorems
  `chainEvalBetween_eq_of_ps6MinusMeet` and `chainEvalBetween_eq_of_ps6MinusJoin` (under
  `(Set.Icc a b).Finite` and `IsLffc`), `phiFromOmega`, `isPartialLatticeIso_phiFromOmega`,
  `phiFromOmega_trans`, and finite-lattice cover-closure lemmas
  `sup_mem_of_isLowerSet_of_inf_covBy` (`lem:join-from-cover`) and
  `inf_mem_of_isUpperSet_of_covBy_sup` (`lem:meet-from-cover`).
- [`MaximalEquivalence.lean`](Papers/arxiv_2504_05507/MaximalEquivalence.lean): Section 5 stronger domain/image
  equalities (`dom_sup_eq_inter`, `im_inf_eq_inter`), extended-map verification
  (`phiExt_ps5`--`phiExt_ps8`), and canonical equivalences `baselineEquivMaximal` and
  `monotoneEquivMaximalMonotone` (`th:axioms-max`).
- [`LocalFiniteness.lean`](Papers/arxiv_2504_05507/LocalFiniteness.lean): Concrete counterexamples on
  `InfiniteSpineCoatom` (with `Bool × Bool` blocks and `spineOmega`) and `WithTop ℕ` (with
  `withTopOmega`) refuting the un-repaired Section 4 statements without local finiteness.
- [`MinimalEquivalence.lean`](Papers/arxiv_2504_05507/MinimalEquivalence.lean): Modular-skeleton equivalence of `(PS6⁻∧)`
  and `(PS6⁻∨)`, `phiFromOmega_dom_sup_eq_inter` (`lem:PS11-mm-stronger`),
  `phiFromOmega_im_inf_eq_inter` (`lem:PS11-jj-stronger`), `phiFromOmega_symm_trans_eq_trans_symm`
  (`lem:im-dom-converse`), ordered tolerance `relXi` and overlap tolerance `toLatticeTolerance`,
  and canonical bijections `baselineEquivMinimal`, `baselineEquivMinimalMeet`,
  `baselineEquivMinimalJoin`, `minimalMeetEquivMinimalJoin`, and their `(MS)` refinements
  (`th:axioms-min`).
- [`Examples.lean`](Papers/arxiv_2504_05507/Examples.lean): Concrete intended-domain witnesses realizing all axiom systems
  and equivalences on `Fin 3` with `Order.finThreeChainTolerance` and on the `Bool × Bool` diamond
  skeleton (`3 × 3` grid gluing).

## Source-to-Lean Correspondence

| Paper label (`glue-axioms.v1.tex`) | Mathematical content | Primary Lean declaration(s) |
|:--- |:--- |:--- |
| `def:lffc`, `def:fmc` | Locally finite w/ finite covers; finite modular complemented | `IsLffc`, `IsFmc` |
| Bandelt sec. 1, `lem:tol`, `def:leq-gamma` | Lattice tolerances, Bandelt's lemma, `≤_γ`, `≥_γ` | `Order.LatticeTolerance`, `convex`, `rel_iff_sup_inf`, `tolLe`, `tolGe` |
| `def:ord-tol`, `lem:ord-tol-convex`, `lem:ord-tol` | Ordered tolerances and unique tolerance extension | `Order.OrderedTolerance`, `OrderedTolerance.convex`, `orderedToleranceEquiv` |
| Sec. 2 `def:circ` & lemmas | Partial bijections, inverse, composition, domain/image | `PEquiv`, `pequivDom`, `pequivIm`, `pequivDom_trans`, `pequivIm_trans`, `pequivDual` |
| `def:polytone`, `(MS)`, `def:phi-extended` | Baseline/monotone axioms `(PS1)`--`(PS9)`, `(MS)`, extended `φ` | `BaselinePolytoneSystem`, `IsPartialLatticeIso`, `MonotonePolytoneSystem`, `phiExt` |
| `def:polytone-min`, `lem:concat` | Cover chain evaluation, minimal axioms, chain splitting | `SatChain`, `chainEval`, `chainEvalBetween`, `MinimalPolytoneSystem*`, `chainEval_take_trans_drop` |
| `lem:chain-indep-meet`, `lem:chain-indep-join` | Chain independence under `(PS6⁻∧)` / `(PS6⁻∨)` (repaired w/ finiteness) | `chainEvalBetween_eq_of_ps6MinusMeet`, `chainEvalBetween_eq_of_ps6MinusJoin`, `counterexample_lem_chain_indep_*` |
| `def:phi-from-omega`, `lem:phi-from-omega`, `lem:phi-concat` | Extended maps from cover maps and concatenation (repaired w/ `IsLffc`) | `phiFromOmega`, `isPartialLatticeIso_phiFromOmega`, `phiFromOmega_refl`, `phiFromOmega_trans`, `counterexample_*` |
| `lem:join-from-cover`, `lem:meet-from-cover` | Closure of down-sets/up-sets from cover diamonds | `sup_mem_of_isLowerSet_of_inf_covBy`, `inf_mem_of_isUpperSet_of_covBy_sup` |
| `lem:PS11-mm-stronger`, `lem:PS11-jj-stronger`, `lem:im-dom-converse` | Domain/image intersection equalities and converse square identity | `phiFromOmega_dom_sup_eq_inter`, `phiFromOmega_im_inf_eq_inter`, `phiFromOmega_symm_trans_eq_trans_symm` |
| `def:relxi`, `lem:xi-*`, `def:gamma-from-xi`, `lem:gamma-from-xi` | Comparable nonempty-overlap relation `ξ` and induced tolerance `γ` | `MinimalPolytoneSystem.relXi`, `relXi_sup_left`, `relXi_sup`, `relXi_inf`, `toOrderedTolerance`, `toLatticeTolerance` |
| `th:axioms-min` | Equivalence of all minimal and baseline axiom systems | `baselineEquivMinimal`, `baselineEquivMinimalMeet`, `baselineEquivMinimalJoin`, `minimalMeetEquivMinimalJoin`, `monotoneEquivMinimal*` |
| `def:polytone-max`, `lem:MCd-stronger`, `lem:phi-extended`, `th:axioms-max` | Maximal axioms `(PS1⁺)`--`(PS9⁺)` and equivalence with baseline axioms | `MaximalPolytoneSystem`, `BaselinePolytoneSystem.dom_sup_eq_inter`, `phiExt_ps5`--`phiExt_ps8`, `baselineEquivMaximal`, `monotoneEquivMaximalMonotone` |

## Build & Verification

```bash
lake build --no-ansi -q PaperLib.Order.Lattice.Tolerance 'Papers.arxiv_2504_05507'
lake exe runLinter --no-build PaperLib.Order.Lattice.Tolerance 'Papers.arxiv_2504_05507'
lake exe axioms --module PaperLib.Order.Lattice.Tolerance
lake exe axioms --module 'Papers.arxiv_2504_05507'
```

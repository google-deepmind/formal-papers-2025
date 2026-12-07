# Classification of states on certain orthomodular structures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lavinia Corina Ciungu's preprint *Classification of states on certain
orthomodular structures* (`arXiv:2503.00006v1`).

## Source & Attribution

- **Title**: *Classification of states on certain orthomodular structures*
- **Author(s)**: Lavinia Corina Ciungu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.00006 (`arXiv:2503.00006v1`, submitted 2025-02-15, updated 2025-03-04); arXiv math.QA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in
Sections 2–5 of `main.tex` (`arXiv:2503.00006v1`, submitted 2025-02-15, updated 2025-03-04),
proved completely without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

All declarations inside `Papers/arxiv_2503_00006/` live in `namespace Papers.arxiv_2503_00006`
and build on shared `BEAlgebra`, `BoundedBEAlgebra`, `InvolutiveBEAlgebra`
(`PaperLib.Logic.QuantumAlgebra.BEAlgebra`), `ImplicativeInvolutiveBEAlgebra`
(`PaperLib.Algebra.HopfAlgebra.FourElemNonReflLeL.Basic`), `QuantumWajsbergAlgebra`, and
`ComplOrthomodularLattice` carriers. Three statement discrepancies, one intermediate proof
discrepancy, and one minor notation typo in Definition 2.12(2) found in the source preprint are
documented with compiling counterexamples and sharp repairs under `## Formalization Notes` below.

## Module Map

- [Papers/arxiv_2503_00006.lean](Papers/arxiv_2503_00006/) — root entry module re-exporting all
  sections.
- [Preliminaries.lean](Papers/arxiv_2503_00006/Preliminaries.lean) — Section 2 (part 1): order relation $\le_L$,
  counterexample `FourElemNonReflLeL` to general reflexivity, implicative BE algebras, and
  implicative involutive BE algebras.
- [OrthomodularEquivalence.lean](Papers/arxiv_2503_00006/OrthomodularEquivalence.lean) — Section 2 (part 2):
  implicative-orthomodular lattices (IOMLs), bundled term-equivalence with
  `ComplOrthomodularLattice`, quantum-Wajsberg and $\le_L$ equivalences, and Proposition 2.9(6)
  counterexample and repair.
- [CompatibilityModels.lean](Papers/arxiv_2503_00006/CompatibilityModels.lean) — Section 2 (part 3):
  implicative-Boolean algebras, compatibility, distributivity, the Foulis–Holland theorem, and
  concrete models (`Bool`, `ClosedSubmodule`, `ModularM (Fin 2 ⊕ Fin 2)`, `SixElemNonIOML`).
- [DeductiveSystems.lean](Papers/arxiv_2503_00006/DeductiveSystems.lean) — Section 3: `(F_1)`–`(F_4)`, `(F_1')`,
  `(P_1)`, `(P_2)`, order/q-/p-/ordinary deductive systems, equality
  $\mathcal{DS}(X) = \mathcal{DS}_p(X) \subseteq \mathcal{DS}_q(X)$, and characterizations of
  IOMLs and implicative-Boolean algebras via deductive systems.
- [States.lean](Papers/arxiv_2503_00006/States.lean) — Section 4: `State`, basic monotonicity and complement rules,
  Jauch-Piron states, `(P)`-states, `(B)`-states, subadditive states, valuations, general and
  IOML implication hierarchies, $\{0, 1\}$-states, state kernels `State.ker`, and separating
  witness states on `Bool` and `ModularM (Fin 2 ⊕ Fin 2)`.
- [Classification.lean](Papers/arxiv_2503_00006/Classification.lean) — Section 5: unital, full, and rich sets of states,
  refutation of Proposition 5.3 on general implicative involutive BE algebras (`SixElemNonIOML`),
  repaired Proposition 5.3 on IOMLs, characterizations of IOMLs and implicative-Boolean algebras
  via rich/full state families, and non-vacuity witnesses (`Bool`, `ModularM (Fin 2 ⊕ Fin 2)`,
  and quantum vector states on `ClosedSubmodule 𝕜 E`).

## Concrete Non-Vacuity Witnesses

- **Boolean model (`Bool`)**: `Bool.instImplicativeBooleanAlgebra`, `State.boolState`, and
  `State.isRich_boolSingleton`.
- **Finite non-Boolean IOML (`ModularM (Fin 2 ⊕ Fin 2)`)**:
  `ModularM.instImplicativeOrthomodularLattice`, `ModularM.not_isSupComm`,
  `State.mo2HalfState` (valuation, not $\{0,1\}$), `State.mo2PNotSubadditive` (`(P)`-state, not
  subadditive), `State.mo2ZeroOneNotJP` ($\{0,1\}$-state, not Jauch-Piron), and
  `State.isRich_mo2RichStates`.
- **Hilbert-space closed subspaces (`ClosedSubmodule 𝕜 E`)**:
  `ClosedSubmodule.instImplicativeOrthomodularLattice`, `ClosedSubmodule.vectorStates`,
  `ClosedSubmodule.isJauchPiron_vectorState`, and `ClosedSubmodule.isRich_vectorStates`.
- **Non-IOML and non-reflexive counterexamples**: `SixElemNonIOML` (`not_satisfiesIOM`,
  `exists_unital_jauchPiron_not_rich`) and `FourElemNonReflLeL`
  (`not_forall_leL_refl_fourElemNonReflLeL`).

## Formalization Notes

Statement discrepancies, an intermediate proof discrepancy, and a minor notation typo encountered
while formalizing Lavinia Corina Ciungu's preprint *Classification of states on certain
orthomodular structures* (`arXiv:2503.00006v1`, `main.tex`, submitted 2025-02-15, updated
2025-03-04), together with compiling counterexamples and sharp repairs under standard Lean axioms:

1. **Proposition 2.2(7) (Section 2)**:
   - **Compiled claim**: For any involutive BE algebra $X$, $\le_L$ is an order relation on $X$.
   - **Formalization note**: While antisymmetry (`leL_antisymm`) and transitivity (`leL_trans`)
     hold in every involutive BE algebra, reflexivity ($x \le_L x$) fails in general.
   - **Counterexample**: `QuantumAlgebra.FourElemNonReflLeL` (recalled as `FourElemNonReflLeL` in
     [Preliminaries.lean](Papers/arxiv_2503_00006/Preliminaries.lean)) is a 4-element involutive BE algebra satisfying
     `not_leL_self_fourElemNonReflLeL` and `not_forall_leL_refl_fourElemNonReflLeL` (at element
     `.a`, $(a \to a^*)^* = (a \to b)^* = 1^* = 0 \neq a$).
   - **Sharp repair**: Assuming the implicative axiom `(Impl)` restores reflexivity (`leL_refl`),
     yielding the partial order `ImplicativeInvolutiveBEAlgebra.leLPartialOrder`.

2. **Proposition 2.9(6) (Section 2)**:
   - **Compiled claim**: In an implicative-orthomodular lattice $X$, $x \le_Q y$ and $x \le y$
     imply $x = y$.
   - **Formalization note**: Since $x \le_Q y$ already implies $x \le y$ in every involutive BE
     algebra (`InvolutiveBEAlgebra.le_of_leQ`), the hypothesis $x \le y$ is redundant and the claim
     fails whenever $x \le_Q y$ with $x \neq y$.
   - **Counterexample**: `ImplicativeOrthomodularLattice.not_ioml_prop6_bool` in
     [OrthomodularEquivalence.lean](Papers/arxiv_2503_00006/OrthomodularEquivalence.lean), witnessed on `Bool` at `false`
     and `true` (`false ≤_Q true` and `false ≤ true`, while `false ≠ true`).
   - **Sharp repair**: Replacing $x \le y$ by $y \le x$ yields the valid cancellation law
     $x \le_Q y \land y \le x \implies x = y$ (`ImplicativeOrthomodularLattice.eq_of_leQ_of_ge`).

3. **Definition 2.12(2) (Section 2)**:
   - **Compiled text**: In `(Idis_2)`, the right-hand side is printed with an unmatched opening
     parenthesis as $((z^* \to x) \to (z^* \to y)^*$.
   - **Formalization note**: `ImplicativeInvolutiveBEAlgebra.IsDistributiveTriple` in
     [CompatibilityModels.lean](Papers/arxiv_2503_00006/CompatibilityModels.lean) uses the balanced identity
     $((x \to y^*) \to z)^* = (z^* \to x) \to (z^* \to y)^*$, matching the orthomodular
     distributivity law established in Theorem 2.14 (`foulis_holland`).

4. **Theorem 3.5(1) intermediate identity (Section 3)**:
   - **Compiled step**: In the proof of Theorem 3.5(1), $x \to (x^* \Cap y^*)$ is rewritten as
     $x \to ((x^* \to y^*) \to y^*)^*$.
   - **Formalization note**: By definition of $\Cap$,
     $x^* \Cap y^* = ((x^{**} \to y^{**}) \to y^{**})^* = ((x \to y) \to y)^* = (x \Cup y)^*$,
     whereas $((x^* \to y^*) \to y^*)^* = x \Cap y$.
   - **Counterexample**: `not_bCompl_cap_bCompl_eq_bool` in
     [DeductiveSystems.lean](Papers/arxiv_2503_00006/DeductiveSystems.lean), witnessed on `Bool` at $x = y = \mathrm{true}$
     (where $y \le_L x$ holds, $x \to (x^* \Cap y^*) = \mathrm{false}$, while
     $x \to ((x^* \to y^*) \to y^*)^* = \mathrm{true}$).
   - **Sharp repair**: Theorem 3.5(1) itself (`ioml_iff_forall_orderDeductiveSystem_P1`) holds as
     stated and is proved directly from `ioml_tfae_leL` and `(Impl)`.

5. **Proposition 5.3 (Section 5)**:
   - **Compiled claim**: On any implicative involutive BE algebra $X$, a unital set of Jauch-Piron
     states on $X$ is rich.
   - **Formalization note**: The proof infers $x \to (x \to y^*)^* \neq 1$ from
     $(x \to y^*)^* \le_L x$ and $(x \to y^*)^* \neq x$, which uses the cancellation property
     $z \le_Q x \land x \le z \implies z = x$ (repaired Proposition 2.9(6)). That cancellation
     property holds in implicative-orthomodular lattices, not in general implicative involutive BE
     algebras.
   - **Counterexample**: `Papers.arxiv_2503_00006.exists_unital_jauchPiron_not_rich` in
     [Classification.lean](Papers/arxiv_2503_00006/Classification.lean), constructed on the 6-element implicative
     involutive BE algebra `SixElemNonIOML` ([CompatibilityModels.lean](Papers/arxiv_2503_00006/CompatibilityModels.lean))
     together with a 2-element Jauch-Piron state family that separates nonzero elements from $0$
     (unital) yet fails richness at $(e_2, e_3)$.
   - **Sharp repair**: Assuming `[ImplicativeOrthomodularLattice X]` yields the valid statement
     `IsUnital.isRich_of_ioml`. Downstream classification results (`Proposition 5.4` and
     `Proposition 5.5`) assume rich or full sets of states directly and hold without modification.

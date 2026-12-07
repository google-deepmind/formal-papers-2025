# Lawvere's Frobenius Reciprocity, Grandis Modular Connections, and Dilworth Principal Elements

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled LaTeX source in `paper.tex` (`arXiv:2502.06010`, *Lawvere's Frobenius reciprocity, the modular connections of Grandis and Dilworth's abstract principal ideals*, by Amartya Goswami, Zurab Janelidze, and Graham Manuell).

### 1. One-sided modularity equivalence (`paper.tex:242`)

- **Compiled claim**: Line 242 of `paper.tex` states that for an adjoint connection $R \colon P \to Q$ between bounded lattices, if $P$ is modular then $(\mathrm{LM0}) \Leftrightarrow (\mathrm{LF0})$, and dually if $Q$ is modular then $(\mathrm{RM0}) \Leftrightarrow (\mathrm{RF0})$.
- **Counterexample**: Neither one-sided implication from $(\mathrm{LM0})$ to $(\mathrm{LF0})$ nor from $(\mathrm{RM0})$ to $(\mathrm{RF0})$ holds when only the one-sided modular law is assumed, even when both $P$ and $Q$ are finite distributive (hence bounded modular) lattices. Explicitly, let $P = \mathrm{Bool} \times \mathrm{Bool}$ and $Q = \mathrm{Fin}\ 3$ with Galois connection $(f, g)$ given by
  $$f(a, b) = \begin{cases} 0 & (a, b) = (\mathrm{false}, \mathrm{false}), \\ 1 & (a, b) = (\mathrm{false}, \mathrm{true}), \\ 2 & a = \mathrm{true}, \end{cases} \qquad g(0) = (\mathrm{false}, \mathrm{false}), \quad g(1) = (\mathrm{false}, \mathrm{true}), \quad g(2) = (\mathrm{true}, \mathrm{true}).$$
  Then $f(g(y)) = y = y \wedge f(\top)$ for all $y \in Q$, so $(\mathrm{LM0})$ holds, yet at $c = 1$ and $b = (\mathrm{true}, \mathrm{false})$ we have $c \wedge f(b) = 1 \neq 0 = f(g(c) \wedge b)$, so $(\mathrm{LF0})$ fails. Taking order duals gives a counterexample on $P' = (\mathrm{Fin}\ 3)^{\mathrm{op}}$ and $Q' = (\mathrm{Bool} \times \mathrm{Bool})^{\mathrm{op}}$ satisfying $(\mathrm{RM0})$ while failing $(\mathrm{RF0})$.
- **Formal refutations and adjusted formulation** (in [`ModularityAndWitnesses.lean`](Papers/arxiv_2502_06010/ModularityAndWitnesses.lean)):
  - Counterexamples: `exBoolProdGC`, `exBoolProdGC_satisfiesLM0Eq`, `exBoolProdGC_not_satisfiesLF0`, `exists_isModularLattice_satisfiesLM0Eq_not_satisfiesLF0`, and `exists_isModularLattice_satisfiesRM0Eq_not_satisfiesRF0`.
  - Sharp true theorems: if $P$ is a modular bounded lattice and *both* $(\mathrm{LM0})$ and $(\mathrm{RM0})$ hold, then $(\mathrm{LF0})$ holds (`satisfiesLF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq`, hence `satisfiesLM0Eq_iff_satisfiesLF0_of_satisfiesRM0Eq`); dually, if $Q$ is a modular bounded lattice and *both* $(\mathrm{LM0})$ and $(\mathrm{RM0})$ hold, then $(\mathrm{RF0})$ holds (`satisfiesRF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq`, hence `satisfiesRM0Eq_iff_satisfiesRF0_of_satisfiesLM0Eq`). In particular, when both $P$ and $Q$ are bounded modular lattices, $(\mathrm{RM0}) \wedge (\mathrm{LM0}) \Leftrightarrow (\mathrm{RF0}) \wedge (\mathrm{LF0})$ holds unconditionally (`isModularConnection_iff_satisfiesRF0_and_satisfiesLF0`), confirming the second sentence of line 242 and line 126.

### 2. Minor typographical slips

- **`paper.tex:149` (`(RM1)`)**: The existential witness in "we have $b = f^R(d)$ for some $a \in P$" should read "$d \in Q$". Formalized as `SatisfiesRM1` (`∃ d : Q, b = g d`) in [`ModularConnections.lean`](Papers/arxiv_2502_06010/ModularConnections.lean).
- **`paper.tex:232–235` (dual to Theorem A)**: The two itemized labels repeat `(LF1)` and `(LF2)` in place of `(RF1)` and `(RF2)`, and the domain in `(LF2)` writes "$c \in P$" instead of "$c \in Q$". Formalized as `SatisfiesRF1` and `SatisfiesRF2` with `c : Q` in [`FrobeniusAndPrincipal.lean`](Papers/arxiv_2502_06010/FrobeniusAndPrincipal.lean).

## Source & Attribution

- **Title**: *Frobenius reciprocity, modular connections, lattice isomorphism theorem and abstract principal ideals*
- **Author(s)**: Amartya Goswami, Zurab Janelidze, Graham Manuell
- **Copyright**: Copyright © 2025 Amartya Goswami, Zurab Janelidze, Graham Manuell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06010 (`arXiv:2502.06010v2`); Appl. Categ. Structures 33(16), 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: the LaTeX source in `paper.tex` carries the preprint title "Lawvere's Frobenius reciprocity, the modular connections of Grandis and Dilworth's abstract principal ideals".)*

## Overview & Scope

This directory provides a complete, `sorry`-free Lean 4 formalization of every definition, theorem, proposition, and mathematical remark in Sections 2–4 of Goswami, Janelidze, and Manuell (`arXiv:2502.06010`), built entirely inside `namespace Papers.arxiv_2502_06010` over canonical shared carriers from `Mathlib` and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` for the counterexamples and adjusted formulations concerning the one-sided modularity statement at line 242 of `paper.tex`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`../arxiv-2502.06010.lean`](Papers/arxiv_2502_06010/) | Root export umbrella for `Papers.arxiv_2502_06010`. |
| [`Connections.lean`](Papers/arxiv_2502_06010/Connections.lean) | Section 2: connections (weakening relations) `Connection P Q`, duality `Connection.op`, identity and composition, identification with subsingleton-valued `CategoryTheory.Profunctor Q P`, left/right adjoint maps, Theorems B and C (`leftAdjointConnectionEquivOrderHom`, `rightAdjointConnectionEquivOrderHom`), and `AdjointConnection` equivalence with `GaloisConnection`. |
| [`ModularConnections.lean`](Papers/arxiv_2502_06010/ModularConnections.lean) | Section 3 and Section 4 categorical remark: Grandis modular laws `(LM0)`–`(LM3)` and `(RM0)`–`(RM3)`, duality transfers, `TFAE` equivalences on posets (and with `OrderTop P` / `OrderBot Q`), cartesianness of `gc.adjunction.counit` (`CategoryTheory.IsCartesianNatTrans`), and nullarity of `gc.adjunction.toMonad` (`CategoryTheory.Monad.IsNullary`). |
| [`FrobeniusAndPrincipal.lean`](Papers/arxiv_2502_06010/FrobeniusAndPrincipal.lean) | Section 4: Frobenius reciprocity `(LF0)` and dual `(RF0)`, composition stability, specialization to `(LM0)`/`(RM0)`, commutative quantale and `MultiplicativeLattice.IsMeetPrincipal` / `IsJoinPrincipal` / `IsPrincipalElement` bridge (specialized to `Ideal R`), `(RM0)`/`(RM4)`/`(RM5)` and `(LM0)`/`(LM4)`/`(LM5)` equivalences, and Theorem A (`(LF0)`/`(LF1)`/`(LF2)`) with its dual. |
| [`ModularityAndWitnesses.lean`](Papers/arxiv_2502_06010/ModularityAndWitnesses.lean) | Sections 3 & 4 modularity theorems: sharp implications `(LM0) ∧ (RM0) → (LF0)` (for modular `P`) and `(LM0) ∧ (RM0) → (RF0)` (for modular `Q`), Grandis's equivalence `(RM0) ∧ (LM0) ↔ (RF0) ∧ (LF0)`, finite distributive counterexamples refuting the one-sided claim at line 242 of `paper.tex`, and joint domain witnesses on `Ideal ℤ` and `Bool × Bool`. |

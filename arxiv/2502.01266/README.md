# Derived Operators on Skew Orthomodular and Strong Skew Orthomodular Posets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Ivan Chajda and Helmut Länger, *Derived operators on skew orthomodular and strong skew orthomodular posets* (`arXiv:2502.01266v1`).

## Formalization Notes

The notes below record four statement discrepancies encountered while formalizing Ivan Chajda and Helmut Länger, *Derived operators on skew orthomodular and strong skew orthomodular posets* (`arXiv:2502.01266v1`), together with formal counterexample witnesses and amended statements in `Papers/arxiv_2502_01266/`.

### 1. Example 3.8 (`main.tex` lines 248–263): Exclusion of `|A| = 2`

- **Compiled statement**: Example 3.8 defines the atom–coatom orthoposet $\mathbf{P} = (A \cup A' \cup \{0, 1\}, \le, {}', 0, 1)$ for arbitrary disjoint sets $A, A'$ of equal cardinality and states that $\mathbf{P}$ is a strong skew orthomodular poset (noting on line 262 that when $|A| = 2$, $\mathbf{P}$ is a non-orthomodular lattice).
- **Note**: Every strong skew orthomodular poset is skew orthomodular (taking $A = \{x\}$), and by Lemma 3.2 every lattice that is skew orthomodular is an orthomodular lattice. When $|A| = 2$, $\mathbf{P}$ is order-isomorphic to the six-element benzene ortholattice $O_6$ (`BenzeneO6`), which is neither skew orthomodular nor strong skew orthomodular: on line 253, for $B = \{b\}$ and $a = c'$ with $A = \{b, c\}$, $A \setminus \{c\} = \{b\}$ has upper cone $U(\{b\}) = \{b, c', 1\} \ne \{c', 1\} = U(c')$.
- **Formal witness & repair**:
  - `chajdaPosetFin2OrderIso` and `chajdaPosetOrderIsoBenzeneO6` establish `ChajdaPoset α ≃o BenzeneO6` whenever `α ≃ Fin 2`.
  - `not_isSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2` and `not_isStrongSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2` prove that `ChajdaPoset α` fails both properties when `α ≃ Fin 2`.
  - `isStrongSkewOrthomodularPoset_chajdaPoset_iff` proves the sharp equivalence `IsStrongSkewOrthomodularPoset (ChajdaPoset α) ↔ ¬ Nonempty (α ≃ Fin 2)`.

### 2. Proposition 4.6(ii) (`main.tex` line 536): Missing `Min` on Right-Hand Side

- **Compiled statement**: Proposition 4.6(ii) is printed as
  $$\mathrm{Min}\, UL(U(x, x'), y) \approx U(L(x, y), L(x', y)).$$
- **Note**: As seen in the first line of the paper's own proof on line 544 ($T(x, x, z) \approx \mathrm{Min}\, U(L(x, z), L(x', z))$), the right-hand side requires $\mathrm{Min}$. Without $\mathrm{Min}$ on the right-hand side, the equivalence fails on every nontrivial orthoposet: on the two-element Boolean algebra `Bool` at $x = 0, y = 0$, condition (i) holds while the left-hand side of (ii) is $\{0\}$ and the un-repaired right-hand side is $U(0) = \{0, 1\}$.
- **Formal witness & repair**:
  - `not_pixleyOp_identities_iff_unrepaired_bool` disproves the un-repaired equivalence on `Bool`.
  - `pixleyOp_identities_iff` proves the equivalence in every orthoposet with `Order.minimalElements` restored on the right-hand side.

### 3. Corollary 5.2 (`main.tex` lines 615–617): Standing Ascending Chain Condition

- **Compiled statement**: Corollary 5.2 states that every Boolean poset satisfies conditions (1) and (2) and hence $\odot$ and $\to$ form an adjoint pair, without repeating the ascending chain condition (ACC) introduced at the start of Section 5 (line 567).
- **Note**: Conditions (1) and (2) hold in every Boolean poset without ACC, whereas the equivalence $\mathrm{Max}\, L(b, U(a, b')) \le c \iff L(b, U(a, b')) \le c$ in Theorem 5.1 relies on Section 5's standing ACC hypothesis.
- **Formalization note & repair**:
  - `booleanPoset_adjointCond1_and_adjointCond2` proves conditions (1) and (2) unconditionally for every Boolean poset.
  - `booleanPoset_sharpConj_adjoint_sharpImp` states the adjointness equivalence with explicit `[WellFoundedGT P]`.

### 4. Remark 5.3 (`main.tex` lines 631–637): Set-Valued `x → y` in Modus Ponens

- **Compiled statement**: Remark 5.3 writes $x \to y = x \to y \implies (x \to y) \odot x \le y$, treating the set-valued operator $x \to y = \mathrm{Min}\, U(x', L(x, y))$ as an element of $P$.
- **Note**: By Theorem 5.1, $\{z\} \le x \to y$ implies $z \odot x \le \{y\}$ for any element $z \in P$, and in particular $w \odot x \le \{y\}$ whenever $x \to y = \{w\}$ is a singleton. In a non-lattice Boolean poset satisfying ACC, (1), and (2), $x \to y$ can have two incomparable minimal elements $w_1 \ne w_2$, in which case neither $w_1 \odot x \le \{y\}$ nor $w_2 \odot x \le \{y\}$ holds.
- **Formal witness & repair**:
  - `sharpImp_modusPonens_of_le` and `sharpImp_singleton_modusPonens` prove the general elementwise and singleton Modus Ponens laws.
  - `booleanPoset12_sharpImp_not_singleton_modusPonens_counterexample` shows that in `BooleanPoset12`, `sharpImp .aCompl .c = {.dCompl, .bCompl}` has two minimal elements with neither `Order.SetStrongLe (sharpConj .dCompl .aCompl) {.c}` nor `Order.SetStrongLe (sharpConj .bCompl .aCompl) {.c}` holding.

## Source & Attribution

- **Title**: *Derived operators on skew orthomodular and strong skew orthomodular posets*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2025 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01266 (`arXiv:2502.01266v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Summary

All definitions, constructions, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `arXiv:2502.01266v1` are formalized inside `namespace Papers.arxiv_2502_01266` on canonical `Mathlib` and `PaperLib` order-theoretic and orthoposet structures (`Orthoposet`, `OrthomodularPoset`, `ComplOrthomodularLattice`, `Order.IsDistributivePoset`, `Order.SetStrongLe`, `Order.minimalElements`, `Order.maximalElements`):

- **Section 2 (Basic concepts)**: Nonemptiness of upper/lower cones in bounded posets, existence of minimal and maximal elements under descending/ascending chain conditions (`WellFoundedLT`/`WellFoundedGT`), antitone involutions (`IsAntitoneInvolution`), and the equivalence of ACC and DCC on orthoposets (`orthoposet_wellFoundedGT_iff_wellFoundedLT`).
- **Section 3 (Skew orthomodular posets)**: Skew orthomodular posets (`IsSkewOrthomodularPoset`) and dual-law equivalence (`skewOrthomodular_iff_dual`), forbidden six-element benzene sublattice (`BenzeneO6`, Figure 1, Lemma 3.1), equivalence with orthomodular posets when orthogonal suprema exist (Lemma 3.2), strong skew orthomodular posets (`IsStrongSkewOrthomodularPoset`, Definition 3.3) and supremum/infimum recognition (Lemma 3.4), reduction of upper/lower cones to maximal/minimal elements under chain conditions (Lemma 3.5), complement duality of maximal and minimal elements (Lemma 3.6), antichain characterization of strong skew orthomodularity under ACC (Corollary 3.7), the atom–coatom family `ChajdaPoset α` (Example 3.8), and the 10-element Figure 2 poset (`Fig2Poset`).
- **Section 4 (Sharp and flat operators in posets)**: The sharp (`sharpOp`), flat (`flatOp`), and commutator (`commutatorOp`) operators, the binary compatibility relation (`Compat`), four-way equivalence of Larmerová–Rachůnek distributive poset identities (`distributivePoset_tfae`) and Boolean posets (`IsBooleanPoset`), skew orthomodularity and universal compatibility in Boolean posets (Lemma 4.1), the 12-element non-lattice Boolean poset of Figure 3 (`BooleanPoset12`, together with the non-collinear-endpoint contrast poset `Fig3Poset`), the 13-part orthoposet calculus (Proposition 4.2), identities for comparable elements in skew orthomodular posets (Proposition 4.3), equivalence of `a C b`, `b C a`, and `c(a, b) = {1}` in strong skew orthomodular posets (Theorem 4.4), converse skew orthomodularity from symmetric compatibility (Proposition 4.5), and the ternary Pixley operator (`pixleyOp`, Proposition 4.6 and Corollary 4.7).
- **Section 5 (Adjointness in orthoposets)**: Sharp conjunction (`sharpConj`) and sharp implication (`sharpImp`), cone-inclusion conditions (1) and (2) (`AdjointCond1`, `AdjointCond2`) and their De Morgan equivalence (`adjointCond1_iff_adjointCond2`), the adjointness theorem under ACC (Theorem 5.1), satisfaction of conditions (1) and (2) and adjointness in Boolean posets (Corollary 5.2), and Modus Ponens (Remark 5.3).

Four minor statement discrepancies identified during formalization (regarding the `|A| = 2` boundary case of Example 3.8, a missing `Min` operator on the right-hand side of Proposition 4.6(ii), the standing ACC hypothesis in Corollary 5.2, and singleton/elementwise formulation of Remark 5.3) are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2502_01266/SkewOrthomodular.lean`](Papers/arxiv_2502_01266/SkewOrthomodular.lean): Section 2 preliminaries, Section 3 skew and strong skew orthomodular poset theory (Lemmas 3.1–3.2, Definition 3.3, Lemmas 3.4–3.6, Corollary 3.7), and Section 4 distributive and Boolean posets.
- [`Papers/arxiv_2502_01266/Constructions.lean`](Papers/arxiv_2502_01266/Constructions.lean): Example 3.8 (`ChajdaPoset α`, exact `|α| ≠ 2` characterization, `|α| ∈ {0, 1, 3}` Boolean algebras, `|α| ≥ 4` non-orthomodular non-lattice properties) and Figure 2 (`Fig2Poset`).
- [`Papers/arxiv_2502_01266/PosetExamples.lean`](Papers/arxiv_2502_01266/PosetExamples.lean): Lemma 4.1(i), the 12-element non-lattice Boolean poset of Figure 3 (`BooleanPoset12`), and the non-collinear-endpoint contrast poset (`Fig3Poset`).
- [`Papers/arxiv_2502_01266/SharpFlat.lean`](Papers/arxiv_2502_01266/SharpFlat.lean): Section 4 sharp, flat, commutator, compatibility, and Pixley operators (Lemma 4.1, Propositions 4.2–4.3, Theorem 4.4, Propositions 4.5–4.6, Corollary 4.7).
- [`Papers/arxiv_2502_01266/Adjointness.lean`](Papers/arxiv_2502_01266/Adjointness.lean): Section 5 sharp conjunction, sharp implication, adjointness under ACC (Theorem 5.1), Boolean poset adjointness (Corollary 5.2), and Modus Ponens (Remark 5.3).

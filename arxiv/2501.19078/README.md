# Generalized Jordan Derivations of Unital Algebras (`arXiv:2501.19078`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Dominik Benkovič and Mateja Grašič, *Generalized Jordan derivations of unital algebras* (`arXiv:2501.19078`), covering all definitions, lemmas, propositions, theorems, corollaries, remarks, and counterexamples across Sections 1–4.

## Source & Attribution

- **Title**: *Generalized Jordan derivations of unital algebras*
- **Author(s)**: Dominik Benkovič, Mateja Grašič
- **Copyright**: Copyright © 2025 Dominik Benkovič, Mateja Grašič (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.19078 (`arXiv:2501.19078v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, lemmas, corollaries, and separating counterexamples in `main.tex` (Sections 1–4) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical upstream structures (`FormalTriangular`, `NestAlgebra.nestAlgebra`, `ContinuousLinearMap.finiteRankTwoSidedIdeal`, `VonNeumannAlgebra`) and supplying self-contained Lean 4 proofs of the invoked literature theorems of Brešar (1988, 2016), Jacobson–Rickart (1950), and Zhang–Yu (2006). External Lean callers should `open scoped Papers.arxiv_2501_19078` to enable the Jordan product notation `∘ⱼ` and the scoped `Subalgebra` module/scalar-action and `Submodule` lattice instances when elaborating `centSubmodule 𝕜 S ⊔ derSubmodule 𝕜 S` on concrete operator and nest algebras.

## Module Map

- [`Papers/arxiv_2501_19078.lean`](Papers/arxiv_2501_19078/): Root umbrella importing all formalization modules.
- [`Papers/arxiv_2501_19078/Defs.lean`](Papers/arxiv_2501_19078/Defs.lean): Jordan product `x ∘ⱼ y`, operator subspaces (`Der`, `JDer`, `Cent`, `JCent`, `QJCent`, `QJDer`, `GJDer`), pair-derivations, generalized centers `Z_J(A)` and `Z_Q(A)`, inclusion chains, idempotent-generated subalgebra `R(A)`, upper triangular matrix subalgebra `T_n(A)`, and Peirce annihilation condition `(Lie0_2)`.
- [`Papers/arxiv_2501_19078/GenJordanDer.lean`](Papers/arxiv_2501_19078/GenJordanDer.lean): Section 2 decomposition `GJDer(A) = QJCent(A) ⊔ QJDer(A)` (Theorem 2.1(a)), intersection `QJCent(A) ⊓ QJDer(A) = JCent(A)` (Theorem 2.1(b)), Jordan `{f, g}`-derivation identity, Example 1 on `T_2(A)`, and Remark 2.2 on `T_n(A)`.
- [`Papers/arxiv_2501_19078/QuasiJordanCent.lean`](Papers/arxiv_2501_19078/QuasiJordanCent.lean): Section 3 characterizations of `QJCent(A)` and `JCent(A)` via `Z_Q(A)` and `Z_J(A)` (Theorem 3.1), Corollary 3.2, Remark 3.3, and Subsection 3.1 applications to matrix algebras `M_n(A)` (Proposition 3.4), semiprime algebras (Proposition 3.5), standard operator algebras, `B(E)`, and von Neumann algebras.
- [`Papers/arxiv_2501_19078/TriangularJordanCent.lean`](Papers/arxiv_2501_19078/TriangularJordanCent.lean): Subsection 3.2 characterizations for idempotent-generated algebras (Proposition 3.6), algebras satisfying `(Lie0_2)` (Proposition 3.7), formal triangular algebras `FormalTriangular A B M` (Corollary 3.8), upper triangular matrix algebras `T_n(A)`, and nest algebras `T(N)` (Corollary 3.9).
- [`Papers/arxiv_2501_19078/QuasiJordanCentExamples.lean`](Papers/arxiv_2501_19078/QuasiJordanCentExamples.lean): Sections 3.3–3.4 PI/Grassmann algebras (`QJCent(A) = JCent(A) ≠ Cent(A)`) with `ℤ/2`-grading `A₀ ⊕ A₁` (`A₀ = Z(A)`) and the `4 × 4` algebra separating `Cent(A) < JCent(A) < QJCent(A)`.
- [`Papers/arxiv_2501_19078/QuasiJordanDer.lean`](Papers/arxiv_2501_19078/QuasiJordanDer.lean): Section 4 disjointness `JCent(A) ⊓ JDer(A) = ⊥`, decomposition criterion, `4 × 4` counterexample separating `QJDer(A)` from `JCent(A) ⊔ JDer(A)`, Lemma 4.1, Proposition 4.2, and Proposition 4.4.
- [`Papers/arxiv_2501_19078/MatrixJordanDer.lean`](Papers/arxiv_2501_19078/MatrixJordanDer.lean): Generation of `M_n(A)` (`n ≥ 2`) by idempotents, the Jacobson–Rickart theorem `JDer(M_n(A)) = Der(M_n(A))`, and Corollary 4.3 `QJDer(M_n(A)) = Cent(M_n(A)) ⊔ Der(M_n(A))`.
- [`Papers/arxiv_2501_19078/JordanDerSemiprime.lean`](Papers/arxiv_2501_19078/JordanDerSemiprime.lean): Brešar's (1988) theorem `JDer(A) = Der(A)` on unital semiprime algebras.
- [`Papers/arxiv_2501_19078/SemiprimeJordanDer.lean`](Papers/arxiv_2501_19078/SemiprimeJordanDer.lean): Corollary 4.6 `QJDer(A) = Cent(A) ⊔ Der(A)` on unital semiprime algebras (including standard operator algebras, `B(E)`/`B(H)`, and von Neumann algebras), Brešar's (2016) characterization of Jordan `{f, g}`-derivations, and Theorem 2.3 `GJDer(A) = Cent(A) ⊔ Der(A)`.
- [`Papers/arxiv_2501_19078/TriangularJordanDer.lean`](Papers/arxiv_2501_19078/TriangularJordanDer.lean): Section 4 Zhang–Yu theorem `JDer(Tri(A, M, B)) = Der(Tri(A, M, B))`, Corollary 4.5 `QJDer(Tri(A, M, B)) = Cent(Tri(A, M, B)) ⊔ Der(Tri(A, M, B))`, applications to `T_n(A)` (`n ≥ 2`) and nest algebras `T(N)` (covering both `T(N) ≠ B(H)` and `T(N) = B(H)`), and concrete Hilbert-space witnesses.
- `## Formalization Notes`: Formalization formalization notes (`None.`).

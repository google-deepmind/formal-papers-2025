# Countable Separation Property for Associative Algebras (`arXiv:2510.25455`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexey Petukhov, *Countable separation property for associative algebras* (`arXiv:2510.25455`, `TStabArx.tex`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. Five minor literal statement discrepancies in the preprint are repaired and documented with machine-checked counterexamples in `## Formalization Notes`; standard implicit nonzero-ideal conventions are made explicit throughout.

## Formalization Notes

All statements below refer to the compiled LaTeX source `TStabArx.tex` of Alexey Petukhov, *Countable separation property for associative algebras* (`arXiv:2510.25455`). Every counterexample and amended theorem is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Theorem 2(a) and E-CSP remark require $n \ne 1$ (`TStabArx.tex:90–95`)**
   - *Source statement*: Theorem 2(a) asserts that for any $n$ and any two-sided ideal $I \subset F_n(\mathbb{K})$, $I \cap F_n(\underline{\mathbb{K}}) \ne (0)$ (and line 95 remarks that $F_n(\underline{\mathbb{K}})$ is E-CSP).
   - *Discrepancy*: For $n = 1$, $F_1(\mathbb{K}) \cong \mathbb{K}[X]$ and $F_1(\underline{\mathbb{K}}) \cong \underline{\mathbb{K}}[X]$. Whenever $\mathbb{K}$ contains a transcendental element $t$ over $\underline{\mathbb{K}}$ (for instance $\mathbb{K} = \mathbb{Q}(t)$), the nonzero ideal $I = (X - t) \subset \mathbb{K}[X]$ has $I \cap \underline{\mathbb{K}}[X] = (0)$. Moreover, $F_1(F)$ fails E-CSP over *every* field $F$ (extending by $F(t)$).
   - *Formalization & repair*: Proved as [`Papers.arxiv_2510_25455.counterexample_theorem_2_a_fin_one`](Papers/arxiv_2510_25455/FreeAlgebraCSP.lean) and [`Papers.arxiv_2510_25455.not_hasECSP_freeAlgebra_fin_one`](Papers/arxiv_2510_25455/FreeAlgebraCSP.lean); the sharp statement for all $n \ne 1$ ($n = 0$ and $n \ge 2$, with $I \ne \perp$) is proved in [`theorem_2_a_ecsp`](Papers/arxiv_2510_25455/FreeAlgebraCSP.lean), [`theorem_2_a`](Papers/arxiv_2510_25455/FreeAlgebraCSP.lean), and [`theorem_2_a_line95`](Papers/arxiv_2510_25455/FreeAlgebraCSP.lean).

2. **Theorem 1(b) endomorphism ring condition (`TStabArx.tex:53`)**
   - *Source statement*: Assumes $A \otimes_{\mathbb{K}} \widetilde{\mathbb{K}}$ admits a faithful simple module $M$ with $\mathrm{Hom}_{A \otimes_{\mathbb{K}} \widetilde{\mathbb{K}}}(M, M) = \mathbb{K}$.
   - *Discrepancy*: Elements of $\widetilde{\mathbb{K}}$ act centrally on $A \otimes_{\mathbb{K}} \widetilde{\mathbb{K}}$ and therefore embed into $\mathrm{End}_{A \otimes_{\mathbb{K}} \widetilde{\mathbb{K}}}(M)$ whenever $M \ne 0$, so the literal condition $= \mathbb{K}$ fails for every nontrivial module when $\widetilde{\mathbb{K}} \supsetneq \mathbb{K}$. The proof (`TStabArx.tex:189–203`) uses the intended condition $= \widetilde{\mathbb{K}}$.
   - *Formalization & repair*: [`Papers.arxiv_2510_25455.not_hasScalarEnd_of_proper_extension`](Papers/arxiv_2510_25455/Stabilization.lean) proves the obstruction for proper extensions $\widetilde{\mathbb{K}} \supsetneq \mathbb{K}$; [`theorem_1_b`](Papers/arxiv_2510_25455/Stabilization.lean) formalizes the intended `HasScalarEnd Ktilde` hypothesis, and [`theorem_1_b_literal`](Papers/arxiv_2510_25455/Stabilization.lean) deduces the literal statement as a corollary.

3. **Domain equivalence between CSP and E-stabilization (`TStabArx.tex:80`)**
   - *Source statement*: *"if $A$ is a domain then $A$ is CSP if and only if $A$ E-stabilizes."*
   - *Discrepancy*: *"E-stabilizes"* is a typographical slip for *"stabilizes"* (the next sentence states the E-CSP equivalence). A domain satisfying CSP need not satisfy E-CSP over its base field: for $A = \mathbb{C}$ over $\mathbb{K} = \mathbb{R}$, $\mathbb{C}$ is a field (hence a domain satisfying CSP), whereas the multiplication kernel in $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C}$ contains $i \otimes 1 - 1 \otimes i \ne 0$ and misses $(\mathbb{C} \setminus \{0\}) \otimes 1$.
   - *Formalization & repair*: Proved as [`Papers.arxiv_2510_25455.complex_over_real_isDomain_hasCSP_not_eStabilizes`](Papers/arxiv_2510_25455/Defs.lean); the two sharp domain equivalences are proved in [`hasCSP_iff_stabilizes_of_isDomain`](Papers/arxiv_2510_25455/Defs.lean) and [`hasECSP_iff_eStabilizes_of_isDomain`](Papers/arxiv_2510_25455/Defs.lean).

4. **Lemma 2 (differential separation lemma) requires finite-dimensionality of $V$ (`TStabArx.tex:222–224`)**
   - *Source statement*: States $\bigcap_{I \in \mathrm{Var}(V)} I \ne 0$ for an arbitrary nonzero subspace $V \subset A$ (though the proof proceeds by induction on $d := \dim_{\mathbb{K}} V$).
   - *Discrepancy*: When $V$ is infinite-dimensional, the conclusion fails. On $A = V = \mathbb{Q}[X]$ over $\mathbb{Q}$ with the Euler derivation $D = X \frac{d}{dX}$, the differential center of $\mathbb{Q}(X)$ is $\mathbb{Q}$, and every principal ideal $(X^{n+1})$ is nonzero and $D$-differential (hence in $\mathrm{Var}(A)$), yet $\bigcap_{n \ge 0} (X^{n+1}) = (0)$.
   - *Formalization & repair*: Proved as [`Papers.arxiv_2510_25455.euler_derivation_trivial_diff_center`](Papers/arxiv_2510_25455/DifferentialCSP.lean) and [`Papers.arxiv_2510_25455.counterexample_lbslr1_infinite_dim`](Papers/arxiv_2510_25455/DifferentialCSP.lean); the sharp finite-dimensional lemma (`[FiniteDimensional K V]`, `V ≠ ⊥`) is proved in [`lemma_differential_var_intersection`](Papers/arxiv_2510_25455/DifferentialCSP.lean) and used to prove [`theorem_3`](Papers/arxiv_2510_25455/DifferentialCSP.lean).

5. **Polynomial ring $\mathbb{K}[x]$ CSP claim and equivalence to infinitely many irreducibles (`TStabArx.tex:70`)**
   - *Source statement*: Asserts that *"$\mathbb{K}[x]$ is \underline{not} CSP for all fields $\mathbb{K}$ --- this is equivalent to the statement that there are infinitely many irreducible polynomials over any field."*
   - *Discrepancy*: Over every field $\mathbb{K}$, Euclid's construction yields infinitely many monic irreducible polynomials in $\mathbb{K}[X]$. Nevertheless, $\mathbb{K}[X]$ satisfies CSP (and stabilizes, as a domain) whenever $\mathbb{K}$ is countable: over $\mathbb{Q}$, $\mathbb{Q}[X]$ is countable and nontrivial and thus satisfies both CSP and stabilization, giving a counterexample to both the unconditional negation and the claimed equivalence. Over an arbitrary field $\mathbb{K}$, $\mathbb{K}[X]$ satisfies CSP if and only if $\mathbb{K}$ is countable (in particular, it fails CSP when $\mathbb{K}$ is uncountable), whereas E-CSP over $\mathbb{K}$ fails unconditionally for every field $\mathbb{K}$ upon extending scalars to $\mathbb{K}(t)$.
   - *Formalization & repair*: Proved as [`Papers.arxiv_2510_25455.polynomial_rat_hasCSP_and_infinite_irreducibles`](Papers/arxiv_2510_25455/Defs.lean), [`polynomial_infinite_irreducible`](Papers/arxiv_2510_25455/Defs.lean), [`polynomial_infinite_irreducible_monic`](Papers/arxiv_2510_25455/Defs.lean), [`hasCSP_polynomial_iff_countable`](Papers/arxiv_2510_25455/Defs.lean), [`not_hasCSP_polynomial_of_uncountable`](Papers/arxiv_2510_25455/Defs.lean), and [`not_hasECSP_polynomial`](Papers/arxiv_2510_25455/Defs.lean).

### Minor Typographical Notes

- **Line 95 (`TStabArx.tex:95`)**: The text prints "$F_n(\mathbb{K})\backslash(0)$ and $F_{\mathbb{N}}(\mathbb{K})\backslash(0)$" where the intended countable E-separating sets are $F_n(\underline{\mathbb{K}})\backslash(0)$ and $F_{\mathbb{N}}(\underline{\mathbb{K}})\backslash(0)$ over the prime subfield $\underline{\mathbb{K}}$; [`theorem_2_a_line95`](Papers/arxiv_2510_25455/FreeAlgebraCSP.lean) and [`theorem_2_b_line95`](Papers/arxiv_2510_25455/FreeAlgebraCSP.lean) formalize the intended statements.
- **Line 103 (`TStabArx.tex:103`)**: In Remark 1 (Jason Bell's remark), the text prints *"$\underline{A}$ is countable, $A$ is an associative algebra and $A\cong\underline{A}\otimes_{\underline{\mathbb{K}}}\mathbb{K}$"*, intending $\underline{A}$ is an associative algebra over $\underline{\mathbb{K}}(c_{ij}^k)$ and $A \cong \underline{A} \otimes_{\underline{\mathbb{K}}(c_{ij}^k)} \mathbb{K}$; [`bellSubalgebra`](Papers/arxiv_2510_25455/Stabilization.lean) and [`bellTensorEquiv`](Papers/arxiv_2510_25455/Stabilization.lean) formalize the intended $\underline{\mathbb{K}}(c_{ij}^k)$-algebra and base-change isomorphism.

## Source & Attribution

- **Title**: *Countable separation property for associative algebras*
- **Author(s)**: Alexey Petukhov
- **Copyright**: Copyright © 2025 Alexey Petukhov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25455 (`arXiv:2510.25455v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2510_25455`, built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (proved under standard Lean axioms):

| Module | Contents |
|:--- |:--- |
| [`PaperLib/RingTheory/SimpleModule/CountableEnd.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/SimpleModule/CountableEnd.lean) | Quillen–Dixmier lemma and Quillen–Dixmier–Schur endomorphism theorem (`IsSimpleModule.exists_smul_eq_of_rank_le_aleph0`) |
| [`PaperLib/Algebra/FreeAlgebra/Primitive.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/FreeAlgebra/Primitive.lean) | Explicit faithful simple left module construction proving primitivity of `FreeAlgebra K ι` (`FreeAlgebra.exists_isSimpleModule_annihilator_bot`) and countable-rank bound |
| [`PaperLib/RingTheory/Derivation/Ideal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/Derivation/Ideal.lean) | Differential ideals, differential span/core, quotients, and localized derivations |
| [`PaperLib/FieldTheory/IsAlgClosed/Steinitz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/IsAlgClosed/Steinitz.lean) | Transcendence degree existence (`IsAlgClosed.exists_trdeg_eq`) and cardinality formulas for algebraically closed fields |
| [`Papers/arxiv_2510_25455/Defs.lean`](Papers/arxiv_2510_25455/Defs.lean) | `IsSeparating`, `HasCSP`, `IsESeparating`, `HasECSP`, `IsStabilizing`, `Stabilizes`, `IsEStabilizing`, `EStabilizes`, `HasScalarEnd`, domain equivalences, the `ℂ` over `ℝ` counterexample, and polynomial ring CSP/E-CSP analysis |
| [`Papers/arxiv_2510_25455/Stabilization.lean`](Papers/arxiv_2510_25455/Stabilization.lean) | Monotone finite-dimensional exhaustions, `stabilization_lemma` (Lemma 1), `theorem_1_a`, `theorem_1_b`, `theorem_1_b_literal`, Quillen–Dixmier–Schur and countably generated `ℂ`-algebra corollaries, non-vacuity on `Module.End ℚ (Fin 2 → ℚ)`, and Jason Bell's `bellSubfield` / `bellSubalgebra` construction |
| [`Papers/arxiv_2510_25455/DifferentialCSP.lean`](Papers/arxiv_2510_25455/DifferentialCSP.lean) | `HasTrivialDiffCenter`, `IsDiffStabilizing`, `lemma_differential_var_intersection` (Lemma 2), Euler-derivation counterexample without finite-dimensionality, and `theorem_3` (Theorem 3) |
| [`Papers/arxiv_2510_25455/FreeAlgebraCSP.lean`](Papers/arxiv_2510_25455/FreeAlgebraCSP.lean) | Prime-subfield base change, `n = 1` counterexamples, sharp `theorem_2_a` (`n ≠ 1`), `theorem_2_b` (`ℕ`, direct and via filtration), and `corollary_1` dichotomy |

## Formalized Results Summary

- **Definitions & Introductory Equivalences** (Definitions 1–2, [`Defs.lean`](Papers/arxiv_2510_25455/Defs.lean)):
  - Separating sequences and CSP (`IsSeparating`, `HasCSP`), equivalence with separating countable families of nonzero two-sided ideals (`hasCSP_iff_exists_countable_ideals`), countable and division-ring cases (`hasCSP_of_countable`, `hasCSP_of_divisionRing`), and ring-equivalence invariance (`hasCSP_congr`).
  - Extension-stable CSP (`IsESeparating`, `HasECSP`), implication `HasECSP.hasCSP`, universe-polymorphic extension lifting (`IsESeparating.forall_universe`), and algebra-equivalence invariance (`hasECSP_congr`).
  - Stabilization and E-stabilization (`IsStabilizing`, `Stabilizes`, `IsEStabilizing`, `EStabilizes`), eventual ideal membership (`IsStabilizing.eventually_mem`, `IsEStabilizing.eventually_mem`), sharp domain equivalences (`hasCSP_iff_stabilizes_of_isDomain`, `hasECSP_iff_eStabilizes_of_isDomain`), and the refutation `complex_over_real_isDomain_hasCSP_not_eStabilizes` of the literal domain claim at `TStabArx.tex:80`.
  - Scalar endomorphism condition (`HasScalarEnd`), equivalence with `algebraMap` surjectivity, and connection to `TauCeti`'s `(⊥ : Ideal A).IsPrimitive`.
  - Polynomial ring CSP/E-CSP analysis (`TStabArx.tex:70`): Euclid's theorem (`polynomial_infinite_irreducible`, `polynomial_infinite_irreducible_monic`), sharp CSP characterization (`hasCSP_polynomial_iff_countable`, `not_hasCSP_polynomial_of_uncountable`), unconditional failure of E-CSP (`not_hasECSP_polynomial`), and the `ℚ[X]` counterexample `polynomial_rat_hasCSP_and_infinite_irreducibles`.
- **Lemma 1, Theorem 1, Corollaries, and Remark 1** ([`Stabilization.lean`](Papers/arxiv_2510_25455/Stabilization.lean)):
  - Monotone finite-dimensional exhaustions (`exists_finiteDimensional_exhaustion_ne_bot`) and uniform ideal-variety separation lemma `stabilization_lemma` / `stabilization_lemma_fin` (Lemma 1) proved via Jacobson density (`jacobson_density`) and flatness right-exactness (`Module.Flat.rTensor_exact`).
  - Theorem 1 (`TStabArx.tex:51–54`): `theorem_1_a`, `theorem_1_a_seq`, `theorem_1_b` (with `HasScalarEnd Ktilde`), `theorem_1_b_literal` (with literal `HasScalarEnd K`), `not_hasScalarEnd_of_proper_extension`, and the noncommutative witness `non_vacuity_theorem_1`.
  - Quillen–Dixmier–Schur and `ℂ`-algebra corollaries (`TStabArx.tex:56–57`): `hasScalarEnd_of_isAlgClosed_uncountable`, `theorem_1_a_of_isAlgClosed_uncountable`, `rank_le_aleph0_of_algebra_adjoin_eq_top`, `complex_primitive_of_countable_adjoin`, and `hasECSP_complex_of_isPrimitive_of_countable_adjoin`.
  - Remark 1 (Jason Bell's remark, `TStabArx.tex:97–106`): countable subfield `bellSubfield`, countable subalgebra `bellSubalgebra`, isomorphism `bellTensorEquiv : (bellSubalgebra K A b) ⊗[bellSubfield K A b] K ≃ₐ[bellSubfield K A b] A`, and `hasECSP_bellSubalgebra_of_theorem_1` / `bellSubalgebra_separates_ideal`.
- **Differential Countable Separation Property (Lemma 2 and Theorem 3)** ([`DifferentialCSP.lean`](Papers/arxiv_2510_25455/DifferentialCSP.lean)):
  - Trivial differential center in `FractionRing A` (`HasTrivialDiffCenter`) and differential stabilization (`IsDiffStabilizing`).
  - Differential separation lemma `lemma_differential_var_intersection` (Lemma 2, requiring `[FiniteDimensional K V]` and `V ≠ ⊥`), together with the infinite-dimensional Euler-derivation counterexample `counterexample_lbslr1_infinite_dim`.
  - Differential stabilization theorem `theorem_3` (Theorem 3, `TStabArx.tex:128–131, 215–247`) and witness `non_vacuity_theorem_3` on `ℚ[X]`.
- **Theorem 2 (Free Associative Algebras) and Corollary 1** ([`FreeAlgebraCSP.lean`](Papers/arxiv_2510_25455/FreeAlgebraCSP.lean)):
  - Prime-subfield countability and tensor equivalence `freeAlgebraTensorEquiv : FreeAlgebra F ι ⊗[F] Ktilde ≃ₐ[F] FreeAlgebra Ktilde ι`.
  - Explicit `n = 1` counterexamples (`counterexample_theorem_2_a_fin_one`, `not_hasECSP_freeAlgebra_fin_one`) and sharp Theorem 2(a) for all `n ≠ 1` (`theorem_2_a_ecsp`, `theorem_2_a`, `theorem_2_a_line95`), derived from `FreeAlgebra.exists_isSimpleModule_annihilator_bot`, `IsSimpleModule.exists_smul_eq_of_rank_le_aleph0`, and `IsAlgClosed.exists_trdeg_eq`.
  - Theorem 2(b) on countably many generators (`theorem_2_b_ecsp`, `theorem_2_b`, `theorem_2_b_via_filtration`, `theorem_2_b_line95`).
  - Dichotomy for two-generator homomorphisms (`exists_stabilizing_freeAlgebra_fin_two`, `corollary_1`, `corollary_1_existential`) and branch-separation witness `non_vacuity_corollary_1`.

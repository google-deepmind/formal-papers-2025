# Association Scheme on Triples from the Unitary Group (`arXiv:2511.01604v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jose Maria P. Balmaceda, Dom Vito A. Briones, and Joris N. Buloron, *"Association Scheme on Triples from the Unitary Group"* (`arXiv:2511.01604v2`, `2025-11-27` source), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record minor statement discrepancies observed between the compiled preprint source `current.tex` (`arXiv:2511.01604v2`, `2025-11-27` source) and the Lean 4 formalization under `Papers/arxiv_2511_01604/`.

### 1. Coset Domain for $\{b_5, \dots, b_{q+4}\}$ (Section 3, `current.tex` lines 407–408)

- **Source statement**: Prior to Eq. (3) and Eq. (4), the text writes: *"let $\{b_5, \ldots, b_{q+4}\}$ be a complete set of coset representatives for $F^\times / F_0^\times$."*
- **Formalization note**: Since $|F^\times| = q^2 - 1$ and $|F_0^\times| = q - 1$, the full quotient $F^\times / F_0^\times$ has cardinality $(q^2 - 1)/(q - 1) = q + 1$, whereas $\{5, \dots, q + 4\}$ has cardinality $q$. The $q$ nontrivial relations $R_5, \dots, R_{q+4}$ correspond bijectively to the $F_0^\times$-cosets in $F \setminus \ker T = \{b \in F^\times : b + \overline{b} \ne 0\}$ (which has size $q^2 - q = q(q - 1)$, yielding $q$ cosets), while the single remaining $F_0^\times$-coset in $F^\times$ is $\ker T \setminus \{0\}$ (yielding $R_4$): this coset is $F_0^\times$ itself when $\mathrm{char}(F) = 2$, and $a F_0^\times$ (for any nonzero $a \in \ker T$, with $F_0^\times$ instead being one of the $q$ cosets in $F \setminus \ker T$) when $\mathrm{char}(F) \ne 2$.
- **Lean verification**: `errata_cosets_fUnits_mod_f0Units` (`Papers/arxiv_2511_01604/UnitaryAST.lean`) proves `Nat.card (UnitsCosetQuotient F σ) = qParam F σ + 1`, `Nat.card (UnitsCosetQuotient F σ) ≠ qParam F σ`, and `Nat.card (TraceNeZeroCosetQuotient F σ) = qParam F σ`; `UnitaryTransversal` and `nonempty_unitaryTransversal` parameterize $\{b_t\}_{t < q}$ as a complete transversal of $(F \setminus \ker T)/F_0^\times$.

### 2. Even-Characteristic Exponent Range in Remark 3.1 (Section 3, `current.tex` lines 452–455)

- **Source statement**: Remark 3.1 states: *"Since $F_0^\times \subseteq \operatorname{Ker} T$, we may choose $a = \alpha^{q+1}$ and $b_i = \alpha^{(q+1)+i}$ for $i \in \{4, \ldots, q+4\}$ in Eq. (3) and Eq. (4)."*
- **Formalization note**:
  1. The index set $\{4, \dots, q + 4\}$ has $q + 1$ elements, whereas Eq. (4) ranges over the $q$ indices $i \in \{5, \dots, q + 4\}$.
  2. At $i = q + 4$, one has $(q + 1) + (q + 4) = 2q + 5$, and for $q = 2$ on $\mathrm{GF}(4)$ this gives $\alpha^{(2 + 1) + 6} = \alpha^9 = 1 \in F_0^\times \subseteq \ker T$, so $b_{q+4} + \overline{b_{q+4}} = 0$ and $[b_{q+4} u + v + c_{q+4} w] \notin \Omega'$ (similarly, on $\mathrm{GF}(16)$ with $q = 4$ this occurs at $i = 5 \in \{5, \dots, 8\}$, where $(4 + 1) + 5 = 10 = 2(q + 1)$, and in general at $i = q + 1 \in \{5, \dots, q + 4\}$ for every $q = 2^k \ge 4$; shifting the exponent to $b_{4+t} = \alpha^{(q+1)+t}$ for $t \in \{1, \dots, q\}$, i.e., $\alpha^{(q+1)+(i-4)}$ for $i \in \{5, \dots, q + 4\}$, avoids multiples of $q+1$ since $1 \le t \le q < q+1$).
- **Lean verification**: `errata_evenChar_i_eq_q_add_four_in_ker_trace` (`Papers/arxiv_2511_01604/UnitaryAST.lean`) verifies on `GaloisField 2 2` ($q = 2$) that `(Finset.Icc 4 (2 + 4)).card = 3` and that for every nonzero $\alpha \in \mathrm{GF}(4)^\times$, $\alpha^{(2+1)+6} = 1 \in \ker T$; `evenCharTransversal` implements the corrected shift $b_t = \alpha^{(q+1)+(t+1)}$ ($0 \le t < q$, i.e. exponent $(q+1) + (i - 4)$ for $5 \le i \le q + 4$).

### 3. Bound Notation $m$ and Non-Subalgebra Justification in Corollary 3.3 (Section 3, `current.tex` lines 729–746)

- **Source statement**: Corollary 3.3 writes $k, \ell \in \{5, \dots, m\}$ while simultaneously writing $5 \le i \le q + 4$ (where $m = q + 4$), and justifies the final claim *"if $5 \le i \le q + 4$ then $\operatorname{Span}\{A_i\}$ cannot be a nontrivial subalgebra of $\operatorname{Span}\{A_4, \dots, A_{q+4}\}$"* solely by *"since $p_{iii}^i = 0$ for $5 \le i \le q + 4$."*
- **Formalization note**:
  1. Throughout Section 3 of the paper, the AST class count is $m = q + 4$, so $k, \ell \in \{5, \dots, q + 4\}$ (in Lean, `Fin (qParam F σ + 4 + 1)` with `5 ≤ k.val`, `5 ≤ l.val`).
  2. The condition $p_{iii}^i = 0$ shows that if $\mathrm{Span}_{\mathbb{C}}\{A_i\}$ were closed under the ternary product then $A_i^3 = p_{iii}^i A_i = 0$, rather than ruling out closure by itself unless one also establishes $A_i^3 \ne 0$. Using the proved intersection-number formulas, we show unconditionally in characteristic $2$ that for every $5 \le i \le q + 4$, either $b_i^3 + \overline{b_i^3} = 0$ (giving $p_{iii}^4 = q + 1 \ne 0$) or $b_i^3 \in b_\ell F_0^\times$ for some $5 \le \ell \le q + 4$ (giving $p_{iii}^\ell \ne 0$), whence $A_i^3 \ne 0$ and $\mathrm{Span}_{\mathbb{C}}\{A_i\}$ is not closed under the ternary product (`not_span_singleton_closed_ternaryMul_of_charTwo`).

## Source & Attribution

- **Title**: *Association Scheme on Triples from the Unitary Group*
- **Author(s)**: Jose Maria P. Balmaceda, Dom Vito A. Briones, Joris N. Buloron
- **Copyright**: Copyright © 2025 Jose Maria P. Balmaceda, Dom Vito A. Briones, Joris N. Buloron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01604v2 (`arXiv:2511.01604v2`, `2025-11-27`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, propositions, theorems, and corollaries compiled in `current.tex` (with three minor statement adjustments documented in `## Formalization Notes`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Finite-field quadratic involutions (`FiniteField.IsQuadraticInvolution`), Frobenius involutions on `GaloisField`, and Galois fixed subfields (`PaperLib.FieldTheory.Finite.QuadraticInvolution`);
- Hermitian unitary groups `BruhatTits.unitaryGroup` (`PaperLib.Geometry.Building.UnitaryTree`), sesquilinear-form invariance and scalar-characterization lemmas (`TauCeti.LinearAlgebra.Matrix.SesquilinearForm`), and projective lines `ℙ F (Fin 3 → F)`;
- General relational AST theory (`PaperLib.Combinatorics.AssociationScheme.Triple.Defs`), Mesner–Bhattacharya adjacency hypermatrices and ternary spans (`PaperLib.Combinatorics.AssociationScheme.Triple.TernaryAlgebra`), and canonical ASTs from doubly transitive group actions (`PaperLib.Combinatorics.AssociationScheme.Triple.TwoTransitive`).

Non-vacuity is verified across all prime powers `q` (`exists_unitaryAST_intersectionNumbers_of_isPrimePow`) as well as on concrete fields `GaloisField 2 2` ($q = 2$, $A_4^3 = 0$, $p_{555}^4 = 3$, $A_5^3 \notin \mathrm{Span}_{\mathbb{C}}\{A_5\}$) and `GaloisField 3 2` ($q = 3$, $A_4^3 = A_4 \ne 0$).

## Module Structure

- [Papers/arxiv_2511_01604.lean](Papers/arxiv_2511_01604/Umbrella.lean) — Entry-point module re-exporting the formalization.
- [Papers/arxiv_2511_01604/HermitianForm.lean](Papers/arxiv_2511_01604/HermitianForm.lean) — Fixed subfield $F_0$ of order $q$, $F_0^\times$-cosets, standard Hermitian form $B(x, y) = x_0 \sigma(y_1) + x_1 \sigma(y_0) + x_2 \sigma(y_2)$, Witt index $1$, unitary group $U(3, q^2)$, and projective unitary group $PGU(3, q^2)$.
- [Papers/arxiv_2511_01604/IsotropicCone.lean](Papers/arxiv_2511_01604/IsotropicCone.lean) — Projective Hermitian quadratic cone $\mathbb{P}C$, $2$-transitivity of $U(3, q^2)$ on $\mathbb{P}C$, identification of the kernel with $Z(U(3, q^2))$, and faithful $2$-transitive action of $PGU(3, q^2)$.
- [Papers/arxiv_2511_01604/StabilizerOrbits.lean](Papers/arxiv_2511_01604/StabilizerOrbits.lean) — Disjoint-union partition $\mathbb{P}C = \{[u], [v]\} \sqcup \Omega_0 \sqcup \Omega'$, cardinalities $|\Omega_0| = q - 1$, $|\Omega'| = q(q^2 - 1)$, $|\mathbb{P}C| = q^3 + 1$, diagonal form of the two-point stabilizer $U(3, q^2)_{[u], [v]}$, transitivity on $\Omega_0$, and the $q$ orbits of size $q^2 - 1$ on $\Omega'$.
- [Papers/arxiv_2511_01604/UnitaryAST.lean](Papers/arxiv_2511_01604/UnitaryAST.lean) — Canonical and explicit transversal AST constructions (`unitaryRel T`) with $q + 5$ relations, nontrivial valencies $n_4 = q - 1$ and $n_i = q^2 - 1$ ($i \ge 5$), repaired characteristic-$2$ primitive-element transversal (`evenCharTransversal`), real-carrier formalization notes witnesses, projective Hermitian triple invariant `tripleKappa`, and $S_3$-action on nontrivial relations.
- [Papers/arxiv_2511_01604/DegenerateIntersections.lean](Papers/arxiv_2511_01604/DegenerateIntersections.lean) — Intersection numbers $p_{ijk}^\ell$ for $\ell \in \{1, 2, 3, 4\}$, including $p_{144}^1 = p_{424}^2 = p_{443}^3 = q - 1$, $p_{1ji}^1$, $p_{j2i}^2$, $p_{ji3}^3$, $p_{444}^4 = q - 2$, all mixed vanishing cases, and $p_{ijk}^4 \in \{q + 1, 0\}$.
- [Papers/arxiv_2511_01604/NondegenerateIntersections.lean](Papers/arxiv_2511_01604/NondegenerateIntersections.lean) — Characteristic-free trace identities on $\Omega'$, intersection numbers $p_{ijk}^\ell$ for $\ell \ge 5$ (vanishing cases, $\{0, 1\}$-valued parameters $p_{4jk}^\ell$, $p_{i4k}^\ell$, $p_{ij4}^\ell$, and general $p_{ijk}^\ell$), and the multiplicative $F_0^\times$-necessary condition for $p_{ijk}^\ell \ne 0$.
- [Papers/arxiv_2511_01604/TernarySubalgebra.lean](Papers/arxiv_2511_01604/TernarySubalgebra.lean) — Combined parameter summary, prime-power non-vacuity, $1$-dimensional ternary subalgebra $\mathrm{Span}_{\mathbb{C}}\{A_4\}$, characteristic-$2$ vanishing and unconditional non-subalgebra theorem for $\mathrm{Span}_{\mathbb{C}}\{A_i\}$ ($i \ge 5$), and concrete `GaloisField 2 2` and `GaloisField 3 2` witnesses.
- `## Formalization Notes` — Statement discrepancies and formalization notes relative to `arXiv:2511.01604v2` (`2025-11-27` source), with verified finite-field counterexamples.

## Source Correspondence

| Compiled Source Item (`current.tex`) | Formalization |
|:--- |:--- |
| Section 2.1, Definition 2.1 | `AssociationScheme.Triple.IsTripleAssociationScheme` |
| Section 2.1, Remark 2.1 | `AssociationScheme.Triple.IsTripleAssociationScheme.{valency_zero..intersectionNumber_two_one_self}` |
| Section 2.2, Theorem 2.1 | `AssociationScheme.Triple.{ternaryMul_adjHypermatrix, ternaryMul_mem_ternarySpan, ternaryMul_mem_nontrivialTernarySpan}` |
| Section 2.3, Theorem 2.2 | `AssociationScheme.Triple.isTripleAssociationScheme_twoTransitiveRel` |
| Section 2.3, Remark 2.2 | `AssociationScheme.Triple.{valency_eq_natCard_orbit_twoPointStab, twoTransitiveNumClasses_eq_add_three}` |
| Section 2.4, Hermitian form, Witt index $1$, $U(3, q^2)$, $PGU(3, q^2)$ | `Papers.arxiv_2511_01604.{fixedSubfield, hermitianForm, finrank_le_one_of_totallyIsotropic, UnitaryGroup3, ProjectiveUnitaryGroup3}` |
| Section 3 opening, $2$-transitivity & faithful $PGU(3, q^2)$ action | `Papers.arxiv_2511_01604.{instIsMultiplyPretransitive_unitaryGroup3_isotropicCone, ker_toPermHom_unitaryGroup3_eq_center, instFaithfulSMul_projectiveUnitaryGroup3_isotropicCone, instIsMultiplyPretransitive_projectiveUnitaryGroup3_isotropicCone}` |
| Section 3, Theorem 3.1 (relation count $q + 5$) | `Papers.arxiv_2511_01604.{unitaryCanonical_numRelations, isTripleAssociationScheme_unitaryRel}` |
| Section 3, Proposition 3.1 | `Papers.arxiv_2511_01604.natCard_orbits_unitaryTwoPointStab_omegaPrime` |
| Section 3, Corollary 3.1 (nontrivial valencies) | `Papers.arxiv_2511_01604.{valency_unitaryRel_four, valency_unitaryRel_of_five_le}` |
| Section 3, Remark 3.1 (even-characteristic transversal) | `Papers.arxiv_2511_01604.evenCharTransversal` (with index shift documented in `## Formalization Notes`) |
| Section 3, Theorem 3.2 & Table 1 | `Papers.arxiv_2511_01604.unitaryAST_intersectionNumbers` and row theorems in `DegenerateIntersections` / `NondegenerateIntersections` |
| Section 3, Corollary 3.2 (1-dim ternary subalgebra $\mathrm{Span}\{A_4\}$) | `Papers.arxiv_2511_01604.{ternaryMul_unitaryRel_adjHypermatrix_four, span_singleton_adjHypermatrix_four_closed_ternaryMul, finrank_span_singleton_adjHypermatrix_four}` |
| Section 3, Corollary 3.3 (characteristic-$2$ vanishing & $\mathrm{Span}\{A_i\}$) | `Papers.arxiv_2511_01604.{intersectionNumber_unitaryRel_k_l_k_l_eq_zero_of_charTwo, intersectionNumber_unitaryRel_l_k_k_l_eq_zero_of_charTwo, intersectionNumber_unitaryRel_k_k_l_l_eq_zero_of_charTwo, intersectionNumber_unitaryRel_l_l_l_l_eq_zero_of_charTwo, ternaryMul_unitaryRel_adjHypermatrix_self_notMem_span_singleton_of_charTwo, not_span_singleton_closed_ternaryMul_of_charTwo}` |

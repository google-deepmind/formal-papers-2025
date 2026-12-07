# Formalization of `arXiv:2509.15656`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four statement-level discrepancies identified while formalizing C S Preenu, R S Indu, and Sijo George, *"On the structure and skeletals of principal ideal graphs of inverse semigroups"* (`arXiv:2509.15656`, `main.tex`). Each item includes the exact source location, a formalized counterexample to the literal statement, and the amended theorem proved in Lean 4 under standard Lean axioms.

---

### 1. Theorem 4.8 (lines 205–219): Eigenvalues of the Laplacian and Signless Laplacian

- **Source statement** (`main.tex`, lines 205–212): Given a skeletal homomorphism $\phi : G \to H$ and a vertex $v \in V(H)$ with $k = |\phi^{-1}(v)| \ge 2$ and $s = \deg_H(v)$, parts (2) and (3) state that $s + 1$ is an eigenvalue of the Laplacian matrix $L(G)$ with multiplicity at least $k - 1$, and $s - 1$ is an eigenvalue of the signless Laplacian matrix $Q(G)$ with multiplicity at least $k - 1$.
- **Note**: The diagonal entries of $L(G)$ and $Q(G)$ at vertices $x \in \phi^{-1}(v)$ equal $d = \deg_G(x)$ (which is constant on the fiber $\phi^{-1}(v)$), not $s = \deg_H(v)$. Since all vertices in $\phi^{-1}(v)$ are pairwise adjacent in $G$ and share the same neighborhood outside $\phi^{-1}(v)$, one has
  $$d = \deg_G(x) = (k - 1) + \sum_{u \sim_H v} |\phi^{-1}(u)|,$$
  which can strictly exceed $s = \deg_H(v)$ whenever $k \ge 2$ or some neighbor fiber has size $\ge 2$.
- **Counterexample**: Example 4.2 of the paper itself (`main.tex`, lines 123–154): $\phi : K_4 \to K_2$ sends three vertices to $u$ and one vertex to $v$. Here $k = |\phi^{-1}(u)| = 3 \ge 2$ and $s = \deg_{K_2}(u) = 1$, so $s + 1 = 2$ and $s - 1 = 0$. However, for $K_4$, $L(K_4)$ has spectrum $\{0, 4, 4, 4\}$ (so $2$ is not an eigenvalue) and $Q(K_4)$ has spectrum $\{6, 2, 2, 2\}$ (so $0$ is not an eigenvalue).
  - Formalized disproof: `Papers.arxiv_2509_15656.exists_properSkeletal_counterexample_degree_eigenvalues` (together with `not_hasEigenvalue_lapMatrix_top_fin_four_two` and `not_hasEigenvalue_signlessLapMatrix_top_fin_four_zero` in `Papers/arxiv_2509_15656/SkeletalSpectrum.lean`).
- **Formalized statement**: Replacing $s = \deg_H(v)$ by the common degree $d = \deg_G(x_0)$ of vertices $x_0 \in \phi^{-1}(v)$ in $G$:
  1. $-1$ is an eigenvalue of $A(G)$ with geometric multiplicity at least $k - 1$;
  2. $d + 1$ is an eigenvalue of $L(G)$ with geometric multiplicity at least $k - 1$;
  3. $d - 1$ is an eigenvalue of $Q(G)$ with geometric multiplicity at least $k - 1$.
  - Formalized repair: `Papers.arxiv_2509_15656.skeletalMap_fiber_eigenvalues_and_multiplicities` (together with `IsSkeletalMap.le_finrank_eigenspace_{adjMatrix,lapMatrix,signlessLapMatrix}` and `IsSkeletalMap.le_count_roots_charpoly_{adjMatrix,lapMatrix,signlessLapMatrix}` in `Papers/arxiv_2509_15656/SkeletalSpectrum.lean`), instantiated on Example 4.2 (`d = 3`, eigenvalues $-1$, $4$, $2$ with multiplicity $\ge 2$) in `exampleSkeletalMap_fiber_eigenvalues_witness`.

---

### 2. Proposition 4.9 (lines 224–229): "Skeleton" vs. "Skeletal" for $\mathbf{smPiG}_{\mathcal{L}}(S)$

- **Source statement** (`main.tex`, lines 224–226): "For any semigroup $S$, $\mathbf{smPiG}_{\mathcal{L}}(S)$ is a skeleton of $\mathbf{mPiG}_{\mathcal{L}}(S)$."
- **Note**: The proof (`main.tex`, line 228) establishes that the quotient map $a \mapsto L_a$ makes $\mathbf{smPiG}_{\mathcal{L}}(S)$ a *skeletal* of $\mathbf{mPiG}_{\mathcal{L}}(S)$ — matching the subsection heading *"A Skeletal of $\mathbf{mPiG}$"* and the Introduction (line 67). However, $\mathbf{smPiG}_{\mathcal{L}}(S)$ need not be a *skeleton* in the sense of Definition 4.4 (a graph with no proper skeletal).
- **Counterexample**: Let $S$ be the 4-element meet-semilattice `InverseSemigroup.InfSemigroup (Fin 4)` (a finite commutative inverse semigroup with absorbing zero $0$ and three non-zero idempotents $1, 2, 3$). Every non-zero $\mathcal{L}$-class is a singleton and any two non-zero elements have non-zero meet $\min(a, b) \ge 1$, so $\mathbf{smPiG}_{\mathcal{L}}(S) \simeq_g K_3$. Since $K_3$ admits proper skeletals (e.g. $K_2$ or $K_1$), $\mathbf{smPiG}_{\mathcal{L}}(S)$ is not a skeleton.
  - Formalized disproofs: `Papers.arxiv_2509_15656.not_isSkeleton_smPiGL_infSemigroup_fin_four`, `exists_semigroup_not_isSkeleton_smPiGL`, and `exists_inverseSemigroup_not_isSkeleton_smPiGL` in `Papers/arxiv_2509_15656/Skeletal.lean`.
- **Formalized statement**: For any semigroup $S$, $\mathbf{smPiG}_{\mathcal{L}}(S)$ is a skeletal of $\mathbf{mPiG}_{\mathcal{L}}(S)$ via the $\mathcal{L}$-class quotient map (and dually $\mathbf{smPiG}_{\mathcal{R}}(S)$ is a skeletal of $\mathbf{mPiG}_{\mathcal{R}}(S)$).
  - Formalized repair: `Papers.arxiv_2509_15656.mPiGL_isSkeletalMap_smPiGL`, `smPiGL_isSkeletal_mPiGL`, `mPiGR_isSkeletalMap_smPiGR`, and `smPiGR_isSkeletal_mPiGR`.

---

### 3. Proposition 5.5(1) (line 279): Cardinality of the Symmetric Inverse Semigroup $IS_n$

- **Source statement** (`main.tex`, lines 276–279): For $n \in \mathbb{N}$, $|IS_n| = (n + 1)^n$, citing Ganyushkin and Mazorchuk (2008).
- **Note**: The value $(n + 1)^n$ is the cardinality of the full *partial transformation* semigroup $PT_n$ (all partial maps on an $n$-element set, equivalent to `Fin n → Option (Fin n)`), not the symmetric inverse semigroup $IS_n$ of partial *bijections*. In $IS_n$, choosing a domain of size $k$, a range of size $k$, and a bijection between them yields
  $$|IS_n| = \sum_{k=0}^{n} \binom{n}{k}^2 k!,$$
  which agrees with $(n + 1)^n$ only for $n \in \{0, 1\}$ and is strictly smaller for every $n \ge 2$ (e.g. $|IS_2| = 1 + 4 + 2 = 7 \ne 9 = 3^2$).
- **Counterexample**:
  - Formalized disproofs: `Papers.arxiv_2509_15656.card_partialPerm_fin_two` ($|IS_2| = 7$), `card_partialPerm_fin_two_ne` ($|IS_2| \ne (2 + 1)^2$), and `card_partialPerm_lt_succ_pow` ($|IS_n| < (n + 1)^n$ for all $n \ge 2$), alongside `card_partialTransformations_eq` ($|PT_n| = (n + 1)^n$), in `Papers/arxiv_2509_15656/SymmetricInverseSemigroup.lean`.
- **Formalized statement**: For any finite type $X$, $|\mathcal{I}_X| = \sum_{k=0}^{|X|} \binom{|X|}{k}^2 k!$; in particular $|IS_n| = \sum_{k=0}^{n} \binom{n}{k}^2 k!$.
  - Formalized repair: `Papers.arxiv_2509_15656.card_partialPerm_eq_sum` and `card_partialPerm_fin`.

---

### 4. Proposition 5.5(2) (line 280) vs. Theorem 5.6 (lines 285–290): Composition Convention and Green's $\mathcal{L}$-Relation on $IS_n$

- **Source statements**:
  - Proposition 5.5(2) (`main.tex`, line 280): $\alpha \mathrel{\mathcal{L}} \beta \iff \mathrm{dom}\,\alpha = \mathrm{dom}\,\beta$.
  - Derivation of Theorem 5.6 (`main.tex`, lines 285–290): Two non-zero elements $x, y \in IS_n$ are adjacent in $\mathbf{mPiG}_{\mathcal{L}}(IS_n)$ iff $x y^{-1} \ne 0$, which holds iff $\mathrm{image}(x) \cap \mathrm{dom}(y^{-1}) \ne \emptyset$, i.e. $\mathrm{image}(x) \cap \mathrm{image}(y) \ne \emptyset$.
- **Note**: Proposition 5.5(2) and Theorem 5.6 cannot hold simultaneously under either composition convention for partial bijections:
  - Under **left-to-right composition** (as used in the derivation of Theorem 5.6 on line 285, where $x y^{-1}$ applies $x$ first and then $y^{-1}$, so $x y^{-1} \ne 0 \iff \mathrm{image}(x) \cap \mathrm{dom}(y^{-1}) \ne \emptyset$), Green's relations satisfy
    $$\alpha \mathrel{\mathcal{L}} \beta \iff \mathrm{image}(\alpha) = \mathrm{image}(\beta), \qquad \alpha \mathrel{\mathcal{R}} \beta \iff \mathrm{dom}(\alpha) = \mathrm{dom}(\beta).$$
    Hence Proposition 5.5(2) swaps $\mathcal{L}$ and $\mathcal{R}$ (or $\mathrm{dom}$ and $\mathrm{image}$).
  - Conversely, under **right-to-left (opposite) composition**, $\alpha \mathrel{\mathcal{L}} \beta \iff \mathrm{dom}(\alpha) = \mathrm{dom}(\beta)$ holds, but then $\mathcal{L}$-related elements are adjacent in $\mathbf{mPiG}_{\mathcal{L}}$ by Theorem 3.1(1), so elements with equal domains and disjoint images are adjacent, contradicting Theorem 5.6.
- **Counterexamples**: On `Fin 2`, take the partial bijections $\alpha : 0 \mapsto 1$ and $\beta : 0 \mapsto 0$, which share domain $\{0\}$ and have disjoint images $\{1\}$ and $\{0\}$.
  - Under left-to-right composition (`PartialPerm (Fin 2)`): $\mathrm{dom}(\alpha) = \mathrm{dom}(\beta)$ yet $\neg(\alpha \mathrel{\mathcal{L}} \beta)$, disproving Proposition 5.5(2): `Papers.arxiv_2509_15656.exists_partialPerm_dom_eq_not_greenL`.
  - Under opposite composition (`(PartialPerm (Fin 2))ᵐᵒᵖ`): $\alpha$ and $\beta$ are $\mathcal{L}$-related and adjacent in $\mathbf{mPiG}_{\mathcal{L}}$, yet $\mathrm{image}(\alpha) \cap \mathrm{image}(\beta) = \emptyset$, establishing the convention-independence incompatibility with Theorem 5.6: `Papers.arxiv_2509_15656.exists_partialPerm_op_greenL_adj_disjoint_ran`.
- **Formalized statement**: Adopting the paper's left-to-right composition convention used throughout Theorem 5.6, Theorem 5.7, Corollary 5.8, and Theorem 5.9, Green's relations on $\mathcal{I}_X$ satisfy $\alpha \mathrel{\mathcal{L}} \beta \iff \mathrm{image}(\alpha) = \mathrm{image}(\beta)$ and $\alpha \mathrel{\mathcal{R}} \beta \iff \mathrm{dom}(\alpha) = \mathrm{dom}(\beta)$.
  - Formalized repair: `Papers.arxiv_2509_15656.partialPerm_greenL_iff_ran_eq` and `partialPerm_greenR_iff_dom_eq` in `Papers/arxiv_2509_15656/SymmetricInverseSemigroup.lean`.

---

### Minor Typographical Notes (Non-Statement)

Two minor typographical slips in proofs/prose do not affect the formal statements themselves:
- In the displayed computation of the proof of Corollary 5.8 (`main.tex`, line 309), the second summation index is printed as $\sum_{n=1}^k \binom{n}{k} 1^k 2^{n-k}$ rather than $\sum_{k=1}^n \binom{n}{k} 1^k 2^{n-k}$; the evaluated result $\frac{1}{2}((2^n-1)^2 - (3^n - 2^n))$ is correct.
- In the prose sentence immediately preceding Proposition 5.12 (`main.tex`, line 348), "adjacent if and only if their product is zero" should read "non-zero" (as used in the proof of Proposition 5.12 on line 353 and in Remark 5.4 on line 271).

## Source & Attribution

- **Title**: *On the structure and skeletals of principal ideal graphs of inverse semigroups*
- **Author(s)**: C S Preenu, R S Indu, Sijo George
- **Copyright**: Copyright © 2025 C S Preenu, R S Indu, Sijo George (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.15656v1 (`arXiv:2509.15656v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete Lean 4 formalization of all definitions, examples, lemmas, propositions, theorems, corollaries, and remarks in Sections 3–5 of `main.tex` (`arXiv:2509.15656`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or `sorry`s.

Four statements in the source preprint exhibit discrepancies as literally written (Theorem 4.8, Proposition 4.9, Proposition 5.5(1), and Proposition 5.5(2) relative to Theorem 5.6). In each case, we formalize both a concrete counterexample disproving the literal statement and the repaired mathematical theorem; see `## Formalization Notes` for details.

## Shared Library Carriers

All definitions and theorems are stated on canonical `Mathlib` and `PaperLib` carriers so they interoperate across formalizations:

- Semigroups, Green's relations, principal ideals, bands, and left-zero semigroups: `Semigroup`, `Monoid`, `StarMul`, `CommSemigroup`, `SemigroupWithZero`, `WithZero` (`Mathlib`), and `Semigroup.IsZeroElem`, `Semigroup.GreenL`, `Semigroup.GreenR`, `Semigroup.leftPrincipalIdeal`, `Semigroup.rightPrincipalIdeal`, `Semigroup.IsBand`, `Semigroup.LeftZeroSemigroup`, `Semigroup.IdempotentPoset` (`PaperLib.GroupTheory.Semigroup.ReesQuotient`).
- Inverse semigroups, semilattices, symmetric inverse semigroups, and Brandt semigroups: `InverseSemigroup`, `InverseSemigroup.idempotents`, `InverseSemigroup.PartialPerm`, `InverseSemigroup.InfSemigroup` (`PaperLib.GroupTheory.Semigroup.MunnSemilattice`), and `Semigroup.BrandtSemigroup` (`PaperLib.GroupTheory.Semigroup.Brandt`).
- Graph theory, true twins, graph spectra, zero-divisor graphs, and disjoint unions: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.cycleGraph`, `SimpleGraph.adjMatrix`, `SimpleGraph.lapMatrix` (`Mathlib`), `SimpleGraph.IsTrueTwin` (`PaperLib.Combinatorics.StructuralDecomposition.Twin`), `SimpleGraph.eigenspace` (`PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum`), `SimpleGraph.signlessLapMatrix` (`PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian`), `SimpleGraph.zeroDivisorGraph` and `SimpleGraph.IsClusterGraph` (`PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph`), and `SimpleGraph.disjointUnion` (`PaperLib.Combinatorics.SimpleGraph.Kneser`).

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2509_15656` and are exported through [`Papers/arxiv_2509_15656.lean`](Papers/arxiv_2509_15656/):

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `PrincipalIdealGraph.lean` | §3, §4.1 (defs) | $\mathbf{mPiG}_{\mathcal{L}}(S)$, $\mathbf{mPiG}_{\mathcal{R}}(S)$, $\mathbf{smPiG}_{\mathcal{L}}(S)$, $\mathbf{smPiG}_{\mathcal{R}}(S)$, Theorem 3.1, Theorem 3.2 |
| `SkeletalDefs.lean` | §4 (Defs 4.1, 4.4) | `IsSkeletalMap`, `IsSkeletal`, `IsProperSkeletal`, `IsSkeleton`, true-twin equivalence, connectedness, fiber degrees |
| `Skeletal.lean` | §4, §4.1 | Example 4.2, Proposition 4.3, Theorem 4.5, Proposition 4.6, Theorem 4.7, Proposition 4.9 (repaired + counterexample) |
| `SkeletalSpectrum.lean` | §4 (Thm 4.8) | Fiber zero-sum eigenspace, Theorem 4.8 (repaired fiber spectra for $A, L, Q$ + Example 4.2 counterexample) |
| `InverseSemigroup.lean` | §5 | Ideal intersections, Lemma 5.1, Theorem 5.2, Theorem 5.3, no-zero completeness |
| `ZeroDivisorBridge.lean` | §5 (Remark 5.4) | Complement of $\mathbf{smPiG}_{\mathcal{L}}(S)$ vs. `SimpleGraph.zeroDivisorGraph` and concrete witnesses |
| `SymmetricInverseSemigroup.lean` | §5.1 | Proposition 5.5(1)–(4) (repaired + counterexamples), Theorem 5.6, Theorem 5.9 |
| `SymmetricInverseCounting.lean` | §5.1 | Theorem 5.7 (vertex degree formula), Corollary 5.8 (edge count formula) |
| `SemilatticeBrandt.lean` | §5.2 | Proposition 5.10 (semilattices), Theorem 5.11 and Proposition 5.12 (Brandt semigroups) |

## Source-to-Lean Correspondence

| Paper Item (`main.tex` lines) | Lean Declaration(s) (in `Papers.arxiv_2509_15656`) | Status |
|:--- |:--- |:--- |
| §3 Def. of $\mathbf{mPiG}_{\mathcal{L}}, \mathbf{mPiG}_{\mathcal{R}}$ (L85) | `mPiGL`, `mPiGR`, `mPiGLIsoOfMulEquiv`, `mPiGRIsoOfMulEquiv` | Faithful |
| Theorem 3.1(1)–(3) (L86–100) | `mPiGL_adj_of_greenL`, `mPiGR_adj_of_greenR`, `mPiGL_connected_of_monoid`, `mPiGL_withZero_leftZeroSemigroup_eq_top`, `exists_connected_mPiGL_not_monoid` | Faithful |
| Theorem 3.2 (L105–110) | `mPiGLIsoMPiGR` | Faithful |
| Definition 4.1 (L118–120) | `IsSkeletalMap`, `IsSkeletal` | Faithful |
| Example 4.2 & Fig. 1 (L123–154) | `exampleSkeletalMap`, `exampleSkeletalMap_isSkeletalMap`, `exampleSkeletalMap_isProperSkeletalMap` | Faithful |
| §4 Single-vertex & edge skeletals of $K_n$ (L156) | `card_singleton_skeletals_top_fin`, `exists_edge_skeletal_top` | Faithful |
| Proposition 4.3 (L157–162) | `complete_of_nontrivial_iff_isSkeletal_top_fin_two`, `complete_of_two_lt_iff_isSkeletal_top_fin_two` | Faithful |
| Definition 4.4 (L165–168) | `IsSkeletal.refl`, `IsProperSkeletalMap`, `IsProperSkeletal`, `IsSkeleton`, `isSkeleton_iff_forall_not_isTrueTwin` | Faithful |
| Theorem 4.5 (L170–175) | `tree_isSkeleton_of_two_lt`, `tree_isSkeleton_of_three_le` | Faithful |
| Proposition 4.6 (L178–180) | `cycleGraph_isSkeleton_of_three_lt`, `cycleGraph_and_complete_skeleton_witnesses` | Faithful |
| Theorem 4.7(1)–(3) (L183–199) | `IsSkeletalMap.induce_fiber_eq_top`, `IsSkeletalMap.exists_induce_iso`, `IsSkeletalMap.comp`, `skeletalMap_fiber_complete_and_induce_iso_and_trans` | Faithful |
| Theorem 4.8(1)–(3) (L205–219) | `exists_properSkeletal_counterexample_degree_eigenvalues`, `skeletalMap_fiber_eigenvalues_and_multiplicities`, `exampleSkeletalMap_fiber_eigenvalues_witness` | Repaired (see `## Formalization Notes` §1) |
| §4.1 Def. of $\mathbf{smPiG}_{\mathcal{L}}, \mathbf{smPiG}_{\mathcal{R}}$ (L223) | `smPiGL`, `smPiGR`, `smPiGLIsoSMPiGR` | Faithful |
| Proposition 4.9 (L224–229) | `mPiGL_isSkeletalMap_smPiGL`, `smPiGL_isSkeletal_mPiGL`, `exists_semigroup_not_isSkeleton_smPiGL`, `exists_inverseSemigroup_not_isSkeleton_smPiGL` | Repaired (see `## Formalization Notes` §2) |
| §5 Idempotent ideal intersection (L241) | `leftPrincipalIdeal_inter_eq_of_isIdempotentElem`, `rightPrincipalIdeal_inter_eq_of_isIdempotentElem` | Faithful |
| Lemma 5.1 (L242–247) | `mPiGL_adj_of_isIdempotentElem`, `mPiGL_adj_of_isIdempotentElem_ne_zero` | Faithful |
| Theorem 5.2 (L250–259) | `mPiGL_adj_iff_inverse`, `mPiGL_adj_iff_ne_zero_inverse` | Faithful |
| Theorem 5.3(1)–(2) (L261–267) | `smPiGLIsoNonzeroIdempotent`, `existsUnique_nonzeroIdempotent_greenLClass`, `smPiGL_adj_idempotent_iff` | Faithful |
| §5 Completeness without zero (L269) | `mPiGL_eq_top_of_noZero`, `mPiGR_eq_top_of_noZero`, `smPiGL_eq_top_of_noZero`, `smPiGR_eq_top_of_noZero` | Faithful |
| Remark 5.4 (L270–272) | `compl_nonzeroIdempotentGraph_adj_iff_eq_zero`, `complSMPiGLInduceIsoZeroDivisor`, `complSMPiGLInduceIsoZeroDivisorIdempotentPoset` | Faithful |
| Proposition 5.5(1) (L279) | `card_partialPerm_fin`, `card_partialPerm_fin_two_ne`, `card_partialPerm_lt_succ_pow`, `card_partialTransformations_eq` | Repaired (see `## Formalization Notes` §3) |
| Proposition 5.5(2) (L280) | `partialPerm_greenL_iff_ran_eq`, `partialPerm_greenR_iff_dom_eq`, `exists_partialPerm_dom_eq_not_greenL`, `exists_partialPerm_op_greenL_adj_disjoint_ran` | Repaired (see `## Formalization Notes` §4) |
| Proposition 5.5(3)–(4) (L281–282) | `partialPerm_mem_idempotents_iff_eq_partialId`, `card_idempotents_partialPerm_fin` | Faithful |
| Theorem 5.6 (L287–290) | `mPiGL_partialPerm_adj_iff`, `mPiGR_partialPerm_adj_iff` | Faithful |
| Theorem 5.7 (L293–299) | `smPiGL_partialPerm_neighborSet_ncard_idempotent`, `smPiGL_partialPerm_degree_idempotent` | Faithful |
| Corollary 5.8 (L301–313) | `two_mul_ncard_edgeSet_smPiGL_partialPerm`, `ncard_edgeSet_smPiGL_partialPerm`, `ncard_edgeSet_smPiGL_partialPerm_cast_rat`, `card_edgeFinset_smPiGL_partialPerm` | Faithful |
| Theorem 5.9 (L315–320) | `smPiGLPartialPermIsoIntersectionGraph`, `smPiGLPartialPermIsoFinsetIntersectionGraph`, `smPiGRPartialPermIsoIntersectionGraph` | Faithful |
| Proposition 5.10(1)–(3) (L323–330) | `mPiGLIsoMPiGROfComm`, `mPiGLIsoSMPiGLOfIsBand`, `mPiGL_eq_top_of_comm_of_noZero`, `mPiGLIsoMPiGROfInfSemigroup`, `mPiGLIsoSMPiGLOfInfSemigroup`, `mPiGL_infSemigroup_eq_top_of_noZero` | Faithful |
| Theorem 5.11 (L331–344) | `mPiGL_brandt_adj_mk_iff`, `mPiGLBrandtIsoDisjointUnion`, `mPiGL_brandt_isClusterGraph` | Faithful |
| Proposition 5.12 (L349–354) | `smPiGL_brandt_eq_bot`, `smPiGR_brandt_eq_bot`, `brandt_int_fin2_graph_witness` | Faithful |

## Building

```bash
lake build
```

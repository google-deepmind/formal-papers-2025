# Formalization of `arXiv:2505.00726`: Non-Commuting Graphs of Projective Spaces over Central Quotients of Lie Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Songpon Sriwongsa, *Non-commuting graphs of projective spaces over central quotients of Lie algebras* (`arXiv:2505.00726v1`).

## Formalization Notes

Formalization notes for Songpon Sriwongsa, *Non-commuting graphs of projective spaces over central quotients of Lie algebras* (`arXiv:2505.00726v1`, `main.tex`). All counterexample, disproof, and repair theorems below compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 2.8 (`main.tex:285-295`, `arXiv:2505.00726`)

- **Literal statement in source**: For a maximal independent set $M$ of $\Gamma_L$ with representative section $\mathcal{P}(M)$ and $U(M) = \bigcup_{x \in \mathcal{P}(M)} \mathrm{span}_K \{x\}$, the set $U(M) \cup Z(L)$ is stated to be a maximal abelian subalgebra of $L$.
- **Note**: A set-theoretic union $U(M) \cup Z(L)$ of $1$-dimensional subspaces with the center $Z(L)$ is generally not closed under addition. Even when $|M| = 1$ and $Z(L) \neq \{0\}$, taking $x \in \mathcal{P}(M)$ and $0 \neq z \in Z(L)$ gives $x, z \in U(M) \cup Z(L)$ with $x + z \notin U(M) \cup Z(L)$ (since $x + z \notin Z(L)$ and $x + z$ is not a scalar multiple of $x$). When $|M| \ge 2$, sums $x_1 + x_2$ from distinct rays in $U(M)$ also lie outside $U(M) \cup Z(L)$.
- **Formalized counterexample**: `Papers.arxiv_2505_00726.not_isSubalgebra_unionSpanRep_union_center_heisenberg` (`Papers/arxiv_2505_00726/Domination.lean`) exhibits $L = \mathfrak{h}_3(K)$ (`TauCeti.heisenberg K`) over any field $K$, with maximal independent set $M = \{[x]\}$ and representative section $P = \{x\}$, showing $x, z \in U(M) \cup Z(L)$ while $x + z \notin U(M) \cup Z(L)$.
- **Formalization**: Replacing $U(M) \cup Z(L)$ by the linear span $\mathrm{span}_K \mathcal{P}(M) \oplus Z(L)$ recovers the intended conclusion in full generality, proved as `Papers.arxiv_2505_00726.isMaximalAbelian_span_union_center_of_maximalIndepSet` (`Papers/arxiv_2505_00726/Domination.lean`). Downstream Theorem 2.18 (`main.tex:433-439`) already uses $\mathrm{span}_K(\mathcal{P}(M_j), Z(L))$ and is unaffected.

### 2. Corollary 2.16 (`main.tex:384-389`, `arXiv:2505.00726`)

- **Literal statement in source**: Let $L$ be a finite-dimensional non-abelian Lie algebra with center of codimension $2$ and $\dim(C_L(x)/Z(L)) > 1$ for all $x \in L \setminus Z(L)$. Then $\gamma(\Gamma_L) = 2$.
- **Note**: Whenever $L$ is finite-dimensional, non-abelian, and $\dim(L / Z(L)) = 2$, every $x \in L \setminus Z(L)$ satisfies $Z(L) \subsetneq C_L(x) \subsetneq L$, so $1 \le \dim(C_L(x)/Z(L)) < \dim(L/Z(L)) = 2$ and hence $\dim(C_L(x)/Z(L)) = 1$. Thus the hypothesis $\dim(C_L(x)/Z(L)) > 1$ for all $x \in L \setminus Z(L)$ is unsatisfiable under the remaining hypotheses. Moreover, when $\dim(L/Z(L)) = 2$, every singleton $\{u\}$ is a dominating set of $\Gamma_L$, so whenever $\Gamma_L$ is finite the true domination number is $\gamma(\Gamma_L) = 1 \neq 2$. No compiled downstream results in `main.tex` depend on Corollary 2.16.
- **Formalized refutation, true domination theorem, and non-vacuity witness**: Under `[FiniteDimensional K L]`, `¬ IsLieAbelian L`, and `Module.finrank K (L ⧸ LieAlgebra.center K L) = 2` (`Papers/arxiv_2505_00726/Domination.lean`, under standard Lean axioms only):
  - `Papers.arxiv_2505_00726.finrank_map_centralizerElem_eq_one_of_codim_center_two` and `Papers.arxiv_2505_00726.refute_corollary_2_16_codim_center_two` prove that $\dim(C_L(x)/Z(L)) = 1$ for every $x \notin Z(L)$, refute `∀ x ∉ Z(L), 1 < dim(C_L(x)/Z(L))`, and prove that every singleton $\{u\}$ dominates $\Gamma_L$ over an arbitrary field $K$.
  - `Papers.arxiv_2505_00726.dominationNumber_eq_one_of_codim_center_two` and `Papers.arxiv_2505_00726.refute_corollary_2_16_dominationNumber` prove $\gamma(\Gamma_L) = 1 \neq 2$ when $\Gamma_L$ is finite.
  - `Papers.arxiv_2505_00726.exists_nonAbelian_codim_center_two_witness` verifies joint satisfiability of the non-contradictory hypotheses (`¬ IsLieAbelian`, `dim(L/Z(L)) = 2`, finite $\Gamma_L$) on $\mathfrak{h}_3(\mathbb{F}_2)$ (`TauCeti.heisenberg (ZMod 2)`), together with $\dim(C_L(x)/Z(L)) = 1$ and $\gamma(\Gamma_L) = 1 \neq 2$.

### 3. Example 3.2 (`main.tex:461-467`, `arXiv:2505.00726`)

- **Literal statement in source**: For the $3$-dimensional nilpotent Lie algebra $L_1$ over $\mathbb{F}_2$ (with $[x, y] = z$) and the $3$-dimensional non-nilpotent Lie algebra $L_2$ over $\mathbb{F}_2$ (with $[a, b] = a$), the source states: *"Then $\Gamma_{L_1} \cong \Gamma_{L_2}$, and both are $4$-regular graphs on $6$ vertices."*
- **Note**: For both algebras over $\mathbb{F}_2$, $\dim_{\mathbb{F}_2}(L_i / Z(L_i)) = 2$, so the projective vertex set $V(\Gamma_{L_i}) = \mathbb{P}(L_i / Z(L_i)) \cong \mathbb{P}(\mathbb{F}_2^2)$ has $(2^2 - 1)/(2 - 1) = 3$ vertices (not $6$, which is $|L_i \setminus Z(L_i)| = 8 - 2$), and $\Gamma_{L_1} \cong \Gamma_{L_2} \cong K_3$, which is $2$-regular (not $4$-regular).
- **Formalized counterexample and repair**: `Papers.arxiv_2505_00726.example32_card_eq_three_and_not_isRegularOfDegree_four`, `Papers.arxiv_2505_00726.example32_isRegularOfDegree_two`, `Papers.arxiv_2505_00726.example32_nonCommutingGraph_iso`, `Papers.arxiv_2505_00726.example32_isNilpotent_lie1`, `Papers.arxiv_2505_00726.example32_not_isNilpotent_lie2`, and `Papers.arxiv_2505_00726.example32_isEmpty_lieEquiv` (`Papers/arxiv_2505_00726/Planar.lean`) establish the graph isomorphism $\Gamma_{L_1} \cong \Gamma_{L_2}$, verify $2$-regularity on $3$ vertices, refute $6$ vertices and $4$-regularity, and prove that $L_1$ and $L_2$ are non-isomorphic.

### 4. Proposition 3.13 (`arXiv:2505.00726`)

- **Literal statement in source**: The Lie algebra $\mathfrak{gl}_2(\mathbb{C})$ is AC whereas $\mathfrak{gl}_n(\mathbb{C})$ is not AC for all $n \neq 2$.
- **Note**: At the boundary values $n = 1$ and $n = 0$, the Lie algebras $\mathfrak{gl}_1(\mathbb{C}) \cong \mathbb{C}$ and $\mathfrak{gl}_0(\mathbb{C}) = \{0\}$ are abelian, so $\mathfrak{gl}_n(\mathbb{C}) \setminus Z(\mathfrak{gl}_n(\mathbb{C})) = \emptyset$ and the AC condition holds vacuously (consistent with the paper's standing convention that all Lie algebras under consideration are non-abelian, which excludes $n \le 1$). Accordingly, the non-AC statement holds for all $n > 2$ (`2 < n`).
- **Formalization**: `Papers.arxiv_2505_00726.isACLieAlgebra_gl_fin_two` proves that $\mathfrak{gl}_2(\mathbb{C})$ is AC; `Papers.arxiv_2505_00726.not_isACLieAlgebra_gl_fin_of_two_lt` proves that $\mathfrak{gl}_n(\mathbb{C})$ is not AC for all $2 < n$; and the boundary cases `Papers.arxiv_2505_00726.isACLieAlgebra_gl_fin_one` ($n = 1$) and `Papers.arxiv_2505_00726.isACLieAlgebra_gl_fin_zero` ($n = 0$) formally verify that $\mathfrak{gl}_1(\mathbb{C})$ and $\mathfrak{gl}_0(\mathbb{C})$ are vacuously AC (`Papers/arxiv_2505_00726/Isomorphism.lean`).

## Source & Attribution

- **Title**: *Non-commuting graphs of projective spaces over central quotients of Lie algebras*
- **Author(s)**: Songpon Sriwongsa
- **Copyright**: Copyright © 2025 Songpon Sriwongsa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00726 (`arXiv:2505.00726v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable sound definitions, propositions, lemmas, theorems, corollaries, examples, and mathematical remarks in Sections 1–3 of `main.tex` (`arXiv:2505.00726v1`) compile with zero `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms added. This includes full proofs of the cited background results from Barnea–Isaacs (2003, Theorem B), Klep–Moravec (2010, Example 4.4, Theorems 2.1, 3.1, and 4.1), and Gorbatsevich (2017, Lemmas 1–2), together with formalized counterexamples and adjusted formulations for Proposition 2.8, Example 3.2, and Proposition 3.13 (see `## Formalization Notes`).

One compiled statement in Section 2, Corollary 2.16 (`main.tex:384-389`), combines mutually inconsistent hypotheses ($\dim(L/Z(L)) = 2$ and $\dim(C_L(x)/Z(L)) > 1$ for non-central $x$) with a refuted conclusion ($\gamma(\Gamma_L) = 2$, whereas the true value is $\gamma(\Gamma_L) = 1$) and is formally refuted rather than formalized as stated (see `## Formalization Notes`).

## Module Inventory

| Module | Contents | Source correspondence (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_00726.lean` | Umbrella export of all formalized modules | Sections 1–3 |
| `Papers/arxiv_2505_00726/Defs.lean` | `centralizerElem`, `nonCommutingGraph`, `IsCTLieAlgebra`, `IsACLieAlgebra`, `IsTwoStepNilpotent` | Sections 1, 2, 3.1, 3.2 |
| `Papers/arxiv_2505_00726/Basic.lean` | Finiteness, degrees, regularity, completeness, diameter, girth, Hamiltonicity, Eulerian trails, vertex connectivity | Prop 2.1–2.2, Thm 2.3–2.5, Thm 2.7 |
| `Papers/arxiv_2505_00726/NilpotentRegular.lean` | Barnea–Isaacs Theorem B over arbitrary fields and nilpotency class bound for regular graphs of nilpotent Lie algebras | Thm 2.9 |
| `Papers/arxiv_2505_00726/Planar.lean` | $K_3/K_4$ planarity, planarity classification, Example 3.2 (with `## Formalization Notes` fix), dichotomy | Thm 2.6, Ex 3.2, Thm 3.3 |
| `Papers/arxiv_2505_00726/Domination.lean` | Proposition 2.8 counterexample and span repair, independence number, dominating sets, arbitrary-field basis bound, Corollary 2.16 refutation and $\gamma = 1$ theorem, rank $> 1$ semisimple domination, chromatic number | Prop 2.8, Thm 2.11–2.13, Cor 2.14, Thm 2.15, Cor 2.16 (refuted), Cor 2.17, Thm 2.18 |
| `Papers/arxiv_2505_00726/Isomorphism.lean` | CT/AC complete multipartite characterizations, indecomposability, Heisenberg and $\mathfrak{gl}_n(\mathbb{C})$, $\omega = \chi$, finite-field sizes | Thm 3.4, Cor 3.5, Ex 3.11, Lem 3.12, Prop 3.13, Thm 3.14–3.15, Thm 3.18 |
| `Papers/arxiv_2505_00726/FreeCT.lean` | Bergman centralizer commutativity, Klep–Moravec Ex 4.4, free Lie algebra completeness | Cor 3.6 |
| `Papers/arxiv_2505_00726/ComplexCT.lean` | Klep–Moravec Theorems 3.1 and 4.1 over $\mathbb{C}$ and graph-isomorphism corollaries | Cor 3.7–3.9 |
| `Papers/arxiv_2505_00726/RealCTModels.lean` | $\mathfrak{su}(2)$, $\mathfrak{sl}_2(\mathbb{R})$, $\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$ models, complexification conjugation | Supporting Gorbatsevich Lemmas 1–2 |
| `Papers/arxiv_2505_00726/RealCTCartan.lean` | Complexified Cartan subalgebras, root evaluation injectivity, rank-2 exclusion | Supporting Gorbatsevich Lemma 1 |
| `Papers/arxiv_2505_00726/RealCT.lean` | Real semisimple CT classification and compact/noncompact isomorphism corollaries | Cor 3.10 |
| `Papers/arxiv_2505_00726/Remarks.lean` | Four mathematical remarks on domination, rank-$1$ semisimples, AC algebras, and finite-field rigidity | Remarks (`main.tex:344-346, 393-399, 570-572, 636-638`) |

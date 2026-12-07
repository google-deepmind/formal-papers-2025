# Common Fixed Points of $C_q$-Commuting Maps via Generalized Gregús-Type Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Babu G. V. R., Alemayehu Negash, and Meaza Bogale, *"Common Fixed Points of Cq-Commuting Maps via Generalized Gregus-Type Inequalities"* (`arXiv:2507.02881v1`).

## Source & Attribution

- **Title**: *Common Fixed Points of Cq-Commuting Maps via Generalized Gregus-Type Inequalities*
- **Author(s)**: Babu G. V. R., Alemayehu Negash, Meaza Bogale
- **Copyright**: Copyright © 2025 Babu G. V. R., Alemayehu Negash, Meaza Bogale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02881 (`arXiv:2507.02881v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, main theorems, invariant approximation results, concrete examples, errata counterexamples, and non-vacuity witnesses in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

- **Section 1 (Preliminaries, Gregús 1980 & Quadratic Contractions)**: Formalizes Gregús's Banach-space fixed point theorem (Theorem 1.1, `gregus_fixedPt`), Pant's reciprocal continuity (`ReciprocallyContinuousOn`), affine, affine-at-$q$, and $q$-affine self-mappings (`IsAffineOn`, `IsAffineAtOn`, `IsQAffineOn`), radial dilations (`dilatedMap`), Al-Thagafi–Shahzad $C_q$-commutativity (`cqSet`, `IsCqCommutingOn`), demiclosedness (`IsDemiclosedAtOn`), sequential and topological weak continuity (`IsSeqWeaklyContinuousOn`, `IsWeaklyContinuousOn`), best approximants (`bestApproximants`), and proves the four-map quadratic contraction theorems of Taş, Telci, and Fisher (Theorem 1.3) and Kameswari / Babu–Kameswari (Theorem 1.5).
- **Section 2 (Main Common Fixed Point Theorems)**: Proves Theorem 2.1 (`gregusQuad_commonFixedPt_of_reciprocallyContinuous`), Corollary 2.2 (`gregusMax_commonFixedPt_of_reciprocallyContinuous`), Theorem 2.3 (`gregusQuad_commonFixedPt_of_weakCompact`), Corollary 2.4 (`gregusMax_commonFixedPt_of_weakCompact`), and Corollary 2.5 (`nashine_commonFixedPt_of_weakCompact`, Nashine 2007, under its exact $x \neq y$ inequality hypothesis).
- **Section 3 (Invariant Approximation Results)**: Proves the frontier inclusion for best approximants (Lemma 3.1, Hicks and Humphries 1989) and common fixed point existence in $P_E(u)$ under compactness and weak compactness (Theorems 3.2 and 3.3).
- **Examples, Non-Vacuity & Source Notes**: Formalizes the non-convex starshaped union of tangent unit disks in $\mathbb{R}^2$, Remark 1.8 separations, Example 1.10a, and Example 2.6, together with unconditional non-degenerate joint-hypothesis non-vacuity witnesses for every headline theorem and compiling counterexamples for the mathematical discrepancies noted in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2507_02881.lean`](Papers/arxiv_2507_02881/) | Root module importing all formalization components |
| [`Papers/arxiv_2507_02881/Defs.lean`](Papers/arxiv_2507_02881/Defs.lean) | Core definitions (`ReciprocallyContinuousOn`, `IsAffineOn`, `IsAffineAtOn`, `IsQAffineOn`, `dilatedMap`, `cqSet`, `IsCqCommutingOn`, `IsDemiclosedAtOn`, `IsSeqWeaklyContinuousOn`, `IsWeaklyContinuousOn`, `bestApproximants`, `SatisfiesGregusQuadIneq`) and basic API |
| [`Papers/arxiv_2507_02881/GregusFixedPoint.lean`](Papers/arxiv_2507_02881/GregusFixedPoint.lean) | Gregús's fixed point theorem (Theorem 1.1, `gregus_fixedPt`), its non-vacuity witness, and self-map counterexample (`gregus1980_fails_without_mapsTo`) |
| [`Papers/arxiv_2507_02881/QuadraticContraction.lean`](Papers/arxiv_2507_02881/QuadraticContraction.lean) | Four-map quadratic contraction condition (`SatisfiesQuadraticContraction`), Kameswari's theorem (Theorem 1.5), and Taş–Telci–Fisher's theorem (Theorem 1.3) |
| [`Papers/arxiv_2507_02881/MainTheorems.lean`](Papers/arxiv_2507_02881/MainTheorems.lean) | Theorem 2.1, Corollary 2.2, Theorem 2.3, Corollary 2.4, and Corollary 2.5 (Nashine 2007) |
| [`Papers/arxiv_2507_02881/InvariantApprox.lean`](Papers/arxiv_2507_02881/InvariantApprox.lean) | Hicks–Humphries frontier lemma (Lemma 3.1) and invariant approximation theorems (Theorems 3.2 and 3.3) |
| [`Papers/arxiv_2507_02881/Examples.lean`](Papers/arxiv_2507_02881/Examples.lean) | Concrete examples (two tangent disks, $x \mapsto \lvert x \rvert$, Example 1.9, Example 1.10a, Example 2.6) and counterexamples for [Formalization Notes](#formalization-notes) |
| [`Papers/arxiv_2507_02881/NonVacuity.lean`](Papers/arxiv_2507_02881/NonVacuity.lean) | Non-degenerate joint-hypothesis non-vacuity witnesses for Theorems 1.3, 1.5, 2.1, 2.3, 3.2, 3.3 and Corollaries 2.2, 2.4, 2.5, plus errata counterexamples |
| [Formalization Notes](#formalization-notes) | Mathematical discrepancies in `arXiv:2507.02881v1` and their compiling counterexamples |

## Formalization Notes

The following discrepancies in `Common_Fixed_Points_of_Cq-Commuting_Maps.tex` (`arXiv:2507.02881v1`) were identified during formalization, verified via compiling counterexamples under standard Lean axioms, and repaired in the formalized theorem statements:

1. **Theorem 1.1 (Gregús 1980, missing self-map condition $T(E) \subseteq E$, `Common_Fixed_Points_of_Cq-Commuting_Maps.tex:62–68`)**:
   The statement writes "Let $E$ be a closed convex subset of a Banach space $X$ and $T : X \to X$ a mapping..." without requiring $E$ nonempty or $T(E) \subseteq E$. Without $T(E) \subseteq E$, taking $E = [0, 1] \subset \mathbb{R}$, $T \equiv -1$, and $(a, b, c) = (1/2, 1/4, 1/4)$ satisfies all stated hypotheses trivially ($0 \le \mathrm{RHS}$), yet $T$ has no fixed point in $E$. Adding `E.Nonempty` and `Set.MapsTo T E E` repairs the statement (`gregus_fixedPt` in [`GregusFixedPoint.lean`](Papers/arxiv_2507_02881/GregusFixedPoint.lean)).
   - **Counterexample**: `Papers.arxiv_2507_02881.gregus1980_fails_without_mapsTo` in [`GregusFixedPoint.lean`](Papers/arxiv_2507_02881/GregusFixedPoint.lean).

2. **Example 1.9 (missing parameter regime for affineness at $q = 1/2$, `Common_Fixed_Points_of_Cq-Commuting_Maps.tex:254–285`)**:
   The paper defines $T : [0, 1] \to [0, 1]$ by $T(x) = 1$ for $x \in [0, 1)$ and $T(1) = 0$, and concludes that $T$ is affine with respect to $q = 1/2$ by evaluating $T(\lambda x + (1 - \lambda)\frac{1}{2})$ only for $x \in [0, 1)$ with $\lambda \in (0, 1)$ and for $x = 1$ with $\lambda = 1$, omitting the regime $x = 1$ with $\lambda \in (0, 1)$. At $x = 1$ and $\lambda = 1/2$,
   $$T\!\left(\tfrac{1}{2}\cdot 1 + \tfrac{1}{2}\cdot \tfrac{1}{2}\right) = T\!\left(\tfrac{3}{4}\right) = 1 \neq \tfrac{1}{2} = \tfrac{1}{2} T(1) + \tfrac{1}{2} T\!\left(\tfrac{1}{2}\right).$$
   - **Counterexample**: `Papers.arxiv_2507_02881.example1_9Map_not_isAffineAtOn` in [`Examples.lean`](Papers/arxiv_2507_02881/Examples.lean).
   - **Separation witness for Remark 1.8(3)**: `Papers.arxiv_2507_02881.constOneUnitInterval_isAffineAtOn` and `constOneUnitInterval_not_isQAffineOn` show that the constant map $x \mapsto 1$ on $[0, 1]$ is affine with respect to $1/2$ without being $1/2$-affine.

3. **Definition 1.10 vs. Theorem 2.1 (argument order in $C_q$-commutativity, `Common_Fixed_Points_of_Cq-Commuting_Maps.tex:287–289, 398, 449`)**:
   Definition 1.10 defines $C_q(A, T) = \bigcup_{k \in [0, 1]} C(A, T_k)$ where $T_k(x) = k T(x) + (1 - k) q$. In the proof of Theorem 2.1 (line 449), inferring weak compatibility of $(A_n, S)$ at $A_n(x) = S(x)$ requires $x \in C_q(S, A)$ (with $S$ in the first slot and $A$ dilated) rather than $x \in C_q(A, S)$. Because $C_q$-commutativity is not symmetric in general, Theorems 2.1, 2.3, 3.2, and 3.3 and Corollaries 2.2 and 2.4 assume $C_q$-commutativity of $(S, A)$ and $(T, B)$.
   - **Counterexample to symmetry**: `Papers.arxiv_2507_02881.cqCommuting_not_symm` in [`Examples.lean`](Papers/arxiv_2507_02881/Examples.lean) shows that on $E = [0, 1]$ with $q = 0$, $A \equiv 1$, and $S \equiv 0$, $(A, S)$ is vacuously $C_0$-commuting ($C_0(A, S) = \emptyset$) whereas $(S, A)$ is not ($0 \in C_0(S, A)$ via $k = 0$, yet $S(A(0)) = 0 \neq 1 = A(S(0))$).

4. **Corollary 2.4 (cross-reference "(i) and (iii)" instead of "(i) and (iv)", `Common_Fixed_Points_of_Cq-Commuting_Maps.tex:608–617`)**:
   The statement of Corollary 2.4 cites conditions (i) and (iii) of Theorem 2.1 rather than (i) and (iv), omitting $C_q$-commutativity and $q$-affineness. Without condition (iv), Corollary 2.4 fails: on $E = [-1, 1] \subset \mathbb{R}$ with $q = 0$, $S(x) = T(x) = -x$, and $A(x) = B(x) = 1$, conditions (i) and (iii), inequality `(2.4.1)`, weak continuity, demiclosedness at $0$, weak compactness of $S(E)$, and even $0$-affineness of $S, T$ all hold, yet $F(A) \cap F(B) \cap F(S) \cap F(T) = \emptyset$. The formalized Corollary 2.4 (`gregusMax_commonFixedPt_of_weakCompact` in [`MainTheorems.lean`](Papers/arxiv_2507_02881/MainTheorems.lean)) uses the intended conditions (i) and (iv) matching Theorem 2.3.
   - **Counterexample**: `Papers.arxiv_2507_02881.cor2_4_fails_with_cond_iii_instead_of_iv` in [`NonVacuity.lean`](Papers/arxiv_2507_02881/NonVacuity.lean).

5. **Example 2.6 ($C_{2/3}$-commutativity of $(B, T)$ at $k = 0$ and inequality `(2.1.1)`, `Common_Fixed_Points_of_Cq-Commuting_Maps.tex:638–714`)**:
   - *(a) Coincidence set $C_{2/3}(B, T)$*: Example 2.6 states $C_q(B, T) = \{2/3\}$. Under Definition 1.10 ($k \in [0, 1]$), taking $k = 0$ gives $T_0(x) = 2/3 = B(0)$, so $0 \in C_{2/3}(B, T)$, and $B(T(0)) = 1/3 \neq 2/3 = T(B(0))$; thus $(B, T)$ is not $C_{2/3}$-commuting over $k \in [0, 1]$, although $C(B, T_k) = \{2/3\}$ holds for every $k \in (0, 1]$.
   - *(b) Inequality `(2.1.1)`*: Example 2.6 states that inequality `(2.1.1)` holds with $c_1 = 1$, $c_2 = c_3 = 0$. At $(x, y) = (1, 1/2)$ with $q = 2/3$, we have $A(1) = 1/3$, $B(1/2) = 2/3$, $S(1) = 1/2$, and $T(1/2) = 3/4$, so $\lvert A(1) - B(1/2) \rvert = 1/3$, whereas $\delta(S(1), [2/3, 1/3]) = 0$, $\delta(T(1/2), \{2/3\}) = 1/12$, and $\lvert S(1) - T(1/2) \rvert = 1/4$, violating both `(2.2.1)` ($1/3 > 1/4$) and `(2.1.1)` ($1/9 > 1/16$).
   - **Counterexamples**: `Papers.arxiv_2507_02881.zero_mem_cqSet_example2_6_BT`, `example2_6_BT_not_isCqCommuting`, `example2_6_BT_coincidence_pos`, `example2_6_fails_gregusMaxIneq`, and `example2_6_fails_gregusQuadIneq` in [`Examples.lean`](Papers/arxiv_2507_02881/Examples.lean).

6. **Lemma 3.1 (missing hypothesis $u \notin \mathrm{int}(E)$, `Common_Fixed_Points_of_Cq-Commuting_Maps.tex:721–723`)**:
   Lemma 3.1 states $P_E(u) \subseteq \partial E$ for every subset $E \subseteq X$ and every $u \in X$. When $u \in \mathrm{int}(E)$, $P_E(u) = \{u\} \subseteq \mathrm{int}(E)$ is disjoint from $\partial E$. Adding $u \notin \mathrm{int}(E)$ repairs the inclusion (`hicks_humphries_bestApproximants_subset_frontier` in [`InvariantApprox.lean`](Papers/arxiv_2507_02881/InvariantApprox.lean)), and Theorems 3.2 and 3.3 (`invariantApprox_commonFixedPt_of_compact` and `invariantApprox_commonFixedPt_of_weakCompact`) handle the case $u \in \mathrm{int}(E)$ directly because $u \in P_E(u)$ is already a common fixed point.
   - **Counterexample**: `Papers.arxiv_2507_02881.bestApproximants_interior_not_subset_frontier` in [`Examples.lean`](Papers/arxiv_2507_02881/Examples.lean) ($E = [-1, 1] \subset \mathbb{R}$, $u = 0$).

7. **Theorems 3.2 and 3.3 (boundary invariance condition on $A, B$ vs. $S, T$, `Common_Fixed_Points_of_Cq-Commuting_Maps.tex:725–758`)**:
   The statements of Theorems 3.2 and 3.3 assume $S(\partial E) \subset E$ and $T(\partial E) \subset E$, whereas the proof (line 743) uses $A(\partial E) \subset E$ and $B(\partial E) \subset E$ to conclude $A(y), B(y) \in E$ for $y \in P_E(u) \subseteq \partial E$. Without $A(\partial E), B(\partial E) \subseteq E$, taking $X = \mathbb{R}$, $E = [1, 2]$, $u = 0$, $P_E(0) = \{1\}$, $S = T = \mathrm{id}$, and $A = B \equiv 0$ satisfies all stated conditions while $P_E(0) \cap F(A) \cap F(B) \cap F(S) \cap F(T) = \emptyset$. The formalized theorems (`invariantApprox_commonFixedPt_of_compact` and `invariantApprox_commonFixedPt_of_weakCompact` in [`InvariantApprox.lean`](Papers/arxiv_2507_02881/InvariantApprox.lean)) assume `MapsTo A (frontier E) E` and `MapsTo B (frontier E) E`.
   - **Counterexample**: `Papers.arxiv_2507_02881.invariantApprox_fails_without_AB_frontier` in [`NonVacuity.lean`](Papers/arxiv_2507_02881/NonVacuity.lean).

8. **Minor typographical notes**:
   - In Theorem 1.5 (line 111), item (iii) prints "compatible", whereas line 106 and the proof of Theorem 2.1 (line 451) invoke Theorem 1.5 under weak compatibility (`kameswari_commonFixedPt` in [`QuadraticContraction.lean`](Papers/arxiv_2507_02881/QuadraticContraction.lean)).
   - In Definition 1.11 (line 358), demiclosedness is stated for $y \in E$, whereas Theorems 2.3 and 3.3 apply demiclosedness of $S - A : E \to X$ at $0 \in X$, which need not lie in $E$ (`IsDemiclosedAtOn` in [`Defs.lean`](Papers/arxiv_2507_02881/Defs.lean)).
   - In Definition 1.13 (line 374), $P_E(u) = \{x \in E : d(x, y) = \delta(u, E)\}$ is a typographical slip for $d(u, x) = \delta(u, E)$, matching equation (1.13) on line 370 (`bestApproximants` in [`Defs.lean`](Papers/arxiv_2507_02881/Defs.lean)).

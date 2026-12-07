# On the difference of the intersection power graph and the power graph of a finite group

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sudip Bera and Peter J. Cameron, *"On the difference of the intersection power graph and the power graph of a finite group"* (`arXiv:2509.03919v2`, DOI `10.1016/j.disc.2026.115387`, *Discrete Mathematics*), built on `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

Source analyzed: `Diff-R2_DM_-Unmarked.tex` (`arXiv:2509.03919v2`, DOI `10.1016/j.disc.2026.115387`, *Discrete Mathematics*). All counterexamples and amended statements below compile without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Section 3, Lemma 3.5 — disjointness of the 4-way case split**:
   - **Note**: The lemma concludes that *exactly one* of four cases holds: (1) $x = e$, (2) $G$ is cyclic and $x$ is a generator, (3) $G$ is a cyclic $p$-group and $x$ is arbitrary, or (4) $G$ is generalized quaternion and $\mathrm{o}(x) = 2$. Whenever $G$ is a cyclic $p$-group (e.g., $G = \mathbb{Z}_2$), the identity element $x = e$ satisfies both (1) and (3), and any generator satisfies both (2) and (3).
   - **Lean counterexample**: `Papers.arxiv_2509_03919.dom_branches_overlap_zmod2` (`BasicProperties.lean`) exhibits `x = 1` in `Multiplicative (ZMod 2)` satisfying both branch (1) and branch (3).
   - **Formalization**: `Papers.arxiv_2509_03919.forall_mem_zpowers_or_iff_cases` proves the four-way equivalence (matching the original disjunction), while `Papers.arxiv_2509_03919.forall_mem_zpowers_or_iff_disjoint_cases` and `Papers.arxiv_2509_03919.disjoint_dom_refined_cases` restrict branch (2) to non-$p$-groups with $x \neq 1$ and branch (3) to $x \neq 1$, giving an exact mutually exclusive partition.

2. **Subsection 3.1, proof of Proposition 3.10 — singleton members of a Sperner family**:
   - **Note**: The proof sets $G = \prod_{x \in X} \mathbb{Z}_{p_x}$ and $g(F) = \prod_{x \in F} g_x$ and states that the map $F \mapsto g(F)$ embeds the intersection graph of $(X, \mathcal{F})$ as an induced subgraph of $\mathcal{D}(G)$. If $\mathcal{F}$ contains a singleton $F = \{x_0\}$ (e.g., an isolated vertex of $\Gamma$ in the construction of Proposition 3.9 if edges are absent, or any Sperner family with a singleton), then $\mathrm{o}(g(F)) = p_{x_0}$ is prime, so $g(F)$ is isolated in $\mathbb{D}(G)$ by Proposition 2.3 and thus does not lie in $V(\mathcal{D}(G))$ (`isEmpty_diffGraphVertex_zmod_prime` in `BasicProperties.lean`).
   - **Formalization**: In `Papers.arxiv_2509_03919.exists_cyclic_squarefree_diffGraph_embedding_of_isAntichain` (`BasicProperties.lean`), duplicating each point $x \in \bigcup \mathcal{F}$ into two distinct prime factors $(x, 0), (x, 1)$ together with one auxiliary prime factor keeps the group finite cyclic of squarefree order and ensures every non-empty $F \in \mathcal{F}$ maps to a non-isolated vertex of $\mathbb{D}(G)$ while preserving non-inclusion and intersection equivalences (with the singleton-$\{\emptyset\}$ edge case mapped to an arbitrary vertex of `diffGraph (primeFactorGroup 3)`).

3. **Section 4, Theorem 4.2 — isolated vertices in the non-semiprime cyclic case**:
   - **Note**: The second case of the formula asserts that when $G \cong \mathbb{Z}_m$ ($m \neq pq$) with $\lvert\pi(Z(G))\rvert \ge 2$, the set of isolated vertices of $\mathbb{D}(G)$ is $\mathcal{G}(\mathbb{Z}_m) \cup \{e\}$. This omits the elements of prime order in $\mathbb{Z}_m$, which are also isolated in $\mathbb{D}(\mathbb{Z}_m)$ by Proposition 2.3.
   - **Lean counterexample**: `Papers.arxiv_2509_03919.mem_isolatedVertices_zmod12_six` (`Connectivity.lean`) verifies on `Multiplicative (ZMod 12)` ($\lvert\pi(Z(G))\rvert = 2$, $12 \neq pq$) that `Multiplicative.ofAdd 6` has order $2$, lies in `isolatedVertices G`, and does not lie in `cyclicGenSet G ∪ {1}`.
   - **Formalization**: `Papers.arxiv_2509_03919.isolatedVertices_of_isCyclic_of_nonempty` (`CyclicConnectivity.lean`) and `Papers.arxiv_2509_03919.isolatedVertices_classification_of_two_le_center_primes` (`Connectivity.lean`) include $\{g \in G : \mathrm{orderOf}(g) \text{ is prime}\}$ in the non-semiprime cyclic branch (`cyclicGenSet G ∪ {g : G | (orderOf g).Prime} ∪ {1}`).

4. **Section 5, Lemma 5.2 — hypotheses on $H$ and $h$ in $Q_{2^n}$**:
   - **Note**: The statement refers to "$H = \langle x \rangle$ the unique subgroup of index $2$ in $Q_{2^n}$, with $n \ge 3$" and concludes that any $g \in Q_{2^n} \setminus H$ and $h \in H$ with $\mathrm{o}(h) \neq 2$ are adjacent in $\mathcal{D}(Q_{2^n})$. For $n = 3$ ($Q_8$), $Q_8$ has three cyclic subgroups of index $2$, not one; additionally, $h = 1 \in H$ satisfies $\mathrm{o}(1) = 1 \neq 2$ while $1$ is isolated in $\mathbb{D}(Q_{2^n})$.
   - **Lean counterexamples**: `Papers.arxiv_2509_03919.quaternionGroup_two_three_cyclic_index_two_subgroups` and `Papers.arxiv_2509_03919.not_undeletedDiffGraph_adj_one_quaternionGroup_two` (`PGroups.lean`) construct three distinct cyclic index-$2$ subgroups of `QuaternionGroup 2` ($Q_8$) and verify that $h = 1$ has order $\neq 2$ yet is non-adjacent to every $g \notin H$.
   - **Formalization**: `Papers.arxiv_2509_03919.undeletedDiffGraph_adj_of_isGeneralizedQuaternion` and `diffGraph_adj_of_isGeneralizedQuaternion` (`PGroups.lean`) assume that $H$ is any cyclic subgroup of index $2$ and $h \neq 1$ (`orderOf h ≠ 2`), from which `isIsolated_undeletedDiffGraph_iff_of_isGeneralizedQuaternion` and `nonempty_diffGraphVertex_of_isGeneralizedQuaternion` follow for all $n \ge 3$.

5. **Section 6, proof of Lemma 6.3 — subgroup-count step**:
   - **Note**: The proof claims that every non-cyclic finite nilpotent group $G$ with $\lvert\pi(G)\rvert = 3$ admits a prime $p_1$ dividing $\lvert G \rvert$ for which $G$ has at least three distinct cyclic subgroups of order $p_1$. For $G = Q_8 \times \mathbb{Z}_3 \times \mathbb{Z}_5$, $G$ is non-cyclic and nilpotent with $\pi(G) = \{2, 3, 5\}$, yet $G$ has a unique subgroup of order $p$ for each $p \in \{2, 3, 5\}$.
   - **Lean counterexample**: `Papers.arxiv_2509_03919.nilpotent_noncyclic_three_primes_subsingleton_primeOrderSubgroups` (`PerfectionBipartiteEuler.lean`) proves on `QuaternionGroup 2 × Multiplicative (ZMod 3) × Multiplicative (ZMod 5)` that $G$ is nilpotent, non-cyclic, satisfies `(groupPrimeDivisors G).card = 3`, and has `Nat.card (Group.primeOrderSubgroups p G) ≤ 1` for every prime $p$.
   - **Formalization**: `Papers.arxiv_2509_03919.not_isPerfect_diffGraph_of_isNilpotent_not_isCyclic` (`PerfectionBipartiteEuler.lean`) keeps the theorem statement intact by handling a generalized quaternion Sylow $2$-subgroup directly via an embedded cyclic $\mathbb{Z}_{4 p_2 p_3}$ subgroup containing an induced $C_5$.

6. **Subsection 6.2, proof of Theorem 6.6 — even graph vs. connectedness**:
   - **Note**: The theorem states correctly that for every finite group $G$, $\mathcal{D}(G)$ is an even graph (every vertex has even degree, equivalently the edge set decomposes into edge-disjoint cycles). The proof remarks that connectedness follows naturally and invokes Euler's theorem for closed Eulerian trails, whereas $\mathcal{D}(G)$ can be disconnected (or empty, e.g., for $G = \mathbb{Z}_{pq}$) and possesses a closed Eulerian trail if and only if $\mathcal{D}(G)$ is connected.
   - **Lean formalization**: `Papers.arxiv_2509_03919.even_degree_diffGraph` and `hasCycleDecomposition_diffGraph` (`PerfectionBipartiteEuler.lean`) establish the even-degree and cycle-decomposition theorem unconditionally for all finite groups, while `exists_closed_isEulerian_diffGraph_of_connected` and `exists_vertex_closed_isEulerian_diffGraph_iff` state the exact connectedness condition for closed Eulerian trails.

7. **Section 7, proof of Theorem 7.4 — Suzuki groups $\mathrm{Sz}(q)$ and $Q_8$**:
   - **Note**: To prove $\mathcal{D}(\mathrm{Sz}(q)) \neq \emptyset$ for $q = 2^{2m+1} > 2$, the proof takes two elements $x, y$ of order $4$ in a Sylow $2$-subgroup satisfying $x^2 = y^2 = z$ with $z^2 = 1$ and asserts that $\langle x, y \rangle$ is a quaternion group $Q_8$. In $\mathrm{Sz}(q)$, however, any two elements $x, y$ of the Sylow $2$-subgroup satisfying $x^2 = y^2 \neq 1$ commute (`suzuki_elements_commute_of_sq_eq`), and by Sylow's theorem $\mathrm{Sz}(q)$ ($m \ge 1$, e.g. $\mathrm{Sz}(8)$) contains no subgroup isomorphic to $Q_8$.
   - **Lean counterexample**: `Papers.arxiv_2509_03919.not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup` (and `_one` for $\mathrm{Sz}(8)$ in `SimpleGroups.lean`) proves that no subgroup of `TauCeti.suzukiGroup m` ($m \ge 1$) is isomorphic to `QuaternionGroup 2`.
   - **Formalization**: `Papers.arxiv_2509_03919.nonempty_diffGraphVertex_suzukiGroup` (`SimpleGroups.lean`) proves non-emptiness directly under standard Lean axioms using explicit unipotent elements $u(1, 0)$ and $u(1, \beta)$ ($\beta \in \mathbb{F}_q \setminus \{0, 1\}$), which have order $4$, share the nontrivial square $u(0, 1)$, and neither belongs to the cyclic subgroup generated by the other.

8. **Section 8 — divisor condition on $(g, g^d z)$ in unique-involution groups**:
   - **Note**: Section 8 writes that if $g \notin F$ and $d$ is a proper divisor of $\lvert G \rvert$, then $g^d z \in F$ is adjacent to $g$ in $\mathcal{D}(G)$. When $d \mid \lvert G \rvert$ does not satisfy $1 < d < \mathrm{o}(g)$ (for instance $d = 2 \mid 6$ or $d = 1$ on $G = \mathbb{Z}_6$ with $z = 3$ and $g = 2$ of order $3$), $g$ and $g^d z$ are adjacent in the power graph $\mathcal{P}(G)$ and therefore non-adjacent in $\mathbb{D}(G)$ and $\mathcal{D}(G)$.
   - **Lean counterexample**: `Papers.arxiv_2509_03919.not_undeletedDiffGraph_adj_pow_mul_unique_involution_zmod_six` (`PGroups.lean`) checks both $d = 2 \mid \lvert \mathbb{Z}_6 \rvert$ and $d = 1 \mid \mathrm{o}(g)$ on `Multiplicative (ZMod 6)` with $z = 3$ and $g = 2$.
   - **Formalization**: `Papers.arxiv_2509_03919.undeletedDiffGraph_adj_pow_mul_unique_involution` and `diffGraph_adj_pow_mul_unique_involution` (`PGroups.lean`) replace the divisor hypothesis with $d \mid \mathrm{o}(g)$ and $1 < d < \mathrm{o}(g)$, and `undeletedDiffGraph_adj_pow_mul_unique_involution_zmod_eighteen` instantiates the repaired edge on `Multiplicative (ZMod 18)`.

## Source & Attribution

- **Title**: *On the difference of the intersection power graph and the power graph of a finite group*
- **Author(s)**: Sudip Bera, Peter J. Cameron
- **Copyright**: Copyright © 2025 Sudip Bera, Peter J. Cameron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.03919v2 (`arXiv:2509.03919v2`); DOI: https://doi.org/10.1016/j.disc.2026.115387; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `Diff-R2_DM_-Unmarked.tex` (`arXiv:2509.03919v2`, 1,447 lines up to `\end{document}`), excluding uncompiled `\begin{comment}` blocks.
- **Non-theorem expository, historical, computational, and open-problem sections**:
  - **Section 8 (historical classification outline)**: All original structural claims stated in the paper for a group $G$ with a unique involution — the even-order set $F$, $|G| \le 2|F|$, $F$ forming a clique in $\mathcal{G}_I(G)$, power-graph adjacency $g \sim gz$ for $g \notin F$, the repaired adjacency $(g, g^d z)$ in $\mathcal{D}(G)$, and the Sylow $2$-subgroup dichotomies for $G$ and $G/\langle z\rangle$ — are proved in `PGroups.lean`. The succeeding prose paragraph outlining historical background results (Gorenstein–Walter 1964 on groups with dihedral Sylow $2$-subgroups, Burnside's transfer theorem, and Glauberman's cohomological uniqueness cited via Babai–Cameron 2000) and the concluding binary-polyhedral remark are literary citations not framed as theorems of the paper.
  - **Section 9 (computational $M_{11}$ example)**: Reports empirical twin-reduction graph counts ($825 = 165 + 660$ vertices, valency $5$, diameter $9$, girth $3$, automorphism group $M_{11}$) without any formal theorem or proof in the source.
  - **Section 10 (open problems)**: Lists four open research questions (Questions 10.1–10.4) on connectivity when $|\pi(Z(G))| \le 1$, isolated vertices, perfectness, and bipartiteness; none is asserted as a theorem or assumed anywhere.
- **Compiled formalization notes**: Eight discrepancies found in the compiled source are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Axioms

All 772 declarations across the 8 modules compile without `sorry` under the standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one `PaperLib` `@[megatheorem]`:

- `Group.cameronMannaMehatari_isCograph_powerGraph_iff` (`PaperLib/GroupTheory/PowerGraph/CographSimple.lean`, Cameron–Manna–Mehatari 2022, Theorem 1.3): invoked solely by `Papers.arxiv_2509_03919.isEmpty_diffGraphVertex_of_isNonabelianSimple_iff` (`Papers/arxiv_2509_03919/SimpleGroups.lean`, Theorem 7.4) via `Group.isCMMCographSimpleFamily_of_isCograph_powerGraph`.

All results in Sections 1–6 and Section 8, all counterexamples and amended statements in `## Formalization Notes`, and the $\mathrm{PSL}(2, q)$, $\mathrm{Sz}(q)$, and $\mathrm{PSL}(3, 4)$ results in Section 7 depend only on standard Lean 4 axioms.

## Module Map

| File | Coverage | Link |
|:--- |:--- |:--- |
| `Defs.lean` | Section 1: $\pi(G)$, $\pi(a)$, $\mathbb{D}(G)$, $\mathcal{I}(\mathbb{D}(G))$, $\mathcal{D}(G)$, base graph $\mathcal{B}(G)$, $\mathcal{G}_a$, $\mathcal{G}(G)$, quotient map | [`Defs.lean`](Papers/arxiv_2509_03919/Defs.lean) |
| `WhenEmpty.lean` | Section 2: subgroup heredity (Proposition 2.1), two-generator/centerless induction (Theorem 2.2), prime-order isolation (Proposition 2.3), $A_5$, cograph implication (Proposition 2.5), $\mathbb{Z}_4 \times \mathbb{Z}_2$ counterexample | [`WhenEmpty.lean`](Papers/arxiv_2509_03919/WhenEmpty.lean) |
| `BasicProperties.lean` | Section 3: $p$-group/completeness bridges (Lemmas 3.1–3.4), repaired dominating-element classification (Lemma 3.5) + $\mathbb{Z}_2$ overlap check, $\mathcal{G}_a$ independence & blow-up (Lemmas 3.6–3.7), Sperner intersection graphs (Propositions 3.9–3.10) & universality (Theorem 3.8) on squarefree cyclic groups and $\mathrm{PSL}(2,p)$ | [`BasicProperties.lean`](Papers/arxiv_2509_03919/BasicProperties.lean) |
| `CyclicConnectivity.lean` | Subsection 4.1: divisor graphs $\mathcal{B}_1(n), \mathcal{B}(n)$, isomorphisms $\mathcal{B}(G) \cong \mathcal{B}(\lvert G\rvert)$, emptiness & $\operatorname{diam} \le 3$ (Lemma 4.3, Theorem 4.5), sharpness on $\mathbb{Z}_{p^3 q}$ | [`CyclicConnectivity.lean`](Papers/arxiv_2509_03919/CyclicConnectivity.lean) |
| `Connectivity.lean` | Subsections 4.2–4.3 & main Section 4: central-prime slices $\mathcal{U}_x, \mathcal{V}_y, \mathcal{V}$ (Lemmas 4.6–4.7), triangles (Lemma 4.8), distance $\le 2$ (Theorem 4.9), diameter $\le 6$ (Theorem 4.10), $\mathbb{Z}_m \times Q_{2^n}$ (Lemma 4.11), main connectivity (Theorem 4.1), repaired Theorem 4.2 + $\mathbb{Z}_{12}$ witness | [`Connectivity.lean`](Papers/arxiv_2509_03919/Connectivity.lean) |
| `PGroups.lean` | Section 5 & Section 8: repaired $Q_{2^n}$ adjacency (Lemma 5.2) + $Q_8$ counterexamples, isolated vertices (Lemma 5.3), trivial-intersection cyclic covers (Lemma 5.4, Theorem 5.1), unique-involution half-bound, clique, repaired $(g, g^d z)$ + $\mathbb{Z}_6$ witness, Sylow $2$-subgroups | [`PGroups.lean`](Papers/arxiv_2509_03919/PGroups.lean) |
| `PerfectionBipartiteEuler.lean` | Section 6: nilpotent perfectness (Theorem 6.1, Proposition 6.2, Lemmas 6.3–6.4) + $Q_8 \times \mathbb{Z}_3 \times \mathbb{Z}_5$ counterexample, bipartiteness (Theorem 6.5), even degrees, cycle decompositions, and closed Eulerian trail equivalence (Theorem 6.6) | [`PerfectionBipartiteEuler.lean`](Papers/arxiv_2509_03919/PerfectionBipartiteEuler.lean) |
| `SimpleGroups.lean` | Section 7: dihedral isomorphism (Lemma 7.1), full $\mathrm{PSL}(2, q)$ emptiness criterion (Proposition 7.2), $\mathrm{Sz}(q)$ and $\mathrm{PSL}(3, 4)$ non-emptiness + $\mathrm{Sz}(8)$ no-$Q_8$ proof, simple-group classification (Theorem 7.4) | [`SimpleGroups.lean`](Papers/arxiv_2509_03919/SimpleGroups.lean) |

Reusable group-theoretic and graph-theoretic foundations added to `PaperLib/` in support of this formalization:
- `PaperLib/GroupTheory/PowerGraph/Intersection.lean`: `Group.intersectionPowerGraph`, spanning-subgraph containment, `Group.IsGeneralizedQuaternion`, `Group.primeOrderSubgroups`, Sylow/prime-order-subgroup structure, `Group.intersectionPowerGraph_eq_top_iff`, and `Group.IsPowerDominating`.
- `PaperLib/GroupTheory/PowerGraph/CographSimple.lean`: `Nat.IsPrimePowOrSemiprime`, cyclic power-graph cograph characterization, `Group.IsPSL2CographParam`, `Group.IsSuzukiCographParam`, `Group.IsCMMCographSimpleFamily`, and the allowlisted megatheorem `Group.cameronMannaMehatari_isCograph_powerGraph_iff` with `@[megatheorem_corollary]` corollaries.

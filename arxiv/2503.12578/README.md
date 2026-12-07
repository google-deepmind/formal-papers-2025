# The topology of simple games (`arXiv:2503.12578v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below concern the compiled text of Leah Valentiner and Ismar Volić, *The topology of simple games*, `main.tex` (`arXiv:2503.12578v1`, lines 1–1592 prior to `\end{document}`). All Lean counterexamples and amended statements live inside `namespace Papers.arxiv_2503_12578` and are verified under standard Lean axioms.

---

### 1. Vetoer singletons are not blocking when the vetoer is a passer (`main.tex:333`, `v1`)

- **Source location**: Section 2.2, `main.tex:333` (`arXiv:2503.12578v1`).
- **Source statement**: *"If $p_i$ is a vetoer, then $\{p_i\}$ is a blocking coalition."*
- **Note**: By Definition 2.4 (`main.tex:266`), a coalition $S$ is blocking only if both $S$ and $N \setminus S$ are losing. By Definition 2.7 (`main.tex:325, 327`), a dictator $p_i$ (more generally, any vetoer who is also a passer) is a vetoer whose singleton coalition $\{p_i\}$ is **winning**, so $\{p_i\}$ is not losing and therefore not blocking.
- **Lean counterexample**: `SimpleGame.dictator_isVetoer_not_isBlocking` in [`SimpleGames.lean`](Papers/arxiv_2503_12578/SimpleGames.lean) proves `(dictatorGame ι p).IsVetoer p ∧ ¬ (dictatorGame ι p).IsBlocking {p}` for any finite player type `ι` (satisfying `v(N) = 1` and `v(∅) = 0` whenever `Nontrivial ι`).
- **Amended statements**: `SimpleGame.isBlocking_singleton_of_isVetoer` in [`SimpleGames.lean`](Papers/arxiv_2503_12578/SimpleGames.lean) proves `G.IsBlocking {p}` under the added hypothesis `¬ G.IsPasser p` (which holds automatically whenever two distinct vetoers exist, as proved in `SimpleGame.isBlocking_singleton_of_ne_isVetoer`).

---

### 2. Winning coalitions of `G*` need not be blocking in `G` (`main.tex:388`, `v1`)

- **Source location**: Section 2.4, `main.tex:388` (`arXiv:2503.12578v1`).
- **Source statement**: *"In light of Definition 2.4, winning coalitions of $G^*$ are precisely the blocking coalitions of $G$."*
- **Note**: By Definition 2.9 (`main.tex:381-385`), a coalition $S$ wins in $G^*$ iff $N \setminus S$ loses in $G$. By Definition 2.4 (`main.tex:266`), however, $S$ is blocking in $G$ iff **both** $S$ and $N \setminus S$ lose in $G$. Consequently, any winning coalition $S$ in $G$ whose complement $N \setminus S$ loses in $G$ wins in $G^*$ without being blocking in $G$. In particular, this fails at $S = N$ for every game satisfying $v(\emptyset) = 0$ and $v(N) = 1$, and even on proper coalitions such as $\{p_1, p_2\}$ in the constant-sum majority game $V(2; 1, 1, 1)$ (`symmetricGame (Fin 3) 2`).
- **Lean counterexamples**: `SimpleGame.dual_wins_univ_not_isBlocking` (for any game satisfying `G.IsLosing ∅` and `G.Wins Finset.univ`) and `symmetricGame_dual_wins_not_isBlocking` (`{0, 1}` wins in `(symmetricGame (Fin 3) 2).dual` while winning—hence not blocking—in `symmetricGame (Fin 3) 2`) in [`SimpleGames.lean`](Papers/arxiv_2503_12578/SimpleGames.lean).
- **Formalized statement**: `SimpleGame.isBlocking_iff_isLosing_and_dual_wins` in [`SimpleGames.lean`](Papers/arxiv_2503_12578/SimpleGames.lean) proves the exact equivalence `G.IsBlocking S ↔ G.IsLosing S ∧ G.dual.Wins S`.

---

### 3. Example 2.11 (`V(7; 4, 4, 1, 1, 1, 1)`) is proper but not self-dual (`main.tex:399-401, 498-500`, `v1`)

- **Source location**: Example 2.11 (`main.tex:399-401`) and its weighted representation in Example 2.16 (`main.tex:498-500`) in `arXiv:2503.12578v1`.
- **Source statement**: Defines the 6-player game `selfDualSixEx` with minimal winning coalitions $\{p_1, p_2\}$ and $p_1$ or $p_2$ together with any three of $\{p_3, p_4, p_5, p_6\}$, identifies it with the weighted game $V(7; 4, 4, 1, 1, 1, 1)$, and states that *"this game is self-dual."*
- **Note**: `selfDualSixEx` equals $V(7; 4, 4, 1, 1, 1, 1)$ (`selfDualSixEx_eq_weightedGame`), which has total weight $12$ and quota $7 > 12/2$, so it is proper. However, the complementary coalitions $\{p_1, p_3, p_4\}$ and $\{p_2, p_5, p_6\}$ (`{0, 2, 3}` and `{1, 4, 5}` on `Fin 6`) each have total weight $4 + 1 + 1 = 6 < 7$, so both are losing. Hence `selfDualSixEx` is neither strong nor constant sum, and by Proposition 2.10 it is not self-dual (`{0, 2, 3}` wins in `selfDualSixEx.dual` while losing in `selfDualSixEx`).
- **Lean counterexample**: `selfDualSixEx_properties` in [`SimpleGames.lean`](Papers/arxiv_2503_12578/SimpleGames.lean) proves `selfDualSixEx.IsProper ∧ ¬ selfDualSixEx.IsStrong ∧ ¬ selfDualSixEx.IsConstantSum ∧ selfDualSixEx.dual ≠ selfDualSixEx`.
- **Formalized statement**: Increasing player `p_3`'s weight from `1` to `2` gives $V(7; 4, 4, 2, 1, 1, 1)$ (`repairedSelfDualSixEx` in [`SimpleGames.lean`](Papers/arxiv_2503_12578/SimpleGames.lean)), which has odd total integer weight $13 = 2 \cdot 6 + 1$ and quota $7$, and `repairedSelfDualSixEx_selfDual` proves `repairedSelfDualSixEx.IsConstantSum ∧ repairedSelfDualSixEx.dual = repairedSelfDualSixEx` via `isConstantSum_weightedGame_odd_nat`.

---

### 4. Literal simplex list in Example 3.3 omits four 2-faces of `{v_3, v_4, v_5, v_6}` (`main.tex:693-700`, `v1`)

- **Source location**: Example 3.3 (`main.tex:693-700`), compared with Figure 2 (`main.tex:777-811`) in `arXiv:2503.12578v1`.
- **Source statement**: Explicitly enumerates a 33-element collection $K$ on $V = \{v_1, \dots, v_6\}$ including the 3-simplex $\{v_3, v_4, v_5, v_6\}$.
- **Note**: The explicit 33-element listing omits the four 2-element faces $\{v_3, v_4, v_5\}$, $\{v_3, v_4, v_6\}$, $\{v_3, v_5, v_6\}$, and $\{v_4, v_5, v_6\}$ of $\{v_3, v_4, v_5, v_6\}$, so the literal set is not closed under subsets and fails condition (2) of Definition 3.1. Figure 2 (`main.tex:787, 809`) draws $\{v_3, v_4, v_5, v_6\}$ as a solid red tetrahedron, which implicitly includes all four boundary 2-faces.
- **Lean counterexample**: `complexExample2Literal_not_isRelLowerSet` in [`SimplicialDuality.lean`](Papers/arxiv_2503_12578/SimplicialDuality.lean) proves that the literal 33-element `Finset` fails downward closure (`¬ IsRelLowerSet (complexExample2Literal : Set (Finset (Fin 6))) Finset.Nonempty`), while `{2, 3, 4} ∈ complexExample2`.
- **Amended object**: `complexExample2` in [`SimplicialDuality.lean`](Papers/arxiv_2503_12578/SimplicialDuality.lean) includes the full simplex on `{2, 3, 4, 5}` together with the 2-skeleta on `{0, 2, 3, 4, 5}` and `{1, 2, 3, 4, 5}`, forming a valid `AbstractSimplicialComplex (Fin 6)`.

---

### 5. Boundary hypotheses in Proposition 3.11, Part 2 (`main.tex:926-930`, `v1`)

- **Source location**: Proposition 3.11, Part 2 (`main.tex:926-930`, proof `main.tex:940-944`) in `arXiv:2503.12578v1`.
- **Source statement**: For disjoint simplicial complexes $K$ on $N$ and $K'$ on $N'$, asserts unconditionally that $K^* \star K'^* = ((K \star \mathcal{P}(N')) \cup (K' \star \mathcal{P}(N)))^*$.
- **Note**: In the proof (`main.tex:942`), the claim that $\sigma \in K^* \star K'^*$ yields $\sigma^c \cap N \notin K$ and $\sigma^c \cap N' \notin K'$ fails when $\sigma$ is supported entirely on one factor (say $\sigma \cap N = \emptyset$ and $\sigma \in K'^*$), because $\emptyset \notin K^*$ in a simplicial complex (which excludes $\emptyset$, cf. `main.tex:717, 1223` and Examples 3.2–3.10). In particular:
  1. If $N$ is nonempty and $N \in K$ (so $K = \Delta^{|N|-1}$ is the full simplex on $N$), then $\sigma^c \cap N = N \in K$ implies $\sigma^c \in K \star \mathcal{P}(N')$, so $\sigma$ fails to lie in the right-hand side whenever $K'^* \neq \emptyset$.
  2. If $N = \emptyset$, then $\sigma^c \cap N = \emptyset$ lies in the face ideal of $K \star \mathcal{P}(N')$ via $\mathcal{P}(N')$, again breaking the equality.
- **Lean counterexamples**: `not_alexanderDual_join_alexanderDual_of_univ_mem_left`, `not_alexanderDual_join_alexanderDual_top_fin_one` (using the genuine 0-simplex `⊤` on `Fin 1` and three isolated vertices `⊥` on `Fin 3`), and `not_alexanderDual_join_alexanderDual_empty` in [`SimplicialDuality.lean`](Papers/arxiv_2503_12578/SimplicialDuality.lean).
- **Amended statements**: In [`SimplicialDuality.lean`](Papers/arxiv_2503_12578/SimplicialDuality.lean):
  - `sumJoin_alexanderDual_eq` and `faceIdeal_alexanderDual_sumJoin` hold unconditionally in the `LowerSet` face-ideal lattice (where $\emptyset$ is included as a face).
  - `alexanderDual_join_alexanderDual` and `abstract_alexanderDual_join_alexanderDual` prove the simplicial identity under `[Nonempty α] [Nonempty β]`, `(Finset.univ : Finset α) ∉ K`, and `(Finset.univ : Finset β) ∉ L`.

---

### 6. Game homomorphisms need not preserve losing coalitions or induce simplicial maps (`main.tex:1127-1131`, `v1`)

- **Source location**: Section 4 (`main.tex:1127-1131`), contradicting Definition 2.13 (`main.tex:429-433`) and `main.tex:444` in `arXiv:2503.12578v1`.
- **Source statement**: *"Recall from Definition 2.13 that a homomorphism of games $(N,v)$ and $(N',v')$ is a function $\phi\colon \mathcal P(N) \to \mathcal P(N')$ induced by a function $N\to N'$ that sends winning coalitions to winning coalition and losing coalitions to losing coalitions. In particular, a homomorphism induces a simplical map $K_{\mathcal L}\longrightarrow K_{\mathcal L'}$..."*
- **Note**: Definition 2.13 (`main.tex:430-433`) requires only forward preservation of winning coalitions (`S winning in G ⟹ φ(S) winning in G'`), and `main.tex:444` explicitly observes that *"a homomorphism preserves the winning structure of a game, but not necessarily the losing structure since losing coalitions could get sent to winning coalitions."* Consequently, an arbitrary `SimpleGameHom` need not map losing coalitions to losing coalitions and need not induce a simplicial map `K_L → K_{L'}`.
- **Lean counterexample**: `not_simplicialMap_of_simpleGameHom` in [`Correspondence.lean`](Papers/arxiv_2503_12578/Correspondence.lean) constructs the identity map `SimpleGameHom G₁ G₂` from the 2-player unanimity game `G₁` (`{0}` loses) to the 2-player game `G₂` where every nonempty coalition wins (`{0}` wins), giving a counterexample to simpliciality on `G₁.losingComplex → G₂.losingComplex`.
- **Amended statements**: `SimpleGameHom.losingSimplicialMap` and `SimpleGameHom.map_losingComplex_le_iff` in [`Correspondence.lean`](Papers/arxiv_2503_12578/Correspondence.lean) establish the simplicial map `G₁.losingComplex → G₂.losingComplex` precisely when `φ` preserves losing (nonempty) coalitions; `SimpleGameIso.losingSimplicialEquiv`, `SimpleGameIso.activeComplexSimplicialEquiv`, and `SimpleGameIso.realizationHomeomorph` establish the unconditional simplicial equivalence and homeomorphism for `SimpleGameIso`.

---

### 7. Binomial coefficient, degree-0 unreduced homology, and quota bounds in Theorem 4.5 (`main.tex:1148-1158`, `v1`)

- **Source location**: Theorem 4.5 (`main.tex:1148-1158`) and its proof (`main.tex:1162-1179`) in `arXiv:2503.12578v1`.
- **Source statement**: States that an $n$-player simple game $(N, v)$ is symmetric with quota $q$ if and only if
  $$\beta_i(K_{\mathcal L}) = \begin{cases} \binom{n}{q}, & i = q - 2; \\ 0, & \text{otherwise}, \end{cases}$$
  where Section 3.4 (`main.tex:982`) specifies unreduced homology.
- **Note**: Three corrections are needed (verified over every division ring `𝔽`, including `ℚ`):
  1. **Binomial coefficient**: For $2 \le q \le n$, the complex $K_{\mathcal L}$ is the $(q - 2)$-skeleton of $\Delta^{n - 1}$. Its $\binom{n}{q}$ boundary $(q - 2)$-cycles on $q$-element vertex subsets are not linearly independent in homology (already for $(n = 4, q = 3)$, $K_{\mathcal L} \cong K_4$ has four triangles summing to $0$, giving $\beta_1 = 3 = \binom{3}{2} \neq \binom{4}{3} = 4$). The exact $(q - 2)$-th reduced Betti number is $\binom{n - 1}{q - 1}$.
  2. **Unreduced vs. reduced degree-0 homology**: Because $K_{\mathcal L}$ is nonempty for $2 \le q \le n$, unreduced $\beta_0(K_{\mathcal L}) = 1$ when $3 \le q \le n$ (and $\beta_0 = n = 1 + \binom{n - 1}{1}$ when $q = 2$), whereas vanishing for $i \neq q - 2$ holds in *reduced* homology $\tilde{\beta}_i(K_{\mathcal L})$.
  3. **Quota range $2 \le q \le n$**: At $q = 1$, every player is a passer, so $K_{\mathcal L} = \emptyset$ has empty active vertex set and $\beta_i = \tilde{\beta}_i = 0$ for all $i$. For $q > n$, every coalition loses, so $K_{\mathcal L} = \Delta^{n - 1}$ is contractible ($\tilde{\beta}_i = 0$ for all $i$, $\beta_0 = 1$), and any cone game (with or without passers) has the exact same reduced and unreduced Betti numbers without being symmetric.
- **Lean counterexamples**: Five counterexamples in [`HomologySymmetric.lean`](Papers/arxiv_2503_12578/HomologySymmetric.lean):
  - `symmetricGame_four_three_counterexample` ($n = 4, q = 3$: $\beta_0 = 1$, $\beta_1 = \tilde{\beta}_1 = 3 \neq 4 = \binom{4}{3}$);
  - `symmetricGame_four_two_counterexample` ($n = 4, q = 2$: $\beta_0 = 4$, $\tilde{\beta}_0 = 3 \neq 6 = \binom{4}{2}$);
  - `symmetricGame_quota_one_counterexample` ($n = 2, q = 1$: empty active complex, all Betti numbers $0$);
  - `dictator_counterexample_quota_gt_card` ($n = 2, q = 3$: `dictatorGame (Fin 2) 0` and `symmetricGame (Fin 2) 3` have identical Betti spectra);
  - `cone_nonpasser_counterexample_quota_gt_card` ($n = 3, q = 4$: passer-free cone game with `G.IsLosing ∅` matching the entire Betti spectrum of `symmetricGame (Fin 3) 4`).
- **Amended statements**: `homologySymmetric_reduced_iff`, `homologySymmetric_unreduced_iff`, `homologySymmetric_losingAbstractComplex_iff`, and `orderFreeReducedBetti_activeComplex_eq_iff_eq_symmetricGame` in [`HomologySymmetric.lean`](Papers/arxiv_2503_12578/HomologySymmetric.lean) prove the exact characterization for $2 \le q \le n$ over any division ring `𝔽`, using the skeleton rigidity theorem `orderFreeReducedBetti_eq_choose_iff_eq_skeleton` in [`SkeletonHomology.lean`](Papers/arxiv_2503_12578/SkeletonHomology.lean).

---

### 8. Vertex retention and the grand coalition in Proposition 5.2 and `K = \Delta^{n-1}` (`main.tex:1259-1295`, `v1`)

- **Source location**: The definition of observable coalition in Section 5 (`main.tex:1259-1261`), Proposition 5.2 (`main.tex:1277-1278`), vertex-retention convention (`main.tex:1280`), Example 5.3 (`main.tex:1287-1293`, which applies Proposition 5.2 to the complex from Example 3.10), and special case $K = \Delta^{n - 1}$ (`main.tex:1295`) in `arXiv:2503.12578v1`.
- **Source statement**: Defines a feasible coalition $\sigma \in K$ to be *observable* if $\sigma^c \in K$, states that the observable coalitions form $K - (K \cap K^*)$ while retaining vertices $V$, computes $\{\{v_1\}, \{v_2\}, \{v_3\}, \{v_4\}, \{v_1, v_4\}, \{v_2, v_3\}\}$ in Example 5.3 (on the complex from Example 3.10), and states for $K = \Delta^{n - 1}$ that $K^* = \emptyset$ (explaining by abuse of notation that $K^*$ consists only of vertices $V$) and $K - K^* = K$.
- **Note**: In a simplicial complex $K$ (which excludes $\emptyset$, cf. `main.tex:717, 1223`), literal observability (`σ ∈ K ∧ σᶜ ∈ K`, formalized as `IsObservable`) differs from the vertex-retaining set `observableWithVertices K` in two boundary regimes:
  1. In Example 5.3 (for the complex $K$ from Example 3.10), no 3-element set belongs to $K$, so for each vertex $v_i$, $\{v_i\}^c \notin K$; thus none of the singletons $\{v_i\}$ is literally observable (`observableSet` consists solely of `{{0, 3}, {1, 2}}`).
  2. When $K = \Delta^{n - 1}$ (`⊤` over a nonempty finite vertex type), the grand coalition $N = \mathrm{univ}$ has complement $\emptyset \notin K$, so $N$ is not literally observable (`observableSet ⊤ = {σ | σ.Nonempty ∧ σ ≠ Finset.univ}`), even though `⊤.alexanderDual = ⊥` and `observableWithVertices ⊤ = ⊤`.
- **Lean counterexamples**: `singleton_not_isObservable_alexDualExample`, `alexDualExample_observableSet_eq`, `alexanderDual_top_eq_bot`, `observableSet_top_eq`, and `top_univ_mem_observableWithVertices_not_isObservable` in [`Restrictions.lean`](Papers/arxiv_2503_12578/Restrictions.lean).
- **Amended statements**: `isObservable_iff_mem_sdiff_alexanderDual` in [`Restrictions.lean`](Papers/arxiv_2503_12578/Restrictions.lean) proves the exact simplicial characterization `IsObservable K σ ↔ σ ∈ K ∧ σ ∉ K.alexanderDual ∧ σ ≠ Finset.univ`, `mem_observableWithVertices_iff_isObservable` reconciles both sets away from singletons and `Finset.univ`, and `lowerSet_isObservable_iff_mem_sdiff_alexanderDual` proves the boundary-free identity `(S ∈ F ∧ Sᶜ ∈ F) ↔ S ∈ F ∧ S ∉ F.alexanderDual` in `LowerSet (Set ι)`.

## Source & Attribution

- **Title**: *The topology of simple games*
- **Author(s)**: Ismar Volic, Leah Valentiner
- **Copyright**: Copyright © 2025 Ismar Volic, Leah Valentiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12578 (`arXiv:2503.12578v1`); arXiv physics.soc-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Verification

This directory formalizes the compiled mathematical results of Leah Valentiner and Ismar Volić, *The topology of simple games* (`main.tex`, lines 1–1592 prior to `\end{document}`, `arXiv:2503.12578v1`), entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external conjecture hypotheses.

- **Scope boundary**: Uncompiled trailing draft text after `\end{document}` (`main.tex:1593-2770`), `%`-commented subsections (on Banzhaf/Shapley–Shubik indices), and open future directions discussed informally in Section 6 are outside the compiled theorem inventory and are not formalized.
- **Discrepancies and repairs**: Eight statement discrepancies in the compiled text of `arXiv:2503.12578v1` are documented in `## Formalization Notes`, each accompanied by compiling Lean counterexamples on intended-domain objects and sharp amended theorems.
- **Shared mathematical carriers**: All definitions and theorems build on canonical upstream types: `PreAbstractSimplicialComplex` and `AbstractSimplicialComplex` (and their joins, cones, skeleta, clique complexes, edge ideals, geometric realizations, and reduced/unreduced simplicial homology and Betti numbers), `LowerSet.alexanderDual`, `Hypergraph`, and `SimpleGraph.indepComplex`.

## Module Structure and Section Mapping

All declarations live inside `namespace Papers.arxiv_2503_12578` and are re-exported by [`Papers/arxiv_2503_12578.lean`](Papers/arxiv_2503_12578/):

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [`SimpleGames.lean`](Papers/arxiv_2503_12578/SimpleGames.lean) | Section 2 | `SimpleGame`, downward monotonicity, `losingIdeal`, minimal winning / maximal losing / blocking coalitions, proper / strong / constant-sum games, dummy / vetoer / passer / dictator roles, disjoint and overlapping sums and products, dual games, homomorphisms, isomorphisms, block quotients, Rudin–Keisler ordering, weighted and symmetric games, and Section 2 examples. |
| [`SimplicialDuality.lean`](Papers/arxiv_2503_12578/SimplicialDuality.lean) | Section 3 | Maximal simplices, open stars, 1-dimensional simplicial complexes as simple graphs, cone identities (`C Δ^{n-1} = Δ^n`), Examples 3.2, 3.3 (Figures 1, 2), 3.8, 3.10, and join–Alexander duality (Proposition 3.11). |
| [`Correspondence.lean`](Papers/arxiv_2503_12578/Correspondence.lean) | Section 4 | Losing complexes `losingComplex` / `losingAbstractComplex` and `winningHypergraph`; dummy/cone, passer, and dictator dictionary (Proposition 4.1); sums/products vs. joins (Proposition 4.2); topological recovery of duality (Proposition 2.12) and dual-dummy invariance; proper/strong/constant-sum vs. Alexander dual (Proposition 4.4); game homomorphisms/isomorphisms vs. simplicial maps, realization homeomorphisms, and counterexamples. |
| [`SkeletonHomology.lean`](Papers/arxiv_2503_12578/SkeletonHomology.lean) | Section 4 (Theorem 4.5 infrastructure) | Alternating binomial sum identity, order-free unreduced Betti numbers `orderFreeBetti`, Betti spectrum of `(⊤).skeleton d`, universal upper bound `\tilde{β}_d(K; 𝔽) ≤ \binom{n - 1}{d + 1}`, and homological rigidity characterizing `(⊤).skeleton d`. |
| [`HomologySymmetric.lean`](Papers/arxiv_2503_12578/HomologySymmetric.lean) | Section 4 (Theorem 4.5, `main.tex:493`) | Homological characterization of symmetric simple games (`2 ≤ q ≤ n`) in both reduced and unreduced simplicial homology over any division ring `𝔽` (including `ℚ`), application to `V(5; 4, 3, 2)`, and five counterexamples covering the binomial coefficient, degree-0 unreduced homology, `q = 1`, and `q > n`. |
| [`Restrictions.lean`](Papers/arxiv_2503_12578/Restrictions.lean) | Section 5 | `RestrictedSimpleGame`, graph `I`-restricted games via `SimpleGraph.indepComplex`, doubly compatible games, literal and vertex-retaining observable coalitions (`IsObservable`, `observableSet`, `observableWithVertices`), exact and lower-set forms of Proposition 5.2, examples, restriction monotonicity, and the hypergraph/moderator generalization. |

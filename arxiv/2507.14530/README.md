# On the Subdirect Product of Graph Bundles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Axioms**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), `sorry`-free
- **Namespace**: `Papers.arxiv_2507_14530`

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2507.14530`, compiled body
through `\end{document}` at line 1643).

Each entry below records a statement discrepancy in the compiled text of `arXiv:2507.14530`,
cites its exact source location, gives a compiling Lean counterexample inside
`namespace Papers.arxiv_2507_14530` on genuine mathematical structures satisfying the paper's
standing assumptions, and states the sharp amended theorem proved under standard Lean axioms.

---

### 1. Bijective Weak Morphisms and Graph Isomorphisms (Section 2, line 200)

- **Source location**: `main.tex` (`arXiv:2507.14530`), Section 2,
  line 200.
- **Note**: After defining a graph morphism via $v \sim w \implies f(v) \sim f(w) \text{ or }
  f(v) = f(w)$ (Definition 2.1), line 200 states that a morphism $f$ is an
  *isomorphism of graphs* if it is simultaneously injective and surjective on vertices (adding that
  every isomorphism preserves edges). However, a bijective edge-preserving weak morphism need not
  have a weak-morphism inverse because extra edges may appear in the codomain.
- **Lean counterexample**: `WeakHom.not_exists_inv_bot_top_fin_two` in `WeakMorphisms.lean` shows
  that the identity vertex map `WeakHom (⊥ : SimpleGraph (Fin 2)) ⊤` is bijective and preserves
  edges, yet admits no `g : WeakHom (⊤ : SimpleGraph (Fin 2)) ⊥` with `g.comp f = WeakHom.id ⊥`.
- **Formalized statement**: Graph isomorphisms require preservation of both adjacency and
  non-adjacency (equivalently, a two-sided weak-morphism inverse); the formalization uses
  Mathlib's `G ≃g H` embedded into `WeakHom G H` via `WeakHom.ofIso`.

---

### 2. Induced Local Trivializations of Neighborhoods (Section 2.3, Remark 2.15, lines 431–437)

- **Source location**: `main.tex` (`arXiv:2507.14530`), Section 2.3,
  Remark 2.15, lines 435–437 (using `N(x)` as defined on line 348).
- **Note**: Line 348 defines the neighborhood $N(x)$ of a vertex $x$ as the star graph on
  $\{x\} \cup A_x$ whose edges are precisely $\{\{x, w\} \mid w \in A_x\}$. Lines 435–437 then
  claim that for every vertex $x$ of $\Gamma$ in an $F$-graph bundle $(X, p, \Gamma)$, the
  subgraph of $X$ *induced* by $p^{-1}(V_{N(x)})$ is isomorphic to $N(x) \square F$ via a
  fiber-preserving map. Whenever two neighbors $w_1, w_2 \in A_x$ are adjacent in $\Gamma$, the
  induced subgraph on $p^{-1}(V_{N(x)})$ retains horizontal edges between $p^{-1}(w_1)$ and
  $p^{-1}(w_2)$, whereas $N(x) \square F$ has no edges between $\{w_1\} \times F$ and
  $\{w_2\} \times F$.
- **Lean counterexample**: `not_neighborhood_localTrivial_trivProj_top_fin_three` in
  `BundleTriviality.lean` proves on the trivial bundle $K_3 \square K_1 \to K_3$ that the induced
  subgraph on $p^{-1}(V_{N(0)})$ is a triangle ($3$ edges) whereas $N(0) \square K_1$ has only
  $2$ edges, so no fiber-preserving graph isomorphism exists.
- **Amended statements**:
  - `IsGraphBundle.exists_starPreimage_localTrivial` (`BundleTriviality.lean`) establishes the
    unconditional fiber-preserving isomorphism $p.\mathrm{starPreimageGraph}(v) \simeq_g
    \mathrm{starNeighborhood}(\Gamma, v) \square F$ when horizontal edges between distinct
    neighbors of $v$ are omitted.
  - `IsGraphBundle.exists_neighborhood_localTrivial` (and
    `IsGraphBundle.exists_neighborhood_localTrivial_of_cliqueFree`) establishes the
    induced-subgraph isomorphism whenever $\Gamma.\mathrm{IsIndepSet}(\Gamma.\mathrm{neighborSet}\ v)$
    (in particular whenever $\Gamma$ is triangle-free).

---

### 3. Matrix Dimensions and Notation in Pullback Adjacency Formula (Section 3.1, Theorem 3.12, lines 784–797 & Example 3.14, line 880)

- **Source location**: `main.tex` (`arXiv:2507.14530`), Section 3.1,
  Theorem 3.12, Equations (3.15) (line 787) and (3.16) (line 792),
  plus Example 3.14, Equation (3.20) (line 880).
- **Note**:
  1. Equation (3.15) (line 787) writes $+ I_{\lvert V_\Gamma\rvert} \otimes F$
     rather than $+ I_{\lvert V_\Gamma\rvert} \otimes A_F$ (the adjacency matrix of the fiber $F$).
  2. Equation (3.16) (line 792) defines $B_{f, \mathrm{id}_F} = M_f^T(I_{\lvert V_\Gamma\rvert} +
     A_{\Gamma'}(\mathrm{id}_F))M_f$, writing $I_{\lvert V_\Gamma\rvert}$ in place of
     $I_{\lvert V_{\Gamma'}\rvert}$. Because $M_f$ has size $\lvert V_{\Gamma'}\rvert \times
     \lvert V_\Gamma\rvert$ and $A_{\Gamma'}(\psi)$ has size $\lvert V_{\Gamma'}\rvert \times
     \lvert V_{\Gamma'}\rvert$, the inner sum is dimensionally well-formed only with
     $I_{\lvert V_{\Gamma'}\rvert}$.
  3. Example 3.14, Equation (3.20) (line 880) writes $B_{p, A}$ for $B_{p, \alpha}$ and
     $I_6 \otimes I_2 \otimes \overline{I}_2$ for $I_6 \otimes \overline{I}_2$.
- **Lean witness**: `card_fin_six_ne_card_fin_three` in `PullbackAdjMatrix.lean` confirms
  $\lvert V_{C_6}\rvert = 6 \neq 3 = \lvert V_{C_3}\rvert$ on the covering $p : C_6 \to C_3$ used
  immediately below Theorem 3.12.
- **Amended statements**: `pullbackMaskMatrix` uses the identity matrix of size
  $\lvert V_{\Gamma'}\rvert \times \lvert V_{\Gamma'}\rvert$, and `adjMatrix_voltageProd_pullback`
  (with concrete verification `adjMatrix_voltageProd_pullback_cycleCover6To3_eq` in
  `PullbackAdjMatrix.lean`) proves the corrected Hadamard-Kronecker formula with
  $I_{\lvert V_\Gamma\rvert} \otimes A_F$.

---

### 4. Base Graph Mismatch in Section 4 Subdirect Example (Section 4, Example 4.3 & Figure 3, lines 933–1035)

- **Source location**: `main.tex` (`arXiv:2507.14530`), Section 4,
  Example 4.3 and Figure 3, lines 933–1035.
- **Note**: Line 934 considers $(M_3, q, C_3)$ (over $C_3$) and $(C_6 \square K_2, r, C_6)$
  (over $C_6$) — which have distinct base graphs $C_3 \neq C_6$, whereas Definition 4.2
  requires a common base $\Gamma$ — and claims that
  $(M_3 \boxplus (C_6 \square K_2), (q, r), C_3)$ is a $(K_2 \square K_2)$-graph bundle over $C_3$
  whose total space is depicted in Figure 3 (captioned
  $M_6 \boxplus (C_6 \square K_2)$ on line 1033). Any $(K_2 \square K_2)$-graph bundle over $C_3$
  has $3 \times 4 = 12$ vertices, whereas the graph drawn in Figure 3 has $24$
  vertices arranged in six $4$-cycles over $C_6$ with twists across squares $2 \leftrightarrow 3$
  and $5 \leftrightarrow 6$.
- **Lean counterexample**: `card_bundle_cycle3_k2_boxProd_k2_eq_twelve` in `SubdirectAdjMatrix.lean`
  proves that every $(K_2 \square K_2)$-graph bundle over $C_3$ has $12$ vertices whereas
  `subdirM3FigGraph` (encoding all $48$ edges of Figure 3) has $24$ vertices
  ($12 \neq 24$).
- **Amended statements**: Replacing $(M_3, q, C_3)$ by the $2$-twisted bundle
  `moebiusLadder62` ($\simeq p^* M_3$) over $C_6$ from Example 2.18,
  `bundleIsoSubdirectMoebiusLadder62SubdirM3Fig` (`SubdirectAdjMatrix.lean`) establishes an
  explicit bundle isomorphism over $C_6$ between
  `moebiusLadder62 ⊞ (cycleGraph 6 □ completeGraph (Fin 2))` and
  `(subdirM3FigGraph, subdirM3FigProj)` (giving a trivial $(K_2 \square K_2)$-bundle over $C_6$ via
  `isGraphBundle_subdirM3FigGraph` and `isTrivialBundle_subdirM3FigGraph`), while the $12$-vertex
  bundle $(C_3 \square K_2) \boxplus M_3$ over $C_3$ is formalized in `CayleySubdirectExamples.lean`
  (`bundleIsoSubdirectExemLastFinalFig`).

---

### 5. Network $K$-Theory of Trees for Trivial or Empty Fibers (Section 4.2, Example 4.11, lines 1220–1222)

- **Source location**: `main.tex` (`arXiv:2507.14530`), Section 4.2,
  Example 4.11 at lines 1220–1222 (immediately following Definition 4.10 and Equation (4.25)
  on line 1197).
- **Note**: Example 4.11 claims that for every tree $T$ and *every* graph $F$,
  $K_0(T, F) = \mathbb{Z}$ via $[F^n\text{-bundle}] \mapsto n$. When $\lvert V_F\rvert \le 1$ —
  in particular for the single-vertex graph $F = (\{1\}, \emptyset)$ explicitly appearing in
  Equation (4.25) (line 1197) or for the empty graph $(\emptyset, \emptyset)$ — all bundles
  over $T$ are equivalent to $(T, \mathrm{id}, T)$, collapsing $\mathrm{BundleMonoid}(T, F)$ and
  $K_0(T, F)$ to singletons rather than $\mathbb{N}$ and $\mathbb{Z}$.
- **Lean counterexamples** (`TreeNetworkKTheory.lean`):
  - `not_nonempty_networkK0_tree_unit_addEquiv_int` shows
    `¬ Nonempty (NetworkK0 T (completeGraph (Fin 1)) ≃+ ℤ)` for every tree $T$ (with concrete
    2-vertex and 1-vertex trees `not_nonempty_networkK0_cycleGraph_two_unit_addEquiv_int` and
    `not_nonempty_networkK0_completeGraph_one_unit_addEquiv_int`).
  - `not_nonempty_networkK0_tree_empty_addEquiv_int` and
    `not_nonempty_networkK0_cycleGraph_two_empty_addEquiv_int` show the same collapse for
    $F = (\emptyset, \emptyset)$.
- **Amended statements**: `bundleMonoidTreeAddEquiv` (`BundleMonoid T F ≃+ ℕ`) and
  `networkK0TreeAddEquiv` (`NetworkK0 T F ≃+ ℤ`) in `TreeNetworkKTheory.lean` establish the
  isomorphisms under the sharp additional hypothesis `[Finite V_F]` and `2 ≤ Nat.card V_F` (where
  fiber cardinality $\lvert V_F\rvert^n$ separates distinct powers $n \in \mathbb{N}$).

---

### 6. Existence of Symmetric Transversal Sections (Section 5.2, lines 1345–1348)

- **Source location**: `main.tex` (`arXiv:2507.14530`), Section 5.2,
  lines 1345–1348 (following Definition 5.5).
- **Note**: Line 1345 asserts that for every surjective group homomorphism $\varphi : A \to B$
  and every symmetric generating set $S_1$ of $B$, it is always possible to construct a symmetric
  $S_1$-transversal section $\widetilde{S}_1$ of $\varphi$ (and line 1348 prints
  $\widetilde{s}_j^{-1} = \widetilde{s}_i^{-1}$ for $\widetilde{s}_j = \widetilde{s}_i^{-1}$).
  However, a symmetric set $\widetilde{S}_1 \subseteq A$ mapping bijectively onto $S_1$ exists if
  and only if every involution $s \in S_1$ ($s^{-1} = s$) lifts to an involution $a \in A$
  ($\varphi(a) = s$ and $a^{-1} = a$). When an involution in $S_1$ has only lifts of order $\ge 3$,
  no symmetric bijection lift exists.
- **Lean counterexample**: `not_exists_isTransversalSection_zmod4_to_zmod2` in
  `GroupGeneratingSets.lean` proves that for the surjective homomorphism
  `zmod4ToZMod2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)` and the symmetric generating
  set $S_1 = \{1\}$ of $\mathbb{Z}/2\mathbb{Z}$, no symmetric $S_1$-transversal section exists in
  $\mathbb{Z}/4\mathbb{Z}$ (the two lifts $1, 3 \in \mathbb{Z}/4\mathbb{Z}$ have order $4$).
- **Formalized statement**: `exists_isTransversalSection_iff` in `GroupGeneratingSets.lean` proves the
  exact necessary and sufficient condition: `(∃ S₁_tilde, IsTransversalSection φ S₁ S₁_tilde) ↔
  ∀ s ∈ S₁, s⁻¹ = s → ∃ a: A, φ a = s ∧ a⁻¹ = a`.

---

### 7. Generating Sets and Group Factor in Section 5 Examples (Section 5.2, Examples 5.7, 5.8, and 5.10, lines 1394–1403 & 1490–1495)

- **Source location**: `main.tex` (`arXiv:2507.14530`), Section 5.2:
  Examples 5.7 (lines 1394–1396), 5.8 (lines 1401–1403), and 5.10
  (lines 1490–1495).
- **Discrepancies**:
  1. Examples 5.7, 5.8, and 5.10 list $S_1 = \{1\} \subseteq
     \mathbb{Z}(3)$ and single-element lifts $\{(0, 1)\}$, $\{1\}$, $\{(0, 1, 1)\}$, omitting their
     inverses ($2 \in \mathbb{Z}(3)$, $(0, 2) \in \mathbb{Z}(2) \times \mathbb{Z}(3)$,
     $5 \in \mathbb{Z}(6)$, and $(0, 2, 5)$) required for symmetry of undirected Cayley graphs.
  2. Example 5.8 (line 1402) prints $S_{\phi_2} = \{0, 1, 3\} \subseteq \mathbb{Z}(6)$,
     which contains the identity $0$ and omits $5 = -1$, and prints $\phi_1$ in place of $\phi_2$ in
     the bundle triple.
  3. Example 5.10 (lines 1491–1492) writes $\mathcal{Z} = (\mathbb{Z}(3) \times
     \mathbb{Z}(3)) \times_{\mathbb{Z}(3)} \mathbb{Z}(6)$ instead of
     $(\mathbb{Z}(2) \times \mathbb{Z}(3)) \times_{\mathbb{Z}(3)} \mathbb{Z}(6)$ from Example 5.7;
     the former fibered product has $18$ vertices rather than the $12$ vertices of
     $(K_2 \square C_3) \boxplus M_3$.
- **Lean counterexamples** (`CayleySubdirectExamples.lean`):
  - `not_isSymmGenSet_singleton_ofAdd_one_zmod3` ($S_1 = \{1\}$ in $\mathbb{Z}(3)$ is not
    symmetric).
  - `not_isSymmGenSet_zero_one_three_zmod6` ($\{0, 1, 3\}$ in $\mathbb{Z}(6)$ violates
    $1_G \notin S$ and symmetry).
  - `card_fiberedProduct_zmod3_prod_zmod3_ne_twelve` (order $18$ vs order $12$).
- **Amended statements** (`CayleySubdirectExamples.lean`): Symmetrizing $S_1 = \{1, 2\}$ and the
  lifts $\{(0, 1), (0, 2)\}$, $\{1, 5\}$ (so $S_{\phi_2} = \{1, 3, 5\}$), and
  $\{(0, 1, 1), (0, 2, 5)\}$ on
  $(\mathbb{Z}(2) \times \mathbb{Z}(3)) \times_{\mathbb{Z}(3)} \mathbb{Z}(6)$ yields the exact
  bundle isomorphisms `exemUnoBundleIso` (to $C_3 \square K_2$), `exemDueBundleIso` (to $M_3$), and
  `exemLastBundleIso` / `exemLastFinalFigBundleIso` (to $(C_3 \square K_2) \boxplus M_3$ and
  Figure 5).

## Source & Attribution

- **Title**: *On the subdirect product of graph bundles*
- **Author(s)**: Yanga Bavuma, Francesco G. Russo, Stefano Spessato
- **Copyright**: Copyright © 2025 Yanga Bavuma, Francesco G. Russo, Stefano Spessato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14530 (`arXiv:2507.14530v1`); DOI: https://doi.org/10.1007/s10986-026-09716-3; Lithuanian Mathematical Journal, 2026 [with some revisions]
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every formalizable definition, proposition, lemma, theorem, corollary,
mathematical figure, and concrete example in Sections 2–5 of
`main.tex` under
standard Lean axioms. The narrative introduction (Section 1) and the research open problems
(Sections 2.2, 4.2, and 5) are informal prose and open prompts outside the formalized scope.

Where the paper leaves standard finiteness, fiber-nonemptiness, or index-range hypotheses tacit,
the Lean statements make them explicit (for example `[Nonempty V_F]` in bundle surjectivity and
`[Fintype (F ≃g F)]` in finite automorphism-group matrix sums), and several theorems generalize
naturally beyond finite graphs and finite groups while connecting to canonical `PaperLib`
carriers (`SimpleGraph.IsStrongCovering`, `QuotientGroup.goursatSubgroup`,
`MonoidHom.IsSubdirectEmbedding`, and `Group.IsSymmetricGeneratingSet`). Verified statement
discrepancies in `arXiv:2507.14530` are documented with compiling Lean counterexamples and sharp
amended statements in `## Formalization Notes`.

## Module Map

| Module | Source sections | Main formalized content |
|:--- |:--- |:--- |
| [`WeakMorphisms.lean`](Papers/arxiv_2507_14530/WeakMorphisms.lean) | Section 2.1 (lines 178–340) | `WeakHom`, `WeakHom.PreservesEdges`, `WeakHom.ofIso`, fibers/images, Cartesian & strong product spectra (`K₂ □ K₃`, `K₂ ⊠ K₃`), and line 200 bijective weak-morphism counterexample |
| [`Coverings.lean`](Papers/arxiv_2507_14530/Coverings.lean) | Section 2.2 (lines 341–395) | `starNeighborhood`, covering projections (`IsCovering`, `isCovering_iff_isStrongCovering`, `IsKFoldCovering`), voltage adjacency decomposition Equation (2.21), `cycleCover6To3` (`C₆ → C₃`), and `cycleGraphThreeIsoCompleteGraphFinThree` (`C₃ ≃g K₃`) |
| [`GraphBundles.lean`](Papers/arxiv_2507_14530/GraphBundles.lean) | Section 2.3 (lines 401–452) | `baseLiftGraph`, `IsGraphBundle`, `GraphBundle`, `BundleIso`, `BundleEquiv`, `IsBundleIsomorphic`, `isGraphBundle_of_isBundleIsomorphic`, `trivProj`, and `IsTrivialBundle` |
| [`BundleTriviality.lean`](Papers/arxiv_2507_14530/BundleTriviality.lean) | Section 2.3 (lines 425–532) | Local trivialization characterizations (`isGraphBundle_iff_localTrivial`, `WeakHom.starPreimageGraph`, `IsGraphBundle.exists_starPreimage_localTrivial`, `IsGraphBundle.exists_neighborhood_localTrivial`), `isTrivialBundle_of_isTree`, `moebiusLadder3`, `moebiusLadder62`, and `exists_not_bundleEquiv_of_isBundleIsomorphic` |
| [`VoltageBundles.lean`](Papers/arxiv_2507_14530/VoltageBundles.lean) | Section 2.3 (lines 535–560) | `VoltageFn`, `voltageProd`, `voltageProj`, `isGraphBundle_voltageProd`, `voltageFnOfBundle`, `bundleIsoVoltageProd`, `exists_voltageFn_bundleEquiv`, `voltageBundleAdjMatrix`, `adjMatrix_voltageProd` (Lemma 2.21), and `adjMatrix_moebiusLadder3Voltage_eq` |
| [`PullbackBundles.lean`](Papers/arxiv_2507_14530/PullbackBundles.lean) | Section 3 (lines 578–745, excl. Remark 3.4 & Section 3.1) | `pullbackGraph`, `pullbackProj`, `isGraphBundle_pullback`, `BundleEquiv.pullback`, `IsTrivialBundle.pullback`, `pullback_comp_bundleEquiv`, `pullback_id_bundleEquiv`, `isTrivialBundle_pullback_of_isTree_image`, `pullbackLift`, `comp_pullbackLift` (Theorem 3.10), and pullback trivialization of `moebiusLadder3` along `C₆ → C₃` |
| [`PullbackAdjMatrix.lean`](Papers/arxiv_2507_14530/PullbackAdjMatrix.lean) | Section 3 (lines 628–642, 667–677, 749–883) | `VoltageFn.pullback`, `pullbackVoltageBundleIso`, `WeakHom.fiberIncMatrix` (`M_f`), `pullbackMaskMatrix`, `adjMatrix_hadamard_pullbackMaskMatrix`, `adjMatrix_voltageProd_pullback` (Theorem 3.12), and explicit `ℤ`-matrix witnesses on `C₆ → C₃` |
| [`SubdirectBundles.lean`](Papers/arxiv_2507_14530/SubdirectBundles.lean) | Section 4 (lines 888–929, 1040–1116) | `subdirectGraph`, `subdirectProj`, `isGraphBundle_subdirectGraph` (Theorem 4.1), `BundleEquiv.subdirectProd` (Lemma 4.4), `pullback_subdirect_bundleEquiv` (Theorem 4.5), `subdirectUniversal` (Proposition 4.6) + line 1108 sharpness counterexample, and `IsSection`/`IsGlobalSection` |
| [`SubdirectAdjMatrix.lean`](Papers/arxiv_2507_14530/SubdirectAdjMatrix.lean) | Section 4 & 4.1 (lines 933–1035, 1120–1151) | `VoltageFn.prod`, `adjMatrix_subdirect_voltageProd` & `IsGraphBundle.exists_adjMatrix_subdirect` (Theorem 4.8), `ℤ`-matrix witness, and Example 4.3 / Figure 3 (`subdirM3FigGraph`, `bundleIsoSubdirectMoebiusLadder62SubdirM3Fig`, `card_bundle_cycle3_k2_boxProd_k2_eq_twelve`) |
| [`NetworkKTheory.lean`](Papers/arxiv_2507_14530/NetworkKTheory.lean) | Section 4.2 (lines 1152–1238) | Subdirect monoidal laws (`subdirectCommBundleIso`, `subdirectAssocBundleIso`, `subdirectIdRightBundleIso`, `subdirectIdLeftBundleIso`, Theorem 4.9), `PowerBundle`, `BundleMonoid`, `NetworkK0` (Definition 4.10), and contravariant functoriality `networkK0Map` (Corollary 4.12) |
| [`TreeNetworkKTheory.lean`](Papers/arxiv_2507_14530/TreeNetworkKTheory.lean) | Section 4.2 (lines 1220–1238) | Tree classification `bundleMonoidTreeAddEquiv` & `networkK0TreeAddEquiv` (`2 ≤ Nat.card V_F`), subsingleton fiber collapse counterexamples, and Möbius pullback trivialization in `NetworkK0` |
| [`GroupSubdirect.lean`](Papers/arxiv_2507_14530/GroupSubdirect.lean) | Section 5.1 (lines 1285–1326) | `fiberedProduct`, bridges to `QuotientGroup.goursatSubgroup` and `MonoidHom.IsSubdirectEmbedding`, `kerFiberedProductFstMulEquiv`, `kerFiberedProductSndMulEquiv`, `quotientFiberedProductKerProdMulEquiv` (Proposition 5.2), and non-abelian `S₃ ×_{ℤˣ} ℤ/4ℤ` witness |
| [`GroupGeneratingSets.lean`](Papers/arxiv_2507_14530/GroupGeneratingSets.lean) | Section 5.2 (lines 1327–1351) | `IsSymmGenSet`, `IsTransversalSection`, `IsAdmissibleGenSet`, `inducedGenSet`, bridges to `Group.IsSymmetricGeneratingSet`, `exists_isTransversalSection_iff`, `ℤ/4ℤ → ℤ/2ℤ` counterexample, and non-abelian `S₃ →* ℤˣ` witness |
| [`CayleyBundles.lean`](Papers/arxiv_2507_14530/CayleyBundles.lean) | Section 5 & 5.2 (lines 1246–1284, 1352–1390, 1406–1435) | Cayley graph API & `ZMod 4` examples (Figure 4), `isGraphBundle_mulCayley_inducedGenSet` (Theorem 5.6), `mulCayley_fiberedProduct_eq_subdirectGraph` & `cayleyFiberedProductBundleIso` & `isGraphBundle_mulCayley_fiberedProduct` (Theorem 5.9), and non-abelian `S₃ ×_{ℤˣ} S₃` witness |
| [`CayleySubdirectExamples.lean`](Papers/arxiv_2507_14530/CayleySubdirectExamples.lean) | Section 5.2 (lines 1391–1404, 1437–1496) | Concrete Cayley bundles `(C₃ □ K₂)`, `M₃`, `(C₃ □ K₂) ⊞ M₃` (Examples 5.7, 5.8, and 5.10), Figure 5 (`finalFigGraph`, `exemLastFinalFigBundleIso`), and Section 5.2 formalization notes witnesses |

## Umbrella Import

Import the entire formalization via:

```lean
import Papers.arxiv_2507_14530
```

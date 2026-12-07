# On Cellular Automata (`arXiv:2502.19372`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tawfiq Hamed and Mohammad Saleh,
*On Cellular Automata*
(`arXiv:2502.19372v1`; source file `main.tex`, dated `2025-02-26` in
`SOURCE_LICENSE.txt`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled text of Tawfiq Hamed
and Mohammad Saleh, *On Cellular Automata* (`arXiv:2502.19372v1`, staged file
`main.tex`, dated `2025-02-26` in `SOURCE_LICENSE.txt`, up to
`\end{document}` at line 511), together with compiling Lean 4 counterexamples on genuine carriers
satisfying all standing assumptions of the paper and amended statements in
[`LinearAndCovering.lean`](Papers/arxiv_2502_19372/LinearAndCovering.lean).

Throughout the source paper, the standing assumptions are that the alphabet $A$ is finite with
$|A| > 1$ (`main.tex`, line 159), the universe groups $G, H$ are countable (`main.tex`, line 163),
and graphs are finite, connected, loop-free, and without multiple edges (`main.tex`, line 121). All
counterexamples below satisfy every standing assumption of the paper.

### 1. Unqualified Uniform Continuity of Coordinate Evaluation (Section 7, Lemma 22)

- **Source location and statement (`main.tex`, lines 368–381)**:
  Lemma 22 states that for *any* map $\tau : A^G \to A^H$, the map
  $f_\tau : A^G \to A$ defined by $f_\tau(x) = \tau(x)(1)$ is uniformly continuous. In the proof
  (line 374), the authors assume a finite memory set $\Omega \subset G$ for $\tau$ even though no
  cellular automaton or continuity hypothesis appears in the lemma statement.
- **Note**:
  An arbitrary map $\tau : A^G \to A^H$ between prodiscrete spaces need not depend on only finitely
  many coordinates of $x \in A^G$, and therefore $f_\tau$ need not be uniformly continuous (or even
  continuous).
- **Compiling counterexample**:
  [`counterexample_eval_one_not_uniformContinuous`](Papers/arxiv_2502_19372/LinearAndCovering.lean) (building on
  [`Dynamics.exists_not_uniformContinuous_eval_one_witness`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/CellularAutomaton/Generalized.lean))
  takes the countable group $G = H = \mathrm{Multiplicative}(\mathbb{Z})$ and any nontrivial
  discrete uniform alphabet $A$ (for instance $A = \mathrm{Fin}\,2$ with $|A| = 2 > 1$, taking
  distinct $a \ne b$ in $A$), and defines $\tau(x)(h) = a$ if $x(g) = a$ for all $g \in G$, and
  $b$ otherwise. For every finite subset $S \subseteq G$, choosing $g_0 \in G \setminus S$ and
  changing coordinate $g_0$ of the constant configuration $a$ from $a$ to $b$ leaves the
  restriction to $S$ unchanged while changing $f_\tau(x)$ from $a$ to $b$.
- **Amended formalization**:
  - [`eval_one_uniformContinuous_of_isPhiCellularAutomaton`](Papers/arxiv_2502_19372/LinearAndCovering.lean) proves that
    $f_\tau(x) = \tau(x)(1_H)$ is uniformly continuous whenever $\tau$ is a $\phi$-cellular
    automaton (or uniformly continuous).
  - [`eval_one_continuousAt_of_continuousAt`](Papers/arxiv_2502_19372/LinearAndCovering.lean) proves that $f_\tau$ is
    continuous at $x_0$ whenever $\tau$ is continuous at $x_0$, which suffices for the implication
    `(d) => (a)` in Theorem 23 ([`linear_curtis_hedlund`](Papers/arxiv_2502_19372/LinearAndCovering.lean)).

### 2. Unqualified Quotient Covering Map for Circulant Graphs (Section 8, Lemma 24)

- **Source location and statement (`main.tex`, lines 416–430)**:
  Lemma 24 states that for any cyclic group $G$ and normal subgroup
  $N \trianglelefteq G$, the quotient map $\psi : G \to G/N$ is a graph homomorphism and a covering
  map from $\mathrm{C}_G$ to $\mathrm{C}_{G/N}$, without specifying the connection sets $S \subseteq G$
  and $\overline{S} \subseteq G/N$ or requiring disjointness between $S$ and $N$.
- **Note**:
  1. If the connection set $S \subseteq G$ meets $N$ ($S \cap N \neq \emptyset$), then for any
     $s \in S \cap N$ we have $s \neq 1_G$ (since $1_G \notin S$), so $(1_G, s)$ is an edge in
     $\mathrm{C}_G$, while $\psi(1_G) = 1_{G/N} = \psi(s)$. Because simple graphs are loop-free
     (`main.tex`, line 121), $\psi$ cannot be a graph homomorphism into *any* simple graph on $G/N$.
  2. Furthermore, under Definition 6 (surjective graph homomorphism), disjointness
     $S \cap N = \emptyset$ with projected connection set $\overline{S} = \psi(S)$ suffices for
     $\psi : \mathrm{C}_G \to \mathrm{C}_{G/N}$ to be a covering map, whereas Angluin–Gardiner
     local bijectivity on neighbor sets (Definition 8) additionally requires that
     distinct elements of $S$ lie in distinct $N$-cosets ($s_1^{-1} s_2 \in N \implies s_1 = s_2$
     for all $s_1, s_2 \in S$).
- **Compiling counterexample**:
  [`counterexample_quotient_circulant_not_graphHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean) takes the finite cyclic
  group $G = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ of order $4$, the symmetric loop-free
  generating set $S = \{1, 2, 3\}$ (giving $\mathrm{C}_G \cong K_4$, which is finite, connected,
  and loop-free), and the normal subgroup $N = \langle 2 \rangle = \{0, 2\} \trianglelefteq G$.
  The vertices $1_G$ and $2$ are adjacent in $\mathrm{C}_G$ yet share the same image in $G/N$, so no
  simple graph $\Gamma'$ on $G/N$ admits a graph homomorphism extending `QuotientGroup.mk' N`.
- **Amended formalization**:
  - [`quotientCirculantHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean) and
    [`isCoveringMap_quotientCirculantHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean) prove that when
    `Disjoint S (N : Set G)`, the quotient map `QuotientGroup.mk' N` induces a surjective graph
    homomorphism (a covering map in the sense of Definition 6) from
    `circulantGraph S` to `circulantGraph ((QuotientGroup.mk' N) '' S)` (with
    [`inv_quotientImage_eq_self`](Papers/arxiv_2502_19372/LinearAndCovering.lean) and
    [`one_notMem_quotientImage`](Papers/arxiv_2502_19372/LinearAndCovering.lean) verifying symmetry and loop-freeness of
    the projected connection set).
  - [`isGraphCovering_quotientCirculantHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean) proves that under the
    additional coset-separation condition $\forall s_1, s_2 \in S,\; s_1^{-1} s_2 \in N \implies
    s_1 = s_2$, `quotientCirculantHom` is an Angluin–Gardiner graph covering (Definition 8).

### 3. Graph Covering Maps Between Circulant Graphs Need Not Be Group Homomorphisms (Section 8, Theorem 26)

- **Source location and statement (`main.tex`, lines 440–446)**:
  Theorem 26 in Section 8 states that if $\mathrm{C}_H$ covers $\mathrm{C}_G$ via a covering map
  $\phi$, then there exists an injective $\phi$-cellular automaton. In the proof (line 444), the
  authors write *"As we know from Lemma 24 the $\phi$ is a group
  homomorphism, then we can consider $\phi^* = x \circ \phi$"*.
- **Note**:
  Lemma 24 only concerns the quotient group homomorphism $G \to G/N$; it does not
  imply that an arbitrary graph covering map $\phi : \mathrm{C}_H \to \mathrm{C}_G$ between
  circulant graphs is a group homomorphism $H \to G$ (which is required by Definition 12
  for $\phi$-cellular automata to be defined).
- **Compiling counterexamples**:
  1. [`counterexample_coveringMap_shift_not_monoidHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean) takes
     $G = H = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ with $S = \{1, 3\}$
     ($\mathrm{C}_G = C_4$, finite, connected, symmetric, and loop-free) and the vertex shift
     $\psi(h) = h \cdot 1$. Then $\psi$ is a graph isomorphism, a $1$-fold covering map (Definition
     6), and an Angluin–Gardiner graph covering (Definition 8), yet
     $\psi(1_G) \neq 1_G$, so $\psi$ is not a group homomorphism.
  2. [`counterexample_identityPreserving_angluinCovering_not_monoidHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean)
     shows that even requiring $\psi(1_H) = 1_G$ and a strict $2$-fold Angluin–Gardiner covering is
     not enough: taking $H = \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$ with
     $S_H = \{1, 3, 7, 9\}$ ($\mathrm{C}_H \cong K_{5,5} - 5K_2$),
     $G = \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ with $S_G = \{1, 2, 3, 4\}$
     ($\mathrm{C}_G = K_5$), and $\psi(h) = \sigma(h \bmod 5)$ where $\sigma = (2\;4)$ on
     $\mathbb{Z}/5\mathbb{Z}$, the map $\psi$ satisfies $\psi(1_H) = 1_G$, is a $2$-fold covering
     map, and induces bijections on all neighbor sets (`IsGraphCovering ψ`), yet
     $\psi(1 \cdot 1) = \psi(2) = 4 \neq 2 = \psi(1)\psi(1)$ in $\mathbb{Z}/5\mathbb{Z}$, so $\psi$
     is not a group homomorphism.
- **Amended formalization**:
  - [`exists_injective_phiCA_of_monoidHom_covering`](Papers/arxiv_2502_19372/LinearAndCovering.lean) proves that if
    $\varphi : H \to^\star G$ is a group homomorphism that induces a graph covering map
    $\psi : \mathrm{C}_H \to \mathrm{C}_G$, then for any alphabet $A$ with $|A| > 1$, the pullback
    $\varphi^\star$ is an injective $\varphi$-cellular automaton.
  - [`exists_injective_quotient_phiCA`](Papers/arxiv_2502_19372/LinearAndCovering.lean) instantiates this theorem on the
    quotient covering map `quotientCirculantHom` of amended Lemma 24.

### 4. Pullback Identity in the Proof of the Section 5 Decomposition Theorem (Section 5, Theorem 18, proof at line 284)

- **Source location and statement (`main.tex`, lines 272–285)**:
  Theorem 18 in Section 5 states that any $\phi$-cellular automaton $\tau : A^G \to A^H$
  ($\phi \in \mathrm{Hom}(H, G)$) factors as a composition of two generalized cellular automata. In
  the proof (lines 282–285), after factoring $\phi = \psi_2 \circ \psi_1$ through $H/\ker(\phi)$,
  the text defines the pullbacks $\psi_1^\star$ and $\psi_2^\star$ and writes at line 284:
  *"Since $\phi = \psi_2 \circ \psi_1$, we can conclude by Lemma 16
  $(\psi_2 \circ \psi_1)^* = \tau$."*
- **Note**:
  The composition $\psi_1^\star \circ \psi_2^\star = (\psi_2 \circ \psi_1)^\star = \phi^\star$ is
  always the pullback of $\phi$ (with memory set $\{1_G\}$), which does not equal an arbitrary
  $\phi$-cellular automaton $\tau$. Rather, $\tau$ factors as $\tau = \psi_1^\star \circ \tau_2$,
  where $\psi_1^\star : A^{H/\ker\phi} \to A^H$ is the pullback $\psi_1$-cellular automaton and
  $\tau_2 : A^G \to A^{H/\ker\phi}$ is the $\psi_2$-cellular automaton sharing the memory set and
  local defining map of $\tau$.
- **Compiling counterexample**:
  [`counterexample_section5_proof_step_pullback_ne`](Papers/arxiv_2502_19372/LinearAndCovering.lean) takes
  $G = \mathrm{Multiplicative}(\mathbb{Z})$, $A = \mathrm{Fin}\,2$, $\varphi = \mathrm{id}_G$, and
  the right-neighbor shift cellular automaton $\tau(x)(g) = x(g \cdot 1)$, proving that $\tau$ is a
  $\varphi$-cellular automaton while $(\psi_2 \circ \psi_1)^\star = \varphi^\star \ne \tau$.
- **Amended formalization**:
  The theorem statement itself is true and is proved faithfully in
  [`phiCellularAutomaton_factorization`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean) via
  [`Dynamics.IsPhiCellularAutomaton.exists_quotient_factorization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/CellularAutomaton/Generalized.lean).

## Source & Attribution

- **Title**: *On Cellular Automata*
- **Author(s)**: Tawfiq Hamed, Mohammad Saleh
- **Copyright**: Copyright © 2025 Tawfiq Hamed, Mohammad Saleh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19372 (`arXiv:2502.19372v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2502.19372v1` (`main.tex`, dated
  `2025-02-26` in `SOURCE_LICENSE.txt`).
- **Compiled TeX coverage**: Formalizes all compiled definitions, propositions, lemmas,
  corollaries, and theorems in Sections 2–8 up to `\end{document}` (line 511). Four
  mathematical discrepancies in the compiled source (unqualified coordinate evaluation continuity
  in Section 7, unqualified quotient circulant coverings and covering-induced $\phi$-cellular
  automata in Section 8, and a pullback identity in the proof of the Section 5 decomposition
  theorem) are documented with compiling counterexamples and amended statements in
  `## Formalization Notes`.
- **Finite-fiber covering guard**: In accordance with the standing finite-graph assumption
  (`main.tex`, line 121), [`IsNFoldCoveringMap`](Papers/arxiv_2502_19372/Preliminaries.lean)
  explicitly requires each fiber `{x : V₁ // ψ x = y}` to be finite (`0 < n` whenever the target
  is nonempty, proved in [`isNFoldCoveringMap_pos`](Papers/arxiv_2502_19372/Preliminaries.lean)),
  and [`isNFoldCoveringMap_quotientCirculantHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean)
  carries `[Finite N]`.

## Module Overview and Source Correspondence

Package modules under [`Papers/arxiv_2502_19372/`](Papers/arxiv_2502_19372/):

| Source section & item | Content | Formal declarations & modules |
|:--- |:--- |:--- |
| Section 2 (Definition 1) | Group actions and permutation representations | [`actionPermHom`](Papers/arxiv_2502_19372/Preliminaries.lean), [`mulActionOfPermHom`](Papers/arxiv_2502_19372/Preliminaries.lean) |
| Section 2 (Cayley graphs, Definition 4) | Undirected Cayley graphs and circulant graphs | [`cayleyGraph`](Papers/arxiv_2502_19372/Preliminaries.lean), [`cayleyGraph_adj_iff_of_inv`](Papers/arxiv_2502_19372/Preliminaries.lean), [`connected_cayleyGraph_of_closure_eq_top`](Papers/arxiv_2502_19372/Preliminaries.lean), [`circulantGraph`](Papers/arxiv_2502_19372/Preliminaries.lean), [`circulantGraphIsoMathlibCirculant`](Papers/arxiv_2502_19372/Preliminaries.lean) |
| Section 2 (Proposition 2) | Quotient of a cyclic group is cyclic | [`cyclic_quotient`](Papers/arxiv_2502_19372/Preliminaries.lean) |
| Section 2 (Theorem 3) | Classification of cyclic groups via $\mathbb{Z}_n$ | [`cyclicMulEquivZMod`](Papers/arxiv_2502_19372/Preliminaries.lean), [`exists_mulEquiv_zmod_of_isCyclic`](Papers/arxiv_2502_19372/Preliminaries.lean) |
| Section 2 (Definitions 5–6) | Graph homomorphisms, isomorphisms, covering maps, and $n$-fold coverings | [`IsGraphIso`](Papers/arxiv_2502_19372/Preliminaries.lean), [`IsCoveringMap`](Papers/arxiv_2502_19372/Preliminaries.lean), [`IsNFoldCoveringMap`](Papers/arxiv_2502_19372/Preliminaries.lean), [`isNFoldCoveringMap_iff_finset_card`](Papers/arxiv_2502_19372/Preliminaries.lean), [`isNFoldCoveringMap_pos`](Papers/arxiv_2502_19372/Preliminaries.lean) |
| Section 2 (Proposition 7) | Uniformly continuous maps are continuous | [`continuous_of_uniformContinuous`](Papers/arxiv_2502_19372/Preliminaries.lean) |
| Section 2 (Definition 8) | Angluin–Gardiner local-bijection graph coverings | [`neighborMap`](Papers/arxiv_2502_19372/Preliminaries.lean), [`IsGraphCovering`](Papers/arxiv_2502_19372/Preliminaries.lean), [`graphIsoOfBijectiveCovering`](Papers/arxiv_2502_19372/Preliminaries.lean) |
| Section 3 (Definition 9, Propositions 10–11) | Classical cellular automata, continuous $G$-shift, and prodiscrete configuration spaces | [`IsCellularAutomaton`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`isCellularAutomaton_iff_isPhiCellularAutomaton_id`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`continuous_leftShift`](Papers/arxiv_2502_19372/Preliminaries.lean), [`t2Space_config`](Papers/arxiv_2502_19372/Preliminaries.lean), [`totallyDisconnectedSpace_config`](Papers/arxiv_2502_19372/Preliminaries.lean), [`compactSpace_config`](Papers/arxiv_2502_19372/Preliminaries.lean) |
| Section 4 (Definition 12, Lemmas 13–15) | $\phi$-cellular automata, $\phi$-equivariance, continuity, and cylinder constancy | [`HasPhiMemorySet`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/CellularAutomaton/Generalized.lean), [`IsPhiCellularAutomaton`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/CellularAutomaton/Generalized.lean), [`phiCellularAutomaton_equivariant`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`phiCellularAutomaton_continuous`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`phiCellularAutomaton_memorySet_iff_const_on_cylinder`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean) |
| Section 4 (Equation (1), Lemma 16) | Pullback $\phi^\star$, faithfulness, composition, and duality | [`phiPullback`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/CellularAutomaton/Generalized.lean), [`pullbackCA_isPhiCellularAutomaton`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`pullbackCA_eq_iff`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`pullbackCA_comp`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`injective_pullbackCA_iff_surjective`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`surjective_pullbackCA_iff_injective`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean) |
| Section 5 (Proposition 17, Theorem 18) | Quotient factorization of homomorphisms and $\phi$-cellular automata | [`hom_quotient_factorization`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`phiCellularAutomaton_factorization`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`counterexample_section5_proof_step_pullback_ne`](Papers/arxiv_2502_19372/LinearAndCovering.lean) |
| Section 6 (Theorem 19) | Uniform Curtis–Hedlund Theorem for $\phi$-cellular automata | [`uniform_curtis_hedlund`](Papers/arxiv_2502_19372/PhiCellularAutomata.lean), [`isPhiCellularAutomaton_iff_uniformContinuous_and_isPhiEquivariant`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/CellularAutomaton/Generalized.lean) |
| Section 7 (Definition 20, Proposition 21) | Linear $\phi$-cellular automata and linearity of local defining maps | [`IsLinearPhiCellularAutomaton`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/CellularAutomaton/Generalized.lean), [`linear_phiCellularAutomaton_iff_linear_localMap`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`hasPhiMemorySet_isLinearMap_iff_exists`](Papers/arxiv_2502_19372/LinearAndCovering.lean) |
| Section 7 (Lemma 22, Theorem 23) | Amended identity-coordinate regularity and 4-way Linear Curtis–Hedlund Theorem | [`eval_one_uniformContinuous_of_isPhiCellularAutomaton`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`eval_one_continuousAt_of_continuousAt`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`linear_curtis_hedlund`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`counterexample_eval_one_not_uniformContinuous`](Papers/arxiv_2502_19372/LinearAndCovering.lean) |
| Section 8 (Lemma 24, Corollary 25, Theorem 26) | Repaired quotient circulant coverings, $|N|$-fold covering corollary, and injective $\phi$-cellular automata | [`quotientCirculantHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`isCoveringMap_quotientCirculantHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`isGraphCovering_quotientCirculantHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`isNFoldCoveringMap_quotientCirculantHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`isNFoldCoveringMap_fintype_quotientCirculantHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`exists_injective_phiCA_of_monoidHom_covering`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`exists_injective_quotient_phiCA`](Papers/arxiv_2502_19372/LinearAndCovering.lean) |
| Sections 7–8 (Formalization notes & Witnesses) | Disproofs on genuine carriers and finite cyclic / finite alphabet witnesses | [`counterexample_quotient_circulant_not_graphHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`counterexample_coveringMap_shift_not_monoidHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`counterexample_identityPreserving_angluinCovering_not_monoidHom`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`witness_quotient_circulant_covering_and_injective_phiCA`](Papers/arxiv_2502_19372/LinearAndCovering.lean), [`witness_linear_phiCA_over_finite_cyclic`](Papers/arxiv_2502_19372/LinearAndCovering.lean) |

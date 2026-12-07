# Classical Simulation of Quantum CSP Strategies (`arXiv:2503.23206v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the definitions, lemmas, propositions, examples,
theorems, and corollaries of:

- **Title**: *Classical Simulation of Quantum CSP Strategies*
- **Authors**: Demian Banakh, Lorenzo Ciardo, Marcin Kozik, Jan Tułowiecki
- **Preprint**: [`arXiv:2503.23206v1`](https://arxiv.org/abs/2503.23206) (`quant-ph`, `cs.CC`, `cs.LO`,
  `math.CO`, 2025)

## Formalization Notes

This document records discrepancies encountered while formalizing Demian Banakh, Lorenzo Ciardo,
Marcin Kozik, and Jan Tułowiecki, *Classical Simulation of Quantum CSP Strategies*
(`arXiv:2503.23206v1`). Every item below concerns the published preprint text and is accompanied by
a compiling Lean 4 counterexample and a sharp repaired theorem proved under standard Lean axioms
inside `namespace Papers.arxiv_2503_23206`.

---

### 1. Arbitrary-State Entangled Strategies in Section 2.2 / Theorem 2

- **Source location**: `arXiv:2503.23206v1`, Section 2.2 ("Quantum strategies") and Theorem 2.
- **Source claim**: The definition of a quantum strategy over a finite-dimensional Hilbert space
  $\mathbb{H}$ allows an arbitrary unit bipartite shared state $\psi \in \mathbb{H} \otimes
  \mathbb{H}$ (`BipartiteQuantumStrategy`), and Theorem 2 (citing
  Abramsky et al. 2017) states $\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) =
  \mathrm{CSP}(\mathbf{Y}^{\mathbb{H}})$ for each $\sigma$-structure $\mathbf{Y}$ and each
  Hilbert space $\mathbb{H}$.
- **Note**: Abramsky et al.'s equivalence holds when the shared state is restricted to the
  maximally entangled state of full local Schmidt rank $d = \dim \mathbb{H}$
  (`thm_quantum_csp_is_csp` in `Papers/arxiv_2503_23206/Defs.lean`), or equivalently when strategies
  may operate on any invariant local subspace of dimension $1 \le r \le d$. For an arbitrary
  bipartite unit state $\psi \in \mathbb{H} \otimes \mathbb{H}$, Alice and Bob can place a maximally
  entangled state of smaller rank $r < d$ inside an $r$-dimensional subspace of $\mathbb{H}$,
  winning instances in $\mathrm{CSP}(\mathbf{Y}^{\mathbb{C}^r})$ that lie outside
  $\mathrm{CSP}(\mathbf{Y}^{\mathbb{H}})$. Specifically, for the Mermin–Peres magic square game
  $\mathbf{X}_{\mathrm{MP}}, \mathbf{Y}_{\mathrm{MP}}$ and $\mathbb{H} = \mathbb{C}^5$, an odd
  Hilbert-space dimension admits no homomorphism $\mathbf{X}_{\mathrm{MP}} \to
  \mathbf{Y}_{\mathrm{MP}}^{\mathbb{C}^5}$ by the determinant parity obstruction, whereas
  embedding the standard $4$-dimensional Pauli strategy into $\mathbb{C}^5 \otimes \mathbb{C}^5$
  via a rank-$4$ maximally entangled state gives a perfect bipartite strategy.
- **Lean counterexample (`Papers/arxiv_2503_23206/MerminPeres.lean`)**:
  - `Papers.arxiv_2503_23206.thm2_arbitrary_state_counterexample_C5`: proves on
    `EuclideanSpace ℂ (Fin 5)` and `merminPeresInstance`, `merminPeresTemplate` that
    `merminPeresInstance ∈ bipartiteQuantumCSP (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate`,
    `merminPeresInstance ∉ CSP (quantumStructure (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate)`,
    and therefore
    `bipartiteQuantumCSP (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate ≠ CSP (quantumStructure (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate)`.
- **Amended theorems**:
  - `Papers.arxiv_2503_23206.thm_quantum_csp_is_csp` (`Papers/arxiv_2503_23206/Defs.lean`):
    maximally entangled formulation $\mathrm{CSP}_{\mathrm{ME}}^{\mathbb{H}}(\mathbf{Y}) =
    \mathrm{CSP}(\mathbf{Y}^{\mathbb{H}})$.
  - `Papers.arxiv_2503_23206.thm_quantum_csp_is_csp_repaired`
    (`Papers/arxiv_2503_23206/BipartiteReduction.lean`): for arbitrary finite-dimensional complex
    Hilbert spaces $H$ and arbitrary unit bipartite states $\psi \in H \otimes_{\mathbb{C}} H$,
    $\mathbf{X} \in \mathrm{CSP}_{\mathrm{bip}}^H(\mathbf{Y}) \iff \exists\, r \in \mathbb{N},\;
    1 \le r \le \dim_{\mathbb{C}}(H) \wedge \mathbf{X} \to \mathbf{Y}^{\mathbb{C}^r}$.

---

### 2. Missing $n \ge 2$ / Arity / Universal-$n$ Guard in Appendix A, Proposition 34

- **Source location**: `arXiv:2503.23206v1`, Appendix A ("Large complete structures in Bob powers"),
  Proposition 34.
- **Source claim**: "For any $\sigma$-structure $\mathbf{Y}$ and any $n \in \mathbb{N}$, the
  following statements are equivalent: (i) there exists some $k \in \mathbb{N}$ such that
  $\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\leftarrow k}$; (ii) there exists
  $v \in Y$ that is central in $\mathbf{Y}$."
- **Note**: In the proof of $(i) \implies (ii)$, the third sentence claims that for each
  $R \in \sigma$ and $V \in \pi \in P_R$, the complete pattern structure
  $\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})}$ contains a tuple $\mathbf{a}$ with $a_i = 1$ on $V$
  and $\pi_{\mathbf{a}} = \pi$. Realizing a partition $\pi$ with $|\pi|$ distinct blocks requires
  at least $|\pi|$ distinct domain elements in $\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})}$, i.e.
  $n \ge |\pi|$. When $n = 1$ and $\mathbf{Y} = \mathbf{D}_2$ (`directedEdge`, a single directed
  edge $(0, 1)$), the only pattern in $P_R$ has two distinct blocks (`tuplePartition ![0, 1]`), so
  $R^{\mathbf{K}_{1, \mathrm{ptn}(\mathbf{D}_2)}} = \emptyset$ and (i) holds trivially with $k = 1$,
  even though $\mathbf{D}_2$ has no central vertex. (Note that for $n = 0$, the same degeneracy
  occurs because $\mathbf{K}_{0, \mathrm{ptn}(\mathbf{Y})}$ has empty carrier.)
- **Lean counterexample (`Papers/arxiv_2503_23206/GeneralSimulation.lean`)**:
  - `Papers.arxiv_2503_23206.prop34_counterexample_n_eq_one`: proves for $n = 1$ and
    `directedEdge` that `(∃ k ≥ 1, Homomorphic (completePatternStructure 1 (structurePattern directedEdge)) (bobPower k directedEdge)) ∧ ¬ ∃ v : directedEdge.Carrier, IsCentralVertex directedEdge v`.
- **Amended theorems (`Papers/arxiv_2503_23206/GeneralSimulation.lean`)**:
  - `Papers.arxiv_2503_23206.prop34_repaired_fixed_n`: sharp equivalence for fixed $n \ge 1$ under
    the arity condition $\forall R \in \sigma,\; \mathrm{ar}(R) \le n$.
  - `Papers.arxiv_2503_23206.prop34_repaired_card_le`: sharp equivalence for fixed $n \ge 1$ with
    $|Y| \le n$ and arbitrary relation arities.
  - `Papers.arxiv_2503_23206.prop34_repaired_forall_n`: sharp equivalence for finite
    $\mathbf{Y}$ when condition (i) is quantified over all $n \ge 1$.

## Source & Attribution

- **Title**: *Classical Simulation of Quantum CSP Strategies*
- **Author(s)**: Demian Banakh, Lorenzo Ciardo, Marcin Kozik, Jan Tułowiecki
- **Copyright**: Copyright © 2025 Demian Banakh, Lorenzo Ciardo, Marcin Kozik, Jan Tułowiecki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23206 (`arXiv:2503.23206v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations in `Papers/arxiv_2503_23206/*.lean` reside strictly inside
  `namespace Papers.arxiv_2503_23206`.
- Both maximally entangled quantum strategies (`QuantumStrategy`, `quantumStructure`, Theorem 2
  `thm_quantum_csp_is_csp`), arbitrary-state bipartite quantum strategies (`BipartiteQuantumStrategy`,
  repaired Schmidt-rank characterization `thm_quantum_csp_is_csp_repaired`, and explicit
  $\mathbb{C}^5$ Mermin–Peres separation `thm2_arbitrary_state_counterexample_C5`), and real
  finite-dimensional Hilbert-space quantum strategies (`RealPVM`, `RealQuantumStrategy`,
  `RealBipartiteQuantumStrategy` via complexification `TauCeti.Complexification`) are formalized
  faithfully.
- **Corollary 15 & Section 5 complexity-theoretic coverage**: Corollary 15 (`cor_communication_helps`,
  `cor_communication_helps_forall_ge_two`, `cor_communication_helps_of_not_inP_core`) is
  formalized directly under the polynomial-time intractability hypothesis
  `¬ Computability.InP (encodeFinCSPInstance σ) (finCSPLanguage σ Y)` via the 1-minimality
  polynomial-time decidability bridge (`inP_finCSPLanguage_of_hasCartesianProductRelations` and
  `inP_finCSPLanguage_of_cartesian_decomp` in `ComplexityBridge.lean`, built on
  `PaperLib.Computability.Complexity.KarpReduction.Basic` and `PolynomialTime.ArrayMachine`),
  connecting `HasCartesianProductRelations C` (and unary CSP equivalence
  `hasCartesianProductRelations_iff_exists_unary_csp_eq`) to `Computability.InP`. Section 5
  Example 30 (`CommunicationPowers.lean`, `Section5Bridges.lean`, `Section5PCSP.lean`) formalizes
  `ex31_alicePower_two_trivial`, `ex31_alicePower_two_inP`, `ex31_alicePower_two_YPrime_no_constant`,
  `ex31_pol_eq`, `ex31_minionHom_Y_YPrime`, `ex31_folMinionHom_Y_YPrime`, `ex31_no_minionHom`,
  `ex31_no_folMinionHom`, and unconditional $\mathrm{NP}$-completeness
  (`ex31_Y_isNPComplete`, `ex31_YPrime_isNPComplete`, `ex31_naeFour_isNPComplete`,
  `ex31_alicePower_YPrime_isNPComplete`). Example 31 formalizes $\mathrm{CSP}(\mathbf{K}_n^{\to k})
  = \mathrm{CSP}(\mathbf{K}_{n^k})$ (`ex32_pcsp_completeGraph_alicePower_eq`), unconditional
  $\mathrm{NP}$-completeness of $\mathrm{CSP}(\mathbf{1\text{-}in-}3)$ and
  $\mathrm{CSP}(\mathbf{1\text{-}in-}3^{\to 2})$ (`ex32_oneInThree_isNPComplete`,
  `ex32_alicePower_oneInThree_isNPComplete`), $\mathrm{NP}$ membership and $k = 1$
  $\mathrm{NP}$-hardness for complete graphs (`ex32_completeGraph_inNP`,
  `ex32_alicePower_completeGraph_inNP`, `ex32_pcsp_completeGraph_alicePower_one_isPromiseNPHard`),
  the promise-CSP sandwich (`ex32_oneInThree_naeTwo_sandwich`,
  `naeTwo_iso_induce_alicePower_two_oneInThree`), the unconditional polynomial-time promise
  reduction (`ex32_pcsp_oneInThree_alicePower_reducible_naeTwo`), asymptotic
  $\mathrm{PCSP}(\mathbf{K}_n, \mathbf{K}_n^{\to k})$ $\mathrm{NP}$-hardness
  (`ex32_pcsp_completeGraph_alicePower_isPromiseNPHard`, which relies on the external PaperLib
  megatheorem axiom `PaperLib.Computability.khotHuangKowz_clique_pow_isPromiseNPHard` as recorded
  in `formalization.yaml`), and $\mathrm{PCSP}(\mathbf{1\text{-}in-}3,
  \mathbf{1\text{-}in-}3^{\to 2})$ tractability (`ex32_pcsp_oneInThree_alicePower_promiseInP`,
  `ex32_oneInThree_alicePower_dichotomy_summary`).
- **Axioms**: Every theorem in this formalization relies exclusively on the standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), except Example 31's asymptotic clique-coloring
  hardness (`ex32_pcsp_completeGraph_alicePower_isPromiseNPHard` and its corollary
  `ex32_pcsp_completeGraph_alicePower_inP_threeSAT_of_promiseInP` in `Section5PCSP.lean`), which
  additionally depends on the PaperLib external megatheorem axiom
  `PaperLib.Computability.khotHuangKowz_clique_pow_isPromiseNPHard` (matching `status.axioms` in
  `formalization.yaml`).
- Two source statement discrepancies in `arXiv:2503.23206v1` are documented with compiling Lean
  counterexamples and sharp amended theorems in `## Formalization Notes`.

## Source-to-Module Mapping

| Source Section | Key Statements | Lean Module(s) |
|:--- |:--- |:--- |
| Sec. 2.1–2.2 (Games, Strategies, PVMs) | Fact 1, Eq. (1), Thm. 2 ($\mathbf{Y}^{\mathbb{H}}$) | `Defs.lean`, `BipartiteStrategies.lean`, `BipartiteReduction.lean`, `MerminPeres.lean`, `RealStrategies.lean` |
| Sec. 2.3–2.4 (Channel Games & Ex. 4) | Thm. 3, Ex. 4 ($\mathbf{K}_2$ vs. $\mathbf{D}_2$), Thm. 5 | `Defs.lean`, `CommunicationPowers.lean`, `GeneralSimulation.lean`, `BipartiteSimulation.lean` |
| Sec. 3.1 (Alice Messages Bob) | Def. 6, Thm. 7, Ex. 8, Thm. 9, Lem. 10 | `Defs.lean`, `CommunicationPowers.lean` |
| Sec. 3.2 (Bob Messages Alice) | Def. 11, Thm. 12, Ex. 13, Thm. 14, Cor. 15, Rem. 16 | `Defs.lean`, `ComplexityBridge.lean`, `CommunicationPowers.lean`, `ChromaticGap.lean` |
| Sec. 4.1 (Binary Case) | Thm. 17, Prop. 18, Prop. 19, Thm. 20 (Rogers–Prosanov), Lem. 21 | `Defs.lean`, `SphereColoring.lean`, `BinaryDigraphs.lean`, `BipartiteSimulation.lean` |
| Sec. 4.2 (General Case & Rem. 27) | Prop. 22, Lem. 23–24, Prop. 25–26, Thm. 3, Thm. 5, Rem. 27 | `SphereColoring.lean`, `GeneralSimulation.lean`, `ChromaticGap.lean`, `BipartiteSimulation.lean` |
| Sec. 4.3 (Chromatic Gap) | Thm. 28 ($\chi_d(\mathbf{X}) = n,\; \chi(\mathbf{X}) \ge 2n - 1$), Thm. 29 | `BinaryDigraphs.lean`, `ChromaticGap.lean`, `KochenSpeckerRays.lean`, `KochenSpeckerGenRays.lean`, `KochenSpeckerGenDichotomy.lean`, `KochenSpeckerGenExactOne.lean`, `KochenSpeckerGenPow.lean`, `KochenSpeckerGap.lean` |
| Sec. 5 (Further Directions & PCSPs) | Ex. 30 ($\mathbf{Y},\mathbf{Y}'$ on $R_0,R_1,\mathbf{NAE}_2$), Ex. 31 ($\mathbf{1\text{-}in-}3 \to \mathbf{NAE}_2 \to \mathbf{1\text{-}in-}3^{\to 2}$) | `Defs.lean`, `ComplexityBridge.lean`, `CommunicationPowers.lean`, `Section5Bridges.lean`, `Section5PCSP.lean` |
| App. A (Central Vertices) | Def. 32, Ex. 33, Prop. 34 ($n=1$ counterexample & repairs) | `GeneralSimulation.lean` |
| App. B (Omitted Proofs) | Thm. 12, Thm. 14, Lem. 35, Prop. 25–26, Thm. 36 (`thm_covering_matrix`) | `SphereColoring.lean`, `CommunicationPowers.lean`, `GeneralSimulation.lean` |

## Canonical Carrier & Cross-Library Bridges

- `PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement`: `PVM.equivIsProjectiveMeasurement` bridges `PVM H U` with `QuantumInformation.IsProjectiveMeasurement` (`Defs.lean`, `ChromaticGap.lean`).
- `PaperLib.Computability.Complexity.KarpReduction.Basic` & `PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine`: `Computability.InP`, `Computability.InNP`, `Computability.IsNPComplete`, and `Computability.ComputableInPolyTime` over `FinCSPInstance` / `encodeFinCSPInstance` formalize polynomial-time tractability and $\mathrm{NP}$-completeness (`ComplexityBridge.lean`, `CommunicationPowers.lean`, `Section5Bridges.lean`, `Section5PCSP.lean`).
- `PaperLib.Computability.Complexity.PromiseCSP.{Defs,Basic,ChainHardness,AffineIntegerTractability,CliqueColoringHardness}` & `PaperLib.ModelTheory.UniversalAlgebra.PromiseCSP.{Minion,StandardMinions}`: canonical finite-signature promise-CSP templates (`RelStruct`, `FinRelInstance`, `PromiseInP`, `IsPromiseNPHard`), polymorphism minions (`minionHomEquivFOL`, `zaffMinion`), affine integer tractability, and polynomial-gap approximate graph coloring hardness (`Section5Bridges.lean`, `Section5PCSP.lean`).
- `PaperLib.Computability.Complexity.{KColoring,ThreeColoring,ThreeSAT,NotAllEqualSAT.Hardness}`: canonical $\mathrm{NP}$-complete graph coloring and monotone NAE-3-SAT reductions (`Section5Bridges.lean`, `Section5PCSP.lean`).
- `PaperLib.Combinatorics.Digraph.Basic` & `Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex`: `digraphToRelStructure`, `relStructureToDigraph`, `simpleGraphToRelStructure`, `simpleGraph_colorable_iff_homomorphic`, and `simpleGraph_chromaticNumber_eq` (`ChromaticGap.lean`).
- `PaperLib.Geometry.Sphere.CapVolume` & `PaperLib.Geometry.Sphere.Covering`: constructive spherical nets and uniform cap-volume lower bounds powering the proof of `thm_rogers_spheres` (`SphereColoring.lean`).
- `TauCeti.Analysis.InnerProductSpace.Complexification`: Hilbert-space complexification $H \hookrightarrow H_{\mathbb{C}}$ preserving finite dimension (`RealStrategies.lean`).

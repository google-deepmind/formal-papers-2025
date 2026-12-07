# Orbits of Toric Promotion on Bridge Sums (`arXiv:2512.00692v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Orbits of toric promotion on bridge sums*
- **Author(s)**: Kerry Seekamp
- **Copyright**: Copyright © 2025 Kerry Seekamp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00692 (`arXiv:2512.00692v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2512.00692v1` in Lean 4 inside `namespace Papers.arxiv_2512_00692`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero external megatheorem axioms:

- Every proved proposition, lemma, theorem, and worked example in Sections 1–3 of the preprint is
  proved unconditionally on the canonical shared carriers `SimpleGraph`, `SimpleGraph.IsTree`,
  `SimpleGraph.bridgeJoin`, `SimpleGraph.rootedCorona`, `SimpleGraph.ToricState`,
  `SimpleGraph.toricPromotion`, and `SimpleGraph.toricOrbitLength`.
- Conjecture 16 (Section 4.1, `OrbitsOfToricPromotionOnBridgeSums.tex:649–652`) on iterative
  sequential bridge sums of `q ≥ 2` trees and complete graphs is stated as the `Prop` definition
  `IterativeTreeCompleteBridgeConjecture`, accompanied by unconditional proofs of its all-trees
  case (`all_trees_iterated_bridge_orbitLength`) and its `q = 2` single-bridge case
  (`single_bridge_tree_complete_orbitLength`).
- Section 4.2 (`OrbitsOfToricPromotionOnBridgeSums.tex:656–670`) contains an informal discussion
  and two heuristic conjectures on cycle bridge sums whose winding-number parameter `w_σ` contains
  unbound summation/indexing variables and omits dependence on the active label and attachment
  vertex; see [Formalization Notes](#formalization-notes) and
  `counterexample_cycle_bridge_active_label` in
  [`FutureWorkAndErrata.lean`](Papers/arxiv_2512_00692/FutureWorkAndErrata.lean).
- Statement discrepancies in Theorem 2 (`OrbitsOfToricPromotionOnBridgeSums.tex:130–132` at
  `m = 1`) and Theorems 5–6 (`OrbitsOfToricPromotionOnBridgeSums.tex:158–166`, where fixing the
  attachment vertex `s₀ ∈ V_S` and active label `i` is required) are documented with compiling
  counterexamples in [Formalization Notes](#formalization-notes).

## Source-to-Lean Correspondence

| Paper item (`OrbitsOfToricPromotionOnBridgeSums.tex`) | Lean declaration(s) in `Papers.arxiv_2512_00692` | Module |
| :--- | :--- | :--- |
| Definition 1 (`TPro`, L101–109) & Stone/Coin rules (Section 2.1, L224–245) | `tpro_eq_swapVertices_of_not_adj`, `movesTo_coin_iff` (on `SimpleGraph.toricPromotion`, `SimpleGraph.ToricState`) | [`Basics.lean`](Papers/arxiv_2512_00692/Basics.lean) |
| Theorem 2 (L130–132; Defant 2023) | `defant_tree_orbit_length` (`m ≥ 2`), `defant_tree_orbit_length_general` | [`Basics.lean`](Papers/arxiv_2512_00692/Basics.lean) |
| Proposition 3 (L136–138, proof L216–218) | `complete_graph_iterate`, `complete_graph_orbit_length` | [`Basics.lean`](Papers/arxiv_2512_00692/Basics.lean) |
| Definition 4 (L142–145) & Corona Product Definition 9 (L185–187) | `bridgeJoin_isBridge_edge`, `rootedCorona_isBridge_edge` (on `SimpleGraph.bridgeJoin`, `SimpleGraph.rootedCorona`) | [`Basics.lean`](Papers/arxiv_2512_00692/Basics.lean) |
| Theorem 5 (L158–161, proof L348–350) | `simple_bridge_tree_orbitLength_eq`, `simple_bridge_tree_orbitLength_dependsOnlyOn` | [`BridgeIndependence.lean`](Papers/arxiv_2512_00692/BridgeIndependence.lean) |
| Theorem 6 (L163–166, proof L468–471) | `simple_bridge_complete_orbitLength_eq`, `simple_bridge_complete_orbitLength_dependsOnlyOn` | [`BridgeIndependence.lean`](Papers/arxiv_2512_00692/BridgeIndependence.lean) |
| Theorem 7 (L172–176, proof L486–496) | `complete_bridge_complete_orbitLength` | [`BridgeIndependence.lean`](Papers/arxiv_2512_00692/BridgeIndependence.lean) |
| Theorem 8 (L178–181, proof L510–520) | `tree_bridge_complete_orbitLength` | [`BridgeIndependence.lean`](Papers/arxiv_2512_00692/BridgeIndependence.lean) |
| Theorem 10 (L202–206, proof L523–636) & Figure 9 | `corona_complete_tree_orbitLength`, `corona_complete_tree_orbitLength_card`, `corona_k3_k1_orbitLength`, `corona_k1_k1_orbitLength` | [`Corona.lean`](Papers/arxiv_2512_00692/Corona.lean) |
| Lemma 11 (L270–273; Adams–Defant–Striker 2024) | `ads_tree_edge_return`, `ads_tree_edge_return_cyc` | [`Basics.lean`](Papers/arxiv_2512_00692/Basics.lean) |
| Lemma 12 (L279–282, proof L293–342) | `tree_bridge_return`, `tree_bridge_return_cyc` | [`Basics.lean`](Papers/arxiv_2512_00692/Basics.lean) |
| Lemma 13 (L363–378) | `complete_bridge_cw_ccw_step`, `complete_bridge_cw_ccw_interval` | [`CompleteBridge.lean`](Papers/arxiv_2512_00692/CompleteBridge.lean) |
| Lemma 14 (L382–450) | `complete_bridge_return`, `complete_bridge_return_cyc_card`, `complete_bridge_cross_pair_unique`, `complete_bridge_cumDisp_excursion` | [`CompleteBridge.lean`](Papers/arxiv_2512_00692/CompleteBridge.lean) |
| Example 15 (L452–463) | `exLapsState`, `ex_laps_complete_bridge_witness` | [`CompleteBridge.lean`](Papers/arxiv_2512_00692/CompleteBridge.lean) |
| Conjecture 16 (L649–652) | `IterativeTreeCompleteBridgeConjecture`, `all_trees_iterated_bridge_orbitLength`, `single_bridge_tree_complete_orbitLength`, `single_component_complete_three_counterexample` | [`FutureWorkAndErrata.lean`](Papers/arxiv_2512_00692/FutureWorkAndErrata.lean) |

## Supporting Infrastructure Modules

- [`CompleteSumOrder.lean`](Papers/arxiv_2512_00692/CompleteSumOrder.lean):
  Clockwise replica lists `orderList` on `SimpleGraph.ToricState` and single-step adjacent /
  non-adjacent list transitions.
- [`CompleteSumLaps.lean`](Papers/arxiv_2512_00692/CompleteSumLaps.lean)
  and [`CompleteSumReturn.lean`](Papers/arxiv_2512_00692/CompleteSumReturn.lean):
  Multi-lap excursion decomposition, unique cross-pair encounter, final-step swap, and
  no-early-return theorem on `(⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)`.
- [`BridgeSimulation.lean`](Papers/arxiv_2512_00692/BridgeSimulation.lean):
  Forced exit across bridges from connected right-hand subgraphs (`bridge_forced_exit`) and
  disconnected-sum excursion coupling (`bridge_simulation`).

## Formalization Notes

This document records minor boundary conditions, parameter dependencies, and typographical notes
encountered when formalizing Kerry Seekamp, *"Orbits of toric promotion on bridge sums"*
(`arXiv:2512.00692v1`, `OrbitsOfToricPromotionOnBridgeSums.tex`).
Each substantive statement adjustment is paired with a compiling counterexample on canonical
`SimpleGraph` carriers in
[`FutureWorkAndErrata.lean`](Papers/arxiv_2512_00692/FutureWorkAndErrata.lean)
verified under standard Lean axioms.

### 1. Trivial One-Vertex Tree in Theorem 2 (`OrbitsOfToricPromotionOnBridgeSums.tex:130–132`)

- **Source statement** (`arXiv:2512.00692v1`, `OrbitsOfToricPromotionOnBridgeSums.tex:130–132`,
  citing Defant [Def23, Theorem 1.2]):
  *"Let $T$ be any tree on $m$ vertices. Then all orbits of toric promotion on $T$ have length
  $m(m-1)$."* (Defant [Def23, Theorem 1.2] explicitly assumes $m \geq 2$.)
- **Discrepancy**: For the $1$-vertex tree ($m = 1$), `toricPromotion` is the identity bijection on
  the singleton state space `ToricState Unit`, so the minimal period is $1$ rather than
  $1(1 - 1) = 0$.
- **Formalization & counterexample**:
  - `defant_tree_orbit_length` in [`Basics.lean`](Papers/arxiv_2512_00692/Basics.lean)
    includes the standard hypothesis `2 ≤ Fintype.card V`, alongside
    `defant_tree_orbit_length_general` covering both `Fintype.card V = 1` and `2 ≤ Fintype.card V`.
  - `counterexample_tree_order_one` in
    [`FutureWorkAndErrata.lean`](Papers/arxiv_2512_00692/FutureWorkAndErrata.lean)
    verifies on `(⊤ : SimpleGraph Unit)` that `(⊤ : SimpleGraph Unit).IsTree` holds while the orbit
    length is `1 ≠ 0`.
  - Note that in bridge sums of a $1$-vertex tree with any nonempty graph (Theorems 8 and 10,
    Lemma 12), the total vertex count satisfies $N \geq 2$, so no $m \geq 2$ restriction is needed
    there.

### 2. Attachment-Vertex and Active-Label Dependence in Theorems 5 and 6 (`OrbitsOfToricPromotionOnBridgeSums.tex:158–166`)

- **Source statement** (`arXiv:2512.00692v1`, `OrbitsOfToricPromotionOnBridgeSums.tex:158–166`):
  For a bridge sum $G$ of a simple graph $S$ with an $m$-vertex tree $T$ (Theorem 5) or the
  $n$-vertex complete graph $K$ (Theorem 6) and a state $(\sigma, i)$, the prose states that the
  orbit length containing $(\sigma, i)$ *"depends only on $m$ [resp. $n$], $S$, and $\phi$, the
  restriction of $\sigma$ to $S$"*.
- **Discrepancy**: Even when $S$ is connected (for example $S = C_5$) and $(S, m, \phi, i)$ is
  held completely fixed, varying the attachment vertex $s_0 \in V_S$ at which the bridge joins $S$
  can change the orbit length when the initial coin starts outside $S$, because the first entry into
  $S$ lands at $s_0$ and selects different $\text{TPro}$-orbits on $S$; likewise, on a fixed bridge
  sum $G$ and fixed labeling $\sigma$, varying the initial active label $i$ can select orbits of
  different lengths.
- **Formalization & counterexamples**:
  - `simple_bridge_tree_orbitLength_eq`, `simple_bridge_tree_orbitLength_dependsOnlyOn`,
    `simple_bridge_complete_orbitLength_eq`, and `simple_bridge_complete_orbitLength_dependsOnlyOn`
    in [`BridgeIndependence.lean`](Papers/arxiv_2512_00692/BridgeIndependence.lean)
    fix the attachment vertex `s₀ : V_S` and compare states with matching restricted labeling
    `x.labeling ∘ Sum.inl` and active label `x.label`, proving full independence of the tree $T$
    (or complete graph $K$), its attachment vertex $p_0$, and the labeling on $V_T$ (or $V_K$) for
    every finite simple graph $S$ (connected or disconnected) and every initial coin position.
  - `counterexample_simple_bridge_attachment_tree` and
    `counterexample_simple_bridge_attachment_complete` in
    [`FutureWorkAndErrata.lean`](Papers/arxiv_2512_00692/FutureWorkAndErrata.lean)
    show on connected `S = SimpleGraph.cycleGraph 5` with `m = n = 1` (`(⊤ : SimpleGraph Unit)`)
    and fixed `(σ, 5)` that attaching at `s₀ = 0` yields orbit length `60` whereas attaching at
    `s₀ = 1` yields `90`.
  - `counterexample_simple_bridge_attachment_order_three` in
    [`FutureWorkAndErrata.lean`](Papers/arxiv_2512_00692/FutureWorkAndErrata.lean)
    gives the analogous non-degenerate `m = n = 3` witness on `cycleGraph 5` bridged with
    `pathGraph 3` and with `(⊤ : SimpleGraph (Fin 3))` (`112` at `s₀ = 0` vs. `168` at `s₀ = 1`).
  - `counterexample_cycle_bridge_active_label` in
    [`FutureWorkAndErrata.lean`](Papers/arxiv_2512_00692/FutureWorkAndErrata.lean)
    shows on the fixed graphs `bridgeJoin (cycleGraph 5) (pathGraph 3) 0 0` and
    `bridgeJoin (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) 0 0` with identical labeling `σ` that
    changing only the active label from `5` to `1` changes the orbit length from `112 = 2 · 56` to
    `168 = 3 · 56`.

### 3. Typographical Notes and Section 4 Future-Work Conjectures

- **Lemma 13 (`OrbitsOfToricPromotionOnBridgeSums.tex:365,371–375`)**: In Section 2.3 (complete
  graphs bridged with a simple graph $S$), the statement and proof of Lemma 13 write $V_T$ in place
  of $V_S$ (and Lemma 14 at `OrbitsOfToricPromotionOnBridgeSums.tex:400` subsequently cites Lemma 13
  for $V_S$). In
  [`CompleteBridge.lean`](Papers/arxiv_2512_00692/CompleteBridge.lean),
  `complete_bridge_cw_ccw_step` and `complete_bridge_cw_ccw_interval` are stated on `V_S` and
  `V_K`.
- **Conjecture 16 (Section 4.1, `OrbitsOfToricPromotionOnBridgeSums.tex:643–652`)**: The context
  describes taking sequential bridge sums of $q$ trees or complete graphs ($G_1$ bridged with
  $G_2$, …, up to $G_q$). At least one bridge sum ($q \geq 2$) is intended: a single complete graph
  $K_n$ ($q = 1, n \geq 3$) has orbit length $n \neq n(n - 1)$, recorded in
  `single_component_complete_three_counterexample` (`3 ≠ 6` on $K_3$), so
  `IterativeTreeCompleteBridgeConjecture` explicitly specifies `2 ≤ q`.
- **Section 4.2 cycle-bridge discussion (`OrbitsOfToricPromotionOnBridgeSums.tex:656–670`)**: The
  tentative definition of $w_\sigma$ in `OrbitsOfToricPromotionOnBridgeSums.tex:662` writes $V'$ as
  *"the vertex set of $K$ or $T$"* rather than $V_C$, indexes $n + 1$ elements
  $\omega(0), \dots, \omega(n)$ in an $n$-element set, leaves the lower summation index $k$ unbound
  in $\sum_{\ell = k}^{n - 2} R_\ell = w_\sigma (m + n - 1)$, and writes the orbit-length factor
  $w_\sigma$ as depending only on $\sigma$ whereas `counterexample_cycle_bridge_active_label` shows
  the factor $w \in \{2, 3\}$ in $w \cdot 56$ depends on the active label $i$ (and attachment vertex
  $s_0$) even on a fixed graph and fixed $\sigma$. Consequently, the two unlabelled conjectures in
  Section 4.2 are documented as informal future-work commentary rather than guessed into an ad-hoc
  formal conjecture.

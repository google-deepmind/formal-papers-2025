# Topological $(\mathscr{F}, \mathscr{G})$-Shadowing Property (`arXiv:2507.03982v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Shital H. Joshi and Ekta Shah, *Topological $(\mathscr{F}, \mathscr{G})$-shadowing property*
(`arXiv:2507.03982v1`), exported via [`Papers/arxiv_2507_03982.lean`](Papers/arxiv_2507_03982/).
All paper declarations are isolated strictly inside `namespace Papers.arxiv_2507_03982` and
built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Topological $(\mathscr{F},\mathscr{G})-$shadowing property*
- **Authors**: Shital H. Joshi and Ekta Shah
- **Copyright**: Copyright © 2025 Shital H. Joshi and Ekta Shah (retained under the source license)
- **Source**: [https://arxiv.org/abs/2507.03982](https://arxiv.org/abs/2507.03982) (`arXiv:2507.03982v1`, `math.DS`, submitted 2025-07-05; staged LaTeX source `Draft_7.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind as described in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2507_03982/` (together with `Papers/arxiv_2507_03982.lean` and `README.md`) constitute an AI-generated formalization adapted and translated into Lean 4 from the original LaTeX preprint. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Foundations

- **Mathematical coverage**: All definitions, propositions, lemmas, and theorems in Sections 1–4 of compiled `Draft_7.tex` (`arXiv:2507.03982v1`) are formalized on canonical `UniformSpace`, `PseudoMetricSpace`, `NonemptyCompacts`, `Quotient`, `Set.IsSyndetic`, `Set.IsThick`, `Set.IsPiecewiseSyndetic`, `ProbabilityTheory.HasAsymptoticDensity`, `Dynamics.chainRecurrentSet`, `Dynamics.nonwanderingSet`, `Dynamics.uniformlyRecurrentSet`, and `Dynamics.IsMinimalSubset` carriers, including full self-contained proofs of the cited auxiliary lemmas (Lemma 3.9, Lemma 3.10, Lemma 3.12, and Lemma 4.3).
- **Intended-domain witnesses**: Non-degenerate infinite compact Hausdorff dynamical systems verify joint hypothesis satisfiability across the main theorems — the one-sided full shift on Cantor space `ℕ → Bool` and the identity on `[0, 1]` for Theorem 3.3 and Theorem 3.11, the squaring map $t \mapsto t^2$ on `[0, 1]` for Theorem 4.5, and the endpoint-collapsed quotient `[0, 1] / {0, 1}` for Theorem 4.4.

## Module Overview

| Module | Mathematical Contents |
| :--- | :--- |
| [`Families.lean`](Papers/arxiv_2507_03982/Families.lean) | Section 2.1 families of subsets of $\mathbb{N}$ ($\mathscr{F}_{cf}$, $\mathscr{F}_t$, $\mathscr{F}_s$, $\mathscr{F}_{ps}$, $\mathscr{F}_{ts}$, $\mathscr{D}$, $\{\mathbb{N}\}$), Furstenberg dual $\mathscr{F}^*$, $\mathscr{F}_{ts} = (\mathscr{F}_{ps})^*$, density-$1$ inclusions, and Schur's gcd threshold theorem on additive subsemigroups of $\mathbb{N}_+$ |
| [`Preliminaries.lean`](Papers/arxiv_2507_03982/Preliminaries.lean) | Sections 2.2–2.4 uniform-space & hyperspace $2^X$ properties, interior entourage basis (Lemma 4.3), uniform and metric $(\mathscr{F}, \mathscr{G})$-shadowing (Definition 2.1, Definition 2.3, Definition 3.1, Proposition 3.2), uniform chains, $\Omega(f) = \mathrm{CR}(f)$ under shadowing (Proposition 2.4), and finite-to-infinite shadowing (Lemma 3.12) |
| [`ChainApproximation.lean`](Papers/arxiv_2507_03982/ChainApproximation.lean) | Section 3 approximation of closed chains, thick pseudo-orbits, and infinite pseudo-orbits in $\mathrm{CR}(f)$ (Lemma 3.4, Lemma 3.5, and Lemma 3.6) |
| [`ChainComponents.lean`](Papers/arxiv_2507_03982/ChainComponents.lean) | Section 3 chain-reachability relations on $\mathrm{CR}(f)$ (Definition 3.7, repaired Lemma 3.8, and repaired Lemma 3.9), mutual chain-reachability components, and sharpness counterexamples |
| [`ThickShadowing.lean`](Papers/arxiv_2507_03982/ThickShadowing.lean) | Unconditional thick tracing of $\mathrm{CR}(f)$-pseudo-orbits (Lemma 3.10), shadowing $\implies (\mathscr{F}_t, \mathscr{F}_t)$-shadowing (Theorem 3.11), four-way equivalence on chain-recurrent compact systems (Theorem 3.3), and Cantor-shift / unit-interval witnesses |
| [`SyndeticallyProximal.lean`](Papers/arxiv_2507_03982/SyndeticallyProximal.lean) | Section 4 syndetically proximal relation $\mathrm{SPR}(f)$ (Definition 4.1), thickly syndetic characterization (Proposition 4.2), unique fixed-point minimal subset criterion (Theorem 4.4), collapsed Hausdorff quotient $X / \overline{M(f)}$, obstruction to $(\mathscr{P}(\mathbb{N}), \mathscr{F}_{ps})$-shadowing (Theorem 4.5), and infinite `[0, 1]` witnesses |

## Source Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2507_03982`.

| Source item (`Draft_7.tex`, `arXiv:2507.03982v1`) | Formalization |
| :--- | :--- |
| Section 2.1 families $\mathscr{F}_{cf}, \mathscr{F}_t, \mathscr{F}_s, \mathscr{F}_{ps}, \mathscr{F}_{ts}, \mathscr{D}, \mathscr{F}^*$ (L119–124) | `cofiniteFamily`, `thickFamily`, `syndeticFamily`, `piecewiseSyndeticFamily`, `thicklySyndeticFamily`, `densityOneFamily`, `dualFamily`, `dualFamily_piecewiseSyndeticFamily_eq_thicklySyndeticFamily` ([`Families.lean`](Papers/arxiv_2507_03982/Families.lean)) |
| Definition 2.1 & metric syndetical proximality (L130–137) | `HasMetricFGShadowing`, `hasMetricFGShadowing_iff_hasUniformFGShadowing`, `IsMetricSyndeticallyProximal`, `isMetricSyndeticallyProximal_iff_isSyndeticallyProximal` ([`Preliminaries.lean`](Papers/arxiv_2507_03982/Preliminaries.lean), [`SyndeticallyProximal.lean`](Papers/arxiv_2507_03982/SyndeticallyProximal.lean)) |
| Definition 2.2 & Section 2.3 uniform-space / $2^X$ properties (L140–162) | `ball_sInter`, `t2Space_iff_sInter_uniformity`, `exists_symm_iterate_comp_subset`, `nonemptyCompacts_hasBasis_uniformity_symm_image`, `nonemptyCompacts_uniformSpace_toTopologicalSpace` ([`Preliminaries.lean`](Papers/arxiv_2507_03982/Preliminaries.lean)) |
| Section 2.4 transitivity, Definition 2.3, chains & $\mathrm{CR}(f)$ (L170–185) | `exists_pos_image_ball_inter_nonempty_of_isTopologicallyTransitive`, `HasUniformShadowing`, `IsUniformChain`, `IsChainTransitiveUniform`, `IsChainMixingUniform`, `isChainRecurrentPt_iff_forall_isUniformChainFromTo` ([`Preliminaries.lean`](Papers/arxiv_2507_03982/Preliminaries.lean)) |
| Proposition 2.4 ($\Omega(f) = \mathrm{CR}(f)$, L186–194) | `nonwanderingSet_eq_chainRecurrentSet_of_hasUniformShadowing` ([`Preliminaries.lean`](Papers/arxiv_2507_03982/Preliminaries.lean)) |
| Definition 3.1 | `HasUniformFGShadowing` ([`Preliminaries.lean`](Papers/arxiv_2507_03982/Preliminaries.lean)) |
| Proposition 3.2 | `HasUniformFGShadowing.mono`, `HasMetricFGShadowing.mono` ([`Preliminaries.lean`](Papers/arxiv_2507_03982/Preliminaries.lean)) |
| Theorem 3.3 (L210–218, L314–321) | `hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ`, `hasMetricShadowing_tfae_of_chainRecurrentSet_eq_univ` ([`ThickShadowing.lean`](Papers/arxiv_2507_03982/ThickShadowing.lean)) |
| Lemma 3.4 (L222–235) | `exists_entourage_closedChain_approx_in_chainRecurrentSet` ([`ChainApproximation.lean`](Papers/arxiv_2507_03982/ChainApproximation.lean)) |
| Lemma 3.5 (L237–245) | `exists_entourage_thick_pseudoOrbit_approx_in_chainRecurrentSet`, `exists_entourage_thick_approx_in_chainRecurrentSet_of_uniformContinuous` ([`ChainApproximation.lean`](Papers/arxiv_2507_03982/ChainApproximation.lean)) |
| Lemma 3.6 (L247–254) | `exists_entourage_eventually_pseudoOrbit_approx_in_chainRecurrentSet` ([`ChainApproximation.lean`](Papers/arxiv_2507_03982/ChainApproximation.lean)) |
| Definition 3.7 | `AmbientChainRel`, `ChainRecurrentRel`, `MutualChainRecurrentRel` ([`ChainComponents.lean`](Papers/arxiv_2507_03982/ChainComponents.lean); see `## Formalization Notes`) |
| Lemma 3.8 | `equivalence_chainRecurrentRel_of_t2Space_isSymm`, `isClopen_chainRecurrentClass_of_t2Space_isSymm`, `finite_chainRecurrentClasses_of_t2Space_isSymm`, `equivalence_chainRecurrentRel_of_isOpen_isSymm`, `isClopen_chainRecurrentClass_of_isOpen_isSymm`, `finite_chainRecurrentClasses_of_isOpen_isSymm`, `equivalence_mutualChainRecurrentRel`, `isClopen_mutualChainRecurrentClass`, `finite_mutualChainRecurrentClasses`, plus sharpness counterexamples ([`ChainComponents.lean`](Papers/arxiv_2507_03982/ChainComponents.lean); see `## Formalization Notes`) |
| Lemma 3.9 | `exists_pos_gcd_closedChainLengthsInCR_on_class_of_t2Space_isSymm`, `exists_pos_gcd_closedChainLengthsInCR_on_class_of_isOpen_isSymm`, `exists_pos_gcd_closedChainLengthsInCR_on_mutualClass` ([`ChainComponents.lean`](Papers/arxiv_2507_03982/ChainComponents.lean); see `## Formalization Notes`) |
| Lemma 3.10 (L290–292) | `exists_thick_subset_uniformShadowsOn_of_chainRecurrent` ([`ThickShadowing.lean`](Papers/arxiv_2507_03982/ThickShadowing.lean)) |
| Theorem 3.11 (L298–305) | `HasUniformShadowing.hasUniformFGShadowing_thickFamily`, `HasMetricShadowing.hasMetricFGShadowing_thickFamily` ([`ThickShadowing.lean`](Papers/arxiv_2507_03982/ThickShadowing.lean)) |
| Lemma 3.12 (L310–312) | `HasUniformFiniteShadowing.hasUniformShadowing`, `hasUniformFiniteShadowing_iff_hasUniformShadowing` ([`Preliminaries.lean`](Papers/arxiv_2507_03982/Preliminaries.lean)) |
| Definition 4.1 | `IsSyndeticallyProximal`, `syndeticallyProximalRel` ([`SyndeticallyProximal.lean`](Papers/arxiv_2507_03982/SyndeticallyProximal.lean)) |
| Proposition 4.2 | `mem_syndeticallyProximalRel_iff_forall_isThicklySyndetic`, `isSyndeticallyProximal_iff_forall_isThicklySyndetic` ([`SyndeticallyProximal.lean`](Papers/arxiv_2507_03982/SyndeticallyProximal.lean)) |
| Lemma 4.3 (L346–348) | `uniformity_hasBasis_interior`, `interior_mem_uniformity` ([`Preliminaries.lean`](Papers/arxiv_2507_03982/Preliminaries.lean)) |
| Theorem 4.4 (L351–375) | `isSyndeticallyProximalMap_of_unique_isMinimalSubset_singleton`, `isSyndeticallyProximalMap_of_uniformlyRecurrentSet_eq_singleton` ([`SyndeticallyProximal.lean`](Papers/arxiv_2507_03982/SyndeticallyProximal.lean)) |
| Theorem 4.5 (L378–385) | `not_hasUniformFGShadowing_univ_piecewiseSyndetic_of_not_dense`, `not_hasMetricFGShadowing_univ_piecewiseSyndetic_of_not_dense` ([`SyndeticallyProximal.lean`](Papers/arxiv_2507_03982/SyndeticallyProximal.lean)) |

## Formalization Notes

All headline results of `arXiv:2507.03982v1` — Proposition 2.4, Proposition 3.2,
Theorem 3.3, Lemmas 3.4–3.6, Lemma 3.10,
Theorem 3.11, Lemma 3.12, Proposition 4.2, Lemma 4.3,
Theorem 4.4, and Theorem 4.5 — hold unconditionally
as stated.

The intermediate chain-component statements — **Definition 3.7**, **Lemma 3.8**, and **Lemma 3.9**
(`Draft_7.tex:258–278`, `arXiv:2507.03982v1`) — require two natural
qualifications under the paper's standing assumptions ($X$ a nonempty compact uniform space, even
compact Hausdorff metric, and $f : X \to X$ continuous and surjective):

1. **Chains restricted to $\mathrm{CR}(f)$ (and clopenness in the subspace topology on
   $\mathrm{CR}(f)$)**: Definition 3.7 (`Draft_7.tex:258–260`) writes $x \sim_D y$ via an ambient
   $D$-chain in $X$, whereas the induction step in Lemma 3.8 (`Draft_7.tex:269`) and Lemma 3.9
   (`Draft_7.tex:277`) use $D$-chains contained completely in $\mathrm{CR}(f)$ (matching Oprocha,
   *Ergodic Theory Dynam. Systems* **36** (2016), Lemma 3.5). Allowing ambient intermediate points
   breaks symmetry even for open symmetric metric entourages: on $X = [0, 1]$ with $f(t) = t^2$
   ($\mathrm{CR}(f) = \{0, 1\}$) and $D = \{(u, v) \mid |u - v| < 1/4\}$, $1$ reaches $0$ while $0$
   cannot reach $1$, formalized under standard Lean axioms in
   `Papers.arxiv_2507_03982.not_symmetric_ambientChainRel_unitInterval_sq`.
2. **Symmetry of the entourage $D$**: In a general uniform space, supersets of entourages need not
   be symmetric (`Draft_7.tex:149, 155`). On $X = \mathrm{Bool}$ with the discrete uniformity and
   $f = \mathrm{id}$ ($\mathrm{CR}(f) = X$), the asymmetric entourage
   $D = \{(\mathrm{false}, \mathrm{false}), (\mathrm{true}, \mathrm{true}), (\mathrm{false}, \mathrm{true})\}$
   breaks symmetry of internal $\mathrm{CR}(f)$-chains, formalized under standard Lean axioms in
   `Papers.arxiv_2507_03982.not_symmetric_chainRecurrentRel_bool_id`.

Sharp repairs and all downstream results are proved in [`ChainComponents.lean`](Papers/arxiv_2507_03982/ChainComponents.lean)
and [`ThickShadowing.lean`](Papers/arxiv_2507_03982/ThickShadowing.lean):
- For any compact Hausdorff uniform space and symmetric entourage $D \in \mathscr{U}$:
  `Papers.arxiv_2507_03982.equivalence_chainRecurrentRel_of_t2Space_isSymm`,
  `Papers.arxiv_2507_03982.isClopen_chainRecurrentClass_of_t2Space_isSymm`,
  `Papers.arxiv_2507_03982.finite_chainRecurrentClasses_of_t2Space_isSymm`, and
  `Papers.arxiv_2507_03982.exists_pos_gcd_closedChainLengthsInCR_on_class_of_t2Space_isSymm`.
- For any compact uniform space and open symmetric entourage $D \in \mathscr{U}$:
  `Papers.arxiv_2507_03982.equivalence_chainRecurrentRel_of_isOpen_isSymm`,
  `Papers.arxiv_2507_03982.isClopen_chainRecurrentClass_of_isOpen_isSymm`,
  `Papers.arxiv_2507_03982.finite_chainRecurrentClasses_of_isOpen_isSymm`, and
  `Papers.arxiv_2507_03982.exists_pos_gcd_closedChainLengthsInCR_on_class_of_isOpen_isSymm`.
- For **every** entourage $D \in \mathscr{U}$ without symmetry, openness, or Hausdorff assumptions,
  mutual chain-reachability `Papers.arxiv_2507_03982.MutualChainRecurrentRel` yields finitely many
  clopen components with uniform period gcd
  (`Papers.arxiv_2507_03982.equivalence_mutualChainRecurrentRel`,
  `Papers.arxiv_2507_03982.isClopen_mutualChainRecurrentClass`,
  `Papers.arxiv_2507_03982.finite_mutualChainRecurrentClasses`,
  `Papers.arxiv_2507_03982.exists_pos_gcd_closedChainLengthsInCR_on_mutualClass`), allowing
  Lemma 3.10, Theorem 3.11, and Theorem 3.3 to hold unconditionally.

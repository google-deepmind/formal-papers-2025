# Attraction of the Core and the Cohesion Flow (`arXiv:2507.02918v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2507_02918`) of Dylan Laplace Mermoud's paper *"Attraction of the core and the cohesion flow"*.

## Formalization Notes

The notes below record the four statement discrepancies identified while formalizing Dylan Laplace Mermoud, *"Attraction of the core and the cohesion flow"* (`arXiv:2507.02918v1`, `main.tex`). Each item is paired with a repaired Lean formalization and a formal counterexample on genuine cooperative TU game and flow carriers in [ErrataCounterexamples.lean](Papers/arxiv_2507_02918/ErrataCounterexamples.lean).

1. **Missing topological closure in the definition of the $\omega$-limit set** (`main.tex`, Section 2.2, line 220)
   - *Source text*: $\Lambda^+(x) = \bigcap_{t \in \mathbb{R}} \gamma^+_{\gamma_x(t)}$.
   - *Discrepancy*: The topological closure of each forward semi-orbit is omitted. Along any trajectory that approaches a limit point without reaching it in finite time, the unclosed intersection $\bigcap_{t \in \mathbb{R}} \gamma^+_{\gamma_x(t)}$ is empty, preventing $\omega$-limit sets from being nonempty or closed as required in Definition 2 (Auslander, Bhatia, and Seibert, 1964).
   - *Formalized counterexample*: `erratum_omegaLimit_without_closure_counterexample` constructs the normalized balanced 2-player zero game $v \equiv 0$ on $N = \mathrm{Fin}\ 2$ starting at $x = (1, -1) \notin C(v)$. The explicit cohesion curve is $\gamma_x(t) = e^{-t/2} x$, for which $\bigcap_{t \in \mathbb{R}} \gamma^+_{\gamma_x(t)} = \emptyset$, whereas the closed $\omega$-limit set is $\{0\}$.
   - *Repaired formalization*: `omegaLimitSet ϕ x` in [LyapunovAttractor.lean](Papers/arxiv_2507_02918/LyapunovAttractor.lean) takes `⋂ t : ℝ, closure (Flow.forwardOrbit ϕ (ϕ t x))` and is proved equal to Mathlib's `omegaLimit atTop ϕ {x}` (`omegaLimitSet_eq_omegaLimit`).

2. **Balancedness hypothesis omitted in the zero-set characterization of the cohesion field** (`main.tex`, Section 4, Proposition 3 / `\label{prop: core-invariant}`, line 388; proof in Appendix A, lines 581–587)
   - *Source text*: "For any game $(N, v)$, we have $C(v) = \{x \in X \mid \varphi(x) = 0\}$."
   - *Discrepancy*: While $C(v) \subseteq \{x \in X \mid \varphi(x) = 0\}$ holds for every TU game, the reverse inclusion in Appendix A invokes Grabisch–Sudhölter Lemma 8.1 (`\label{prop: feasible-unbalanced}`, line 576), which explicitly assumes that $(N, v)$ is balanced. For unbalanced games, contradictory positive excesses from distinct coalitions can cancel in $\varphi(x)$, creating equilibria outside the core even when $C(v) = \emptyset$.
   - *Formalized counterexample*: `erratum_prop3_unbalanced_counterexample` exhibits the normalized 2-player unbalanced game on $N = \mathrm{Fin}\ 2$ with $v(\{0\}) = v(\{1\}) = 1$ and $v(\{0, 1\}) = 0$, where $C(v) = \emptyset$ and $0 \notin C(v)$, yet $\varphi(0) = \eta^{\{0\}} + \eta^{\{1\}} = 0$.
   - *Repaired formalization*: [CohesionFlow.lean](Papers/arxiv_2507_02918/CohesionFlow.lean) formalizes the unconditional inclusion `coreSet_subset_cohesionField_zero` for all games and the full equality `coreSet_eq_cohesionField_zero` under `IsBalancedGame v` and `v (grandCoalition N) = 0`.

3. **Empty collection edge case in the projected balancing characterization** (`main.tex`, Appendix A, Proposition 4 / `\label{prop: balanced-zero}`, line 558)
   - *Source text*: "A collection of coalitions $\mathcal{B} \subseteq \mathcal{N}$ is balanced if and only if there exists a set of positive numbers $\{\theta_S \mid S \in \mathcal{B}\}$ such that $\sum_{S \in \mathcal{B}} \theta_S \eta^S = 0_{\mathbb{R}^N}$."
   - *Discrepancy*: The reverse direction requires $\mathcal{B} \neq \emptyset$. For $\mathcal{B} = \emptyset$, the positivity condition on $\{\theta_S \mid S \in \emptyset\}$ holds vacuously and the empty sum $\sum_{S \in \emptyset} \theta_S \eta^S = 0$ vanishes, yet $\emptyset$ cannot satisfy $\sum_{S \in \emptyset} \lambda_S \mathbf{1}^S = \mathbf{1}^N$ because $N$ is nonempty. (In the Appendix A proof, line 570 deduces $\alpha > 0$ from positivity of all $\theta_S$, which implicitly needs at least one coalition $S \in \mathcal{B}$.)
   - *Formalized counterexample*: `erratum_prop4_empty_collection_counterexample` verifies that positive weights exist vacuously on $\emptyset \subseteq \mathcal{N}$ with zero projected sum, while `¬ IsBalancedCollection ∅`.
   - *Repaired formalization*: `isBalancedCollection_iff_exists_pos_weights_sum_eq_zero` in [Preliminaries.lean](Papers/arxiv_2507_02918/Preliminaries.lean) includes the explicit hypothesis `hℬ : ℬ.Nonempty`.

4. **Strict inclusion $K \subsetneq E$ in uniform unboundedness fails when $|N| = 1$** (`main.tex`, Appendix C, Definition 9 at line 640 citing Bhatia [1967, Definition 3.4], and Lemma 5 / `\label{lemma: uniformly-unbounded}` at line 644)
   - *Source text*: Definition 9 asks for a compact *proper* subset $K \subsetneq N$ (with $N \subseteq X$, here $E = X$) such that $V(x) \ge \alpha$ for $x \notin K$, and Lemma 5 states that $\vartheta$ is uniformly unbounded without restricting $|N|$.
   - *Discrepancy*: Definition 1 allows $|N| = 1$, for which the preimputation subspace $X = \{x \in \mathbb{R}^N \mid \sum_i x_i = 0\} = \{0\}$ is a singleton. Since $\vartheta(0) = 0$ in any normalized 1-player game ($v(\{0\}) = 0$), taking $\alpha = 1$ forces $0 \in K$, leaving no proper subset $K \subsetneq X$.
   - *Formalized counterexample*: `erratum_def9_singleton_players_counterexample` verifies on $N = \mathrm{Fin}\ 1$, $v \equiv 0$ (which is normalized and balanced) that `¬ IsUniformlyUnboundedStrictOn (dissatisfaction v) Set.univ`.
   - *Repaired formalization*: [Dissatisfaction.lean](Papers/arxiv_2507_02918/Dissatisfaction.lean) formalizes the standard non-strict uniform unboundedness predicate `IsUniformlyUnboundedOn` ($K \subseteq E$) for all nonempty finite $N$ (`isUniformlyUnboundedOn_dissatisfaction`), as well as the literal strict-inclusion version `IsUniformlyUnboundedStrictOn` ($K \subsetneq E$) under `[Nontrivial N]` (`|N| ≥ 2`, `isUniformlyUnboundedStrictOn_dissatisfaction`).

## Source & Attribution

- **Title**: *Attraction of the core and the cohesion flow*
- **Author(s)**: Dylan Laplace Mermoud
- **Copyright**: Copyright © 2025 Dylan Laplace Mermoud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02918 (`arXiv:2507.02918v1`); arXiv econ.TH (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target source version**: `arXiv:2507.02918v1` (`main.tex`, the latest version on record).
- **Axioms**: Every definition, theorem, lemma, proposition, example, and counterexample in all modules of `Papers.arxiv_2507_02918` is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external megatheorem axioms. This includes the full proof of the $C^1$ Converse Lyapunov Theorem (`exists_strictLyapunov_of_isGlobalAttractor`) via locally Lipschitz integral Lyapunov functions, convolution mollification, smooth partitions of unity, and flat-at-zero $C^1$ rescaling, as well as the Bondareva–Shapley theorem (`isBalancedGame_iff_coreSet_nonempty`).
- **Source statement repairs**: Four minor statement discrepancies in `arXiv:2507.02918v1` are resolved with explicit domain/balancedness/closure/nonemptiness conditions alongside formal Lean counterexamples on genuine TU game and flow carriers in `ErrataCounterexamples.lean` and `## Formalization Notes`.

## Canonical Shared Carriers & Upstream Reuse

- **Cooperative games & core**: `coreSet v` is bridged directly to `GameTheory.InCore` (`PaperLib.Optimization.GameTheory.Bargaining`) via `mem_coreSet_iff_inCore` (for $v(N) = 0$) and `mem_coreSet_normalizeGame_iff` (general translation correspondence for `normalizeGame v`).
- **LP / Fourier–Motzkin duality**: `isBalancedGame_iff_coreSet_nonempty` invokes `Matrix.exists_mulVec_le_iff_not_exists_dual` (`PaperLib.Optimization.IntegerProgramming.Basic`).
- **Continuous-time flows & $\omega$-limit sets**: `cohesionFlow v` is constructed as a `Flow ℝ (Preimputation N)` (`Mathlib.Dynamics.Flow`) via `TauCeti.flowOfLipschitz` (`TauCeti.Dynamics.Flow.OfLipschitz`), using `TauCeti.hasDerivAt_flowOfLipschitz`, `TauCeti.eq_flowOfLipschitz`, `TauCeti.forall_flowOfLipschitz_eq_self_iff`, and `TauCeti.lipschitzWith_flowOfLipschitz`, plus `Flow.exists_forall_exists_mem_Ioo_apply_mem` (`TauCeti.Dynamics.Flow.Basic`). `omegaLimitSet` is proved equivalent to Mathlib's `omegaLimit atTop ϕ {x}` (`Mathlib.Dynamics.OmegaLimit`) using `TauCeti.setOf_mapClusterPt_atTop_eq_iInter` and `Flow.mapClusterPt_atTop_flow` (`TauCeti.Topology.OmegaLimit`).
- **Calculus & Euclidean space**: `Preimputation N` is modeled as a linear subspace of `EuclideanSpace ℝ N`, with `HasGradientAt` / `gradient` (`Mathlib.Analysis.Calculus.Gradient.Basic`) and normalized `ContDiffBump` convolutions.

## Module Layout

| Module | Contents |
|:--- |:--- |
| [Preliminaries.lean](Papers/arxiv_2507_02918/Preliminaries.lean) | TU games, `Coalition N`, `Preimputation N`, $\eta^S$ orthogonal projection properties, `excess`, `coreSet`, `epsCoreSet` compactness & convexity, `normalizeGame`, regions & feasible collections, balanced collections, Grabisch–Sudhölter lemma, Bondareva–Shapley theorem |
| [Dissatisfaction.lean](Papers/arxiv_2507_02918/Dissatisfaction.lean) | Dissatisfaction scalar field `dissatisfaction` ($\vartheta$), core zero-level set, outvoting monotonicity, 3-player game `exampleGame`, uniform unboundedness (`IsUniformlyUnboundedOn` & `IsUniformlyUnboundedStrictOn`) |
| [CohesionFlow.lean](Papers/arxiv_2507_02918/CohesionFlow.lean) | Cohesion vector field `cohesionField` ($\varphi$), piecewise-affine form, `exampleGame` calculation, global Lipschitzness, potential identity $\varphi = -\nabla \vartheta$, core equilibrium characterization, global Cauchy–Lipschitz theorem, `cohesionFlow`, unique `cohesionCurve`s, core invariance |
| [LyapunovAttractor.lean](Papers/arxiv_2507_02918/LyapunovAttractor.lean) | Lie derivative `lieDeriv`, `omegaLimitSet`, Auslander–Bhatia–Seibert `IsAttractor`, `realmOfAttraction`, `IsGlobalAttractor`, `IsMinimalGlobalAttractor`, `IsStrictLyapunov`, `isStrictLyapunov_dissatisfaction`, Lyapunov sufficiency, global attraction & unique minimality of `coreSet v` |
| [LocallyLipschitzLyapunov.lean](Papers/arxiv_2507_02918/LocallyLipschitzLyapunov.lean) | Locally Lipschitz integral Lyapunov function `W` and normalized bump-function convolution estimates |
| [ConverseLyapunov.lean](Papers/arxiv_2507_02918/ConverseLyapunov.lean) | Smooth partition-of-unity gluing on $M^c$, flat-at-zero $C^1$ rescaling, Converse Lyapunov theorem, full attractor equivalence |
| [ErrataCounterexamples.lean](Papers/arxiv_2507_02918/ErrataCounterexamples.lean) | Four counterexamples corresponding to the items in `## Formalization Notes` |
| [../arxiv-2507.02918.lean](Papers/arxiv_2507_02918/) | Top-level module re-exporting all seven submodules |

## Source-to-Lean Correspondence

| Compiled TeX Item (`main.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Sec. 2.1, Def. 1 (L141–148): TU game $(N, v)$, $\mathcal{N}$ | `Coalition`, `grandCoalition` | Nonempty finite `N` with `Coalition N := {S : Finset N // S.Nonempty}` |
| Sec. 2.1 (L150–187): WLOG $v(N)=0$, $X$, $\eta^S$, $e_S$, $C(v)$, $\phi(x)$, feasible collections, regions | `preimputationSubspace`, `Preimputation`, `normalizeGame`, `isBalancedGame_normalizeGame_iff`, `mem_coreSet_iff_inCore`, `mem_coreSet_normalizeGame_iff`, `coalitionDirection`, `starProjection_indicatorVec_eq_coalitionDirection`, `inner_coalitionDirection_eq_coalitionPayoff`, `coalitionPayoff_eq_iff_of_norm_eq`, `excess`, `coreSet`, `aggrievedCoalitions`, `IsFeasibleCollection`, `regionSetoid`, `finite_regionQuotient`, `finite_setOf_isFeasibleCollection` | Remark 1 ($\dim X = n - 1$) proved as `finrank_preimputationSubspace`; minor typo `e_S(v) ≤ 0` at L181 read as `e_S(x) ≤ 0`, `S = \phi(x)` at L187 read as `\mathcal{F} = \phi(x)` |
| Sec. 2.2 (L189–241), Def. 2 (L227–235): forward semi-orbit, $\Lambda^+(x)$, attractor, invariant set, realm, global attractor | `omegaLimitSet`, `omegaLimitSet_eq_omegaLimit`, `IsAttractor`, `realmOfAttraction`, `IsGlobalAttractor`, `IsMinimalGlobalAttractor` | Topological closures restored in `omegaLimitSet` (see `## Formalization Notes`); minor typo `\nabla_x f` at L202 read as `\nabla_x g` |
| Sec. 3, Eq. (L260–265): dissatisfaction field $\vartheta$ | `dissatisfaction`, `dissatisfaction_eq_sum_aggrieved`, `dissatisfaction_nonneg`, `continuous_dissatisfaction` | Smoothness ($C^1$) proved in `contDiff_dissatisfaction` |
| Sec. 3, Example 1 (L268–283) & `ext-img1.pdf` | `exampleGame`, `examplePreimputation`, `dissatisfaction_examplePreimputation`, `mem_coreSet_exampleGame_iff`, `isBalancedGame_exampleGame` | Visually cross-checked against `ext-img1.pdf` (hexagonal core $[-3,3]^3 \cap X$ and level sets of $\vartheta$) |
| Sec. 3, Prop. 1 (L293–295): outvoting monotonicity | `DominatesVia`, `OutvotesVia`, `Outvotes`, `aggrievedCoalitions_subset_of_outvotes`, `dissatisfaction_le_of_outvotes` | Monotonicity $x \succ y \implies \vartheta(x) \le \vartheta(y)$ |
| Sec. 3, Prop. 2 (`\label{prop: alt-def-core}`, L307–309) | `mem_coreSet_iff_dissatisfaction_eq_zero`, `coreSet_eq_dissatisfaction_zero` | Valid for all games |
| Sec. 4, Def. 3 (L335–343): cohesion field $\varphi$ | `cohesionField`, `cohesionField_eq_sum_univ`, `regionMatrix`, `regionBias`, `cohesionField_eq_neg_regionMatrix_add_regionBias`, `cohesionField_eqOn_region`, `lipschitzWith_cohesionField`, `cohesionField_eq_neg_gradient_dissatisfaction`, `contDiff_dissatisfaction` | Piecewise-affine on regions, globally Lipschitz, $\varphi = -\nabla \vartheta$ |
| Sec. 4, Example 2 (L347–365) & `ext-img2.pdf` | `cohesionField_examplePreimputation` | Matches vector $(2, 1, -3)$ at $x = (-4, -3, 7)$ and inward vector field plotted in `ext-img2.pdf` |
| Sec. 4, Prop. 3 (`\label{prop: core-invariant}`, L387–389) | `cohesionField_eq_zero_of_mem_coreSet`, `coreSet_subset_cohesionField_zero`, `mem_coreSet_iff_cohesionField_eq_zero`, `coreSet_eq_cohesionField_zero` | `C(v) ⊆ {x | φ(x) = 0}` unconditional; equality requires balancedness (see `## Formalization Notes`) |
| Sec. 4, Def. 4 (L401–407) & Thm. 1 (`\label{th: unicity-cohesion-curve}`, L411–413) | `IsCohesionCurve`, `cohesionFlow`, `cohesionCurve`, `existsUnique_cohesionCurve`, `forall_cohesionFlow_eq_self_of_mem_coreSet`, `isInvariant_coreSet_cohesionFlow` | Global existence & uniqueness via `TauCeti.flowOfLipschitz` |
| Sec. 4, Def. 5 (L437–445) & Def. 6 (`\label{def: lyapunov}`, L449–455) | `lieDeriv`, `hasDerivAt_comp_flow_of_contDiff`, `IsStrictLyapunovOn`, `IsStrictLyapunov`, `isStrictLyapunovOn_univ_iff` | Lie derivative and strict Lyapunov functions |
| Sec. 4, Lemma 2 (`\label{lemma: dissatisfaction-lyapunov}`, L463–465) | `lieDeriv_dissatisfaction`, `isStrictLyapunov_dissatisfaction` | Note: L464 writes "bargaining field" as a typo for "cohesion field" |
| Sec. 4, Thm. 3 (`\label{th: main-theorem}`, L477–479) | `isGlobalAttractor_coreSet`, `coreSet_subset_of_isGlobalAttractor`, `isMinimalGlobalAttractor_coreSet`, `eq_coreSet_of_isMinimalGlobalAttractor`, `eq_coreSet_of_isAttractor`, `eq_coreSet_of_isGlobalAttractor`, `not_isAttractor_of_ssubset_coreSet` | Unique minimal global attractor (and unique invariant attractor) of `cohesionFlow v` |
| App. A, Def. 7 (L551–553), Prop. 4 (`\label{prop: balanced-zero}`, L557–559), Prop. 5 (`\label{prop: feasible-unbalanced}`, L575–577) | `IsBalancedCollection`, `IsUnbalancedCollection`, `isBalancedCollection_iff_exists_pos_weights_sum_eq_zero`, `IsBalancedGame`, `aggrievedCoalitions_nonempty_unbalanced_of_notMem_coreSet`, `isBalancedGame_iff_coreSet_nonempty` | Prop. 4 requires nonempty $\mathcal{B}$ (see `## Formalization Notes`) |
| App. B, Def. 8 (L603–608) & Thm. 4 (`\label{th: cauchy-lipschitz}`, L610–616) | `LipschitzWith`, `existsUnique_globalODE_of_lipschitzWith` | Minor codomain typo $\mathbb{R}^N$ for $\mathbb{R}^d$ in L611; proved over any real Banach space `H` |
| App. C, Def. 9 (L639–641), Lemma 5 (`\label{lemma: uniformly-unbounded}`, L643–645), $\varepsilon$-cores (L648–652) | `IsUniformlyUnboundedOn`, `IsUniformlyUnboundedStrictOn`, `epsCoreSet`, `convex_epsCoreSet`, `isCompact_epsCoreSet`, `dissatisfaction_gt_half_sq_of_notMem_epsCoreSet`, `isUniformlyUnboundedOn_dissatisfaction`, `isUniformlyUnboundedStrictOn_dissatisfaction` | Strict subset $K \subsetneq X$ requires $|N| \ge 2$ (`[Nontrivial N]`, see `## Formalization Notes`) |
| App. C, Thm. 6 (`\label{th: characterization-global-attractor}`, L657–659) | `isGlobalAttractor_of_isStrictLyapunov`, `exists_strictLyapunov_of_isGlobalAttractor`, `isGlobalAttractor_iff_exists_strictLyapunov`, `isGlobalAttractor_cohesionFlow_iff_exists_strictLyapunov` | Full $C^1$ converse Lyapunov theorem proved under standard Lean axioms |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_02918'
lake exe axioms --module 'Papers.arxiv_2507_02918'
```

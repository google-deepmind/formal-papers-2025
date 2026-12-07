# Distributed Approximation Algorithms for Minimum Dominating Set in Locally Nice Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Distributed Approximation Algorithms for Minimum Dominating Set in Locally Nice Graphs* by Marthe Bonamy, Cyril Gavoille, Timothé Picavet, and Alexandra Wesolek (`arXiv:2507.04960v1`).

All theorems in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external `megatheorem` axioms, and full self-contained proofs of the planar uniform approximation algorithms and bounded-genus asymptotic dimension bounds.

## Source & Attribution

- **Title**: *Distributed Approximation Algorithms for Minimum Dominating Set in Locally Nice Graphs*
- **Author(s)**: Marthe Bonamy, Cyril Gavoille, Timothé Picavet, Alexandra Wesolek
- **Copyright**: © 2025 Marthe Bonamy, Cyril Gavoille, Timothé Picavet, and Alexandra Wesolek
- **Source**: https://arxiv.org/abs/2507.04960 (`arXiv:2507.04960v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Open Conjecture 1 (`Papers.arxiv_2507_04960.conj_planar`, `main.tex:580-582`) is defined strictly as a `Prop` and is not assumed by any theorem.

## Main Results

Every compiled mathematical statement in `main.tex` (`arXiv:2507.04960v1`) is formalized inside `namespace Papers.arxiv_2507_04960`:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2507_04960.*`) | Module | Summary |
| :--- | :--- | :--- | :--- |
| Depth-2 tree `0`-uniform impossibility (`main.tex:299`) | `not_isUniformApprox_zero_of_contains_trees` | `LocalModel.lean` | Any class containing all finite trees has no `0`-uniform `α`-approximation |
| Proposition 1 (`prop:asdim_def`, `main.tex:311-313`) | `prop_asdim_def` | `Defs.lean` | `asdim(C) ≤ d` iff `C` admits a `d`-dimensional control function `f : ℕ → ℕ` |
| Path control function example (`main.tex:317`) | `isControlFunction_pathClass`, `hasAsdimLe_pathClass` | `Defs.lean` | `f(r) = r - 1` is a `1`-dimensional control function for paths (`asdim ≤ 1`) |
| Proposition 2 (`prop:local_approx`, `main.tex:325-327`) | `prop_local_approx`, `prop_local_approx_literal_of_pos`, `counterexample_prop_local_approx_zero_control` | `LocalToGlobal.lean`, `LocalApproxCounterexample.lean` | Sharp local-to-global approximation transfer, literal-radius sufficient condition, and `C_7` counterexample when `f(2k + 2) = 0` (see `## Formalization Notes`) |
| Proposition 3 (`prop:local_approx_w_errors`) & Algorithm 1 (`main.tex:332-359`) | `algoB`, `prop_local_approx_w_errors` | `LocalToGlobal.lean` | Generic algorithm `B` in `T + δ + 2` rounds yielding a `k`-uniform `(α(d + 1) + 1)`-approximation (and `α(d + 1)` when `T`-locally-`C`) |
| Bounded-genus `K_{3,2g+3}` exclusion & `asdim ≤ 2` (`main.tex:240, 363`) | `not_isMinorOf_completeBipartite3_of_hasEulerGenusLe`, `isControlFunction_eulerGenusClass`, `hasAsdimLe_eulerGenusClass` | `AsdimK2p.lean`, `AsdimGenus.lean` | Euler genus-`g` graphs exclude `K_{3,2g+3}` as a minor and satisfy `asdim ≤ 2` with an explicit linear control function |
| Claim 1 (`claim:genus_additivity`, `main.tex:369-379`) | `claim_genus_additivity` | `EulerGenus.lean` | Every connected component of `G[N^2[X]]` in an Euler genus-`g` graph (`g ≥ 1`) has weak diameter `≤ g(2T + 5) - 1 < g(2T + 5)` |
| Proposition 4 (`prop:uniform_planar`, `main.tex:383-385`) | `prop_uniform_planar` | `PlanarSimple.lean` | `5`-round `4`-uniform `302`-approximation `LOCAL` algorithm for planar MDS |
| Euler genus-`g` `906`-approximation (`main.tex:387`) | `cor_genus_906` | `PlanarSimple.lean` | Constant-round `4`-uniform `906`-approximation `LOCAL` algorithm for Euler genus-`g` graphs |
| Observation 1 (`obs:localplanar`, `main.tex:389-391`) | `obs_localplanar` | `PlanarEleven.lean` | For every `ε > 0`, a constant-round `7`-uniform `(11 + ε)`-approximation `LOCAL` algorithm for planar MDS |
| Theorem 1 (`th:bounded_genus`, `main.tex:395-397`) | `th_bounded_genus` | `MainTheorems.lean` | For every `ε > 0` and `g : ℕ`, a constant-round `7`-uniform `(34 + ε)`-approximation `LOCAL` algorithm for Euler genus-`g` graphs |
| Theorem 2 (`th:locally_bounded_genus`, `main.tex:402-404`) | `th_locally_bounded_genus`, `th_locally_bounded_genus_uniform` | `MainTheorems.lean` | For any class `D` of asymptotic dimension `≤ d` that is `r`-locally of Euler genus `≤ g` for `r ≥ r₀`, a constant-round (`7`-uniform) `35(d + 1)`-approximation `LOCAL` algorithm |
| Fact 1 (`fact:dom`, `main.tex:435-437`) | `fact_dom` | `Defs.lean` | Restricting any set dominating `W` to `X ∩ N_G[W]` still dominates `W` |
| Bounded local treewidth remark (`main.tex:262`) | `hasTreewidth_bfsStrip_le` | `LayeredTreewidth.lean` | Every radius-bounded BFS strip in a connected Euler genus-`g` graph has bounded treewidth depending only on width and `g` |
| Conjecture 1 (`conj:planar`, `main.tex:580-582`) | `conj_planar` | `MainTheorems.lean` | Open conjecture stated strictly as a `Prop`: `∀ g, ∃ A, IsApprox A (eulerGenusClass g) 7` |
| Non-degenerate domain witnesses | `witness_eulerGenus_nondegenerate`, `witness_locally_bounded_genus_hypotheses` | `MainTheorems.lean` | Joint satisfiability of hypotheses on `K_4`, `K_{3,3}`, and `eulerGenusClass (g + 1)` |

## Module Structure

Root export module: `Papers/arxiv_2507_04960.lean`.

- `Defs.lean` — Closed balls, neighborhoods, domination, `fact_dom`, `mds`, isomorphism-closed `GraphClass`, `IsHereditary`, `IsLocallyIn`, `errorSet`, graph powers, bounded colorings, asymptotic dimension (`prop_asdim_def`), and the path-class control function.
- `LocalModel.lean` — Deterministic `LOCAL` algorithms built on `Cslib.Distributed.LocalGraph.BroadcastProtocol`, isomorphism invariance, `r`-round locality, uniform approximation, labeled ball gathering, and the depth-2 tree `0`-uniform impossibility (`not_isUniformApprox_zero_of_contains_trees`).
- `LocalToGlobal.lean` — Generic algorithm `algoB`, `prop_local_approx_w_errors`, sharp repaired `prop_local_approx`, and `prop_local_approx_literal_of_pos`.
- `LocalApproxCounterexample.lean` — Counterexample witness on `C_7` for literal Proposition 2 (`prop:local_approx`) when `f(2k + 2) = 0`.
- `FlagMapOps.lean` — Combinatorial embedded maps (`FlagMap` built on `TauCeti.Combinatorics.CombinatorialMap`) and Euler defect monotonicity under edge deletion and contraction.
- `EulerGenus.lean` — Euler genus (`HasEulerGenusLe`), `eulerGenusClass`, `planarClass`, component additivity, minimal simple flag-map embeddings, and Claim 1 (`claim_genus_additivity`).
- `EulerGenusMinor.lean` — Edge contraction, graph minors (`IsMinorOf`), and minor closure of `HasEulerGenusLe`.
- `EulerGenusBounds.lean` — Euler edge bounds, planar 5-degeneracy and 6-colorability, `K_{3,3}` non-planarity, common-neighbor bounds in planar graphs, and explicit embeddings of `K_4` and `K_{3,3}`.
- `FlagMapTriangulate.lean` — Triangulation of connected flag maps without increasing Euler genus.
- `LayeredTreewidth.lean` — Bounded treewidth of BFS strips in bounded Euler genus graphs (`hasTreewidth_bfsStrip_le`).
- `AsdimK2p.lean` — `K_{3,2g+3}` minor exclusion for Euler genus-`g` graphs and bounded colorings of powers of `K_{2,p}`-minor-free graphs.
- `AsdimGenus.lean` — Bounded colorings of powers of `K_{3,p}`-minor-free graphs and linear `2`-dimensional control function for `eulerGenusClass g` (`hasAsdimLe_eulerGenusClass`).
- `PlanarSimple.lean` — `5`-round `1`-uniform `49`-approximation `planarSimpleAlg`, Proposition 4 (`prop:uniform_planar`), and the Euler genus-`g` `906`-approximation (`cor_genus_906`).
- `CoveringLP.lean` — Bounded-degree deterministic local covering LP solver with exact per-vertex local flow (`lpSolve`), `1`-round exact-`11` planar LP rounding (`planar_lp_rounding_bound`), and two-hop planar edge bounds.
- `PlanarElevenPrep.lean` — Planar heavy/light preprocessing hierarchy, bounded-degree LP column/row bounds, and exact parameter choices for `(11 + ε)`.
- `PlanarEleven.lean` — Local ball simulation of the preprocessing + covering LP + rounding pipeline and Observation 1 (`obs_localplanar`).
- `MainTheorems.lean` — Theorem 1 (`th_bounded_genus`), Theorem 2 (`th_locally_bounded_genus` and `th_locally_bounded_genus_uniform`), Conjecture 1 (`conj_planar`), and non-degenerate witnesses.

## Formalization Notes

### Proposition 2 (`prop:local_approx`, `main.tex:325-327`, `arXiv:2507.04960v1`)

Proposition 2 (`prop:local_approx`, `main.tex:325-327`) states that if `A` is a `k`-uniform `α`-approximation `LOCAL` algorithm of round complexity `r ≥ 1` on a hereditary class `C`, and `D` has `d`-dimensional control function `f` and is `(f(2k + 2) + r)`-locally-`C`, then `A` is an `α(d + 1)`-approximation on `D`.

When `f(2k + 2) = 0`, the radius `f(2k + 2) + r = r` does not guarantee that a vertex's `r`-ball contains the `r`-balls of its neighbors, so `A` can fail to produce a dominating set on `D` (and similarly `k + 1 ≤ r` is needed for `N^{k+1}[C]` to sit inside `N^T[v]` when `f(2k + 2)` is small).

- **Counterexample**: `Papers.arxiv_2507_04960.counterexample_prop_local_approx_zero_control` (`LocalApproxCounterexample.lean`), proved under standard Lean axioms, exhibits a hereditary class `C` (graphs on at most `5` vertices not isomorphic to `C_5`), a `2`-round `1`-uniform `5`-approximation `A` on `C`, and the isomorphism closure `D` of `C_7` with `6`-dimensional control function `f ≡ 0` such that `D` is `(f(2 · 1 + 2) + 2)`-locally-`C`, yet `A(C_7) = ∅` fails to dominate `C_7`.
- **Sharp repair**: `Papers.arxiv_2507_04960.prop_local_approx` (`LocalToGlobal.lean`) proves that `A` is a `k`-uniform (hence global) `α(d + 1)`-approximation on `D` whenever `D` is `max (f (2 * k + 2) + max (k + 1) A.rounds) (A.rounds + 1)`-locally-`C`.
- **Literal-radius corollary**: `Papers.arxiv_2507_04960.prop_local_approx_literal_of_pos` (`LocalToGlobal.lean`) verifies the exact literal radius `f(2k + 2) + A.rounds` whenever `1 ≤ f(2k + 2)` and `k + 1 ≤ A.rounds`.
- **Downstream impact**: None — Theorem 2 (`th_locally_bounded_genus`) only requires existence of a sufficiently large locality radius `r₀`, and Theorem 1 (`th_bounded_genus`) uses Proposition 3 (`prop:local_approx_w_errors`, `prop_local_approx_w_errors`), which is proved cleanly at its stated radius `f(2k + 2) + max (k + 1) r + δ + 2`.

## Implementation Notes

- **Upstream reuse**: Deterministic `LOCAL` algorithms are formalized directly over `Cslib.Distributed.LocalGraph.BroadcastProtocol`, combinatorial embedded maps reuse `TauCeti.Combinatorics.CombinatorialMap` (`IsPerfectMatching`, `TwoInvolutionSystem`), and graphs/distances use `Mathlib.Combinatorics.SimpleGraph.*`.
- **Self-contained planar algorithms**: Rather than importing external axioms, both `prop_uniform_planar` (via the `5`-round `1`-uniform `49`-approximation `planarSimpleAlg`, which directly yields both the `4`-uniform `302`-approximation of `prop_uniform_planar` and the `906`-approximation of `cor_genus_906` since `3 · 49 + 1 = 148 ≤ 906`) and `obs_localplanar` (via the deterministic local covering LP solver and exact-`11` planar rounding in `CoveringLP.lean`, `PlanarElevenPrep.lean`, and `PlanarEleven.lean`) are proved completely from scratch under standard Lean axioms.
- **Standalone proofs of background tools**: Euler genus minor closure, `K_{3,2g+3}` minor exclusion, the linear `2`-dimensional control function for Euler genus-`g` graphs (`hasAsdimLe_eulerGenusClass`), and bounded treewidth of BFS strips (`hasTreewidth_bfsStrip_le`) are likewise formalized completely from first principles.

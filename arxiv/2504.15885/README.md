# Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes (`arXiv:2504.15885v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Koppány István Encz, Monaldo Mastrolilli, and Eleonora Vercesi,
*"Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes"* (`arXiv:2504.15885v3`,
*Mathematics of Operations Research*, 2026; extended version of an ICALP 2025 paper).

## Formalization Notes

Six literal claims in `arXiv:2504.15885v3` require side conditions or restriction from `UB` to
`LB`:

1. **Proposition 1 (`knapsack.tex:44`)**: The floor double-sum formula omits integrally assigned
   items at cumulative capacity boundaries (`knapsackProfit_floor_ne_doubleSum_witness`).
2. **Lemma 5 (`js_fptas_proof.tex:22–24`, `proofs_appendix.tex:96–130`)**: Heterogeneous uniform
   speeds under parametric pruning need not admit an extreme point where the longest job is
   fractional (`longestFrac_counterexample`), and Appendix A's single 4-coordinate move may stop on
   an edge without two-slack path pushing (`exists_extremePoint_partialLPMS_of_two_slack_path`).
3. **Lemma 8 (`js_fptas_proof.tex:57–59`)**: On rescaled `scaledUniformProc` instances with
   `u, v ∈ F^{full}_2` strictly below `optMakespan` and identical profiles, `|UB(u) - UB(v)| ≤ iε/n`
   fails under distinct rounding matchings (`similar_lb_ub_counterexample`,
   `similar_lb_ub_counterexample_mem_full`).
4. **Lemma 7 (`js_fptas_proof.tex:49–51`)**: Even on rescaled `scaledUniformProc` instances for
   `v ∈ F^{full}_3` inside `[0, 2]^2`, the unguarded all-node shadow statement fails under
   similarity merging and bound pruning (`i_eps_literal_counterexample`).
5. **Lemma 10 (`js_ptas_m.tex:16–18, 24`) & Lemma 12 (`js_ptas_m.tex:56–61`)**: The `8(1/ε)^{...}`
   grid formula and `m^{f(ε)}` profile bound fail (e.g. at `ε = 1` and `ε = 9/10`), and
   Lemma 12's `UB` ratio bound fails on rescaled `scaledIdentReq` instances with `u, v ∈ F^{full}_2`
   strictly below `optMakespan` for distinct rounding matchings (`equal_lb_ub_counterexample`,
   `equal_lb_ub_counterexample_mem_full`).
6. **Lemma 11 (`js_ptas_m.tex:48–50`) & Theorem 4 (`intro.tex:52–54`)**: Even on rescaled
   `scaledIdentReq` instances for a depth-4 node `c ∈ F^{full}_4` inside `[0, 2(1 + ε)^2]^2`,
   unguarded Lemma 11 fails under equivalence merging and bound pruning
   (`repet_literal_counterexample`); Theorem 4's `2m^{f(ε)+1}/ε` node bound requires `ε ≤ 1` when
   `m = 1` (`eqProf_m_one_eps_gt_two_counterexample`), while holding for all `ε > 0` when `m ≥ 2`.

All statements below refer to Koppány István Encz, Monaldo Mastrolilli, and Eleonora Vercesi,
*"Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes"* (`arXiv:2504.15885v3`),
and all Lean identifiers live in `namespace Papers.arxiv_2504_15885` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 1 — Floor Double-Sum Formula (`knapsack.tex:42–46`, Section 2.1)

- **Source text (`arXiv:2504.15885v3`, `knapsack.tex:44`)**: Writes the profit of the integer
  floor solution $\bm{p} \cdot \lfloor \bm{x}^* \rfloor$ inside the $(m+1)$-approximation display as
  $\sum_{k=1}^m \sum_{j = s_{k-1}+1}^{s_k - 1} p_j$.
- **Note**: When no item overflows the last knapsack ($\sum_{j=1}^n w_j \le \sum_{i=1}^m C_i$)
  or when a prefix weight boundary coincides with a cumulative knapsack capacity
  ($\sum_{l=1}^{s_k - 1} w_l = \sum_{i=1}^k C_i$, so item $s_k$ is assigned integrally to knapsack
  $k + 1$ rather than split across $k$ and $k + 1$), the double sum omits integrally assigned
  items.
- **Counterexample (`KnapsackModel.lean`)**: `knapsackProfit_floor_ne_doubleSum_witness` exhibits
  `m = 2`, `n = 3`, `C = ![1, 1]`, `w = ![1, 1, 1]`, and `p = ![1, 1, 1]`, where
  `knapsackProfit p (floorSol (dantzigGreedySol C w p)) = 2` whereas `dantzigDoubleSumProfit C w p = 1`.
- **Amended formalization (`KnapsackModel.lean`)**: `knapsackProfit_floor_dantzigGreedySol_eq_doubleSum`
  proves the double-sum equality under strict fractional splitting at every knapsack boundary, and
  `knapsackProfit_dantzigRoundedSol_ge` plus `criticalItem_profit_ratio_ge` (Lemma 1) hold
  unconditionally using `floorSol`.

### 2. Lemma 5 — Longest Fractional Job & Appendix A Perturbation (`js_fptas_proof.tex:22–24`, Section 4; `proofs_appendix.tex:96–130`, Appendix A)

- **Source text (`arXiv:2504.15885v3`, `js_fptas_proof.tex:22–24`)**: Claims that for every
  uniform scheduling instance $(\bm{P}, \bm{t})$ with $\bm{P} \in \mathbb{N}^{n \times m}$ and
  minimal feasible integer threshold $T'$, if an extreme point $\bm{x}^*$ of
  $\mathrm{PARTIAL\text{-}LP\text{-}MS}_m(\bm{P}, \bm{t}, T')$ has a fractional job, then some
  extreme point $\hat{\bm{x}}$ of the same polyhedron makes a longest job $j_{\max}$ fractional.
- **Note**:
  1. On heterogeneous uniform machines ($s_i$ not all equal), even when every $p_j / s_i$ is a
     positive integer ($s_i \mid p_j$), a longest job $j_{\max}$ can satisfy $p_{j_{\max}}/s_1 \le T'$
     on a fast machine while violating the parametric pruning bound $p_{j_{\max}}/s_2 > T'$ on a
     slower machine, forcing $x_{j_{\max}, 2} = 0$ and $x_{j_{\max}, 1} = 1$ in every feasible point
     of $\mathrm{PARTIAL\text{-}LP\text{-}MS}_m(\bm{P}, \bm{t}, T')$.
  2. In Appendix A (`proofs_appendix.tex:96–130`), when $j_{\max}$ is integrally assigned to a
     slack machine in an isolated component of $G(\bm{x}^*)$ while the chosen fractional job's
     component also has a slack machine, the single 4-coordinate move can halt on an edge instead of
     an extreme point, requiring flow pushing along the unique path connecting two slack machines.
- **Counterexample (`UniformLongestFrac.lean`)**: `longestFrac_counterexample` constructs
  `p = ![2, 2, 4]`, `s = ![2, 1]`, `t = ![0, 0]`, `T' = 3`, and extreme point
  `xStar = ![![0, 1], ![1 / 2, 1 / 2], ![1, 0]]`, satisfying $s_i \mid p_j$ and `(fracJobs xStar).Nonempty`,
  yet every point of `partialLPMS P tR 3` fixes the unique longest job `2` integrally.
- **Amended formalization (`UniformVertexChar.lean`, `UniformLongestFrac.lean`, `UniformSchedulingProfile.lean`)**:
  Two-slack path pushing is proved in `exists_extremePoint_partialLPMS_of_two_slack_path` and
  `exists_extremePoint_unprunedLPMS_of_two_slack_path`, and the longest-fractional-job pivot holds
  whenever $j_{\max}$ is allowed on every machine (`exists_extremePoint_longest_frac_of_allowed`),
  on equal-speed machines (`exists_extremePoint_longest_frac_identical`), or in `unprunedLPMS`
  (`exists_extremePoint_longest_frac_unpruned`, lifted to subproblem infima in
  `exists_extremePoint_subproblem_longest_frac`).

### 3. Lemma 8 — Upper-Bound Similarity Inequality (`js_fptas_proof.tex:57–59`, Section 4)

- **Source text (`arXiv:2504.15885v3`, `js_fptas_proof.tex:57–59`)**: Asserts that if
  $u, v \in F^{\text{full}}_i$ satisfy $u \sim_{i\varepsilon} v$, then both
  $|LB(u) - LB(v)| \le \frac{i\varepsilon}{n}$ and $|UB(u) - UB(v)| \le \frac{i\varepsilon}{n}$.
- **Note**: Even on a rescaled instance `scaledUniformProc p s` where $u, v \in F^{\text{full}}_2$
  are strictly unpruned ($LB(u), LB(v) < \mathrm{OPT}$, so neither is pruned by any incumbent) and
  share the identical overhead vector $\Pi(u) = \Pi(v)$ (so $u \sim_{i\varepsilon} v$ for every
  $\varepsilon \ge 0$), an extreme point of their common LP can admit distinct valid
  Lenstra–Shmoys–Tardos matchings yielding rounded integer schedules with different makespans,
  violating $|UB(u) - UB(v)| \le \frac{i\varepsilon}{n}$ for small $\varepsilon$.
- **Counterexamples (`UniformSchedulingProfile.lean`, `UniformSchedulingCounterexamples.lean`)**:
  - `similar_lb_ub_counterexample` constructs the rescaled uniform instance (`n = 5`, `m = 2`,
    `p = ![6, 6, 4, 3, 3]`, `s = ![1, 1]`, root LP bound `T₀ = 11`, depth `i = 2`,
    `u = [(1, 1), (0, 0)]`, `v = [(1, 0), (0, 1)]`) where two valid matchings on the same vertex
    yield makespans `13 / 11` and `12 / 11`, exceeding `(2 : ℝ) * ε / 5` for every `0 ≤ ε < 5 / 22`.
  - `similar_lb_ub_counterexample_mem_full` certifies on the exact same `scaledUniformProc p s`
    instance that `u, v ∈ F^{full}_2` (`simProfFullNodes`), both have `lb = 1 < 12 / 11 = optMakespan`,
    and both satisfy `overhead i ≤ 2`.
- **Amended formalization (`UniformSchedulingProfile.lean`)**: Theorem 3 uses only the `LB`
  inequality, proved in `abs_partialRealLB_sub_le_of_simProfile` and
  `abs_subproblemLB_div_sub_le_of_simProfile`.

### 4. Lemma 7 — Unguarded Similarity-Shadow Claim (`js_fptas_proof.tex:49–51`, Section 4)

- **Source text (`arXiv:2504.15885v3`, `js_fptas_proof.tex:49–51`)**: States without restriction
  that for every $0 < i \le n$ and every $v \in F^{\text{full}}_i$, there exists
  $u \in F^{\text{sim-prof}}_i$ with $u \sim_{i\varepsilon} v$.
- **Note**: Even on a rescaled uniform instance `scaledUniformProc p s` and for a depth-$i$
  node $v \in F^{\text{full}}_i$ with all overhead coordinates inside $[0, 2]$, merging
  $\varepsilon$-similar nodes at depth $2$ can discard a lower-LB child (`[(1, 0), (0, 1)]` with
  `lb = 1`) in favor of a higher-LB $\varepsilon$-similar representative (`[(1, 0), (0, 0)]` with
  `lb = 25/21`) that is immediately pruned against the incumbent (`lub ≤ 65/63`), leaving the
  depth-3 descendant $v = [(2, 0), (1, 0), (0, 1)] \in F^{\text{full}}_3$ (which itself has
  `lb = 1 < 65/63 = optMakespan`) with no $3\varepsilon$-similar shadow in $F^{\text{sim-prof}}_3$.
- **Counterexample (`UniformSchedulingCounterexamples.lean`)**: `i_eps_literal_counterexample`
  constructs the rescaled uniform instance `p = ![8, 7, 5, 1]`, `s = ![3, 2]`, `ε = 1 / 2`,
  `P' = scaledUniformProc p s`, proving `0 < partialRealLB P₀ 0` (`= 21 / 5`), `P' j i ≤ 1`,
  `v = mkSimNode P' p [(2, 0), (1, 0), (0, 1)] ∈ simProfFullNodes P' p 3`, `v.lb = 1 < 65 / 63 = optMakespan P' 0`,
  `∀ k, v.overhead k ≤ 2`, and that for both `breadthFirst` and `bestFirst`,
  `(runSimProfUnstopped strategy (1 / 2) P' p ...).seen 3 = []` (so no node in `F^{sim-prof}_3`
  is `3ε`-similar to `v`).
- **Amended formalization (`UniformSchedulingFPTAS.lean`)**: `exists_simProf_shadow_along_opt` and
  `exists_simProf_unstopped_shadow` track a concrete optimal schedule $\sigma_{\mathrm{opt}}$ (whose
  prefix overheads stay in $[0, 2]^m \subseteq [0, 2(1+\varepsilon)^2]^m$), showing that along
  any run either an expanded $i\varepsilon$-similar shadow exists or $LUB \le T_{\mathrm{opt}} + \varepsilon$
  (or active $LLB \le T_{\mathrm{opt}} + \varepsilon$), which implies `simProfBBWith_approx`.

### 5. Lemma 10 & Lemma 12 — Geometric Grid Bound, Profile Count, and `UB` Ratio (`js_ptas_m.tex:16–24, 56–61`, Section 5)

- **Source text (`arXiv:2504.15885v3`, `js_ptas_m.tex:16–24, 56–61`)**:
  1. Lemma 10 claims at most $f(\varepsilon) = 8 \cdot (1/\varepsilon)^{\log_{1+\varepsilon}(2(1+\varepsilon)^2/\varepsilon)}$
     distinct rounded completion-time values in $[0, 2(1+\varepsilon)^2]$, and the following
     paragraph (`js_ptas_m.tex:24`) claims at most $m^{f(\varepsilon)}$ distinct profiles.
  2. Lemma 12 claims both $\frac{1}{1+\varepsilon} \le \frac{LB(u)}{LB(v)} \le 1+\varepsilon$ and
     $\frac{1}{1+\varepsilon} \le \frac{UB(u)}{UB(v)} \le 1+\varepsilon$ whenever $u \simeq_\varepsilon v$.
- **Discrepancies**:
  1. At $\varepsilon = 1$, $f(1) = 8$, whereas $\{0, 1, \dots, 8\}$ yields $9$ distinct rounded loads;
     even restricting strictly to positive loads at $\varepsilon = 9/10 < 1$, we have
     $f(9/10) < 12$ while `roundedLoadSetPos (9 / 10)` contains at least $15$ values (since
     rounding the exponent cap to an integer adds $+1$ and unreduced base coefficients depend on
     $2(1+\varepsilon)^2/\varepsilon$ rather than $8$). Moreover, each machine count $c_r(S) \in \{0, \dots, m\}$
     takes $m + 1$ values rather than $m$.
  2. Even on a rescaled instance `scaledIdentReq p` with $u, v \in F^{\text{full}}_2$ strictly
     below `optMakespan` and $u \simeq_\varepsilon v$, distinct rounding matchings on the same
     vertex yield a counterexample to Lemma 12's `UB` ratio inequality.
- **Counterexamples (`IdenticalSchedulingProfile.lean`, `IdenticalSchedulingCounterexamples.lean`)**:
  - `varepsilonGrid_counterexample_one` (at $\varepsilon = 1$: `sourceGridFormula 1 = 8 < 9 ≤ (roundedLoadSet 1).ncard`)
    and `varepsilonGrid_counterexample_nine_tenths` (at $\varepsilon = 9 / 10$:
    `sourceGridFormula (9 / 10) < 12` vs `15 ≤ (roundedLoadSetPos (9 / 10)).ncard`).
  - `equal_lb_ub_counterexample` (`n = 5`, `m = 2`, `pNat = ![6, 6, 4, 3, 3]`, root LP bound
    `T₀ = 11`, `ε = 1 / 20`, `u = [(1, 1), (0, 0)]`, `v = [(1, 0), (0, 1)]`, where two valid
    matchings give `UB₁ = 13 / 11` and `UB₂ = 12 / 11`, violating `(1 + 1 / 20) * UB₂ ≥ UB₁`).
  - `equal_lb_ub_counterexample_mem_full` certifies on the exact same `scaledIdentReq p` instance
    that `optMakespan P' 0 = 12 / 11`, both depth-1 ancestors `[(0, 0)]`, `[(0, 1)]` and both
    depth-2 nodes `u = [(1, 1), (0, 0)]`, `v = [(1, 0), (0, 1)]` have `lb < 12 / 11 = optMakespan`,
    and `u, v` satisfy `roundedProfile i ≤ 2 * (1 + ε)^2` for all `i : Fin 2` (and `runEqProfFull_step_expand`
    places `u, v ∈ (runEqProfFull strategy (1 / 20) p' ...).seen 2` for both search strategies).
- **Amended formalization (`IdenticalSchedulingProfile.lean`)**: `card_identRoundedValues_le` bounds
  the rounded grid by `identGridValBound ε = (geomMultCap ε) ^ (geomExpCap ε)`,
  `card_non_profileEquiv_le` gives `(m + 1) ^ (identRoundedValues ε).card` (bounded by
  `m ^ (2 * (identRoundedValues ε).card)` for `2 ≤ m` in `card_non_profileEquiv_le_pow_two`), and
  `subproblemRealLB_le_mul_of_profileEquiv` establishes the `(1 + ε)` `LB` transfer needed by
  Theorem 4.

### 6. Lemma 11 & Theorem 4 — Shadow Pruning and `m = 1, ε > 2` Bound (`js_ptas_m.tex:48–50`, Section 5; `intro.tex:52–54`, Section 1)

- **Source text (`arXiv:2504.15885v3`, `js_ptas_m.tex:48–50` and `intro.tex:52–54`)**:
  1. Lemma 11 claims every depth-$i$ node ($0 < i \le d$) of $F^{\text{full}}_{\le d}$ has an
     $\varepsilon$-equivalent witness in $F^{\text{eq-prof}}_i$.
  2. Theorem 4 states the node-count bound $\frac{2 m^{f(\varepsilon)+1}}{\varepsilon}$ for every
     fixed $\varepsilon > 0$.
- **Discrepancies**:
  1. Even on a rescaled instance `scaledIdentReq p` for a depth-4 node $c \in F^{\text{full}}_4$
     whose rounded profile stays inside $[0, 2(1+\varepsilon)^2]^m$, merging $\varepsilon$-equivalent
     nodes at depth 3 can drop a surviving branch (`[(j2, 0), (1, 1), (0, 0)]` with `lb = 1`) in
     favor of a worse-LB $\varepsilon$-equivalent representative (`[(j2, 1), (1, 1), (0, 0)]` with
     `lb = 1`) whose only distinct-profile child `c11` has `lb = 1 < 136/135 = OPT` (after `u0`
     sets `lub = 136/135` at depth 2 and `c00` is pruned by bound), leaving
     $c = c_{11} \in F^{\text{full}}_4$ with no $\varepsilon$-equivalent witness in
     $F^{\text{eq-prof}}_4$.
  2. When $m = 1$ and $\varepsilon > 2$, processing even the root node yields `processedNodes = 1`,
     exceeding $2 \cdot 1^{k+1} / \varepsilon = 2 / \varepsilon$.
- **Counterexamples (`IdenticalSchedulingCounterexamples.lean`, `IdenticalSchedulingPTAS.lean`)**:
  - `repet_literal_counterexample` (`m = 2`, `n = 6`, `p = ![35, 33, 17, 17, 17, 16]`, root LP
    bound `135 / 2`, `ε = 1 / 4`, `p' = scaledIdentReq p`) proves `0 < partialRealLB P₀ 0`,
    `optMakespan P' 0 = 136 / 135`, and exhibits a depth-4 node `c ∈ full.seen 4`
    (`c.fixedList.length = 4`, `c.lb < 136 / 135`, `∀ i, c.roundedProfile i ≤ 2 * (1 + ε)^2`)
    such that for every `strategy`, `∀ w ∈ pruned.seen 4, ¬ ProfileEquiv ε w.roundedProfile c.roundedProfile`
    (with `pruned.seen 4 ⊆ [c01]`).
  - `eqProf_m_one_eps_gt_two_counterexample` (`m = 1`, `ε = 3`, `processedNodes = 1 > 2 / 3`).
- **Amended formalization (`IdenticalSchedulingPTAS.lean`)**: `exists_eqProf_shadow_along_opt` and
  `exists_eqProfLoop_shadow_along_opt` prove shadow existence along an optimal big-job schedule
  prefix; `eqProfBBWith_processedNodes_le` proves `2 * m ^ (eqBoundExp ε + 1) / ε` for all `m ≥ 1`
  when `0 < ε ≤ 1`, `eqProfBBWith_processedNodes_le_of_two_le` proves it for all `ε > 0` when
  `2 ≤ m`, and `eqProfBBWith_approx` / `eqProfBB_approx` establish the `(1 + ε)^2`-approximation
  guarantee for all `m ≥ 1` and `ε > 0`.

## Source & Attribution

- **Title**: *Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes*
- **Author(s)**: Koppány István Encz, Monaldo Mastrolilli, Eleonora Vercesi
- **Copyright**: Copyright © 2026 Koppány István Encz, Monaldo Mastrolilli, Eleonora Vercesi
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15885 (`arXiv:2504.15885v3`);
  *Mathematics of Operations Research*, 2026.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  documentation are an AI-generated mathematical formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2504_15885`, re-exported via
`Papers/arxiv_2504_15885.lean`, and build on canonical `Mathlib` convex/polyhedral, graph, and
finite-combinatorics APIs together with `PaperLib.Optimization.FractionalKnapsack.Basic` for
surrogate fractional knapsack optimality. Every theorem and counterexample compiles under standard
Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Formalized mathematical scope**: All mathematical definitions, algorithms (`Algorithm 1` and
  `Algorithm 2`), main theorems (`Theorems 1–4`), propositions (`Propositions 1–3`), lemmas
  (`Lemmas 1–12`, including Appendix B's Lemma 9), the Section 2.2 left-turn constant remark, and
  the Section 4 pivot/profile examples across Sections 1–5, Section 7, and Appendices A–B.
- **Non-formalized empirical content**: Section 6 (`comp_exp.tex`) and Appendix C
  (`comp_exp_2.tex`, Figures 4–8) report empirical runtime and optimality-gap experiments rather
  than mathematical theorems and are outside theorem formalization scope.
- **Repaired source discrepancies (6 items)**: Six statement or hypothesis discrepancies identified
  during formalization are proved false in their literal unguarded form via explicit rescaled
  counterexamples and proved in sharp/amended form sufficient for all four main theorems
  (`Theorems 1–4`); see [Formalization Notes](#formalization-notes) for full details.

## Module Structure and Source Correspondence

1. **Multi-Knapsack PTAS (`Section 2`, `Algorithm 2`)**:
   - `Papers/arxiv_2504_15885/KnapsackModel.lean`: Multi-knapsack IP/LP (`IsIntKnapsackSol`,
     `IsFracKnapsackSol`), surrogate LP equivalence (`IsSurrogateSol`), Dantzig greedy solution
     (`dantzigGreedySol`), Proposition 1 (`knapsackProfit_dantzigRoundedSol_ge`, plus literal floor
     double-sum counterexample `knapsackProfit_floor_ne_doubleSum_witness` and strict-splitting
     repair `knapsackProfit_floor_dantzigGreedySol_eq_doubleSum`), and Lemma 1
     (`criticalItem_profit_ratio_ge`).
   - `Papers/arxiv_2504_15885/KnapsackBBNode.lean`: Unit-profit item ordering (`sortedKnapItems`),
     subproblem nodes (`KnapNode`, `mkKnapNode`), consistency, and child invariants.
   - `Papers/arxiv_2504_15885/KnapsackBBState.lean`: Best-first queue (`popBestNode`), state
     machine `knapBB` (`A^{knap}_α`), termination, integer feasibility (`knapBB_isIntKnapsackSol`),
     and `α`-approximation (`knapBB_approx`).
   - `Papers/arxiv_2504_15885/KnapsackBB.lean`: Lemma 3 (`knapPath_fraction_lb`), Lemma 2 and the
     Section 2.2 remark (`knapLeftTurnBound`, `knapBB_leftTurns_le`), Theorem 1 polynomial node
     bounds (`knapBB_processedNodes_le`, `knapBB_processedNodes_le_of_pos`), and benchmark witness
     `benchmark_knapBB_witness`.

2. **Unrelated Machine Scheduling EPTAS (`Section 3`, `Section 7`, `Algorithm 1`)**:
   - `Papers/arxiv_2504_15885/SchedulingPolytope.lean`: Definition 1 (`partialLPMS`,
     `allowedPairs`), Lemma 4 Lenstra–Shmoys–Tardos vertex sparsity and matching rounding
     (`card_fracJobs_le`, `exists_lstRounding_of_extremePoint`), Proposition 2 binary-search
     2-approximation (`binarySearch_two_approx_opt`), and `benchmark_witness_nonempty`.
   - `Papers/arxiv_2504_15885/UnrelatedSchedulingLP.lean`: Minimum processing time rounding
     (`minProcTime`, `minProcRounding`, `makespan_minProcRounding_le`) and subproblem LP lower
     bounds (`subproblemLB`, `sum_minProcTime_le_mul_lb`, `subproblemLB_child_le`).
   - `Papers/arxiv_2504_15885/UnrelatedSchedulingState.lean`: Parametric best-first and
     breadth-first branch-and-bound state machines `unrelBB` (`A^{unrel}_ε`) and `unrelBFSBB`
     (`A^{BFS-unrel}_ε`) with `(1 + ε)`-approximation (`unrelBB_approx`, `unrelBFSBB_approx`).
   - `Papers/arxiv_2504_15885/UnrelatedSchedulingBB.lean`: Theorem 2 (`unrelBB_processedNodes_le`),
     Proposition 3 (`unrelBFSBB_processedNodes_le`), and `benchmark_unrelBB_witness`.

3. **Uniform Machine Scheduling FPTAS (`Section 4`, `Appendix A`, `Appendix B`)**:
   - `Papers/arxiv_2504_15885/UniformVertexChar.lean`: Uniform processing matrix `uniformMatrix`,
     unpruned polytope `unprunedLPMS`, signed bipartite walk flows (`walkFlow`), Lemma 6 vertex
     characterization (`mem_extremePoints_partialLPMS_iff_uniform`,
     `mem_extremePoints_unprunedLPMS_iff_uniform`), and two-slack path pushing
     (`exists_extremePoint_partialLPMS_of_two_slack_path`).
   - `Papers/arxiv_2504_15885/UniformLongestFrac.lean`: Heterogeneous-speed counterexample to
     literal Lemma 5 (`longestFrac_counterexample`) and repaired longest-fractional-job pivot
     theorems (`exists_extremePoint_longest_frac_of_allowed`,
     `exists_extremePoint_longest_frac_identical`, `exists_extremePoint_longest_frac_unpruned`).
   - `Papers/arxiv_2504_15885/UniformSchedulingProfile.lean`: Rescaled LP normalization,
     $\varepsilon$-similar profiles (`SimProfile`), grid packing bound (`gridCardBound`,
     `card_pairwise_not_simProfile_le`), amended Lemma 8 (`abs_partialRealLB_sub_le_of_simProfile`),
     rescaled Lemma 8 `UB` counterexample (`similar_lb_ub_counterexample`), and Appendix B Lemma 9
     single-knapsack pivot monotonicity (`singleKnapPivot_mono`, `singleKnapPivot_mono_witness`).
   - `Papers/arxiv_2504_15885/UniformSchedulingFPTASState.lean`: Deterministic longest-unfixed-job
     branching, similarity-and-box filtered state machine `simProfBBWith` / `simProfBB`
     (`A^{sim-prof}_ε`), and invariants.
   - `Papers/arxiv_2504_15885/UniformSchedulingCounterexamples.lean`: Rescaled `scaledUniformProc`
     literal counterexamples to Lemma 7 (`i_eps_literal_counterexample`, showing a depth-3 node
     `v ∈ F^{full}_3` inside `[0, 2]^2` with no `3ε`-similar shadow in `F^{sim-prof}_3` under both
     search strategies) and Lemma 8 (`similar_lb_ub_counterexample_mem_full`, certifying
     `u, v ∈ F^{full}_2` strictly below `optMakespan` with identical profiles).
   - `Papers/arxiv_2504_15885/UniformSchedulingFPTAS.lean`: Theorem 3 node-count bounds
     (`simProfBBWith_processedNodes_le`, `simProfBB_processedNodes_le`), repaired optimal-path
     shadow invariants for Lemma 7 (`exists_simProf_shadow_along_opt`,
     `exists_simProf_unstopped_shadow`), Theorem 3 `(1 + ε)^2`-approximation
     (`simProfBBWith_approx`, `simProfBB_approx`, `simProfBB_approx_nat`), Section 4 pivot/profile
     examples (`unrelPivot_counterexample`, `same_profile_diff_fixedJobs_example`), and
     `benchmark_simProfBB_witness`.

4. **Identical Machine Scheduling PTAS (`Section 5`)**:
   - `Papers/arxiv_2504_15885/IdenticalSchedulingProfile.lean`: Big vs. small jobs, geometric
     rounding (`geomRound`, `geomRoundLoad`), Lemma 10 counterexamples
     (`varepsilonGrid_counterexample_one`, `varepsilonGrid_counterexample_nine_tenths`) and
     repaired finite grid/profile bounds (`identGridValBound`, `card_identRoundedValues_le`,
     `card_non_profileEquiv_le`, `card_non_profileEquiv_le_pow_two`), equivalence relation
     `ProfileEquiv`, and amended Lemma 12 (`subproblemRealLB_le_mul_of_profileEquiv`) plus its
     rescaled `UB` counterexample (`equal_lb_ub_counterexample`).
   - `Papers/arxiv_2504_15885/IdenticalSchedulingPTASState.lean`: Rescaled identical-machine state
     machine `eqProfBBWith` / `eqProfBB` (`A^{eq-prof}_ε`) and small-job bound
     `mkEqNode_ub_le_lb_add_eps`.
   - `Papers/arxiv_2504_15885/IdenticalSchedulingCounterexamples.lean`: Full tree `runEqProfFull`
     (`F^{full}_{\le d}`) and rescaled `scaledIdentReq` literal counterexamples to Lemma 11
     (`repet_literal_counterexample`, exhibiting a depth-4 node `c ∈ full.seen 4` inside
     `[0, 2(1 + ε)^2]^2` with `c.lb < 136/135 = optMakespan` and no `ε`-equivalent witness in
     `pruned.seen 4` under both search strategies) and Lemma 12 (`equal_lb_ub_counterexample_mem_full`,
     certifying `u, v` and their depth-1 ancestors lie strictly below `optMakespan = 12/11` inside
     `[0, 2(1 + ε)^2]^2`).
   - `Papers/arxiv_2504_15885/IdenticalSchedulingPTAS.lean`: Big-job bound `card_bigJobsFinset_le`,
     Theorem 4 node-count bounds (`eqProfBBWith_processedNodes_le`,
     `eqProfBBWith_processedNodes_le_of_two_le`, `eqProfBB_processedNodes_le`) and `m = 1`, `ε > 2`
     counterexample (`eqProf_m_one_eps_gt_two_counterexample`), amended Lemma 11 shadow
     (`exists_eqProf_shadow_along_opt`), Theorem 4 `(1 + ε)^2`-approximation (`eqProfBBWith_approx`,
     `eqProfBB_approx`), and witness `benchmarkIdentP_witness`.

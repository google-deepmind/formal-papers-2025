# Online Computation of Normalized Substring Complexity (`arXiv:2510.16454`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Gregory Kucherov and Yakov Nekrich, *Online computation
of normalized substring complexity*, `arXiv:2510.16454` (2025).

Every compiled definition, lemma, theorem, corollary, invariant, algorithm, example, and figure in
`main.tex` is formalized in `namespace Papers.arxiv_2510_16454`
and proved unconditionally on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
including full worst-case and amortized atomic-step complexity certificates for all online data
structures in Section 5. Three minor typos in the source preprint (`main.tex:172`, `main.tex:387`,
and `main.tex:426`) are documented collegially in [Formalization Notes](#formalization-notes) with
compiling disproof theorems and sharp repairs.

## Source & Attribution

- **Title**: *Online computation of normalized substring complexity*
- **Author(s)**: Gregory Kucherov, Yakov Nekrich
- **Copyright**: Copyright © 2025 Gregory Kucherov, Yakov Nekrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16454 (`arXiv:2510.16454`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Upstream Reuse

All modules live under `Papers/arxiv-2510.16454/` (`namespace Papers.arxiv_2510_16454`) and are
exported via [`Papers/arxiv-2510.16454.lean`](Papers/arxiv_2510_16454/).

### Upstream Libraries Reused

- **`Mathlib`**: `convexHull ℝ` (`Mathlib.Analysis.Convex.Hull`), `Real.logb`
  (`Mathlib.Analysis.SpecialFunctions.Log.Base`), `Real.exp` bounds, `Finset` / `Fintype` /
  `LinearOrder` infrastructure.
- **`Cslib` & `CslibFrontier`**:
  - `CslibFrontier.DataStructure.StateTransition.Resource`
    (`Cslib.DataStructure.StateTransitionSpec`, `Execution`, `StateTransitionImpl`, `Bound`) —
    used to certify exact worst-case atomic-step bounds for `theorem_brewer_deque_hull`,
    `theorem_online_alpha_worst_case`, and `theorem_worst_case_delta`.
  - `CslibFrontier.DataStructure.StateTransition.Amortized` (`Cslib.DataStructure.Amortized`) —
    used to certify the potential-based amortized bound `theorem_runtime_amortized`.
  - `CslibFrontier.Foundations.Data.List.CommonPrefix` (`List.lcpLen`) — used in `PullbackBound`
    and `CpaCore`.
  - `CslibFrontier.Algorithms.Lean.SuffixArray.Basic` — used in `CpaCore` for lexicographic
    ordering of reversed prefixes.

### Modules

| Module | Role |
|---|---|
| `Defs` | Core definitions: $c_w$, $\delta(w)$, $\widetilde{k}_w$, special substrings, $\alpha$, $\beta$, $L$, $R$ |
| `ComplexityBounds` | Lemma 1, Theorem 1 (+ `main.tex:172` disproof), argmax Corollary, Examples 1 & 2, Figure 1 |
| `OnlineUpdate` | Lemmas 2, 3, and 4, border evolution, Algorithm `update` (`runUpdate_correct`) |
| `LeafTreeEntropy`, `TwoTreePareto`, `PullbackBound` | Heavy-light two-tree Pareto proof of Theorem 2 ($\sum \alpha_i \le 5 n \log_2 n + 4 n$) |
| `ConvexHull` | Lemma 5, Lemma `lemma:shift1` (+ `main.tex:426` disproof), upper-chain & bridge geometry |
| `HullTree`, `HullBridge`, `BgMerge`, `HullStack`, `RebalJob`, `DequeHull` | Persistent AVL hulls, de-amortized background merges, and Theorem `thm:brewer` |
| `CpaCore`, `PingPongTree`..`PingPongState`, `OrderMaintAux`, `FixedOM`, `FixedOMStep`, `OrderMaintenance`, `CharAvl`, `BwtAvl`, `OnlineAlpha` | Worst-case $O(\log n)$ order maintenance (Dietz–Sleator / Bender et al.), BWT/LCP AVL trees, and Section 5.1 Theorem |
| `AmortizedOnline` | Section 5.3 Op (ii) `main.tex:387` disproof, repaired Invariants 1 & 2, and Theorem `theor:runtime` |
| `LazyCountTree`, `WorstCaseOnline` | Lazy range-add AVL tree $\mathcal{T}_c$, Overmars–van Leeuwen tree $\mathcal{T}$, Lemma `lemma:op-worstcase`, and Theorem `thm:worst-case` |
| `Witnesses` | Unconditional non-degenerate intended-domain joint-hypothesis witnesses |

## Fidelity Table

Every compiled definition, claim, invariant, algorithm, example, and figure in
`main.tex` (`arXiv:2510.16454`) is accounted for below.

| Source label (`file:line`) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|---|---|---|---|---|---|---|
| §2 Defs (`main.tex:131–133`) | `substrCount`, `normSubstrComplexity`, `IsMaxComplexityLen` | Source: finite word $w \in \Sigma^n$, $1 \le k \le n$. Lean: `[DecidableEq α] (w : List α) (k : ℕ)`. | `substrCount w k` is the cardinality of distinct length-$k$ substrings; `normSubstrComplexity w` is $\max_{1 \le k \le n} c_w[k]/k$ (totalized to $0$ on `[]`); `IsMaxComplexityLen w k` characterizes $\widetilde{k}_w$. | `substrAt`, `substrSet`, `Finset.sup'` | Genuine `List α`/`Finset` carriers; totalization guarded by `1 ≤ w.length`. | Exact |
| Lemma 1 (`lemma1`, `main.tex:134–148`) | `lemma1_normSubstrComplexity_le` | Source: alphabet size $\sigma \ge 2$, word length $n = |w| > 3$. Lean: `[DecidableEq α] [Fintype α] (w : List α) (hσ : 2 ≤ Fintype.card α) (hw : 3 < w.length)`. | $\delta(w) \le n / \log_\sigma n$. Lean proves exact `normSubstrComplexity w ≤ (w.length : ℝ) / Real.logb (Fintype.card α : ℝ) (w.length : ℝ)`. | `normSubstrComplexity`, `Real.logb`, `Fintype.card` | Exact hypotheses matching source; non-degenerate witness in `Witnesses.lean`. | Exact |
| §3 Defs (`main.tex:157–160`) | `IsRightSpecial`, `IsLeftSpecial`, `IsBispecial`, `alpha`, `beta`, `leftBorder`, `rightBorder` | Source: non-empty word $w$ of length $n$. Lean: `[DecidableEq α] (w : List α)`. | Right/left/bispeciality via `rightExts`/`leftExts` card $\ge 2$; $\alpha(w)$ shortest unique suffix; $\beta(w)$ shortest length with no right-special substring; $R = \max(\alpha, \beta)$, $L$ minimum plateau length. | `substrSet`, `rightExts`, `leftExts`, `Finset.min'` | Direct finite-combinatorics definitions; no proxy predicates. | Exact |
| Example 1 (`ex1`, `main.tex:162–165`) | `example1_abaabbabbab` | Concrete word $w = \mathsf{abaabbabbab}$ over `Fin 3`. | $\alpha(w) = 6$, $\beta(w) = 3$, $L = 3$, $R = 6$. | `alpha`, `beta`, `leftBorder`, `rightBorder` | Verified directly by kernel `decide` (no `native_decide`). | Exact |
| Theorem 1 (`th1`, `main.tex:168–178`) | `theorem1_substrCount_shape`, `theorem1_literal_le_rightBorder_false` | Source: non-empty word $w$ of length $n$. Lean: `[DecidableEq α] (w : List α) (hw : 1 ≤ w.length)`. | All five items: strictly increasing on $[1..L]$, constant on $[L..R]$ (sharply repaired from literal typo `L ≤ k ≤ R` to `L ≤ k < R`), step-1 decreasing on $[R..n]$ with $c_w[n] = 1$, plus $(L, R)$ relations with $\alpha, \beta$. | `substrCount`, `leftBorder`, `rightBorder`, `alpha`, `beta` | Boundary typo at `main.tex:172` disproved in `theorem1_literal_le_rightBorder_false` and sharply repaired; all dependents proved. | Exact (with source repair) |
| Example 2 (`ex2`, `main.tex:180–183`) | `example2_abaabbabbab_extensions` | Concrete word $w = \mathsf{abaabbabbab}$ and single-letter extensions $w\mathsf{a}, w\mathsf{b}, w\mathsf{c}$ over `Fin 3`. | Verifies full count arrays $c_w, c_{w\mathsf{a}}, c_{w\mathsf{b}}, c_{w\mathsf{c}}$ and all $(\alpha, \beta, L, R)$ values (including the $w\mathsf{b}$ count array where the source prose prints $c_{w\mathsf{c}}$ by typo). | `substrCount`, `alpha`, `beta`, `leftBorder`, `rightBorder` | Verified directly by kernel `decide`. | Exact |
| §3 Corollary (`main.tex:185`) | `corollary_ratio_lt_of_leftBorder_lt`, `corollary_maxComplexityLen_le_leftBorder` | Source: non-empty $w$, argmax $\widetilde{k}_w$. Lean: `hk : IsMaxComplexityLen w k`. | $c_w[k]/k < c_w[L]/L$ for $L < k \le n$, hence $1 \le \widetilde{k}_w \le L(w)$. | `IsMaxComplexityLen`, `leftBorder`, `substrCount` | Derived directly from `theorem1_substrCount_shape`; witnessed in `Witnesses.lean`. | Exact |
| Lemma 2 (`lem1`, `main.tex:192–202`) | `lemma2_append_substrCount` | Source: word $w$, appended letter $a$. Lean: `[DecidableEq α] (w : List α) (a : α)`. | $c_{wa}[k] = c_w[k]$ for $1 \le k < \alpha(wa)$ and $c_{wa}[k] = c_w[k] + 1$ for $\alpha(wa) \le k \le |w| + 1$. | `substrCount`, `alpha` | Exact 1:1 statement with zero extra hypotheses. | Exact |
| Lemma 3 (`lem2`, `main.tex:204–219`) | `lemma3_alpha_append`, `lemma3_border_evolution` | Source: non-empty $w$, letter $a$. Lean: `[DecidableEq α] (w : List α) (a : α) (hw : 1 ≤ w.length)`. | $\alpha(wa) \le \alpha(w) + 1$, either $\alpha(wa) \le L(w) + 1$ or $\alpha(wa) = R(w) + 1$, plus exact update rules for $(L(wa), R(wa))$ in all three cases. | `alpha`, `leftBorder`, `rightBorder` | Exact 1:1 statement; drives all Section 4 and Section 5 proofs. | Exact |
| Algorithm `update` (`main.tex:221–232`) | `updateStep`, `runUpdate`, `runUpdate_correct` | Source: non-empty word $w$, online sequence $\alpha_i$. Lean: `[DecidableEq α] (w : List α) (hw : 1 ≤ w.length)`. | `runUpdate w` maintains array of length $R(w)$ whose $(k-1)$-th entry equals $c_w[k]$ for all $1 \le k \le R(w)$. | `updateStep`, `prefixAlpha`, `substrCount`, `rightBorder` | Exact array implementation (both Op (i) suffix increment and Op (ii) append `c[R]`). | Exact |
| Lemma 4 (`lem:rollbacks`, `main.tex:234–240`) | `lemma4_sum_pullback_distances` | Source: word $w$ of length $n$. Lean: `[DecidableEq α] (w : List α)`. | $\sum \{ \alpha_{i-1} - \alpha_i \mid 2 \le i \le n,\, \alpha_i \le \alpha_{i-1} \} \le n$. | `pullbackSet`, `prefixAlpha` | Exact telescoping sum bound; zero extra hypotheses. | Exact |
| Theorem 2 (`th2`, `main.tex:242–259`) | `theorem2_sum_pullback_alpha_real`, `theorem2_sum_pullback_alpha` | Source: word $w$ of length $n$ ($n \ge 1$ for real $\log_2 n$). Lean: `[DecidableEq α] (w : List α)` (plus `hw : 1 ≤ w.length` in real form). | $\sum_{i \in P(w)} \alpha_i \le 5 n \log_2 n + 4 n$ and $\le 5 n \lfloor \log_2 n \rfloor + 9 n$, establishing $O(n \log n)$ unconditionally. | `pullbackSet`, `prefixAlpha`, `Real.logb`, `List.lcpLen`, `LeafTree`, `paretoSet` | Proved unconditionally on standard Lean axioms via heavy-light two-tree Pareto decomposition (`LeafTreeEntropy`, `TwoTreePareto`, `PullbackBound`) without relying on the sketch at `main.tex:256`. | Exact |
| §5.1 Theorem (`main.tex:287–289`) | `OnlineAlphaState`, `onlineAlphaSpec`, `onlineAlphaExec`, `onlineAlphaImpl`, `onlineAlpha_init_rep`, `theorem_online_alpha_worst_case` | Source: online word $w$ over linearly ordered alphabet $\Sigma$. Lean: `(α : Type*) [LinearOrder α]`. | Computes $\alpha_i = \alpha(w[1..i])$ online at every character append in worst-case `≤ 6050 * Nat.log 2 (w.length + 2) + 49000` atomic steps ($O(\log n)$), certified via `Cslib.DataStructure.Bound`. | `CpaCore`, `OrderMaintenance`, `FixedOM`, `PingPongState`, `BwtAvl`, `CharAvl`, `StateTransitionImpl`, `Bound` | Genuine concrete online data structure with full de-amortized order maintenance (Ping-Pong tree + Pebble Game) and BWT/LCP AVL trees; non-degenerate witness in `Witnesses.lean`. | Exact |
| Lemma 5 (`lem3`, `main.tex:309–315`) | `pointSet`, `IsUpperTangentFrom`, `lemma5_convexHull_tangent` | Source: non-empty word $w$. Lean: `[DecidableEq α] (w : List α) (hw : 1 ≤ w.length)`. | There exists $k' \in [1..R(w)]$ such that $(k', c_w[k'])$ is an upper tangent point from $(0,0)$ to `convexHull ℝ (pointSet w)`, and every such tangent point satisfies $\delta(w) = c_w[k']/k'$. | `convexHull ℝ`, `pointSet`, `IsUpperTangentFrom`, `normSubstrComplexity` | Uses genuine Mathlib `convexHull ℝ`; witnessed in `Witnesses.lean`. | Exact |
| Figure 1 (`fig:1`, `main.tex:316–322`) | `figure1_example` | Concrete 30-character binary word from Figure 1 caption. | Verifies all substring counts $c_w[1..30]$, $L = 6$, $R = 7$, and exact $\delta(w)$ value. | `substrCount`, `leftBorder`, `rightBorder`, `normSubstrComplexity` | Verified directly on the exact 30-bit word from `main.tex:320`. | Exact |
| Theorem `thm:brewer` (`main.tex:342–350`) | `DequeHull`, `dequeHullSpec`, `dequeHullExec`, `dequeHullImpl`, `dequeHull_empty_rep`, `theorem_brewer_deque_hull` | Source: dynamic planar point set with extremal insertions/deletions and tangent queries from $q$ strictly left of all points. Lean: `dequeHullSpec` preconditions (`∀ r ∈ s, p.1 < r.1` / `r.1 < p.1`, non-empty for pops, `∀ r ∈ s, q.1 < r.1` for tangent). | Certified via `Cslib.DataStructure.Bound`: worst-case `≤ 8200` ($O(1)$) atomic steps for `pushFront`/`pushBack`/`popFront`/`popBack`, and `≤ 8 * Nat.log 2 (s.length + 1) + 9` ($O(\log n)$) atomic steps for `tangent`. | `HullTree`, `HullBridge`, `BgMerge`, `HullStack`, `RebalJob`, `StateTransitionImpl`, `Bound` | Full self-contained de-amortized implementation (persistent AVL upper hulls + incremental background merges + two-stack deque rebalancing) with zero axioms; witnessed in `Witnesses.lean`. | Exact |
| Invariants 1 & 2 (`inv1`, `inv2`, `main.tex:375–384`) & Lemmas `lemma:invar`, `lemma:invar2` (`main.tex:398–412`) | `AmortizedState.Invariant1`, `AmortizedState.Invariant2`, `lemma_invar_maintained`, `lemma_invar2_maintained`, `op2_literal_main_tex_387_false` | Source: reachable state of the Section 5.3 algorithm and next character $c$. Lean: `[LinearOrder α] {w : List α} {s : AmortizedState α} (h : s.Inv w) (c : α)`. | Repaired algorithm maintains Invariant 1 (hull stores exact vertical $\Delta$-shift of active interval $[\alpha_i..R_i]$) and Invariant 2 (`val[k]` and `maxval[k]` exact for $1 \le k < \alpha_i$) at every step. | `AmortizedState`, `DequeHull`, `OnlineAlphaState`, `substrCount` | Literal Op (ii) wording at `main.tex:387` disproved under both readings in `op2_literal_main_tex_387_false`; sharp $O(1)$ repair preserves all invariants and downstream runtime bounds. | Exact (with source repair) |
| Lemma `lemma:shift1` (`main.tex:425–434`) | `verticalShift`, `lemma_shift1_vertical_tangent`, `shift1_literal_horizontal_typo_false` | Source: planar set $P$, query point $q$, candidate $p$, shift $d$. Lean: `(P : Set (ℝ × ℝ)) (q p : ℝ × ℝ) (d : ℝ)`. | `IsUpperTangentFrom q P p ↔ IsUpperTangentFrom (q.1, q.2 - d) (verticalShift d P) (p.1, p.2 - d)`. | `convexHull ℝ`, `verticalShift`, `IsUpperTangentFrom` | Literal horizontal-shift typo `(x - d, y)` at `main.tex:426` disproved in `shift1_literal_horizontal_typo_false`; vertical shift `(x, y - d)` proved unconditionally for all $d \in \mathbb{R}$. | Exact (with source repair) |
| Theorem `theor:runtime` (`main.tex:452–455`) | `onlineDeltaSpec`, `amortizedDeltaExec`, `amortizedDeltaImpl`, `amortizedDelta_init_rep`, `theorem_runtime_amortized`, `theorem_runtime_total` | Source: online word $w$ of length $n$ over linearly ordered alphabet $\Sigma$. Lean: `(α : Type*) [LinearOrder α]`, `(w : List α)`. | `Cslib.DataStructure.Amortized` certificate with potential $\Phi(w) = 8202 \cdot \alpha(w)$ and $O(\log n)$ amortized charge `6060 * Nat.log 2 (w.length + 2) + 74000`, plus `theorem_runtime_total` bounding total atomic steps on any length-$n$ word by `n * (6060 * Nat.log 2 (n + 2) + 74000)` ($O(n \log n)$). | `AmortizedState`, `StateTransitionImpl`, `Amortized`, `normSubstrComplexity` | Exact potential method + end-to-end prefix accuracy; witnessed in `Witnesses.lean`. | Exact |
| Lemma `lemma:op-worstcase` (`main.tex:494–499`) | `LazyCountTree`, `KeyHullTree`, `OvLTree`, `WorstCaseHullDS`, `lemma_op_worstcase` | Source: valid paired $(\mathcal{T}_c, \mathcal{T})$ structure over $1..R$ representing $f : [1..R] \to \mathbb{Z}$. Lean: `{R : ℕ} {f : ℕ → ℤ} {ds : WorstCaseHullDS} (hV : ds.Valid R f)`. | Operation (i) (`op1Shift`, suffix $+1$ on $[a..R]$) runs in `≤ 450 * (⌊log₂(R + 2)⌋ + 1)^3`, Operation (ii) (`op2Append`, append $R+1$) runs in `≤ 1350 * (⌊log₂(R + 2)⌋ + 1)^3`, and tangent query from $(0,0)$ (`queryTangent`) runs in `≤ 40 * (⌊log₂(R + 2)⌋ + 1)^2` atomic steps while preserving `Valid`. | `LazyCountTree`, `KeyHullTree`, `OvLTree`, `WorstCaseHullDS`, `HullTree` | Genuine Overmars–van Leeuwen tree $\mathcal{T}$ storing key-only persistent AVL upper hulls with $O(\log n)$ lazy count tree $\mathcal{T}_c$ as $y$-oracle; witnessed in `Witnesses.lean`. | Exact |
| Theorem `thm:worst-case` (`main.tex:502–505`) | `WorstCaseState`, `worstCaseDeltaExec`, `worstCaseDeltaImpl`, `worstCaseDelta_init_rep`, `theorem_worst_case_delta` | Source: online word $w$ over linearly ordered alphabet $\Sigma$. Lean: `(α : Type*) [LinearOrder α]`. | Certified via `Cslib.DataStructure.Bound`: computes $\delta(w[1..i])$ online at every character append in worst-case `≤ 7600 * (Nat.log 2 (w.length + 2) + 1) ^ 3 + 50000` atomic steps ($O(\log^3 n)$). | `WorstCaseState`, `WorstCaseHullDS`, `OnlineAlphaState`, `StateTransitionImpl`, `Bound`, `normSubstrComplexity` | End-to-end verified online implementation with exact output and cubic-logarithmic worst-case step count; witnessed in `Witnesses.lean`. | Exact |

## Formalization Notes

During formalization of `arXiv:2510.16454`, three localized typos in `main.tex` were identified, disproved via public Lean theorems on standard Lean axioms, and sharply repaired so that every downstream theorem holds unconditionally:

1. **Theorem 1(ii) upper-endpoint inequality (`main.tex:172`, `arXiv:2510.16454`)**:
   The printed statement reads `$c_w[k] = c_w[k+1]$ for $L \le k \le R$`. At $k = R < |w|$, part (iii) (`main.tex:173`) simultaneously requires $c_w[R + 1] = c_w[R] - 1$, contradicting equality whenever $R < |w|$ (for example, on the 2-character word `ab` = `[0, 1] : List (Fin 2)`, where $L = R = 1 < 2$, $c_w[1] = 2$, and $c_w[2] = 1 \neq 2$).
   - **Disproof**: `Papers.arxiv_2510_16454.theorem1_literal_le_rightBorder_false` (`ComplexityBounds.lean`).
   - **Sharp repair**: `L ≤ k < R` in `Papers.arxiv_2510_16454.theorem1_substrCount_shape` (matching the intended plateau property `$c_w[L] = c_w[L+1] = \dots = c_w[R]$`).

2. **Section 5.3 Operation (ii) update wording (`main.tex:387`, `arXiv:2510.16454`)**:
   At `main.tex:387`, Operation (ii) ($\alpha_i = R_{i-1} + 1$) is described as retrieving $(R_{i-1}, c[R_{i-1}])$ and inserting $(R_i, c[R_{i-1}])$ into the hull structure, without popping $(R_{i-1}, \nu)$, without subtracting the current shift $\Delta$, and without recording `val[R_{i-1}]` and `maxval[R_{i-1}]`. On the 3-character word `abb` (`[0, 1, 1]`), after reading `ab` we have $\alpha_2 = R_2 = 1$ and $\Delta = 1$; reading the second `b` triggers Operation (ii) with $\alpha_3 = R_3 = 2$:
   - Under reading A (literally inserting `(R_i, c[R_{i-1}]) = (2, 2)`), Lemma `lemma:invar` fails (`2 + Δ = 3 ≠ 2 = c[2]`), Invariant 1 fails (`(1, 1)` remains in the hull outside `[2..2]`), and Invariant 2 fails (`val[1] = 1 ≠ 2 = c[1]/1`).
   - Under reading B (inserting the shifted ordinate `(R_i, ν) = (2, 1)` without popping `(1, 1)` or updating `val`/`maxval`), Invariants 1 and 2 still fail, and on the fourth character `abbc` (`[0, 1, 1, 2]`, pullback $\alpha_4 = 1$) the newly inserted $x$-coordinate $1$ violates the strict-extremity precondition of Theorem `thm:brewer`.
   - **Disproof**: `Papers.arxiv_2510_16454.op2_literal_main_tex_387_false` (`AmortizedOnline.lean`).
   - **Sharp repair**: Whenever Operation (ii) occurs ($\alpha_i = R_{i-1} + 1$), Lemma 3 forces $\alpha_{i-1} = R_{i-1}$, so the active interval $[\alpha_{i-1}..R_{i-1}]$ is a singleton. Popping the unique point $(R_{i-1}, \nu)$, updating `val[R_{i-1}]` and `maxval[R_{i-1}]` from $\nu + \Delta$, and pushing $(R_i, \nu)$ onto the hull preserves Invariants 1 and 2 in $O(1)$ worst-case time (`AmortizedState.step`, `lemma_invar_maintained`, `lemma_invar2_maintained`, `theorem_runtime_amortized`, `theorem_runtime_total`).

3. **Vertical $d$-shift definition typo (`main.tex:426`, `arXiv:2510.16454`)**:
   Line 426 defines the *vertical $d$-shift* of $P$ as sending $(x, y) \mapsto (x - d, y)$ (a horizontal shift), whereas Lemma `lemma:shift1` (`main.tex:432`) and its application (`main.tex:436–438`) use the vertical shift $(x, y) \mapsto (x, y - d)$ matching $q' = (\bar{x}, \bar{y} - d)$ and $p' = (x, y - d)$. Under the literal horizontal formula $(x - d, y)$, Lemma `lemma:shift1` fails already on $P = \{(1, 1), (2, 3)\}$, $q = (0, 0)$, $p = (2, 3)$, $d = 1$.
   - **Disproof**: `Papers.arxiv_2510_16454.shift1_literal_horizontal_typo_false` (`ConvexHull.lean`).
   - **Sharp repair**: `Papers.arxiv_2510_16454.verticalShift` (`(x, y) ↦ (x, y - d)`) in `Papers.arxiv_2510_16454.lemma_shift1_vertical_tangent`.

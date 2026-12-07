# Exploring Word-Representable Temporal Graphs (`arXiv:2502.07496`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exploring Word-Representable Temporal Graphs*
- **Author(s)**: Duncan Adamson
- **Copyright**: Copyright (c) 2025 Duncan Adamson (source notice: `\Copyright{Duncan Adamson}`)
- **Source**: https://arxiv.org/abs/2502.07496 (`arXiv:2502.07496v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes Duncan Adamson, *Exploring Word-Representable Temporal Graphs* (`arXiv:2502.07496`) in Lean 4 (`v4.36.0`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on Mathlib's `SimpleGraph` library and `PaperLib.Combinatorics.SimpleGraph.WordRepresentable` (`SimpleGraph.AlternatesIn`, `SimpleGraph.Represents`, `SimpleGraph.occPos`).

Every compiled definition, structural lemma, and lower-bound theorem (Problem 1, Lemma 1, Corollary 1, Lemmas 3–5, Lemma 7, Theorem 3, and Theorem 4) is formalized and proved faithfully. Seven items in Section 4.1 contain local formula or boundary discrepancies (Observations 1–2, Lemmas 8–9, Corollary 4, and the parity-ordered layer construction underlying Lemmas 10–11 and Corollary 5); for each, we provide both a compiling counterexample to the literal text and a proved sharp repair. Six upper-bound claims in Sections 3 and 4 (Lemma 2, Theorem 1, Corollary 2, Lemma 6, Corollary 3, and Theorem 2) are false as stated under all standing hypotheses; each is disproved unconditionally via a `0-sorry` Lean theorem under standard Lean axioms, paired with standing-hypothesis non-vacuity witnesses.

## Formalization Notes

All notes below pertain to compiled text in `main.tex` (`arXiv:2502.07496`).

1. **Always-connected gap bound and exploration upper bound (Lemma 2 `\label{lem:min_gaps}`, `main.tex:270`, & Theorem 1 `\label{thm:time_complexity_of_exploring_always_connected_graphs}`, `main.tex:286–297`)**:
   The proof of Lemma 2 infers from Corollary 1 that every edge appears at least once in every `δ + 1` consecutive timesteps (`E_t ∪ ... ∪ E_{t + δ}`). Because a vertex `x` can alternate with a high-degree neighbor while a low-degree vertex elsewhere constrains `δ`, propagating `min(d(v_x), d(v_y))` across the graph does not hold: an always-connected temporal graph with minimum degree `δ = 1` can leave an edge inactive for `3` consecutive timesteps, as shown by `Papers.arxiv_2502_07496.not_min_gaps` (6-vertex always-connected instance `minGapsCounterexampleWord`) and `Papers.arxiv_2502_07496.alwaysConnWord_not_min_gaps` (infinite periodic always-connected family `alwaysConnWord`). This invalidates Lemma 2 and yields the periodic always-connected family `alwaysConnWord` (`Papers.arxiv_2502_07496.alwaysConnWord_exploration_lower_bound`, which proves `3 * (m - 1) ≤ W.duration + 6` and thus `135 ≤ W.duration` at `m = 48`), refuting the `2 δ |V|` exploration upper bound of Theorem 1 via `Papers.arxiv_2502_07496.not_always_connected_exploration_bound` (`alwaysConnWord 48 216`, `|V| = 67`, `δ = 1`, lifetime `1944`, uniform multiplicity `1080`, always connected and explorable from every vertex, yet no starting vertex admits exploration within `2 * δ * |V| = 134` timesteps). Standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2502_07496.always_connected_standing_hypotheses_nonvacuous`, and no downstream results are left unformalized.

2. **Lemma 4 middle-term typo (`main.tex:313`)**:
   In Lemma 4, the displayed inequality writes `|π_{x}(w)| - d ≤ |π_{x}(w)| ≤ |π_{x}| + d`, repeating `x` in the middle term instead of `y`; the intended bound `|π_{x}(w)| - d ≤ |π_{y}(w)| ≤ |π_{x}(w)| + d` (derived in the proof at `main.tex:317`) is proved faithfully in `gaps_further` and `gaps_further_wordProj`.

3. **General-graph diameter-window and `O(dn)` exploration upper bound (Corollary 2 `\label{col:everything_in_the_first_d_steps}`, `main.tex:329`; Lemma 6 `\label{lem:general_graphs_waiting_time}`, `main.tex:340`; Corollary 3 `\label{col:general_graphs_waiting_time_full}`, `main.tex:349`; Theorem 2 `\label{thm:exploration_upper_bounds}`, `main.tex:360–376`)**:
   Lemma 5 bounds the occurrence-index offset of any two symbols by `d = dist(v_x, v_y)`, but a repeated hub/core pattern can split `w` into many short duplicate-free factors without encountering a given distant leg, so `d` or `d + 1` consecutive timesteps need not cover all edges. On the subdivided-star ("spider") family `spiderWord K r` of constant diameter `d = 4` and `n = 2 K + 1` vertices, every period has `K + 1` timesteps yet each leg `(leaf i, mid i)` is active in only `2` timesteps per period (`t ≡ 0` and `t ≡ i + 1` mod `K + 1`), forcing `K ^ 2 + 1 = Ω(n^2)` timesteps to explore (`Papers.arxiv_2502_07496.spiderWord_exploration_lower_bound`). This disproves all four claims under all standing hypotheses:
   - Corollary 2: `Papers.arxiv_2502_07496.not_everything_in_first_diam_steps` (on `spiderWord 5 1` with `11` vertices, diameter `d = 4`, and lifetime `7`, edge `(leaf 4, mid 4)` of `U(TG(w))` is inactive across all first `d = 4` timesteps `0, 1, 2, 3`).
   - Lemma 6: `Papers.arxiv_2502_07496.not_general_graphs_waiting_time` (on `spiderWord 7 2` with `15` vertices, diameter `d = 4`, and lifetime `17`, edge `(leaf 0, mid 0)` is active at timestep `t = 1` yet inactive across all `d + 1 = 5` subsequent timesteps `2, 3, 4, 5, 6`).
   - Corollary 3: `Papers.arxiv_2502_07496.not_general_graphs_waiting_time_full` (on `spiderWord 6 2` with `13` vertices, diameter `d = 4`, and lifetime `15`, edge `(leaf 5, mid 5)` of `U(TG(w))` is inactive across all `d + 1 = 5` consecutive timesteps `0, 1, 2, 3, 4`).
   - Theorem 2: `Papers.arxiv_2502_07496.not_exploration_upper_bounds` (`spiderWord 17 143`, `n = 35` vertices, diameter `d = 4`, length `10010 ≥ n(2dn + d) = 9940`, uniform multiplicity `286`, explorable from every vertex, yet no starting vertex admits exploration within `2 * d * n = 280` timesteps via `Papers.arxiv_2502_07496.spiderWord_exploration_lower_bound`, which gives `290 ≤ W.duration` here and `Ω(n^2)` at fixed diameter `d = 4`, refuting both `2 d n` and any `O(d n)` upper bound).
   Standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2502_07496.general_graphs_standing_hypotheses_nonvacuous`, and no downstream results are left unformalized.

4. **Observation 1 stride and parity (`main.tex:385–397`)**:
   The literal formula in `\label{obs:positional_value_of_w_k}` writes `w^k[k' n + ℓ]` and branches on the parity of `k` rather than `ℓ`. Since `|w| = 2 n`, the copy stride is `2 n` and the branch depends on the parity of `ℓ` (`not_obs_positional_value_literal`, repaired in `positional_value_pathWord_pow`).

5. **Lemma 8, Corollary 4, and Lemma 9 timestep formulas (`main.tex:412–441`)**:
   The literal statements of `\label{lem:path_timesteps}`, and `\label{lem:path_timesteps_general}` write `⌊(2n - 5)/4⌋` (giving `0` for `n = 4`), swap the even/odd last start point (`2n - 2` vs. `2n - 1`), and omit the `n ≥ 3` condition needed for `T_k = k(T_1 - 1) + 1`. Counterexamples to the literal expressions are proved in `not_path_timesteps_literal` and `not_path_timesteps_general_literal`; exact formulas (`T_1 = (n + 3) / 2`, last start point `2n - 1` for even `n` and `2n` for odd `n`, and `T_k = k((n + 3) / 2 - 1) + 1` for `n ≥ 3`) are proved in `timestepFactors_pathWord_pow`, `path_timesteps_repaired`, `last_timesteps_repaired`, and `path_timesteps_general_repaired`.

6. **Observation 2 endpoint gap (`main.tex:528–531`)**:
   In `\label{obs:alternating_paths}`, the distance `ξ_2 - ξ_1` between the two occurrences of a symbol in `pathWord n` is `3` for interior vertices (`1 ≤ x < n - 1`), but `2` at both path endpoints `0` and `n - 1` (`not_alternating_paths_endpoints`, repaired in `alternating_paths_interior`).

7. **Section 4.1 layer-word parity rule (`main.tex:522–559`)**:
   In the general lower bound construction, replacing occurrences of layer `j` in `pathWord d` by increasing order at even positions and decreasing order at odd positions (along with literal stray `0`s and index range `1..d` instead of `1..2d`) causes the final layer `d - 1` to appear twice at even positions (`2d - 2` and `2d`), creating clique edges inside the final layer (`not_literal_layer_graph_avoids_fake_edges`). Emitting the first occurrence of every layer in increasing order and the second occurrence in decreasing order (`repairedLayerWord`) resolves this cleanly and yields Lemmas 10–11, Corollary 5, and Theorem 4 for all `1 ≤ d < n` (without needing `d ∣ n`).

## Module Structure & Item Mapping

| Source item (`main.tex:line`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Section 2 definitions (`main.tex:118–198`) | `wordProj`, `wordPow`, `wordGraph`, `timestepFactors`, `startPoints`, `startPoint1`, `TemporalGraph`, `TemporalGraph.IsAlwaysConnected`, `wordTemporalGraph`, `TemporalWalk` | Faithful |
| Problem 1 (`prob:graph_exploration`, `main.tex:138`) | `TemporalGraph.Explorable`, `TemporalGraph.ExplorableWithin` | Faithful |
| Lemma 1 (`lem:gap_between_letters`, `main.tex:252`) | `gap_between_letters_window`, `gap_between_letters_slice`, `gap_between_letters_tail` | Faithful |
| Corollary 1 (`col:gap_between_edges`, `main.tex:263`) | `gap_between_edges` | Faithful |
| Lemma 2 (`lem:min_gaps`, `main.tex:270`) | `not_min_gaps`, `alwaysConnWord_not_min_gaps` | Refuted |
| Theorem 1 (`thm:time_complexity_of_exploring_always_connected_graphs`, `main.tex:286`) | `not_always_connected_exploration_bound` | Refuted |
| Lemma 3 (`lem:gaps_adjacent`, `main.tex:302`) | `gaps_adjacent`, `gaps_adjacent_wordProj` | Faithful |
| Lemma 4 (`lem:gaps_further`, `main.tex:311`) | `gaps_further`, `gaps_further_wordProj` | Faithful (typo noted) |
| Lemma 5 (`lem:gaps_betwixt_symbols`, `main.tex:320`) | `gaps_betwixt_symbols_right`, `gaps_betwixt_symbols_left`, `gaps_betwixt_symbols` | Faithful |
| Corollary 2 (`col:everything_in_the_first_d_steps`, `main.tex:329`) | `not_everything_in_first_diam_steps` | Refuted |
| Lemma 6 (`lem:general_graphs_waiting_time`, `main.tex:340`) | `not_general_graphs_waiting_time` | Refuted |
| Corollary 3 (`col:general_graphs_waiting_time_full`, `main.tex:349`) | `not_general_graphs_waiting_time_full` | Refuted |
| Theorem 2 (`thm:exploration_upper_bounds`, `main.tex:360`) | `not_exploration_upper_bounds` | Refuted |
| Observation 1 (`obs:positional_value_of_w_k`, `main.tex:385`) | `not_obs_positional_value_literal`, `positional_value_pathWord_pow` | Repaired |
| Lemma 7 (`lem:construction_gives_path`, `main.tex:399`) | `wordGraph_pathWord_eq_pathGraph`, `wordGraph_pathWord_pow_eq_pathGraph` | Faithful |
| Lemma 8 (`lem:path_timesteps`, `main.tex:412`) | `not_path_timesteps_literal`, `path_timesteps_repaired` | Repaired |
| Corollary 4 (`col:last_timesteps`, `main.tex:421`) | `not_path_timesteps_literal`, `last_timesteps_repaired` | Repaired |
| Lemma 9 (`lem:path_timesteps_general`, `main.tex:431`) | `not_path_timesteps_general_literal`, `path_timesteps_general_repaired` | Repaired |
| Theorem 3 (`thm:paths_worst_case`, `main.tex:477`) | `paths_worst_case` | Faithful |
| Observation 2 (`obs:alternating_paths`, `main.tex:528`) | `not_alternating_paths_endpoints`, `alternating_paths_interior` | Repaired |
| Lemma 10 (`lem:layer_graph_avoids_fake_edges`, `main.tex:537`) | `not_literal_layer_graph_avoids_fake_edges`, `layer_graph_avoids_fake_edges` | Repaired |
| Lemma 11 (`lem:layer_graph_has_real_edges`, `main.tex:546`) | `layer_graph_has_real_edges` | Repaired |
| Corollary 5 (`col:general_good_edge_behavior`, `main.tex:555`) | `general_good_edge_behavior` | Repaired |
| Theorem 4 (`thm:ultimate_lower_bound`, `main.tex:562`) | `ultimate_lower_bound` | Faithful (generalizes to all `1 ≤ d < n`) |

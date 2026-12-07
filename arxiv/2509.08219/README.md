# Enhancing Sum Capacity via Quantum and No-Signaling Cooperation Between Transmitters

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the results in `arXiv:2509.08219v3`.

## Formalization Notes

Notes on formalization conventions and structural choices relative to `2608_final.tex` (`arXiv:2509.08219v3`):

### 1. Explicit Uniqueness Hypothesis (`huniq`) vs. Definition 3

- **Source location**: `2608_final.tex` (`arXiv:2509.08219v3`), Section III-A (Definition 3, item 2) and Section III-C (Theorem 1 and Proposition 1).
- **Description**: In `arXiv:2509.08219v3`, Definition 3 requires each winning-state subchannel $P^G_{Y_i \mid Q_i}$ of a $G$-game channel to be weakly symmetric with a unique capacity-achieving input distribution. By Lemma 1 (`IsWeaklySymmetric.uniformFintype_mem_optimalInputSet`), the uniform distribution on $\mathcal{Q}_i$ always achieves capacity for a weakly symmetric channel, so uniqueness is equivalent to `optimalInputSet (W.subchannel i) = {PMF.uniformFintype (Q i)}`.
- **Lean convention**: In Lean, the base structure `GameChannel` (`Papers/arxiv_2509_08219/GameChannels.lean`) records weak symmetry of each winning subchannel and supplies uniqueness explicitly as `huniq : ∀ i, optimalInputSet (W.subchannel i) = {PMF.uniformFintype (Q i)}` in the strict classical converse (`GameChannel.coopICSumCapacity_classical_lt_maxWinSumRate`, `GameChannel.coopMACSumCapacity_classical_lt_maxWinSumRate` in `ConverseBounds.lean`) and Theorem 1 (`GameChannel.coopICSumCapacity_classical_lt`, `GameChannel.coopMACSumCapacity_classical_lt` in `SumCapacityEnhancement.lean`). Keeping `huniq` factored out of `GameChannel` is mathematically equivalent for Proposition 1 and Theorem 1, lets the general cooperative converse (`GameChannel.coopICSumCapacity_le_maxWinSumRate`) and achievability (`GameChannel.coopICSumCapacity_eq_maxWinSumRate`) hold without uniqueness, and allows `degenerateCHSHGameChannel` (`ConverseBounds.lean`) to certify in Lean that Definition 3's uniqueness condition is genuinely necessary for strict classical suboptimality: `coopICSumCapacity_classical_degenerateCHSHGameChannel_eq` constructs a $2$-party CHSH channel whose second winning subchannel has singleton output (`Fin 1`, hence non-unique optimal inputs) and proves
  $$\mathcal{C}_s^{\mathrm{C}}\!\left(P^{G_{\mathrm{CHSH}}}\right) = 1 = \sum_{i \in \{0, 1\}} \left(\log_2 |\mathcal{Y}_i| - h_i^w\right)$$
  despite $p_w^{\mathrm{C}}(G_{\mathrm{CHSH}}) = 3/4 < 1$. For all non-degenerate uniform-noise $G$-game channels in Section III-B1 ($0 \le \eta_l < \eta_w \le 1$, $2 \le |\mathcal{Q}_i|$), `optimalInputSet_depolarizingSubchannel_eq_singleton` discharges `huniq` automatically (`uniformNoiseGameChannel_coopICSumCapacity_classical_lt`).

### 2. Explicit Non-Vacuity Assumption `Wset.Nonempty` in Proposition 1

- **Source location**: `2608_final.tex` (`arXiv:2509.08219v3`), Section III-A (Definition 3, item 3) and Section III-C1 (Proposition 1).
- **Description**: Item 3 of Definition 3 quantifies over pairs $x_{[K]} \in \mathcal{W}$ and $\tilde{x}_{[K]} \notin \mathcal{W}$, implicitly assuming the winning set $\mathcal{W}$ is nonempty. The converse bounds in `ConverseBounds.lean` record this explicitly via `hne : Wset.Nonempty` (or `G.winningSet.Nonempty`). In Proposition 2 and Theorem 1 (`SumCapacityEnhancement.lean`), non-emptiness of `G.winningSet` is deduced automatically from the existence of an $r$-winning strategy.

### 3. Scope of Concrete Channel Examples

- **Source location**: `2608_final.tex` (`arXiv:2509.08219v3`), Section III-A (Examples 3–4) and Section III-B (Sections III-B1 and III-B2).
- **Description**: The uniform random noise subchannel (Example 3) and the corresponding parallel uniform-noise $G$-game channel construction (Section III-B1) are fully instantiated (`depolarizingSubchannel`, `uniformNoiseGameChannel`, `noiselessUniformGameChannel`) together with an additional joint-depolarizing MAC benchmark (`yunJointMACChannel`) and the product-input MAC upper bound $\overline{\mathcal{C}_s}$ (`macProductSumCapacity`). The cyclic nearest-neighbor confusion channel (Example 4 / Section III-B2) is not separately instantiated in Lean, though the general Theorem 1 (`GameChannel.coopICSumCapacity_classical_lt`) applies to any weakly symmetric $G$-game channel with unique uniform optimal inputs.

## Source & Attribution

- **Title**: *Enhancing Sum Capacity via Quantum and No-Signaling Cooperation Between Transmitters*
- **Author(s)**: Seung-Hyun Nam, Hyun-Young Park, Jiyoung Yun, Ashutosh Rai, Si-Hyeon Lee, and Joonwoo Bae
- **Copyright**: Copyright © 2026 Seung-Hyun Nam, Hyun-Young Park, Jiyoung Yun, Ashutosh Rai, Si-Hyeon Lee, Joonwoo Bae (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.08219 (`arXiv:2509.08219v3`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers the analytical definitions, lemmas, propositions, and main theorem in Sections II and III of `arXiv:2509.08219v3` (`2608_final.tex`) under standard Lean axioms:

- **Transmitter cooperation hierarchy (`Section II-B`, `Definition 1`)**: classical shared-randomness cooperation $\mathcal{E}^{\mathrm{C}}$, Born-rule POVM quantum cooperation $\mathcal{E}^{\mathrm{Q}}$, and marginal-independent no-signaling cooperation $\mathcal{E}^{\mathrm{NS}}$, proving $\mathcal{E}^{\mathrm{C}} \subsetneq \mathcal{E}^{\mathrm{Q}} \subsetneq \mathcal{E}^{\mathrm{NS}}$.
- **Promise-free $K$-party nonlocal games & pseudo-telepathy (`Section II-C`)**:
  - Two-party CHSH game $G_{\mathrm{CHSH}}$ with $p_w^{\mathrm{C}}(G_{\mathrm{CHSH}}) = 3/4$, Tsirelson's bound $p_w^{\mathrm{Q}}(G_{\mathrm{CHSH}}) = (2 + \sqrt{2})/4$, and the Popescu–Rohrlich box achieving $p_w^{\mathrm{NS}}(G_{\mathrm{CHSH}}) = 1$.
  - Two-party Mermin–Peres magic square game $G_{\mathrm{MS}}$ with $p_w^{\mathrm{C}}(G_{\mathrm{MS}}) = 8/9$ and two-Bell-pair quantum winning strategy achieving $p_w^{\mathrm{Q}}(G_{\mathrm{MS}}) = 1$.
  - Multipartite $K$-party parity game $G_{K\text{-PP}}$ ($K \ge 3$) with $K$-qubit GHZ quantum winning strategy achieving $p_w^{\mathrm{Q}}(G_{K\text{-PP}}) = 1$ and classical maximum winning probability $p_w^{\mathrm{C}}(G_{K\text{-PP}}) = 3/4 + 2^{-(\lceil K/2 \rceil + 1)} < 1$.
- **Weakly symmetric channels and $G$-game channels (`Section II-A` `Remark 1`, `Section III-A` `Definitions 2–3`, `Lemma 1`, `Example 3`, `Section III-B1`)**: closed-form capacity $\log_2 |\mathcal{Y}| - H_2(Y \mid Q = q)$ achieved by the uniform input, $G$-game interference channels factoring into parallel weakly symmetric subchannels on winning tuples with strictly larger conditional entropy off the winning set, uniform-noise depolarizing subchannels and parallel uniform-noise game channels (`Example 3`, `Section III-B1`), and a companion joint-depolarizing MAC benchmark (`yunJointMACChannel`).
- **Sum-capacity converse, achievability, and quantum/no-signaling advantage (`Section III-C`, `Theorem 1`, `Proposition 1`, `Lemma 2`, `Proposition 2`)**:
  - Equivalence of classical cooperation and uncooperative coding ($\mathcal{C}^{\mathrm{C}} = \mathcal{C}$, $\mathcal{C}_s^{\mathrm{C}} = \mathcal{C}_s$; `Lemma 2`).
  - General cooperative converse $\mathcal{C}_s^r(P^G) \le \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$ for $r \in \{\mathrm{C}, \mathrm{Q}, \mathrm{NS}\}$ and strict classical converse $\mathcal{C}_s^{\mathrm{C}}(P^G) < \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$ via compactness attainment of the product-input MAC upper bound $\overline{\mathcal{C}_s}(W)$ (`Proposition 1`).
  - Achievability $\mathcal{C}_s^r(P^G) = \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$ whenever $G$ admits an $r$-winning strategy (`Proposition 2`, `Fig. 5`).
  - Strict sum-capacity enhancement $\mathcal{C}_s^{\mathrm{C}}(P^G) < \mathcal{C}_s^r(P^G)$ for any $r$-pseudo-telepathy game (`Theorem 1`), specialized to parallel uniform-noise game channels and instantiated for every $K \ge 2$ (both DM-ICs and DM-MACs via `Remark 1`).

## Module Structure

| Module | Source Section (`2608_final.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_08219.lean` | Sections I–III | Root module re-exporting all formalization modules |
| `Papers/arxiv_2509_08219/Cooperation.lean` | Section II-B (`Def. 1`) | `CooperationType`, $\mathcal{E}^{\mathrm{C}} \subseteq \mathcal{E}^{\mathrm{Q}} \subseteq \mathcal{E}^{\mathrm{NS}}$, convex-extremal decomposition |
| `Papers/arxiv_2509_08219/NonlocalGames.lean` | Section II-C | `NonlocalGame`, `gameWinProb`, `maxGameWinProb`, deterministic classical attainment, `IsPseudoTelepathyGame` |
| `Papers/arxiv_2509_08219/CHSHGame.lean` | Sections II-B, II-C | CHSH classical value $3/4$, Tsirelson bound $(2+\sqrt{2})/4$, PR box, strict hierarchy $\mathcal{E}^{\mathrm{C}} \subsetneq \mathcal{E}^{\mathrm{Q}} \subsetneq \mathcal{E}^{\mathrm{NS}}$ |
| `Papers/arxiv_2509_08219/PseudoTelepathyGames.lean` | Section II-C | Mermin–Peres magic square game ($p_w^{\mathrm{C}} = 8/9 < p_w^{\mathrm{Q}} = 1$) |
| `Papers/arxiv_2509_08219/ParityGame.lean` | Section II-C | $K$-party parity game ($p_w^{\mathrm{C}} = 3/4 + 2^{-(\lceil K/2 \rceil + 1)} < p_w^{\mathrm{Q}} = 1$ for $K \ge 3$) |
| `Papers/arxiv_2509_08219/GameChannels.lean` | Sections III-A (`Defs. 2–3`, `Lem. 1`, `Ex. 3`), III-B1 | `IsWeaklySymmetric`, capacity $\log_2 |\mathcal{Y}_i| - h_i^w$, `GameChannel`, `uniformNoiseGameChannel`, `yunJointMACChannel` |
| `Papers/arxiv_2509_08219/InterferenceChannels.lean` | Sections II-A (`Rmk. 1`), II-B, III-B1, III-C1 (`Lem. 2`) | DM-IC/DM-MAC block codes, $\mathcal{C}^{\mathrm{C}} = \mathcal{C}$, $\overline{\mathcal{C}_s}$ upper bound, closed-form uniform-noise rates |
| `Papers/arxiv_2509_08219/ConverseBounds.lean` | Section III-C1 (`Prop. 1`) | General and strict classical sum-capacity converses, attainment of $\overline{\mathcal{C}_s}$, `degenerateCHSHGameChannel` |
| `Papers/arxiv_2509_08219/SumCapacityEnhancement.lean` | Section III-C (`Thm. 1`, `Prop. 2`, `Fig. 5`) | `gameCoopBlockEncoder`, achievability $\mathcal{C}_s^r = \sum_i (\log_2 |\mathcal{Y}_i| - h_i^w)$, `Theorem 1`, $K \ge 2$ enhancement |

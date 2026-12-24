# Woodcock's six-face Monty Hall and Sleeping Beauty experiments

This formalizes the [published article of November 23, 2025](https://doi.org/10.3390/math13233758); see [formalization.yaml](formalization.yaml). The results concern its explicit finite models, not independent arguments for what credence a person ought to assign.

## Source & Attribution

Stephen Woodcock, “Let’s Make a Deal: Sleeping Beauty and Monty Hall Are the Same ‘Paradox’”, *Mathematics* **13**(23), 3758 (2025), [DOI](https://doi.org/10.3390/math13233758). The article and its [tables](https://www.mdpi.com/2227-7390/13/23/3758) are © 2025 Stephen Woodcock, distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This is an independent, AI-assisted Lean formalization of the mathematical statements, with changes of notation and explicit qualifications below. No manuscript is redistributed and no author endorsement is implied.

## Source-to-Lean map

All names are in `Papers.woodcock_sleeping_beauty`. `Face` sums over a uniform six-sided die; its Lean indices 0–5 correspond to the source's faces 1–6. `Door` indices 0, 1, 2 are A, B, C. `chance` is the exact conditional probability on a nonempty finite uniform sample; an empty frame returns `none`.

| Passage | Mathematical claim or clarification | Declarations |
|---|---|---|
| Section 2.1, Table 1 | Six distinct prize placements. The host does not open the car or initially chosen door, and favors Monday if both goats are possible. | `prize`, `distinct_placements`, `host_rule` |
| Section 2.2, Table 2 | Renaming car/Monday goat/Tuesday goat to Sunday/Monday/Tuesday preserves both roll and publicly opened door. | `day`, `table_labels`, `revealDay`, `observationEquiv` |
| Sections 1–3 | A uniform roll has equal parity odds. The contestant has three compatible rolls; switching wins in two. In every valid frame the asked parity has chance 1/3; conditioning on whether the contestant chose the car gives 0 or 1/2. | `contestant_frames`, `switching_wins_iff`, `stay_or_switch`, `latent_choice` |
| Section 3, Figure 1 | Contents-only, contestant, and revealed-goat conditions are different; the A/B example has surviving rolls 1, 5, 6. | `contentsOnly`, `figure_one`, `figure_one_parity` |
| Sections 2.2–4 | From a uniform fair coin and an independently uniform day, conditioning on an awakening gives three equally likely histories. Conditioning only on Monday gives 1/2 for heads; on Tuesday *and awake* it gives 0. | `awake`, `awakening_frames` |
| Comparison of the two tables with ordinary awakening histories | Keeping both the paper's queried parity and the named day actually revealed has a more restricted scope than just renaming the two tables. | `snapshotCode`, `weekday_preserving_code`, `revealed_goat_scope`, `contrasting_frame` |

## Formalization Notes

- **Information and sampling.** A door choice is held fixed without seeing the die. If either goat can be opened, Monday is revealed, as in Table 1. For each possible reveal, the queried parity is the one ruled out by a correct initial choice: even on opening the first of the two remaining doors in A/B/C order, odd on opening the second. This agrees with both of the source's A-choice examples. The contents-only spectator learns only that a specified door does not contain the car; this does not silently assign a distribution to an unknown initial choice.
- **Which parity?** In the A/B example the source briefly calls the resulting 1/3 the credence for *odd*. The only even face in {1,5,6} is 6, so 1/3 is the chance of *even*; the chance of *odd* is 2/3, as the neighboring paragraph and Figure 1 imply.
- **What is equivalent?** The two displayed tables are related by a label change everywhere. The ordinary heads/Monday, tails/Monday, tails/Tuesday awakening model is an additional comparison. If a coding must preserve both the asked parity (as heads) and the actual revealed goat (as weekday), it matches exactly when B is opened. For A chosen and C opened, the surviving rolls are {2,3,4}; the queried event is odd. Tuesday goat occurs only on 3, so its conditional probability of odd is **1**, while the Monday-goat probability is **0**. This is a counterexample to an unrestricted extrapolation of the A/B hidden-weekday calculation, not to the table relabeling or universal 1/3 contestant answer.
- **Scope.** The finite awakening calculation specifies its sampling law and does not adjudicate the philosophical choice of observer, competing priors or protocols. Informal comparisons to other paradoxes in Section 4 are not theorems about these finite spaces. Tarłowski's [separate Markov-chain paper](https://arxiv.org/abs/2504.09728) studies a different model; this package neither imports nor reproduces it.

Pinned environment: Lean 4.37.0, PaperLib v4.37.0. The source changes only this independent leaf package.

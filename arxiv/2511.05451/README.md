# Sign Games on Graphs (`arXiv:2511.05451`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Sign games on graphs"* by Liz Blum, Lily Brustkern, Rosetta Hawkins, Neil R. Nicholson, and Ranjan Rohatgi (`arXiv:2511.05451`).

## Formalization Notes

All compiled definitions, lemma and theorem statements, figures, and the complete tripartite conjecture in `Sign_games_on_graphs_Nicholson_et_al.tex` (`arXiv:2511.05451`, *"Sign games on graphs"* by Liz Blum, Lily Brustkern, Rosetta Hawkins, Neil R. Nicholson, and Ranjan Rohatgi) are formalized without mathematical statement discrepancies. Several lemmas (such as `completeGraph_score` without restricting `a, b ≥ 2` and `completeBipartiteGraph_outcome` for all `m, n : ℕ`) are proved in slightly greater generality on the same canonical graph carriers.

## Source & Attribution

- **Title**: *Sign games on graphs*
- **Author(s)**: Liz Blum, Lily Brustkern, Rosetta Hawkins, Neil R. Nicholson, Ranjan Rohatgi
- **Copyright**: Copyright © 2025 Liz Blum, Lily Brustkern, Rosetta Hawkins, Neil R. Nicholson, Ranjan Rohatgi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05451 (`arXiv:2511.05451v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All proven results in `Papers.arxiv_2511_05451` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical `SimpleGraph` carriers (`SimpleGraph.completeGraph`, `SimpleGraph.starGraph`, `completeBipartiteGraph`, `SimpleGraph.completeMultipartiteGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.disjointUnion`, and `⊕g`).
- The open tripartite conjecture of Section 2.3 (`K_{l,m,n}`, lines 287–293) is stated as the `Prop` definition `Papers.arxiv_2511_05451.TripartiteConjecture` (with unfolding theorem `tripartiteConjecture_def`), and is not assumed as an axiom.
- See `## Formalization Notes` (`None.`).

## Module Map

- `Papers/arxiv_2511_05451.lean`: Top-level umbrella importing all six paper modules.
- `Papers/arxiv_2511_05451/Game.lean`: Section 1.1 Sign Game rules (`Sign`, `SignPlayer`, `edgeScore`, `totalScore`), partial board assignments (`emptyPos`, `updatePos`, `completeVal`), inductive forcing (`CanForce`), Zermelo determinacy (`canForce_or_opp_canForce`, `not_canForce_and_opp`), and outcome predicates (`PlayerPWins`, `PlayerNWins`, `IsDraw`, `Player1Wins`, `Player2Wins`, `outcome_trichotomy`).
- `Papers/arxiv_2511_05451/Strategy.lean`: Section 1.2 SG-equivalence (`SGEquivalent`, `sgEquivalent_of_completionEquiv`), graph/sign symmetry score identities (`totalScore_sum`, `totalScore_disjointUnion`, `totalScore_iso`, `totalScore_twist`, `totalScore_flip`), strategy combinators (`CanForce.of_graphIso`, `CanForce.of_globalFlip`, `CanForce.of_involution`, `CanForce.of_twist`, `CanForce.disjointUnion_even`, `CanForce.disjointSum_even`, `CanForce.disjointSum_even_odd_first`), and Section 1 examples (`fig1Bowtie`, `fig1_bowtie_score`, `fig1_and_empty_nonvacuous`, `fig2_star4_sgEquiv`).
- `Papers/arxiv_2511_05451/CompleteAndBipartite.lean`: Section 2.1 complete graphs (`completeGraph_score`, `completeGraph_outcome_n2_N`, `completeGraph_outcome_n4_N`, `completeGraph_outcome_otherwise`, `completeGraph_outcome`) and Section 2.3 complete bi-/tripartite graphs (`completeBipartiteGraph_score`, `completeBipartiteGraph_outcome_odd`, `completeBipartiteGraph_outcome_even`, `completeBipartiteGraph_outcome`, `TripartiteConjecture`).
- `Papers/arxiv_2511_05451/Stars.lean`: Section 2.2 star graphs (`totalScore_starGraph`, `starGraph_center_fixed_even`, `starGraph_outcome`) and disjoint unions of star graphs (`starDisjointUnion_outcome`).
- `Papers/arxiv_2511_05451/Paths.lean`: Section 2.4 path graphs (`totalScore_pathGraph`, `pathGraph_split_sgEquiv`, `pathGraph_odd_isDraw`, `pathGraph_even_player2Wins`, `pathGraph_even_player1_bound`, `pathGraph_thm3`, `p5_first_two_moves`, `P5Equiv`, `p5_classification`).
- `Papers/arxiv_2511_05451/Cycles.lean`: Section 2.5 cycle graphs (`totalScore_cycleGraph`, `cycleGraphRotate`, `cycleGraph_move_sgEquiv`, `cycleGraph_cut_sgEquiv`, `fixedEndsPos`, `fixedEndsTarget`, `fixedEndsPath_P_lower`, `fixedEndsPath_N_upper`, `fixedEndsPath_outcome`, `cycleGraph_outcome_mod0`, `_mod1`, `_mod2`, `_mod3`, `cycleGraph_outcome`).

## Source Correspondence

| Source item (`Sign_games_on_graphs_Nicholson_et_al.tex`) | Lean declaration(s) (`Papers.arxiv_2511_05451`) |
|:--- |:--- |
| Section 1.1 (lines 76–116): Sign Game rules & outcomes | `Sign`, `SignPlayer`, `edgeScore`, `totalScore`, `CanForce`, `PlayerPWins`, `PlayerNWins`, `IsDraw`, `Player1Wins`, `Player2Wins`, `outcome_trichotomy` |
| Figure 1 (`\label{fig1}`, lines 87–113) | `fig1Bowtie`, `fig1_bowtie_score`, `fig1_and_empty_nonvacuous` |
| Section 1.2 (lines 117–121): SG-equivalence | `SGEquivalent`, `sgEquivalent_def`, `SGEquivalent.canForce_N_iff`, `sgEquivalent_of_completionEquiv` |
| Figure 2 (`\label{fig2}`, lines 123–172) | `fig2_star4_sgEquiv` |
| Lemma (`\label{lem1}`, lines 183–189): `K_n` score formula | `completeGraph_score` |
| Theorem (`\label{thm1}`, lines 197–199): `K_n` (`n ≥ 2`) outcomes | `completeGraph_outcome_n2_N`, `completeGraph_outcome_n4_N`, `completeGraph_outcome_otherwise`, `completeGraph_outcome` |
| Theorem (`\label{thm2}`, lines 231–233): `S_n` outcomes | `starGraph_outcome` |
| Theorem (`\label{thmstars}`, lines 245–254): disjoint union of stars | `starDisjointUnion_outcome` |
| Lemma (`\label{bipartitelemma}`, lines 262–264): `K_{m,n}` score formula | `completeBipartiteGraph_score` |
| Theorem (`\label{bipartitetheorem}`, lines 268–270): `K_{m,n}` outcomes | `completeBipartiteGraph_outcome_odd`, `completeBipartiteGraph_outcome_even`, `completeBipartiteGraph_outcome` |
| Conjecture (lines 287–293): `K_{l,m,n}` (`l,m,n ≥ 1`) outcomes | `TripartiteConjecture`, `tripartiteConjecture_def` |
| Figure (`\label{figpathSG}`, lines 322–371): `P_n` splitting | `pathGraph_split_sgEquiv` |
| Theorem (`\label{thm3}`, lines 318–320): `P_n` outcomes & margin | `pathGraph_odd_isDraw`, `pathGraph_even_player2Wins`, `pathGraph_even_player1_bound`, `pathGraph_thm3` |
| Lemma (`\label{p5lemma}`, lines 401–409): `P_5` first moves & classification | `p5_first_two_moves`, `P5Equiv`, `p5Equiv_iff`, `p5_classification` |
| Figure (`\label{cycleSG}`, lines 415–464): `C_n` to `P_{n+1}` cut | `cycleGraph_move_sgEquiv`, `cycleGraph_cut_sgEquiv` |
| Theorem (`\label{cycletheorem}`, lines 566–568): `C_n` (`n ≥ 3`) mod-4 outcomes | `cycleGraph_outcome_mod0`, `_mod1`, `_mod2`, `_mod3`, `cycleGraph_outcome` |

# A Logic of Uncertain Interpretation (`arXiv:2503.15544`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam Bjorndahl, *"A Logic of Uncertain Interpretation"* (`arXiv:2503.15544`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All propositions, definitions, the 6-state coin-flip running example, and the Dempster–Shafer correspondence from the paper are formalized (with one clarified coherence hypothesis in Proposition 3.1(b); see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *A Logic of Uncertain Interpretation*
- **Author(s)**: Adam Bjorndahl
- **Copyright**: Copyright © 2025 Adam Bjorndahl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.15544 (`arXiv:2503.15544v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2503_15544` and reuse `Cslib.Logic.PL.Proposition` (propositional formulas) and `MeasureTheory.Measure` / `ProbabilityTheory.cond` / `Measure.dirac` (probability measures and Bayesian conditioning):

- [`Papers/arxiv_2503_15544/VariableValuation.lean`](Papers/arxiv_2503_15544/VariableValuation.lean) — Section 2.1 and Section 2.3: variable valuations `p : X → Set X`, truth sets `truthSet`, coherence `IsCoherent`, coherent refinement `coherify` (Proposition 2.1), pointwise formula evaluation `eval`, classical truth-set equations (Proposition 2.2), and meaning entailment `meaningEntails`.
- [`Papers/arxiv_2503_15544/EvidentialBelief.lean`](Papers/arxiv_2503_15544/EvidentialBelief.lean) — Sections 3.1–3.2: real-valued conditional probability `condProb`, full and conditional belief (`Believes`, `BelievesGiven`), material-conditional collapse (`condProb_materialImp_eq`), evidentially supported belief `evidentialBelief`, constant-evidence specialization, and Proposition 3.1.
- [`Papers/arxiv_2503_15544/DempsterShafer.lean`](Papers/arxiv_2503_15544/DempsterShafer.lean) — Section 3.3: finite-space Dempster–Shafer `MassFunction` and `MassFunction.belief`, the variable-valuation induced mass function `inducedMass` (Proposition 3.2), the exact belief-function identity `proposition_belief_inducedMass_eq` (Proposition 3.3), Dempster's rule of combination `dempsterCombine`, pointwise combination `pointwiseCombine`, and a concrete separation witness (`exists_pointwiseCombine_ne_dempsterCombine`).
- [`Papers/arxiv_2503_15544/CoinFlipExample.lean`](Papers/arxiv_2503_15544/CoinFlipExample.lean) — Sections 2.2, 2.3, 3.1, and 3.2 running example: the 6-state coin-flip space `CoinState`, valuations `coinP` and `coinPBar`, material vs. meaning entailment sets, priors `priorPi` (Table 1) and `priorPi'` (Table 3), posteriors (Tables 2 and 4), evidential belief values (`3/5`, `0`, `1`, `0`), non-factiveness, maximal shortfall `1`, counterexamples to the unguarded `Bel^π_ψ(⟦ψ⟧) = 1` clause in Proposition 3.1(b), and joint non-vacuity witness `nonvacuity_main_theorems`.
- [`Papers/arxiv_2503_15544.lean`](Papers/arxiv_2503_15544/) — root module re-exporting all submodules.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2503_15544`) |
| :--- | :--- |
| Proposition 2.1 (`main.tex:165-167`) | `proposition_coherify`, `isCoherent_coherify`, `truthSet_coherify` |
| Proposition 2.2 (`main.tex:185-187`) | `proposition_truthSet_boolean`, `truthSet_eval_neg`, `truthSet_eval_and` |
| Constant-evidence specialization (`main.tex:342-345`) | `evidentialBelief_const_of_subset`, `evidentialBelief_const_of_not_subset` |
| Proposition 3.1 (`main.tex:350-362`) | `evidentialBelief_le_condProb` (a), `evidentialBelief_univ` / `evidentialBelief_truthSet_of_isCoherent` / `evidentialBelief_empty` (b), `evidentialBelief_mono` (c), `evidentialBelief_union_ge_add` (d), `proposition_evidentialBelief` |
| Proposition 3.2 (`main.tex:391-393`) | `inducedMass` |
| Proposition 3.3 (`main.tex:405-407`) | `proposition_belief_inducedMass_eq`, `belief_inducedMass_apply` |
| Dempster's rule vs. pointwise combination (`main.tex:423-429`) | `dempsterCombine`, `pointwiseCombine`, `exists_pointwiseCombine_ne_dempsterCombine` |

## Formalization Notes

- **Coherence hypothesis in Proposition 3.1(b) (`main.tex:350-362`, `arXiv:2503.15544`)**:
  Proposition 3.1(b) states $\mathsf{Bel}^{\pi}_{\psi}(X) = \mathsf{Bel}^{\pi}_{\psi}(\llbracket \psi \rrbracket) = 1$ and $\mathsf{Bel}^{\pi}_{\psi}(\emptyset) = 0$ for an arbitrary formula $\psi \in \mathcal{L}$ (under the standing condition $\pi(\llbracket \psi \rrbracket) \neq 0$ from Section 3.1, `main.tex:257`). While $\mathsf{Bel}^{\pi}_{\psi}(X) = 1$, $\mathsf{Bel}^{\pi}_{\psi}(\emptyset) = 0$, and parts (a), (c), and (d) hold without restriction on $\psi$, the equality $\mathsf{Bel}^{\pi}_{\psi}(\llbracket \psi \rrbracket) = 1$ does not hold for an arbitrary formula $\psi \in \mathcal{L}$ without a coherence assumption on $\psi$—even if every primitive proposition is assigned a coherent variable valuation, because coherence is not preserved under negation (`isCoherent_compl_iff`).
  - **Counterexamples (proved under standard Lean axioms)**:
    - `Papers.arxiv_2503_15544.counterexample_prop_3_1_b_neg_coherent`: in the paper's 6-state coin-flip model with strictly positive prior `priorPi` (Table 1) and the coherent atomic valuation assignment `coherentCoinVal` (where every primitive proposition is coherent), the negated formula `ψ = ¬p̄` has `priorPi(⟦ψ⟧) = 1/2 ≠ 0` yet `evidentialBelief priorPi ψ (truthSet ψ) = 0 ≠ 1`.
    - `Papers.arxiv_2503_15544.counterexample_prop_3_1_b_incoherent_atom`: on the same space with `priorPi` and the paper's initial non-coherent atomic valuation `coinP`, `priorPi(⟦p⟧) = 1/2 ≠ 0` yet `evidentialBelief priorPi coinP (truthSet coinP) = 0 ≠ 1`.
  - **Clarified statement**: On a finite state space with `π(⟦ψ⟧) ≠ 0`, `evidentialBelief_truthSet_eq_one_iff` establishes the sharp equivalence `evidentialBelief π ψ (truthSet ψ) = 1 ↔ ∀ x ∈ truthSet ψ, π {x} ≠ 0 → ψ x ⊆ truthSet ψ`, which holds in particular whenever `IsCoherent ψ` (`evidentialBelief_truthSet_of_isCoherent`, bundled in `proposition_evidentialBelief`). No other proposition in the paper depends on the unguarded equality (Propositions 3.2 and 3.3 hold without coherence, and the running-example belief calculations use the coherent valuation `p̄`).

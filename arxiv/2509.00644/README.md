# Undecidability of Linear Logics without Weakening (`arXiv:2509.00644`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jun Suzuki and Katsuhiko Sano, *Undecidability of Linear Logics without Weakening* (`arXiv:2509.00644`).

All definitions and theorems of the paper—including the cited undecidability of two-counter machines (Minsky 1961) and of $\mathbf{CLL}$ and $\mathbf{ILL}$ (Lincoln et al. 1992)—are proved unconditionally under standard Lean axioms, with one repaired statement noted in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Undecidability of Linear Logics without Weakening*
- **Author(s)**: Jun Suzuki, Katsuhiko Sano
- **Copyright**: Copyright © 2025 Jun Suzuki, Katsuhiko Sano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00644 (`arXiv:2509.00644v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Section 5 Lemma (`main.tex:948-950`, `arXiv:2509.00644`)**: The preprint states the lemma for the intuitionistic translation $t(\oc A) = \oc(t(A) \with \mathbf{1})$ as "$t[\Gamma] \Rightarrow C$ is provable in $\mathbf{ILLR}$ iff $\Gamma \Rightarrow C$ is provable in $\mathbf{ILL}$", omitting $t$ on the succedent $C$. Without translating $C$, the equivalence does not hold: taking $\Gamma = \emptyset$ and $C = \oc p \multimap \mathbf{1}$, the sequent $\Rightarrow \oc p \multimap \mathbf{1}$ is provable in $\mathbf{ILL}$, whereas $t[\emptyset] \Rightarrow \oc p \multimap \mathbf{1}$ is not provable in $\mathbf{ILLR}$. This is verified via a two-element Boolean quantale soundness model in `Papers.arxiv_2509_00644.section5_lemma_literal_counterexample` and `Papers.arxiv_2509_00644.not_section5_lemma_literal`. Applying $t$ to both antecedent and succedent gives the sharp equivalence `Papers.arxiv_2509_00644.lemma_illr_iff_ill` (`ILLRProvable (Γ.map illTrans) (illTrans C) ↔ ILLProvable Γ C`), which directly yields the Section 5 undecidability theorem for $\mathbf{ILLR}$ (`Papers.arxiv_2509_00644.theorem_undecidable_illr`).

## Upstream Libraries Reused

- **Cslib**: `Cslib.Logic.CLL.PhaseSpace` and `Cslib.Logic.CLL.PhaseSpace.Fact` (`Cslib.Logics.LinearLogic.CLL.PhaseSemantics.Basic`) supply the phase space and fact algebra underlying `PhaseSemantics.lean` and the Lafont-style model `machinePhaseModel` in `CLLRRSimulation.lean`.
- **CslibFrontier**: `Turing.TM0.Universal.M₀'`, `Turing.TM0.Universal.input`, `Turing.TM0.Universal.primrec_input`, and `Turing.TM0.Universal.eval_dom_iff` (`CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal`) supply the universal finite-state single-tape Turing machine compiled into a two-counter machine in `TwoCounterUndecidability.lean`.
- **Mathlib**: `Mathlib.Computability.{Halting,Reduce,Primrec.Basic,Primrec.List,StateTransition,TuringMachine.PostTuringMachine}` provide `ComputablePred`, many-one reducibility `≤₀`, `Primcodable`, `Primrec`, and `StateTransition.Respects`.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_00644/Syntax.lean` | Formula types (`Formula`, `FormulaMinus`, `IFormula`, `IFormulaMinus`), sequents, all six calculi (`CLLProvable`, `CLLRProvable`, `CLLRRProvable`, `ILLProvable`, `ILLRProvable`, `ILLRRProvable`), embeddings, and multi-cut helpers |
| `Papers/arxiv_2509_00644/PhaseSemantics.lean` | `idempotentsOne`, `factBang`, `factQuest`, `PhaseModel`, `interp`, Proposition `\ref{closure}`, soundness Proposition `\ref{soundness}`, and Lemma `\ref{inclusion}` |
| `Papers/arxiv_2509_00644/CLLRReduction.lean` | Polarized translations `transL`/`transR`, Proposition `\ref{simulation}`, Lemma `\ref{simulateCLLbyCLLR1}`, Proposition `\ref{equivalence}`, Lemma `\ref{simulateCLLbyCLLR2}`, and Corollary `\ref{cllr_iff_cll}` |
| `Papers/arxiv_2509_00644/TwoCounterMachine.lean` | `Counter`, `TwoCounterInstr`, `TwoCounterMachine`, `ID`, `step`, `Accepts`, `AcceptsSeq`, and Footnote 2 (`toZeroAccept`) |
| `Papers/arxiv_2509_00644/Encoding.lean` | `Primcodable` instances for all formula and sequent types, `primrec_transL`, `primrec_transR`, and `cll_manyOneReducible_cllr` |
| `Papers/arxiv_2509_00644/TwoCounterUndecidability.lean` | `TM0 → 3CM → 2CM` compilation from `Turing.TM0.Universal.M₀'` and unconditional proof of Fact `\ref{Und2cm}` (`fact_undecidable_twoCounterMachine`) |
| `Papers/arxiv_2509_00644/CLLRRSimulation.lean` | Definition `\ref{dfn:translation}` (`thetaIM`, `thetaM`), Lemma `\ref{Main Theorem 2}`, phase model $\mathcal{P}_M$ (`MachineMonoid`, `machinePhaseModel`), Lemma `\ref{Main Lemma 2}`, Corollary `\ref{Main Corrollary}`, and undecidability of $\mathbf{CLLRR}$, $\mathbf{ILLRR}$, $\mathbf{CLL}$, $\mathbf{ILL}$, and $\mathbf{CLLR}$ |
| `Papers/arxiv_2509_00644/Intuitionistic.lean` | Intuitionistic translation `illTrans`, counterexample `section5_lemma_literal_counterexample`, repaired equivalence `lemma_illr_iff_ill`, `theorem_undecidable_illr`, and concrete witnesses `sampleDecrementMachine_accepts_witness` / `sampleDecrementMachine_rejects_witness` |
| `Papers/arxiv_2509_00644.lean` | Root umbrella re-exporting all submodules |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2509_00644`.

| Paper item (`main.tex`) | Lean declaration |
| :--- | :--- |
| Section 2.1, Table 1 ($\mathbf{CLL}$, `main.tex:120-292`) | `Formula`, `Sequent`, `CLLProvable` |
| Section 2.2, Phase spaces & models (`main.tex:327-357`) | `idempotentsOne`, `factBang`, `factQuest`, `PhaseModel`, `interp`, `IsTrue` |
| Proposition `\ref{closure}` (`main.tex:336-344`) | `proposition_closure` |
| Proposition `\ref{soundness}` (`main.tex:358-360`) | `proposition_soundness`, `proposition_soundness_formula` |
| Lemma `\ref{inclusion}` (`main.tex:363-365`) | `lemma_inclusion`, `lemma_inclusion_prod` |
| Section 3, $\mathbf{CLLR}$ & $t_l, t_r$ (`main.tex:378-395`) | `CLLRProvable`, `transL`, `transR` |
| Proposition `\ref{simulation}` (`main.tex:397-399`) | `proposition_simulation` |
| Lemma `\ref{simulateCLLbyCLLR1}` (`main.tex:448-450`) | `lemma_simulateCLLbyCLLR1` |
| Proposition `\ref{equivalence}` (`main.tex:482-484`) | `proposition_equivalence` |
| Lemma `\ref{simulateCLLbyCLLR2}` (`main.tex:516-518`) | `lemma_simulateCLLbyCLLR2` |
| Corollary `\ref{cllr_iff_cll}` (`main.tex:526-528`) | `corollary_cllr_iff_cll`, `cll_manyOneReducible_cllr` |
| Theorem `\ref{Main Theorem 1}` (`main.tex:530-532`) | `theorem_undecidable_cllr` |
| Section 4, $\mathbf{CLLRR}$ (`main.tex:535-538`) | `FormulaMinus`, `SequentMinus`, `CLLRRProvable` |
| Section 4.1, Two-counter machines & Footnote 2 (`main.tex:541-589`) | `TwoCounterMachine`, `ID`, `TwoCounterMachine.Accepts`, `TwoCounterMachine.halts_iff_toZeroAccept_accepts` |
| Fact `\ref{Und2cm}` (`main.tex:591-593`) | `fact_undecidable_twoCounterMachine`, `exists_twoCounterMachine_halting_reducible` |
| Definition `\ref{dfn:translation}` (`main.tex:598-608`) | `CounterVar`, `thetaIM`, `thetaM`, `gIndicator`, `encodeSequentMinus` |
| Lemma `\ref{Main Theorem 2}` (`main.tex:624-626`) | `lemma_main_theorem_2`, `lemma_main_theorem_2_illrr` |
| Section 4.2, Phase model $\mathcal{P}_M$ (`main.tex:774-786`) | `MachineMonoid`, `machineBot`, `machinePhaseModel`, `machinePhaseModel_idempotentsOne`, `machinePhaseModel_val_terminal` |
| Lemma `\ref{Main Lemma 2}` (`main.tex:788-790`) | `lemma_main_lemma_2`, `lemma_main_lemma_2_cll` |
| Corollary `\ref{Main Corrollary}` (`main.tex:806-808`) | `corollary_main`, `corollary_main_illrr`, `corollary_main_cll`, `corollary_main_ill` |
| Theorem `\ref{UndCLLRR}` (`main.tex:811-813`) | `theorem_undecidable_cllrr` |
| Section 5, Table 2 ($\mathbf{ILL}$, $\mathbf{ILLR}$, $\mathbf{ILLRR}$, `main.tex:815-939`) | `IFormula`, `IFormulaMinus`, `ISequent`, `ISequentMinus`, `ILLProvable`, `ILLRProvable`, `ILLRRProvable` |
| Section 5, Translation $t$ (`main.tex:941-946`) | `illTrans`, `primrec_illTrans` |
| Section 5 Lemma (`main.tex:948-950`) | Counterexample: `section5_lemma_literal_counterexample`, `not_section5_lemma_literal`; Repaired: `lemma_illr_iff_ill`, `ill_manyOneReducible_illr` |
| Section 5 Theorem ($\mathbf{ILLR}$ undecidability, `main.tex:953-955`) | `theorem_undecidable_illr` |
| Section 5 Theorem ($\mathbf{ILLRR}$ undecidability, `main.tex:959-961`) | `theorem_undecidable_illrr` |

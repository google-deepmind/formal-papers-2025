# Formalization of *On treating right-censoring events like treatments* (`arXiv:2511.17379v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source `newmain.tex` (`arXiv:2511.17379v1`). Each discrepancy is backed by an explicit, compiling finite-probability-space counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_17379/ErrataCounterexamples.lean) satisfying every standing survival, censoring-monotonicity, and measurability condition, together with the repaired identification proofs in [`IdentificationM1M2.lean`](Papers/arxiv_2511_17379/IdentificationM1M2.lean) and [`IdentificationM2Prime.lean`](Papers/arxiv_2511_17379/IdentificationM2Prime.lean).

### 1. Treatment index $A_k$ vs. $A_{k-1}$ in conditional treatment exchangeability (`newmain.tex:603,650,730`)

- **Source location**: Section 5 Assumption 1.2 (`newmain.tex:603`), Section 5 Assumption 2.2a (`newmain.tex:650`), and Section 6 Assumption 2.2b (`newmain.tex:730`), used in Propositions 2 and 3 (`newmain.tex:612-619,658-661`) and their $\mathcal{M}_2'$ extension (`newmain.tex:733`).
- **Note**: For $k = 1, \dots, K$, Assumptions 1.2, 2.2a, and 2.2b print conditional independence against $A_k$ given $(\overline{\mathbf{L}}_{k-1}, \overline{A}_{k-1} = \overline{g}_{k-1}, \overline{Y}_{k-1} = 1, \dots)$, rather than against $A_{k-1}$ given $(\overline{\mathbf{L}}_{k-1}, \overline{A}_{k-2} = \overline{g}_{k-2}, \overline{Y}_{k-1} = 1, \dots)$. Under the temporal ordering $(\mathbf{C}_k, Y_k, \mathbf{L}_k, A_k)$ (`newmain.tex:157`), shifting treatment from $A_k$ to $A_{k-1}$ also shifts the conditioning treatment history back to $\overline{A}_{k-2} = \overline{g}_{k-2}$ and shifts the conditioning censoring history in Assumptions 1.2 and 2.2a from $\overline{\mathbf{C}}_k = 0$ / $\overline{\Delta}_k = 0$ back to $\overline{\mathbf{C}}_{k-1} = 0$ / $\overline{\Delta}_{k-1} = 0$ (matching Assumption 1.4 on `newmain.tex:605`, since $\mathbf{C}_k$ and $\Delta_k$ occur after $A_{k-1}$). With literal $A_k$ indexing for $k = 1, \dots, K$, baseline treatment $A_0$ is never constrained to be conditionally independent of potential survival given $\mathbf{L}_0$ (`Y_0 = 1, \Delta_0 = 0`).
- **Counterexample (`Fin 8`)**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2511_17379/ErrataCounterexamples.lean), `literalIndexMeasure` (uniform on `Fin 8`), `literalTreatment`, `literalCensoring`, `literalOutcome`, and `constTrueRegime` at horizon $K = 1$ satisfy all literal assumptions (`isInLiteralClassM1_literalIndexMeasure`, `isInLiteralClassM2_literalIndexMeasure`, `isInLiteralClassM2Prime_literalIndexMeasure`), yet $\Psi_1^g(1) = \Psi_2^g(1) = 1/2$ while the $g$-formula evaluates to $3/4$ (`exists_literal_classes_psi_ne_gFormula`).
- **Formalization**: Conditional treatment exchangeability is stated at $A_{k-1}$ on `stratumSurvUncens ... (k - 1)` for $\mathcal{M}_1$/$\mathcal{M}_2$ (`CondTreatmentExchangeableElim`, `CondTreatmentExchangeableNat`) and on `stratumSurvAdherent ... (k - 1)` for $\mathcal{M}_2'$ (`CondTreatmentExchangeableUncensFree`) in [`Assumptions.lean`](Papers/arxiv_2511_17379/Assumptions.lean), matching Assumption 1.4 (`HasSequentialPositivity`). With this shift, identification by `gFormula` holds in [`IdentificationM1M2.lean`](Papers/arxiv_2511_17379/IdentificationM1M2.lean) and [`IdentificationM2Prime.lean`](Papers/arxiv_2511_17379/IdentificationM2Prime.lean).

### 2. Omitted right-censoring event irrelevance in $\mathcal{M}_2'$ for identifying $\Psi_1^g$ (`newmain.tex:733`)

- **Source location**: Section 6 (`newmain.tex:733`), defining $\mathcal{M}_2'$ from Assumptions 1.4, 2.1b, 2.2b, and 2.3 and stating that Proposition 3 (`\label{prop:model2}`, `newmain.tex:658-661`) continues to hold with $\mathcal{M}_2$ replaced by $\mathcal{M}_2'$.
- **Note**: Unlike Definition 4 for $\mathcal{M}_2$ (`newmain.tex:655`), the definition of $\mathcal{M}_2'$ at `newmain.tex:733` omits right-censoring event irrelevance ($\Psi_1^g = \Psi_2^g$). While Assumptions 1.4, 2.1b, 2.2b, and 2.3 identify $\Psi_2^g = E(Y_k^g)$ via the $g$-formula, they impose no link between natural-censoring survival $Y_k^g$ and censoring-eliminated survival $Y_k^{g,\overline{\mathbf{c}}=0}$, even when censoring consistency (Assumption 1.3) also holds. In a structural model with an unmeasured common cause $U$ of $C_k$ and $Y_k^{g,\overline{\mathbf{c}}=0}$ (where eliminating censoring changes survival), factual conditional independence (Assumption 2.1b) can still hold while $\Psi_1^g \neq \Psi_2^g$.
- **Counterexample (`Fin 4`)**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2511_17379/ErrataCounterexamples.lean), `m2PrimeGapMeasure` (uniform on `Fin 4`), `m2PrimeGapTreatment`, `m2PrimeGapCensoring`, `m2PrimeGapOutcome`, and `m2PrimeGapOutcomeElim` at horizon $K = 1$ satisfy `IsConsistentElim` and `IsInClassM2Prime` (`isConsistentElim_m2PrimeGapMeasure`, `isInClassM2Prime_m2PrimeGapMeasure`) with $\Psi_2^g(1) = \mathrm{gFormula}(1) = 1$, yet $\Psi_1^g(1) = 1/2 \neq \mathrm{gFormula}(1)$ (`exists_isInClassM2Prime_psi1_ne_gFormula`).
- **Formalization**: [`Assumptions.lean`](Papers/arxiv_2511_17379/Assumptions.lean) separates `IsInClassM2Prime` (Assumptions 1.4, 2.1b, 2.2b, 2.3) from `IsInClassM2PrimeWithIrrelevance` (adding `RightCensoringIrrelevance`). [`IdentificationM2Prime.lean`](Papers/arxiv_2511_17379/IdentificationM2Prime.lean) proves `psi2_eq_gFormula_of_isInClassM2Prime` unconditionally under $\mathcal{M}_2'$ and `psi1_eq_gFormula_of_isInClassM1_or_isInClassM2PrimeWithIrrelevance` under $\mathcal{M}_1 \cup (\mathcal{M}_2' + \text{irrelevance})$.

## Source & Attribution

- **Title**: *On treating right-censoring events like treatments*
- **Author(s)**: Lan Wen, Aaron L. Sarvet, Jessica G. Young
- **Copyright**: Copyright © 2025 Lan Wen, Aaron L. Sarvet, Jessica G. Young (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.17379 (`arXiv:2511.17379v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, causal identification arguments, classical survival-analysis connections, and analytical identity-slippage claims present in the compiled LaTeX source `newmain.tex` (`arXiv:2511.17379v1`). Every theorem and lemma is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no megatheorems, and no open-conjecture hypotheses.

Scope notes:
- **External appendices and empirical simulation outputs**: Web/supplemental Appendices A--F referenced in prose are not included in the `arXiv:2511.17379v1` LaTeX source distribution (`pgflibraryshapes.swigs.code.tex` is uncompiled), and Section 7 Monte Carlo sample estimates and standard errors (`N = 10^7` and `N = 1000`, Figures 6--7 and prose at `newmain.tex:825-828`) are numerical outputs replaced in Lean by exact analytical proofs for the full population mechanism (`SlippageModel`, `SlippageWitnesses`, `SlippageGap`).
- **Baseline survival notation**: Section 2 (`newmain.tex:157`) prints $\mathbf{C}_0 \equiv Y_0 \equiv 0$ inside a sentence defining baseline eligibility among living, uncensored subjects, while lines 146, 159, 160, 603, 615, and 753 consistently use $Y_k = 1$ for survival (`true`). The formalization adopts `Y 0 ω = true` matching `IsSurvivalProcess` (`Defs.lean`).
- **Statement discrepancies**: Two places where the literal printed text requires sharper hypotheses for identification (`newmain.tex:603,650,730` and `newmain.tex:733`) are documented with compiling finite-space counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

| Module | Contents | Source coverage |
|:--- |:--- |:--- |
| [`Papers.arxiv_2511_17379`](Papers/arxiv_2511_17379/) | Root export importing all 14 modules | `newmain.tex` |
| [`Defs.lean`](Papers/arxiv_2511_17379/Defs.lean) | Longitudinal processes, $\Delta_k = \max(\mathbf{C}_k)$, $\Psi_1^g$, $\Psi_2^g$, nuisance vs. non-nuisance classification | Sections 2--4 (`newmain.tex:139-586`) |
| [`CovHist.lean`](Papers/arxiv_2511_17379/CovHist.lean) | Recursive covariate-history product space `CovHist` and pullback $\sigma$-algebra equivalence | Section 5 (`newmain.tex:146,615-617`) |
| [`Assumptions.lean`](Papers/arxiv_2511_17379/Assumptions.lean) | Conditioning strata, `CondIndepOn`, and causal model classes $\mathcal{M}_1$, $\mathcal{M}_2$, $\mathcal{M}_2'$ | Sections 5--6 (`newmain.tex:600-656,715-734`) |
| [`GFormula.lean`](Papers/arxiv_2511_17379/GFormula.lean) | Iterated Markov-kernel $g$-formula `gFormula` and backward iterative expectation `gFormulaStage` | Equation `\eqref{eq:ident}` (`newmain.tex:614-618`) |
| [`CondDistribChainRule.lean`](Papers/arxiv_2511_17379/CondDistribChainRule.lean) | Conditional-distribution invariance under `CondIndepOn` and Boolean chain rule | Sections 5--6 |
| [`IdentificationM1M2.lean`](Papers/arxiv_2511_17379/IdentificationM1M2.lean) | $g$-formula identification of $\Psi_1^g$ and $\Psi_2^g$ under $\mathcal{M}_1$ and $\mathcal{M}_2$ | Propositions 2--3 (`newmain.tex:612-619,658-661`) |
| [`CondIndepCalculus.lean`](Papers/arxiv_2511_17379/CondIndepCalculus.lean) | `CondIndepOn` calculus and coarsening-at-random covariate-treatment bundling | Section 6 (`newmain.tex:715-723`) |
| [`FactualCensoringEquiv.lean`](Papers/arxiv_2511_17379/FactualCensoringEquiv.lean) | Equivalence between sequential $\Delta_k$ independence and $\overline{\Delta}_k$ independence | Section 6 (`newmain.tex:718`) |
| [`ClassicalSurvival.lean`](Papers/arxiv_2511_17379/ClassicalSurvival.lean) | Discrete hazard equivalence and continuous-time $\varepsilon \to 0^+$ limit connection | Section 6 Remark (`newmain.tex:721-726`) |
| [`IdentificationM2Prime.lean`](Papers/arxiv_2511_17379/IdentificationM2Prime.lean) | Identification of $\Psi_2^g$ under $\mathcal{M}_2'$ and $\Psi_1^g$ with irrelevance | Section 6 (`newmain.tex:728-734`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2511_17379/ErrataCounterexamples.lean) | `Fin 8` and `Fin 4` counterexamples for literal $A_k$ indexing and omitted irrelevance in $\mathcal{M}_2'$ | `newmain.tex:603,650,730,733` |
| [`SlippageModel.lean`](Papers/arxiv_2511_17379/SlippageModel.lean) | Section 7 i.i.d. `Uniform(0, 1]` product-measure Bernoulli-sigmoid mechanism | Section 7 (`newmain.tex:744-759`) |
| [`SlippageWitnesses.lean`](Papers/arxiv_2511_17379/SlippageWitnesses.lean) | Joint non-vacuity proofs establishing $\mathcal{M}_1$ for all $(\alpha, \gamma)$ and $\mathcal{M}_2$/$\mathcal{M}_2'$ at $\alpha = 0$ | Section 7 (`newmain.tex:740-759`) |
| [`SlippageGap.lean`](Papers/arxiv_2511_17379/SlippageGap.lean) | Analytical separation $\Psi_2^g < \Psi_1^g$ for $\alpha < 0$, assumption-failure isolation, and $\gamma$-monotonicity | Section 7 (`newmain.tex:740-741,802-831`) |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_17379'
lake exe axioms --module 'Papers.arxiv_2511_17379'
```

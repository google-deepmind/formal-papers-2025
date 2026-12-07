# Formalization of `arXiv:2501.12072v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Harsh Gupta, Mainak Bhattacharyya, Ritik Jain, Ankur Raina
- **Title**: *Bare-ancilla fault-tolerant syndrome extraction: General extensions of distance-three codes and structural criteria for graph codes*
- **Source version**: [`arXiv:2501.12072v4`](https://arxiv.org/abs/2501.12072) (`revised4_arxiv.tex`, `2,489` lines)
- **Module directory**: `Papers/arxiv_2501_12072/` (`Papers.arxiv_2501_12072.*`)

## Conditional Hypotheses

- **Conjecture axioms**: `None.`

## Scope

Every Lean module in `Papers/arxiv_2501_12072/` compiles `sorry`-free strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems. All mathematical definitions, lemmas, propositions, theorems, corollaries, search algorithms, general pendant and blockwise code extensions, graph-theoretic criteria, effective interaction count $Q$ (`eq:effective-interaction-count-final`, `revised4_arxiv.tex:1920-1928`), 7- and 8-qubit candidate-count formulas, and Appendix A–B verification tables in `revised4_arxiv.tex` are formalized on canonical `Mathlib` and `PaperLib` carriers, with one localized normalization note in Appendix A (`revised4_arxiv.tex:2119`, see `## Formalization Notes`). Section 6.3 (`tab:enumerated-seven-bare-results`, `tab:enumerated-eight-bare-results`), Section 7 (`sec:numerical-graph-performance`, aside from `eq:effective-interaction-count-final` defining $Q$), and Section 8 (`sec:conclusion`) report empirical McKay-catalog enumeration statistics, CHP stabilizer simulations, and qualitative conclusions rather than mathematical theorems.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `PaperLib.InformationTheory.QuantumCode.StabilizerCheck` | Shared carrier prerequisite | Binary symplectic check pairs `(HX, HZ)`, syndromes `checkPairSyndrome`, stabilizer subgroup `checkStabilizerSubgroup`, codespace dimension, normalizer/distance characterizations |
| `PaperLib.LinearAlgebra.QuantumInformation.{Defs,Basic}` | Shared carrier prerequisite | `QubitSpace`, `IsNormalizedState`, `diagBasisOp`, `pauliXOp`, `pauliZOp` |
| `PaperLib.InformationTheory.ConstacyclicQMDS.QuantumSingletonBound` | Shared carrier prerequisite | `QuditSpace`, `DetectsQuantumErrors`, `IsQuantumCodeQary`, Quantum Singleton Bound |
| `Papers.arxiv_2501_12072.Defs` | §3.1–3.2, §7 `eq:effective-interaction-count-final` (`revised4_arxiv.tex:359-676, 1920-1928`) | `PauliLabel`, `modifiedCheckMatrix`, `e1ErrorSet` ($\mathcal{E}_1$), `nFreeSyndromes` / `unusedSyndromeCount` ($N_{\mathrm{free}}$, Eq. 1), `PauliSeq`, `ancillaHookError` ($\rho_g(t)$), `twoQubitGateError`, `correlatedHookErrorPrefix` ($E_{t,R}$), `ValidErrorSet` ($\mathrm{Valid}_{\mathcal{S}}$), `IsBACFaultTolerant` (`def:general-bac`), `IsOneQubitAncillaFT`, `IsTwoQubitGateFT`, `effectiveInteractionCount` ($Q$) |
| `Papers.arxiv_2501_12072.BitmaskBridge` | Computational bridge | Exposed `Nat`-bitmask evaluators (`bmKappa`, `bmCheckMinDist3`, `bmCheckLookupFT`, `bmCheckSyndromeTable`) and exact soundness/completeness proofs |
| `Papers.arxiv_2501_12072.BareAncillaTheory` | §3.2 (`revised4_arxiv.tex:411-676`) | Lemma 2 / Lemma 4 (`lemma:one qubit error`, `lemma:two qubit error`; `lemma1_uncorrectableAncillaHooks_*`, `lemma2_uncorrectableTwoQubitHooks_*`), correlated prefix equivalence, `stabilizerCosetCount` ($N_a$, $N_c$), Corollary 3 / Corollary 5 (`cor:ancilla-only-count`, `cor:correlated-count`; `corollary1_ancillaOnly_cosetCount_le`, `corollary2_correlated_cosetCount_le`), sharp FT equivalences (`oneQubitAncillaFT_iff`, `twoQubitGateFT_iff`), basis invariance |
| `Papers.arxiv_2501_12072.BareRefutations` | §3.2 (`revised4_arxiv.tex:673-674`) | Formal witnesses on `[[5,1,3]] ⊗ ⟨Z_5⟩` (`M_a`) and `[[5,1,3]] ⊗ ⟨Z_5, Z_6⟩` (`M_c`) showing that satisfying the code and coset capacity bounds is insufficient for fault tolerance across all equivalent bases and gate orderings without `Valid_S = 1` |
| `Papers.arxiv_2501_12072.BareSearchAndGraph` | §3.3 & §6 (`revised4_arxiv.tex:678-821, 1341-1833`) | Algorithms 1–2 (`localOrderSearch`, `globalBasisOrderingSearch`) with soundness, completeness, and Eq. 7 (`eq:global-search-branch-bound`) branch bound; Lemma `lem:pivot-independent-stabilizer-group`; graph error coordinates `graphCoordVec`, `graphHookError`; 7- and 8-qubit candidate counts (`card_msgVec_weight_ge_three_seven`, `card_msgVec_weight_ge_three_eight`, `seven_qubit_candidate_count`, `eight_qubit_candidate_count`) |
| `Papers.arxiv_2501_12072.PendantCode` | §4.1 (`revised4_arxiv.tex:845-969`) | Pendant check matrices (`pendantHX`, `pendantHZ`), `pendantCZUnitary`, Quantum Singleton Bound bridge, `prop:pendant-stabilizers`, and `thm:pendant-parameters` (`pendant_parameters`) |
| `Papers.arxiv_2501_12072.PendantPreservation` | §4.2 (`revised4_arxiv.tex:971-1098`) | `Equiv`-reindexing invariants, `pendantSingleOrder` ($\Pi^{(1)}$), `liftedErrorCover` ($\mathcal{A}^{(1)}$), `PendantClosureProperties` (`colsure_proeprties`), `lem:lifted-error-validity`, `thm:pendant-bac-preservation`, and `cor:repeated-pendant-extension` |
| `Papers.arxiv_2501_12072.BlockwiseComposition` | §4.3 (`revised4_arxiv.tex:1100-1251`) | `blockwiseHX`/`blockwiseHZ`, `blockwiseSeqs`, Theorem 11 (`thm:blockwise-bac-composition`), Theorem 12 (`thm:prescribed-k-extension`), Corollary 13 (`cor:model-specific-seed-bounds`), and `twoSeedMinBaseLength` ($N_{\mathrm{two\text{-}seed}}(k')$) |
| `Papers.arxiv_2501_12072.MBQCEncoding` | §5 & Appendix A (`revised4_arxiv.tex:1254-1339, 2089-2164`) | Graph-message check matrices, `algorithm1` formalizing Algorithm 3 (`algo: matrix method`), logical operators `mbqcLogicalX/Z`, `stabilizerMinDist_le_msgDegree`, Hilbert-space graph-state evolution on `QuantumInformation.{czOp,plusState,binaryProjectorOp,SingleQubitStabilizer}`, Appendix A `/ 2` normalization witness, and repaired `1 / √2` X-basis expansion |
| `Papers.arxiv_2501_12072.BareCodes67` | Appendix B (`revised4_arxiv.tex:2168-2486`) | Rate-optimal certificates `[[6,1,3]]` (`M_a`, Fig. 6(a), Table VI, 9-row Table VII, safe degeneracy) and `[[7,1,3]]` (`M_c`, Fig. 6(b), Table VIII, `isTwoQubitGateFT_code713`, 42-row Table IX, 10-pair Table X) |

## Formalization Notes

Recorded here is the sole localized mathematical discrepancy verified against `revised4_arxiv.tex` (`arXiv:2501.12072v4`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

### 1. Appendix A X-Basis Expansion Denominator (Appendix A, `revised4_arxiv.tex:2119`)

- **Printed claim**: The displayed equation in Appendix A (`revised4_arxiv.tex:2119`) writes $(|+\rangle_m / 2)$ and $(|-\rangle_m / 2)$ in the Hadamard-basis expansion of $|\psi\rangle$.
- **Mathematical note**: Because $|0\rangle = (|+\rangle + |-\rangle)/\sqrt{2}$ and $|1\rangle = (|+\rangle - |-\rangle)/\sqrt{2}$, the exact denominator is $\sqrt{2}$ rather than $2$; the literal `/ 2` expression has squared norm $1 / 2 \neq 1$ for every normalized state.
- **Lean 4 witness & repair**:
  - Non-normalization witness for literal `/ 2`: `Papers.arxiv_2501_12072.appendixA_literal_half_not_normalized`, `Papers.arxiv_2501_12072.appendixA_literal_half_counterexample`
  - Repaired $1 / \sqrt{2}$ Hadamard-basis expansion: `Papers.arxiv_2501_12072.appendixA_hadamard_x_expansion`

## Source & Attribution

- **Title**: *Bare-ancilla fault-tolerant syndrome extraction: General extensions of distance-three codes and structural criteria for graph codes*
- **Author(s)**: Harsh Gupta, Mainak Bhattacharyya, Ritik Jain, Ankur Raina
- **Copyright**: Copyright © 2026 Harsh Gupta, Mainak Bhattacharyya, Ritik Jain, Ankur Raina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12072 (`arXiv:2501.12072v4`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

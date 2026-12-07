# Formalization of *The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Dietrich Kuske's paper *"The theory of
reachability in trace-pushdown systems"* (`arXiv:2507.15733`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
extra axioms. All declarations live under `namespace Papers.arxiv_2507_15733` and are exported
from `Papers/arxiv_2507_15733.lean`.

## Source & Attribution

- **Title**: *The theory of reachability in trace-pushdown systems*
- **Author(s)**: Dietrich Kuske
- **Copyright**: Copyright © 2025 Dietrich Kuske (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15733 (`arXiv:2507.15733`); DOI: https://doi.org/10.46298/fi.16091
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

Every original definition, lemma, proposition, theorem, corollary, example, and effective
extension proved in `main.tex` is formalized in Lean 4:

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2507_15733.*`) | Notes |
| :--- | :--- | :--- |
| §2.1 Dependence alphabet, trace monoid, Levi's lemma (`L172–219`) | `DependenceAlphabet`, `DependenceAlphabet.TraceMonoid`, `DependenceAlphabet.levi_lemma`, `DependenceAlphabet.levi_lemma_list` | Complete trace-monoid theory in `MazurkiewiczTrace.lean` |
| §2.1 Extreme trace monoids (`L222–233`) | `DependenceAlphabet.traceMonoid_top_equiv`, `DependenceAlphabet.traceMonoid_eq_equiv`, `DependenceAlphabet.traceMonoid_sum_equiv` | Isomorphisms with `FreeMonoid`, `Multiplicative (α →₀ ℕ)`, and `FreeMonoid A × FreeMonoid B` |
| §2.1 Recognizable vs. rational trace languages (`L281–300`) | `DependenceAlphabet.IsRecognizable`, `DependenceAlphabet.IsRational`, `DependenceAlphabet.IsRecognizable.isRational`, `DependenceAlphabet.exists_rational_not_recognizable` | Includes witness `{[ab]^n}` with `a ∥ b` |
| §2.2 Pushdown systems & `ConfGraph(P)` (`L302–338`) | `PushdownSystem`, `PushdownSystem.Conf`, `PushdownSystem.Step`, `PushdownSystem.Reach`, `PushdownSystem.confGraphLang`, `PushdownSystem.instConfGraphStructure` | Uses `Mathlib`'s `FirstOrder.Language` & `Structure` |
| §2.2 Definition `def:cpds` (`L359–372`) | `PushdownSystem.IsTPDS` | Conditions `(P1)` and `(P2)` |
| §2.2 Example `E-undecidable` (`L393–474`) | `example_undecidable_empty_domino_counterexample`, `solvable_iff_emptyDomino_or_pcpConfSentence`, `example_undecidable_confFOTheory_uniform`, `example_undecidable_traceFOTheory_uniform` | Uniform FO undecidability via `Cslib.PostCorrespondence.not_computablePred_solvable_bool`; see `## Formalization Notes` for the empty-domino boundary |
| §2.2 Definition `Def-loop-connected` (`L478–549`) | `PushdownSystem.IsSaturated`, `PushdownSystem.IsLoopConnected`, `PushdownSystem.loop_reach`, `nonvacuity_loopConnectedTPDS_witness` | Includes non-degenerate witness of a loop-connected tPDS |
| §2.2 Proposition: coNP-hardness (`L554–583`) | `nfaToTPDS`, `isTPDS_nfaToTPDS`, `isSaturated_nfaToTPDS`, `isLoopConnected_nfaToTPDS_iff`, `unsatToTPDS`, `unsat_iff_isLoopConnected_unsatToTPDS`, `computableInPolyTime_unsatToTPDS`, `proposition_loopConnected_coNPHard_saturated`, `proposition_loopConnected_coNPHard` | Polynomial-time reduction from `Cslib.Complexity.UNSAT` via `CookLevin.UNSAT_coNPComplete` (Muscholl–Petersen NFA loop-connectedness construction proven directly) |
| §2.2 Theorem `T-main` (`L587–595`) | `FinTPDS.theorem_main_uniform`, `FinTPDS.computablePred_confFOTheory_of_loopConnected` | Uniform effective decision procedure (`Primrec`) for FO theory of `ConfGraph(P)` on loop-connected tPDS |
| §2.2 Example `E-MSO` (`L599–614`) | `msoTPDS`, `isTPDS_msoTPDS`, `isSaturated_msoTPDS`, `isLoopConnected_msoTPDS`, `example_MSO_zero_boundary_counterexample`, `msoTPDS_reach_iff`, `msoTPDS_reach_gridNode_iff`, `realize_wangSentence_conf_iff`, `example_MSO_not_computablePred_confMSOTheory`, `example_MSO_not_computablePred_traceMSOTheory` | Unconditional MSO undecidability via `Cslib.WangTile.not_computablePred_tilesQuadrant`; see `## Formalization Notes` for the zero-exponent boundary |
| §2.2 Structure `S(P)` (`L617–632`) | `PushdownSystem.traceStructLang`, `PushdownSystem.instTraceStructStructure` | First-order structure over `TraceMonoid D` |
| §2.2 Lemma `L-reduction` (`L642–683`) | `PushdownSystem.realize_translateFormula`, `PushdownSystem.realize_translateSentence`, `realize_translateConfFOFormula`, `primrec_translateConfFOFormula` | Both semantic (`FirstOrder.Language`) and effective (`Primrec`) translations |
| §2.2 Remark: MSO translation (`L685–694`) | `PushdownSystem.realize_translateMSOFormula`, `PushdownSystem.realize_translateMSOSentence`, `FinConfMSOFormula.toTraceMSO1` | Transfers MSO undecidability from `ConfGraph(P)` to `S(P)` |
| §2.2 Theorem `T-semi-main` (`L707–715`) | `FinTPDS.theorem_semi_main_uniform`, `FinTPDS.computablePred_traceFOTheory_of_loopConnected` | Uniform effective decision procedure (`Primrec`) for FO theory of `S(P)` on loop-connected tPDS |
| §3 Foata normal form & Example `E-eFNF` (`L725–788`) | `DependenceAlphabet.IndepSet`, `DependenceAlphabet.IsEFNF`, `DependenceAlphabet.IsFNF`, `DependenceAlphabet.existsUnique_isFNF_evalFNF`, `DependenceAlphabet.example_eFNF_properties` | Existence and uniqueness of Cartier–Foata normal form proved directly |
| §3 Lemma `L-fnf-product` (`L799–898`) | `DependenceAlphabet.levi_fnf_product` | Factorizations of `[W]` for extended Foata normal forms |
| §3 Definition `D-fnf-automatic` & Example (`L900–966`) | `DependenceAlphabet.relLang`, `DependenceAlphabet.IsFNFAutomatic`, `DependenceAlphabet.example_relLang_pair_square`, `DependenceAlphabet.isRegular_eFNF`, `DependenceAlphabet.isFNFAutomatic_id`, `DependenceAlphabet.IsFNFAutomatic.{union,inter,compl,inv,projLast}` | Effective finite-automaton constructions in `FNFAutomaticOps.lean` and `FNFAutomatic.lean` |
| §3 Lemma: closure under composition (`L970–1007`) | `DependenceAlphabet.isFNFAutomatic_comp` | Effective composition via synchronous projection and right quotient |
| §3 Lemma `L-fnf-vs-rational` & non-closure under concatenation (`L1015–1047`) | `DependenceAlphabet.IsRationalRel`, `DependenceAlphabet.isRationalRel_of_isFNFAutomatic`, `DependenceAlphabet.exists_rational_not_fnfAutomatic`, `DependenceAlphabet.exists_fnfAutomatic_concat_not_fnfAutomatic` | Includes witnesses `[aab]*` and `[a]* · [bc]*` |
| §3 Lemma `L-fnf-sr` (`L1049–1264`) | `DependenceAlphabet.isFNFAutomatic_concat_rec`, `FinNFA.fnfSRNFA`, `FinNFA.primrec_fnfSRNFA` | Effective closure under right-concatenation with `K × L` for recognizable `K, L` |
| §3 Corollary `C-recognizable->fnf-automatic` (`L1270–1285`) | `DependenceAlphabet.isFNFAutomatic_of_isRecognizable`, `DependenceAlphabet.exists_fnfAutomatic_not_recognizable`, `FinNFA.recToFNFNFA`, `FinNFA.primrec_recToFNFNFA` | Includes non-recognizable fnf-automatic witness `{[a^n b^n]}` |
| §4 Proposition `prop:read` (`L1317–1329`) | `PushdownSystem.reachRel_isFNFAutomatic_of_erase`, `FinTPDS.readReachRelNFA`, `FinTPDS.primrec_readReachRelNFA` | Erasing tPDS reachability via `ReachabilityCore.reachRel_of_erase` |
| §4 Lemma `lem:write1` (`L1347–1434`) | `PushdownSystem.exists_recognizable_write_of_loopConnected`, `FinNFA.writeTraceNFA`, `FinNFA.primrec_writeTraceNFA`, `PushdownSystem.acceptsTrace_writeTraceNFA` | Proves effective recognizability directly via Ochmański's theorem (`Ochmanski.lean`) and Kleene state elimination (`LoopConnectedNFA.lean`) |
| §4 Proposition `prop:write` (`L1437–1455`) | `PushdownSystem.reachRel_isFNFAutomatic_of_twinWrite`, `FinTPDS.twinWriteReachRelNFA` | Single-twin-class writing tPDS |
| §4 Theorem `T-reachability-fnf-automatic` (`L1291–1295`, `L1460–1491`) | `PushdownSystem.stepRel_isFNFAutomatic`, `PushdownSystem.stepRel_and_reachRel_isFNFAutomatic`, `FinTPDS.stepRelNFA`, `FinTPDS.reachRelNFA`, `FinTPDS.primrec_reachRelNFA` | Full effective twin-class decomposition (`ReachabilityCore.reachRel_eq_decomp_of_maximal`) |
| §5 Remark: automatic-relation extensions (`L1517–1543`) | `FinTPDS.remark_extra_relation_trace_uniform`, `FinTPDS.remark_extra_relation_conf_uniform`, `FinTPDS.remark_unary_pushdown_property_uniform`, `FinTPDS.remark_unary_recognizable_property_uniform`, `FinTPDS.remark_restricted_reachability_uniform` | Covers arbitrary extra fnf-automatic relations, unary fnf-automatic/recognizable pushdown properties, and restricted loop-connected reachability |

Background literature theorems quoted without proof in the paper for context—D'Osualdo–Meyer–Zetzsche (`main.tex:344–349`), Köcher–Kuske reachability complexity (`main.tex:376–385`), and the automatic-structure extra-quantifier survey citations in the final paragraphs of the Section 5 Remark (`main.tex:1544–1561`)—are external context rather than claims proved in the paper.

## Module Structure

All 26 submodules reside in `Papers/arxiv_2507_15733/` and are re-exported by `Papers/arxiv_2507_15733.lean`:

- **Traces and Foata normal forms**: `MazurkiewiczTrace.lean`, `FoataNormalForm.lean`
- **Pushdown systems and logic interfaces**: `PushdownDefs.lean`, `FinTPDS.lean`, `FOSyntax.lean`, `FOSyntaxPrimrec.lean`, `MSOSyntax.lean`
- **Computable finite automata and fnf-automatic relations**: `PrimrecTools.lean`, `FinNFACore.lean`, `FinNFA.lean`, `FNFAutomaticOps.lean`, `FNFAutomatic.lean`, `FNFRational.lean`, `FNFRelations.lean`
- **Reachability and Ochmański machinery**: `ReachabilityCore.lean`, `TraceAutomata.lean`, `Ochmanski.lean`, `LoopConnectedNFA.lean`, `WriteAutomaton.lean`, `Reachability.lean`
- **First-order decidability**: `AutomaticTheory.lean`, `Decidability.lean`
- **Complexity and undecidability**: `CoNPHardness.lean`, `UndecidabilityPCP.lean`, `MSOGrid.lean`, `UndecidabilityMSO.lean`

## Upstream Dependencies

The formalization builds directly on canonical upstream libraries rather than re-proving foundational infrastructure:

- **`Mathlib`**: `FirstOrder.Language` and `Structure` (`Mathlib.ModelTheory.Syntax`, `Mathlib.ModelTheory.Semantics`), `Language`/`NFA`/`DFA` (`Mathlib.Computability.NFA`, `Mathlib.Computability.DFA`), `Primrec`/`Primcodable`/`ComputablePred` (`Mathlib.Computability.Primrec.List`, `Mathlib.Computability.RE`), `FreeMonoid`, `Finsupp`, `SimpleGraph.Connected`, and finite combinatorics.
- **`Cslib`**: `Cslib.Language.IsRegular` (`Cslib.Computability.Languages.RegularLanguage`).
- **`CslibFrontier`**:
  - `Cslib.PostCorrespondence.{Domino, Solvable, not_computablePred_solvable_bool}` (`CslibFrontier.Computability.PostCorrespondence.*`) for `Example E-undecidable`.
  - `Cslib.WangTile.{WangTile, SeededInstance, TilesQuadrant, not_computablePred_tilesQuadrant}` (`CslibFrontier.Computability.WangTile.*`) for `Example E-MSO`.
  - `Cslib.Complexity.{coNPHard, UNSAT, CookLevin.UNSAT_coNPComplete}` and multi-tape polynomial-time Turing machine reductions (`Turing.MultiTapeTM.ComputableInPolyTime.*`) (`CslibFrontier.Computability.Complexity.*`, `CslibFrontier.Computability.Machines.Turing.MultiTape.*`) for the Section 2.2 coNP-hardness Proposition.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2507.15733`), two boundary slips in intermediate equivalence statements of Examples `E-undecidable` and `E-MSO` came to light. Both leave the paper's stated undecidability conclusions completely intact; we document each with a compiling counterexample witness, a sharp repair, and the full downstream proof under standard Lean axioms.

1. **Empty-domino boundary in Example `E-undecidable` (`main.tex` lines 403–473, `arXiv:2507.15733`)**:
   In `Example E-undecidable`, PCP instances allow arbitrary words $u_i, v_i \in \{a,b\}^*$ (including the empty word $\varepsilon$). However, the constructed tPDS $\mathcal{P}_I$ requires every path $(\iota, [\top]) \vdash^* (q, t_2) \vdash^* (r, t_3)$ to apply at least one transition $\iota \xrightarrow{\top \mid x f(x) \top} q$ with $x \in \{a, b\}$, so $t_3 = [w f(w) \top]$ always has nonempty $w \in \{a, b\}^+$. When an instance contains the empty domino $(\varepsilon, \varepsilon)$ as its only domino, $I_0 = [(\varepsilon, \varepsilon)]$ is PCP-solvable (the nonempty index sequence $[0]$ yields $\varepsilon = \varepsilon$), yet $\varphi$ does not hold in $\mathbb{G}(\mathcal{P}_{I_0})$.
   - Counterexample witness: `Papers.arxiv_2507_15733.example_undecidable_empty_domino_counterexample`.
   - Sharp repair: `Papers.arxiv_2507_15733.solvable_iff_emptyDomino_or_pcpConfSentence` establishes that `Solvable I` holds if and only if either `⟨[], []⟩ ∈ I` or `ConfGraph(pcpTPDS I) ⊨ pcpConfSentence` (equivalently, `Solvable I ↔ ConfGraph(pcpTPDS I) ⊨ pcpConfSentence` whenever `⟨[], []⟩ ∉ I`).
   - Full downstream undecidability: `Papers.arxiv_2507_15733.example_undecidable_confFOTheory_uniform` and `Papers.arxiv_2507_15733.example_undecidable_traceFOTheory_uniform` prove unconditionally that the existential first-order theories of `ConfGraph(P)` and `S(P)` are not uniformly computable across all tPDS (handling the decidable empty-domino check directly inside the reduction).

2. **Zero-exponent boundary in Example `E-MSO` (`main.tex` lines 609–610, `arXiv:2507.15733`)**:
   In `Example E-MSO`, the transitions of $\mathcal{P}$ are $(q, a, aa, q)$ and $(q, b, bb, q)$, which require at least one copy of $a$ (resp. $b$) on the stack before incrementing its multiplicity. Consequently, the literal characterization $(q, [a^k b^\ell]) \vdash^* (q, [a^m b^n]) \iff k \le m \land \ell \le n$ fails at zero exponents: for instance, $(q, [a^0 b^0]) \not\vdash^* (q, [a^1 b^0])$.
   - Counterexample witness: `Papers.arxiv_2507_15733.example_MSO_zero_boundary_counterexample`.
   - Sharp repair: `Papers.arxiv_2507_15733.msoTPDS_reach_iff` proves the exact reachability relation
     $(q, [a^k b^\ell]) \vdash^* (q, [a^m b^n]) \iff (k = 0 \land m = 0 \lor 1 \le k \land k \le m) \land (\ell = 0 \land n = 0 \lor 1 \le \ell \land \ell \le n)$,
     so restricting to the positive quadrant $k, \ell \ge 1$ (namely the set of configurations reachable from $(q, [ab])$) yields an exact isomorphic copy of $(\mathbb{N} \times \mathbb{N}, \le)$ (`Papers.arxiv_2507_15733.msoTPDS_reach_gridNode_iff`).
   - Full downstream undecidability: `Papers.arxiv_2507_15733.example_MSO_not_computablePred_confMSOTheory` and `Papers.arxiv_2507_15733.example_MSO_not_computablePred_traceMSOTheory` prove unconditionally via a primitive-recursive reduction from seeded Wang tiling (`Cslib.WangTile.TilesQuadrant`) that the MSO theories of `ConfGraph(msoTPDS)` and `S(msoTPDS)` are undecidable.

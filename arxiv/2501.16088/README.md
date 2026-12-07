# Automating the Analysis of Quantitative Automata with QuAK

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, automaton constructions, problem reductions,
and worked examples from *Automating the Analysis of Quantitative Automata with QuAK*
(`arXiv:2501.16088`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without additional axioms.

## Source & Attribution

- **Title**: *Automating the Analysis of Quantitative Automata with QuAK*
- **Author(s)**: Marek Chalupa, Thomas A. Henzinger, Nicolas Mazzocchi, N. Ege Saraç
- **Copyright**: Copyright © 2025 Marek Chalupa, Thomas A. Henzinger, Nicolas Mazzocchi, N. Ege Saraç (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16088 (`arXiv:2501.16088v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers the mathematical definitions, decision problems, safety-liveness theory,
automaton constructions (Table 1), reduction trees (Figure 2), and worked examples (Figures 1
and 3) in `arXiv:2501.16088` under standard Lean axioms. Empirical runtime benchmarks and the
C++ implementation architecture of QuAK (Section 4) are outside the scope of mathematical
formalization.

## Modules and Main Results

| Module | Contents & Headline Declarations |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2501_16088/Defs.lean) | `QuantProperty`, `IsSafe`, `safetyClosure`, `IsLive`, `realSafetyClosure`, all seven value functions (`valInf`, `valSup`, `valLimInf`, `valLimSup`, `valLimInfAvg`, `valLimSupAvg`, `valDSum`), `QuantAutomaton`, `Run`, `IsDeterministic`, `val`, `topVal`, `botVal`, `IsNonEmpty`, `IsUniversal`, `IsIncluded`, `IsEquiv`, `IsConstant`, and `IsUltimatelyPeriodic` on `Cslib.ωSequence`. |
| [SafetyLiveness.lean](Papers/arxiv_2501_16088/SafetyLiveness.lean) | Complete-lattice safety/liveness theory (`exists_safetyLiveness_decomposition`, `isSafe_iff_eq_safetyClosure`, `isLive_iff_lt_safetyClosure`), exact Boolean correspondence with `Cslib.Computability.Languages.SafetyLiveness` (`isSafe_prop_iff_cslib`, `safetyClosure_prop_iff_cslib`, `isLive_prop_iff_cslib`), finite-state Kőnig's lemma, and safety of all `Inf`- and `DSum_λ`-automata (`isSafe_valInf`, `isSafe_valDSum`). |
| [Walks.lean](Papers/arxiv_2501_16088/Walks.lean) | Transport-free finite paths (`Path`), reachability (`Reachable`), lasso runs (`lassoRun`, `lassoRun_valLimAvg`), finite-range attainment, and ultimately periodic top-value witnesses for `Inf`, `Sup`, `LimInf`, and `LimSup`. |
| [TopValue.lean](Papers/arxiv_2501_16088/TopValue.lean) | Cycle decomposition, Karp's maximum-mean cycle theorem (`topVal_limitAvg_eq_maxMeanCycle`) with ultimately periodic witnesses (`exists_ultimatelyPeriodic_topVal_valLimInfAvg`, `exists_ultimatelyPeriodic_topVal_valLimSupAvg`), Bellman optimality and stationary lasso witnesses for `DSum_λ`, rational top values (`exists_rat_topVal_six`), and nonemptiness/universality characterizations. |
| [SafetyClosure.lean](Papers/arxiv_2501_16088/SafetyClosure.lean) | Safety-closure automata `safetyClosureAut` (for `LimInf`, `LimSup`, `LimInfAvg`, `LimSupAvg`) and `supSafetyClosureAut` (for `Sup`, evaluated under `valInf`), liveness characterization for all seven value functions (`isLive_automaton_iff_six`, `isLive_automaton_iff_dsum`), and constant-liveness decompositions for `Inf` and `DSum_λ`. |
| [Decomposition.lean](Papers/arxiv_2501_16088/Decomposition.lean) | Subset-guarded liveness component `livenessComponentSub` (`livenessComponentSub_sound`) and nondeterministic safety-liveness decomposition for `LimInf`, `LimSup`, `LimInfAvg`, and `LimSupAvg` (`exists_safetyLiveness_decomp_prefixIndep_four`). |
| [ThreePartDecomp.lean](Papers/arxiv_2501_16088/ThreePartDecomp.lean) | Unguarded 3-part liveness component `livenessComponent3Part`, soundness on all deterministic automata (`livenessComponent3Part_det_sound`), and a 3-state nondeterministic counterexample (`cexAutomaton`, `cexAutomaton_fails_3part_all_four`). |
| [SupDecomposition.lean](Papers/arxiv_2501_16088/SupDecomposition.lean) | Subset-pair liveness component `supLivenessComponent` and full nondeterministic safety-liveness decomposition for `Sup`-automata (`exists_safetyLiveness_decomp_valSup`), completing Table 1 across all seven value functions. |
| [BuchiReductions.lean](Papers/arxiv_2501_16088/BuchiReductions.lean) | Explicit `Cslib.Automata.NA.Buchi` threshold automata (`thresholdLang_isRegular_basic`) and ultimately periodic counterexample witnesses via `Cslib.ωLanguage.IsRegular` closure properties (`exists_ultimatelyPeriodic_inclusion_witness_basic`, `exists_ultimatelyPeriodic_not_universal_basic`, `exists_ultimatelyPeriodic_not_equiv_basic`). |
| [Reductions.lean](Papers/arxiv_2501_16088/Reductions.lean) | Figure 2 inclusion-tree and deterministic top-value-tree reductions: equivalence, universality, basic bottom value, constancy, liveness, basic safety (including cross-function `Sup` safety via `supSafetyClosureAut`), weight negation `negAut` (`det_botVal_eq_neg_topVal`, `det_isConstant_iff_topVal_add_neg`), and deterministic limit-average inclusion via `diffAut` (`det_isIncluded_limitAvg_iff_diff_topVal_le_zero`). |
| [LimitAvgReductions.lean](Papers/arxiv_2501_16088/LimitAvgReductions.lean) | Figure 2 nondeterministic limit-average reductions: Bellman–Ford potential reweighting `potReweightAut` reducing constancy to `LimInf` universality (`isConstant_limitAvg_iff_limInf_universal`), and subset-shifted `safeDiffAut` reducing safety to constancy (`isSafe_limitAvg_iff_shifted_isConstant`), both with ultimately periodic witnesses. |
| [Examples.lean](Papers/arxiv_2501_16088/Examples.lean) | Worked examples from Figures 1 and 3: `quakA`, `quakB`, `quakC`, nondeterminism of `quakA`, determinism of `quakB`, exact closed-form evaluations (`quakA_val_eq`, `quakB_val_eq`), safety closure (`quakB_eq_safetyClosure`), safety-liveness decomposition (`quakA_safetyLiveness_decomp`), and the Figure 3 queries (`quakA_isNonEmpty_five`, `quakA_not_isSafe`). |

## Upstream Library Reuse

This formalization builds directly on Mathlib and CSLib:

- `Cslib.Foundations.Data.OmegaSequence.Defs` and `Cslib.Foundations.Data.OmegaSequence.Flatten`
  (`Cslib.ωSequence`, `++ω`, `take`, `drop`, `map`, `flatten`).
- `Cslib.Computability.Languages.SafetyLiveness` (`Cslib.ωLanguage.IsSafety`,
  `Cslib.ωLanguage.IsLiveness`, `Cslib.ωLanguage.closure`, bridged 1:1 to our complete-lattice
  definitions on `Prop`).
- `Cslib.Computability.Automata.NA.Basic` (`Cslib.Automata.NA.Buchi`, `ωAcceptor.language`).
- `Cslib.Computability.Languages.OmegaRegularLanguage` (`Cslib.ωLanguage.IsRegular`,
  `isRegular_iff`, `IsRegular.compl`, `IsRegular.inf`, `IsRegular.eq_fin_iSup_hmul_omegaPow`).

## Formalization Notes

During formalization of `arXiv:2501.16088`, three small statement and presentation discrepancies
were identified in the compiled LaTeX source; each is documented with a compiling Lean proof under
standard Lean axioms:

1. **Scope of the unguarded 3-part liveness component (`main.tex:452`, `arXiv:2501.16088`):**
   Section 2.1 (Quantitative Automata Problems) describes constructing a liveness component `C`
   for a prefix-independent automaton `A` from three parts (a copy of `A`, a copy of `A` with
   top-value cycles, and a `⊥`-sink) by allowing jumps from a state `q` to the second copy
   whenever `topVal(q)` reaches the maximal value along the run. When `A` is deterministic (or
   when all simultaneously reachable states share the same top value, as in Figure 1's `quakA` /
   `quakC`), this 3-part construction is sound, as verified in
   `Papers.arxiv_2501_16088.livenessComponent3Part_det_sound` and
   `Papers.arxiv_2501_16088.quakA_safetyLiveness_decomp`. On general nondeterministic automata,
   however, a branch at a lower-top-value state `q₁` can jump to the `⊤_A`-cycle even when another
   reachable state `q₂` on the same prefix has strictly higher top value, causing `C(w) = ⊤_A` and
   `min(SafetyCl(A)(w), C(w)) > A(w)`. A 3-state nondeterministic counterexample is proved for all
   four prefix-independent value functions (`LimInf`, `LimSup`, `LimInfAvg`, `LimSupAvg`) in
   `Papers.arxiv_2501_16088.cexAutomaton_fails_3part_all_four` (`5 ≠ min(10, 10)`). Tracking the
   subset of reachable states to guard the jump resolves the issue for arbitrary nondeterministic
   automata (`Papers.arxiv_2501_16088.livenessComponentSub_sound`,
   `Papers.arxiv_2501_16088.exists_safetyLiveness_decomp_prefixIndep_four`).
2. **Return value of `isNonEmpty(LimInfAvg, 5)` in Figure 3 (`main.tex:557`, `arXiv:2501.16088`):**
   The caption and prose around Figure 3 state that `A->isNonEmpty(LimInfAvg, 5, &witEmpt)`
   returns `false` (reflecting the negated `isEmpty` convention). Since `quakA` attains
   `A(hi^ω) = 6 ≥ 5`, `quakA` is in fact nonempty for threshold `5`, as verified in
   `Papers.arxiv_2501_16088.quakA_isNonEmpty_five`.
3. **Target node label typo in the Figure 1 TikZ diagram (`main.tex:330`, `arXiv:2501.16088`):**
   In the TikZ source for the safety-closure automaton `B` (`fig:avgDecomp`), the edge `(q0, lo:4)`
   references `(q2)` rather than the declared state `(q)` on `main.tex:326`. Our formalization
   `Papers.arxiv_2501_16088.quakB` connects `q₀` to `q` as mathematically intended and matches
   the exact safety closure of `quakA` (`Papers.arxiv_2501_16088.quakB_eq_safetyClosure`).

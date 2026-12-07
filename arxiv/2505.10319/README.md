# Deconstructing Subset Construction -- Reducing While Determinizing (`arXiv:2505.10319`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of John Nicol and Markus Frohme, *"Deconstructing Subset
Construction -- Reducing While Determinizing"* (`arXiv:2505.10319`).

## Source & Attribution

- **Title**: *Deconstructing Subset Construction -- Reducing While Determinizing*
- **Author(s)**: John Nicol, Markus Frohme
- **Copyright**: Copyright © 2025 John Nicol, Markus Frohme (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.10319 (`arXiv:2505.10319`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Incomplete proofs (`sorry` / `admit`)**: None

## Scope & Upstream Foundations

This formalization covers all mathematical definitions, algebraic identities, Algorithm 1 (OTF)
termination, correctness, canonization, and complexity claims, both equivalence registries (CCL and
CCLS), Brzozowski's theorem and all eight Table-1 canonization configurations (`SC`, `SC-S`, `OTF`,
`OTF-S`, `BRZ`, `BRZ-S`, `BRZ-OTF`, `BRZ-OTF-S`), adaptive minimization threshold properties, and
the modular Tabakov–Vardi transition invariant from `main.tex`.
Empirical benchmark measurements in Section 5 (Walnut and synthetic random-NFA survival plots and
minimization-count tables) are experimental evaluations outside the scope of formal proof.

Core automata, transition-system, and language carriers are reused directly from upstream
libraries rather than re-implemented:

- `Cslib.Computability.Automata.NA.{Basic,ToDA,Reverse}` (`NA.FinAcc`, subset construction
  `toDAFinAcc`, automaton reversal `reverse`)
- `Cslib.Computability.Automata.DA.{Basic,ToNA}` (`DA.FinAcc`)
- `Cslib.Foundations.Semantics.LTS.{Basic,Simulation,Bisimulation,SetImage}` (`LTS`, `MTr`,
  `IsHomSimulation`, `IsHomBisimulation`, `setImage`)
- `Cslib.Computability.Languages.MyhillNerode` (`NerodeCongruence`, `NerodeQuotient`,
  `IsMinimalAutomaton`, `dfa_num_state_ge`, `dfa_num_state_min`, `unique_minimal`)
- `Mathlib.Computability.Language` (`Language`) and `Mathlib.Order.{Antichain,Interval.Set.OrdConnected}`

## Module Structure

All declarations live inside `namespace Papers.arxiv_2505_10319` and are exported via
`Papers/arxiv_2505_10319.lean`:

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `Automata.lean` | §2.1–2.2, §5.1.2 | `stateLang`, `metastateLang`, `IsDFA`, `IsFASimulation`, `IsFABisimulation`, `FASimilarity`, `FASimulationEquiv`, `FABisimilarity`, `exists_faSimulationEquiv_not_faBisimilarity`, `quotientNA_bisim_language_eq`, `quotientNA_simEquiv_language_eq`, `faSimilarity_simQuotient_antisymm`, `da_bisimQuotient_isMinimal`, `trimNA_language_eq`, `subset_construction_language_eq`, `canonical_minimal_dfa_unique` |
| `ConvexityLattice.lean` | §2.3, §4.1 | `IsJoinSubsemilattice`, `convexityClosure`, `minimalElements`, `exampleL1_convexityClosure`, `metastateLang_union_eq_of_eq` (Eq. 1), `metastateLang_eq_of_subset_union` (Eq. 2), `metastateLang_eq_of_mem_convexityClosure`, `ConvexLattice`, `ConvexLattice.merge`, `ConvexLattice.IsLangSound.merge`, `ConvexLattice.mergeComparisonCost_eq` |
| `PartialMinimize.lean` | §3.2–3.3 | `reachableDA`, `PartialDFA`, `StateSignature`, `optionRel`, `PartialDFA.signature`, `refineRel`, `refineEquiv`, `PartialDFA.minimize`, `refineEquiv_stabilizes`, `refineEquiv_unexplored_iff`, `refineEquiv_lang_eq`, `minimize_wellFormed`, `minimize_langConsistent`, `minimize_isMinimal_of_explored` |
| `OTF.lean` | §3.1–3.3 | `EquivalenceRegistry`, `RegistrySpec`, `RegistryBindingPreserving`, `ThresholdPred`, `OTFState`, `otfRun`, `otfPotential`, `otfRun_terminates_and_correct`, `otfCanonize_isMinimal`, `hashRegistry`, `hashRegistryNoOp`, `hashRegistrySpec`, `subsetConstruction_via_otf` |
| `OTFVariants.lean` | §3.3 | `OTFPairedState`, `otfRunPaired`, `otfRunPaired_terminates_and_correct`, `sipserNFA`, `exists_nfa_exponential_dfa_blowup` |
| `CCLRegistry.lean` | §4.1–4.2 | `CCLState`, `cclRegistry`, `cclRegistrySpec`, `otf_ccl_terminates_and_correct`, `otf_ccl_canonize_isMinimal`, `cclLookupComparisons_le`, `IsSimPartialOrder`, `isSimPartialOrder_simQuotient`, `simPrune`, `simSaturate`, `metastateLang_simPrune`, `metastateLang_simSaturate`, `metastateLang_eq_of_between_prune_saturate` |
| `CCLSRegistry.lean` | §4.2 | `CCLSState`, `cclsRegistry`, `cclsRegistrySpec`, `otf_ccls_terminates_and_correct`, `otf_ccls_canonize_isMinimal`, `ccls_strictly_stronger_put_coverage`, `cclsRegistryUnordered`, `cclsRegistryUnorderedSpec`, `otfPaired_cclsUnordered_terminates_and_correct` |
| `Applications.lean` | §1, §3.3, §5.1–5.2 | `brzozowskiPhase2`, `brzozowski_isMinimal`, `brz_classic_isMinimal`, `brz_otf_isMinimal`, `sc_canonize_isMinimal`, `sc_s_canonize_isMinimal`, `brz_sc_s_isMinimal`, `brz_ccl_isMinimal`, `brz_ccls_isMinimal`, `AdaptiveThresholdState`, `adaptiveThreshold`, `adaptiveThresholdUpdate_ge_floor`, `adaptiveThresholdUpdate_le_cap`, `adaptiveThresholdUpdate_mono_inc`, `adaptiveThresholdUpdate_mono_dec`, `adaptiveThreshold_preserves_inv`, `IsModularNFA`, `IsModularNFA.mtr_mod` |
| `Counterexample.lean` | §3.2, §4.2 | `counterNFA`, `counterSim`, `counterSim_isSimPartialOrder`, `counterSim_iff_faSimilarity`, `unordered_ccls_algorithm1_counterexample`, `counterNFA_ccls_repair_correct`, `counterNFA_paired_repair_correct`, `modularWitnessNFA`, `intended_domain_nonvacuity_witness` |

## Formalization Notes

### Interaction between Algorithm 1 Line 14 and Unordered-Scan CCLS (`main.tex:294-295, 470, 478`, `arXiv:2505.10319`)

In Algorithm 1 (`main.tex:294-295`), each loop iteration pops a pending metastate $C$ from the
worklist $Q$ and resolves its DFA state identifier via $c' \leftarrow \text{GET}_R(C)$, rather than
storing the pair $(C, c')$ on $Q$.

- For **CCL** (`main.tex:422-445`), `PUT(Q, q)` always inserts $(Q, q)$ into the singleton table,
  intermediate minimization never merges unexplored states (`refineEquiv_unexplored_iff`), and
  `GET(Q)` checks singletons before scanning merged lattices (`main.tex:437`). Thus every pending
  unexplored state keeps its exact registry binding (`cclRegistrySpec : RegistryBindingPreserving`),
  and Algorithm 1 + CCL is unconditionally sound (`otf_ccl_terminates_and_correct`).
- For **CCLS** (`main.tex:470, 478`), when $Q_p \neq Q_s$, the prose skips the singleton table and
  inserts an interval lattice $[Q_p, Q_s] \mapsto q$ directly into the unordered set of lattices.
  If a subsequent intermediate minimization unifies two explored states into a merged lattice that
  also covers $Q_p$, and `GET` visits that merged lattice before $q$'s own lattice, then line 14
  returns the already-explored merged state instead of $q$, leaving $q$ permanently unexplored with
  missing outgoing transitions.

This edge case is formally witnessed under standard Lean axioms on a concrete 9-state, 3-symbol,
already simulation-equivalence-minimal NFA (`counterNFA`, where `counterSim_iff_faSimilarity` shows
`counterSim` is exact `FASimilarity counterNFA` and antisymmetric):

- **Counterexample witness**: `Papers.arxiv_2505_10319.unordered_ccls_algorithm1_counterexample`
  proves that running literal `otfRun` on `counterNFA` with `cclsRegistryUnordered counterSim` and
  `alwaysThreshold (Fin 3)` terminates in 8 steps with `queue = []`, leaves reachable state `1`
  unexplored (`1 ∈ fin.dfa.states ∧ 1 ∉ fin.dfa.explored`), and rejects `[0, 2] ∈ language counterNFA`,
  so `language fin.dfa.toNAFinAcc ≠ language counterNFA`.
- **Repair 1 (direct-indexed CCLS)**: retaining a direct map `Q_p ↦ q` for unmerged `PUT` entries
  checked before scanning merged lattices (while still adding the `[Q_p, Q_s]` interval lattice for
  full CCLS `PUT` coverage) satisfies `RegistryBindingPreserving` (`cclsRegistrySpec`), restoring
  unconditional correctness and canonization for literal Algorithm 1
  (`otf_ccls_terminates_and_correct`, `otf_ccls_canonize_isMinimal`,
  `counterNFA_ccls_repair_correct`).
- **Repair 2 (worklist-paired OTF)**: storing `(C, c')` pairs directly on the worklist `Q`
  (`otfRunPaired`) removes the binding-preservation requirement altogether; `otfRunPaired` is
  unconditionally sound under `RegistrySpec` alone, including for the literal unordered-scan CCLS
  registry (`otfPaired_cclsUnordered_terminates_and_correct`, `counterNFA_paired_repair_correct`).

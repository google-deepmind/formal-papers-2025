# Derandomizing Isolation In Catalytic Logspace (`arXiv:2512.09374`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of V. Arvind, Srijan Chakraborty, and Samir Datta,
*Derandomizing Isolation In Catalytic Logspace* (`arXiv:2512.09374`), under standard Lean axioms
with zero `sorry`s.

## Source & Attribution

- **Title**: *Derandomizing Isolation In Catalytic Logspace*
- **Author(s)**: V. Arvind, Srijan Chakraborty, Samir Datta
- **Copyright**: Copyright © 2026 V. Arvind, Srijan Chakraborty, Samir Datta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09374 (`arXiv:2512.09374v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every compiled definition, proposition, lemma, theorem, and corollary across `prelims.tex`,
`search.tex`, `oracle.tex`, `log2.tex`, `reach.tex`, and `circuit.tex` is formalized in
`namespace Papers.arxiv_2512_09374` and exported from `Papers/arxiv_2512_09374.lean`:

### Preliminaries (`prelims.tex`)

| Paper item (`file.tex:line`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Prop. `nlhard` (`prelims.tex:40-42`) | `nlhard_layered_reduction` | `ReachabilityCatalyticCore.lean` |
| Prop. `sachard` (`prelims.tex:43-45`) | `proposition_sachard` | `CircuitSacHard.lean` |
| Def. Catalytic TM (`prelims.tex:61-69`) | `CatalyticTM`, `CatalyticOracleTM`, `CTISP`, `CSPACE`, `CL`, `CLP` | `CatalyticMachine.lean` |
| Def. `UTISP` (`prelims.tex:47`) | `UTISP`, `mem_UL_iff_exists_mem_UTISP_poly` | `UnambiguousClassesCore.lean`, `UnambiguousClasses.lean` |
| Lemma (`BCKLS14`, `prelims.tex:73-75`) | `UniformTC1_subset_CL`, `UniformTC1_subset_CLP` | `ThresholdCatalytic.lean` |

### Search to Decision (`search.tex`)

| Paper item (`file.tex:line`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. search / isolation (`search.tex:86-96`) | `IsMinWitness`, `IsMinIsolating`, `IsThresholdElement` | `SearchToDecisionDefs.lean` |
| Claim `claim:1` (`search.tex:167-175`) | `claim1_threshold_of_not_minIsolating`, `recomp_weight_recovery` | `SearchToDecisionDefs.lean` |
| Thm. `thm:srch` (`search.tex:138-144`) & Alg. `alg:search`/`alg:recomp` | `minWeightSearch_CLSearchWithOracle`, `searchToWeightedDecision_CLSearchWithOracle`, `minWeightSearch_CLPSearchWithOracle_of_fixedCard` | `SearchToDecision.lean`, `SearchToDecisionCLP.lean` |
| Cor. `cor:srch` (`search.tex:291-297`) | `minWeightSearch_CLSearch`, `searchToWeightedDecision_CLSearch`, `minWeightSearch_CLPSearch_of_fixedCard` | `SearchToDecision.lean`, `SearchToDecisionCLP.lean` |
| Cor. `cor:srchalgos` (1) (`search.tex:304-313`) & `CLP` remark (`search.tex:397-411`) | `minWeightPlanarMatching_CLPSearch`, `minWeightPlanarMatching_CLSearch` | `SearchApplicationsPlanar.lean` |
| Cor. `cor:srchalgos` (2) (`search.tex:304-313`) | `minWeightPlanarRedBlueMatching_CLPSearch`, `minWeightPlanarRedBlueMatching_CLSearch` | `SearchApplicationsPlanar.lean` |
| Cor. `cor:srchalgos` (3) (`search.tex:304-313`) | `minWeightArborescence_CLPSearch`, `minWeightArborescence_CLSearch`, `minWeightOutArborescence_CLPSearch`, `minWeightOutArborescence_CLSearch` | `SearchApplicationsArb.lean` |

### Catalytic Logspace with an NP Oracle (`oracle.tex`)

| Paper item (`file.tex:line`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma `lemma:clzp` & Claim (`oracle.tex:3-48`) | `CLWithOracle_subset_ZPPWithOracle` | `OracleCatalyticZPPBase.lean` |
| Def. `def:or` (`oracle.tex:167-186`) | `OneWayInPlace`, `CLNonAdaptiveRounds`, `CLNonAdaptiveRoundsNP`, `CLNonAdaptiveRoundsStrong` | `OneWayInPlaceDefs.lean`, `OneWayInPlace.lean`, `OracleCatalyticDefs.lean` |
| Lemma `lem:cltoz` & Remark (`oracle.tex:188-236`) | `CLNonAdaptiveRounds_subset_ZPPWithOracle`, `CLNonAdaptiveRoundsStrong_subset_ZPPWithOracle`, `CLNonAdaptiveRoundsNP_subset_ZPPWithNPLog` | `OracleCatalyticZPP.lean`, `OracleCatalyticZPPNP.lean` |
| Unique-SAT Lemma (`oracle.tex:248-264`) | `uniqueSAT_reduction_mem_CLNonAdaptiveRoundsNP_two` | `OracleCatalyticSAT.lean` |
| Thm. `thm:fsat` (`oracle.tex:266-275`) | `searchSAT_mem_CLNonAdaptiveRoundsNP_two` | `OracleCatalyticSAT.lean` |
| Thm. `lemma:wig` (`oracle.tex:285-288`) & Thm. (`oracle.tex:293-314`) | `BPP_subset_CLNonAdaptiveRoundsNP_two`, `MA_subset_CLNonAdaptiveRoundsNP_two`, `coMA_subset_CLNonAdaptiveRoundsNP_two`, `ZPPWithNP1_subset_CLNonAdaptiveRoundsNP_two` | `OracleCatalyticDerand.lean`, `OracleCatalyticDerandZPP1.lean` |

### Reachability in Catalytic Unambiguous Logspace (`log2.tex`, `reach.tex`)

| Paper item (`file.tex:line`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. `def:isor` (`log2.tex:5-7`) | `IsMinIsolatingPair`, `IsMinIsolatingBlocks` | `ReachabilityCatalyticCore.lean` |
| Lemma `lemma:hash` (`log2.tex:41-49`) | `cwPrime`, `cwHash`, `universal_hashing_lemma`, `cwHashBits_inSpace` | `UniversalHashing.lean` |
| Def. `def:weight` & Lemma `lemma:goodhash` (`log2.tex:62-74`) | `reachWeightV`, `reach_goodhash_lemma` | `ReachabilityCatalyticCore.lean` |
| Alg. `alg:weights0` & Lemma `lemma:wcheck` (`reach.tex:10-38`) | `lemma_wcheck_blocks`, `lemma_wcheck` | `ReachabilityWeightCheck.lean` |
| Alg. `alg:comp1`/`alg:comp`/`alg:decomp` (`log2.tex:83-219`) | `hashCompMachine`, `hashCompWitnessMachine`, `hashComp_mem_CTISPWithOracle_of_constructible` | `CatalyticHashCompress*.lean` |
| Lemma `lemma:check` (`log2.tex:132-157`) | `lemma_check_of_constructible`, `lemma_check` | `ReachabilityCatalytic.lean` |
| Thm. `thm:nl` (`log2.tex:117-123`) | `thm_nl_of_constructible`, `thm_nl` | `ReachabilityCatalytic.lean` |
| Cor. `cor:nl` (`log2.tex:163-182`) | `cor_nl` | `ReachabilityCatalytic.lean` |

### Isolating Proof Trees (`circuit.tex`)

| Paper item (`file.tex:line`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. normal-form layered `SAC^1` circuit & proof tree (`circuit.tex:18-32`) | `LayeredSemiUnboundedCircuit`, `ProofTree`, `IsMinIsolatingUpto` | `CslibFrontier`, `CircuitCatalyticCore.lean` |
| Lemma `lemma:treeweights` (`circuit.tex:43-58`) | `circuitWeight`, `lemma_treeweights`, `filter_range_bad_circuit_le` | `CircuitCatalyticCore.lean` |
| Lemma `lemma:wcheck0` (`circuit.tex:60-75`) | `lemma_wcheck0_inst`, `lemma_wcheck0` | `CircuitWeightCheck.lean` |
| Lemma `lemma:sac1` (`circuit.tex:88-175`) | `lemma_sac1_of_constructible`, `lemma_sac1` | `CircuitCatalytic.lean` |
| Thm. `thm:cir` (`circuit.tex:177-183`) | `thm_cir_of_constructible`, `thm_cir` | `CircuitCatalytic.lean` |
| Corollary (`circuit.tex:184-191`) | `cor_cir` | `CircuitCatalytic.lean` |

For Theorems `thm:nl`, `thm:cir` and Lemmas `lemma:check`, `lemma:sac1`, the formalization proves
both general statements parameterized by any logspace-constructible block-step function
`ΔFn = Θ(log^α n)` for real `α ∈ [0, 1/2]` (`*_of_constructible`) and unconditional instantiations
for every rational `α ∈ [0, 1/2]` (`lemma_check`, `thm_nl`, `lemma_sac1`, `thm_cir`) using an
explicit logspace binary-search integer root `ratLogAlpha`.

### Joint Non-Vacuity Witnesses

`NonVacuity.lean` provides unconditional, non-degenerate joint-hypothesis witnesses inhabiting the
structures, complexity classes, and headline theorems on concrete multi-element instances (e.g.,
4-vertex planar graphs with multiple perfect matchings, 3-vertex directed graphs, multi-clause CNF
formulas, multi-path layered digraphs, and normal-form layered semi-unbounded circuits).

## Formalization Notes

Three minor typographical or edge-case points in `arXiv:2512.09374` surfaced during formalization;
each is documented with a compiling witness theorem under standard Lean axioms and repaired in the
corresponding proofs without changing any theorem statement:

1. **Inverted membership test in `alg:search` line 23 (`search.tex:448`, `arXiv:2512.09374`)**:
   In the prose at `search.tex:120-121`, once a min-isolating weighting `W_i` with minimum weight
   `W^{min}` has been found, an element `e` belongs to the unique minimum-weight witness `y*` iff
   raising `W_i(e)` to `W^{min} + 1` leaves no witness of weight `≤ W^{min}` (i.e., `(x, W', W^{min}) ∉ L_w`).
   Line 23 of `alg:search` (`search.tex:448`) prints `∈ L_w` instead of `∉ L_w`.
   `Papers.arxiv_2512_09374.search_alg_line448_typo_witness` exhibits the concrete instance
   `m = 1`, `F = {fun _ => true}`, `W = fun _ => 1` where `y* 0 = true` yet
   `¬ (∃ z ∈ F, subsetWeight (update W 0 2) z ≤ 1)`. The formalization uses the correct
   equivalence `unique_min_mem_iff_not_weightedDecision` throughout `SearchToDecision.lean` and
   `SearchToDecisionCLP.lean`.

2. **Zero-weight false-threshold edge case in `alg:search` line 14 (`search.tex:154, 439`,
   `arXiv:2512.09374`)**:
   When a coordinate weight `W(e) = 0` is permitted, a min-isolating weighting whose unique minimum
   witness does not contain `e` can satisfy both threshold queries in `alg:search` line 14.
   `Papers.arxiv_2512_09374.search_zero_weight_false_threshold_witness` exhibits this on `m = 1`,
   `F = {fun _ => false}`, `W = fun _ => 0`. Shifting catalytic coordinate weights by `+ 1`
   (`v_i(e) + 1 ∈ [1, 2^b]`, proved positive in `combinedWeight_pos`) avoids zero weights while
   preserving exact bijective recovery in `recomp_weight_recovery` and all bounds of `thm:srch`,
   `cor:srch`, and `cor:srchalgos`.

3. **Target weight in query `q_3` of the unique-SAT lemma (`oracle.tex:260`, `arXiv:2512.09374`)**:
   The proof of the unique-SAT reduction defines
   `q_3 = query(φ ∧ (x_j = 0), W_i, w* - W_i(j))`. Since fixing `x_j = 0` contributes `0` (not
   `W_i(j)`) to the assignment weight, the intended threshold is `w*` rather than `w* - W_i(j)`.
   `Papers.arxiv_2512_09374.oracle_uniqueSAT_q3_typo_witness` verifies this on
   `φ = (¬x_0) ∧ x_1` with `W(0) = 2, W(1) = 3` and unique solution `[false, true]` of weight
   `w* = 3`. `OracleCatalyticSAT.lean` uses target weight `w*` for `q_3` and proves both the
   unique-SAT lemma and `FSAT ∈ CL^{NP}_{2-round}` (`thm:fsat`).

## Upstream Libraries Reused

- **`Mathlib`**: matrices, determinants, permutations, primes (`Nat.Prime`, Bertrand's postulate),
  polynomials, finite sets, and real/rational arithmetic.
- **`TauCeti`**: `TauCeti.PerfectMatching` (for Pfaffians and Kasteleyn orientations).
- **`Cslib` & `CslibFrontier`**: multi-tape deterministic/nondeterministic/counting Turing machines
  (`Turing.MultiTapeTM`, `Turing.MultiTapeNTM`, `Turing.MultiTapeCTM`), `Turing.AuxPDA` and
  `Turing.CountingAuxPDA`, complexity classes (`L`, `NL`, `UL`, `USPACE`, `LogCFL`, `UAuxPDA`,
  `NP`, `BPP`, `MA`, `PSPACE`, `ZPP`), `STCON` and `SAT` completeness, `LayeredDigraph`,
  `LayeredSemiUnboundedCircuit` and `AuxPDACompiler`, and logspace `QueryMachine` compilation.

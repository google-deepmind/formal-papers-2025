# Synthesiz3 This: an SMT-Based Approach for Synthesis with Uncomputable Symbols

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Petra Hozzová and Nikolaj Bjørner, *"Synthesiz3 This: an SMT-Based Approach for Synthesis with Uncomputable Symbols"* (`arXiv:2504.16536v3`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using Mathlib's `FirstOrder.Language`, `Submodule`, and `Hyperreal` frameworks.

## Source & Attribution

- **Title**: *Synthesiz3 This: an SMT-Based Approach for Synthesis with Uncomputable Symbols*
- **Author(s)**: Petra Hozzová, Nikolaj Bjørner
- **Copyright**: Copyright © 2025 Petra Hozzová, Nikolaj Bjørner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16536 (`arXiv:2504.16536v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2504_16536` and are exported via [`Papers/arxiv_2504_16536.lean`](Papers/arxiv_2504_16536/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2504_16536/Defs.lean) | First-order semantics (`CompModel`, `ModelClass`, `HoldsForallUncomp`), Definitions 1, 2, and 5 (1st–3rd Definitions: `SynthProblem`, `IsTotalRealizer`, `IsPartialSolution`, `IsEMBPY`, `IsEMBPUncomp`, `IsEMBPR`), `CaseProgram`, `Literal`, and `IsUnsatCore`. |
| [`SynthesisAlgorithm.lean`](Papers/arxiv_2504_16536/SynthesisAlgorithm.lean) | Algorithm 1 (`SynthStep`, `SynthRun`, `ExactSynthStep`, `ExactSynthRun`), Proposition 3 (1st Proposition, `prop:synthesis-correctness`: soundness, counterexample to Part 2 under weak implicants, sharp exact-projection repair, and non-vacuity witness), and Remark 4 (1st Remark, `remark:completeness`). |
| [`Examples.lean`](Papers/arxiv_2504_16536/Examples.lean) | Examples 1–5 and Section 3.2 (2-knapsack, half-of-even, Workshop total realizer and Algorithm 1 run, partial synthesis examples, and finite QF interpolant impossibility). |
| [`ExistentialProjection.lean`](Papers/arxiv_2504_16536/ExistentialProjection.lean) | Definitions 6–8 and 11 (4th–7th Definitions: congruence-preserving partitions, E-graphs with proof-tree justifications, computable representatives `rep_c`, Ackermann-closed EUF+LIA), Algorithm 2, Proposition 9 (2nd Proposition, `prop:embpr-euf`, with coarse-partition counterexample), Remark 10 (2nd Remark, `remark:embpr-euf`), and Examples 6–7. |
| [`UniversalProjection.lean`](Papers/arxiv_2504_16536/UniversalProjection.lean) | Core-projection equivalence chain, NNF polarity sufficiency, Algorithm 3 (`UProjState`, `UProjStep`, `UProjExec`), Proposition 13 (3rd Proposition, `prop:uproject-correct`), and Remark 14 (4th Remark, `remark:umbp`: termination and completeness). |
| [`UniversalProjectionExamples.lean`](Papers/arxiv_2504_16536/UniversalProjectionExamples.lean) | Examples 8 and 9 (`example_8_fu_is_a`, `example_9_workshop`). |
| [`UniqueFunctions.lean`](Papers/arxiv_2504_16536/UniqueFunctions.lean) | Section 5.1 (EUF justification extraction and Example 10), Section 5.2 (LRA dual tableau reductions and pivot equivalence), and Section 5.3 (EUF+LRA calculus `EufLraDerives`, printed swapped-`Gauss` counterexample, soundness over `ℝ` and `Hyperreal`, and finite saturation). |
| [`UniqueFunctionsComplete.lean`](Papers/arxiv_2504_16536/UniqueFunctionsComplete.lean) | Completeness of `EufLraDerives` over both `Hyperreal` (`ℝ*`) and standard `ℝ`, full Proposition 15 (4th Proposition, `prop:euf-lra-unique`, `proposition_4_euf_lra_unique`), and unconditional non-vacuity witness (`proposition_4_non_vacuity_witness`). |

## Source-to-Lean Mapping

Every compiled definition, algorithm, proposition, remark, and mathematical example in `main.tex` (`arXiv:2504.16536v3`) is mapped below. Because `main.tex` shares a single LaTeX `theorem` counter across `Definition`, `Proposition`, and `Remark` environments, both the compiled shared-counter numbers and the per-environment numbers (matching the Lean declaration names) are listed below to avoid ambiguity. (Section 6 *Implementation and Evaluation* contains empirical benchmarks rather than formal claims, and Remark 12 / 3rd Remark `remark:embp` at `main.tex:644–647` is an informational Z3 implementation summary.)

| Paper Item (`main.tex` lines) | Lean Declaration(s) in `Papers.arxiv_2504_16536` |
| :--- | :--- |
| Definition 1 (1st Definition): Total Function Synthesis (`274–291`) | `SynthProblem`, `IsTotalRealizer` |
| Example 1: 2-knapsack (`294–316`) | `knapsackValidPick`, `knapsackRealizer`, `example_1_knapsack_realizer` |
| Section 3.2: Half of even integer (`322–332`) | `section_3_2_half_of_even` |
| Example 2: Workshop specification (`334–347`) | `workshopCompLang`, `workshopUncompLang`, `workshopSpec`, `example_2_workshop_total` |
| Definition 2 (2nd Definition, `def:partial-synth`, `353–363`) | `CaseProgram`, `SatisfiesSufficientCond`, `SatisfiesMaximalCond`, `IsPartialSolution` |
| Example 3 (`ex:qy_or_aby`, `372–379`) | `example_3_qy_or_aby_solution`, `example_3_pu_no_maximal_solution` |
| Example 4 (`ex:no-finite-qf-interpolant`, `381–394`) | `IntPFormula`, `example_4_no_finite_qf_interpolant` |
| Algorithm 1 (`alg:skolem-synthesis`, `413–428`) | `SynthState`, `SynthStep`, `SynthRun`, `SynthTerminated`, `ExactSynthStep`, `ExactSynthRun` |
| Proposition 3 (1st Proposition, `prop:synthesis-correctness`, `433–438`) | `proposition_1_terminated_invariant`, `proposition_1_part1`, `proposition_1_part2_counterexample`, `proposition_1_part2_exact_repaired`, `proposition_1_part2_exact_witness` |
| Remark 4 (1st Remark, `remark:completeness`, `445–448`) | `remark_1_completeness_finite_family` |
| Example 5 (`ex:workshop`, `451–470`) | `example_5_workshop_algorithm1_run` |
| Definition 5 (3rd Definition): `∃MBP` and `∃MBPR` (`501–511`) | `IsEMBPY`, `IsEMBPUncomp`, `IsEMBPR`, `isEMBPR_exists_iff_exists_sat_subst` |
| Definition 6 (4th Definition, `def:cpp`, `525–529`) | `SubtermClosed`, `IsCongruencePreservingPartition`, `IsCongruenceRel`, `modelPartition_isCongruencePreserving`, `congClosurePartition_isCongruencePreserving`, `congClosureSetoid_le` |
| Definition 7 (5th Definition, `def:egraph`, `532–550`) | `EGraph`, `EGraph.root`, `egraphOfLiterals` |
| Definition 8 (6th Definition, `def:reprc`, `554–569`) | `IsComputableRep`, `isComputableRep_realize`, `exists_isComputableRep` |
| Algorithm 2 (`alg:embpr-euf`, `575–586`) & Proposition 9 (2nd Proposition, `prop:embpr-euf`, `588–607`) | `embprCandidates`, `proposition_2_embpr_euf`, `proposition_2_coarse_partition_counterexample` |
| Remark 10 (2nd Remark, `remark:embpr-euf`, `610–613`) | `remark_embpr_not_equiv_exists` |
| Example 6 (`616–620`) | `example_6_1_no_realizer`, `example_6_2_no_realizer` |
| Example 7 (`ex:workshop-embpr`, `622–628`) | `example_7_workshop_embpr` |
| Definition 11 (7th Definition): `∃MBPR` for LIA + EUF (`633–642`) | `LIATerm`, `EUFLIALiteral`, `IsAckermannClosed`, `ackermann_closed_lia_model_extension`, `ackermann_lia_embpr_sound` |
| Section 4.2 core-projection equivalences (`677–694`) | `core_projection_equiv_chain`, `sufficient_cores_equiv` |
| Algorithm 3 (`alg:universal-project-loop`, `716–740`) | `UProjState`, `UProjStep`, `UProjReturn`, `UProjExec` |
| Proposition 13 (3rd Proposition, `prop:uproject-correct`, `743–755`) | `proposition_3_uproject_correct` |
| Remark 14 (4th Remark, `remark:umbp`, `756–786`) | `NNFFormula`, `remark_2_nnf_polarity_sufficiency`, `remark_2_termination_and_completeness` |
| Example 8 (`ex:fu_is_a`, `788–796`) | `example_8_fu_is_a` |
| Example 9 (`ex:workshop-umbp`, `799–814`) | `example_9_workshop` |
| Section 5.1 & Example 10 (`853–870`) | `euf_unique_realizer_sound`, `example_10_euf_unique_realizer_missed` |
| Section 5.2: LRA dual tableau & reductions (`872–900`) | `DualTableau`, `VarBounds`, `IsFixed`, `lra_reduction_tight_bounds`, `lra_reduction_fixed_infeasible`, `DualTableau.pivot`, `lra_reduction_pivot` |
| Section 5.3 & Proposition 15 (4th Proposition, `prop:euf-lra-unique`, `902–968`) | `CompTerm`, `EUFGraph`, `EUFLRAModel`, `EufLraDerives`, `eufLraDerives_sound_real`, `eufLraDerives_sound_hyperreal`, `eufLraDerives_finite_saturation`, `proposition_4_printed_gauss_counterexample`, `proposition_4_hyperreal_completeness`, `proposition_4_real_completeness`, `proposition_4_euf_lra_unique`, `proposition_4_non_vacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2504.16536v3`, several subtle statement discrepancies in the compiled source text (`main.tex`) were identified and resolved with machine-checked counterexamples and sharp repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Proposition 3 (1st Proposition), Part 2 (`prop:synthesis-correctness`, `main.tex:436–437`, `arXiv:2504.16536v3`)**:
   - Step 3 of Algorithm 1 (`main.tex:418`) only requires `π^∀[y]` to be a satisfiable *implicant* of `∀ u, Φ ∧ ¬C`. Under this weak implicant contract, Step 3 may pick a strict implicant that excludes the computable realizer even when a total computable realizer exists (e.g., `Φ := ⊤` over `{a}` with `π^∀[y] := y ≄ a` over infinite models), causing Step 4 to return `r = ⊥` even though `⟨⊤, a⟩` is a valid maximal (in fact total) solution.
   - `Papers.arxiv_2504_16536.proposition_1_part2_counterexample` proves this counterexample unconditionally, while `Papers.arxiv_2504_16536.proposition_1_part2_exact_repaired` proves the sharp repair when Step 3 uses exact universal projection (`π^∀[y] ↔ ∀ u, Φ ∧ ¬C`, matching the proof sketch at `main.tex:442`), with joint non-vacuity witnessed by `Papers.arxiv_2504_16536.proposition_1_part2_exact_witness`.

2. **Algorithm 2 / Proposition 9 (2nd Proposition, `alg:embpr-euf` & `prop:embpr-euf`, `main.tex:579, 589`, `arXiv:2504.16536v3`)**:
   - Step 1 of Algorithm 2 (`main.tex:579`) describes `P` as a congruence-preserving partition "based on `M`, satisfying `L`". If `P` is taken to be the coarse model-induced kernel `ker(M)` rather than the finest congruence closure generated by the positive equality literals in `L`, incidental model equalities can merge classes and make `embprCandidates` incomplete: for `Σ_c = {a, f}`, `L = {y ≄ a, y ≄ f(a)}`, and a model with `M(f(a)) = M(a)`, `ker(M)` merges `a` and `f(a)` so `embprCandidates` contains only `{a, f(a)}`, missing the valid computable realizer `f(f(a))`.
   - `Papers.arxiv_2504_16536.proposition_2_coarse_partition_counterexample` proves this counterexample, and `Papers.arxiv_2504_16536.proposition_2_embpr_euf` proves the sharp repaired soundness and completeness theorem using the minimal congruence closure `congClosureSetoid` of `L`'s positive equalities (matching the proof at `main.tex:593–605`).

3. **Example 8 (`ex:fu_is_a`, `main.tex:788–796`, `arXiv:2504.16536v3`)**:
   - For `Φ := f(u) ≃ a → f(u) ≃ y` (`Σ_c = {f, a}`, `Σ_u = {u}`) and core `C = {f(u) ≃ a, f(u) ≄ y}`, the formula `a ≄ y` satisfies the cover implication `(∃ u, C) → a ≄ y`, which suffices for Step 7 soundness (`a ≃ y → ∀ u, Φ`) and yields the total realizer `⟨⊤, a⟩`. However, `a ≄ y` is not a Definition 5 (3rd Definition) existential model-based projection (`a ≄ y → ∃ u, C` fails in any model where `a ∉ range(f)`).
   - `Papers.arxiv_2504_16536.example_8_fu_is_a` proves all four facts simultaneously: `U ∧ Φ` unsatisfiability, cover direction, non-`∃MBP` countermodel, and Step 7 / total-realizer soundness.

4. **Example 9 (`ex:workshop-umbp`, `main.tex:807–808`, `arXiv:2504.16536v3`)**:
   - For the Workshop specification `Φ := ((Mon ∨ Sun) ∧ (Mon → w(V)) ∧ (Sun → w(A))) → w(y)`, the printed 3-literal subset `{Sun, w(A), ¬w(y)}` is satisfiable together with `Φ` (set `Mon = ⊤`, `Sun = ⊤`, `w(V) = ⊥`, `w(A) = ⊤`, `w(y) = ⊥`). Including `¬Mon` from `U₁` yields a genuine 4-literal unsat core `{¬Mon, Sun, w(A), ¬w(y)}` whose projection yields the stated formula `¬Mon ∧ ¬Sun`.
   - `Papers.arxiv_2504_16536.example_9_workshop` proves both the satisfiability witness for the printed 3-literal subset and a complete 2-iteration `UProjExec` trace using the 4-literal core.

5. **EUF + LRA `Gauss` Inference Rule (`sec:EUFLRA`, `main.tex:930–936`, `arXiv:2504.16536v3`)**:
   - In the displayed inference table (`main.tex:930–936`), the printed `Gauss` rule places `E, T', B ⊢ t ↝ t'` in the premise and `E, T, B ⊢ ∑ a_i t_i ↝ t'` in the conclusion, swapping `t` and `∑ a_i t_i` relative to the intended elimination direction described at `main.tex:899` and used in the proof of Proposition 15 (4th Proposition, `prop:euf-lra-unique`, `main.tex:947–957`). Under variable-level `Sum` (`PrintedGaussDerives`), the swapped rule cannot derive any computable solution for `y` from `T = {y = c₁ + c₂}` even though `c₁, c₂` are computable.
   - `Papers.arxiv_2504_16536.proposition_4_printed_gauss_counterexample` proves this impossibility for `PrintedGaussDerives` together with derivability under the intended calculus `EufLraDerives`, while `Papers.arxiv_2504_16536.proposition_4_euf_lra_unique` proves finite saturation, soundness, and completeness of `EufLraDerives` over both `ℝ` and `Hyperreal` (`ℝ*`).

6. **Side-Formula Clarifications in Examples 3 and 4 (`main.tex:377, 387`, `arXiv:2504.16536v3`)**:
   - In Example 3 (`main.tex:377`), for `Φ := p(u) ∨ (a ≃ b ∧ b ≃ y)`, the formula `(p(a) ∧ p(b)) ∨ a ≃ b` is strictly stronger than `⊤` while still implied by `∃ y, ∀ u, Φ` (the text's main claim — that `⟨a ≃ b, a⟩` fails maximality (4) and in fact no maximal solution exists — is true and proved in `Papers.arxiv_2504_16536.example_3_pu_no_maximal_solution`).
   - In Example 4 (`main.tex:387`), the displayed infinite disjunction `⋁_{k > 1} (a + k ≃ b ∧ ⋀_{0 < i < k} ¬p(a + i))` omits the vacuous case `b ≤ a + 1` where `(a, b) ∩ ℤ` is empty; the text's main impossibility claim — that no finite quantifier-free formula over `(ℤ, +, <, p)` defines `∀ u, ¬(p(u) ∧ a < u < b)` — holds unconditionally and is proved in `Papers.arxiv_2504_16536.example_4_no_finite_qf_interpolant`.

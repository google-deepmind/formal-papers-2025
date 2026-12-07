# Creation of Fixed Points in Block-Parallel Boolean Automata Networks (`arXiv:2505.15499`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kévin Perrot, Sylvain Sené, and Léah Tapin, *Creation of fixed points in block-parallel Boolean automata networks* (`arXiv:2505.15499`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Creation of fixed points in block-parallel Boolean automata networks*
- **Author(s)**: Kévin Perrot, Sylvain Sené, Léah Tapin
- **Copyright**: Copyright © 2025 Kévin Perrot, Sylvain Sené, Léah Tapin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15499 (`arXiv:2505.15499v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- Every formal theorem, definition, background observation, and worked example in `main.tex` (`arXiv:2505.15499`) is formalized in `namespace Papers.arxiv_2505_15499` using Mathlib's `Digraph`, `Digraph.toSimpleGraphInclusive`, `SimpleGraph.ConnectedComponent`, `Cycle`, and `Function.fixedPoints`.
- Subsection 4.3 (`ss:cycle_num`, Figure 4) reports empirical Python enumeration counts of block-parallel schedules on positive cycles for `n = 3, ..., 11` rather than a mathematical theorem; those exhaustive numerical tables are not re-executed inside Lean, while the structural upper bound `cycleCount ≤ n` noted there is proved as `cycleCount_funcDigraph_le`.
- In Subsection 4.1 (`ss:arbit`), the family `ĥ^n` of size `3n` follows the paper's prose description and schedule `μ̂^n`: a negative cycle on `{0, ..., n - 1}` and `2n` constant-`0` isolated automata on `{n, ..., 3n - 1}`.

## Modules & Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2505_15499`) | Module |
| :--- | :--- | :--- |
| Section 2 (`s:def`): BANs, `G_f`, `f^{n+}`, `C^{n+}`, `BS_n`, `BP_n`, `φ`, parallelization | `Config`, `BAN`, `interactionGraph`, `posCycleBAN`, `posCycleDigraph`, `BlockSequentialSchedule`, `BlockParallelSchedule`, `blockSeqDynamics`, `blockParSubstep`, `blockParDynamics`, `interactionGraph_posCycleBAN` | `Defs.lean` |
| Section 3 (`s:art`): parallel fixed-point inclusion, Robert's `BS_n` invariance, fixed points of `f^{n+}` and `f^{n-}` | `fixedPoints_subset_blockParDynamics`, `fixedPoints_blockSeqDynamics`, `card_fixedPoints_posCycleBAN`, `fixedPoints_negCycleBAN_eq_empty` | `Defs.lean` |
| Section 2 Example (`n = 5`, Figure 1) | `example5Schedule`, `blockParDynamics_example5_apply`, `example5_cycles_and_fixedPoints` | `DisconnectedFamily.lean` |
| Section 4 minimal example (`n = 3`, Figure 2) | `example3BAN`, `example3Schedule`, `fixedPoints_example3_eq_empty`, `card_fixedPoints_example3_blockPar` | `DisconnectedFamily.lean` |
| Subsection 4.1 Theorem 1 (`main.tex:554-560`) | `arbitBAN`, `arbitSchedule`, `fixedPoints_arbitBAN_eq_empty`, `fixedPoints_arbitBAN_blockSeq_eq_empty`, `card_fixedPoints_arbitBAN_blockPar` | `DisconnectedFamily.lean` |
| Subsection 4.1 size-`2n` variant (`main.tex:579-583`) | `arbitPosBAN`, `arbitPosSchedule`, `card_fixedPoints_arbitPosBAN_parallel`, `card_fixedPoints_arbitPosBAN_blockPar` | `DisconnectedFamily.lean` |
| Subsection 4.2 Theorem 2 (`theorem:indegree_one`, `main.tex:594-599`) | `hasInDegreeOne_iff_exists_xor`, `hasInDegreeOne_blockParSubstep`, `hasInDegreeOne_blockParDynamics` | `Counting.lean` |
| Subsection 4.2 Theorem 3 (`theorem:cyclefp`, `main.tex:617-624`) | `hasInDegreeOne_and_positive_iff`, `cycleCount_eq_componentCount_of_inDegreeOne`, `card_fixedPoints_eq_two_pow_cycleCount`, `card_fixedPoints_and_cycleCount_of_copy` | `Counting.lean` |
| Subsection 4.4 Theorem 4 (`theorem:mmj_oddn`, `main.tex:722-730`) | `oddSchedule`, `numSubsteps_oddSchedule`, `blockParDynamics_posCycleBAN_oddSchedule`, `theorem_mmj_oddn` | `OddPositiveCycle.lean` |
| Subsection 4.4 Theorem 5 (`theorem:mmj_evenn`, `main.tex:813-821`) | `evenSchedule`, `numSubsteps_evenSchedule`, `blockParDynamics_posCycleBAN_evenSchedule`, `theorem_mmj_evenn`, `evenSchedule_k3_sharpness` | `EvenPositiveCycle.lean` |
| Section 5 unified bound (`main.tex:952-953`) | `exists_blockParallelSchedule_posCycleBAN_exp` | `EvenPositiveCycle.lean` |

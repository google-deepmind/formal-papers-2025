# ETH-Tight FPT Algorithm for Makespan Minimization on Uniform Machines

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Lars Rohwedder's paper *"ETH-Tight FPT Algorithm for
Makespan Minimization on Uniform Machines"* (`arXiv:2501.04859`), verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with explicit deterministic
multi-tape Turing-machine time, space, and `Cslib.Complexity.ComputableInFPTTime` complexity bounds.

## Source & Attribution

- **Title**: *ETH-Tight FPT Algorithm for Makespan Minimization on Uniform Machines*
- **Author(s)**: Lars Rohwedder
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2501.04859 (`arXiv:2501.04859v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all five sections of `arXiv:2501.04859` in `namespace Papers.arxiv_2501_04859`:

1. **Problem Models & Upstream Reuse (`Defs.lean`)**:
   - `UniformMachineInstance` connects directly to `Cslib.GameTheory.LoadBalancingGame` for makespan
     and optimal makespan (`makespan`, `optMakespan`, `IsOptimalSchedule`).
   - `MultiwayPartitionInstance`, `MultiChoiceILP`, and `HighMultInstance` are paired with canonical
     binary multi-tape Turing-machine encodings (`encRawUniform`, `encRawMultiway`, `encRawModIP`,
     `encRawMCILP`, `encRawHighMult`, `encHMSchedule`) built on `CslibFrontier`'s `Turing.MultiTapeTM`.
2. **Unconditional Steinitz Lemma (`Steinitz.lean`)**:
   - Complete Grinberg–Sevast'yanov (1980) proof of **Proposition 7** (Steinitz Lemma) for arbitrary
     finite-dimensional real normed spaces (`steinitz_lemma`, `steinitz_lemma_fin`,
     `steinitz_lemma_pi_inf`) under standard Lean axioms.
3. **Modulo Integer Programming & Bulk Phases I–II–III (`ModIP.lean`, `ModIPPoly.lean`)**:
   - Proves **Lemma 3** (`lem:bundles`), **Lemma 4** (`lemma_phase_three`), **Theorem 5**
     (`theorem_modIP_to_partition`, `theorem_modIP_polyTime`), and **Lemma 9**
     (`lemma_exists_pivot_modIP`), together with the bulk `O(md)` multiplicity-matrix algorithm
     (`rawModIPMatrixToPartition`, `theorem_modIP_high_mult_polyTime`).
4. **Multi-Choice Integer Programming (`MultiChoiceILP*.lean`)**:
   - Formalizes the balanced breakpoint schedule, layered DAG, **Lemma 6** (`lem:steinitz-path`),
     pull-style layered DP solver (`solveRawMCILP`), **Theorem 2** (`thm:ilp`,
     `theorem_multichoice_ilp_complexity`), and the inequality reduction **Corollary 8**
     (`cor:ilp2`, `MultiChoiceILP.reduceLeToEq`, `corollary_multichoice_ilp_le_complexity`).
5. **Configuration ILP, Multiway Partitioning & Uniform-Machine Makespan (`ConfigILP*.lean`, `MultiwaySolver.lean`, `Makespan*.lean`)**:
   - Formalizes the configuration Multi-Choice ILP (`hmConfigILP`, `rawBuildConfigMCILPPad`),
     multiway partitioning solver (`solveRawHMPartitionPad`, `solveRawMultiway`,
     `theorem_multiway_partition_fpt`), dummy-job threshold feasibility reduction
     (`rawCheckHMThresholdPad`), exact weighted-median rational binary search
     (`wmPickMedian`, `wmStep`, `solveRawHighMult`, `solveRawUniform`), high-multiplicity FPT
     theorem (**Section 5**, `theorem_makespan_high_mult_fpt`), and headline uniform-machine
     makespan theorem (**Theorem 1**, `theorem_makespan_uniform_fpt`).
6. **Non-Degenerate Witnesses (`Witnesses.lean`)**:
   - Concrete intended-domain joint-hypothesis witnesses for `UniformMachineInstance`,
     `MultiwayPartitionInstance` (with nonempty small and nonempty big machine sets),
     `MultiChoiceILP`, `HighMultInstance`, `HMPartitionInstance`, and `steinitz_lemma_pi_inf`.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2501_04859.*`) | Module |
| :--- | :--- | :--- |
| Uniform-Machine Makespan (`main.tex:103-110`) | `UniformMachineInstance`, `UniformMachineInstance.toLoadBalancingGame`, `UniformMachineInstance.IsOptimalSchedule` | `Defs.lean` |
| **Theorem 1** (`main.tex:161-164`) | `theorem_makespan_uniform_fpt` (`ComputableInO` + `ComputableInFPTTime` + optimality) | `MakespanComplexity.lean` |
| Multiway Partitioning (`main.tex:168-179`) | `MultiwayPartitionInstance`, `MultiwayPartitionInstance.IsFeasiblePartition`, `MultiwayPartitionInstance.IsFeasible` | `Defs.lean` |
| Multi-Choice ILP (`main.tex:184-188`) | `MultiChoiceILP`, `MultiChoiceILP.IsFeasibleEq`, `MultiChoiceILP.IsOptimalEq`, `MultiChoiceILP.IsFeasibleLe`, `MultiChoiceILP.IsOptimalLe` | `Defs.lean` |
| **Theorem 2 (`thm:ilp`)** (`main.tex:190-196`) | `theorem_multichoice_ilp_complexity` | `MultiChoiceILPComplexity.lean` |
| `mod-IP(a)` (`main.tex:253-270`) | `MultiwayPartitionInstance.IsModIPSolution`, `MultiwayPartitionInstance.IsModIPBinaryMatrix`, `MultiwayPartitionInstance.isModIPSolution_iff_binaryMatrix`, `IsModIPMatrix` | `Defs.lean`, `ModIP.lean` |
| **Lemma 3 (`lem:bundles`)** (`main.tex:302-337`) | `lemma_bundles` | `ModIP.lean` |
| **Lemma 4** (`main.tex:338-348`) | `lemma_phase_three` | `ModIP.lean` |
| **Theorem 5** (`main.tex:363-372`) | `theorem_modIP_to_partition`, `theorem_modIP_polyTime` | `ModIP.lean`, `MakespanComplexity.lean` |
| **Lemma 6 (`lem:steinitz-path`)** (`main.tex:420-424`) | `MultiChoiceILP.lemma_steinitz_path` | `MultiChoiceILP.lean` |
| **Proposition 7** (Steinitz Lemma, `main.tex:425-432`) | `steinitz_lemma`, `steinitz_lemma_fin`, `steinitz_lemma_pi_inf` | `Steinitz.lean` |
| **Corollary 8 (`cor:ilp2`)** (`main.tex:484-512`) | `MultiChoiceILP.reduceLeToEq`, `MultiChoiceILP.isOptimalLe_of_isOptimalEq_reduceLeToEq`, `corollary_multichoice_ilp_le_complexity` | `MultiChoiceILPSlack.lean`, `MultiChoiceILPComplexity.lean` |
| **Lemma 9** (Pivot Existence, `main.tex:517-544`) | `lemma_exists_pivot_modIP`, `HMPartitionInstance.exists_pivot_relax` | `ModIP.lean`, `ConfigILP.lean` |
| Section 4 Multiway Partitioning (`main.tex:545-596`) | `hmConfigILP`, `solveRawHMPartitionPad_spec`, `solveRawMultiwayPad_spec`, `theorem_multiway_partition_fpt` | `ConfigILP.lean`, `ConfigILPSolver.lean`, `MultiwaySolver.lean`, `MakespanComplexity.lean` |
| Section 4 Dummy-Job Reduction & Binary Search (`main.tex:597-611`) | `rawCheckHMThresholdPad_spec`, `solveRawUniformPad_spec` | `MakespanCheck.lean`, `Makespan.lean` |
| Section 5 High-Multiplicity Encoding (`main.tex:612-635`) | `HighMultInstance`, `HighMultInstance.length_encRawHighMult_le`, `theorem_modIP_high_mult_polyTime`, `theorem_makespan_high_mult_fpt` | `Defs.lean`, `MakespanComplexity.lean` |

## Implementation Notes

- **Multi-tape Turing-machine model**: All complexity bounds are proved directly on `CslibFrontier`'s
  multi-tape Turing-machine model (`Turing.MultiTapeTM.ComputableInPolyTime`, `ComputableInO`, and
  `Cslib.Complexity.ComputableInFPTTime`) over binary encodings of the inputs. Consequently, the
  polynomial factor `n^{O(1)}` from the unit-cost RAM statement of Theorem 1 appears as
  `(|encRawUniform raw| + 1)^{O(1)}` (which captures the bit length of all job processing times and
  machine speeds), while matching the exact `p_max^{O(d)}` FPT dependence in both time and space.
- **Exact rational binary search without `log s_max` overhead**: `Makespan.lean` uses a
  weighted-median exact rational binary search (`wmPickMedian`, `wmStep`) over per-machine load
  intervals `[l_i, r_i) ⊆ [0, P + 1)`, converging in `3 * (m * (P + 1)).size` threshold queries,
  and caps threshold loads at `T_i := min(⌊s_i U⌋, P)` so dummy unit-size jobs remain bounded by
  `m * P` even when machine speeds `s_i` are exponentially large.
- **Minor proof-sketch notation alignments**: Every theorem, lemma, proposition, and corollary
  statement in `arXiv:2501.04859` holds as stated and is proved without weakening. In intermediate
  proof steps, the formalization uses the exact index conventions (`d` constraints vs. `m` machines,
  machine speeds `s_1, …, s_m` in Section 5, slack target increase `2 d t Δ` in Corollary 8, and
  interval invariant `s_S / t_S ≤ d_k ≤ (s_S + 1) / t_S` in Lemma 6).

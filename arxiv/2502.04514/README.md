# Flip Graphs with Symmetry and New Matrix Multiplication Schemes (`arXiv:2502.04514`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jakob Moosbauer and Michael Poole, *Flip Graphs with Symmetry and New Matrix Multiplication Schemes* (`arXiv:2502.04514`).

## Source & Attribution

- **Title**: *Flip Graphs with Symmetry and New Matrix Multiplication Schemes*
- **Author(s)**: Jakob Moosbauer, Michael Poole
- **Copyright**: Copyright © 2025 Jakob Moosbauer, Michael Poole (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04514 (`arXiv:2502.04514v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, algorithm, structural identity, and exponent inequality appearing in the LaTeX source `main.tex` is formalized in Lean 4 under `namespace Papers.arxiv_2502_04514`.

Two non-textual empirical artifacts referenced in the preprint lie outside the compiled LaTeX source:
- The discovered rank-`93` (`5 × 5`) and rank-`153` (`6 × 6`) integer multiplication scheme coefficient tables are distributed via the authors' external GitHub repository (`main.tex:688-692`) rather than included in `main.tex`. The corresponding `5 × 5` and `6 × 6` diagonal partitions (`partition5x5`, `partition6x6`), the `6 × 6` diagonal-orbit replacement identity reducing rank by `4` (`157 → 153`, `main.tex:751-770`), and the Section 9 asymptotic exponent comparisons (`main.tex:822-825`) are formalized in full.
- The auxiliary figure file `graph.pdf` (`main.tex:585`) is not present in the staged source archive; the mathematical claims discussed around Figure 1 (`main.tex:569-620`)—the explicit 2-step flip-graph path from the `{{1, 2}}` starting point to Strassen's scheme over `ZMod 2` and non-reachability from `{{1}, {2}}`—are proved directly from the definitions.

## Module Overview

- [`Papers/arxiv_2502_04514.lean`](Papers/arxiv_2502_04514/): root export module.
- [`Papers/arxiv_2502_04514/Defs.lean`](Papers/arxiv_2502_04514/Defs.lean): Definition 1 (matrix multiplication tensor `matMulTensor n K`, rank-one tensors, tensor rank, matrix multiplication schemes), linear equivalence with `Cslib.Tensor`, and the symmetry group `SymmetryGroup n K ≃ (GL_n(K)^3 ⋊ S_3)` with its linear action preserving rank-one tensors and `matMulTensor n K`.
- [`Papers/arxiv_2502_04514/Symmetry.lean`](Papers/arxiv_2502_04514/Symmetry.lean): Definition 2 (`G`-invariant schemes), finite orbits, orbit-stabilizer identities, orbit representatives, `GInvariantScheme`, and the concrete subgroups `symC3`, `symZ2`, and `symC3Z2`.
- [`Papers/arxiv_2502_04514/FlipGraph.lean`](Papers/arxiv_2502_04514/FlipGraph.lean): Definition 3 (flips, reductions, plus-transitions and their symmetry/preservation identities), Theorem 4 (orbit flips, orbit reductions, orbit plus-transitions), Definition 5 (the symmetric flip graph), and the `char(K) ∣ |G|` non-connectivity obstruction and smaller-orbit remark over `ZMod 2`.
- [`Papers/arxiv_2502_04514/StartingPoints.lean`](Papers/arxiv_2502_04514/StartingPoints.lean): Strassen's `2 × 2` symmetric rank-7 scheme (bridged to `Matrix.BilinearMulScheme.strassen` and `Cslib.Tensor.Rank`), Definition 6 (diagonal starting point), and Lemma 7 (`C_3` and `C_3 × ℤ_2` cases).
- [`Papers/arxiv_2502_04514/Algorithm.lean`](Papers/arxiv_2502_04514/Algorithm.lean): explicit `2 × 2` flip-graph path to Strassen over `ZMod 2`, non-reachability from `{{1}, {2}}`, and Algorithm 1 with termination, soundness, and a concrete execution witness.
- [`Papers/arxiv_2502_04514/LiftingAndIdentities.lean`](Papers/arxiv_2502_04514/LiftingAndIdentities.lean): Section 6 cyclic Brent equations and Hensel lifting (`2 ^ m → 2 ^ (m + 1)` linear equivalence and unsolvability obstruction), Section 7 `6 × 6` diagonal replacement identity (`157 → 153`), Section 5 `n = 5, 6` partitions, Section 9 exponent inequalities linked to `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`, and compiling counterexamples/non-vacuity witnesses.

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2502_04514.*`) | Module |
|---|---|---|
| Def. 1 (`L188-203`): `ℳ_n`, rank-one, tensor rank, scheme | `matMulTensor`, `IsRankOne`, `tensorRank`, `IsMatMulScheme`, `toCslibTensor_matMulTensor`, `hasTensorRankLe_iff_cslibRank` | `Defs.lean` |
| §2 (`L209-221, 277-286`): Strassen scheme & `C_3 × ℤ_2` orbits | `strassenTerm`, `strassenScheme`, `sum_strassenTerm_eq_paperLib`, `strassenScheme_isMatMulScheme`, `strassenScheme_card`, `strassenScheme_isGInvariant`, `strassenScheme_eq_orbit_decomp`, `cslibTensorRank_strassen` | `StartingPoints.lean` |
| §2 (`L238-251`): Symmetry group `GL(n)^3 ⋊ S_3` & action | `SymmetryGroup`, `equivSemidirect`, `symLinearMap`, `smul_isRankOne`, `smul_matMulTensor` | `Defs.lean` |
| Def. 2 (`L254-274`): `G`-invariance, orbits, `C_3`, `ℤ_2`, `C_3 × ℤ_2` | `IsGInvariant`, `orbitFinset`, `IsOrbitRepresentatives`, `GInvariantScheme`, `symC3`, `symZ2`, `symC3Z2`, `natCard_symC3`, `natCard_symC3Z2` | `Symmetry.lean` |
| Def. 3 (`L310-346`): Flips, reductions, plus-transitions | `permFactors`, `IsFlip`, `IsReduction`, `IsPlusTransition`, `flip_tensor_identity`, `isMatMulScheme_and_symm_of_flip`, `isMatMulScheme_of_reduction`, `isMatMulScheme_of_plusTransition` | `FlipGraph.lean` |
| Thm. 4 (`L358-436`): Orbit flips / reductions / plus | `orbitMult`, `orbitFlipCoeffs`, `orbit_flip_sum_unconditional`, `orbit_flip`, `orbit_reduction`, `orbit_plus_transition_sum_unconditional`, `orbit_plus_transition`, `orbit_flip_literal_counterexample` | `FlipGraph.lean`, `LiftingAndIdentities.lean` |
| Def. 5 (`L443-459`): Symmetric flip graph | `IsOrbitFlip`, `IsOrbitReduction`, `IsOrbitPlusTransition`, `FlipGraphEdge`, `FlipGraphReachable` | `FlipGraph.lean` |
| §3 (`L468-485`): Non-connectivity for `char(K) ∣ \|G\|` & smaller orbits | `not_mem_of_flipGraphEdge_of_fixed_dvd`, `not_mem_of_flipGraphReachable_of_fixed_dvd`, `eq_of_c3_fixed_pureTensor_zmod2` | `FlipGraph.lean` |
| §4 (`L497-503`): Standard algorithm fixed points under `C_3` and `ℤ_2` | `standardScheme`, `standardScheme_isMatMulScheme`, `c3_fixed_standardTerm_iff`, `z2_fixed_standardTerm_iff` | `FlipGraph.lean`, `StartingPoints.lean` |
| Def. 6 (`L510-522`): Diagonal starting point | `IsRevInvariantPartition`, `diagPartitionTensors`, `startingPointFullOrbits`, `startingPoint`, `sum_startingPointFullOrbits` | `StartingPoints.lean` |
| Lemma 7 (`L526-561`): Invariance & full orbits of `S ∪ T` | `startingPoint_lemma_C3`, `startingPoint_lemma_C3Z2` | `StartingPoints.lean` |
| §4 (`L569-620`): `2 × 2` path to Strassen & `{{1},{2}}` obstruction | `strassen_path_from_indiscrete_startingPoint_zmod2`, `strassen_reachable_from_indiscrete_startingPoint_zmod2`, `not_reachable_strassen_from_discrete_startingPoint_zmod2` | `Algorithm.lean` |
| Alg. 1 (`L642-664`): Random flip-graph search | `removeZeroScheme`, `flipGraphSearch`, `flipGraphSearch_sound`, `flipGraphSearch_strassen_witness` | `Algorithm.lean` |
| §5 (`L670-676`): `5 × 5` and `6 × 6` diagonal partitions | `partition5x5`, `isRevInvariant_partition5x5`, `partition6x6`, `isRevInvariant_partition6x6` | `LiftingAndIdentities.lean` |
| §6 (`L699-726`): Cyclic Brent & Hensel lifting | `CyclicBrentEquations`, `cyclicBrent_iff_indexed_sum`, `cyclicBrent_iff_isMatMulScheme`, `cyclicBrent_int_to_commRing`, `cyclicBrent_set_literal_counterexample`, `hensel_ansatz_divisible`, `hensel_lift_mod_pow_succ_iff`, `hensel_no_refinement_of_inconsistent_linear_system`, `cyclicBrent_strassen_int_witness` | `LiftingAndIdentities.lean` |
| §7 (`L751-770`): `6 × 6` replacement (`157 → 153`) | `diag6x6Full`, `diag6x6OrbitRep`, `diag6x6ThreeParts`, `orbitFinset_diag6x6OrbitRep_card`, `diag6x6_replacement_identity`, `diag6x6_replacement_identity_zmod2`, `diag6x6_rank_reduction_zmod2` | `LiftingAndIdentities.lean` |
| §9 (`L822-825`): Asymptotic exponent inequalities & `ω` bridge | `log_91_div_log_5_lt_strassen`, `log_152_div_log_6_lt_strassen`, `omega_le_of_isMatMulScheme`, `omega_le_strassen` | `LiftingAndIdentities.lean` |

## Upstream Declarations Reused

- **`PaperLib`**: `Matrix.BilinearMulScheme.strassen` and `Matrix.BilinearMulScheme.satisfiesBrent_strassen` (`PaperLib.LinearAlgebra.Matrix.BilinearScheme`) are used directly to prove `sum_strassenTerm_eq_paperLib` and `sum_strassenTerm_eq_matMulTensor`.
- **`CslibFrontier`**: `Cslib.Tensor`, `Cslib.Tensor.mm`, `Cslib.Tensor.Rank`, and `Cslib.Tensor.reindex` (`CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic`) provide the canonical coordinate tensor carrier and rank bridge; `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`, `admissibleExponent_of_rank`, and `omega_le_of_admissibleExponent` (`CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent`) connect matrix multiplication schemes to the asymptotic exponent `ω`.
- **`Mathlib`**: `TensorProduct`, `Matrix.GeneralLinearGroup`, `SemidirectProduct`, `Equiv.Perm`, `alternatingGroup`, `Finpartition`, `Relation.ReflTransGen`, `ZMod`, and `Real.log`.

## Formalization Notes

1. **Set-union collision side condition in Theorem 4 (`main.tex:358-372`, `arXiv:2502.04514`)**:
   The paper defines matrix multiplication schemes as sets (`Finset`) and in the proof of Theorem 4 (`main.tex:425-427`) explicitly handles the case where the two newly created orbits coincide (`G · u₁ = G · u₂`). However, the literal statement does not state distinctness `t₁ ≠ t₂` or disjointness of the newly inserted nonzero scaled orbit(s) from the untouched remainder `S_rem = S \ (G · t₁ ∪ G · t₂)`. When a newly formed nonzero tensor already lies in `S_rem`, set union absorbs it and alters the tensor sum regardless of the choice of integer multipliers `λ, λ' ∈ ℤ`.
   - **Witness**: `Papers.arxiv_2502_04514.orbit_flip_literal_counterexample` (`LiftingAndIdentities.lean`) constructs an 11-element `2 × 2` scheme over `ZMod 2` with `G = ⊥` satisfying all stated hypotheses of Theorem 4 for which no `λ, λ' ∈ ℤ` produces a valid matrix multiplication scheme.
   - **Formalization**: We prove both the unconditional indexed tensor-sum identity `orbit_flip_sum_unconditional` (requiring no collision guard) and the sharp set-theoretic theorem `orbit_flip` with the minimal non-collision hypotheses on `S_rem` (showing via `disjoint_orbitFinset_orbitMult_of_ne` that over any field `K`, two distinct orbits with nonzero canonical scalings are automatically disjoint). Plain flips, reductions, and plus-transitions in Definition 3 (`main.tex:310-336`) are likewise proved under explicit collision-freedom (`isMatMulScheme_and_symm_of_flip`, `isMatMulScheme_of_reduction`, `isMatMulScheme_of_plusTransition`).

2. **Full-orbit disjointness in the Section 6 cyclic Brent set-union equivalence (`main.tex:706-714`, `arXiv:2502.04514`)**:
   In Section 6, the paper states that `(⋃_{s ∈ S} C₃ · s) ∪ T` is a `C₃`-invariant matrix multiplication scheme if and only if the cyclic Brent equations (`main.tex:708-713`) hold. Because the cyclic Brent equations sum each representative `s_l` together with its two cyclic shifts (counting fixed points with multiplicity `3` and overlapping orbits multiple times), equivalence with the literal set union requires that the orbits `C₃ · s_l` be pairwise disjoint full orbits of size `3` and disjoint from `T`.
   - **Witness**: `Papers.arxiv_2502_04514.cyclicBrent_set_literal_counterexample` (`LiftingAndIdentities.lean`) exhibits `n = 1`, `k = 1`, `T = ∅`, and `s₁ = E₀₀ ⊗ E₀₀ ⊗ E₀₀` over `ℚ`, where the set union `{s₁}` is a `C₃`-invariant matrix multiplication scheme while the cyclic Brent equation evaluates to `3 ≠ 1`.
   - **Formalization**: We prove the unconditional indexed-sum equivalence `cyclicBrent_iff_indexed_sum` and the repaired set-theoretic equivalence `cyclicBrent_iff_isMatMulScheme` under pairwise-disjoint full-orbit hypotheses.

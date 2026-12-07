# A log-depth in-place quantum Fourier transform that rarely needs ancillas

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gregory D. Kahanamoku-Meyer, John Blue, Thiago Bergamaschi, Craig Gidney,
and Isaac L. Chuang, *"A log-depth in-place quantum Fourier transform that rarely needs ancillas"*
(`arXiv:2505.00701v1`).

Every definition, algorithm, lemma, and theorem compiled in `main.tex` (`arXiv:2505.00701v1`,
16 numbered items in total, including the full 1D nearest-neighbor optimistic QFT, blocked
log-depth classical-quantum and quantum-quantum adders, the Weyl-Heisenberg unitary 1-design,
approximate controlled phase gradients, the randomized and unitary approximate QFT reductions, and
optimistic modular multiplication and Shor period-finding) is proved in full under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem
axioms.

## Source & Attribution

- **Title**: *A log-depth in-place quantum Fourier transform that rarely needs ancillas*
- **Author(s)**: Gregory D. Kahanamoku-Meyer, John Blue, Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang
- **Copyright**: Copyright © 2025 Gregory D. Kahanamoku-Meyer, John Blue, Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00701v1 (`arXiv:2505.00701v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

All declarations live in `namespace Papers.arxiv_2505_00701` and are exported through the umbrella
module `Papers/arxiv_2505_00701.lean`:

| Module | Contents |
| :--- | :--- |
| `OptimisticCircuits.lean` | Definitions 1–2, Lemma 1 (`lem:large-error-subspaces`), Theorem 1 (`thm:randomized-reduction`), Theorem 2 (`thm:purification`), and Definition 1 counterexample. |
| `LayeredCircuit.lean` | Parallel layered circuit model (`LayeredCircuit`), arity/locality predicates, bit-reversed QFT (`qftBitRev`), and block phase rotations (`blockPhaseRot`). |
| `BlockPhaseCircuit.lean` | Exact 2-qubit-gate parallel decomposition of inter-block controlled phase rotations (`blockPhaseRotCircuit`). |
| `ExactQFTCircuit.lean` | Ancilla-free 1D nearest-neighbor exact QFT (`exactQftNN1DCircuit`, `LocalityRange 1`, `ArityBounded 2`). |
| `CommutationLemma.lean` | Lemma 2 (`lem:commutation-error`): optimistic commutation of phase gates across `3m` qubits. |
| `LinearApproxQFT.lean` | Algorithm 3 (`alg:aqft`, `linearApproxQftUnitary`) and Lemma 4 (`lem:aqft-error`). |
| `OptimisticQFTCircuits.lean` | Algorithms 1–2 (`optimisticQftCircuit`, `optimisticQftNN1DCircuit`), depth/gate/locality bounds, and Appendix A exact unitary equivalence (`matrix_optimisticQftNN1DCircuit_eq_alg1`). |
| `OptimisticQFT.lean` | Algorithm 2 boundary-block counterexample (`optimisticQftAlt_allBlocks_ne`) and Theorem 3 (`thm:oqft`). |
| `ToffoliDecomp.lean` | 2-qubit-gate Toffoli decomposition (`toffoli2QubitCircuit`) and parallel disjoint wire-update lemmas. |
| `CarryPrefixTree.lean` | Log-depth parallel carry-prefix tree (`prefixCarryCircuit`). |
| `DraperAdders.lean` | Exact Draper constant and quantum-quantum adders and block generate/propagate gadgets. |
| `ClassicalQuantumAdder.lean` | Blocked `O(log(n/L) + L)`-depth, `O(n/L)`-ancilla classical-quantum adder (`classicalQuantumAdderCircuit`). |
| `QuantumAdders.lean` | Blocked `O(log(n/L) + L)`-depth, `O(n/L)`-ancilla quantum-quantum adder (`quantumQuantumAdderCircuit`). |
| `WeylHeisenberg.lean` | Weyl-Heisenberg unitary 1-design (`weylOpBig`, `eq:weyl-pauli`, `eq:weyl-conj`) and Lemma 3 (`lem:approxpg`). |
| `RandomizedApproxQFT.lean` | Ancilla padding helpers and Theorem 4 (`cor:rand-qft`). |
| `PurifiedApproxQFT.lean` | Purified register isomorphism and Theorem 5 (`thm:purified-approx-qft`). |
| `OptimisticFactoring.lean` | Theorem 6 (`thm:opt-mult`) and Theorem 7 (`shoroqftthm`), bridging to `Cslib.Quantum.HasExactPeriod` and `Cslib.Quantum.measureProb`. |
| `Witnesses.lean` | Unconditional non-degenerate intended-domain witnesses (4-qubit circuits and Shor factoring on `N = 15 = 3 × 5`, `g = 7`, `ord = 4`). |

## Formalized Results

All 16 compiled definitions, algorithms, lemmas, and theorems in `main.tex` (`arXiv:2505.00701v1`):

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2505_00701` |
| :--- | :--- |
| Definition 1 (`def:opt-circuits`, L149–158) | `IsOptimisticUnitaryBasis`, `IsOptimisticCircuit`, `isOptimisticUnitary_of_strict`, `strict_def_not_equiv_nonStrict_counterexample` |
| Definition 2 (`def:opt-circuits-basis-independent`, L166–174) | `frobeniusErrorSq`, `IsOptimisticUnitary`, `isOptimisticUnitaryBasis_iff` |
| Lemma 1 (`lem:large-error-subspaces`, L184–189) | `subspaceErrorSq`, `large_error_subspace_finrank_mul_le`, `large_error_subspace_finrank_le` |
| Theorem 1 (`thm:randomized-reduction`, L225–238) | `IsUniformUnitaryOneDesign`, `conjugateUnitary`, `randomized_reduction_eq`, `randomized_reduction`, `randomized_reduction_uniform_eq`, `randomized_reduction_uniform` |
| Theorem 2 (`thm:purification`, L268–279) | `controlledUnitary`, `derandomizedUnitary`, `derandomized_reduction_sq_eq`, `derandomized_reduction` |
| Algorithm 1 (`alg:oqft`, L423–438) | `optimisticQftCircuit`, `depth_optimisticQftCircuit_le`, `arityBounded_optimisticQftCircuit` |
| Theorem 3 (`thm:oqft`, L452–455) | `oqftBlockSize`, `optimisticQft_frobenius_error_le`, `optimisticQft_isOptimistic`, `optimisticQftNN1D_isOptimistic`, `exists_optimistic_qft_nn1d` |
| Algorithm 2 & Appendix A (`alg:oqft-qft-only`, L469–482; `app:oqft-qft-only`, L696–711) | `optimisticQftNN1DCircuit`, `depth_optimisticQftNN1DCircuit_le`, `gateCount_optimisticQftNN1DCircuit_le`, `arityBounded_optimisticQftNN1DCircuit`, `localityRange_optimisticQftNN1DCircuit`, `matrix_optimisticQftNN1DCircuit_eq_alg1`, `optimisticQftAlt_allBlocks_ne` |
| Theorem 4 (`cor:rand-qft`, L581–585) | `randomizedApproxQftCircuit`, `eval_randomizedApproxQftCircuit_padZeroState`, `randomizedApproxQft_expected_error_le`, `exists_randomized_approx_qft` |
| Theorem 5 (`thm:purified-approx-qft`, L598–602) | `purifiedApproxQftCircuit`, `purifiedApproxQft_error_le`, `exists_purified_approx_qft` |
| Lemma 3 (`lem:approxpg`, L608–615) | `ctrlPhaseGradUnitary`, `approxCtrlPhaseGradCircuit`, `approxCtrlPhaseGrad_norm_sub_le`, `approxCtrlPhaseGrad_error_le`, `exists_approxCtrlPhaseGrad` |
| Lemma 2 (`lem:commutation-error`, L784–790) | `commutation_frobenius_sq_le`, `commutation_frobenius_error_3m`, `commutation_normalized_frobenius_le` |
| Algorithm 3 (`alg:aqft`, L926–940) | `linearApproxQftPrefix`, `linearApproxQftUnitary` |
| Lemma 4 (`lem:aqft-error`, L943–954) | `linearApproxQft_frobenius_sq_sharp`, `linearApproxQft_frobenius_error` |
| Theorem 6 (`thm:opt-mult`, L1012–1017) | `FourQftMultiplier`, `exists_fourQftMultiplier`, `optimisticMultiplier_error_le`, `optimisticMultiplier_error_le_32` |
| Theorem 7 (`shoroqftthm`, L1033–1037) | `modExpOptUnitary`, `shorExactState`, `shorOptState`, `shor_optimistic_dist_sq_avg_le`, `shor_optimistic_dist_avg_le`, `shor_optimistic_overlap_avg_ge`, `shor_optimistic_measureProb_avg_ge`, `hasExactPeriod_shorModExp`, `shor_optimistic_periodFinding_recover_ge` |

## Upstream Library Dependencies

This formalization builds directly on canonical carriers and theorems from `Mathlib`, `TauCeti`,
and `CslibFrontier` (`Cslib.Quantum`):

- `TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius`: Hilbert–Schmidt /
  Frobenius norm (`LinearMap.frobenius`) and trace–adjoint identities.
- `CslibFrontier.Foundations.Quantum.Register`: `Qubits`, `Gate`, `ket`, `unitaryEquiv`, `place`.
- `CslibFrontier.Foundations.Quantum.Bipartite`: `prodState`, `onFirst`, `onSecond`.
- `CslibFrontier.Foundations.Quantum.Fourier`: `qft`, `qft_apply`, `qft_apply_eq_exp`.
- `CslibFrontier.Foundations.Quantum.Measurement.Overlap`: `measureProb`,
  `abs_measureProb_sub_le_norm_sub`.
- `CslibFrontier.Computability.Circuit.Quantum.Basic` & `Parallel`: `PlacedGate`, `Circuit`,
  `IsParallelLayer`, `Circuit.eval`, `Circuit.matrix`.
- `CslibFrontier.Algorithms.Quantum.PeriodFinding`: `oracleState`, `periodState`, `HasExactPeriod`,
  `hasExactPeriod_pow`, `periodFindingOutcome`,
  `HasExactPeriod.inv_log_add_one_le_periodFindingOutcome_recover`.

## Formalization Notes

Two minor boundary-condition discrepancies and one asymptotic-notation typo in `arXiv:2505.00701v1`
are documented below; the boundary-condition discrepancies are accompanied by compiling
counterexamples under standard Lean axioms and repaired cleanly so all downstream results hold
without extra assumptions:

1. **Strict vs. non-strict inequality in Definition 1 (`def:opt-circuits`, `main.tex:156`)**:
   Definition 1 writes the basis-average error inequality as strictly less than $\epsilon$, whereas
   Definition 2 (`def:opt-circuits-basis-independent`, `main.tex:173`), stated to be equivalent to
   Definition 1, writes $\frac{1}{\dim \mathcal{H}}\|\widetilde{\mathcal{U}} - \mathcal{U}\|_F^2 \le \epsilon$.
   At equality (for instance, an exact circuit $\widetilde{\mathcal{U}} = \mathcal{U}$ at $\epsilon = 0$),
   the strict inequality fails while the non-strict Frobenius bound holds. The counterexample is
   formalized in `Papers.arxiv_2505_00701.strict_def_not_equiv_nonStrict_counterexample`, and
   the equivalence `isOptimisticUnitaryBasis_iff` is proved for the non-strict Definition 1
   (`IsOptimisticUnitaryBasis`), with `isOptimisticUnitary_of_strict` recording the one-way
   implication from the strict form.

2. **Interior vs. all blocks in Step 2 of Algorithm 2 (`alg:oqft-qft-only`, `main.tex:479`)**:
   Algorithm 2 (`main.tex:479`) lists Step 2 as applying $\mathsf{QFT}^\dagger$ to all blocks of
   size $m$ between the odd-pair and even-pair $2m$-qubit QFT layers. However, as shown in
   Figure 2 (`fig:oqft-qft-only`, `main.tex:461–467`) and Appendix A (`app:oqft-qft-only`,
   `main.tex:696–711`), the cancellation of adjacent QFTs in Algorithm 1 applies only to the
   interior blocks $1 \le i \le B - 2$, leaving boundary blocks $0$ and $B - 1$ untouched.
   Applying $\mathsf{QFT}^\dagger$ to all blocks produces a strictly different unitary even for
   $n = 2, m = 1$ (proved in `Papers.arxiv_2505_00701.optimisticQftAlt_allBlocks_ne`). Restricting
   Step 2 to `interiorBlockIdxs` in `Papers.arxiv_2505_00701.optimisticQftNN1DCircuit` restores
   exact unitary equality with Algorithm 1 (`matrix_optimisticQftNN1DCircuit_eq_alg1`) for all
   $n \in \mathbb{N}$ and $m \ge 1$.

3. **Upper-bound asymptotic notation $\Omega(m)$ vs. $O(m)$ in Appendix B and Lemma 2 (`lem:commutation-error`, `main.tex:754, 760, 787, 914`)**:
   In the proof of Theorem 3 (`main.tex:754, 760`) and the statement and proof of Lemma 2
   (`lem:commutation-error`, `main.tex:787, 914`), the paper writes $\Omega(m)$ (and
   $\Omega(n^2)$ on line 760) on the right-hand side of upper-bound inequalities such as
   $\|W - W'\|_F^2 \le 2^{2m} \cdot \Omega(m)$. From the harmonic-sum upper bound in the proof
   of Lemma 2 (`eq:harmonic`), the intended asymptotic upper bound is $O(m)$ (and $O(n^2)$ on
   line 760). The formalization in `Papers/arxiv_2505_00701/CommutationLemma.lean` proves the
   intended upper bound with an explicit linear constant `104 * m`:
   `Papers.arxiv_2505_00701.commutation_frobenius_error_3m` establishes
   $\|W - W'\|_F^2 \le 104 m \cdot 2^{2m}$ for $m \ge 1$, and
   `Papers.arxiv_2505_00701.commutation_normalized_frobenius_le` establishes the corresponding
   normalized bound $104 m / 2^m$.

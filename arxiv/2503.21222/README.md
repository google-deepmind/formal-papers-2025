# A Quantum Constraint Generation Framework for Binary Linear Programs (`arXiv:2503.21222`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, QUBO-to-Ising derivations, big-$M$
separation bounds, constraint-generation invariants, Weighted Exact Set Cover encoding, and
Appendix D theoretical statements from András Czégel and Boglárka G. -Tóth,
*A Quantum Constraint Generation Framework for Binary Linear Programs* (`arXiv:2503.21222`),
verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Scope summary:** All formalizable mathematical definitions, algebraic derivations,
algorithmic invariants, threshold characterizations, big-$M$ bounds, Weighted Exact Set Cover
equivalences, and Appendix D Statement 2 are proved in full. Appendix D, Statement 1
(`main.tex:587-592`) is formally negated for standard $p = 1$ QAOA (see `## Formalization Notes`).
Empirical Qiskit/SCIP benchmark tables and plots (Section 3.2
Tables 1–2 and Appendix F figures) are computational experiments outside formal proof scope.

## Source & Attribution

- **Title**: *A Quantum Constraint Generation Framework for Binary Linear Programs*
- **Author(s)**: András Czégel, Boglárka G. -Tóth
- **Copyright**: Copyright © 2025 András Czégel, Boglárka G. -Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21222 (`arXiv:2503.21222v2`); DOI: https://doi.org/10.1140/epjqt/s40507-025-00364-z
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All discrepancies below refer to the compiled source `main.tex`
(`arXiv:2503.21222`) and are accompanied by compiling standard-Lean-axioms witnesses.

1. **Appendix A constant sign (`main.tex:476, 483`)**: In the spin-variable expansion
   $x = (\hat{x} + \mathbf{1})/2$, line 473 correctly obtains $- M \hat{b}^T \hat{A} \mathbf{1}$,
   whereas lines 476 and 483 print $+ M \hat{b}^T \hat{A} \mathbf{1}$.
   - Counterexample: `Papers.arxiv_2503_21222.rphConstPaper_discrepancy` ($m = n = 1$,
     $c = 0$, $A = (1)$, $b = (1)$, $M = 1$, giving $\mathrm{RQP}(1) = 0 \ne 2$).
   - Repaired identity: `Papers.arxiv_2503_21222.BLP.rqpEval_eq_rph_energy_add_const`.

2. **Section 2.3.3 feasibility check (`main.tex:235`)**: The display for the feasible sample
   index set $S$ writes $\sum_i A_{ji} X_{i\ell} = \mathbf{0}$ without subtracting $b_j$
   (contrast `(BLP)` at `main.tex:92` and the violation matrix at `main.tex:255`).
   - Counterexample: `Papers.arxiv_2503_21222.feasibility_check_missing_b_counterexample`.
   - Faithful definition: `Papers.arxiv_2503_21222.BLP.feasibleSampleIndices`.

3. **Appendix B quotient bound Eq. (`eq:app_M`) (`main.tex:546`)**: The inequality
   $\frac{\max_{x,x'} c^T(x - x')}{\min_{x'} (Ax' - b)^T(Ax' - b)} \ge
   \max_{x,x'} \frac{c^T(x - x')}{(Ax' - b)^T(Ax' - b)}$
   can fail when $\max_{x,x'} c^T(x - x') < 0$ (dividing a negative numerator by a smaller
   positive denominator decreases the quotient).
   - Counterexample: `Papers.arxiv_2503_21222.eq_app_M_counterexample` ($n = 2, m = 1$,
     $c = (1, 1)$, $A = (1, 2)$, $b = (0)$, where $-1 < -2/9$).
   - Sharp repair: `Papers.arxiv_2503_21222.BLP.maxSeparationRatio_le_div_of_nonneg` (holds
     whenever $\max_{x,x'} c^T(x - x') \ge 0$). Note that the downstream upper bound
     `main.tex:565` replaces the numerator by $\sum_i |c_i| \ge 0$ and holds unconditionally
     (`Papers.arxiv_2503_21222.BLP.maxSeparationRatio_le_inv_kappa_mul_sum_abs`).

4. **Appendix B strict separation vs. equality at `M = (1/κ) ∑_i |c_i|` (`main.tex:525, 554, 565`)**:
   - Line 525 requires strict inequality $c^T x < c^T x' + M \|Ax' - b\|_2^2$, while line 565
     sets $M = \frac{1}{\kappa}\sum_i |c_i|$ with non-strict $\ge$. Equality can be attained,
     making an infeasible vector tie a feasible optimum
     (`Papers.arxiv_2503_21222.bigM_equality_not_strict_counterexample`). Any strict
     $M > \frac{1}{\kappa}\sum_i |c_i|$ guarantees strict separation
     (`Papers.arxiv_2503_21222.BLP.separates_of_gt_inv_kappa_mul_sum_abs`) and exact
     BLP/QUBO/RPH minimizer equivalence
     (`BLP.isOptimal_iff_isMinimizer_toQUBO`, `BLP.isOptimal_iff_isGroundState_toRPH`).
   - For entries on a $\delta\mathbb{Z}$ numerical grid (`main.tex:554`), the sharp squared-norm
     lower bound is $\kappa = \delta^2$ (`BLP.penaltySq_ge_sq_of_grid`), specializing to
     $\kappa = 1$ for integer $A, b$ (`BLP.penaltySq_ge_one_of_int`).

5. **Appendix D coupling-count formula and general-`A` monotonicity (`main.tex:595-601`)**:
   - The proof of Statement 1 writes $NZ(J^{(i)}) = k(k - 1)/2 - \delta_k$ in terms of the $k$
     active rows of $\hat{A}^{(i)}$ and orthogonal row pairs $\delta_k$, and concludes
     $NZ(J^{(i)}) \le NZ(J^{(i+1)})$. However, $J^{(i)} = -\frac{1}{4} M (\hat{A}^{(i)})^T
     \hat{A}^{(i)}$ is an $n \times n$ variable-coupling matrix rather than the $m \times m$
     row-Gram matrix $\hat{A}^{(i)} (\hat{A}^{(i)})^T$, and off-diagonal terms of $\hat{A}^T
     \hat{A}$ can cancel when $A$ has mixed signs.
   - Counterexamples: `Papers.arxiv_2503_21222.nz_rph_formula_counterexample` ($m = 1, n = 3$,
     $A = (1, 1, 1)$, $k = 1$, $k(k-1)/2 = 0 \ne 3 = NZ(J)$) and
     `Papers.arxiv_2503_21222.nz_rph_not_monotone_general` ($A = \begin{pmatrix} 1 & 1 \\
     1 & -1 \end{pmatrix}$, where adding row 2 reduces $NZ(J)$ from $1$ to $0$).
   - Sharp repairs: the paper's exact row-pair count and increment decomposition hold verbatim
     for the constraint Gram matrix $\hat{A}\hat{A}^T$
     (`BLP.aboveDiagNonzeroCount_constraintGram_eq`,
     `BLP.aboveDiagNonzeroCount_constraintGram_add`), and coupling monotonicity
     $NZ(J^{(i)}) \le NZ(J^{(i+1)})$ holds for every entrywise nonnegative matrix $A \ge 0$
     with $M \ne 0$ (`BLP.aboveDiagNonzeroCount_rph_mono_of_nonneg`), covering all Weighted
     Exact Set Cover instances.

6. **Appendix D Statement 1 (`main.tex:587-592`, `\newtheorem{statement}[theorem]{Statement}` — Theorem 1 counter)**:
   - The proof of Statement 1 cites empirical density observations rather than a formal proof,
     and the literal inequality
     $\mathcal{A}(\mathrm{RPH}^{(i)}) / \mathrm{OPT}(\mathrm{RPH}^{(i)}) \le
     \mathcal{A}(\mathrm{RPH}^{(i+1)}) / \mathrm{OPT}(\mathrm{RPH}^{(i+1)})$
     admits a counterexample for standard $p = 1$ QAOA on valid nonnegative 0-1 integer BLPs with strict
     big-$M$ separation: on $\min \{x_1 + 5 x_2 \mid x_1 + x_2 = 1\}$ with $M = 7$,
     $\mathrm{OPT}(\mathrm{RPH}^{(0)}) = -3 < 0$, $\mathrm{OPT}(\mathrm{RPH}^{(1)}) = -2 < 0$,
     $p = 1$ QAOA is exact on $\mathrm{RPH}^{(0)}$ (ratio $1$) and strictly suboptimal on
     $\mathrm{RPH}^{(1)}$ (ratio $< 1$ because dividing by negative $\mathrm{OPT}$ reverses
     the order), both in ideal expectation and in $q$-shot least measured energy for every
     $(\gamma, \beta)$ and every $q \ge 1$
     (`Papers.arxiv_2503_21222.not_statement1_universal_qaoa1`,
     `Papers.arxiv_2503_21222.statement1_refuted_qaoa1`; standing-hypothesis non-vacuity in
     `Papers.arxiv_2503_21222.statement1_standing_hypotheses_inhabited`; exact Algorithm 1
     transition $\mathrm{RPH}^{(0)} \to \mathrm{RPH}^{(1)}$ for every $t \le 1$ in
     `Papers.arxiv_2503_21222.statement1_algorithm_step`).
   - Moreover, even reversing the inequality or comparing relative error
     $|\mathcal{A}(H)/\mathrm{OPT}(H) - 1|$ fails for $p = 1$ QAOA: on the nonnegative integer
     BLP $\min \{x_1 + 3 x_2 \mid x_1 + 2 x_2 = 0\}$ with $M = 10$, $p = 1$ QAOA is strictly
     suboptimal on $\mathrm{RPH}^{(0)}$ ($0$ couplings) yet $100\%$ exact on $\mathrm{RPH}^{(1)}$
     ($1$ coupling) (`Papers.arxiv_2503_21222.not_statement1_reversed_universal_qaoa1`,
     `Papers.arxiv_2503_21222.statement1_reversed_refuted_qaoa1`).
   - Downstream results not formalized: None (the informal optimality commentary in Section 3.1,
     `main.tex:363`, rests on Statement 1; Statement 2 in Appendix D is logically independent and
     formalized in full).

7. **Appendix D Statement 2 (`main.tex:613-629`)**:
   - Line 626 omits the factor $q$ on the right-hand side of the displayed inequality (which is
     present in Eq. (`eq:piXi`) at `main.tex:621`).
   - Without $c \ge 0$, the sublevel set $\{x \mid \mathrm{RQP}^{(i)}(x) < M\}$ can include
     infeasible assignments (`rqpFeasibleSet_ne_relaxed_counterexample`). Under $c \ge 0$,
     $\sum_i c_i < M$, and $\kappa \ge 1$, the sublevel set coincides identically with the
     relaxed feasible region (`BLP.rqpFeasibleSet_eq_relaxed_feasibleSet`).
   - Statement 2 holds unconditionally in both the energy-cutoff formulation
     (`BLP.statement2_rqp_cutoff`, assuming $M \ge 0$ and nonemptiness of
     $\mathcal{S}_{\mathrm{RQP}^{(i+1)}}$) and the relaxed-feasible-region formulation
     (`BLP.statement2_relaxed_feasible`), with non-vacuity verified in `statement2_nonvacuity`.

8. **Minor typographic notes**: Algorithm 1 (`main.tex:309`) prints $\mathbf{0}_{n \times m}$
   for the $m \times n$ matrix $\hat{A}^{(0)}$, and `main.tex:496` prints $\sum_j h_i \sigma_i$
   in place of $\sum_i h_i \sigma_i$ (as in `main.tex:152`).

## Module & Declaration Map

| Source reference (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2503_21222.*`) |
| :--- | :--- | :--- |
| §2.1 `(BLP)` (`L91-95`), §2.2 `(QUBO)`/`(RQP)`/`(RPH)` (`L106-170`) | `Defs.lean` | `BLP`, `QUBO`, `IsingHamiltonian`, `BLP.selectA`, `BLP.selectB`, `BLP.toQUBO`, `BLP.rqp`, `BLP.toRPH` |
| §2.2.1 penalty & Eq. (`eq:trivi`) (`L110-144`), App. A (`L457-516`) | `QuboIsing.lean` | `BLP.penaltySq_eq_quadratic`, `BLP.toQUBO_Q_isSymm`, `BLP.toQUBO_eval_eq`, `BLP.rqpEval_empty`, `BLP.rqp_empty_isMinimizer`, `BLP.rqpEval_eq_rph_energy_add_const`, `BLP.isMinimizer_rqp_iff_isGroundState_rph`, `rphConstPaper_discrepancy` |
| §3.2 Weighted Exact Set Cover (`L369-378`) | `QuboIsing.lean` | `WeightedExactCover`, `WeightedExactCover.isExactCover_iff_isFeasible`, `WeightedExactCover.isOptimal_iff_toBLP_isOptimal` |
| App. B big-$M$ bounds (`L519-567`) | `BigM.lean` | `BLP.Separates`, `BLP.separates_iff_maxSeparationRatio_lt`, `BLP.isOptimal_iff_isMinimizer_toQUBO`, `BLP.isOptimal_iff_isGroundState_toRPH`, `BLP.objective_sub_le_sum_abs`, `BLP.penaltySq_ge_sq_of_grid`, `BLP.penaltySq_ge_one_of_int`, `BLP.maxSeparationRatio_le_inv_kappa_mul_sum_abs`, `BLP.separates_of_gt_inv_kappa_mul_sum_abs`, `BLP.maxSeparationRatio_le_div_of_nonneg`, `eq_app_M_counterexample`, `bigM_equality_not_strict_counterexample` |
| §2.3 sampling, feasibility, violation scores, updates (`L210-298`), Alg. 1 (`L305-326`), App. C (`L569-580`) | `Algorithm.lean` | `SampleBatch`, `BLP.feasibleSampleIndices`, `feasibility_check_missing_b_counterexample`, `BLP.violationMatrix`, `BLP.violationScore`, `BLP.violationScore_mem_Icc`, `selectA_nextActiveSet`, `selectB_nextActiveSet`, `constraintGen_reaches_full_within_m`, `addedConstraints_t_eq_zero`, `mem_addedConstraints_t_small_pos`, `mem_addedConstraints_t_eq_max`, `addedConstraints_t_eq_max_singleton` |
| App. D Statement 1 proof coupling count (`L595-601`) | `CouplingCount.lean` | `aboveDiagNonzeroCount`, `BLP.constraintGram`, `BLP.aboveDiagNonzeroCount_constraintGram_eq`, `BLP.aboveDiagNonzeroCount_constraintGram_add`, `BLP.aboveDiagNonzeroCount_rph_mono_of_nonneg`, `nz_rph_formula_counterexample`, `nz_rph_not_monotone_general` |
| §2.3.1, §2.5 QAOA & App. D Statement 1 (`L208, 334, 587-592`) | `QAOA.lean` | `rxMatrix`, `mixerMatrix`, `costMatrix`, `qaoa1State`, `qaoa1Measure`, `expectedEnergy`, `qaoa1OptEnergy`, `expectedMinEnergyShots`, `statement1_standing_hypotheses_inhabited`, `statement1_algorithm_step`, `statement1_refuted_qaoa1`, `not_statement1_universal_qaoa1`, `statement1_reversed_refuted_qaoa1`, `not_statement1_reversed_universal_qaoa1` |
| App. D Statement 2 (`L613-629`) | `FeasibilityMonotonicity.lean` | `BLP.rqpFeasibleSet`, `BLP.rqpFeasibleSet_eq_relaxed_feasibleSet`, `BLP.singleSampleFeasibleProb_eq`, `BLP.expectedFeasibleCount_eq`, `BLP.expectedFeasibleCount_eq_of_subset`, `BLP.statement2_rqp_cutoff`, `BLP.statement2_relaxed_feasible`, `rqpFeasibleSet_ne_relaxed_counterexample`, `statement2_nonvacuity` |

## Upstream Libraries Reused

- **`CslibFrontier`**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.unitaryEquiv`,
  `Cslib.Quantum.measure`, `Cslib.Quantum.pauliX`
  (`CslibFrontier.Computability.Circuit.Quantum.Basic`, `CslibFrontier.Foundations.Quantum.Pauli`).
- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFinset`,
  `Cslib.Probability.PMF.uniformOfFinset_apply` (`Cslib.Probability.PMF`).
- **`Mathlib`**: real and complex matrix algebra (`Matrix.unitaryGroup`, `Matrix.IsSymm`,
  `dotProduct`), finite combinatorics (`Finset.inf'`, `Finset.sup'`, `Fintype.piFinset`),
  trigonometric functions, and compactness (`IsCompact.exists_isMinOn`).

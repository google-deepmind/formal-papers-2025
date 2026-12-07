# Efficient Remote Monitoring through Noisy Random Access with Retransmissions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Sergey G. Foss, Dmitriy K. Kim, and Andrey M. Turlikov, *"Efficient Remote Monitoring through Noisy Random Access with Retransmissions"* (`arXiv:2507.12368v1`), proved entirely in Lean with standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: Efficient Remote Monitoring through Noisy Random Access with Retransmissions
- **Authors**: Sergey G. Foss (Heriot-Watt University), Dmitriy K. Kim (Narxoz University), Andrey M. Turlikov (HSE University)
- **Copyright**: Copyright © 2025 Sergey G. Foss, Dmitriy K. Kim, and Andrey M. Turlikov (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2507.12368](https://arxiv.org/abs/2507.12368) (`arXiv:2507.12368v1`, submitted 2025-07-16, updated 2025-07-17; categories `cs.IT`, `math.IT`, `math.PR`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2507_12368/` and `Papers/arxiv_2507_12368.lean`, together with `README.md` (`## Formalization Notes`), are an AI-generated mathematical formalization adapted from `arXiv:2507.12368v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, theorems, corollaries, remarks, analytical propositions, numerical examples, and proofs in the compiled source of `arXiv:2507.12368v1` (Sections 2–6 and Appendices 1–2):

1. **Finite-user two-state Markov random access model (Section 2)**:
   - Construction of the two-state Markov transition kernel on `{0, 1}` (`Bool`) with $p_{0,1} = q \in (0, 1)$, $p_{0,0} = 1 - q$, $p_{1,0} = 1$, $p_{1,1} = 0$, its unique stationary distribution $(\pi_0, \pi_1) = (\frac{1}{1+q}, \frac{q}{1+q})$, irreducibility, aperiodicity, and total-variation convergence to equilibrium (`userKernel_invariant`, `unique_invariant_userKernel`, `userKernel_isIrreducible`, `userKernel_isAperiodic`, `tendsto_tvDist_userKernel`).
   - Doubly-infinite stationary trajectory law `userProcessLaw` on `ℤ → Bool`, independent Bernoulli slot-noise process `noiseProcessLaw` on `ℕ → Bool` with distortion probability $\varepsilon \in [0, 1)$, and joint network probability space `FiniteNetworkSample N = (Fin N → (ℤ → Bool)) × (ℕ → Bool)` (`networkMeasure`).
   - Slot success events $F_n$, slot delivery events $D_n$, and conditional delivery independence across distinct time slots (`cond_real_slotDelivered_given_slotSuccess`, `cond_real_iInter_slotDelivered_given_slotSuccess`).

2. **Preemptive retransmission protocol and finite-user delivery probabilities (Section 3 & Appendix 1)**:
   - Inclusion-exclusion for interval-contiguous events (`measureReal_biUnion_interval_contiguous`) and exact joint success probability $\mathbf{P}(F_a \cap F_{a+j} \mid T_0^{(0)} = 1)$ (`cond_real_preemptiveMsgSuccess_inter`).
   - **Theorem 1** (`theorem1_individual`, `theorem1_system`): exact closed-form individual delivery probability $V$ and system delivery probability $W = N \frac{q}{1+q} V$.
   - **Corollaries 1–2** (`corollary1_individual`, `corollary1_system`, `corollary2_strictAnti_individual`, `corollary2_max_at_zero`): noiseless specialization ($\varepsilon = 0$) and strict monotonicity showing $K = 0$ maximizes $V$ and $W$ for $N > 1$.
   - **Remarks 1–2** and **Figure 1** (`remark1_same_maximizers`, `remark2_silence_window`, `figure1_preemptive_overlap`).

3. **Non-preemptive state-history protocol (Section 3, Remark 3 & Figure 3)**:
   - Binary state-history vectors of length $K + 1$ (`stateHistoryVector`, `figure3_history_vectors`) and non-preemptive retransmission events (`nonPreemptiveMsgDelivered`).
   - **Remark 3** (`remark3_individual`, `remark3_system`): exact closed-form delivery probabilities $\widetilde{V}$ and $\widetilde{W}$.
   - Strict comparison (`individualDeliveryProb_le_nonPreemptive`, `individualDeliveryProb_eq_nonPreemptive_of_le_one`, `individualDeliveryProb_lt_nonPreemptive`, `systemDeliveryProb_lt_nonPreemptive`): $V \le \widetilde{V}$ for all parameters, $V = \widetilde{V}$ for $K \le 1$, and $V < \widetilde{V}$ strictly whenever $N \ge 2$ and $K \ge 2$.

4. **Infinite-user limit and direct Poisson model (Section 4 & Appendix 2)**:
   - **Theorem 2** (`tendsto_individualDeliveryProb`, `tendsto_systemDeliveryProb`): convergence $V \to V_\infty$ and $W \to W_\infty = \lambda V_\infty$ as $N \to \infty$, $q_N \to 0$, $N q_N \to \lambda \ge 0$.
   - **Remark 6** (`tendsto_nonPreemptiveIndividualProb`, `tendsto_nonPreemptiveSystemProb`): convergence of the non-preemptive probabilities $\widetilde{V} \to V_\infty$ and $\widetilde{W} \to W_\infty$ in the same scaling regime.
   - **Remark 5 & Appendix 2** (`InfiniteNetworkSample`, `infiniteNetworkMeasure`, `infiniteNetworkMeasure_real_poissonMsgSuccess_inter`, `theorem2_poisson_individual`, `theorem2_poisson_system`): direct construction of the infinite-user slotted ALOHA system with i.i.d. $\mathrm{Poisson}(\lambda)$ arrivals $\{\xi_n\}_{n \in \mathbb{Z}}$ and direct derivation of $V_\infty$ and $W_\infty$.
   - **Remark 4** and **Corollaries 3–4** (`remark4_same_maximizers`, `corollary3_individual`, `corollary3_system`, `corollary4_strictAnti_individual`, `corollary4_max_at_zero`).

5. **Optimal number of retransmissions (Section 5)**:
   - Optimal retransmission regions `optimalRetransmissionRegion K` in the $(\varepsilon, \lambda)$ plane and proof that $(\varepsilon, \frac{1}{K+1})$ lies in `optimalRetransmissionRegion K` for all $\varepsilon \in (0, 1)$ sufficiently close to $1$ (`optimalRetransmissionRegion_contains_near_one`).
   - Continuous relaxation $g(x)$ (`continuousRelaxationG`), exact derivative $g'(x) = -\lambda(1 - e^{-\lambda}) e^{-x\lambda} F(x)$ (`hasDerivAt_continuousRelaxationG`), existence and uniqueness of the positive root $x^* > 0$ of $F(x) = 0$ (`existsUnique_optimalAuxF_root`), and global maximality of $g$ at $x^*$ (`continuousRelaxationG_isMaxOn_root`).
   - Sign constancy $F'(x) > 1$ and $F''(x) < 0$ (`optimalAuxFDeriv_gt_one`, `optimalAuxFSecondDeriv_neg`), global convergence of the Newton-Raphson sequence $x_{n+1} = x_n - F(x_n)/F'(x_n)$ for every initial value $x_0 \in \mathbb{R}$ (`tendsto_newtonSeq`), and explicit quadratic first-step error bound $|x_1 - x^*| \le C(\lambda, \varepsilon)(x_0 - x^*)^2$ for all $x_0 \ge 0$, including $x_0 = 1/\lambda$ (`newtonStep_quadratic_error`, `newtonStep_inv_lam_quadratic_error`).

6. **Numerical examples, intended-domain witnesses, and source discrepancy notes (Section 6)**:
   - Quantitative verification of **Examples 1–5** (`example1_finite_values`, `example1_infinite_values`, `example2_close_values`, `example3_finite_values`, `example3_infinite_values`, `example4_nonPreemptive_strictly_better`, `example5_nonPreemptive_strictly_better`).
   - Concrete intended-domain non-vacuity witnesses (`theorem1_intended_domain_witness`, `remark3_intended_domain_witness`, `theorem2_poisson_intended_domain_witness`, `section5_newton_intended_domain_witness`).
   - Compiling Lean counterexamples (`erratum1_incl_index_mismatch` through `erratum5_appendix2_joint_prob_counterexample`) for five minor repairable source discrepancies documented in `## Formalization Notes` below.

## Formalization Notes

All main theorems (**Theorem 1**, **Theorem 2**, **Remark 3**, **Corollaries 1–4**, and the Section 5 optimization results) hold unconditionally as stated and are proved in full under standard Lean axioms. The compiled source `arXiv:2507.12368v1` (`main_arxiv.tex`) contains five minor repairable typographical or numerical discrepancies in intermediate equations and Section 6 examples, each repaired and paired with a compiling standard-Lean-axioms counterexample in `Examples.lean`:

1. **Inclusion-exclusion double-sum index range in Eq. `\eqref{incl}` (`main_arxiv.tex:777, 780`, `arXiv:2507.12368v1`)**: Line 777 writes $\sum_{0 \le i \le K-1,\, i < j \le K} \mathbf{P}(F_i F_{i+j})$, pairing the $F_i F_j$ range $i < j \le K$ (line 765) with the offset summand $F_i F_{i+j}$ (which uses $1 \le j \le K - i$, as written on line 815), and line 780 writes $\mathbf{P}(F_i F_l F_j)$ with $l, j$ transposed. The sharp double-sum identity is proved in `measureReal_biUnion_interval_contiguous` (`InclusionExclusion.lean`), and `erratum1_incl_index_mismatch` (`Examples.lean`) exhibits the mismatch at $K = 2, q = \frac{1}{2}, \varepsilon = \frac{1}{2}$.
2. **Boundary exponent $(1 - q)^{i+j-1}$ at $i = j = 0$ in Eq. `\eqref{thu}` (`main_arxiv.tex:794`, `arXiv:2507.12368v1`)**: Eq. `\eqref{thu}` writes $\mathbf{P}(F_i F_{i+j}) = \frac{1}{(1+q)^{N-1}} (1-q)^{(N-1)(K+j)} (1-q)^{i+j-1}$ for $i + j \le K$, which is exact for $i + j \ge 1$, whereas at $i = j = 0$ the third factor is $1$ rather than $(1-q)^{-1}$ (Theorem 1 itself uses `\eqref{thu}` only for $j \ge 1$ and treats $i = 0$ separately). `cond_real_preemptiveMsgSuccess_inter` (`FiniteUserDelivery.lean`) proves the exact formula with `if a + j = 0 then 1 else (1 - q) ^ (a + j - 1)`, and `erratum2_thu_boundary_counterexample` (`Examples.lean`) verifies the $i = j = 0$ case ($\frac{1}{6} \ne \frac{1}{3}$).
3. **Inverted non-delivery ratios in Examples 1 and 3 (`main_arxiv.tex:540, 586`, `arXiv:2507.12368v1`)**: Line 540 writes $\frac{1 - V_\infty(7)}{1 - V_\infty(0)} = 7.9$ and $\frac{1 - V(7)}{1 - V(0)} = 13.6$, and line 586 writes $\frac{1 - V_\infty(8)}{1 - V_\infty(0)} = 30.76$ and $\frac{1 - V(8)}{1 - V(0)} = 58$. The numerical figures are the reciprocal improvement ratios $\frac{1 - V_\infty(0)}{1 - V_\infty(K)}$ and $\frac{1 - V(0)}{1 - V(K)}$ (with lines 544, 547, 589, 592 reporting rounded values for $K = 6$ and $K = 7$), whereas the displayed fractions are strictly less than $1$. Theorems `example1_finite_values`, `example1_optimal_k6_values`, `example1_infinite_values`, `example3_finite_values`, `example3_infinite_values`, and `erratum3_example1_and_example3_inverted_ratios` (`Examples.lean`) verify both the forward ratios and the strict inequality $< 1$ for the inverted expressions.
4. **Ordering prose in Example 4 and parameter value in Example 5 (`main_arxiv.tex:611, 615, 620`, `arXiv:2507.12368v1`)**: Line 611 writes that $1 - \widetilde{V}$ is higher than $1 - V$, whereas removing preemption strictly increases delivery probability for $N \ge 2, K \ge 2$ so $1 - \widetilde{V} < 1 - V$ (as noted in Example 5 line 625); additionally, Example 5 line 615 states $q = 0.00526$ while Figure 6 caption line 620 states $q = 0.0526$. `individualDeliveryProb_lt_nonPreemptive` (`NonPreemptive.lean`), `example4_and_example5_plotted_values`, and `erratum4_example4_and_example5_discrepancies` (`Examples.lean`) formalize the strict inequality and both parameter values.
5. **Joint success exponent in Appendix 2 (`main_arxiv.tex:848`, `arXiv:2507.12368v1`)**: Line 844 identifies $F_i F_{i+j} = \{\xi_{-K+i} = 0, \dots, \xi_{i+j} = 0\}$ ($K + j + 1$ slots), whereas line 848 writes $e^{-\lambda(K + j - i + 1)}$ with an extra $-i$ in the exponent. `infiniteNetworkMeasure_real_poissonMsgSuccess_inter` (`InfiniteUserLimit.lean`) proves $\mathbf{P}(F_a \cap F_{a+j}) = e^{-\lambda(K + j + 1)}$ (which yields Eq. `\eqref{V_inf}` of Theorem 2), and `erratum5_appendix2_joint_prob_counterexample` (`Examples.lean`) verifies $e^{-4} \ne e^{-3}$ at $K = 2, \lambda = 1, i = j = 1$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2507.12368v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 3 & Appendix 1 (`\eqref{incl}`): Combinatorial inclusion-exclusion | `Papers/arxiv_2507_12368/InclusionExclusion.lean` | `sum_powerset_pow_card`, `indicator_biUnion_eq_sum_powerset`, `measureReal_biUnion_eq_sum_powerset`, `measureReal_biUnion_interval_contiguous` |
| Section 2: Finite-user model | `Papers/arxiv_2507_12368/FiniteUserModel.lean` | `userKernel`, `stationaryUserPMF`, `unique_invariant_userKernel`, `tendsto_tvDist_userKernel`, `userProcessLaw`, `networkMeasure`, `slotSuccess`, `slotDelivered`, `cond_real_iInter_slotDelivered_given_slotSuccess` |
| Section 3 & Appendix 1: Theorem 1, Corollaries 1–2, Remarks 1–2 | `Papers/arxiv_2507_12368/FiniteUserDelivery.lean` | `individualDeliveryProb`, `systemDeliveryProb`, `cond_real_preemptiveMsgSuccess_inter`, `theorem1_individual`, `theorem1_system`, `corollary1_individual`, `corollary2_max_at_zero`, `remark1_same_maximizers`, `remark2_silence_window` |
| Section 3 & Figure 3: Non-preemptive history protocol | `Papers/arxiv_2507_12368/NonPreemptive.lean` | `stateHistoryVector`, `figure3_history_vectors`, `nonPreemptiveIndividualProb`, `nonPreemptiveSystemProb`, `remark3_individual`, `remark3_system`, `individualDeliveryProb_lt_nonPreemptive`, `individualDeliveryProb_lt_nonPreemptive_one` |
| Section 4 & Appendix 2: Infinite-user limit & Poisson model | `Papers/arxiv_2507_12368/InfiniteUserLimit.lean` | `theorem2IndividualFormula`, `theorem2SystemFormula`, `tendsto_individualDeliveryProb`, `tendsto_systemDeliveryProb`, `tendsto_nonPreemptiveIndividualProb`, `infiniteNetworkMeasure`, `theorem2_poisson_individual`, `corollary3_individual`, `corollary4_max_at_zero` |
| Section 5: Optimal retransmissions & Newton-Raphson | `Papers/arxiv_2507_12368/OptimalRetransmission.lean` | `optimalRetransmissionRegion`, `optimalRetransmissionRegion_contains_near_one`, `continuousRelaxationG`, `optimalAuxF`, `existsUnique_optimalAuxF_root`, `continuousRelaxationG_isMaxOn_root`, `tendsto_newtonSeq`, `newtonStep_quadratic_error`, `newtonSeq_quadratic_step` |
| Section 6: Numerical examples & discrepancy counterexamples | `Papers/arxiv_2507_12368/Examples.lean` | `example1_finite_values`, `example1_optimal_k6_values`, `example1_infinite_values`, `example2_close_values`, `example3_finite_values`, `example3_infinite_values`, `example4_nonPreemptive_strictly_better`, `example5_nonPreemptive_strictly_better`, `erratum1_incl_index_mismatch`–`erratum5_appendix2_joint_prob_counterexample` |
| Umbrella export | `Papers/arxiv_2507_12368.lean` | Re-exports all seven modules above |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2507_12368'
```

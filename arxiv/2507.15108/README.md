# Noise Quantification and Control in Circuits via Strong Data-Processing Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2507.15108v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

## Source & Attribution

- **Title**: *Noise Quantification and Control in Circuits via Strong Data-Processing Inequalities*
- **Author(s)**: Chenyang Sun
- **Copyright**: Copyright © 2025 Chenyang Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15108 (`arXiv:2507.15108v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, lemma, theorem, corollary, and mathematical remark in the compiled body of
`main.tex` (`arXiv:2507.15108v1`) is formalized inside
`namespace Papers.arxiv_2507_15108` under standard Lean axioms:

1. **`BinaryChannelSDPI.lean` (Sections 1 & 2.1)**:
   - Finite-alphabet data-processing inequalities in nats and base-2 bits (`data_processing_inequality`,
     `data_processing_inequality_bits`).
   - Asymmetric `(a, b)`-noisy binary channels (`binaryNoisyChannel`, `IsBinaryNoisyChannel`),
     induced output-probability affine map `binaryChannelMap`, and strong data-processing
     contraction coefficient `sdpiContraction` ($c_{a,b} = 1 - (\sqrt{b(1-a)} + \sqrt{a(1-b)})^2$).
   - Second-difference representations of binary mutual information
     (`mutualInfoRVBase2_bool_eq_secondDiff`, `mutualInfoRVBase2_bool_post_eq_secondDiff`) and
     the variational second-derivative supremum principle
     (`variational_secondDiff_ratio_sup_ereal`, `variational_secondDiff_ratio_sup_real`).
   - Gate strong data-processing inequality and optimal signal rate $p^*$ (`gate_sdpi_mul`,
     `gate_sdpi_div`, `optimalSignalRate`, `optimalSignalRate_achieves_sdpiContraction`), together with the conditioned gate SDPI
     (`condMutualInfoRVBase2_eq_sum_cond`, `conditioned_gate_sdpi_mul`,
     `conditioned_gate_sdpi_div`), absence of any nontrivial positive
     lower bound (`exists_no_lower_bound_gate_sdpi`), mismatch between $p^*$ and the channel
     stationary probability (`optimalSignalRate_ne_stationary`), and joint non-vacuity witness
     (`exists_gate_sdpi_witness`).

2. **`CircuitDepth.lean` (Section 2.2)**:
   - Directed-acyclic Boolean circuits (`DagCircuit`) on `Digraph V` with directed walk enumeration
     (`DagCircuit.circuitWalks`), contraction-weighted path sums (`DagCircuit.pathWeightSum`),
     depth and fan-in predicates (`DagCircuit.HasDepthLe`, `DagCircuit.HasFanInLe`), canonical
     order-independent noisy wire evaluation (`wireVal`, `preNoise`), and product-measure circuit
     execution (`noisyCircuitMeasure`, `fixedCircuitMeasure`, `ComputesDeltaReliably`).
   - Graph strong data-processing inequality tensorizing mutual information from a distinguished
     input to an arbitrary wire subset over directed paths (`graph_sdpi`, `graph_sdpi_noisyCircuit`).
   - Complete-$k$-ary tree path-weight bound (`tree_path_weight_sum_le`).
   - Minimum circuit depth lower bound when $c_{a,b} k > 1$ (`circuit_depth_bound_gt`) and
     reliability bound $\Delta \le 1/n$ when $c_{a,b} k \le 1$ (`circuit_depth_bound_le`), asymmetric and symmetric component-noise thresholds
     (`noise_threshold_asymmetric`, `noise_threshold_symmetric`), and joint non-vacuity witness
     (`exists_reliable_circuit_depth_bound_witness`).

3. **`MajorityGates.lean` (Sections 3.1 & 3.2)**:
   - Von Neumann's `3`-majority gate (`majority3`, universal `OR`/`AND`/`NOT` identities,
     `majority3InputErr`, `majority3OutputErr`) and critical gate-noise threshold $1/6$
     (`vonNeumann_three_majority_no_reduction`, `vonNeumann_three_majority_reduction_exists`).
   - Generalized `(2n + 1)`-majority gates (`majorityGate`), binomial tail failure probability
     $\Theta_n(p)$ (`majorityInputErr`), exact product-Bernoulli measure realization
     (`majorityGateMeasure`, `majorityGateMeasure_real_wrong_eq`), componentwise stochastic
     domination for inhomogeneous error rates (`majorityGate_inhomogeneous_output_err_le`), and
     strict convexity/derivative at $1/2$ (`strictConvexOn_majorityInputErr`,
     `deriv_majorityInputErr_half`).
   - Critical gate-noise threshold $\epsilon < (1 - 1/C(n))/2$ (`majorityNoiseThreshold`,
     `general_vonNeumann_no_reduction`, `general_vonNeumann_no_reduction_prob`,
     `general_vonNeumann_reduction_exists`, `general_vonNeumann_reduction_exists_prob`), comparison with the Evans–Schulman $(2n+1)$-input threshold
     (`majorityNoiseThreshold_lt_es_threshold`), Chernoff upper bound $\Theta_n(p) \le 2^{2n}(p(1-p))^n$
     (`majorityInputErr_le_four_pow_mul`), and sufficient gate order
     $n(\epsilon, \delta, p)$ for $\delta$-reliability (`sufficientMajorityOrder`,
     `majorityGate_sufficient_order`).

4. **`Appendix.lean` (Appendix A)**:
   - Spectral diagonalization of the asymmetric $2 \times 2$ channel transition matrix
     (`binaryTransitionMatrix_diagonalization`), closed-form finite-time distribution
     (`markovChainLaw_binary_closed_form`), and limiting stationary distribution of
     `TauCeti.Probability.markovChainLaw` (`tendsto_markovChainLaw_binary_limiting_dist`).
   - Exact combinatorial evaluation $\sum_{k=n+1}^{2n+1} \binom{2n+1}{k}(2k - 2n - 1) = (2n+1)\binom{2n}{n}$
     (`binomial_weighted_tail_sum_int`, `binomial_weighted_tail_sum`).
   - Asymptotic expansion $C(n) = \frac{2}{\sqrt{\pi}}\sqrt{n} + O(1/\sqrt{n})$ via Wallis bounds on
     central binomial coefficients (`majoritySlopeCoeff_bounds`, `majoritySlopeCoeff_isBigO`).
   - Multiplicative Cramér–Chernoff upper-tail bound for `ProbabilityTheory.binomial`
     (`binomial_chernoff_upper_hasLaw`, `binomial_chernoff_upper`, `binomial_chernoff_upper_nat`).

## Formalization Notes

Four compiled statements in `arXiv:2507.15108v1` (`main.tex`)
require minor hypothesis sharpenings or a coordinate correction for unconditional validity; in
each case a counterexample to the literal statement and the sharpened repair (together with all
downstream results) are proved under standard Lean axioms in `namespace Papers.arxiv_2507_15108`:

1. **Variational second-difference ratio lemma (`\label{lem: ratiosup}`, `main.tex:328–341`,
   `arXiv:2507.15108v1`)**: The compiled statement assumes twice-differentiable convex functions on
   $[0, 1]$, which allows $g'' \equiv 0$ (e.g. $f(t) = t^2, g(t) = 0$) and unbounded ratios on
   $(0, 1)$ (e.g. strictly convex $f(t) = t^2, g(t) = t^4$ with $f''/g'' = 1/(6t^2)$), while the
   application at `main.tex:339` takes $g = h_2$, which is strictly concave and nondifferentiable
   at $0, 1$. Witnessed by `Papers.arxiv_2507_15108.exists_convex_secondDiff_ratio_counterexamples`
   and `Papers.arxiv_2507_15108.not_convexOn_realBinaryEntropyBits`; formalized for continuous functions
   on $[0, 1]$ that are twice differentiable on $(0, 1)$ with constant-sign $g'' \ne 0$ in
   `Papers.arxiv_2507_15108.variational_secondDiff_ratio_sup_ereal` and (when bounded above)
   `Papers.arxiv_2507_15108.variational_secondDiff_ratio_sup_real`.
2. **Reliability range in the circuit depth bound (`\label{thm: depthbound}`, `main.tex:554–619`,
   `arXiv:2507.15108v1`)**: The compiled statement omits $\delta \le 1/2$ (cf. `main.tex:557`),
   which is needed for the monotonicity step $h(\mathbb{P}(C_i(X) \ne f_i(X))) \le h(\delta)$ at
   `main.tex:573`. For $n = 9, k = 1, d = 1, a = b = 1/2$ ($c_{a,b} k = 0 \le 1$) and $\delta = 3/4$,
   a fair-coin gate has error probability $1/2 \le 3/4$ while $\Delta = 1 - h_2(3/4) > 1/9$.
   Witnessed by `Papers.arxiv_2507_15108.depthbound_missing_delta_half_counterexample`; formalized
   with $\delta \le 1/2$ in `Papers.arxiv_2507_15108.circuit_depth_bound_gt` and
   `Papers.arxiv_2507_15108.circuit_depth_bound_le`.
3. **Limiting distribution of iterated `(a, b)`-noisy channels (`\label{lem: limitingdist}`,
   `main.tex:844–939` and remark at `main.tex:419`, `arXiv:2507.15108v1`)**: Under transition
   probabilities $a = \mathbb{P}(Z = 1 \mid Y = 0)$ and $b = \mathbb{P}(Z = 0 \mid Y = 1)$, the
   stationary distribution is $(b / (a + b), a / (a + b))$ rather than $(a / (a + b), b / (a + b))$
   (with eigenvector $(b, a)^\top$ rather than $(a/b, 1)^\top$ at `main.tex:888–899`), and
   convergence independent of the initial law requires $0 < a + b < 2$ (avoiding constancy at
   $a = b = 0$ and period-2 oscillation at $a = b = 1$). Witnessed by
   `Papers.arxiv_2507_15108.limitingdist_swapped_formula_counterexample`,
   `Papers.arxiv_2507_15108.limitingdist_boundary_oscillation_counterexample`, and
   `Papers.arxiv_2507_15108.limitingdist_zero_boundary_counterexample`; formalized in
   `Papers.arxiv_2507_15108.binaryTransitionMatrix_diagonalization`,
   `Papers.arxiv_2507_15108.markovChainLaw_binary_closed_form`, and
   `Papers.arxiv_2507_15108.tendsto_markovChainLaw_binary_limiting_dist` (and
   `Papers.arxiv_2507_15108.optimalSignalRate_ne_stationary` verifies that $p^*$ differs from
   both $b/(a+b)$ and $a/(a+b)$ at $a = 1/2, b = 1/4$).
4. **Threshold upper bound in the binomial Chernoff lemma (`\label{lem: chernoff}`,
   `main.tex:1000–1036`, `arXiv:2507.15108v1`)**: The compiled statement allows any $t \ge N/2$
   without $t < N$ (used at `main.tex:1027`). For $N = 2, p = 1/4, t = 3$, the left-hand side is
   $0$ while the right-hand side evaluates to $-1/324 < 0$ (and $N - t = 0$ at $t = N$). Witnessed
   by `Papers.arxiv_2507_15108.chernoff_gt_N_counterexample`; formalized under $N/2 \le t < N$
   in `Papers.arxiv_2507_15108.binomial_chernoff_upper_hasLaw`,
   `Papers.arxiv_2507_15108.binomial_chernoff_upper`, and the integer-threshold versions used in
   `\label{lem: thetabound}`.

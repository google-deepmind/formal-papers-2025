# Formalization of *Distributed Optimization with Efficient Communication, Event-Triggered Solution Enhancement, and Operation Stopping* (`arXiv:2504.16477v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This formalization establishes all sound definitions, finite-time quantized consensus invariants
and reachability (Algorithm 2), algorithmic transition systems (Algorithms 1, 3, and 4), §VII
target localization, and linear convergence theorems for Algorithms 1 and 3 (`Lemma 1`, `Lemma 2`,
`Theorem 1`, `Theorem 2`) under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), and formally **refutes** the two not valid as stated key claims for Algorithm 4
(`Proposition 1` / `zoom_out_locate_solution` and `Theorem 3` / `converge_algor_4`) via
standard-Lean-axioms counterexample theorems on strongly connected non-symmetric digraphs.

## Formalization Notes

The notes below record mathematical statement discrepancies observed while formalizing
Apostolos I. Rikos, Wei Jiang, Themistoklis Charalambous, and Karl H. Johansson,
*Distributed Optimization with Efficient Communication, Event-Triggered Solution Enhancement,
and Operation Stopping*, `arXiv:2504.16477v1` (`main.tex`).
All counterexamples and disproofs below are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### Algorithm 4 Statement Refutations

Two key claims in Section VI-B of `main.tex` (`arXiv:2504.16477v1`) do not hold as stated under
all standing paper assumptions (Assumptions 1–3, heterogeneous smooth strongly convex costs,
nonnegative rational initial iterates, valid stepsize $\alpha \in (0, 2n/(\mu + L)]$, and
$x^* > 0$) and are formally disproved under standard Lean axioms rather than proved
conditionally.

#### 1. Proposition 1 (`zoom_out_locate_solution`, `main.tex:1279-1286`, `arXiv:2504.16477v1`)

- **Compiled statement**: Assuming $x^* \notin (b_q - N\Delta^{[0]}, b_q + N\Delta^{[0]})$ during
  the operation of Algorithm 4 (`algor_4`, `main.tex:1195-1239`), after a finite number of events
  $$\nu_0 > \left\lceil \frac{\log(x^*) - \log(N\Delta^{[0]})}{\log(c^{\mathrm{out}})} \right\rceil,$$
  nodes obtain $\Delta^{[\nu_0]}$ satisfying $x^* \in (b_q - N\Delta^{[\nu_0]}, b_q + N\Delta^{[\nu_0]})$.
- **Note**: Even when all standing assumptions (Assumptions 1–3, heterogeneous strongly
  convex smooth costs $f_i$, rational nonnegative initialization $x_i^{[0]} \in \mathbb{Q}_{\ge 0}$,
  stepsize $\alpha \in (0, 2n/(\mu + L)]$, and $0 < x^*$) are satisfied on a non-symmetric
  strongly connected digraph, Algorithm 4 need not trigger zoom-out steps. When quantized
  gradient updates partially cancel across agents, Algorithm 2 can return consensus iterates
  $x_i^{[k+1]} = x_i^{[k]} \in [b_q - N\Delta^{[k]}, b_q + N\Delta^{[k]})$, causing Step `3e.2)`
  to execute **zoom-in** steps ($\Delta^{[k+1]} = \Delta^{[k]} / c^{\mathrm{in}}$) indefinitely
  with $\nu_{\mathrm{out}} = 0$ and shrinking dynamic range while $x^*$ remains strictly outside
  $(b_q - N\Delta^{[k]}, b_q + N\Delta^{[k]})$ for every $k \ge 0$. (In addition, $\log(x^*)$ is
  only meaningful when $x^* > 0$, though the counterexample below satisfies $x^* = 10 > 0$.)
- **Formal disproof & non-vacuity**:
  - Disproof: `Papers.arxiv_2504_16477.zoom_out_locate_solution_disproof` in
    `Papers/arxiv_2504_16477/Algorithm4Disproofs.lean`, instantiated on the 3-node directed cycle
    `0 → 1 → 2 → 0` (`D = 2`), $f_i(x) = \frac{1}{2}(x - c_i)^2$ with $c = (-20, 50, 0)$
    ($x^* = 10 \notin (-3, 3)$), $x_i^{[0]} = 0$, $\alpha = 1$, $N = 3$, $\Delta^{[0]} = 1$,
    $c^{\mathrm{in}} = 4/3$, $c^{\mathrm{out}} = 2$, $\varepsilon_{s_1} = \varepsilon_{s_2} = 10^{-3}$,
    proved for **both** quantizer formulations (`shiftedMidRiseQuant 3` and
    `finiteMidRiseQuant 3`) and **every** execution trace `Alg4Exec`: $\Delta_k = (3/4)^k$,
    $b_q = 0$, $\nu_{\mathrm{out}} = 0$, and $10 \notin (b_q - 3\Delta_k, b_q + 3\Delta_k)$ for all
    $k \in \mathbb{N}$.
  - Standing-hypothesis non-vacuity witness:
    `Papers.arxiv_2504_16477.alg4_standing_hypotheses_nonvacuity`.

#### 2. Theorem 3 (`converge_algor_4`, `main.tex:1306-1321`, `arXiv:2504.16477v1`)

- **Compiled statement**: Under Assumptions 1–3 with $\alpha \in (0, 2n/(\mu + L)]$, Algorithm 4
  generates iterates $\{x^{[k]}\}$ satisfying
  $$\|\hat{x}^{[k+1]} - x^*\| \le \left(1 - \frac{\alpha\mu}{n}\right)\|\hat{x}^{[k]} - x^*\| + \left(\frac{4\alpha L}{n} + 2\right)\Delta^{[\nu_{\mathrm{total}}]}.$$
- **Note**: Unlike the infinite-range symmetric quantizer in Algorithms 1 and 3, the bounded
  $N$-bit quantizer saturates outside $(b_q - N\Delta, b_q + N\Delta)$, so the quantization error
  $|z_i^{[k+1]} - Q^{N\mathrm{MRU}}(b_q, z_i^{[k+1]}, \Delta)|$ is unbounded in general. On
  standard smooth strongly convex objectives, bounded saturation pins iterates away from $x^*$,
  and zoom-in trapping can shrink $\Delta$ while $\|\hat{x}^{[k]} - x^*\|$ remains constant.
  Consequently, Algorithm 4 also need not terminate or converge to a neighborhood of $x^*$
  (`main.tex:1331-1333`).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2504_16477.converge_algor_4_disproof`: on the 3-node directed cycle (`D = 2`)
    with $c = (99, 100, 101)$ ($x^* = 100$), $x_i^{[0]} = 0$, $\alpha = 1/2$, $N = 3$,
    $\Delta^{[0]} = 1$, $c^{\mathrm{in}} = c^{\mathrm{out}} = 2$, proved for both
    `shiftedMidRiseQuant 3` and `finiteMidRiseQuant 3` and every execution `Alg4Exec`, saturation
    forces $\hat{x}^{[1]} = \hat{x}^{[2]} = 3$, violating the inequality at both $k = 0$
    ($97 > 262/3$) and $k = 1$ ($97 > 509/6$ for $\Delta^{[0]} = 1$ and $97 > 533/6$ for
    $\Delta^{[1]} = 2$).
  - `Papers.arxiv_2504_16477.converge_algor_4_disproof_zoom_in_trap`: shows the Proposition 1
    zoom-in trap trajectory ($c = (-20, 50, 0)$, $\alpha = 1$, $c^{\mathrm{in}} = 4/3$) also
    violates Theorem 3 for every $k \ge 3$.

Downstream results not formalized (depend on Proposition 1 and Theorem 3): None (no further
numbered theorems, propositions, or corollaries in the compiled paper depend on Proposition 1 or
Theorem 3; the informal finite-time termination/Problem P3 claim in `main.tex:1331-1333` fails on
the same zoom-in trap trajectory, while the numerical simulation plots and bit-count tables in
§VII are empirical benchmarks, and the §VII quadratic target-localization formulation is
formalized in `Convergence.lean`).

---

### Repairable Statement Discrepancies

#### 1. Formula for $Q^{N\mathrm{MRU}}$ (`main.tex:614-617`, `arXiv:2504.16477v1`)

- **Note**: The general definition of $Q^{N\mathrm{MRU}}(b_q, \xi, \Delta)$ writes
  $b_q + (\max(-N, \min(N, \lfloor \xi / \Delta \rfloor)) + 1/2)\Delta$, omitting the base shift
  $-b_q$ inside $\lfloor (\xi - b_q)/\Delta \rfloor$ and writing lower index $-N$ rather than
  $-N - 1$, whereas the 8-level $Q^{3\mathrm{MRU}}$ formula (`main.tex:624-635`) and Fig. 1
  (`main.tex:640-699`) use $b_q + (\max(-N-1, \min(N, \lfloor (\xi - b_q)/\Delta \rfloor)) + 1/2)\Delta$.
- **Formalization & repair**: Both definitions are provided in `Papers/arxiv_2504_16477/Defs.lean`
  (`finiteMidRiseQuant` and `shiftedMidRiseQuant`), with `shiftedMidRiseQuant_three_eq_piecewise`
  verifying exact agreement between `shiftedMidRiseQuant 3` and the 8-branch piecewise formula for
  $Q^{3\mathrm{MRU}}$, and `finiteMidRiseQuant_zero_eq_shifted` proving equivalence when $b_q = 0$
  and $\xi \ge 0$. All Algorithm 4 disproofs hold under both variants.

#### 2. Lower Bound $\beta \ge 0$ in Appendix A Lemma 2 (`lemma_rule`, `main.tex:1617-1624`, `arXiv:2504.16477v1`)

- **Note**: Lemma 2 states $\beta \le \frac{2}{\mu + L}$ without explicitly stating
  $0 \le \beta$. For $\beta < 0$, gradient ascent expands distances: taking $f(x_0, x_1) = \frac{1}{2}x_0^2 + x_1^2$
  ($\mu = 1, L = 2$) and $\beta = -1$ gives $\|(x_1 - x_2) - \beta(\nabla f(x_1) - \nabla f(x_2))\| = 3 > 2 = (1 - \mu\beta)\|x_1 - x_2\|$.
- **Counterexample and formalization**: `Papers.arxiv_2504_16477.lemma_rule_neg_beta_counterexample`
  and `Papers.arxiv_2504_16477.gradStep_contraction` in `Papers/arxiv_2504_16477/Defs.lean`.

#### 3. Time Index $k \ge 1$ and Dimensional $\sqrt{p}$ Scaling in Lemma 1, Theorem 1, and Theorem 2 (`main.tex:1009-1063, 1145-1160, 1742`, `arXiv:2504.16477v1`)

- **Source discrepancies**:
  - **(a) Index $k = 0$**: Lemma 1 (`lemma_uk_phik`, `main.tex:1010`) and Eq. (20)
    (`main.tex:1044`) restrict to $k \ge 1$, because initial node values $x_i^{[0]} \in \mathbb{Q}_{\ge 0}$
    need not be in consensus. Theorem 1 (`main.tex:1053, 1742`) and Theorem 2 (`main.tex:1150`)
    omit the $k \ge 1$ condition in their theorem statements; at $k = 0$ the single-step bound can
    fail even when $\hat{x}^{[0]}$ differs arbitrarily from local states (`theorem1_k_zero_counterexample`).
  - **(b) Ambient dimension $p \ge 5$**: Problem formulation (`main.tex:723`) states
    $f_i : \mathbb{R}^p \to \mathbb{R}$, while scalar mid-rise quantization and Algorithm 2
    (`main.tex:608, 915`) act on scalars $\mathbb{R}$. When applied coordinatewise in
    `EuclideanSpace ℝ (Fin p)`, each of the $p$ coordinates contributes up to $O(\Delta)$ error, so
    the Euclidean norm quantization error scales as $\sqrt{p}\,\Delta$ rather than $\Delta$. The
    unscaled bounds in Lemma 1 and Theorem 1 fail for every $p \ge 5$ even with $k = 1$
    (`lemma1_high_dim_counterexample`, `theorem1_high_dim_counterexample`).
- **Repairs**:
  - Scalar ($p = 1$) Lemma 1, Theorem 1 (one-step, unrolled from $k = 1$, and strict asymptotic
    neighborhood), and Theorem 2 (active steps $k \ge 1$) are proved in
    `Papers/arxiv_2504_16477/Convergence.lean`.
  - Coordinatewise `EuclideanSpace ℝ (Fin p)` repairs with $\sqrt{p}$ scaling are proved in
    `lemma1_high_dim_repair` and `theorem1_high_dim_repair`.

## Source & Attribution

- **Title**: *Distributed Optimization with Efficient Communication, Event-Triggered Solution Enhancement, and Operation Stopping*
- **Author(s)**: Apostolos I. Rikos, Wei Jiang, Themistoklis Charalambous, Karl H. Johansson
- **Copyright**: Copyright © 2025 Apostolos I. Rikos, Wei Jiang, Themistoklis Charalambous, Karl H. Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16477 (`arXiv:2504.16477v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2504_16477` and are re-exported by
[`Papers/arxiv_2504_16477.lean`](Papers/arxiv_2504_16477/):

| Module | Summary |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2504_16477/Defs.lean) | Symmetric and finite-range mid-rise quantizers (`symMidRiseQuant`, `finiteMidRiseQuant`, `shiftedMidRiseQuant`, `Q^{3MRU}` equivalence), digraph closed out-neighborhoods and routing probabilities (`Digraph V`), smooth strongly convex objectives (`IsLocalSmoothStronglyConvex`, `globalCost`, `existsUnique_globalMinimizer`), and Appendix A `lemma_rule` (`gradStep_contraction`, `lemma_rule_neg_beta_counterexample`). |
| [`QuantizedConsensus.lean`](Papers/arxiv_2504_16477/QuantizedConsensus.lean) | Algorithm 2 (`algorithm_1a`) token-splitting loop (`splitTokens`), state machine (`QuantizedConsensusState`, `QuantizedConsensusStep`, `QuantizedConsensusRun`), mass invariants, `D`-epoch min/max-consensus propagation, agreement (`out_eq`), and quantization average error bound (`avg_sub_out_bounds`, Eq. (11)). |
| [`QuantizedConsensusReach.lean`](Papers/arxiv_2504_16477/QuantizedConsensusReach.lean) | Deterministic finite-time reachability (`exists_quantizedConsensusRun`, `exists_quantizedConsensusRun_of_symMidRiseQuant`) via lexicographic reduction of token-value gap and excess along strongly connected digraph walks. |
| [`Algorithms.lean`](Papers/arxiv_2504_16477/Algorithms.lean) | Formal state-transition execution models `Alg1Exec`, `Alg3State`/`Alg3Step`/`Alg3Exec`, and `Alg4State`/`Alg4Step`/`Alg4Exec` (`alg4Quant`), plus existence proofs `exists_alg1Exec` and `exists_alg3Exec`. |
| [`Convergence.lean`](Papers/arxiv_2504_16477/Convergence.lean) | Scalar Lemma 1 (`alg1Exec_xHat_sub_zHat_le`, `alg1Exec_x_sub_xHat_le`), Theorem 1 (`alg1_linear_convergence_step`, `alg1_linear_convergence_unrolled`, `alg1_asymptotic_neighborhood`), Theorem 2 (`alg3_linear_convergence_step`), §VII target localization (`sensorLocalizationCost`, `sensorLocalization_globalMinimizer`), joint non-vacuity witness (`alg1_joint_nonvacuity_witness`), `k = 0` counterexample, and `p ≥ 5` / `√p` high-dimensional counterexamples and repairs (`lemma1_high_dim_repair`, `theorem1_high_dim_repair`). |
| [`Algorithm4Disproofs.lean`](Papers/arxiv_2504_16477/Algorithm4Disproofs.lean) | Concrete 3-node directed cycle `cycle3Digraph`, standing-hypothesis non-vacuity witness (`alg4_standing_hypotheses_nonvacuity`), and standard-Lean-axioms disproofs of Proposition 1 (`zoom_out_locate_solution_disproof`) and Theorem 3 (`converge_algor_4_disproof`, `converge_algor_4_disproof_zoom_in_trap`). |

## Building

```bash
lake build
```

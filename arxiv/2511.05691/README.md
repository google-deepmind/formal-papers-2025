# Network and Risk Analysis of Surety Bonds (`arXiv:2511.05691v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, examples, and appendix derivations of
*Network and Risk Analysis of Surety Bonds* (`arXiv:2511.05691v2`).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing Tamara Broderick, Ali
Jadbabaie, Vanessa Lin, Manuel Quintero, Arnab Sarker, and Sean R. Sinclair, *"Network and Risk
Analysis of Surety Bonds"*, `arXiv:2511.05691v2` (`https://arxiv.org/abs/2511.05691`), together with
compiling counterexamples on genuine contractor networks satisfying all standing model assumptions
and the sharp amended theorems proved in this formalization.

---

### 1. Distributional vs. Almost-Sure Convergence of Global Financial Loss (`parts/stochastic_process.tex`, line 18)

- **Source location**: Section 4 (`parts/stochastic_process.tex`, line 18, immediately
  following Lemma 3).
- **Source statement**: After proving in Lemma 3 that the
  finite-state Markov chain $(\mathbf{X}^t)_{t \in \mathbb{N}}$ converges to a unique stationary
  distribution $\pi(\mathbf{x}) = \lim_{t \to \infty} \Pr(\mathbf{X}^t = \mathbf{x})$, the text
  notes: *"by the continuous mapping theorem and the linearity of $\mathcal{L}(\cdot)$, it follows
  from Lemma 3 that the sequence $\mathcal{L}(\mathbf{X}^t)$ converges almost surely as $t \to
  \infty$ to $\mathcal{L}(\mathbf{X}^\infty)$."*
- **Mathematical note**: Convergence of the marginal laws $\Pr(\mathbf{X}^t = \cdot) \to \pi(\cdot)$
  combined with the continuous mapping theorem yields convergence **in distribution** (and, on the
  finite state space $\{0, 1\}^n$, convergence of expectations $\mathbb{E}[f(\mathcal{L}(\mathbf{X}^t))]
  \to \mathbb{E}_{\mathbf{X}^\infty \sim \pi}[f(\mathcal{L}(\mathbf{X}^\infty))]$), rather than
  almost-sure sample-path convergence along a trajectory $(\mathbf{X}^t(\omega))_{t \in
  \mathbb{N}}$. Because every principal $i \in \mathcal{V} \setminus \mathcal{O}$ has idiosyncratic
  risk $r_i \in (0, 1)$ and exposure $\alpha_i < 1$, its conditional failure probability at every
  step lies strictly inside $(0, 1)$ (Appendix C), so whenever at
  least one principal has positive loss-given-default $\beta_i > 0$, the discrete-valued sequence
  $\mathcal{L}(\mathbf{X}^t(\omega))$ continues to jump infinitely often with probability $1$ and
  does not converge almost surely to any real limit.
- **Compiling counterexamples** (`Papers/arxiv-2511.05691/Counterexamples.lean`):
  - `Papers.arxiv_2511_05691.ContractorNetwork.not_ae_tendsto_globalLoss_of_isPrincipal_loss_pos`
    and `Papers.arxiv_2511_05691.ContractorNetwork.not_exists_ae_tendsto_globalLoss` prove that on
    any `ContractorNetwork` possessing a principal $i_0$ with $\beta_{i_0} > 0$, almost-sure
    convergence of $t \mapsto \mathcal{L}(\omega(t))$ under `chainLaw` is false.
  - `Papers.arxiv_2511_05691.errataWitnessNetwork_not_ae_tendsto_globalLoss` and
    `Papers.arxiv_2511_05691.errataWitnessNetwork_not_exists_ae_tendsto_globalLoss` instantiate
    this refutation on the explicit three-node acyclic contractor network `errataWitnessNetwork`
    (pure principal $0$, intermediary $1$, pure obligee $2$, with $\beta_0 = \beta_1 = 1 > 0$ and
    $\beta_2 = 0$), satisfying all standing model assumptions.
- **Amended statements** (`Papers/arxiv-2511.05691/Stationary.lean`):
  - `Papers.arxiv_2511_05691.ContractorNetwork.tendsto_chainLaw_globalLoss_mem` proves convergence
    in distribution $\Pr(\mathcal{L}(\mathbf{X}^t) \in B) \to
    \Pr_{\mathbf{X}^\infty \sim \pi}(\mathcal{L}(\mathbf{X}^\infty) \in B)$ for every set
    $B \subseteq \mathbb{R}$.
  - `Papers.arxiv_2511_05691.ContractorNetwork.tendsto_integral_comp_globalLoss_chainLaw` proves
    $\mathbb{E}[f(\mathcal{L}(\mathbf{X}^t))] \to
    \mathbb{E}_{\mathbf{X}^\infty \sim \pi}[f(\mathcal{L}(\mathbf{X}^\infty))]$ for every observable
    $f : \mathbb{R} \to \mathbb{R}$ (and `tendsto_expectedLoss` specializes this to $f = \mathrm{id}$,
    which is the property used downstream in Corollary 2).

---

### 2. Large-$\epsilon$ Regime in the Logarithmic Mixing-Time Bound (`parts/stochastic_process.tex`, line 46, equation (11))

- **Source location**: Section 4.1, Theorem 2 (equation (11), `parts/stochastic_process.tex`, line 46,
  lines 43–47 and proof lines 120–133).
- **Source statement**: Equation (11) (`parts/stochastic_process.tex`, line 46) states that for an arbitrary contractor network on $n =
  |\mathcal{V}|$ nodes and all $\epsilon > 0$,
  $$t_{\mathrm{mix}}(\epsilon) \le 2 + \frac{2}{1 - \|(\mathbf{A}\mathbf{W})^2\|}\,\log\!\left(\frac{n}{\epsilon}\right).$$
- **Mathematical note**: In the derivation on lines 120–133, the ceiling step
  $\lceil x \rceil < x + 1$ requires $x = \frac{\log(n/\epsilon)}{-\log(\|(\mathbf{A}\mathbf{W})^2\|)}
  \ge 0$, i.e., $\epsilon \le n$ (which covers every nontrivial accuracy $\epsilon \in (0, 1]$ since
  $n \ge 1$). When $\epsilon > n$, $\log(n/\epsilon) < 0$; in particular, for $\epsilon = n e^2 > 0$,
  $\log(n/\epsilon) = -2$ and $0 < 1 - \|(\mathbf{A}\mathbf{W})^2\| \le 1$, so the right-hand side
  satisfies
  $$2 + \frac{2}{1 - \|(\mathbf{A}\mathbf{W})^2\|}\,\log\!\left(\frac{n}{n e^2}\right)
    = 2 - \frac{4}{1 - \|(\mathbf{A}\mathbf{W})^2\|} \le -2 < 0 = t_{\mathrm{mix}}(n e^2).$$
- **Compiling counterexamples** (`Papers/arxiv-2511.05691/Counterexamples.lean`):
  - `Papers.arxiv_2511_05691.ContractorNetwork.tmix_bound_rhs_neg_at_card_mul_exp_two` and
    `Papers.arxiv_2511_05691.ContractorNetwork.exists_tmix_bound_lt_mixingTime` prove that on
    every nonempty `ContractorNetwork`, setting $\epsilon = |\mathcal{V}| e^2 > 0$ yields
    $t_{\mathrm{mix}}(\epsilon) = 0$ while the unguarded right-hand side is at most $-2 < 0$.
  - `Papers.arxiv_2511_05691.errataWitnessNetwork_exists_tmix_bound_lt_mixingTime` instantiates
    this at $|\mathcal{V}| = 3$ on `errataWitnessNetwork`.
- **Amended statements** (`Papers/arxiv-2511.05691/StochasticMixing.lean`):
  - `Papers.arxiv_2511_05691.ContractorNetwork.mixingTime_le_of_le_card` proves the exact literal
    bound $t_{\mathrm{mix}}(\epsilon) \le 2 + \frac{2}{1 - \|(\mathbf{A}\mathbf{W})^2\|}
    \log(|\mathcal{V}|/\epsilon)$ for all $0 < \epsilon \le |\mathcal{V}|$ (including all
    $\epsilon \in (0, 1]$).
  - `Papers.arxiv_2511_05691.ContractorNetwork.mixingTime_le_max_log` proves the unrestricted
    bound $t_{\mathrm{mix}}(\epsilon) \le 2 + \frac{2}{1 - \|(\mathbf{A}\mathbf{W})^2\|}
    \max(0, \log(|\mathcal{V}|/\epsilon))$ for all $\epsilon > 0$.

## Source & Attribution

- **Title**: *Network and Risk Analysis of Surety Bonds*
- **Author(s)**: Tamara Broderick, Ali Jadbabaie, Vanessa Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair
- **Copyright**: Copyright © 2026 Tamara Broderick, Ali Jadbabaie, Vanessa Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05691 (`arXiv:2511.05691v2`); arXiv q-fin.RM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, lemma, proposition, theorem, corollary, worked example,
and analytical appendix derivation in the compiled `arXiv:2511.05691v2` source is formalized inside
`namespace Papers.arxiv_2511_05691` (exported via `Papers/arxiv-2511.05691.lean`) under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and
zero unproved conjecture or preprint hypotheses.

Section 5 (`parts/experiments.tex`) and Appendix D.1 (`parts/app_simulations.tex`, §D.1) describe
empirical summary histograms, differentially private replica generation, and Monte Carlo quantile
tables on anonymized proprietary surety data rather than mathematical theorems; the analytical
imputation and amplification-criterion derivations in Appendices D.2 and D.3 are
formalized in `TimeVaryingMixing.lean`, `Monotonicity.lean`, and `Examples.lean`. Two minor
statement discrepancies in Section 4 (distributional vs. almost-sure convergence of
$\mathcal{L}(\mathbf{X}^t)$, and the $\epsilon \le |\mathcal{V}|$ domain condition in equation (11))
are documented with compiling genuine-carrier counterexamples and adjusted formulations in
`## Formalization Notes` and `Counterexamples.lean`.

## Module Map

| Module | Lines | Mathematical Contents |
|:--- | ---: |:--- |
| `Papers/arxiv-2511.05691.lean` | 111 | Top-level umbrella re-exporting all paper modules |
| `Papers/arxiv-2511.05691/Defs.lean` | 654 | `ContractorNetwork`, role trichotomy (`IsPurePrincipal`, `IsIntermediary`, `IsPureObligee`, `IsPrincipal`), `exposureMatrix`, `propMatrix`, two-step $\ell_\infty$ operator-norm contraction (Lemma 2), and DAG path depth `maxPathLength` |
| `Papers/arxiv-2511.05691/ProcessDefs.lean` | 433 | Discrete-time Bernoulli failure dynamics (eq. (1)), global financial loss `globalLoss` (eq. (2)), `initDist`, `transitionMatrix`, `stateDist`, `meanFailProb`, `expectedLoss`, and path-space measure `chainLaw` |
| `Papers/arxiv-2511.05691/MeanField.lean` | 619 | Friedkin–Johnsen mean-field recurrence (Lemma 1), Neumann series (Section 3.1), unique fixed point `limitMeanProb` (Section 3.1), geometric and finite-time DAG convergence rates (Section 3.1), and risk-based centrality (Definition 1, Section 3.2) |
| `Papers/arxiv-2511.05691/Stationary.lean` | 538 | One-step reachability (Appendix C), `IsFeasibleState`, two-step positivity, unique stationary distribution `stationaryDist` (Lemma 3), distributional loss convergence, and `stationaryExpectedLoss` |
| `Papers/arxiv-2511.05691/StochasticMixing.lean` | 656 | Synchronous Uniform$[0,1]$ Bernoulli quantile coupling, one-step expected discrepancy contraction (Lemma 4), and Theorem 2 mixing bounds (Theorem 2, eq. (11)) |
| `Papers/arxiv-2511.05691/TimeVarying.lean` | 536 | `TimeVaryingContractorNetwork`, `trajLaw` (Appendix C.1), `HasInvariantPureObligees` (Appendix C.1), `HasUniformExposureBound` (Appendix C.1), and uniform two-step contraction (Appendix C.1) |
| `Papers/arxiv-2511.05691/TimeVaryingMixing.lean` | 535 | Time-varying total-variation and geometric mixing bounds (Appendix C.1), plus unobserved contract share and dummy risk imputation (Appendix D.2) |
| `Papers/arxiv-2511.05691/Monotonicity.lean` | 543 | Stationary marginal/loss bridges, nodewise amplification criterion (Appendix D.3), forward and reverse time monotonicity (Section 3.3, Appendix B.2), and quantitative gap bounds (Section 3.3, Appendix B.2) |
| `Papers/arxiv-2511.05691/ExposureSensitivity.lean` | 707 | Intermediary exposure perturbation `withIntermediaryExposure`, genuine Fréchet/scalar derivatives $\partial\mathbf{m}/\partial\alpha_i$ (Appendix B.2), global monotonicity on $(0,1)$, and combined forward/reverse monotonicity theorems (Theorem 1) |
| `Papers/arxiv-2511.05691/InLayers.lean` | 270 | Recursive topological in-neighbor layers `inLayerSet` / `inLayerFinset` (Definition 2, Figure 5), walk/path characterizations, strict size decrease on DAGs, and pure-principal confinement at depth $d$ |
| `Papers/arxiv-2511.05691/DagLayers.lean` | 677 | Conditional layer probabilities under `chainLaw`, Bernoulli layer kernels, Chapman–Kolmogorov telescopic unrolling, and exact finite-time DAG stationary formula (Theorem 3, Appendix C.2) |
| `Papers/arxiv-2511.05691/Examples.lean` | 695 | Five-organization `exampleNetwork` (Example 1, Figures 2–4 exact values and positive joint default correlation), plus cyclic, reverse-monotonicity sharpness, partial-amplification, and non-constant time-varying witnesses |
| `Papers/arxiv-2511.05691/Counterexamples.lean` | 474 | Compiling genuine-carrier counterexamples accompanying `## Formalization Notes` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_05691'
lake exe axioms --module 'Papers.arxiv_2511_05691'
```

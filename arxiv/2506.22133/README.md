# Formalization of *A few good choices* (`arXiv:2506.22133v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled source of Haoyu Song, Thành Nguyen, and Young-San Lin,
*A few good choices*, `arXiv:2506.22133v2`. All three headline theorems (`thm:undominate`,
`thm:generalized-cond`, `thm:k-alpha-lower`) and the 5-candidate Condorcet corollary hold as
stated; the notes below concern three intermediate definitions and claims, each accompanied by a
compiling Lean counterexample on genuine carriers and an adjusted formulation.

### 1. Threshold distribution definition (`condorcet.tex:62-69`, `arXiv:2506.22133v2`)

- **Compiled statement**: Definition 3.2 specifies that a continuous distribution $\mathcal{I}^{\beta,\varepsilon}$ supported on $[0, 1]$ with CDF $F(x) = \Pr[X \le x]$ satisfies:
  - Condition (2): "$F(1 - \beta) = 1 - \varepsilon$, i.e., $\Pr[X \ge 1 - \varepsilon] = \beta$."
  - Condition (3): "$\mathbb{E}[X] \le \beta$, that is, $\int_0^1 F(x)\,dx \le \beta$."
- **Note**:
  - In Condition (2), $\Pr[X \ge 1 - \varepsilon] = \beta$ is equivalent (for continuous $F$) to $F(1 - \varepsilon) = 1 - \beta$ rather than $F(1 - \beta) = 1 - \varepsilon$. The two stated equalities contradict monotonicity of $F$ whenever $\beta < 1 - \varepsilon$ (for instance $\beta = 1/3$, $\varepsilon = 1/10$ requires both $F(2/3) = 9/10$ and $F(9/10) = 2/3$).
  - In Condition (3), for any random variable $X$ supported on $[0, 1]$, $\mathbb{E}[X] = \int_0^1 (1 - F(x))\,dx = 1 - \int_0^1 F(x)\,dx$, rather than $\int_0^1 F(x)\,dx$. Requiring both $\mathbb{E}[X] \le \beta$ and $\int_0^1 F(x)\,dx \le \beta$ is impossible whenever $\beta < 1/2$ (for instance $\beta = 1/3$ yields $1 = \mathbb{E}[X] + \int_0^1 F(x)\,dx \le 2/3$).
- **Lean counterexamples**:
  - `Papers.arxiv_2506_22133.not_exists_literal_thresholdDist_cond2` (`Papers/arxiv-2506.22133/Errata.lean`)
  - `Papers.arxiv_2506_22133.not_exists_literal_thresholdDist_cond3` (`Papers/arxiv-2506.22133/Errata.lean`)
- **Formalization**: Formalize `IsThresholdDist` (`Papers/arxiv-2506.22133/CondorcetFive.lean`) using the intended properties actually invoked in `lemma:02` and `thm:undominate`: continuous CDF supported on $[0, 1]$, $F(1 - \varepsilon) = 1 - \beta$ (equivalently $\Pr[X \ge 1 - \varepsilon] = \beta$), and $\mathbb{E}[X] \le \beta$. An explicit two-piece uniform mixture `thresholdMeasure` is proved to satisfy `IsThresholdDist β ε` for all $\beta, \varepsilon \in (0, 1)$ (`isThresholdDist_thresholdMeasure`).

### 2. Strict vs. weak $t$-covering (`generalized.tex:211-224`, `def:t-cover` and `claim:deviating_people`, `arXiv:2506.22133v2`)

- **Compiled statement**: `def:t-cover` defines a voter $v \in V$ to be $t$-covered by $C \subseteq A$ if $C \succ_v^t a_v$, i.e., $|\{c \in C : c \succ_v a_v\}| \ge t$ (strict preference over the boundary candidate $a_v$). `claim:deviating_people` then asserts that for every $\gamma \ge 1$, integer $t \ge 2$, and $\gamma t$-SLEO with budget $B \ge \gamma t$ and income $\mathbf{U}[1 - \varepsilon, 1]$, there exists a committee $C$ of size at most $\lceil B \rceil$ containing $\{a : y_a = 1\}$ that fails to $t$-cover at most $\omega(\gamma, t)|V|$ voters.
- **Note**: Because $a_v$ itself is affordable for all realized incomes $b \in [1 - \varepsilon, 1]$, the support $\{a \in A : x_{v,a} > 0\}$ can include $a_v$ in addition to candidates strictly preferred to $a_v$. Consider the 1-voter, 3-candidate election with $c_2 \succ c_1 \succ c_0$, parameters $t = 2$, $\gamma = 1$, $B = 2$, $\varepsilon = 1/2$, income $\mathbf{U}[1/2, 1]$, prices $p_v = (0, 1/2, 3/4)$ (and $p_{v,\emptyset} = 0$), demands $x_v = (0, 1/2, 1/2)$, and allocation $y = (0, 1, 1)$. This triple is a valid $2$-SLEO with boundary candidate $a_v = c_1$. Strictly above $a_v = c_1$ there is only one candidate ($c_2$), so every committee $C \subseteq \{c_0, c_1, c_2\}$ fails to strictly $2$-cover the voter (uncovered count $1$), whereas $\omega(1, 2) \cdot |V| = 2/e < 1$.
- **Lean counterexample**:
  - `Papers.arxiv_2506_22133.counterexample_strict_tCover_deviating` (`Papers/arxiv-2506.22133/Errata.lean`)
- **Formalization**: Define `IsTCovered` (`Papers/arxiv-2506.22133/Defs.lean`) using weak preference $|\{c \in C : c \succeq_v a_v\}| \ge t$, directly paralleling Section 3's covering definition (`condorcet.tex:127`). Under this weak definition, `claim:deviating_people` (`exists_good_committee_of_sleo`) holds because $\{a \in A : x_{v,a} > 0\} \subseteq \{a \in A : a \succeq_v a_v\}$, and `claim:t-cover`(ii) (`sleo_tCovered_deviating_le`) continues to hold verbatim because any outside candidate $c \in A \setminus C$ is distinct from all $d \in C$, so $c \preceq_v a_v$ still implies $d \succ_v c$ for every $d \in C$ with $d \succeq_v a_v$.

### 3. Parameter restriction and iteration-count offset in Algorithm 1 (`generalized.tex:349-397`, `appendix.tex:373-380`, `alg:iterative` and `clm:algorithm-correctness`, `arXiv:2506.22133v2`)

- **Compiled statement**: `alg:iterative` and `clm:algorithm-correctness` assume $\gamma, \tau \ge 1$ with $\omega(\gamma, t)\tau < 1$, and state that the output committee $C$ has size at most
  $$\frac{\gamma \tau}{\tau - 1} \cdot \frac{1}{1 - \omega(\gamma, t)\tau} \cdot \frac{t}{\alpha} + \log_\tau\!\left(\frac{1}{1 - \omega(\gamma, t)\tau} \cdot \frac{1}{\alpha}\right).$$
- **Note**:
  - When $\tau = 1$, the budget sequence $B_i = B_0 / \tau^i = B_0 \ge \gamma t$ is constant, so the `while` condition $B_i \ge \gamma t$ never terminates, and the size bound divides by $\tau - 1 = 0$ and takes $\log_1$; strict inequality $\tau > 1$ is required.
  - For $\tau > 1$, the number of loop iterations $i \ge 0$ satisfying $B_0 / \tau^i \ge \gamma t$ is $\lfloor \log_\tau(B_0 / (\gamma t)) \rfloor + 1$ rather than at most $\log_\tau(B_0 / (\gamma t))$ (`appendix.tex:377`). When $\tau > 1 + \gamma t$, the omitted $+1$ is not offset by the finite geometric tail. Specifically, for $t = 2$, $\gamma = 20$, $\tau = 1000$, $\alpha = 1$, $\varepsilon = 1/2$ on a 1-voter, 45-candidate election, we have $\omega(20, 2) \cdot 1000 < 1$, $B_0 \in (40, 41)$, a single iteration with $\lceil B_0 \rceil = 41$, and the stated upper bound evaluates to less than $41$, yet there is a valid execution of Algorithm 1 outputting a committee of size $41$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_22133.stepBudget_tau_eq_one_nonterminating` (`Papers/arxiv-2506.22133/Errata.lean`)
  - `Papers.arxiv_2506_22133.counterexample_algorithm_size_bound` (`Papers/arxiv-2506.22133/Errata.lean`)
- **Formalization**: Retaining the finite geometric-series remainder $B_0 \sum_{i=0}^{i^*} \tau^{-i} = B_0 \frac{\tau}{\tau - 1} - \frac{B_{i^*}}{\tau - 1} \le B_0 \frac{\tau}{\tau - 1} - \frac{\gamma t}{\tau - 1}$ proves the sharp bound
  $$|C| \le \frac{\gamma \tau}{\tau - 1} \cdot \frac{1}{1 - \omega(\gamma, t)\tau} \cdot \frac{t}{\alpha} + \log_\tau\!\left(\frac{1}{1 - \omega(\gamma, t)\tau} \cdot \frac{1}{\alpha}\right) + \left(1 - \frac{\gamma t}{\tau - 1}\right)$$
  for all $\gamma \ge 1$ and $\tau > 1$ with $\omega(\gamma, t)\tau < 1$ (`algorithm_correctness_general` in `Papers/arxiv-2506.22133/ScaledLindahlRounding.lean`). Whenever $1 < \tau \le 1 + \gamma t$ (which holds at all parameter values used to prove `thm:generalized-cond`), $1 - \frac{\gamma t}{\tau - 1} \le 0$ and the paper's exact stated bound holds verbatim (`algorithm_correctness`).

### Proof-Step Notes (Statements True As Written)

Two additional proof arguments in the appendix contain local gaps whose target statements remain true as stated and are proved directly in the formalization without modifying the statements:

- In `appendix.tex:278-284` (proof of `cl:pig`), the final inequality $k(t + 1) \ge t + 1 + kt$ produces a contradiction only when $k = t$ (and fails to contradict for $k \ge t + 1$). Claim `cl:pig` itself holds for all $k \in \mathbb{N}$ and $t \ge 1$, proved in `exists_small_window_of_sum_eq` (`Papers/arxiv-2506.22133/LowerBound.lean`) via a prefix-sum drift argument.
- In `appendix.tex:405-410` (proof that $\delta(t) \to 1$ in `thm:generalized-cond`), the threshold $T$ constructed for $s_2(\alpha, t)$ depends on $\alpha$ and diverges as $\alpha \to 0^+$, so $s_2$ alone does not establish uniform convergence over $\alpha \in (0, 1]$. Uniform convergence $\delta(t) \to 1$ nevertheless holds and is proved in `tendsto_delta_one` (`Papers/arxiv-2506.22133/DeltaBounds.lean`) via $s_1(\alpha, t)$, whose logarithmic term satisfies $\alpha \log_\tau(1 / \alpha) \le (e \ln \tau)^{-1}$ uniformly for $\alpha \in (0, 1]$.

## Source & Attribution

- **Title**: *A few good choices*
- **Author(s)**: Haoyu Song, Thành Nguyen, Young-San Lin
- **Copyright**: Copyright © 2025 Haoyu Song, Thành Nguyen, Young-San Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22133 (`arXiv:2506.22133v2`); arXiv cs.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every compiled definition, claim, lemma, proposition, algorithm,
theorem, and corollary of `arXiv:2506.22133v2`, proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or `sorry`s.

- **Section 2 & Appendix A–B.2 (LEO and $s$-SLEO existence)**: Formalizes individual ordinal
  preferences on `A` and `WithBot A` ($A \cup \{\emptyset\}$), random demand under continuous
  income distributions on $[0, 1]$, producer revenue maximization, Berge's maximum theorem
  regularity, and existence of Lindahl equilibria with ordinal preferences (`thm:existence`) and
  scaled Lindahl equilibria (`thm:sSLEO`) via Kakutani's fixed-point theorem.
- **Section 3 (Five-candidate Condorcet winning sets)**: Constructs the continuous threshold
  income distribution, proves the lottery coincidence claim (`cl:lottery`), the boundary-price
  lower bound (`cl:high-price`), the deviation bound (`lemma:02`), the general
  $(\beta + (1 - \beta)^k)$-undominated committee existence theorem (`thm:undominate`), and its
  corollary that every finite election admits a 5-candidate Condorcet winning set.
- **Section 4 & Appendix B.3–B.4 (Generalized $(t, \alpha)$-undominated sets)**: Formalizes
  $t$-preferences, $(t, \alpha)$-undominated sets, Gandhi–Khuller–Parthasarathy–Srinivasan
  dependent rounding with negative correlation and Panconesi–Srinivasan multiplicative Chernoff
  bounds (in `PaperLib.Probability.Concentration.DependentRounding`), randomized
  $(B, s, \varepsilon)$-Lindahl committees (`def:rand-com`), the Chernoff probability bound
  (`claim:rounding-probability`), single-round rounding (`claim:deviating_people`,
  `claim:t-cover`, `thm:repeated-sampling`), the iterative rounding algorithm (`alg:iterative`,
  `lemma:geometric`, `clm:algorithm-correctness`), the analytic bounds $1 < \delta(t) \le 4.75$
  and $\delta(t) \to 1$ as $t \to \infty$, and the headline upper bound (`thm:generalized-cond`).
- **Appendix B.1 (Asymptotically tight lower bound)**: Formalizes the cyclic product election on
  $\mathbb{Z}/(k + 1)\mathbb{Z} \times \mathbb{Z}/\ell\mathbb{Z}$, the circular-window lemma
  (`cl:pig`), and the lower bound (`thm:k-alpha-lower`) showing no $(t, \alpha)$-undominated
  committee of size $k$ exists whenever $\alpha < (t + 1) / (k + 1)$.

Three minor statement discrepancies in intermediate definitions/claims of `arXiv:2506.22133v2`
(none affecting the validity of the three main theorems or the 5-candidate Condorcet corollary)
are documented with compiling Lean counterexamples and adjusted formulations in
`## Formalization Notes` and `Papers/arxiv-2506.22133/Errata.lean`.

## Section-to-Module Map

| Source section / item | Lean module | Key declarations (`Papers.arxiv_2506_22133`) |
|:--- |:--- |:--- |
| §2–4 core definitions (`def:LEO`, `def:sSLEO`, `def:boundary`, `def:t-cover`, $\omega$) | `Papers/arxiv-2506.22133/Defs.lean` | `IsAlphaUndominated`, `IsCondorcetWinningSet`, `IsTAlphaUndominated`, `voterDemand`, `IsLEO`, `IsScaledLEO`, `boundaryCandidate`, `IsCovered`, `IsTCovered`, `omega` |
| §2 (`thm:existence`), §4 (`thm:sSLEO`), App. A & B.2 | `Papers/arxiv-2506.22133/LindahlExistence.lean` | `randomDemandProb_eq_cdf`, `expected_spending_le_integral`, `upperHemicontinuous_producerOptimal`, `exists_leo`, `exists_scaled_leo` |
| §3 (`cl:lottery`, `cl:high-price`, `lemma:02`, `thm:undominate`, Cor. 3.1) | `Papers/arxiv-2506.22133/CondorcetFive.lean` | `IsThresholdDist`, `thresholdMeasure`, `leo_lottery_eq`, `high_price_of_gt_boundary`, `card_prefersAll_le`, `exists_alpha_undominated`, `exists_five_condorcet_winning_set` |
| §4 (`proposition:dep` — cited GKPS dependent rounding & Chernoff) | `PaperLib/Probability/Concentration/DependentRounding.lean` | `ProbabilityTheory.IsDependentRounding`, `ProbabilityTheory.exists_dependentRounding`, `ProbabilityTheory.IsDependentRounding.prob_ncard_inter_le_chernoff` |
| §4 (`def:rand-com`, `claim:rounding-probability`, `claim:deviating_people`, `claim:t-cover`, `thm:repeated-sampling`, `alg:iterative`, `lemma:geometric`, `clm:algorithm-correctness`), App. B.3 | `Papers/arxiv-2506.22133/ScaledLindahlRounding.lean` | `IsRandomizedLindahlCommittee`, `rounding_probability_bound`, `exists_good_committee_of_sleo`, `sleo_aggregate_price_le`, `sleo_tCovered_deviating_le`, `exists_tAlpha_undominated_of_repeated_sampling`, `IterativeRoundingTrace`, `iterative_geometric_bound`, `algorithm_correctness_general`, `algorithm_correctness` |
| §4 (`eq:delta`), App. B.4 (analytic bounds on $\omega$, $s_1$, $s_2$, $\delta$) | `Papers/arxiv-2506.22133/DeltaBounds.lean` | `f1Bound`, `s1`, `s2`, `delta`, `one_lt_delta`, `delta_le_475`, `tendsto_delta_one` |
| §1 & §4 (`thm:generalized-cond`) | `Papers/arxiv-2506.22133/GeneralizedUpperBound.lean` | `exists_tAlpha_undominated_generalized`, `exists_tAlpha_undominated_generalized_card_eq`, `theorem_generalized_condorcet` |
| §1 & App. B.1 (`cl:pig`, `thm:k-alpha-lower`) | `Papers/arxiv-2506.22133/LowerBound.lean` | `exists_small_window_of_sum_eq`, `lowerBoundPref`, `exists_candidate_many_tPrefers`, `exists_election_no_tAlpha_undominated` |
| Formalization notes, counterexamples & non-vacuity witness | `Papers/arxiv-2506.22133/Errata.lean` | `not_exists_literal_thresholdDist_cond2`, `not_exists_literal_thresholdDist_cond3`, `counterexample_strict_tCover_deviating`, `stepBudget_tau_eq_one_nonterminating`, `counterexample_algorithm_size_bound`, `nonvacuity_condorcet_cycle` |
| Umbrella export | `Papers/arxiv-2506.22133.lean` | Re-exports all modules above |

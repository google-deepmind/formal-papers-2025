# First to reach $n$ game (`arXiv:2506.08782v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stanislav Volkov and Magnus Wiktorsson, *First to reach $n$ game* (`arXiv:2506.08782v4`).

## Source & Attribution

- **Title**: *First to reach $n$ game*
- **Author(s)**: Stanislav Volkov, Magnus Wiktorsson
- **Copyright**: Copyright © 2026 Stanislav Volkov, Magnus Wiktorsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08782 (`arXiv:2506.08782v4`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The paper studies a two-player sequential match consisting of rounds won by Player 1 with probability $p_i \in (0, 1)$ and Player 2 with probability $q_i = 1 - p_i$, terminating at the stopping round $\tau \le 2n - 1$ when one player first accumulates $n$ round wins. If $W_{n,p} \in \{0, 1, \dots, n - 1\}$ denotes the losing player's number of wins, Player 1's signed net profit is
$$Z_{n,p} = (n - W_{n,p})\mathbf{1}_{\{\text{Player 1 won}\}} + (W_{n,p} - n)\mathbf{1}_{\{\text{Player 2 won}\}}.$$

All definitions, theorems, lemmas, corollaries, and remarks in `arXiv:2506.08782v4` (`SPL_paper_AI_corrected.tex`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Constant model (Section 2 & Section 5)**:
   - Martingale upper and lower bounds for $\mathbb{E}[\tau]$ and $\mathbb{E}|Z_{n,p}|$ via Optional Stopping.
   - Exact expectation formula $\mathbb{E}[Z_{n,p}] = n\mu \sum_{j=0}^{n-1} C_j (pq)^j$ (`Theorem \ref{T1}`), alternating binomial summation identities (`Lemma \ref{lemmain}`), Catalan generating function identity, and iterated limit $\lim_{n\to\infty}\lim_{p\downarrow 1/2} E_{n,p}/(n\mu) = 2$.
   - Gamma race tail bound and two-sided Chernoff inequality for symmetric negative binomial random variables (`Lemma \ref{lemMarkov}`), negative binomial approximation $|\mathbb{P}(W_{n,p} = k) - \binom{n+k-1}{n-1} q^k p^n| \le (4pq)^n$ (`Theorem \ref{T2}`(a)), asymptotic normality $(p Z_{n,p} - \mu n)/\sqrt{nq} \xrightarrow{d} \mathcal{N}(0, 1)$ for $p \in [1/2, 1)$ (`Theorem \ref{T2}`(b)), convergence in probability $Z_{n,p}/n \to (2p - 1)/\max(p, q)$ (`Remark \ref{rem3}`), and fair-game expected winning profit $\mathbb{E}|Z_{n,1/2}| = \frac{n}{2^{2n-1}}\binom{2n}{n} = 2\sqrt{n/\pi} + O(n^{-1/2})$ (`Remark \ref{rem5}`).
2. **Pólya's model (Section 3)**:
   - Realization via `ProbabilityTheory.polyaUrnMeasure` and de Finetti's Beta–Bernoulli mixture $\xi \sim \mathrm{Beta}(N_1, N_2)$, sequential urn transition probabilities, convergence in distribution of $\tilde Z_n / n$ to the limiting law `polyaLimitMeasure` with density $f_\zeta$, asymptotic win probability $\lim_{n\to\infty} \mathbb{P}(\text{Player 1 wins overall}) = \lim_{n\to\infty} \mathbb{P}(\tilde Z_n > 0) = \frac{\Gamma(N_1 + N_2)}{\Gamma(N_1)\Gamma(N_2)} \int_0^1 \frac{(1 - x)^{N_2 - 1}}{(2 - x)^{N_1 + N_2}}\,dx$ (`Theorem \ref{thPolya}`), convergence of normalized expected winning profit $\mathbb{E}|\tilde Z_n| / n \to \int_{-1}^1 |x| f_\zeta(x)\,dx$, symmetric fixed-$r$ ($N_1 = N_2 = r \ge 2$) identity $\frac{2}{r-1}\left(\frac{(2r-1)!}{(r-1)!^2 2^{2r-1}} - \frac{1}{2}\right) = \frac{2}{\sqrt{\pi r}} + O(r^{-1})$ and asymptotic expected profit $\frac{2n}{\sqrt{\pi r}} + O(n/r)$ as $n \to \infty$, and Section 2 convergence of $\mathrm{Polya}(\lfloor pt \rfloor, \lfloor (1-p)t \rfloor)$ to $\mathrm{Bernoulli}(p)$.
3. **Anti-OK Corral model (Section 4)**:
   - Without-replacement urn model starting with $n$ balls of each type, Markov bridge transition probabilities, exact combinatorial PMF $\frac{n(2n - 1 - k)! n!}{(2n)!(n - k)!}$, $k = 1$ special case, and asymptotic $2^{-(k+1)}$ / equal mixture of two $\mathrm{Geometric}(1/2)$ distributions supported on positive integers (`Theorem \ref{thAntiOK}`).

## Module Map

### Paper Modules (`Papers/arxiv_2506_08782/`)

- [`Papers/arxiv_2506_08782.lean`](Papers/arxiv_2506_08782/) — Umbrella module re-exporting all eight formalization modules.
- [`Papers/arxiv_2506_08782/Defs.lean`](Papers/arxiv_2506_08782/Defs.lean) — Sample space `GamePath n`, Bernoulli product round measures, stopping round $\tau$, $W_{n,p}$, $Z_{n,p}$, and exact finite-path PMFs (Section 1).
- [`Papers/arxiv_2506_08782/ConstantMartingale.lean`](Papers/arxiv_2506_08782/ConstantMartingale.lean) — Round filtration, linear and quadratic martingales, and Optional Stopping bounds `\label{eqmart}` and `\label{Mart2}` (Section 2.1).
- [`Papers/arxiv_2506_08782/ConstantExact.lean`](Papers/arxiv_2506_08782/ConstantExact.lean) — Alternating binomial identities (`Lemma \ref{lemmain}`), exact Catalan expectation (`Theorem \ref{T1}`), generating function remark, and iterated limit corollary (Sections 2.2 & 5).
- [`Papers/arxiv_2506_08782/ConstantTailBounds.lean`](Papers/arxiv_2506_08782/ConstantTailBounds.lean) — Gamma race and negative binomial Chernoff bounds (`Lemma \ref{lemMarkov}`) and negative binomial PMF approximation (`Theorem \ref{T2}`(a)) (Sections 2.2 & 5).
- [`Papers/arxiv_2506_08782/ConstantAsymptotics.lean`](Papers/arxiv_2506_08782/ConstantAsymptotics.lean) — Central limit theorem (`Theorem \ref{T2}`(b)), convergence in probability (`Remark \ref{rem3}`), and fair-game expected profit asymptotics (`Remark \ref{rem5}`) (Sections 2.2 & 5).
- [`Papers/arxiv_2506_08782/PolyaModel.lean`](Papers/arxiv_2506_08782/PolyaModel.lean) — Pólya urn model (`ProbabilityTheory.polyaUrnMeasure` & Beta–Bernoulli mixture), asymptotic Player 1 win probability (`Theorem \ref{thPolya}`), and large-urn limit (Sections 2 & 3).
- [`Papers/arxiv_2506_08782/PolyaAsymptotics.lean`](Papers/arxiv_2506_08782/PolyaAsymptotics.lean) — Limiting score density $f_\zeta$, `polyaLimitMeasure`, convergence in distribution of $\tilde Z_n / n$ to `polyaLimitMeasure`, normalized expected profit convergence, and symmetric fixed-$r$ ($N_1 = N_2 = r \ge 2$) expected profit remark (Section 3).
- [`Papers/arxiv_2506_08782/AntiOKCorral.lean`](Papers/arxiv_2506_08782/AntiOKCorral.lean) — Anti-OK Corral without-replacement urn model, Markov bridge transitions, exact combinatorial PMF, and geometric limit (`Theorem \ref{thAntiOK}`) (Section 4).

### Reusable Probability & Combinatorics Modules (`PaperLib/`)

- `PaperLib/Probability/Percolation/BernoulliProduct.lean` — Finite and countable product Bernoulli measures `bernoulliProdMeasure`, `bernoulliHomMeasure`, and coordinate symmetry `flipConfig`.
- `PaperLib/Probability/DeFinetti/BinaryPolya.lean` — Canonical `ProbabilityTheory.polyaUrnMeasure`, Euler Beta cylinder formulas, and de Finetti Beta–Bernoulli representation.
- `PaperLib/Combinatorics/Enumerative/CentralBinomialAsymptotics.lean` — Asymptotic expansions and $O(n^{-9/2})$ error bounds for $\binom{2n}{n} / 4^n$.

## Key Statement Correspondence

| Source Reference | Lean Declaration | Module |
| :--- | :--- | :--- |
| Section 1 (`Z_{n,p}`, `W_{n,p}`, PMF) | `constRoundMeasure_real_opponentWins`, `expected_netProfit_eq_sum` | `Defs.lean` |
| Section 2, $N_1 = \lfloor pt\rfloor, N_2 = \lfloor qt\rfloor$ limit | `tendsto_polyaUrnMeasure_floor_real_singleton`, `tendsto_polyaUrnMeasure_floor_real_apply` | `PolyaModel.lean` |
| Section 2.1, eq. `\label{eqmart}` | `abs_winDiff_eq_two_mul_sub_iff`, `expected_stoppingRound_le_of_martingale`, `abs_expected_netProfit_le_div_max` | `ConstantMartingale.lean` |
| Section 2.1, eq. `\label{Mart2}` | `expected_stoppingRound_ge_of_fair`, `expected_abs_netProfit_le_of_fair` | `ConstantMartingale.lean` |
| Section 2.2, Theorem `\ref{T1}` | `expected_netProfit_eq_catalan_sum`, `catalanNum_eq_factorial_div` | `ConstantExact.lean` |
| Section 2.2, Catalan GF Remark | `hasSum_catalanNum_mul_pow_of_mem_Ioo`, `hasSum_catalanNum_mul_pow_of_mem_Ioc`, `catalanNum_small_values` | `ConstantExact.lean` |
| Section 2.2, Corollary | `tendsto_expected_netProfit_div_nhdsGT_half`, `tendsto_sum_catalanNum_mul_quarter_pow_atTop`, `tendsto_limUnder_expected_netProfit_div_atTop` | `ConstantExact.lean` |
| Section 5, Lemma `\ref{lemmain}` | `alternating_sum_choose_mul_choose`, `alternating_sum_choose_mul_sub_eq_catalan` | `ConstantExact.lean` |
| Section 5, Lemma `\ref{lemMarkov}` | `gammaMeasure_prod_sub_ge_zero_le`, `negativeBinomialMeasure_half_nat_abs_sub_ge_le` | `ConstantTailBounds.lean` |
| Section 2.2, Theorem `\ref{T2}`(a) | `constRoundMeasure_real_opponentWins_sub_le` | `ConstantTailBounds.lean` |
| Section 2.2, Theorem `\ref{T2}`(b) | `tendstoInDistribution_netProfit_std` | `ConstantAsymptotics.lean` |
| Section 2.2, Remark `\ref{rem3}` | `tendsto_constRoundMeasure_netProfit_div_n`, `tendsto_constRoundMeasure_netProfit_div_n_mem_Ioo` | `ConstantAsymptotics.lean` |
| Section 2.2, Remark `\ref{rem5}` | `expected_abs_netProfit_half_eq`, `tendsto_expected_abs_netProfit_half_div_sqrt`, `isEquivalent_expected_abs_netProfit_half`, `isBigO_expected_abs_netProfit_half_sub` | `ConstantAsymptotics.lean` |
| Section 3, Theorem `\ref{thPolya}` | `tendsto_polyaUrnMeasure_real_player1Wins`, `tendsto_polyaUrnMeasure_real_player1Wins_nat`, `player1Wins_iff_netProfit_pos`, `tendsto_polyaUrnMeasure_real_netProfit_pos` | `PolyaModel.lean` |
| Section 3, Limiting Law $f_\zeta$ | `polyaLimitDensity`, `polyaLimitMeasure`, `polyaLimitMeasure_real_Ioo_zero_one`, `tendstoInDistribution_polyaUrnMeasure_netProfit_div_n`, `tendsto_polyaUrnMeasure_expected_abs_netProfit_div_n` | `PolyaAsymptotics.lean` |
| Section 3, Symmetric Pólya Remark | `integral_abs_mul_polyaLimitDensity_symm`, `factorial_ratio_mul_integral_eq`, `isBigO_polya_symm_expected_win_sub`, `tendsto_integral_abs_mul_polyaLimitDensity_symm_mul_sqrt`, `tendsto_polyaUrnMeasure_symm_expected_abs_netProfit_div_n`, `isBigO_limUnder_polyaUrnMeasure_symm_expected_abs_sub`, `exists_bound_polyaUrnMeasure_symm_expected_abs_netProfit` | `PolyaAsymptotics.lean` |
| Section 4, eq. `\label{Eq:urn}` | `antiOKCorralMeasure_real_player1Wins_and_opponentWins`, `antiOKCorralMeasure_real_player2Wins_and_opponentWins` | `AntiOKCorral.lean` |
| Section 4, Theorem `\ref{thAntiOK}` | `tendsto_antiOKCorralMeasure_real_player1Wins`, `tendsto_antiOKCorralMeasure_real_player2Wins`, `tendsto_antiOKCorralMeasure_real_netProfit` | `AntiOKCorral.lean` |

## Formalization Notes

None.

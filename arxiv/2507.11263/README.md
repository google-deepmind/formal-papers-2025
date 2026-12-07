# Strategic Customer Behavior in an M/M/1 Feedback Queue with General Payoffs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, lemmas, theorems, corollaries, and paradoxes in:

> Peter Taylor and Jiesen Wang, *Strategic Customer Behavior in an M/M/1 Feedback Queue with General Payoffs*, `arXiv:2507.11263` (2025).

## Formalization Notes

The items below record minor typographical or boundary-case discrepancies identified in the compiled LaTeX source (`Disc_R.tex`, `arXiv:2507.11263`), together with the corresponding verified Lean 4 statements.

1. **Appendix A (line 986): Zero off-diagonal QBD block at integer thresholds.**
   - *Source statement*: Appendix A (line 986) writes $A_1^{(\lfloor x \rfloor)} = \bm{0}_{\lfloor x \rfloor \times (\lfloor x \rfloor + 1)}$ alongside the $\lambda p / (\lambda + \mu + \alpha)$ block expression for the level-$\lfloor x \rfloor$ upward QBD block of $P^{(x)}(\alpha)$.
   - *Discrepancy*: By definition of $p_i(x)$ (Section 2), $p_{\lfloor x \rfloor + 1}(x) = x - \lfloor x \rfloor$. Thus $A_1^{(\lfloor x \rfloor)} = \bm{0}_{\lfloor x \rfloor \times (\lfloor x \rfloor + 1)}$ holds specifically when $x = m \in \mathbb{N}$ (where $p_{m+1}(m) = 0$), whereas for non-integer $x$ the block has diagonal entries $\lambda (x - \lfloor x \rfloor) / (\lambda + \mu + \alpha)$.
   - *Lean formalization*: `feedbackJoinProb_natCast_eq` and `qbdBlockAOne` in `Papers.arxiv_2507_11263.Defs` handle both non-integer $x$ and $p_{m+1}(m) = 0$ at integer thresholds directly.

2. **Section 3 (line 241) and Section 4 (line 453): Irreducibility and strict positivity at integer thresholds.**
   - *Source statement*: Section 3 (line 241) and Section 4 (line 453) state that the transient substochastic matrices $P^{(x)}(\alpha)$ and $\widehat{P}^{(x)}(\alpha)$ are irreducible on the full triangular state space $\mathcal{S}_{\lfloor x \rfloor + 1}$ and that $(I - \widehat{P}^{(x)}(\alpha))^{-1}$ has strictly positive entries for every $x \ge 0$.
   - *Discrepancy*: For any integer threshold $x = m \ge 1$, $p_{m+1}(m) = 0$ isolates the level-$(m + 1)$ boundary states $\{(i, m + 1) : 1 \le i \le m + 1\}$ from upward transitions out of levels $\le m$. Consequently, $P^{(m)}(\alpha)$ is reducible on $\mathcal{S}_{m+1}$, and $(I - \widehat{P}^{(m)}(\alpha))^{-1}_{(1,1),(m+1,m+1)} = 0$. The Perron–Frobenius spectral radius bound $\rho < 1$ and nonsingularity of $I - P$ hold unconditionally for all $x \ge 0$, while irreducibility on $\mathcal{S}_{\lfloor x \rfloor + 1}$ holds precisely when $x \notin \mathbb{N}$.
   - *Lean formalization*: `perronRoot_feedbackTransProbN_lt_one`, `perronRoot_feedbackTransProbR_lt_one`, `isIrreducible_feedbackTransProbN_of_not_int`, `not_isIrreducible_feedbackTransProbN_of_natCast`, and `inv_one_sub_feedbackTransProbR_eq_zero_of_natCast` in `Papers.arxiv_2507_11263.Resolvent`.

3. **Section 3 (Eq. (3.2), lines 216, 218) and Appendix C (lines 1035–1037): Arrival indicator subscript.**
   - *Source statement*: In the recursion for $W_{i,j}^{(x)}$ (Eq. (3.2), lines 216 and 218) and the corresponding first-step identity in Appendix C (lines 1035–1037), the arrival acceptance indicators are written $\mathbbm{1}_{\{i+1 \le \lfloor x \rfloor\}}$ and $\mathbbm{1}_{\{i = \lfloor x \rfloor\}}$, indexing the tagged customer's position $i$ rather than the total number of customers $j$.
   - *Discrepancy*: An arriving customer observes the total system size $j$ (not the tagged customer's queue position $i$), joining with probability $p_{j+1}(x)$, so the indicators depend on $j$ ($\mathbbm{1}_{\{j+1 \le \lfloor x \rfloor\}}$ and $\mathbbm{1}_{\{j = \lfloor x \rfloor\}}$), matching the transition matrix $P^{(x)}(\alpha)$ in Eq. (3.1) and Appendix A.
   - *Lean formalization*: `feedbackGammaNWith_firstStep` and `feedbackGammaRWith_firstStep` in `Papers.arxiv_2507_11263.Gamma`.

4. **Section 4 Corollary (line 518): Strict vs. weak inequality at an integer equilibrium.**
   - *Source statement*: The proof of the Section 4 Corollary (line 518) concludes $m < \widehat{x}_e < m + 1$ in the second case where $z_{m+1,m+1}^{(m)}(\alpha) < 0 \le \widehat{z}_{m+1,m+1}^{(m+1, m)}(\alpha)$.
   - *Discrepancy*: When $\widehat{z}_{m+1,m+1}^{(m+1, m)}(\alpha) = 0$ and $\widehat{z}_{m,m}^{(m)}(\alpha) > 0$, the integer threshold $\widehat{x}_e = m$ is itself an equilibrium in the reneging model, giving $m \le \widehat{x}_e < m + 1$.
   - *Lean formalization*: `feedbackNashEq_le_reneging` establishes $x_e \le \widehat{x}_e$ in full generality, and `exists_feedbackNashEq_reneging_eq_int` (both in `Papers.arxiv_2507_11263.Equilibria`) constructs an explicit witness ($\lambda = 1, \mu = 1, q = 1/2, \alpha = 1/2, v = 1/3, m = 1$) satisfying all standing assumptions where $z_{2,2}^{(1)}(\alpha) = -1/48 < 0 = \widehat{z}_{2,2}^{(2,1)}(\alpha)$ and $x_e = \widehat{x}_e = 1$.

5. **Section 6 (line 660): Notation $P_m^{(m)}(\Xi)$ for $\phi_m^{(m)}(\Xi)$.**
   - *Source statement*: In the equilibrium condition on line 660 of Section 6, the probability of completing service within deadline $\Xi$ from state $(m, m)$ is written $P_m^{(m)}(\Xi)$.
   - *Discrepancy*: Throughout Section 6 (lines 644–665), this deadline completion probability is denoted $\phi_i^{(x)}(\Xi) := \mathbb{P}(W_{i,i}^{(x)} \le \Xi)$.
   - *Lean formalization*: `isFeedbackDeadlineNashEqN_iff` in `Papers.arxiv_2507_11263.DeadlineEquilibrium` uses `feedbackDeadlineProb` ($\phi_i^{(x)}(\Xi)$) consistently.

## Source & Attribution

- **Title**: *Strategic Customer Behavior in an M/M/1 Feedback Queue with General Payoffs*
- **Author(s)**: Peter Taylor, Jiesen Wang
- **Copyright**: Copyright © 2025 Peter Taylor, Jiesen Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11263 (`arXiv:2507.11263v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included**: All analytical definitions, structural matrix decompositions, lemmas, theorems, corollaries, and strategic paradoxes across Sections 2–6 and Appendices A, C, and D of `arXiv:2507.11263`.
- **Excluded**: Numerical root-finding/quadrature illustrations and plots (Examples 1–2, Figures 2–8, and the numerical Laplace-inversion algorithm in Appendix B).

## Module Overview

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2507_11263.Defs` | Sec 2–4, App A & D | Joining probability $p_i(x)$ (`feedbackJoinProb`), triangular state spaces (`FeedbackTransient`, `FeedbackState`), transition matrices $P^{(x)}(\alpha)$ and $\widehat{P}^{(x)}(\alpha)$, QBD blocks, and continuous-time generators $Q^{(x)}$ and $\widehat{Q}^{(x)}$. |
| `Papers.arxiv_2507_11263.Resolvent` | Sec 3–4 | Perron–Frobenius spectral radius bounds ($\rho(P) < 1$), invertibility of $I - P$, irreducibility for $x \notin \mathbb{N}$, and integer-threshold reducibility. |
| `Papers.arxiv_2507_11263.Gamma` | Sec 3–4, App C | Expected discounted service rewards $\Gamma^{(x)}(\alpha)$ and $\widehat{\Gamma}^{(x)}(\alpha)$, Poisson uniformization series, first-step equations, and interval continuity on $[m, m + 1]$. |
| `Papers.arxiv_2507_11263.VisitCounts` | Sec 3 | Componentwise/gap preorder (`FeedbackPreorder`), tail visit probabilities, and discrete visit-count distributions up to absorption. |
| `Papers.arxiv_2507_11263.StochasticDominance` | Sec 3–4 | First-order stochastic dominance of visit counts (Lemmas 1 and 2) and antitonicity of discounted rewards (Corollaries 1 and 2). |
| `Papers.arxiv_2507_11263.StrictMonotonicity` | Sec 3–4 | Strict monotonicity of $z_{i,i}^{(x)}(\alpha)$ and $\widehat{z}_{i,i}^{(x)}(\alpha)$ on $[m, m + 1]$, comparison under reneging (Lemma 3), and integer-threshold coincidence. |
| `Papers.arxiv_2507_11263.Equilibria` | Sec 3–4 | Symmetric Nash equilibrium characterizations and existence without reneging (Theorem 1) and with reneging (Theorem 2), threshold comparison $x_e \le \widehat{x}_e$ (Section 4 Corollary), and an integer-boundary counterexample. |
| `Papers.arxiv_2507_11263.Paradoxes` | Sec 2 & 5 | Stationary distributions of the M/M/1 feedback queue, stationary net payoffs, discount/outside-option paradoxes (Paradox 1), and the reneging paradox (Theorem 3 / Paradox 2). |
| `Papers.arxiv_2507_11263.SojournDistribution` | Sec 6 | Transient subgenerator semigroup, sojourn time CDF $F_{i,j}^{(x)}(w)$ and PDF $f_{i,j}^{(x)}(t)$, and real and complex Laplace–Stieltjes transforms. |
| `Papers.arxiv_2507_11263.DeadlineEquilibrium` | Sec 6 | Deadline completion probabilities $\phi_{i,j}^{(x)}(\Xi)$, interval continuity and strict decrease on $[m, m + 1]$, and deadline Nash equilibrium characterization and existence. |

# Regularized Multiobjective Optimization with Directionally Lipschitzian Data (`arXiv:2511.16336v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. C. Bento, J. X. Cruz Neto, J. O. Lopes, B. S. Mordukhovich, and
P. R. Silva Filho, *Regularized Multiobjective Optimization with Directionally Lipschitzian Data*
(`arXiv:2511.16336v1`).

## Scope

- Every compiled definition, example, proposition, and theorem in
  `MainRevised.tex` (`arXiv:2511.16336v1`) is formalized in
  `Papers/arxiv_2511_16336/`, building on the general variational-analysis and multiobjective
  optimization libraries in `PaperLib.Optimization.VariationalAnalysis.*` and
  `PaperLib.Optimization.Multiobjective.Basic`.
- Four mathematical discrepancies in `arXiv:2511.16336v1`—in Example `\ref{ex(H)}`, Proposition
  `\ref{max}`(ii), Theorem `\ref{minindirectionally}`, and Theorem `\ref{teoCO}` (`\eqref{lagr}`)—are
  recorded under `## Formalization Notes` below, accompanied by compiling standard-Lean-axioms
  counterexamples and repaired theorems.

## Module Map

- [`Papers/arxiv_2511_16336.lean`](Papers/arxiv_2511_16336/): Root export module importing all
  paper modules.
- [`Papers/arxiv_2511_16336/Defs.lean`](Papers/arxiv_2511_16336/Defs.lean): Attentive sequence convergence
  (`TendstoAttentively`), Painlevé–Kuratowski sequential outer limits (`pkOuterLimit`),
  componentwise directional Lipschitzness (`IsDirectionallyLipschitzVecAt`,
  `IsDirectionallyLipschitzVec`), constrained Pareto efficiency (`paretoArgmin`), proximal-type
  regularized multiobjective problems (`regObjective`, `regExcess`, `regFeasibleSet`,
  `IsRegParetoSol`), and the scalar merit function (`meritMaxFun`).
- [`Papers/arxiv_2511_16336/Examples.lean`](Papers/arxiv_2511_16336/Examples.lean): Worked examples from Sections 3–4:
  - Example `\ref{ex1}`: `ex1Fun`, `ex1Dir`, `continuous_ex1Fun`,
    `not_isLocallyLipschitzAt_ex1Fun_zero`, `norm_ex1Dir_eq_one`,
    `isDirectionallyLipschitzAlongAt_ex1Fun_zero`, `isDirectionallyLipschitz_ex1Fun`.
  - Example `\ref{ex(H)}`: `exHF1`, `exHF2`, singular subdifferential and directional-Lipschitz
    computations (`innerHorizonSubdiff_exHF1_of_ne_zero`, `innerHorizonSubdiff_exHF1_zero`,
    `isDirectionallyLipschitzAlongAt_exHF1_zero_neg_one`,
    `not_isDirectionallyLipschitzAlongAt_exHF1_zero_one`,
    `innerHorizonSubdiff_exHF2_of_ne_zero`), counterexamples at `0`
    (`not_isLocallyLipschitzAt_exHF2_zero`, `neg_one_mem_innerHorizonSubdiff_exHF2_zero`,
    `not_qualification_exHF1_exHF2_zero`,
    `not_isDirectionallyLipschitzAlongAt_exHF2_zero_neg_one`,
    `not_isDirectionallyLipschitzAlongAt_exHF2_zero_one`,
    `not_isDirectionallyLipschitzAt_exHF2_zero`), and repaired globally Lipschitz `exHG2`
    (`isLocallyLipschitzAt_exHG2`, `innerHorizonSubdiff_exHG2`,
    `isDirectionallyLipschitzAlongAt_exHG2_zero_neg_one`, `qualification_exHF1_exHG2`,
    `exHF1_exHG2_sum_rule`).
  - Example `\ref{exemplo3}`: `ex3F1`, `ex3F2`, `ex3F`, singular subdifferential calculations,
    `isDirectionallyLipschitzVec_ex3F`, `paretoArgmin_ex3F` (`[-1, -1/2]`), and
    `isLocallyLipschitzAt_ex3F_on_paretoArgmin`.
- [`Papers/arxiv_2511_16336/SubdiffCalculus.lean`](Papers/arxiv_2511_16336/SubdiffCalculus.lean): Variational calculus and
  penalization results from Sections 2–4:
  - Proposition `\ref{cor:subgradients_sum}` (`HasHorizonQualification`,
    `HasDualHorizonQualification`, `innerHorizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt`,
    `hasHorizonQualification_of_isLocallyLipschitzAt`,
    `innerLimitingSubdiff_sum_ereal_subset_of_hasHorizonQualification`,
    `innerHorizonSubdiff_sum_ereal_subset_of_hasHorizonQualification`,
    `limitingSubdiff_sum_ereal_subset_of_hasDualHorizonQualification`,
    `exists_nontrivial_horizonQualification_sum_rule_witness`, plus the all-but-one locally
    Lipschitz specializations `limitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt`,
    `innerLimitingSubdiff_sum_ereal_subset_of_isLocallyLipschitzAt`,
    `innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt`).
  - Proposition `\ref{weakgraph}` (`mem_limitingSubdiff_of_tendsto_attentive`,
    `mem_innerLimitingSubdiff_of_tendsto_attentive`,
    `mem_innerLimitingSubdiff_of_tendstoAttentively`).
  - Distance-function limiting subdifferential `\eqref{sub-dist}`
    (`innerLimitingSubdiff_infDist_eq_inter_closedBall`).
  - Proposition `\ref{constantdire}` (`directionalLipschitz_ball_bound`,
    `directionalLipschitz_ball_bound_real`).
  - Proposition `\ref{max}` (`directionalLipschitz_add`, counterexample
    `not_directionalLipschitz_max_without_continuity`, and repaired
    `directionalLipschitz_max`, `directionalLipschitz_max_of_continuousAt`,
    `directionalLipschitz_max_of_eq`, `directionalLipschitz_sup'`).
  - Theorem `\ref{minindirectionally}` (counterexamples
    `not_exact_penalization_without_hypertangent` and
    `not_minindirectionally_without_hypertangent`, non-vacuity witness
    `exists_nontrivial_exact_penalization_hypertangent_witness`, and repaired
    `exact_penalization_of_isClarkeHypertangentAt`, `exact_penalization_of_isLocallyLipschitzAt`,
    `exact_penalization_of_isLocallyLipschitzWithAt`).
- [`Papers/arxiv_2511_16336/Optimality.lean`](Papers/arxiv_2511_16336/Optimality.lean): Necessary optimality conditions from
  Sections 4–5:
  - Proposition `\ref{lemma3.1}` (`meritMaxFun_pos_of_isRegParetoSol`).
  - Theorem `\ref{teoCO}` (`not_teoCO_without_factor_two`,
    `exists_lagrange_multipliers_of_isRegParetoSol`, `zero_mem_lagrangian_sum_of_isRegParetoSol`).
  - Non-vacuity witness (`exists_nontrivial_teoCO_witness`).

## Formalization Notes

During formalization of `MainRevised.tex` (`arXiv:2511.16336v1`),
four localized mathematical adjustments were needed so that every statement holds under the exact
standing hypotheses; each is backed by a compiling standard-Lean-axioms counterexample and a sharp
repaired statement:

1. **Example `\ref{ex(H)}` (`MainRevised.tex:311–318`, `arXiv:2511.16336v1`) — behavior of $f_2$
   at $x = 0$:**
   For $f_1(x) := x^{1/3}$ and $f_2(x) := \frac{1}{2} x \sin(1/x)$ ($x > 0$), $-x$ ($x \le 0$),
   the stated local Lipschitzness, $\partial^\infty f_2(x) = \{0\}$, directional Lipschitzness,
   and qualification condition `\eqref{eq:qualification_condition}` hold for all $x \ne 0$, but
   fail at $x = 0$ because $f_2'(x) = \frac{1}{2}\sin(1/x) - \frac{1}{2x}\cos(1/x)$ oscillates
   unboundedly as $x \downarrow 0$:
   - `Papers.arxiv_2511_16336.not_isLocallyLipschitzAt_exHF2_zero`: $f_2$ is not locally
     Lipschitz at $0$.
   - `Papers.arxiv_2511_16336.neg_one_mem_innerHorizonSubdiff_exHF2_zero` and
     `Papers.arxiv_2511_16336.not_qualification_exHF1_exHF2_zero`: $-1 \in \partial^\infty f_2(0)$
     and $1 \in \partial^\infty f_1(0) = [0, \infty)$, so `\eqref{eq:qualification_condition}` fails
     at $0$.
   - `Papers.arxiv_2511_16336.not_isDirectionallyLipschitzAlongAt_exHF2_zero_neg_one`,
     `Papers.arxiv_2511_16336.not_isDirectionallyLipschitzAlongAt_exHF2_zero_one`, and
     `Papers.arxiv_2511_16336.not_isDirectionallyLipschitzAt_exHF2_zero`: $f_2$ is not
     directionally Lipschitzian at $0$ along any unit direction.
   - *Repair*: Replacing $\frac{1}{2} x \sin(1/x)$ for $x > 0$ by $\frac{1}{2} x^2 \sin(1/x)$
     (`Papers.arxiv_2511_16336.exHG2`) makes $g_2$ locally Lipschitz on all of $\mathbb{R}$ with
     $\partial^\infty g_2(x) = \{0\}$, directional Lipschitzness along $u = -1$ at $0$, and
     `\eqref{eq:qualification_condition}` plus the limiting sum rule everywhere
     (`isLocallyLipschitzAt_exHG2`, `innerHorizonSubdiff_exHG2`,
     `isDirectionallyLipschitzAlongAt_exHG2_zero_neg_one`, `qualification_exHF1_exHG2`,
     `exHF1_exHG2_sum_rule`).

2. **Proposition `\ref{max}`(ii) (`MainRevised.tex:356–381`, `arXiv:2511.16336v1`) — pointwise
   maximum without continuity of the strictly inactive branch:**
   The proof at `MainRevised.tex:375` treats $\max\{\psi,\phi\}$-attentive convergence as implying
   simultaneous value convergence of both $\psi$ and $\phi$. When $\psi(\bar{x}) \ne \phi(\bar{x})$,
   the strictly inactive branch need not converge attentively unless it is continuous at $\bar{x}$.
   On $\mathbb{R}$ at $\bar{x} = 0$ along $u = -1$, $\phi(x) = 1 - 2x$ and
   $\psi(x) = 1 - x + \frac{1}{2}x\sin(1/x)$ ($x > 0$), $0$ ($x \le 0$) are both lower
   semicontinuous and directionally Lipschitzian at $0$ along $-1$, yet $\max\{\psi, \phi\}$ is not
   (`Papers.arxiv_2511_16336.not_directionalLipschitz_max_without_continuity`).
   - *Repair*: Assuming continuity of any strictly inactive branch at $\bar{x}$ (and in particular
     continuity of both branches or a tie $\psi(\bar{x}) = \phi(\bar{x})$) restores binary and
     finite-maximum closure (`Papers.arxiv_2511_16336.directionalLipschitz_max`,
     `directionalLipschitz_max_of_continuousAt`, `directionalLipschitz_max_of_eq`,
     `directionalLipschitz_sup'`).

3. **Theorem `\ref{minindirectionally}` (`MainRevised.tex:410–428`, `arXiv:2511.16336v1`) — exact
   distance penalization without inwardness (Clarke hypertangent):**
   The step `MainRevised.tex:422` choosing $v \in B_\delta(u)$ with $x^k + t v \in \Omega$ requires
   $u$ to point into $\Omega$ (a Clarke hypertangent to $\Omega$ at $\bar{x}$). For
   $f(x) = x^{1/3}$ on $\Omega = [0, \infty)$ at $\bar{x} = 0$, $f$ is continuous and globally
   directionally Lipschitzian on $\mathbb{R}$, $\Omega$ is nonempty and closed, and $0$ minimizes
   $f$ on $\Omega$, yet $f + \tau d_\Omega$ fails to have a local minimum at $0$ for every
   $\tau \in \mathbb{R}$ (`Papers.arxiv_2511_16336.not_exact_penalization_without_hypertangent`
   and `Papers.arxiv_2511_16336.not_minindirectionally_without_hypertangent`).
   - *Repair*: Assuming that $u$ is a Clarke hypertangent to $\Omega$ at $\bar{x}$ (or that $f$ is
     locally Lipschitz at $\bar{x}$, which is the case applied inside Theorem `\ref{teoCO}`) yields
     exact distance penalization (`Papers.arxiv_2511_16336.exact_penalization_of_isClarkeHypertangentAt`,
     `exact_penalization_of_isLocallyLipschitzAt`, `exact_penalization_of_isLocallyLipschitzWithAt`,
     witnessed on a non-Lipschitz function by
     `exists_nontrivial_exact_penalization_hypertangent_witness`).

4. **Theorem `\ref{teoCO}` (`\eqref{lagr}`, `MainRevised.tex:492–500` and `\eqref{eq2.11}`,
   `MainRevised.tex:552`, `arXiv:2511.16336v1`) — factor of $2$ in the proximal gradient term:**
   For the regularized objective $\Psi(x) = F(x) + \lambda \|x - \tilde{x}\|^2 \Upsilon$ in
   `\eqref{eq:mp1}` (`MainRevised.tex:404`), differentiating the squared norm gives
   $\nabla_x (\lambda \|x - \tilde{x}\|^2 \upsilon_i) = 2 \lambda \upsilon_i (x - \tilde{x})$,
   so the drift term carries a factor of $2$. On $H = \mathbb{R}$, $\Omega = \mathbb{R}$, $m = 1$,
   $f_1(x) = -2x$, $\tilde{x} = 0$, $\lambda = 1$, $\upsilon_1 = 1$, $\bar{x} = 1$ uniquely
   minimizes $\psi_1(x) = x^2 - 2x$ on $\mathcal{D} = [0, \infty)$ with $\alpha_1 = 1$,
   $\beta_1 = 0$, $\partial^M f_1(1) = \{-2\}$, and $N_\mathbb{R}(1) = \{0\}$, where omitting the
   factor of $2$ gives $-2 + 1 = -1 \ne 0$
   (`Papers.arxiv_2511_16336.not_teoCO_without_factor_two`).
   - *Repair*: Including the factor of $2$ yields the exact multiplier condition
     $0 \in \sum_{i=1}^m (\alpha_i + \beta_i) \partial^M f_i(\bar{x}) + 2\lambda \sum_{i=1}^m \alpha_i \upsilon_i (\bar{x} - \tilde{x}) + N^M_\Omega(\bar{x}) \cap \tau \mathbb{B}$,
     proved in `Papers.arxiv_2511_16336.exists_lagrange_multipliers_of_isRegParetoSol` and
     `Papers.arxiv_2511_16336.zero_mem_lagrangian_sum_of_isRegParetoSol` (and instantiated on a
     non-Lipschitz directionally Lipschitzian problem in `exists_nontrivial_teoCO_witness`).

## Source & Attribution

- **Title**: *Regularized Multiobjective Optimization with Directionally Lipschitzian Data*
- **Author(s)**: G. C. Bento, J. X. Cruz Neto, J. O. Lopes, B. S. Mordukhovich, P. R. Silva Filho
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.16336 (`arXiv:2511.16336v1`); arXiv math.OC (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

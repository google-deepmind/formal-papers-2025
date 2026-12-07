# Formalization of `arXiv:2501.15869`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *A divisor generating $q$-series and cumulants arising from random graphs*
- **Authors**: Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji, and Tanay Wakhare
- **Publication**: *The Ramanujan Journal* (2025), DOI: `10.1007/s11139-025-01265-6`
- **Source**: `ABEMW1.tex` (`arXiv:2501.15869v2`, updated 2025-07-23)
- **Licenses**: Apache-2.0 (Lean 4 formalization code); CC-BY-4.0 (source paper)
- **Umbrella target**: `Papers.arxiv_2501_15869` (all paper declarations reside in `namespace Papers.arxiv_2501_15869`)

## Formalization Notes

Source examined: `ABEMW1.tex` (`arXiv:2501.15869`; *A divisor generating $q$-series and cumulants arising from random graphs*, Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare). Only compiled LaTeX strictly preceding `\end{document}` is considered.

All discrepancies below are accompanied by compiling counterexamples on genuine mathematical carriers satisfying the paper's standing hypotheses in [ErrataCounterexamples.lean](Papers/arxiv_2501_15869/ErrataCounterexamples.lean) and by amended statements in the corresponding formalization modules.

---

### 1. Bernoulli--Eulerian Identity and Faulhaber Power Sum at `k = 0`

- **Source location**: `ABEMW1.tex` (`arXiv:2501.15869v2`), Lemma 3.1 (lines 376--381; proof lines 382--401) and Eq. (3.3) (line 373).
- **Note**:
  - Lemma 3.1 states that for every non-negative integer `k` (`k ≥ 0`) and complex number `t`,
    $$S_k(t) := \frac{1}{k+1} \sum_{j=0}^k \binom{k+1}{j} B_j (1 - t)^j A_{k+1-j}(t) = t A_k(t).$$
    At `k = 0`, $S_0(t) = B_0 A_1(t) = 1$, whereas $t A_0(t) = t$. Thus $S_0(t) \ne t A_0(t)$ whenever $t \ne 1$. In the proof (line 398), the recurrence Eq. (3.1) is applied to $\sum_{j=0}^{k-1} \binom{k}{j} A_j(t) (t - 1)^{k-j}$, which holds only for $k \ge 1$ (at $k = 0$ the sum is empty and equals $0$, not $(t - 1) A_0(t)$).
  - Similarly, Faulhaber's formula Eq. (3.3) (line 373) for $\sum_{m=1}^{n-1} m^k$ gives $n - 1$ at $k = 0$ for $n \ge 1$, whereas the right-hand side evaluates to $B_0 n = n$.
- **Lean counterexamples**:
  - `QSeries.bernoulliEulerianSum_zero_two_ne` (`ErrataCounterexamples.lean`): $S_0(2) = 1 \ne 2 = 2 A_0(2)$ in `ℂ`.
  - `QSeries.bernoulliEulerianSum_zero_complex_ne` (`ErrataCounterexamples.lean`): $S_0(t) \ne t A_0(t)$ for all $t \in \mathbb{C}$ with $t \ne 1$.
  - `QSeries.sum_Ico_one_pow_zero_two_ne_bernoulli` (`ErrataCounterexamples.lean`): at $k = 0$, $n = 2$ over `ℚ`, $\sum_{m=1}^1 m^0 = 1 \ne 2$.
- **Amended statements**: `QSeries.bernoulliEulerianSum_eq_of_pos` and `QSeries.sum_Ico_one_pow_eq_bernoulli` in [EulerianBernoulli.lean](Papers/arxiv_2501_15869/EulerianBernoulli.lean) hold for all $k \ge 1$.

---

### 2. Andrews--Crippa--Simon Uchimura Moment Limit at `k = 0`

- **Source location**: `ABEMW1.tex` (`arXiv:2501.15869v2`), Corollary 2.3 (lines 288--297; proof lines 483--490) and proof of Corollary 2.4 (line 496).
- **Note**:
  - Corollary 2.3 is stated for every non-negative integer `k` (`k ≥ 0`):
    $$\lim_{n \to \infty} \left(n^k - a_{n,k}(q)\right) = \sum_{n=1}^\infty n^k q^n (q^{n+1}; q)_\infty,$$
    where $a_{0,k}(q) = 1$ and $a_{n,k}(q) = f_k(n) + (1 - q^{n-1}) a_{n-1,k}(q)$ with $f_k(n) = \sum_{j=1}^k \binom{k}{j} (-1)^{j-1} n^{k-j}$.
  - At $k = 0$, the sum defining $f_0(n)$ is empty, so $f_0(n) = 0$ for all $n$. Consequently $a_{1,0}(q) = 0 + (1 - q^0) \cdot 1 = 0$ and $a_{n,0}(q) = 0$ for every $n \ge 1$, making $\lim_{n \to \infty} (n^0 - a_{n,0}(q)) = 1$. On the right-hand side, $\sum_{n=1}^\infty q^n (q^{n+1}; q)_\infty = 1 - (q; q)_\infty \ne 1$ for every $\lvert q \rvert < 1$ because $(q; q)_\infty \ne 0$. (The proof's step $\sum_{i=1}^n f_k(i) = n^k$ also evaluates to $0 \ne 1$ at $k = 0$, $n \ge 1$.)
  - Likewise, in the proof of Corollary 2.4 (line 496), the intermediate step $\sum_{i=1}^n \binom{i-1}{k-1} = \binom{n}{k}$ fails at $k = 0$ ($0 \ne 1$ for $n \ge 1$ under the standard convention $\binom{i-1}{-1} = 0$). Unlike Corollary 2.3, the stated limit Eq. (2.6) of Corollary 2.4 itself still holds at $k = 0$ because $a_{n,0}(q) = 0$ ($n \ge 1$) gives $\lim_{n \to \infty} (\binom{n}{0} - a_{n,0}(q)) = 1 = \sum_{n=0}^\infty \binom{n}{0} q^n (q^{n+1}; q)_\infty$.
- **Lean counterexamples**:
  - `QSeries.acs_uchimura_zero_one_half_counterexample` (`ErrataCounterexamples.lean`): at $k = 0$ and $q = 1 / 2$ ($0 < 1/2 < 1$), the sequence converges to $1$ while $M_0(1/2) = 1 - (1/2; 1/2)_\infty \ne 1$.
  - `QSeries.acs_uchimura_zero_forall_counterexample` (`ErrataCounterexamples.lean`): failure holds for every $q \in \mathbb{C}$ with $\lvert q \rvert < 1$.
  - `QSeries.dilcher_proof_sum_zero_ne` (`ErrataCounterexamples.lean`): $\sum_{i=1}^1 f_0^{\text{Dilcher}}(i) = 0 \ne 1 = \binom{1}{0}$.
- **Amended statements**: `QSeries.tendsto_pow_sub_acsSeq_uchimura` ($k \ge 1$) and `QSeries.tendsto_choose_sub_acsSeq_dilcher` (all $k \in \mathbb{N}$) in [UchimuraAndDilcher.lean](Papers/arxiv_2501_15869/UchimuraAndDilcher.lean).

---

### 3. Displayed Fifth-Cumulant and Bell-Inversion Coefficients in Section 4

- **Source location**: `ABEMW1.tex` (`arXiv:2501.15869v2`), proof of Theorem 2.5, lines 607--613 (plus line 586 in the Eq. (2.10) derivation and line 575).
- **Note**:
  - In the expansion of $\kappa_5(X_n) = \mathbb{E}[(X_n - \mathbb{E} X_n)^5] - 10\,\mathbb{E}[(X_n - \mathbb{E} X_n)^3]\,\mathbb{E}[(X_n - \mathbb{E} X_n)^2]$ into raw moments (lines 607--612) and in the corresponding Bell-polynomial inversion (line 613), the paper displays
    $$m_5 - 5 m_4 m_1 + 20 m_3 m_1^2 - 40 m_2 m_1^3 + 24 m_1^5 - 10 m_3 m_2 + 10 m_2^2 m_1$$
    and
    $$Y_5 - 5 Y_4 Y_1 + 20 Y_3 Y_1^2 - 40 Y_2 Y_1^3 + 24 Y_1^5 - 10 Y_3 Y_2 + 10 Y_2^2 Y_1.$$
    The exact fifth-order cumulant--moment and Bell-polynomial inversions have coefficients `-60` (on $m_2 m_1^3$ / $Y_2 Y_1^3$) and `+30` (on $m_2^2 m_1$ / $Y_2^2 Y_1$) in place of `-40` and `+10`:
    $$\kappa_5(X) = m_5 - 5 m_4 m_1 + 20 m_3 m_1^2 - 60 m_2 m_1^3 + 24 m_1^5 - 10 m_3 m_2 + 30 m_2^2 m_1.$$
    Consequently, the displayed raw-moment combination differs from $\kappa_5(X)$ by $-20\, m_2 m_1 \mathrm{Var}(X)$, and the displayed Bell-polynomial expression differs from $u_5$ by $20\, Y_2 Y_1 (Y_1^2 - Y_2) = -20\, M_2 K_1 K_2$. Theorem 2.5 (Eq. (2.12), $\kappa_5(\gamma_n^*(1)) \to -K_5(q)$) itself holds once the exact coefficients `-60` and `+30` are used.
  - Additionally, line 586 at the end of the Eq. (2.10) proof prints `- K_2` (a typographical slip for `- K_3`), and line 575 writes $Y_k(K_1, K_2, \dots, K_m)$ instead of $K_k$.
- **Lean counterexamples**:
  - `QSeries.paperDisplayedFifthMomentCombo_sub_cumulant` and `QSeries.paperDisplayedFifthBellInv_sub` (`ErrataCounterexamples.lean`): exact algebraic discrepancy formulas.
  - `QSeries.gammaStar_two_one_half_paperDisplayed_ne` (`ErrataCounterexamples.lean`): on the paper's random acyclic digraph variable `Digraph.gammaStar 2` at $p = 1/2 \in (0, 1)$, $\kappa_5 = 0$ whereas the displayed moment formula evaluates to $-75/4 \ne 0$.
  - `QSeries.uchimura_one_half_paperDisplayedBellInv_ne` (`ErrataCounterexamples.lean`): at $q = 1/2 \in (0, 1)$ with $u_m = K_m(1/2)$, $K_1(1/2) > 0$, $K_2(1/2) > 0$, and $M_2(1/2) > 0$, so the displayed Bell-inversion formula strictly disagrees with $K_5(1/2)$ by $-20 M_2(1/2) K_1(1/2) K_2(1/2) \ne 0$.
  - `QSeries.divisorGenSeriesReal_two_lt_three_one_half` (`ErrataCounterexamples.lean`): $K_2(1/2) < K_3(1/2)$, witnessing the line 586 typo.
- **Amended statements**: `ProbabilityTheory.cumulant_five_eq_moment` and `Combinatorics.completeBellPoly_inv_five` in [BellAndUchimura.lean](Papers/arxiv_2501_15869/BellAndUchimura.lean), and `Digraph.tendsto_cumulant_gammaStar_five` and `Digraph.tendsto_cumulant_gammaStar_three` in [LowOrderCumulants.lean](Papers/arxiv_2501_15869/LowOrderCumulants.lean).

## Source & Attribution

- **Title**: *A divisor generating $q$-series and cumulants arising from random graphs*
- **Author(s)**: Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare
- **Copyright**: Copyright © 2025 Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15869 (`arXiv:2501.15869v2`, updated 2025-07-23; published in *The Ramanujan Journal* (2025), DOI: `10.1007/s11139-025-01265-6`)
- **Lean Code License**: Apache License 2.0 (`Apache-2.0`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

This formalization covers all compiled theorems, propositions, lemmas, corollaries, and cited $q$-series/probabilistic identities in Sections 1--6 of `ABEMW1.tex` (strictly preceding `\end{document}`, excluding commented draft text), proved in Lean 4 (`v4.36.0`, `module` system) in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or megatheorems.

- **Genuine mathematical carriers**:
  - Eulerian polynomials via `Equiv.Perm.eulerianPoly` and `Polynomial.hirzebruchEulerianPoly`, and Bernoulli numbers via `bernoulli`.
  - Finite and infinite $q$-Pochhammer symbols `TauCeti.qPochhammer` and `TauCeti.qPochhammerInf`, divisor sums `ArithmeticFunction.sigma`, and nested Lambert sums `QSeries.dilcherNestedSum`.
  - Complete exponential Bell polynomials `Combinatorics.completeBellPoly` bridged to both `Nat.Partition` (`Multiset.bell`) and `PowerSeries.exp`.
  - Uchimura's distribution as a genuine `PMF ℕ` (`QSeries.uchimuraPMF`) and probability measure (`QSeries.uchimuraMeasure`), with `ProbabilityTheory.moment`, `mgf`, `variance`, and `cumulant`.
  - The $G_{n,p}$ random acyclic digraph model on `Digraph (Fin n)` (`Digraph.acyclicBinomialDigraph n p`) constructed as the pushforward of independent `ProbabilityTheory.bernoulliMeasure true false p` edge indicators on strictly upper-triangular pairs `Digraph.UpperPair n`, proving `D.IsAcyclic` everywhere on the support and deriving the Simon--Crippa--Collenberg PMF (`Digraph.acyclicBinomialDigraph_real_gammaStarNat_eq`) inductively via product splitting (`MeasureTheory.measurePreserving_piEquivPiSubtypeProd`).
- **Discrepancies and repairs**: Three statement/proof discrepancies found in `ABEMW1.tex` (`arXiv:2501.15869`)—at $k = 0$ in the Bernoulli--Eulerian identity (and Faulhaber sum), at $k = 0$ in the Andrews--Crippa--Simon Uchimura limit (and the intermediate sum in the Dilcher limit proof), and in two displayed coefficients (`-40, +10` vs. `-60, +30`) in the fifth-cumulant derivation—are formalized with compiling counterexamples on genuine carriers in [ErrataCounterexamples.lean](Papers/arxiv_2501_15869/ErrataCounterexamples.lean) and documented in `## Formalization Notes`.
- **Historical background note**: In Section 1 (lines 222--234), `ABEMW1.tex` summarizes the 1997 Andrews--Crippa--Simon polynomial limit formula `h_j` using Stirling numbers of the second kind as motivation prior to proving the closed-form $q$-series limit in Section 2 (Theorem 2.2). The formalization establishes all of Section 2's closed-form $q$-series limits, the Bell-polynomial limit form (Eq. (4.12)), and all first/second/higher cumulant theorems.

## Module Structure and Source Correspondence

All declarations below reside in `namespace Papers.arxiv_2501_15869`.

| Module | Coverage in `ABEMW1.tex` | Key Declarations |
|:--- |:--- |:--- |
| [EulerianBernoulli.lean](Papers/arxiv_2501_15869/EulerianBernoulli.lean) | Preliminary tools (lines 270, 359--401): Eulerian GF, recurrence Eq. (3.1), Eq. (3.2), Faulhaber Eq. (3.3), Lemma 3.1 ($k \ge 1$) | `QSeries.eulerianPoly_recurrence`, `QSeries.hasSum_pow_mul_pow_eq_eulerianPoly`, `QSeries.hasSum_eulerianPoly_div_factorial`, `QSeries.sum_Ico_one_pow_eq_bernoulli`, `QSeries.bernoulliEulerianSum_eq_of_pos` |
| [DivisorQSeries.lean](Papers/arxiv_2501_15869/DivisorQSeries.lean) | Section 1 divisor generating series $K_m(q)$, Lambert series (lines 143, 640), moment series $M_m(q)$, Uchimura PGF (Uchimura 1987, Eq. (2.3)), positivity and convergence bounds | `QSeries.divisorGenSeries`, `QSeries.divisorGenSeriesReal`, `QSeries.hasSum_divisorGenSeries_lambert`, `QSeries.uchimuraMomentSeries`, `QSeries.hasSum_uchimura_pgf`, `QSeries.hasSum_uchimura_prob_eq_one` |
| [UchimuraAndDilcher.lean](Papers/arxiv_2501_15869/UchimuraAndDilcher.lean) | Eq. (1.1), Eq. (1.2), Eq. (2.1), Theorem 2.1, Theorem 2.2, Corollary 2.3 ($k \ge 1$), Eq. (2.3), Corollary 2.4, Eq. (6.3) | `QSeries.uchimuraMomentSeries_eq_tsum_ramanujan`, `QSeries.dilcher_three_way_identity`, `QSeries.uchimura_identity`, `QSeries.tsum_kluyver`, `QSeries.tsum_uchimuraSumPow_eq_ramanujan`, `QSeries.tendsto_sum_sub_acsSeq`, `QSeries.tendsto_pow_sub_acsSeq_uchimura`, `QSeries.tendsto_choose_sub_acsSeq_dilcher`, `QSeries.dilcher_four_way_limit` |
| [BellAndUchimura.lean](Papers/arxiv_2501_15869/BellAndUchimura.lean) | Bell polynomials Eq. (1.5), Uchimura RV moments Eq. (1.3), cumulants Eq. (1.6), variance Eq. (1.7), Dilcher Bell inversions ($m = 1 \dots 5$) | `Combinatorics.completeBellPoly`, `Combinatorics.completeBellPoly_eq_sum_partition_div_factorial`, `Combinatorics.completeBellPoly_inv_five`, `ProbabilityTheory.moment_eq_completeBellPoly_cumulant`, `ProbabilityTheory.cumulant_five_eq_moment`, `QSeries.uchimuraComplexPGF`, `QSeries.uchimuraMeasure`, `QSeries.cumulant_uchimuraMeasure`, `QSeries.uchimuraMomentSeries_eq_completeBellPoly` |
| [RandomAcyclicDigraph.lean](Papers/arxiv_2501_15869/RandomAcyclicDigraph.lean) | $G_{n,p}$ random acyclic digraph model, $\gamma_n^*(1)$, Simon--Crippa--Collenberg PMF Eq. (1.8), shifted $Z_n = n - \gamma_n^*(1)$ and cumulant shift-reflection | `Digraph.acyclicBinomialDigraph`, `Digraph.isAcyclic_upperToDigraph`, `Digraph.gammaStar`, `Digraph.shiftedGammaStar`, `Digraph.sccProb`, `Digraph.acyclicBinomialDigraph_real_gammaStarNat_eq`, `Digraph.complexMGF_shiftedGammaStar_eq_sum`, `Digraph.cumulant_shiftedGammaStar_of_two_le` |
| [LowOrderCumulants.lean](Papers/arxiv_2501_15869/LowOrderCumulants.lean) | Moment recurrences Eqs. (4.5)--(4.7), Lemma 5.1, Eq. (4.12), Eq. (6.2), Eq. (6.1), Eq. (2.8), Eq. (2.9), Theorem 2.5 | `Digraph.sccMomentSeq`, `Digraph.moment_gammaStar_eq_sum_sccMomentSeq`, `Digraph.moment_shiftedGammaStar_eq_pow_sub_sccMomentSeq`, `Digraph.tendsto_pow_sub_sccMomentSeq_eq_completeBellPoly`, `Digraph.tendsto_cumulant_gammaStar_one`, `Digraph.tendsto_cumulant_gammaStar_two`, `Digraph.tendsto_cumulant_gammaStar_three`, `Digraph.tendsto_cumulant_gammaStar_four`, `Digraph.tendsto_cumulant_gammaStar_five` |
| [GeneralCumulantLimit.lean](Papers/arxiv_2501_15869/GeneralCumulantLimit.lean) | Section 5 (Eq. (5.4), Eq. (5.5), Eq. (5.6), Eq. (5.1), line 760) and Theorem 2.6 | `QSeries.exp_tsum_divisorGenSeries_eq_uchimuraComplexPGF`, `Digraph.tendstoUniformlyOn_complexMGF_shiftedGammaStar`, `Digraph.tendstoLocallyUniformlyOn_logDeriv_complexMGF_shiftedGammaStar`, `Digraph.cumulant_eq_re_iteratedDeriv_logDeriv_complexMGF`, `Digraph.tendsto_cumulant_shiftedGammaStar`, `Digraph.tendsto_cumulant_gammaStar` |
| [ErrataCounterexamples.lean](Papers/arxiv_2501_15869/ErrataCounterexamples.lean) | Genuine-carrier counterexamples and algebraic discrepancy proofs for the three items in `## Formalization Notes` | `QSeries.bernoulliEulerianSum_zero_two_ne`, `QSeries.acs_uchimura_zero_one_half_counterexample`, `QSeries.gammaStar_two_one_half_paperDisplayed_ne`, `QSeries.uchimura_one_half_paperDisplayedBellInv_ne` |

## Verification

Verified in Lean 4 (`v4.36.0`) across the umbrella module `Papers.arxiv_2501_15869` (8 submodules, 747 declarations, zero `sorry`s, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only):

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module 'Papers.arxiv_2501_15869'`

# Generalization of Jamet's Test for Convergence of Number Series (`arXiv:2502.15753v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Artem M. Ponomarenko, *"Generalization of Jamet's test for convergence of number series and its new modifications"*, `arXiv:2502.15753v1` (`aaaa.tex`).

### 1. Omitted derivative-to-increment bounds in Section 2 (`Definition 1` and `Theorem 6`–`Theorem 10.2` / `Remark 2`)

- **Source location**: `aaaa.tex` (`arXiv:2502.15753v1`), Section 2, `Definition 1` (lines 565–575) and `Theorem 6`–`Theorem 10.2`, `Remark 2` (lines 582–923).
- **Description**: `Definition 1` defines the weight class $\Phi$ by requiring only that there exists $\sigma > 0$ such that on $[\sigma, +\infty)$, $\psi(x) > 0$, $\psi'(x)$ is continuous, $\psi'(x) > 0$, and $\lim_{x \to +\infty} \psi(x) = +\infty$. Section 2 then asserts `Theorem 6`, `Theorem 7`, `Theorem 7*`, `Theorem 8`, `Theorem 8.1`, `Theorem 8.2`, `Theorem 9`, `Theorem 9.1`, `Theorem 9.2`, `Theorem 10`, `Theorem 10.1`, `Theorem 10.2`, and `Remark 2` for every $\psi \in \Phi$ without any hypothesis relating the point derivative $\psi'(n)$ at integer nodes to the discrete increment $\psi(n+1) - \psi(n)$ (for instance, monotonicity of $\psi'$ or upper/lower bounds on $\psi'(n) / (\psi(n+1) - \psi(n))$).

  In Section 2, the comparison series used in the proofs are
  $$
  b_{n,k;\psi} := \frac{\psi'(n)}{\bigl(\lambda_{k+1}(\psi(n))\bigr)^{1 \pm \delta} \prod_{i=0}^{k} \lambda_i(\psi(n))}.
  $$
  By the integral test on $[\sigma, +\infty)$, $\sum_{n} b_{n,k;\psi}$ converges for $\delta > 0$ and diverges for $\delta \le 0$ when $\psi'(n)$ is controlled from above or below by $\psi(n+1) - \psi(n)$. Without such control, $\psi$ can belong to $\Phi$ (strictly increasing, $C^1$, and tending to $+\infty$) while $\psi'(n)$ is arbitrarily small at integer nodes (with slope concentrated between integers) or arbitrarily large at integer nodes (on spikes of exponentially narrow width):

  1. **Failure of the divergence tests (`Theorem 6(2)`–`Theorem 10.1(2)` and `Remark 2`)**: Take
     $$
     \psi_{\mathrm{dip}}(x) := \frac{x}{2} - \frac{\sin(2\pi x)}{4\pi} + 2 - \frac{1}{x+2}.
     $$
     Then $\psi_{\mathrm{dip}} \in C^\infty(\mathbb{R})$, $\psi_{\mathrm{dip}}'(x) = \sin^2(\pi x) + (x+2)^{-2} > 0$ everywhere, $\psi_{\mathrm{dip}}(x) \to +\infty$, and $\psi_{\mathrm{dip}}(n) / (\psi_{\mathrm{dip}}(n+1) - \psi_{\mathrm{dip}}(n)) \to +\infty$, so $\psi_{\mathrm{dip}} \in \Phi$ and satisfies the extra hypothesis of `Theorem 7*` and `Remark 2`. At integer nodes, however, $\psi_{\mathrm{dip}}'(n) = (n+2)^{-2}$. For the convergent series $a_n = (n+2)^{-2}$ (or $a_n = 2(n+2)^{-2}$ in `Theorem 8.1(2)` and $a_n = (2 - (n+1)^{-1})(n+2)^{-2}$ in `Theorem 9.1(2)` / `Theorem 10.1(2)`), every hypothesis of the divergence statements holds literally with $k = 0$, yet $\sum_{n=1}^\infty a_n$ converges.

  2. **Failure of the convergence tests (`Theorem 6(1)`–`Theorem 10.1(1)` and `Remark 2`)**: Take
     $$
     \psi_{\mathrm{spike}}(x) := x + 3 + \int_0^x \sum_{m=0}^{\infty} e^{m+1} \max\!\left(0, 1 - 4 \cdot 2^m e^{m+1} |t - m|\right) dt.
     $$
     Because the tent functions have disjoint supports inside $(m - \frac{1}{8}, m + \frac{1}{8})$ and areas $\frac{1}{4} 2^{-m}$, $\psi_{\mathrm{spike}}$ is $C^1$ on $\mathbb{R}$ with $\psi_{\mathrm{spike}}'(x) \ge 1 > 0$, $1 \le \psi_{\mathrm{spike}}(n+1) - \psi_{\mathrm{spike}}(n) \le 1 + \frac{3}{8} 2^{-n}$, $\psi_{\mathrm{spike}}(n) / (\psi_{\mathrm{spike}}(n+1) - \psi_{\mathrm{spike}}(n)) \to +\infty$, and $\psi_{\mathrm{spike}}'(n) = 1 + e^{n+1}$. For the divergent series $a_n = 1$, every hypothesis of the convergence statements holds literally with $k = 0$, yet $\sum_{n=1}^\infty a_n$ diverges.

- **Lean counterexamples**:
  - `Papers.arxiv_2502_15753.CounterexamplesDip`: `isClassPhi_dipPhi`, `tendsto_dipPhi_ratio_atTop`, `counterexample_theorem6_diverges`, `counterexample_theorem7_diverges`, `counterexample_theorem7Star_diverges`, `counterexample_theorem8_and_8_2_diverges`, `counterexample_theorem8_1_diverges`, `counterexample_theorem9_and_10_diverges`, and `counterexample_theorem9_1_and_10_1_diverges`.
  - `Papers.arxiv_2502_15753.CounterexamplesSpike`: `isClassPhi_spikePhi`, `tendsto_spikePhi_ratio_atTop`, `counterexample_theorem6_converges`, `counterexample_theorem7_converges`, `counterexample_theorem7Star_converges`, `counterexample_theorem8_converges`, `counterexample_theorem8_1_converges`, and `counterexample_theorem9_and_10_converges`.
- **Amended statements**: Define the upper and lower derivative-to-increment comparison conditions (`Papers.arxiv_2502_15753.IteratedLogSeries`):
  - `HasPhiUpperDeriv ψ`: there exist $C > 0$ and $N \in \mathbb{N}$ such that $\psi'(n) \le C (\psi(n+1) - \psi(n))$ for all $n \ge N$ (sufficient for all convergence statements in `Theorem 6(1)`–`Theorem 10.1(1)` and `Remark 2`, proved in `Section2LogSchlomilch.lean` and `Section2JametAndMod.lean`).
  - `HasPhiLowerDeriv ψ`: there exist $c > 0$ and $N \in \mathbb{N}$ such that $c (\psi(n+1) - \psi(n)) \le \psi'(n)$ for all $n \ge N$ (sufficient for all divergence statements in `Theorem 6(2)`–`Theorem 10.2` and `Remark 2`, proved in `Section2LogSchlomilch.lean` and `Section2JametAndMod.lean`).

  Both conditions hold automatically whenever $\psi'$ is eventually monotone (increasing or decreasing) on $[\sigma, +\infty)$ (`IsClassPhi.hasPhiDerivs_of_monotoneOn`, `IsClassPhi.hasPhiDerivs_of_antitoneOn`), covering all standard weights such as $\log x$, $x^p$ ($p > 0$), and $e^x$.

## Source & Attribution

- **Title**: *Generalization of Jamet's test for convergence of number series and its new modifications*
- **Author(s)**: Artem M. Ponomarenko
- **Copyright**: Copyright © 2025 Artem M. Ponomarenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15753 (`arXiv:2502.15753v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or imported megatheorems.

## Scope & Summary

This formalization covers every definition, proposition, lemma, remark, and theorem across Sections 1 and 2 of `arXiv:2502.15753v1`:

1. **Iterated Logarithms, Weight Class $\Phi$, and Benchmark Series** (`Papers.arxiv_2502_15753.IteratedLogSeries`):
   - Sequence regularity predicates (`IsPosSeq`, `IsStrictIncSeq`, `IsUnboundedSeq`, `IsNondecSeq`) matching lines 91–111 of `aaaa.tex`.
   - The iterated-logarithm product `iterLogProd k x = ∏ i ∈ Finset.range (k + 1), λ_i(x)` built on `Real.iteratedLog`, together with positivity, monotonicity, continuity, and derivative identities.
   - The $C^1$ weight class `IsClassPhi` (`Definition 1`, lines 565–575) and the sharp derivative-to-increment comparison conditions `HasPhiUpperDeriv` and `HasPhiLowerDeriv`.
   - Convergence and divergence of the Bertrand–De Morgan iterated-logarithm comparison series $\sum ((\lambda_{k+1}(n))^{1 \pm \delta} \prod_{i=0}^k \lambda_i(n))^{-1}$ and their $\psi$-weighted counterparts.

2. **Comparison & Asymptotic Bridges** (`Papers.arxiv_2502_15753.ComparisonBridges`):
   - Ratio comparison tests for positive series (`summable_of_eventually_div_le_succ`, `not_summable_of_eventually_div_ge_succ`).
   - Differential asymptotic equivalence $\lambda_{k+1}(\psi(n+1)) - \lambda_{k+1}(\psi(n)) \sim (\psi(n+1) - \psi(n)) / \prod_{i=0}^k \lambda_i(\psi(n))$ (`tendsto_iteratedLog_sub_mul_iterLogProd_div`, specialized at $\psi = \mathrm{id}$ to line 168 of `aaaa.tex`).
   - Power-series / logarithm asymptotic inequalities $(1 - c g(n)/f(n))^{\varphi(n)}$ and $(1 - c g(n)/f(n))^{\zeta(n)}$ used in the Jamet and modification proofs.

3. **Section 1 Tests** (`Section1LogSchlomilch.lean` & `Section1JametAndMod.lean`):
   - `Theorem 1` (Generalized Logarithmic test), `Theorem 2` (Generalized Schlömilch's test), and `Theorem 2*` (Second version of generalized Schlömilch's test), including eventually-positive variants.
   - `Theorem 3`, `Theorem 3.1`, `Theorem 3.2` (Generalized Jamet's tests for $q \in \mathbb{R} \setminus \{0\}$, $q \to +\infty$, and $q \to 0$).
   - `Theorem 4`, `Theorem 4.1`, `Theorem 4.2` (Modification tests with exponent $1/\zeta(n)$ for $S \in \mathbb{R} \setminus \{0\}$, $S \to +\infty$, and $S \to 0$).
   - `Theorem 5`, `Theorem 5.1`, `Theorem 5.2` (Modification tests with exponent $1$ for $\beta \in \mathbb{R} \setminus \{0\}$, $\beta \to +\infty$, and $\beta \to 0$).
   - `Remark 1(1)`–`Remark 1(6)`, classical Raabe and Jamet specializations (`raabe_converges_of_theorem5`, `jamet_converges_of_theorem3`), and a concrete non-vacuity witness (`section1_nonvacuity_witness`).

4. **Section 2 $\psi$-Weighted Tests & Sharp Counterexamples** (`Section2LogSchlomilch.lean`, `Section2JametAndMod.lean`, `CounterexamplesDip.lean`, `CounterexamplesSpike.lean`):
   - `Theorem 6`, `Theorem 7`, `Theorem 7*`, `Theorem 8`–`Theorem 8.2`, `Theorem 9`–`Theorem 9.2`, `Theorem 10`–`Theorem 10.2`, and `Remark 2(1)`–`Remark 2(6)` proved under the sharp derivative-to-increment bounds `HasPhiUpperDeriv` (for convergence) and `HasPhiLowerDeriv` (for divergence), which hold automatically whenever $\psi'$ is eventually monotone (`IsClassPhi.hasPhiDerivs_of_monotoneOn`, `IsClassPhi.hasPhiDerivs_of_antitoneOn`, instantiated for $\log x$, $x^2$, and $e^x$).
   - Disproof counterexamples (`dipPhi` and `spikePhi`) demonstrating that `HasPhiLowerDeriv` and `HasPhiUpperDeriv` cannot be omitted from `Definition 1` (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source (`aaaa.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Preliminaries (`\lambda_k(n)`, lines 82–111) | `Papers.arxiv_2502_15753.IteratedLogSeries` | `iterLogProd`, `IsClassPhi`, `HasPhiUpperDeriv`, `HasPhiLowerDeriv` |
| Proof bridges (lines 132, 150, 168, 204–233) | `Papers.arxiv_2502_15753.ComparisonBridges` | `tendsto_iteratedLog_sub_mul_iterLogProd_div`, `eventually_one_add_le_log_inv_div_of_limit` |
| Section 1, `Theorem 1`–`Theorem 2*` (lines 114–171) | `Papers.arxiv_2502_15753.Section1LogSchlomilch` | `theorem1_{converges,diverges}`, `theorem2_{converges,diverges}`, `theorem2Star_{converges,diverges}` |
| Section 1, `Theorem 3`–`Theorem 5.2`, `Remark 1` (lines 174–557) | `Papers.arxiv_2502_15753.Section1JametAndMod` | `theorem3*`, `theorem4*`, `theorem5*`, `remark1_*`, `raabe_*`, `jamet_*` |
| Section 2, `Definition 1`, `Theorem 6`–`Theorem 7*` (lines 561–629) | `Papers.arxiv_2502_15753.Section2LogSchlomilch` | `theorem6_{converges,diverges}`, `theorem7_{converges,diverges}`, `theorem7Star_{converges,diverges}` |
| Section 2, `Theorem 8`–`Theorem 10.2`, `Remark 2` (lines 631–923) | `Papers.arxiv_2502_15753.Section2JametAndMod` | `theorem8*`, `theorem9*`, `theorem10*`, `remark2_*`, `hasPhiDerivs_{log,sq,exp}` |
| Section 2 counterexamples (divergence) | `Papers.arxiv_2502_15753.CounterexamplesDip` | `dipPhi`, `counterexample_theorem{6,7,7Star,8_and_8_2,8_1,9_and_10,9_1_and_10_1}_diverges` |
| Section 2 counterexamples (convergence) | `Papers.arxiv_2502_15753.CounterexamplesSpike` | `spikePhi`, `counterexample_theorem{6,7,7Star,8,8_1,9_and_10}_converges` |

## Notes

- **Classical Jamet specialization (line 543)**: Line 543 of `aaaa.tex` states *"From Theorem 3 for $f(n)=n$, $g(n)=1$, $\varphi(n)=n$, $k=0$ we obtain the classical Jamet's test."* For $f(n) = n$, $g(n) = 1$, $\varphi(n) = n$, $k = 0$, the limit in Theorem 3, condition 4) (Eq. (8)) is $\lim_{n \to \infty} \frac{n \cdot 1}{n \log n} = 0$, which corresponds to `Theorem 3.2` ($q = 0$, `jamet_const_g_gives_zero`), whereas `Theorem 3` ($q \in \mathbb{R} \setminus \{0\}$) applies with $g(n) = \log n$ (`jamet_converges_of_theorem3`, `jamet_diverges_of_theorem3`).
- **Formalization notes**: See `## Formalization Notes` for the missing derivative-to-increment comparison conditions in Section 2 (`Definition 1` and `Theorem 6`–`Theorem 10.2` / `Remark 2`).

# High-dimensional limits arising from hyperbolic Poisson $k$-plane processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *High-dimensional limits arising from hyperbolic Poisson $k$-plane processes* by Tillmann Bühler, Daniel Hug, and Christoph Thäle (`arXiv:2511.20519`, DOI `10.1214/26-ecp794`), derived from `main.tex`.

## Formalization Notes

Source: `main.tex` (`arXiv:2511.20519`, DOI `10.1214/26-ecp794`).

Two minor local proof-step discrepancies were encountered in the compiled LaTeX source. Both occur inside intermediate display calculations and do not affect the truth of any theorem, proposition, lemma, or corollary in the paper; both are formally witnessed under standard Lean axioms and repaired in the formalization.

1. **Omitted $\varepsilon^{4/(k_n - 1)}$ factor in `main.tex:597` (and `main.tex:600`)**
   - **Location**: Proof of Proposition `prop:k/d_to_1/2`, `main.tex:596-600`.
   - **Note**: With $x_n = (\sigma_n \varepsilon)^{2/(k_n - 1)}$, $p_n = r_n / 2$, and $q_n = (d_n - k_n)/2$ (where $r_n = 2k_n - d_n - 1$), `main.tex:596-597` states
     $$\left(x_n \frac{p_n + q_n}{p_n}\right)^2 = \sigma_n^{\frac{4}{k_n - 1}} \left(\frac{k_n - 1}{r_n}\right)^2,$$
     omitting the factor $\varepsilon^{\frac{4}{k_n - 1}}$ (and similarly at `main.tex:600`). For $\varepsilon \ne 1$, the two expressions differ by $\varepsilon^{\frac{4}{k_n - 1}} \ne 1$.
   - **Counterexample and formalization**: `Papers.arxiv_2511_20519.erratum_line597_missing_epsilon_factor` (in `GrowthRateRemark.lean`) proves at the admissible parameters $d = 5$, $k = 4$, and $\varepsilon = 2$ that the displayed equality fails. Since $\varepsilon^{\frac{4}{k_n - 1}} \to 1$ as $k_n \to \infty$ for every fixed $\varepsilon > 0$, `Papers.arxiv_2511_20519.tendsto_x_mul_ratio_sq_div_later` (in `CriticalScaleAsymptotics.lean`) restores the missing factor and establishes the required asymptotic equivalence $\bigl(x_n \frac{p_n + q_n}{p_n}\bigr)^2 \sim e\pi d_n / r_n^{d_n/k_n}$, so `prop:k/d_to_1/2` and `thm:CLT` hold unconditionally.

2. **Sign and reality claim $\Psi^{(b)}(t) \in (0, \infty)$ in `main.tex:685`**
   - **Location**: Proof of Theorem `thm:rescaling_levy_measure`, Step 3 (`main.tex:685`).
   - **Note**: Having defined $\Psi^{(b)}(t) := \int_{(0,1)} (e^{itx} - 1 - itx)\,\widetilde\nu^{(b)}(\mathrm{d}x)$ (`main.tex:681`), the text asserts that $\Psi_n(t) \to \Psi^{(b)}(t) \in (0, \infty)$ as $n \to \infty$ for each $t \in \mathbb{R}$. Because $\widetilde\nu^{(b)}$ is a nonnegative measure and $\mathrm{Re}(e^{itx} - 1 - itx) = \cos(tx) - 1 \le 0$ for all $t, x \in \mathbb{R}$, one has $\mathrm{Re}\,\Psi^{(b)}(t) \le 0$ (and $\mathrm{Im}\,\Psi^{(b)}(t) \ne 0$ for $t \ne 0$); hence $\Psi^{(b)}(t)$ never lies in $(0, \infty)$.
   - **Counterexample and formalization**: `Papers.arxiv_2511_20519.erratum_psi_not_in_Ioi` (in `RescalingLimit.lean`) proves under standard Lean axioms that $\neg(0 < \mathrm{Re}\,\Psi^{(b)}(t) \land \mathrm{Im}\,\Psi^{(b)}(t) = 0)$ for every $b \ge 1$ and every $t \in \mathbb{R}$. Convergence $\Psi_n(t) \to \Psi^{(b)}(t)$ in $\mathbb{C}$ (and hence $\exp(\Psi_n(t)) \to \exp(\Psi^{(b)}(t))$) holds via dominated convergence (`Papers.arxiv_2511_20519.tendsto_charFun_tildeZLaw_limitZLaw`), so `thm:rescaling_levy_measure` holds as stated.

## Source & Attribution

- **Title**: *High-dimensional limits arising from hyperbolic Poisson $k$-plane processes*
- **Author(s)**: Tillmann Bühler, Daniel Hug, Christoph Thäle
- **Copyright**: Copyright © 2026 Tillmann Bühler, Daniel Hug, Christoph Thäle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20519 (`arXiv:2511.20519v1`); DOI: https://doi.org/10.1214/26-ecp794; Electronic Communications in Probability (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, both main theorems (`thm:CLT` and `thm:rescaling_levy_measure`), the cumulant formula (`eq:cumulants`), and the polynomial growth-rate remark from `main.tex` are formalized inside `namespace Papers.arxiv_2511_20519` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- As in the paper itself, the limit law $Z_{d,k}$ of the centered hyperbolic Poisson $k$-plane volume functional from [BHT23] is represented via its explicit Lévy measure $\nu_{d,k}$ and characteristic function (`eq:char_fct_Z`–`eq:levy_measure_Z`), built on canonical infinitely divisible `RealLevyTriplet` / `realLevyMeasure`, `betaMeasure`, `regularizedIncompleteBeta`, `cumulant`, and `TendstoInDistribution` infrastructure.
- Two minor proof-step discrepancies in `main.tex:597` and `main.tex:685` are formally witnessed and repaired without affecting any theorem statement; see `## Formalization Notes`.
- Figure 1 (`densityb1.pdf`–`Levy3.pdf` at `main.tex:229-240`) provides numerical density plots illustrating $\widetilde Z^{(b)}$ and $\widetilde\nu^{(b)}$ rather than theorem statements or proofs.

## Module Structure

- `Papers/arxiv_2511_20519.lean`: Root export module importing all submodules below.
- `Papers/arxiv_2511_20519/Defs.lean`: Admissible dimension pairs, sphere surface area $\omega_b$, Lévy measures $\nu_{d,k}$, $\nu^*_{d,k}$, $\widetilde\nu_{d,k}$, $\widetilde\nu^{(b)}$, infinitely divisible laws $Z_{d,k}$, $Z^*_{d,k}$, $\widetilde Z_{d,k}$, $\widetilde Z^{(b)}$, variance identity `eq:sigma`, incomplete Beta identities `eq:J_identity_1`–`eq:J_identity_2`, and normalized density formula `eq:representation_f_normalized`.
- `Papers/arxiv_2511_20519/InfinitelyDivisibleCLT.lean`: Exponential Taylor remainder bound `eq:bound_taylor`, convergence criterion `lem:condition_CLT_alternative`, and normalized-law corollary `cor:CLT`.
- `Papers/arxiv_2511_20519/BetaGammaBounds.lean`: Beta monotonicity and $\pi$ bound `eq:beta_bound_pi`, Wendel/Gautschi inequality `eq:gautschi`, Gamma-ratio estimates `lem:gamma_ratio`, Stirling approximation bridge `eq:Stirlingapp`, Chebyshev tail bounds `lem:chebyshef`, and Beta tail limits `lem:consequences1`.
- `Papers/arxiv_2511_20519/VarianceAndRatioCLT.lean`: Finite moments, centering, and exact variance $\sigma_{d,k}^2$ of $Z_{d,k}$ and unit variance / infinite divisibility of $Z^*_{d,k}$, Lemma `Le1` ($\sigma_{d_n, k_n} \to 0$), and Proposition `prop:k/d>1/2`.
- `Papers/arxiv_2511_20519/CriticalScaleAsymptotics.lean`: Stirling/Gamma ratio limits at $k_n / d_n \to 1/2$ and key asymptotic `eq:later` (with the repaired $\varepsilon$ factor).
- `Papers/arxiv_2511_20519/HighDimCLT.lean`: Proposition `prop:k/d_to_1/2` and Theorem `thm:CLT` (both law-level weak convergence and `TendstoInDistribution` for random variables).
- `Papers/arxiv_2511_20519/GrowthRateRemark.lean`: Growth-rate remark ($k_n = d_n/2 + \gamma d_n^\beta + \tau_n$, $\beta \in (0, 1)$) and counterexample `erratum_line597_missing_epsilon_factor`.
- `Papers/arxiv_2511_20519/RescalingLimit.lean`: Cumulant-generating function, cumulants `eq:cumulants`, finite moments, unit variance of $\widetilde Z^{(b)}$, Theorem `thm:rescaling_levy_measure`, and counterexample `erratum_psi_not_in_Ioi`.
- `## Formalization Notes`: Detailed statement discrepancies and counterexample theorems.

# Normal Distribution of Lyapunov Exponents of Periodic Orbits for Expanding Circle Maps

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, theorem, and corollary of
Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, and Carlangelo Liverani,
*Normal distribution of Lyapunov exponents of periodic orbits for expanding circle maps*
(`arXiv:2511.15662`, `Normal_distribution_final.tex`), verified
unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *Normal distribution of Lyapunov exponents of periodic orbits for expanding circle maps*
- **Author(s)**: Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani
- **Copyright**: Copyright © 2025 Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15662 (`arXiv:2511.15662v2`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results

For any $C^r$ ($2 \le r \le \omega$) orientation-preserving expanding circle map
$f : \mathbb{R}/\mathbb{Z} \to \mathbb{R}/\mathbb{Z}$ of degree $K \ge 2$ that is not
$C^r$-conjugate to the linear multiplication map $x \mapsto K x \pmod 1$, the main theorem
(`Papers.arxiv_2511_15662.main_theorem`) establishes quantitative Berry--Esseen convergence:
there exist $\sigma > 0$ and $C > 0$ such that for every integer $n \ge 1$ and all
$a, b \in \mathbb{R} \cup \{+\infty\}$ with $a < b$,

$$\left| \mathbb{P}\left(\frac{(\chi_n - \overline{\chi})\sqrt{n}}{\sigma} \in [a, b]\right) - \frac{1}{\sqrt{2\pi}} \int_a^b \exp\left(-\frac{x^2}{2}\right)\,\mathrm{d}x \right| \le \frac{C}{\sqrt[4]{n}}.$$

All supporting analytical and dynamical foundations—topological conjugacy and the unique measure
of maximal entropy, Ruelle transfer-operator spectral decomposition in $C^1(\mathbb{T}, \mathbb{C})$,
coboundary rigidity and the Shub--Sullivan $C^2 \to C^r$ conjugacy regularity bootstrap, analytic
perturbation theory of the twisted transfer operator $\hat{\mathcal{L}}_t$, and Esseen's
Fourier-analytic smoothing inequality—are proved constructively from Mathlib and TauCeti under
standard Lean axioms. Figure 1 in the preprint (`SinCos30.png`, `Blaschke30.png`) presents
numerical histogram illustrations for period $30$; the analytic example from Figure 1(A) is
formally instantiated via `Papers.arxiv_2511_15662.main_theorem_sinCosExpandingMap`, confirming
joint satisfiability of all main-theorem hypotheses for every $r \ge 2$.

## Module Map

- [Papers/arxiv_2511_15662.lean](Papers/arxiv_2511_15662/) — root export importing all modules below.
- [Defs.lean](Papers/arxiv_2511_15662/Defs.lean) — observable $h = \ln f'$, periodic points $\mathrm{Fix}(f^n)$, periodic
  Lyapunov exponent $\chi_n$, empirical measure and expectation, centered variable $\hat{\chi}_n$,
  empirical CDF $F_n$, characteristic function $\Psi_n$, and error $\mathcal{E}$.
- [Partition.lean](Papers/arxiv_2511_15662/Partition.lean) — full-circle preimage partition $\mathbb{P}_n^* = \mathbb{P}_n \sqcup \{\mathfrak{p}^*\}$,
  exact count $|\mathrm{Fix}(f^n)| = K^n - 1$, inverse branches $\varphi_{\mathfrak{p}}$, and
  exponential contraction along periodic orbits.
- [Average.lean](Papers/arxiv_2511_15662/Average.lean) — `lem_E_chi_n`,
  `lem_spectral_decomposition`, and
  `cor_centered_expectation`.
- [Variance.lean](Papers/arxiv_2511_15662/Variance.lean) — Green--Kubo asymptotic variance $\sigma > 0$ (`sigma_pos`),
  variance expansions (`eq_var2`, `eq_var3`, `eq_var4`, `eq_var5`), and `lem_variance`.
- [Characteristic.lean](Papers/arxiv_2511_15662/Characteristic.lean) — quadratic Taylor approximation
  `norm_empiricalCharFun_sub_quadratic_le`, near-zero integral bound $I_1$
  `integral_Ioc_charFunError_div_near_zero_le`, twisted transfer-operator
  comparison `charFunError_le_twistedTransferOp_add`, and spectral tail integral
  bound $I_2$ (`exists_cutoff_integral_Ioc_charFunError_div_far_le`,
  `exists_cutoff_integral_charFunError_div_le`).
- [MainTheorem.lean](Papers/arxiv_2511_15662/MainTheorem.lean) — `abs_empiricalCdf_sub_gaussianCdf_le`,
  `abs_standardizedMeasure_Iio_sub_gaussianCdf_le`, `main_theorem_ereal`,
  `main_theorem_with_sigma`, `main_theorem` (`theoremM`), `main_theorem_real`, and
  `main_theorem_sinCosExpandingMap`.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2511_15662'
```

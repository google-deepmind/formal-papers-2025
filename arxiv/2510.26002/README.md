# Weighted CKP Inequalities Involving Rényi Divergence Powers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sergey G. Bobkov and Devraj Duggal**, *"Weighted CKP Inequalities Involving Rényi Divergence Powers"*, `arXiv:2510.26002v1`, verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`), along with the corresponding amended theorems and compiling counterexample declarations in `namespace Papers.arxiv_2510_26002` (all verified under standard Lean axioms).

---

### 1. Corollary 6.2, Equation `(6.3)` (`Weighted_CKP_inequalities.tex`, lines 825–841)

- **Printed statement**: For a measurable function $g : E \to \mathbb{R}$ on a probability space $(E, \mu)$ with $\mu\{g \ge 0\} > 0$ and $g_+ \in L^\beta(\mu)$ ($\alpha > 1$, $\beta = \alpha/(\alpha - 1)$), the optimal constant $K = K(g)$ in
  $$\int f g\,d\mu \le K \int f^\alpha\,d\mu$$
  over all probability densities $f$ with respect to $\mu$ for which $\int f g\,d\mu$ exists is stated in `(6.3)` to satisfy
  $$\frac{1}{e\alpha}\left(\frac{1}{\mu\{g \ge 0\}} \int_{g \ge 0} g^\beta\,d\mu\right)^{1/\beta} \le K \le \left(\frac{1}{\mu\{g \ge 0\}} \int_{g \ge 0} g^\beta\,d\mu\right)^{1/\beta}.$$
- **Mathematical analysis**: Let $A = \{x \in E : g(x) \ge 0\}$ with $p = \mu(A) \in (0, 1]$ and normalized restriction $\mu_A = p^{-1}\mu|_A$. A $\mu$-probability density $f$ supported on $A$ corresponds to the $\mu_A$-probability density $h = p f|_A$, for which
  $$\int_A f g\,d\mu = \int_A h g\,d\mu_A, \qquad \int_A f^\alpha\,d\mu = p^{1 - \alpha} \int_A h^\alpha\,d\mu_A.$$
  Consequently, $K_{\mathrm{opt}}(g, \mu) = p^{\alpha - 1} K_{\mathrm{opt}}(g|_A, \mu_A)$. Applying Proposition 6.1 `(6.2)` to $(g|_A, \mu_A)$ introduces an additional factor $p^{\alpha - 1} = \mu\{g \ge 0\}^{\alpha - 1}$ (and $p^{\alpha - 1 - 1/\beta} = p^{\alpha - 2 + 1/\alpha}$ relative to $\|g_+\|_{L^\beta(\mu)}$):
  $$\frac{\mu\{g \ge 0\}^{\alpha - 1}}{e\alpha}\left(\frac{1}{\mu\{g \ge 0\}} \int_{g \ge 0} g^\beta\,d\mu\right)^{1/\beta} \le K_{\mathrm{opt}}(g, \mu) \le \|g_+\|_{L^\beta(\mu)} \le \left(\frac{1}{\mu\{g \ge 0\}} \int_{g \ge 0} g^\beta\,d\mu\right)^{1/\beta}.$$
  When $\mu\{g \ge 0\} < 1$, the unscaled lower bound in `(6.3)` can exceed $\|g_+\|_{L^\beta(\mu)}$ (and hence exceed $K_{\mathrm{opt}}$). For instance, on $([0, 1], \mathrm{Leb}|_{[0,1]})$ at $\alpha = \beta = 2$ with $g = \mathbf{1}_{[0, p]} - \mathbf{1}_{(p, 1]}$ and $0 < p < (2e)^{-2}$, we have $K_{\mathrm{opt}} \le \|g_+\|_2 = \sqrt{p}$, whereas the printed lower bound equals $(2e)^{-1} > \sqrt{p}$.
- **Lean declarations (`Papers/arxiv_2510_26002/HolderDensityGeneral.lean`)**:
  - Amended theorem: `Papers.arxiv_2510_26002.sInf_isHolderDensityConst_bounds_posPart`
  - Counterexample to printed `(6.3)`: `Papers.arxiv_2510_26002.counterexample_cor62_printed_lower_bound`

---

### 2. Section 7 Remark, Equation `(7.2)` (`Weighted_CKP_inequalities.tex`, lines 965–970)

- **Printed statement**: Applying Corollary 6.2 with $K = 1$ to $\tilde{g} = 1 + (\alpha - 1)g$ when $\int g\,d\nu \le T_\alpha(\nu \Vert \mu)$ holds for all $\nu \ll \mu$, Remark `(7.2)` states the necessary upper moment bound
  $$\int \big(1 + (\alpha - 1)g\big)_+^\beta\,d\mu \le (e\alpha)^\beta.$$
- **Mathematical analysis**: Because Remark `(7.2)` substitutes $K = 1$ directly into the unscaled lower bound `(6.3)` of Corollary 6.2 for $\tilde{g} = 1 + (\alpha - 1)g$, it inherits the omitted factor $p^{\alpha - 1}$ where $p = \mu\{1 + (\alpha - 1)g \ge 0\}$. Using the repaired lower bound from Corollary 6.2 yields $(e\alpha)^{-1} p^{\alpha - 1 - 1/\beta} \|\tilde{g}_+\|_{L^\beta(\mu)} \le 1$; raising both sides to the $\beta$-th power and noting $(\alpha - 1)\beta - 1 = \alpha - 1$ gives the sharp scaled moment bound
  $$\mu\{1 + (\alpha - 1)g \ge 0\}^{\alpha - 1} \int \big(1 + (\alpha - 1)g\big)_+^\beta\,d\mu \le (e\alpha)^\beta.$$
  At $\alpha = \beta = 2$ on a two-point probability space $\mu = p\delta_1 + (1 - p)\delta_0$ ($0 < p < 1$), taking $1 + g(1) = p^{-1}$ (i.e., $g(1) = p^{-1} - 1$) and $1 + g(0) \le -p^{-1}$ gives, for any $\mu$-probability density $f$ with $a = p f(1) \in [0, 1]$ and $(1 - p) f(0) = 1 - a \ge 0$,
  $$\int f(1 + g)\,d\mu = p f(1)\big(1 + g(1)\big) + (1 - p) f(0)\big(1 + g(0)\big) \le p^{-1}(2a - 1) \le p^{-1} a^2 = p f(1)^2 \le \int f^2\,d\mu$$
  (since $a^2 - 2a + 1 = (a - 1)^2 \ge 0$), so $\int g\,d\nu \le T_2(\nu \Vert \mu)$ for all $\nu \ll \mu$. Meanwhile $\int (1 + g)_+^2\,d\mu = p \cdot p^{-2} = p^{-1}$ can be made arbitrarily large as $p \downarrow 0$ (in particular exceeding $(2e)^2 = 4e^2$, as verified via Theorem 4.2 at $p = 1/100$, $g(1) = 99$, $g(0) = -10000$ in `counterexample_remark_eq_7_2`, where $\int (1 + g)_+^2\,d\mu = 100 > 4e^2$).
- **Lean declarations (`Papers/arxiv_2510_26002/Linearization.lean`)**:
  - Amended theorem: `Papers.arxiv_2510_26002.repaired_remark_eq_7_2`
  - Counterexample to printed `(7.2)`: `Papers.arxiv_2510_26002.counterexample_remark_eq_7_2`

---

### 3. Section 3, Corollary 3.2 (`Weighted_CKP_inequalities.tex`, lines 440–446)

- **Printed statement**: For $\alpha > 1$, $\beta = \alpha/(\alpha - 1)$, $\beta^* = \max(\beta, 2)$, and $p \ge 1$, Corollary 3.2 states
  $$W_p(\mu, \nu) \le C_\beta^{1/p}\, M_{(2\beta^* - 2)p}\, T_\alpha(\nu \Vert \mu)^{\frac{1}{2p}}$$
  with $C_\beta = 2$ for $\alpha \ge 2$ and $C_\beta = 16\beta^\beta$ for $1 < \alpha < 2$.
- **Mathematical analysis**: Combining the Bolley–Villani bound `(3.5)`,
  $$W_p^p(\mu, \nu) \le 2^{p - 1} \|\rho(\cdot, x_0)^p (\nu - \mu)\|_{\mathrm{TV}},$$
  with Theorem 2.2 applied to $w(x) = \rho(x, x_0)^p$ (which has $\|w\|_{2\beta^* - 2} = M_{(2\beta^* - 2)p}^p$ and leading constant $C_\beta^{\mathrm{Thm\,2.2}} = 2$ for $\alpha \ge 2$ and $4\beta^\beta$ for $1 < \alpha < 2$) yields
  $$W_p^p(\mu, \nu) \le 2^{p - 1} C_\beta^{\mathrm{Thm\,2.2}}\, M_{(2\beta^* - 2)p}^p \sqrt{T_\alpha(\nu \Vert \mu)}.$$
  Taking $p$-th roots gives the leading factor $(2^{p - 1} C_\beta^{\mathrm{Thm\,2.2}})^{1/p}$, which equals:
  - $(2^p)^{1/p} = 2$ (rather than $2^{1/p}$) when $\alpha \ge 2$, and
  - $(2^{p + 1}\beta^\beta)^{1/p}$ (which is $\le (16\beta^\beta)^{1/p}$ for $1 \le p \le 3$, but strictly larger for $p > 3$) when $1 < \alpha < 2$.

  On $\mathbb{R}$ with $x_0 = 0$, $\mu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$, and $\nu = \delta_1$, every moment $M_q(\mu, 0) = 1$ and $W_p(\mu, \nu) = 2^{(p - 1)/p}$:
  1. At $\alpha = 2$ and $p = 3$: $T_2(\nu \Vert \mu) = 1$ and $W_3(\mu, \nu) = 4^{1/3} > 2^{1/3}$, giving a counterexample to $C_\beta^{1/p} = 2^{1/p}$ for $\alpha \ge 2$.
  2. At $\alpha = 3/2$ ($\beta = 3$) and $p = 10$: $T_{3/2}(\nu \Vert \mu) = 2(\sqrt{2} - 1) < 1$ and $W_{10}(\mu, \nu) = 512^{1/10} > 432^{1/10} \ge (16 \cdot 3^3)^{1/10} T_{3/2}(\nu \Vert \mu)^{1/20}$, giving a counterexample to $C_\beta = 16\beta^\beta$ for $1 < \alpha < 2$ when $p > 3$.
- **Lean declarations (`Papers/arxiv_2510_26002/TransportEntropy.lean` and `Papers/arxiv_2510_26002/TransportEntropyWitness.lean`)**:
  - Amended theorems: `Papers.arxiv_2510_26002.transportCkpLpConst`, `Papers.arxiv_2510_26002.wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv`, `Papers.arxiv_2510_26002.toReal_wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv`, `Papers.arxiv_2510_26002.toReal_wassersteinEDist_le_two_mul_tsallisDiv_of_two_le`, and `Papers.arxiv_2510_26002.toReal_wassersteinEDist_le_printed_of_lt_two_of_le_three`
  - Counterexamples to printed Corollary 3.2: `Papers.arxiv_2510_26002.counterexample_cor32_printed_two_le` and `Papers.arxiv_2510_26002.counterexample_cor32_printed_lt_two`

## Source & Attribution

- **Title**: *Weighted CKP Inequalities Involving Rényi Divergence Powers*
- **Author(s)**: Sergey G. Bobkov, Devraj Duggal
- **Copyright**: Copyright © 2025 Sergey G. Bobkov, Devraj Duggal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26002 (`arXiv:2510.26002v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2510_26002` and formalize Sections 1–11 of `arXiv:2510.26002v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

Canonical shared carriers reused from `Mathlib`, `TauCeti`, and `PaperLib` include:
- `InformationTheory.hellingerIntegral`, `InformationTheory.renyiDiv`, `InformationTheory.klDiv`, `InformationTheory.chiSqDiv`, and `InformationTheory.IsProbDensity`
- `MeasureTheory.efVariationDist` and `MeasureTheory.fVariationDist` for weighted total variation distances $\|w(\nu - \mu)\|_{\mathrm{TV}}$
- `TauCeti.wassersteinEDist` and `TauCeti.HasFiniteMoment` for $p$-Wasserstein distances $W_p(\mu, \nu)$ and finite metric moments
- `MeasureTheory.MemLp`, `MeasureTheory.eLpNorm`, and `ProbabilityTheory.variance`

Three statement discrepancies in `arXiv:2510.26002v1` (in Corollary 6.2 `(6.3)`, the Section 7 Remark `(7.2)`, and Corollary 3.2) are documented in `## Formalization Notes`; in each case both the sharp amended theorem and a compiling counterexample to the printed inequality on genuine probability spaces are formalized.

## Module Map

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_26002/ERealIntegral.lean` | Sections 2, 4, 6 | Conjugate exponents `renyiConj` ($\beta = \alpha/(\alpha-1)$) and `renyiConjStar` ($\beta^* = \max(\beta, 2)$); semi-bounded `EReal` integration (`HasERealIntegral`, `erealIntegral`) |
| `Papers/arxiv_2510_26002/PosPartMoment.lean` | Sections 4, 5, 6 | Positive-part moment function $c \mapsto \int (g - c)_+^{\beta - 1}\,d\mu$, continuity/strict monotonicity, unique threshold existence (`existsUnique_posPartMoment_eq`) |
| `Papers/arxiv_2510_26002/HolderDensity.lean` | Section 6 | Functional $Q f$, extremizer existence & $\mu$-a.e. uniqueness (Lemma 6.3), optimal Hölder-type density constant bounds for $g \ge 0$ (Proposition 6.1) |
| `Papers/arxiv_2510_26002/HolderDensityGeneral.lean` | Section 6 | Extension to general measurable $g$, amended Corollary 6.2 (`sInf_isHolderDensityConst_bounds_posPart`), and counterexample to printed `(6.3)` (`counterexample_cor62_printed_lower_bound`) |
| `Papers/arxiv_2510_26002/TsallisDivergence.lean` | Section 2 | Rényi divergence power $T_\alpha(\nu \Vert \mu)$ (`tsallisDiv`), Radon–Nikodym $L^\alpha$ bridge, comparisons with `renyiDiv`/`chiSqDiv`/`klDiv`, monotonicity in $\alpha$, and limit $\alpha \downarrow 1$ |
| `Papers/arxiv_2510_26002/PearsonVajda.lean` | Section 11 | Pearson–Vajda $\chi^\alpha$-distance (`pearsonVajdaDist`) and two-sided bounds against `tsallisDiv` across $1 < \alpha \le 2$ and $\alpha \ge 2$ (`(11.4)`) |
| `Papers/arxiv_2510_26002/Linearization.lean` | Sections 4, 5, 7 | Variational functional $R f$ (`renyiLinearFunctional`), unique extremizer $f^*$ (Lemmas 4.3 & 5.1), Theorems 4.1 & 4.2, repaired Remark `(7.2)` and counterexample (`counterexample_remark_eq_7_2`) |
| `Papers/arxiv_2510_26002/LinearizationBounds.lean` | Section 8 | Proposition 8.1 (`necessary_and_sufficient_isTsallisLinearBound`), $\alpha \downarrow 1$ limit and KL variational equivalence, Proposition 8.2 (`threshold_bounds_and_posPart_moment_le`) |
| `Papers/arxiv_2510_26002/QuadraticBound.lean` | Sections 2, 9, 10 | Sub-quadratic Rényi linear bounds (`IsRenyiLinearConst`), Lorentz-type tail seminorm (`eLorentzTail`, `lorentzTail`), `(2.8)`, Lemma 9.1, Corollary 9.2 (Theorem 2.3(b)), Lemma 10.1 |
| `Papers/arxiv_2510_26002/LorentzTailBound.lean` | Sections 2, 10, 11 | Theorem 2.3(a) and combined Theorem 2.3 (`sInf_isRenyiLinearConst_bounds`), Corollary 2.4, Corollary 11.1, centered $L^{2\beta^*-2}$ sharpening, and $\alpha = 2$ variance bound |
| `Papers/arxiv_2510_26002/WeightedVariation.lean` | Sections 1, 2, 11 | Pearson–Vajda moment bound `(11.3)`, Proposition 11.2 (including small/large divergence regimes), dual/density formulas for `efVariationDist`, and Theorem 2.1 |
| `Papers/arxiv_2510_26002/TransportEntropy.lean` | Sections 2, 3, 11 | Theorem 2.2, metric moments `eMetricMoment`/`metricMoment` (`(3.1)`), Bolley–Villani bound `(3.5)`, Corollary 3.1, and amended Corollary 3.2 |
| `Papers/arxiv_2510_26002/TransportEntropyDuality.lean` | Section 3 | Kantorovich–Rubinstein duality and truncation arguments proving both directions of the $W_1$ Lorentz-tail characterization `(3.2)` (`exists_isW1TsallisBound_iff_eLorentzTail_ne_top`) |
| `Papers/arxiv_2510_26002/TransportEntropyWitness.lean` | Sections 2, 3 | Concrete counterexamples to printed Corollary 3.2 (`counterexample_cor32_printed_two_le`, `counterexample_cor32_printed_lt_two`) and joint continuous atomless witness (`joint_nonvacuity_witness_CKP_transport`) |
| `Papers/arxiv_2510_26002.lean` | All | Public umbrella module re-exporting all 14 leaf modules |

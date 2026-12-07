# Proof of Admissible Weights (`arXiv:2506.18908v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hao Yu**, *"Proof of admissible weights"*, `arXiv:2506.18908v1` (2025).

## Source & Attribution

- **Title**: *Proof of admissible weights*
- **Author(s)**: Hao Yu (School of Mathematics and Statistics, Chongqing University)
- **Copyright**: Copyright © 2025 Hao Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18908 (`arXiv:2506.18908`, formalized version `arXiv:2506.18908v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, intermediate estimates, and theorems in Sections 2–4 of `arXiv:2506.18908v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Mathlib (`GroupNorm.toNormedGroup`, `MeasureTheory.eLpNorm`, `MeasureTheory.Measure.count`, `Memℓp`, `lp`), TauCeti (`TauCeti.HeisenbergGroup`), and PaperLib (`Group.WithWordDist`, `Group.HasPolynomialGrowth`) carriers. All declarations live strictly inside `namespace Papers.arxiv_2506_18908`.

The paper gives an explicit proof of Qiyu Sun's admissibility criterion for polynomial weights $w_s(x, y) = (1 + \rho_l(x, y))^s$ on countable discrete groups $G$ of polynomial growth (cf. Q. Sun, *Trans. Amer. Math. Soc.* 359(7):3099–3123, 2007, Example A.2). Two minor repairable discrepancies in `arXiv:2506.18908v1` are documented collegially under [`## Formalization Notes`](#formalization-notes) below, together with verified counterexamples and repaired statements.

## Formalization Notes

### 1. Exponent Threshold $s > (p')^{-1} d(G, \rho_l)$ in Theorem 4.1

- **Compiled source location**: `main.tex`, Section 4, Theorem 4.1 (lines 133–137), compared with lines 143 and 160 of its proof (`arXiv:2506.18908v1`).
- **Mathematical note**: The theorem statement defines $w(x, y) = (1 + \rho_l(x, y))^s$ on a countable discrete group $G$ of polynomial growth and concludes that $w$ is $(p, r)$-admissible without specifying the range of $s, p, r$ in the theorem header. Inside the proof, line 143 assumes $s \ge 0$ and line 160 introduces the strict threshold $s > \frac{1}{p'} d(G, \rho_l)$ (matching Q. Sun 2007, Example A.2, p. 3120). On infinite groups of polynomial growth, the condition $s > (p')^{-1} d(G, \rho_l)$ cannot be omitted:
  - Let $G = \mathbb{Z}$ (`Multiplicative ℤ`) with its standard word metric $\rho_l(x, y) = |x - y|$, which is countable, discrete, left-invariant, and has polynomial growth of minimal rate $d(\mathbb{Z}, \rho_l) = 1$ (`polynomialGrowthRate_multiplicative_int`).
  - Whenever $1 < p \le \infty$ (so $1 \le p' < \infty$) and $0 \le s \le 1 / p'$, $w_s(x, y) = (1 + |x - y|)^s$ is a left-invariant kernel weight on $G \times G$, yet for every kernel weight $v : G \times G \to [1, \infty)$ we have $v(0, n) w_s(0, n)^{-1} \ge (1 + n)^{-s}$ for $n \ge 0$, whose $p'$-th power dominates the harmonic term $(1 + n)^{-1}$. Thus $(v w_s^{-1})(0, \cdot) \notin \ell^{p'}(\mathbb{Z})$, violating Eq. (3.2) (`main.tex` line 111).
  - At the endpoint $p = 1$ ($p' = \infty$, $(p')^{-1} = 0$) and $s = 0$, $w_0 \equiv 1$ is a left-invariant kernel weight on $\mathbb{Z} \times \mathbb{Z}$, yet for every kernel weight $v \ge 1$ and every $\tau > 0$ the complement $\mathbb{Z} \setminus B(0, \tau)$ is nonempty, giving $b_\infty(\tau) \ge 1$ and $\inf_{\tau > 0} (a_{r'}(\tau) + b_\infty(\tau) t) \ge t$, which cannot be bounded by $D t^\theta$ for all $t \ge 1$ when $\theta \in (0, 1)$, violating Eq. (3.3) (`main.tex` lines 115–116).
  - Note also that the proof text writes $y \in G$ for $x \in G$ in Eq. (2.1) of Definition 2.3 (line 99), restricts to $0 < \rho_l(x, y) < \tau$ on line 178 (our Lean proof splits on `Metric.ball x 1`, properly including the diagonal $y = x$), prints $w^{-2}$ for $w^{-p'}$ at line 178 and $d(G, \rho_l)/2$ for $d(G, \rho_l)/p'$ at lines 192 and 210, and uses the exact exponent formula $\theta = d / (d + (s - d/p') r')$ which requires $1 < r \le \infty$; the boundary case $r = 1$ ($r' = \infty$) is proved separately with $\theta = 1/2$ in `inf_admissible_bound_polynomialWeight_of_growthBound`.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_18908.not_forall_isAdmissibleWeight_polynomialWeight_of_nonneg` (refuting the unguarded universal claim without $s > (p')^{-1} d(G, \rho_l)$).
  - `Papers.arxiv_2506_18908.counterexample_polynomialWeight_multiplicative_int_of_le` and `Papers.arxiv_2506_18908.not_isAdmissibleWeight_polynomialWeight_multiplicative_int_of_le` (for $1 < p \le \infty$ and $s \le (p')^{-1}$ on `Multiplicative ℤ`; specialized to $p = r = 2, s = 1/2$ in `not_isAdmissibleWeight_polynomialWeight_half_multiplicative_int`).
  - `Papers.arxiv_2506_18908.counterexample_polynomialWeight_zero_multiplicative_int` and `Papers.arxiv_2506_18908.not_isAdmissibleWeight_polynomialWeight_zero_multiplicative_int` (for $p = 1, s = 0$ on `Multiplicative ℤ`).
- **Repaired statements**:
  - `Papers.arxiv_2506_18908.isAdmissibleWeight_polynomialWeight`, `Papers.arxiv_2506_18908.isAdmissibleWeight_polynomialWeight_group`, `Papers.arxiv_2506_18908.isAdmissibleWeight_polynomialWeight_groupNorm`, and `Papers.arxiv_2506_18908.isAdmissibleWeight_polynomialWeight_withWordDist` prove $(p, r)$-admissibility for all $1 \le p, r \le \infty$ and $s > (p')^{-1} d(G, \rho_l)$ (using an admissible exponent $\tilde{d} \in [d(G, \rho_l), p' s)$ from the infimum Eq. (4.1) and covering $r = 1 \iff r' = \infty$ alongside the exact exponent formula `exists_isAdmissibleWeightWitness_polynomialWeight_exact_theta` for $1 < r \le \infty$).
  - `Papers.arxiv_2506_18908.isAdmissibleWeight_polynomialWeight_multiplicative_int_iff` establishes that $s > (p')^{-1}$ is both necessary and sufficient among $s \ge 0$ on `Multiplicative ℤ` for all $1 \le p, r \le \infty$, while `Papers.arxiv_2506_18908.isAdmissibleWeight_polynomialWeight_of_finite` shows that on finite spaces $(p, r)$-admissibility holds for all $s \ge 0$ (including $s = 0$).

### 2. Quasi-Submultiplicativity Constant $D = 1$ vs. $D = \max(1, 2^{s-1})$ (Eq. (3.1))

- **Compiled source location**: `main.tex`, Section 4, proof of Theorem 4.1, lines 151–157 (`arXiv:2506.18908v1`).
- **Mathematical note**: With $w(x, y) = (1 + \rho_l(x, y))^s$ and $v(x, y) = 1$, lines 151–157 assert that
  $$(1 + \rho_l(x, z) + \rho_l(z, y))^s \le (1 + \rho_l(x, z))^s + (1 + \rho_l(z, y))^s$$
  for all $x, y, z \in G$, concluding Eq. (3.1) (`main.tex` line 108) with constant $D = 1$ for all $s \ge 0$. While $D = 1$ holds for $0 \le s \le 1$ by concavity, for $s > 1$ the map $u \mapsto u^s$ is strictly convex on $[0, \infty)$: on $G = \mathbb{Z}$ (`Multiplicative ℤ`) with $s = 2$, $x = 0$, $z = 1$, and $y = 2$, one has $w_2(0, 2) = (1 + 2)^2 = 9$ whereas $w_2(0, 1) + w_2(1, 2) = (1 + 1)^2 + (1 + 1)^2 = 8 < 9$. Definition 3.1 (specifically, the quasi-submultiplicativity inequality Eq. (3.1)) only requires *some* constant $D \in (0, \infty)$, so replacing $1$ by $\max(1, 2^{s-1})$ preserves the rest of the proof unchanged.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_18908.not_polynomialWeight_two_subadditive_multiplicative_int` (at $s = 2$ on `Multiplicative ℤ`) and `Papers.arxiv_2506_18908.not_polynomialWeight_subadditive_multiplicative_int_of_one_lt` (for every $s > 1$ on `Multiplicative ℤ`).
- **Repaired statements**:
  - `Papers.arxiv_2506_18908.polynomialWeight_subadditive_of_le_one` proves the $D = 1$ inequality for $0 \le s \le 1$, and `Papers.arxiv_2506_18908.polynomialWeight_quasiSubmul` proves Eq. (3.1) with $D = \max(1, 2^{s-1})$ for all $s \ge 0$.

## Section-to-Module Mapping

| Paper section | Lean module | Main declarations |
| :--- | :--- | :--- |
| Core definitions (`main.tex` lines 72–142) | `Papers/arxiv_2506_18908/Defs.lean` | `IsGroupWeight`, `IsKernelWeight`, `IsLeftInvariant`, `leftInvariantKernel`, `polynomialWeight`, `polynomialGroupWeight`, `subExponentialWeight`, `subExponentialGroupWeight`, `IsPolynomialGrowthBound`, `HasPolynomialGrowth`, `polynomialGrowthRate`, `HeisenbergWordGroup`, `ellpNorm`, `admissibleBallTerm`, `admissibleTailTerm`, `IsAdmissibleWeightWitness`, `IsAdmissibleWeight`, `polynomialRowColBound`, `polynomialTailConst` |
| Section 2: Weight functions & length metrics (`main.tex` lines 72–92) | `Papers/arxiv_2506_18908/WeightFunctions.lean` | `IsGroupWeight.mul`, `IsGroupWeight.rpow`, `IsKernelWeight.mul`, `IsKernelWeight.rpow`, `isLeftInvariant_and_isKernelWeight_iff`, `wordLengthGroupNorm`, `isIsometricSMul_of_groupNorm`, `discreteTopology_wordLengthGroupNorm`, `normedGroupWordLengthEquiv`, `isKernelWeight_polynomialWeight`, `isKernelWeight_subExponentialWeight`, parameter sharpness checks |
| Section 2 & 4: Polynomial growth & rate (Definition 2.3, Eq. (2.1), Eq. (4.1), lines 94–102, 140–142) | `Papers/arxiv_2506_18908/PolynomialGrowth.lean` | `isPolynomialGrowthBound_iff_encard`, `HasPolynomialGrowth.countable`, `HasPolynomialGrowth.discreteTopology`, `IsometryEquiv.polynomialGrowthRate_eq`, `isPolynomialGrowthBound_iff_ball_one`, `polynomialGrowthRate_of_finite`, `polynomialGrowthRate_multiplicative_int`, `polynomialGrowthRate_heisenbergWordGroup`, `hasPolynomialGrowth_withWordDist_of_hasPolynomialGrowth`, `countable_withWordDist` |
| Section 3: $\ell^q$ norm & $(p, r)$-admissibility (Definition 3.1, Eqs. (3.1)–(3.5), lines 103–129) | `Papers/arxiv_2506_18908/LpAndAdmissibility.lean` | `ellpNorm_infty`, `ellpNorm_of_ne_zero_of_ne_top`, `ellpNorm_lt_top_iff`, `ellpNorm_eq_ofReal_norm_lp`, `ellpNorm_indicator_const_one_le`, `admissibleBallTerm_of_symm`, `admissibleTailTerm_of_symm`, `IsAdmissibleWeightWitness.memℓp_row`, `IsAdmissibleWeightWitness.memℓp_tail_row`, `IsAdmissibleWeightWitness.norm_row_add_norm_col_le` |
| Section 4: Quasi-submultiplicativity & dyadic row/col estimates (`main.tex` lines 150–185) | `Papers/arxiv_2506_18908/DyadicAndRowCol.lean` | `polynomialWeight_subadditive_of_le_one`, `polynomialWeight_quasiSubmul`, `not_polynomialWeight_two_subadditive_multiplicative_int`, `not_polynomialWeight_subadditive_multiplicative_int_of_one_lt`, `summable_polynomialWeight_rpow_compl_ball`, `tsum_polynomialWeight_rpow_compl_ball_le`, `memℓp_polynomialWeight_inv`, `row_col_ellpNorm_polynomialWeight_le` |
| Section 4: Ball/tail balance & Theorem 4.1 (`main.tex` lines 133–229) | `Papers/arxiv_2506_18908/PolynomialAdmissibility.lean` | `admissibleBallTerm_constKernelWeight_le`, `admissibleTailTerm_polynomialWeight_le`, `rpow_balance_identities`, `inf_admissible_bound_polynomialWeight_exact_theta`, `exists_isAdmissibleWeightWitness_polynomialWeight_exact_theta`, `isAdmissibleWeight_polynomialWeight`, `isAdmissibleWeight_polynomialWeight_group`, `isAdmissibleWeight_polynomialWeight_groupNorm`, `isAdmissibleWeight_polynomialWeight_withWordDist`, `isAdmissibleWeight_polynomialWeight_of_fg_isNilpotent`, `isAdmissibleWeight_polynomialWeight_of_finite` |
| Sharpness counterexamples & non-abelian witnesses | `Papers/arxiv_2506_18908/SharpnessAndWitnesses.lean` | `isAdmissibleWeight_polynomialWeight_multiplicative_int_iff`, `not_isAdmissibleWeight_polynomialWeight_multiplicative_int_of_le`, `not_isAdmissibleWeight_polynomialWeight_zero_multiplicative_int`, `not_forall_isAdmissibleWeight_polynomialWeight_of_nonneg`, `isAdmissibleWeight_polynomialWeight_heisenbergWordGroup`, `isAdmissibleWeight_polynomialWeight_three_heisenbergWordGroup`, `isAdmissibleWeight_polynomialWeight_heisenberg_groupNorm`, `isAdmissibleWeight_polynomialWeight_heisenberg_fg_isNilpotent`, `isAdmissibleWeight_polynomialWeight_unit_zero` |
| Umbrella re-export | `Papers/arxiv_2506_18908.lean` | Re-exports all modules of `Papers.arxiv_2506_18908` |

## Verification

Build, lint, module-system, and hygiene checks for this paper from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2506_18908'
```

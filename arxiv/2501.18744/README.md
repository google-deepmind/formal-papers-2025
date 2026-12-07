# Formalization of *On the $q$-factorization of power series* (`arXiv:2501.18744v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and proof-level typographical slips identified during formalization of Robert Schneider, Andrew V. Sills, and Hunter Waldron, *"On the $q$-factorization of power series"* (`arXiv:2501.18744v2`, `PowerSeriesFactorizations-Revision-2.tex`).

1. **`arXiv:2501.18744v2`, Section 2, Theorem 2.1 (`Fine`) (`PowerSeriesFactorizations-Revision-2.tex:142–146`) — Omitted Unit Constant-Term Hypothesis**:
   - **Source statement**: States $\prod_{j \ge 1} \psi_j(q^j) = \sum_{n \ge 0} q^n \sum_{\lambda \vdash n} C_1(m_1(\lambda)) C_2(m_2(\lambda)) \cdots$ for formal power series $\psi_j(q) = \sum_{k \ge 0} C_j(k) q^k$ without stating N. J. Fine's standing assumption $C_j(0) = \psi_j(0) = 1$ (*Basic Hypergeometric Series and Applications*, AMS, 1988, Theorem 2, §22.2).
   - **Discrepancy & counterexample**: Without $C_j(0) = 1$ for $j \ge 1$, the infinite product need not converge in the coefficientwise topology and finite truncations do not have constant term $1$. Taking $\psi_j(q) = 2$ in $\mathbb{R}\llbracket X \rrbracket$, the sequence $j \mapsto \psi_{j+1}(X^{j+1}) = 2$ is not multipliable (`fine_theorem_counterexample_not_multipliable`), and the $N$-fold partial product has degree-$0$ coefficient $2^N \ne 1$ for every $N \ge 1$ (`fine_theorem_counterexample_coeff_zero_ne`).
   - **Formalization**: Formalized under the sharp hypothesis `∀ j, 1 ≤ j → constantCoeff (ψ j) = 1` (`coeff_prod_expand_eq_sum_partition`, `tprod_expand_eq_genFun`).

2. **`arXiv:2501.18744v2`, Section 3, Example 3.2 (`PowerSeriesFactorizations-Revision-2.tex:170`) — Rising Factorial Value $(0)_m$ for $m \ge 1$**:
   - **Source text**: The explanatory prose writes `$(0)_m = 1$ when $m$ is a positive integer`, whereas $(0)_0 = 1$ and $(0)_m = 0 \cdot 1 \cdots (m - 1) = 0$ for every integer $m \ge 1$.
   - **Counterexample & formalization**: In `ascPochhammer_eval_zero_div_factorial`, $(0)_0 / 0! = 1$ while $(0)_m / m! = 0 \ne 1$ for every $m \ge 1$ (e.g. at $m = 1$, `(ascPochhammer ℚ 1).eval 0 / 1! = 0 ≠ 1`), which is the exact property needed to annihilate partitions with parts outside $S$ in Eq. (3.2) (`restricted_partition_from_prop1`).

3. **`arXiv:2501.18744v2`, Section 3, Example 3.6, Eq. (3.9) (`PowerSeriesFactorizations-Revision-2.tex:239–243`) — Omitted Factor $(1 + m_{2j+1})$ in $k$-Broken Diamond Product**:
   - **Source formula**: Writes
     $$r_k(n) = \sum_{\lambda \vdash n} \prod_{j=0}^{\infty} \frac{(2 + m_{2j+1})(1 + m_{2j+2})(1 + m_{(4k+2)j+(2k+1)})}{2 + m_{(4k+2)j+(2k+1)}},$$
     omitting $(1 + m_{2j+1})$ from $(3)_{m_{2j+1}} / m_{2j+1}! = (1 + m_{2j+1})(2 + m_{2j+1}) / 2$ while cancelling $(1 + m_{(4k+2)j+(2k+1)})$ at $i = (4k+2)j + (2k+1)$.
   - **Counterexample**: At $k = 1$ and $n = 1$ (unique partition $\lambda = (1)$ with $m_1 = 1$ and $m_i = 0$ for $i \ge 2$), the printed infinite product converges to $3 / 2$, whereas the $1$-broken diamond partition count of $1$ is $r_1(1) = 3$ (`broken_diamond_source_formula_counterexample`, `broken_diamond_source_formula_counterexample_tprod`).
   - **Formalization**: Formalized on the $k$-broken diamond partition count `brokenDiamondCount k n` with the corrected factor `(1 + m_{2j+1})(2 + m_{2j+1})(1 + m_{2j+2}) / (2 + m_{(4k+2)j+(2k+1)})` (`brokenDiamond_from_prop1_repaired`, `brokenDiamond_from_prop1_repaired_tprod`, and uncancelled form `brokenDiamond_from_prop1_uncancelled`).

4. **`arXiv:2501.18744v2`, Section 5, Example 5.1, Eq. (5.3) (`PowerSeriesFactorizations-Revision-2.tex:355`) — Shifted Denominator in Intermediate Reciprocal Step**:
   - **Source text**: Line 355 prints the denominator $1 + 2q + 4q^2 + 8q^3 + \cdots = (1 - 2q)^{-1}$ in place of the composition generating series $1 + q + 2q^2 + 4q^3 + \cdots = (1 - q)/(1 - 2q)$, before proceeding on line 357 with the intended reciprocal $(1 - 2q)/(1 - q) = 1 - q - q^2 - q^3 - \cdots$.
   - **Counterexample & formalization**: The reciprocal of $1 + 2X + 4X^2 + \cdots$ is $1 - 2X$, whose degree-$1$ coefficient is $-2 \ne -1$, whereas the reciprocal of $1 + \sum_{n=1}^{\infty} 2^{n-1} X^n$ has degree-$1$ coefficient $-1$ (`example_five_one_recipr_denominator_counterexample`, `inv_qFactorSeries_composition`).

5. **`arXiv:2501.18744v2`, Section 6, Proof of Theorem 6.1 (`PowerSeriesFactorizations-Revision-2.tex:450`) — Printed Substitution Exponent $z \mapsto z^{a_n} q^{-1}$**:
   - **Source text**: In substituting into $\sum_{k=0}^{\infty} (qz)^k \binom{a - 1 + k}{k}_q = (qz; q)_a^{-1}$, line 450 prints $z \mapsto z^{a_n} q^{-1}$ rather than $z \mapsto z^n q^{-1}$.
   - **Counterexample & formalization**: At $n = 1$, $a_1 = 2$, and $q = z = 1/2$, the printed substitution yields $(z^{a_1}; q)_{a_1} = 21/32 \ne 3/8 = (z^1; q)_{a_1}$ (`theorem_six_one_proof_subst_typo_counterexample`). Theorem 6.1 is proved via $z \mapsto z^n q^{-1}$ (`tprod_inv_qPochhammer_eq_mk_qAnalogCoeff`, `theorem_six_one_complex`, `theorem_six_one_real`).

6. **`arXiv:2501.18744v2`, Section 6, Theorem 6.1 (`PowerSeriesFactorizations-Revision-2.tex:423–443`) — Nonnegative Integer Exponents and Analytic Bidisc Domain**:
   - **Source statement**: Writes $a_n \ge 0$ while forming Gaussian binomial coefficients $\binom{a_i - 1 + m_i}{m_i}_q$ and finite $q$-Pochhammer symbols $(z^n; q)_{a_n}$ (cf. Section 7, Question 5, which asks whether Theorem 6.1 extends to $a_n < 0$), and defines $r_q(n)$ for $|q| < 1$.
   - **Formalization**: `qAnalogCoeff` and Theorem 6.1 explicitly type the exponent sequence as `a : ℕ → ℕ` (with `a i + m_i - 1` matching `a i - 1 + m_i` for `a i ≥ 1` while avoiding `ℕ`-subtraction truncation at `a i = 0`), proved formally in `R⟦X⟧` (`tprod_inv_qPochhammer_eq_mk_qAnalogCoeff`) and analytically on the open unit bidisc $\lVert q \rVert < 1, \lVert z \rVert < 1$ (`theorem_six_one_complex`, `theorem_six_one_real`).

## Source & Attribution

- **Title**: *On the $q$-factorization of power series*
- **Author(s)**: Robert Schneider, Andrew V. Sills, Hunter Waldron
- **Copyright**: Copyright © 2025 Robert Schneider, Andrew V. Sills, Hunter Waldron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18744 (`arXiv:2501.18744v2`, staged as `PowerSeriesFactorizations-Revision-2.tex`); DOI: https://doi.org/10.1007/s11139-025-01140-4; *Ramanujan J.* 67, 92 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers the mathematical definitions, lemmas, propositions, theorems, and examples in Sections 1–6 of Robert Schneider, Andrew V. Sills, and Hunter Waldron, *"On the $q$-factorization of power series"* (`arXiv:2501.18744v2`, compiled source `PowerSeriesFactorizations-Revision-2.tex`, matching the June 2025 *Ramanujan Journal* revision), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem` axioms and zero assumed conjectures.

- In Sections 1–5, the formal power series $q$-factorizations and recurrence/partition identities are proved polymorphically over commutative $\mathbb{Q}$-algebras and characteristic-zero fields, together with analytic evaluation on the open unit disc $|q| < 1$ over $\mathbb{R}$ and $\mathbb{C}$.
- In Section 6, the Gaussian binomial coefficients $\binom{a_i - 1 + m_i}{m_i}_q$ and finite $q$-Pochhammer factors $(z^n; q)_{a_n}$ are defined in the source (line 426; cf. Section 7, Question 5) for nonnegative integer exponents $a_n \in \mathbb{Z}_{\ge 0}$; accordingly, `qAnalogCoeff` and Theorem 6.1 are formalized for sequences `a : ℕ → ℕ` both formally in `R⟦X⟧` and analytically on the open unit bidisc $\lVert q \rVert < 1, \lVert z \rVert < 1$.
- Section 7 poses five open research questions in prose and states no theorems or assumed conjectures.

### Module Structure (`namespace Papers.arxiv_2501_18744`)

- **`Papers/arxiv_2501_18744/PowerSeriesProduct.lean`**: Formal $q$-factorization series $1 + \sum_{n=1}^{\infty} r(n) q^n$ (`qFactorSeries`), generalized binomial factors $(1 - q^m)^{-a}$ (`invOneSubXPowSeries`), formal infinite $q$-products $\prod_{n=1}^{\infty} (1 - q^n)^{-a_n}$ (`qProdSeries`) over commutative $\mathbb{Q}$-algebras, finite-cutoff stability, coefficientwise `HasProd`/`tprod` expansions, and identification with MacMahon's generating series at $a_n = n$.
- **`Papers/arxiv_2501_18744/Recurrences.lean`**: Weighted divisor sums $\sum_{d \mid j} d a_d$ (`divisorWeightedSum`), logarithmic Möbius inversion (`qLogSeries_eq_logOf_qProdSeries_iff_moebius`), Andrews' forward recurrence Eq. (1.2) (`andrews_recurrence`, `qFactorSeries_eq_qProdSeries_iff_andrews`), and Bressoud's intermediate sequence $D_m$ and reverse recurrence Eq. (1.3) (`bressoudD`, `bressoud_recurrence`, `qFactorSeries_eq_qProdSeries_iff_bressoud`).
- **`Papers/arxiv_2501_18744/AnalyticConvergence.lean`**: Absolute summability, infinite-product multipliability, and analytic convergence of $1 + \sum_{n=1}^{\infty} r(n) q^n = \prod_{n=1}^{\infty} (1 - q^n)^{-a_n}$ on the open unit disc $|q| < 1$ over $\mathbb{C}$ and $\mathbb{R}$, together with non-vacuity and fractional-exponent witnesses.
- **`Papers/arxiv_2501_18744/PropositionOne.lean`**: Sharp form of N. J. Fine's infinite-product partition expansion theorem under the unit constant-term hypothesis $C_j(0) = 1$ (`coeff_prod_expand_eq_sum_partition`, `tprod_expand_eq_genFun`), counterexamples showing failure when $C_j(0) \ne 1$, and Proposition 1.1 (`proposition_one`, `proposition_one_div_prod`, `proposition_one_toFinset`).
- **`Papers/arxiv_2501_18744/BrokenDiamond.lean`**: Andrews and Paule's (*Acta Arith.* 126 (2007), 281–294) poset partition carriers for $k$-elongated partition diamonds and $k$-broken diamond partitions (`RightElongatedDiamond`, `LeftBrokenDiamond`, `BrokenDiamondPartition`, `brokenDiamondCount`, `brokenDiamondSeries`), together with a constructive proof of their infinite-product generating series (`brokenDiamondSeries_eq_qProdSeries`).
- **`Papers/arxiv_2501_18744/PropOneApplications.lean`**: Section 3 applications of Proposition 1.1 to integer partition functions:
  - Example 3.1: unrestricted partitions $p(n)$ (`card_partition_from_prop1`).
  - Example 3.2: restricted partitions $p_S(n)$ with parts in $S \subseteq \mathbb{Z}_+$ (`restricted_partition_from_prop1`).
  - Example 3.3: overpartitions $\overline{p}(n)$ (`overpartitionSeries_eq_qProdSeries`, `overpartitionCount_from_prop1`).
  - Example 3.4: $k$-color partitions $p_k(n)$ (`kColorPartitionSeries_eq_qProdSeries`, `kColorPartition_from_prop1`).
  - Example 3.5: plane partitions $PL(n)$ (`planePartitionSeries_eq_qProdSeries`, `planePartition_from_prop1`).
  - Example 3.6: $k$-broken diamond partitions $r_k(n)$ (`brokenDiamond_from_prop1_repaired`, `brokenDiamond_from_prop1_repaired_tprod`, and counterexamples `broken_diamond_source_formula_counterexample`, `broken_diamond_source_formula_counterexample_tprod` to the omitted numerator factor in the displayed formula).
- **`Papers/arxiv_2501_18744/ReciprocalSeries.lean`**: Reciprocal power series partition formula (`recipPartitionCoeff`, `mk_recipPartitionCoeff_eq_inv`, `coeff_inv_qFactorSeries`) and Lemma 4.1 (`lemma_four_one`, `lemma_four_one_toFinset`) relating the logarithmic partition sum at degree $n$ to a convolution with reciprocal partition sums.
- **`Papers/arxiv_2501_18744/TheoremTwo.lean`**: Logarithmic differentiation bridge (`qLogSeries_logPartitionCoeff_eq_logOf_qProdSeries`) and Theorem 1.2 (`theorem_two`, `theorem_two_toFinset`) expressing the $q$-product exponents $a_n$ explicitly in terms of $r(1), \dots, r(n)$ over any characteristic-zero field.
- **`Papers/arxiv_2501_18744/ThmTwoApplications.lean`**: Section 5 applications of Theorem 1.2 to integer compositions $c(n)$ (`composition_exponents_from_thm2`, `composition_qFactorSeries_eq_qProdSeries`, OEIS A059966) and shifted Fibonacci numbers $F_{n+1}$ (`fib_exponents_from_thm2`, `fib_qFactorSeries_eq_qProdSeries`, Lucas numbers $L_d$, OEIS A006206).
- **`Papers/arxiv_2501_18744/QAnalogue.lean`**: Section 6 $q$-analogue coefficients $r_q(n)$ (`qAnalogCoeff`) for integer exponents $a_n \in \mathbb{N}$, limits as $q \to 1$ (`tendsto_qBinom_nhds_one`, `tendsto_qAnalogCoeff_nhds_one`), partition generating-series identity Eq. (6.1), and formal and analytic Theorem 6.1 (`tprod_inv_qPochhammer_eq_mk_qAnalogCoeff`, `theorem_six_one_complex`, `theorem_six_one_real`).

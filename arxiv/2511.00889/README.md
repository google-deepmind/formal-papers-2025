# Multiple Polylogarithms, a Regularisation Process and an Admissible Open Domain of Convergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2511.00889v1` (`MP-Domain.tex`).

## Formalization Notes

The notes below record two compiled-source statement discrepancies encountered while formalizing
Pawan Singh Mehta and Biswajyoti Saha, *"Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence"*, `arXiv:2511.00889v1`
(`MP-Domain.tex`), together with their Lean 4 counterexamples and
amended theorems in `namespace Papers.arxiv_2511_00889`.

---

### 1. Section 3, Lemma 1 (`MP-Domain.tex`, lines 509–516): $n_1 = 1$ at depth $r = 1$

- **Source statement**: In Section 3 (under the standing setting $r \ge 1$ and $|z_i| \le 1$, line
  454), Lemma 1 states that the family of functions
  $$\left(\frac{(s_1 - 1)_{k+1}}{(k+1)!}\frac{z_1^{n_1} \cdots z_r^{n_r}}{n_1^{s_1+k}\cdots n_r^{s_r}}\right)_{n_1 > \cdots > n_r > 0,\; k \ge 0}$$
  is normally summable on any compact subset of $U_r$.
- **Discrepancy at $r = 1, n_1 = 1$**: When $r \ge 2$, the strict ordering $n_1 > \cdots > n_r > 0$
  automatically forces $n_1 \ge r \ge 2$. When $r = 1$, however, the index condition $n_1 > 0$
  includes $n_1 = 1$. For $r = 1$, $z_1 = 1$ ($|z_1| = 1 \le 1$), and the singleton compact set
  $K = \{(2)\} \subseteq U_1 = \{s_1 \in \mathbb{C} : \operatorname{Re}(s_1) > 1\}$, the summand at
  $n_1 = 1$ equals
  $$\frac{(2 - 1)_{k+1}}{(k+1)!}\frac{1^1}{1^{2+k}} = \frac{(k+1)!}{(k+1)!} = 1$$
  for every $k \ge 0$, whose supremum norms are not summable over $k \ge 0$. (In the cited source
  B. Saha, *Manuscripta Math.* **159** (2019), Proposition 3, the summation starts at $n_1 \ge 2$.)
- **Lean counterexample and amended theorems** (`Papers/arxiv_2511_00889/OpenDomainUrz.lean`):
  - Counterexample: `Papers.arxiv_2511_00889.normal_counterexample` proves that $K = \{![2]\}$ is
    a compact subset of `domainU 1` on which the unshifted $r = 1$ family (including $n_1 = 1$) is
    not normally summable.
  - Repaired general theorem ($r \ge 1, n_1 \ge 2$):
    `Papers.arxiv_2511_00889.isNormallySummableOn_of_isCompact_domainU` proves normal summability
    on every compact subset $K \subseteq U_r$ for all $r \ge 1$ once $n_1 \ge 2$ is imposed.
  - Unmodified statement for $r \ge 2$: `Papers.arxiv_2511_00889.normal_of_two_le` proves the
    literal statement for all $r \ge 2$, since $n_1 > n_2 > 0$ implies $n_1 \ge 2$.

---

### 2. Appendix A, Main Theorem (equation (20), `MP-Domain.tex`, lines 1092–1108): Jump terms for $k \ge 3, m \ge 2$ and domain $[1, n + k - 2]$

- **Source statement**: For an integer $k \ge 2$, a primitive $k$-th root of unity $\zeta$, integers
  $m \ge 1$ and $n \ge k$, and a function $f$ on $[1, n]$ whose first $m$ derivatives are
  absolutely integrable, equation (20) writes the higher-derivative boundary sum in
  lines 1101–1102 as
  $$\langle \mathbf{v}_{1,k-1}, \mathbf{w}_{1,k-1} \rangle \sum_{i=1}^{m-1} \frac{E_{k,i}(0)}{i!}\left\{\zeta^{k-1} f^{(i)}(k-1) - \zeta^n f^{(i)}(n)\right\}.$$
- **Discrepancies**:
  1. **Interior jump discontinuities of $\widetilde{E}_{k,j}$ for $k \ge 3$ and $m \ge 2$**: In
     line 1289, the proof substitutes $\widetilde{E}_{k,j}(1^-) = \zeta^{-1} E_{k,j}(0)$ and applies
     integration by parts across $[k - 1, n]$ as if $\widetilde{E}_{k,j}(k - x)$ were continuous at
     interior integers $x \in \{k, \ldots, n - 1\}$. While for $k = 2, \zeta = -1$ the classical
     Euler symmetry $E_{2,j}(1) = -E_{2,j}(0)$ makes $\widetilde{E}_{2,j}$ continuous at integers
     for $j \ge 1$, for $k \ge 3$ one generally has $\zeta E_{k,j}(1) \ne E_{k,j}(0)$ (for example,
     $E_{3,1}(X) = X - 1$ gives $E_{3,1}(1) = 0$ and $E_{3,1}(0) = -1$). Integrating by parts on
     each unit subinterval $[i, i + 1]$ ($k - 1 \le i \le n - 1$) yields
     $$E_{k,j}(1) f^{(j)}(k - 1) - \zeta^n E_{k,j}(0) f^{(j)}(n) + \bigl(\zeta E_{k,j}(1) - E_{k,j}(0)\bigr)\sum_{i=k}^{n-1} \zeta^i f^{(j)}(i)$$
     at each order $1 \le j \le m - 1$. In concrete evaluation for $k = 3$, $\zeta = e^{2\pi i / 3}$,
     $m = 2$, $n = 4$, and $f(x) = x^2$, the left-hand side $\sum_{a=1}^3 \zeta^a a^2$ differs from
     the unadjusted right-hand side of (20).
  2. **Right-boundary evaluation interval $[1, n + k - 2]$**: Line 1098 evaluates $f(n + t)$ for
     $0 \le t \le k - 2$ and line 1100 evaluates $\Delta[f](i + n - 2)$ for $2 \le i \le k - 1$ (up
     to $f(n + k - 2)$), so for $k \ge 3$ the hypotheses on $f$ and $f'$ are needed on
     $[1, n + k - 2]$ rather than $[1, n]$.
- **Lean counterexample and amended theorems** (`Papers/arxiv_2511_00889/GeneralisedEulerBoole.lean`):
  - Counterexample: `Papers.arxiv_2511_00889.generalisedEulerBoole_literal_counterexample` proves
    that for $k = 3$, $\zeta = \exp(2\pi i / 3)$ (`IsPrimitiveRoot ζ 3`), $m = 2$, $n = 4$, and the
    smooth polynomial $f(x) = x^2$ (`ContDiff ℝ 2 f`), $\sum_{a=1}^3 \zeta^a f(a)$ is not equal to
    `literalMFormulaRHS 3 ζ 2 4 (fun j ↦ iteratedDeriv j f)`.
  - Repaired all-orders formula: `Papers.arxiv_2511_00889.generalisedEulerBoole_repaired` proves
    the exact all-orders identity on $[1, n + k - 2]$ incorporating $E_{k,j}(1) f^{(j)}(k - 1)$ and
    the interior jump sum $(\zeta E_{k,j}(1) - E_{k,j}(0)) \sum_{i=k}^{n-1} \zeta^i f^{(j)}(i)$.
  - Exact specializations: `Papers.arxiv_2511_00889.generalisedEulerBoole_first_order` proves the
    unmodified $m = 1$ formula (where the $1 \le j \le m - 1$ sum is empty), and
    `Papers.arxiv_2511_00889.eulerBoole_classical` recovers the classical $(k = 2, \zeta = -1)$
    Euler–Boole summation formula for all $m \ge 1$.
  - Downstream impact: None on Section 2 or Section 4. In
    `Papers.arxiv_2511_00889.sum_rootOfUnity_poly_log_zpow_asymptotic`
    (`Papers/arxiv_2511_00889/LogPowerSummation.lean`), the interior jump sums involve higher
    derivatives $f^{(j)}(i) = Q_j(\log i) i^{-(a+j)}$ of strictly larger decay order $a + j > a$,
    so strong induction on $A - a$ yields the exact asymptotic expansions stated in Proposition 1,
    Lemma 4, Remark 1, Proposition 3, and Theorem 3.

## Source & Attribution

- **Title**: *Multiple polylogarithms, a regularisation process and an admissible open domain of convergence*
- **Author(s)**: Pawan Singh Mehta, Biswajyoti Saha
- **Copyright**: Copyright © 2025 Pawan Singh Mehta, Biswajyoti Saha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00889 (`arXiv:2511.00889v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, remark, example, and appendix
summation formula of `arXiv:2511.00889v1` is formalized in `namespace Papers.arxiv_2511_00889`
and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no external megatheorem axioms or unproved conditional hypotheses. Two minor statement
discrepancies in Lemma 1 (at depth $r = 1, n_1 = 1$) and in the Appendix A
Generalised Euler–Boole higher-order boundary sum (Main Theorem, equation (20) for $k \ge 3,
m \ge 2$) are documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Mathematical Summary & Module Map

Reusable multivariate meromorphic continuation infrastructure (local holomorphic quotients on open
balls in complex normed spaces, algebraic and affine-pullback permanence, connectedness and
identity theorems off countable affine hyperplane arrangements, and the Riemann zeta bridge) is
developed in `PaperLib/Analysis/Complex/MultivariateMeromorphic.lean`.

The paper-specific formalization is organized across ten modules exported by
`Papers/arxiv_2511_00889.lean`:

| Module | Source Coverage (`MP-Domain.tex`, `arXiv:2511.00889v1`) | Key Declarations (`Papers.arxiv_2511_00889`) |
|:--- |:--- |:--- |
| `Defs.lean` | §1 (ll. 111–241), §3 (ll. 462–490, 630–635), §4 (ll. 832–843) | `subProd`, `deltaInd`, `qIndex`, `domainU`, `domainUz`, `qInd`, `indexSetI`, `countQ`, `prefixCountQ`, `sumA`, `domainVz`, `mplPartialSum`, `mplTailSum`, `mplSeries`, `mplDerivPartialSum`, `mplDerivSeries`, `domainU_subset_domainUz`, `domainUz_subset_domainVz`, `domainUz_eq_domainU_iff`, `domainVz_eq_domainU_iff`, `domainUz_ssubset_domainVz_one_neg_one` |
| `TranslationIdentities.lean` | §1 (l. 257), §3 Lemma 3 (ll. 538–646) | `hasSum_sub_cpow_ascPochhammer`, `trans_tail_finOne`, `trans_tail_succ`, `trans_tail_gen_finOne`, `trans_tail_gen_succ`, `summable_norm_mplTerm_of_mem_domainU`, `whole_trans_finOne`, `whole_trans_succ` |
| `OpenDomainUrz.lean` | §1 (ll. 91–110, 129–130), §3 Def. 4, Lemmas 1–2 | `supNorm`, `IsNormallySummableOn`, `normal_counterexample`, `isNormallySummableOn_of_isCompact_domainU`, `normal_of_two_le`, `minShiftDomainU`, `tail_normal`, `tail_normal_tailSum`, `analyticOnNhd_mplSeries_domainU`, `not_convergent_mplPartialSum_finOne_of_re_lt_zero` |
| `BigDomProof.lean` | §1 Theorem 2 (ll. 169–203, eq. (4)), §3 Prop. 2, Cor. 1 | `cor_lem`, `prop_Urz`, `tendsto_mplPartialSum_mplSeries_of_mem_domainUz`, `differentiableOn_mplSeries_domainUz`, `analyticOnNhd_mplSeries_domainUz`, `tendsto_mplPartialSum_one_neg_one_zeta`, `not_convergent_mplPartialSum_neg_one_one_one_zero`, `mplPartialSum_one_neg_one_two_neg_one_asymptotic` |
| `MeromorphicExtension.lean` | §1 Theorem 1 (ll. 136–158, 171–173) | `unitPrefixFinset`, `unitPrefixEnum`, `polesMalfSingularSet`, `polesMalfSingularSet_eq`, `disjoint_domainUz_polesMalfSingularSet`, `poles_malf`, `poles_malf_unique`, `entire_extension_neg_one_one_and_divergent_at_one_zero` |
| `GeneralisedEulerBoole.lean` | Appendix A (Main Theorem, eq. (20), ll. 1037–1307) | `genEulerPoly`, `genEulerPowerSeries`, `sum_rescale_exp_mul_genEulerPowerSeries`, `periodicGenEuler`, `strodtOp`, `strodtKernel`, `generalisedEulerBoole_repaired`, `generalisedEulerBoole_first_order`, `eulerBoole_classical`, `generalisedEulerBoole_literal_counterexample` |
| `AsymptoticScale.lean` | §2 Defs. 1–2, Example 1 (ll. 296–382) | `rootMonoidS`, `lexExpSetS`, `lexExpEquivRootMonoid`, `coeffAlg`, `coeffBasisB`, `coeffAlg_bounded`, `coeffAlg_eq_zero_of_tendsto_zero`, `scaleE`, `IsAsympExpansion`, `HasAsympExpansion`, `IsAsympExpansion.unique`, `asympOrder`, `regVal`, `regVal_eq_of_tendsto`, `example_negOne_sum`, `example_negOne_log_asymptotic` |
| `LogPowerSummation.lean` | §2 Prop. 1 Cases 1–3, §4 single-variable summation asymptotics | `evalLogZpow`, `derivPolyOp`, `iterDerivPoly`, `antiderivPoly`, `sum_isLittleO_rpow_asymptotic`, `sum_one_poly_log_zpow_asymptotic`, `sum_rootOfUnity_poly_log_zpow_asymptotic` |
| `RegularisationProcess.lean` | §1 (ll. 261–263), §2 Prop. 1, Theorem 4, Def. 3 (ll. 374–452) | `HasAsympExpansion.partialSum`, `hasAsympExpansion_example_negOne_log`, `regVal_example_negOne_log`, `hasAsympExpansion_mplDerivPartialSum`, `mplDerivPartialSum_nonneg_pow_asymptotic`, `multipleStieltjesConstant`, `multipleStieltjesConstant_eq_mplDerivSeries_of_convergent` |
| `AdmissibleDomainVrz.lean` | §1 Theorem 3, §4 Lemma 4, Remarks 1–2, Prop. 3, Example 2 (ll. 783–936) | `le_asympOrder_sum_rootMonoid_ne_one`, `sum_rootMonoid_ne_one_asymptotic`, `le_asympOrder_sum_poly_log_zpow`, `sum_poly_log_zpow_asymptotic`, `mplDerivPartialSum_extension_asymptotic`, `le_asympOrder_mplDerivPartialSum`, `tendsto_mplDerivPartialSum_of_int_mem_domainVz`, `tendsto_mplPartialSum_of_int_mem_domainVz`, `mplPartialSum_one_neg_one_two_neg_two_asymptotic` |

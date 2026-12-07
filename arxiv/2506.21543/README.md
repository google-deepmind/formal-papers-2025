# Detecting weighted hidden cliques (`arXiv:2506.21543v2`, draft 2026-05-28)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five discrepancies identified while formalizing *Detecting weighted hidden cliques* (`arxiv_draft_May28_2026.tex`, `arXiv:2506.21543v2`, draft 2026-05-28). Every discrepancy below is accompanied by a compiling Lean 4 counterexample on genuine probability measures on `ℝ` in [`ErrataWitnesses.lean`](Papers/arxiv_2506_21543/ErrataWitnesses.lean), proved under standard Lean axioms.

---

### 1. Converse threshold constant in Theorem 3.4(b) when $1 < \rho < 2$

- **Source location**: Section 3.1 (Theorem 3.4(b), `arxiv_draft_May28_2026.tex:235-242`) and Section 4.4 (`arxiv_draft_May28_2026.tex:418`).
- **Source statement**: For $Q \ll P$ with $\rho := 1 + \chi^2(Q \Vert P) < \infty$, if
  $$k_n \le \lfloor 2\log_\rho n - 2\log_\rho \log_\rho n - 1 + 2\log_\rho e - \varepsilon \rfloor,$$
  then $\lim_{n \to \infty} R(T^*) = 1$.
- **Note**: In Section 4.4, the paper cites Bollobás (1998), where the clique-number threshold was stated for $\rho = 2$ (classical Erdős–Rényi graphs). For general $\rho > 1$, the second-moment ratio $\frac{\binom{k}{i}\binom{n-k}{k-i}}{\binom{n}{k}} \rho^{\binom{i}{2}}$ at the upper endpoint $i = k$ behaves like $\bigl(\frac{e n}{2 \log_\rho n}\bigr)^k \rho^{-\binom{k}{2}}$, whose critical value has constant term $+ 1 - 2\log_\rho 2$ rather than $-1$. When $\rho \ge 2$, we have $\log_\rho 2 \le 1$ and hence $+ 1 - 2\log_\rho 2 \ge -1$, so the stated $-1$ bound holds. When $1 < \rho < 2$, however, $+ 1 - 2\log_\rho 2 < -1$, and detection becomes possible already below the $-1$ threshold.
- **Lean counterexample**: [`erratum_thm34b_counterexample`](Papers/arxiv_2506_21543/ErrataWitnesses.lean) constructs $P = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$ and $Q = \delta_1$, which satisfy $Q \ll P$, $P \neq Q$, and $\rho = 1 + \chi^2(Q \Vert P) = 4/3 \in (1, 2)$. Taking $\varepsilon = 1/2$ and $k_n = \lfloor 2\log_\rho n - 2\log_\rho \log_\rho n - 1 + 2\log_\rho e - \varepsilon \rfloor$ gives $k_n \sim 2\log_\rho n > \frac{7}{4}\log_\rho n$ with $\rho^{7/4} < 7/4$, so a clique-indicator test has Type II error $0$ and Type I error bounded by $\binom{n}{k_n}(3/4)^{\binom{k_n}{2}} \to 0$. Thus $R(T^*) \to 0$ rather than $1$.
- **Resolution in formalization**: `InformationLimits.lean` proves `tendsto_testRisk_optimalTest_eq_one_of_le` for all $\rho > 1$ using the sharp constant $+ 1 - 2\log_\rho 2$, and proves `tendsto_testRisk_optimalTest_eq_one_of_two_le_rho` recovering the literal $-1$ threshold whenever $2 \le \rho$.

---

### 2. Existence of a separating interval from $\neg Q \ll P$ in Section 4.6

- **Source location**: Section 4.6 (proof of Theorem 3.7, `arxiv_draft_May28_2026.tex:436,486`).
- **Source statement**: The proof opens with the claim that if $Q$ is not absolutely continuous with respect to $P$, then there exists an interval $I \subset \mathbb{R}$ such that $P(I) = 0$ and $Q(I) > 0$.
- **Note**: Non-absolute continuity ($\neg Q \ll P$) guarantees a measurable set $A \subset \mathbb{R}$ with $P(A) = 0 < Q(A)$, but not necessarily an interval (or order-connected set) $I$: whenever $P$ gives positive mass to every rational number and $Q$ is continuous (atomless), every non-empty non-singleton interval has strictly positive $P$-measure, while every singleton has $Q$-measure $0$.
- **Lean counterexample**: [`erratum_unknownNonAC_separating_interval`](Papers/arxiv_2506_21543/ErrataWitnesses.lean) takes $P = \sum_{m=0}^\infty 2^{-(m+1)} \delta_{q_m}$ over an enumeration of $\mathbb{Q}$ and $Q = \mathrm{Unif}(0, 1)$. Then $Q(\mathbb{Q}) = 0$ while $P(\mathbb{Q}^c) = 0$, so $\neg Q \ll P$, yet every order-connected set $I \subseteq \mathbb{R}$ with $P(I) = 0$ is a subsingleton and therefore satisfies $Q(I) = 0$.
- **Resolution in formalization**: The optimal-risk theorem `tendsto_testRisk_optimalTest_of_not_absolutelyContinuous` in `RiskAndLikelihood.lean` requires only $\neg Q \ll P$ and $k_n \to \infty$ (proved using a measurable separating set $A$, without needing $k_n \le n/2$). For the constructive polynomial-time interval scan test `intervalScanTest` in `UnknownNonAC.lean`, `tendsto_testRisk_intervalScanTest` and `tendsto_testRisk_optimalTest_of_exists_ordConnected` explicitly take the hypothesis `∃ I : Set ℝ, I.OrdConnected ∧ P I = 0 ∧ 0 < Q.real I`.

---

### 3. Omitted subset factor and union bound in the Section 4.6 permutation count

- **Source location**: Section 4.6 (proof of Theorem 3.7, `arxiv_draft_May28_2026.tex:467-479`).
- **Source statement**: For a fixed representative interval $I \in \mathcal{I}$ containing $m \in [k, \binom{k}{2}]$ observed edge weights out of $N = \binom{n}{2}$, the proof states that the proportion of permutations $\Pi$ satisfying $\sum_{e \in E(S)} \mathbf{1}_{\{X_{\Pi(e)} \in I\}} \ge k$ and $\sum_{e \notin E(S)} \mathbf{1}_{\{X_{\Pi(e)} \in I\}} = 0$ is at most $\frac{(N - m)!\,m!}{N!} \le \binom{N}{k}^{-1}$, and multiplies by $n^4 \binom{n}{k}$ to bound the Type I error.
- **Note**: Placing all $m$ weights inside $E(S)$ allows choosing any $m$-edge subset of $E(S)$, so the exact permutation proportion is $\binom{\binom{k}{2}}{m}\frac{(N-m)!\,m!}{N!} = \binom{\binom{k}{2}}{m} / \binom{N}{m}$ rather than $\frac{(N-m)!\,m!}{N!}$. Moreover, restoring the missing factor $\binom{\binom{k}{2}}{m}$ reveals an overcount in the naive union bound over all $\binom{n}{k}$ subsets $S$: when $k = n/2$ and $m = k$, $\binom{n}{n/2} = \Theta(2^n / \sqrt{n})$ while $\binom{\binom{n/2}{2}}{n/2} / \binom{\binom{n}{2}}{n/2} = \Theta(2^{-n})$, so $n^4 \binom{n}{k} \binom{\binom{k}{2}}{k} / \binom{\binom{n}{2}}{k} = \Theta(n^{7/2}) \to \infty$ because $k$-edge sets supported on fewer than $k$ vertices belong to $E(S)$ for many $k$-sets $S$.
- **Lean counterexample**: [`erratum_perm_counting_counterexample`](Papers/arxiv_2506_21543/ErrataWitnesses.lean) evaluates the exact proportion at $n = 6$, $k = 4$, $m = 4$ on $E(S)$ with $|E(S)| = \binom{4}{2} = 6$ and $N = \binom{6}{2} = 15$: the proportion of permutations mapping a $4$-edge set into $E(S)$ is $\binom{6}{4}/\binom{15}{4} = 15/1365 = 1/91$, strictly exceeding $\frac{(15-4)!\,4!}{15!} = 1/1365$.
- **Resolution in formalization**: `tendsto_typeI_intervalScanTest` in `UnknownNonAC.lean` bypasses both issues by analyzing `intervalScanTest` directly through the vertex-support size $v \le k$ of $k$-edge subsets of $E(S)$ and splitting the analysis into the regimes $k \le n/6$ and $n/6 < k \le n/2$, obtaining unconditional Type I error convergence to $0$ for every probability measure $P$ on `ℝ`.

---

### 4. Binomial lower-tail step in Section 4.6

- **Source location**: Section 4.6 (proof of Theorem 3.7, `arxiv_draft_May28_2026.tex:487-494`).
- **Source statement**: Choosing $n$ sufficiently large so that $Q(I) \ge 1/k$, the Type II error bound writes
  $$\mathbb{P}_1\Bigl(\mathrm{Bin}\Bigl(\binom{k}{2}, \frac{1}{k}\Bigr) < k\Bigr) \le \exp\Bigl(-\frac{k-1}{4}\Bigl(1 - \frac{2k}{k-1}\Bigr)^2\Bigr) \to 0.$$
- **Note**: The distribution $\mathrm{Bin}\bigl(\binom{k}{2}, \frac{1}{k}\bigr)$ has mean $\binom{k}{2}\cdot\frac{1}{k} = \frac{k-1}{2} < k$. Since $k$ lies above the mean (by $(k+1)/2$), the event $\{\mathrm{Bin}(\binom{k}{2}, 1/k) < k\}$ is not a lower tail; its probability is strictly greater than $1/2$ for every $k \ge 1$ and converges to $1$ rather than $0$ as $k \to \infty$. In addition, substituting $p = 1/k$ into the lower-tail multiplicative Chernoff inequality requires the threshold to be at most the mean.
- **Lean counterexample**: [`erratum_binomial_lower_tail_counterexample`](Papers/arxiv_2506_21543/ErrataWitnesses.lean) proves:
  1. At $k = 4$, $\mathbb{P}(\mathrm{Bin}(6, 1/4) < 4) = 1971/2048 > \exp(-(3/4)(1 - 8/3)^2)$.
  2. For all $k \ge 1$, $\mathbb{P}(\mathrm{Bin}(\binom{k}{2}, 1/k) < k) > 1/2$.
  3. $\lim_{k \to \infty} \mathbb{P}(\mathrm{Bin}(\binom{k}{2}, 1/k) < k) = 1$.
- **Resolution in formalization**: `tendsto_testRisk_intervalScanTest` in `UnknownNonAC.lean` uses the fixed positive probability $q_0 = Q(I) > 0$ (which is independent of $k$), so once $k$ is sufficiently large, the Binomial mean $\binom{k}{2} q_0$ strictly exceeds $2k$ and Hoeffding's inequality gives exponential decay $\exp(-(q_0^2/2)\binom{k}{2}) \to 0$.

---

### 5. Missing density weight $p(x)$ in Appendix A.2 $\chi^2$-divergence definition

- **Source location**: Appendix A.2 (Definition A.1, divergence measures, `arxiv_draft_May28_2026.tex:635`).
- **Source statement**: For $Q \ll P$ with densities $p, q$ with respect to a common dominating measure $\mu$, the definition displays
  $$\chi^2(Q \Vert P) = \int \Bigl(\frac{q(x)}{p(x)} - 1\Bigr)^2 \, \mu(dx).$$
- **Note**: The integrand omits the reference density factor $p(x)$. Without $p(x)\,\mu(dx)$ (i.e., integration against $P$), the integral depends on the scaling of the dominating measure $\mu$, disagrees with the standard Pearson $\chi^2$-divergence $\chi^2(Q \Vert P) = \int \bigl(\frac{q(x)}{p(x)} - 1\bigr)^2 p(x)\,\mu(dx)$, and need not satisfy either Proposition A.1(b) ($\mathrm{KL}(Q \Vert P) \le \log(1 + \chi^2(Q \Vert P)) \le \chi^2(Q \Vert P)$) or the identity $\mathbb{E}_0[(q(X)/p(X))^2] = \chi^2(Q \Vert P) + 1$ used in Section 4.4.
- **Lean counterexample**: [`erratum_chisq_defn_discrepancy`](Papers/arxiv_2506_21543/ErrataWitnesses.lean) constructs $P = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, $Q = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$, and $\mu = \frac{1}{10}(\delta_0 + \delta_1)$, with densities $p(0)=p(1)=5$ and $q(0)=5/2, q(1)=15/2$. The unweighted integral equals $1/20$, whereas $\chi^2(Q \Vert P) = 1/4$ and $\mathrm{KL}(Q \Vert P) = (3\log 3 - 4\log 2)/4 > 1/20$.
- **Resolution in formalization**: All modules use the canonical measure-theoretic Pearson $\chi^2$-divergence `InformationTheory.chiSqDiv Q P`.

## Source & Attribution

- **Title**: *Detecting weighted hidden cliques*
- **Author(s)**: Urmisha Chatterjee, Karissa Huang, Ritabrata Karmakar, B. R. Vinay Kumar, Gábor Lugosi, Nandan Malhotra, Anirban Mandal, Maruf Alam Tarafdar
- **Copyright**: Copyright © 2025–2026 Urmisha Chatterjee, Karissa Huang, Ritabrata Karmakar, B. R. Vinay Kumar, Gábor Lugosi, Nandan Malhotra, Anirban Mandal, Maruf Alam Tarafdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21543 (`arXiv:2506.21543v2`, draft 2026-05-28); arXiv math.ST (2025; revised 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

This formalization covers all definitions, main theorems, propositions, corollaries, proofs, and appendix divergence/likelihood-ratio identities from `arxiv_draft_May28_2026.tex` (`arXiv:2506.21543v2`, draft 2026-05-28), isolated inside `namespace Papers.arxiv_2506_21543` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

All model constructions and results are stated on canonical shared measure-theoretic, probability, information-divergence, binomial, uniform, covering-number, and quadratic-form net carriers from `Mathlib`, `TauCeti`, and `PaperLib`. In addition, standard implicit model and totalization guards are made explicit in the Lean statements: $k_n \le n$ (eventually) where `cliqueSubsets n (k n)` must be nonempty for `altMeasure` to be a probability measure (`tendsto_cliqueSize_of_tendsto_testRisk_optimalTest`, `tendsto_testRisk_likelihoodScanTest`, `tendsto_testRisk_optimalTest_of_klDiv_ge`, `secondMoment_likelihoodRatio_eq`), $P \neq Q$ where division by $D_{\mathrm{KL}}(Q \Vert P)$ or $d_{\mathrm{TV}}(P, Q)$ or base-$\rho$ logarithms appear (`tendsto_testRisk_likelihoodScanTest`, `tendsto_testRisk_optimalTest_of_klDiv_ge`, `tendsto_secondMoment_sub_one_zero`, `tendsto_testRisk_optimalTest_eq_one_of_le`, `exists_tendsto_zero_spectral_known_densities`), and `chiSqDiv Q P ≠ ∞` when applying `ENNReal.toReal` (`klDiv_le_ofReal_log_one_add_chiSqDiv`, `toReal_klDiv_le_log_one_add_chiSqDiv`).

Three mathematical clarifications and repairs apply relative to the literal draft text (documented in detail with compiling Lean counterexamples in `## Formalization Notes` and [`ErrataWitnesses.lean`](Papers/arxiv_2506_21543/ErrataWitnesses.lean)):

1. **Converse threshold constant when $1 < \rho < 2$ (Theorem 3.4(b))**: For $\rho = 1 + \chi^2(Q \Vert P) > 1$, the sharp second-moment indistinguishability threshold carries constant term $+ 1 - 2\log_\rho 2$ rather than $-1$. `tendsto_testRisk_optimalTest_eq_one_of_le` proves indistinguishability for all $\rho > 1$ using $+ 1 - 2\log_\rho 2$, while `tendsto_testRisk_optimalTest_eq_one_of_two_le_rho` recovers the literal $-1$ threshold whenever $2 \le \rho$ (equivalently $1 \le \chi^2(Q \Vert P)$). `erratum_thm34b_counterexample` constructs a concrete pair with $\rho = 4/3 \in (1, 2)$ where the literal $-1$ threshold yields optimal risk converging to $0$.
2. **Interval scan test for unknown non-absolutely-continuous distributions (Theorem 3.7)**: The optimal-risk result $R(T^*) \to 0$ holds unconditionally whenever $\neg Q \ll P$ and $k_n \to \infty$ (without requiring $k_n \le n/2$) in `tendsto_testRisk_optimalTest_of_not_absolutelyContinuous`. For the constructive polynomial-time `intervalScanTest` of Section 4.6, `tendsto_typeI_intervalScanTest` proves unconditional distribution-free Type I error decay for any $P$ when $k_n \to \infty$ and $k_n \le n/2$, and `tendsto_testRisk_intervalScanTest` (together with `tendsto_testRisk_optimalTest_of_exists_ordConnected`) proves total risk decay under the explicit separating-interval hypothesis $\exists I \subseteq \mathbb{R},\ I.\mathrm{OrdConnected} \land P(I) = 0 \land 0 < Q(I)$ (`erratum_unknownNonAC_separating_interval` shows $\neg Q \ll P$ alone does not guarantee such an interval when $P$ is supported on $\mathbb{Q}$ and $Q = \mathrm{Unif}(0,1)$).
3. **Pearson $\chi^2$-divergence definition (Appendix A.2)**: All divergence bounds and second-moment calculations use the canonical density-weighted Pearson $\chi^2$-divergence `InformationTheory.chiSqDiv` rather than the unweighted integral displayed in Appendix A.2 (`erratum_chisq_defn_discrepancy`).

## Module & Theorem Inventory

| Module | Source correspondence | Key Lean declarations |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2506_21543/Model.lean) | Section 1 (`[n]`, `E(S)`), Section 3 (Equations (1)–(2)), Appendix A.1 (Equation (8)), Sections 3.1–3.2 (`centeredOp`) | `Edge`, `cliqueSubsets`, `cliqueEdges`, `nullMeasure`, `plantedMeasureGiven`, `altMeasure`, `testRisk`, `optimalTest`, `likelihoodRatio`, `weightMatrix`, `centeredEntry`, `centeredOp`, `isSymmetric_centeredOp`, `inner_centeredOp_eq`, `measurable_opNorm_centeredOp` |
| [`RiskAndLikelihood.lean`](Papers/arxiv_2506_21543/RiskAndLikelihood.lean) | Appendices A.1–A.3 (Propositions A.1, A.2, A.3), Sections 3.1 & 4.1–4.3 (Theorem 3.1, Propositions 3.2, 3.3) | `nullMeasure_eq_withDensity`, `plantedMeasureGiven_eq_withDensity`, `altMeasure_eq_withDensity`, `likelihoodRatio_ae_eq`, `klDiv_le_ofReal_log_one_add_chiSqDiv`, `ehellingerSq_le_probTvDist_and_probTvDist_le_sqrt`, `toReal_ehellingerSq_eq_one_sub_hellingerAffinity`, `probTvDist_eq_measureReal_sub_of_density`, `probTvDist_eq_half_integral_abs_sub_of_density`, `testRisk_optimalTest_le`, `testRisk_optimalTest_eq_one_sub_probTvDist`, `testRisk_optimalTest_eq_one_sub_half_integral_likelihoodRatio`, `testRisk_optimalTest_between_sqrt_likelihoodRatio`, `testRisk_optimalTest_le_pow_one_sub`, `tendsto_testRisk_optimalTest_of_not_absolutelyContinuous`, `hellingerAffinity_pow_le_hellingerAffinity_altMeasure`, `tendsto_cliqueSize_of_tendsto_testRisk_optimalTest`, `exists_mutually_ac_tendsto_testRisk_zero` |
| [`SpectralTests.lean`](Papers/arxiv_2506_21543/SpectralTests.lean) | Section 3.1 (Equation (3), Theorem 3.6), Section 3.2 (Theorem 3.8, subset remark), Sections 4.5 & 4.7 | `spectralTest`, `spectralBddThreshold`, `indicatorWeights`, `densitySpectralTest`, `testRisk_spectralTest_le_of_bdd_diff_means`, `exists_tendsto_zero_spectral_bdd_diff_means`, `eventually_testRisk_spectralTest_le_of_bdd_diff_means`, `measureReal_le_of_subset_density_lt`, `testRisk_densitySpectralTest_le`, `exists_tendsto_zero_densitySpectralTest`, `eventually_testRisk_densitySpectralTest_le_of_pos`, `testRisk_densitySpectralTest_le_of_known_densities`, `exists_tendsto_zero_spectral_known_densities`, `eventually_testRisk_densitySpectralTest_le` |
| [`UnknownNonAC.lean`](Papers/arxiv_2506_21543/UnknownNonAC.lean) | Sections 3.2 & 4.6 (Theorem 3.7 constructive interval scan test) | `intervalScanTest`, `measurable_intervalScanTest`, `intervalScanTest_eq_true_iff`, `tendsto_typeI_intervalScanTest`, `tendsto_testRisk_intervalScanTest`, `testRisk_optimalTest_le_intervalScanTest`, `tendsto_testRisk_optimalTest_of_exists_ordConnected` |
| [`InformationLimits.lean`](Papers/arxiv_2506_21543/InformationLimits.lean) | Sections 3.1 & 4.4 (Theorem 3.4(a), Corollary 3.5, Theorem 3.4(b)) | `likelihoodScanTest`, `tendsto_testRisk_likelihoodScanTest`, `tendsto_testRisk_optimalTest_of_klDiv_ge`, `exists_pos_tendsto_testRisk_optimalTest_of_ne`, `memLp_two_likelihoodRatio`, `secondMoment_likelihoodRatio_eq`, `one_sub_sqrt_secondMoment_sub_one_le_testRisk_optimalTest`, `tendsto_secondMoment_sub_one_zero`, `tendsto_testRisk_optimalTest_eq_one_of_le`, `tendsto_testRisk_optimalTest_eq_one_of_two_le_rho` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2506_21543/ErrataWitnesses.lean) | Discrepancies in Sections 3.1/4.4, Section 4.6, and Appendix A.2 | `erratum_thm34b_counterexample`, `erratum_unknownNonAC_separating_interval`, `erratum_perm_counting_counterexample`, `erratum_binomial_lower_tail_counterexample`, `erratum_chisq_defn_discrepancy` |
| [`NonVacuityWitnesses.lean`](Papers/arxiv_2506_21543/NonVacuityWitnesses.lean) | Finite-sample and asymptotic intended-domain inhabitation | `exists_joint_finite_nonvacuity_witness`, `exists_joint_asymptotic_nonvacuity_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2506_21543
lake exe axioms --module Papers.arxiv_2506_21543
```

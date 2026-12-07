# Distribution Testing Meets Sum Estimation (`arXiv:2504.15153`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Pinki Pradhan** and **Sampriti Roy**, *Distribution Testing Meets Sum Estimation* (`arXiv:2504.15153`).

**Scope:** Every sound definition, preliminary theorem, uniformity tester, neighborhood-fraction estimator, weight-cover lemma, and non-adaptive query lower bound in `arXiv:2504.15153` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Three compiled algorithmic claims in `arXiv:2504.15153` — Theorem 5 (Algorithm 2), Theorem 6 (unimodal sum estimation), and Theorem 12 (Algorithm 4), along with the second sentence of the Remark on `main.tex:288-290` — are refuted as stated under all standing and local hypotheses by compiling disproof theorems under standard Lean axioms, and are paired with formally verified alternative algorithms. See [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Distribution Testing Meets Sum Estimation*
- **Author(s)**: Pinki Pradhan, Sampriti Roy
- **Copyright**: `\Copyright{Jane Open Access and Joan R. Public}` (retained verbatim from `main.tex:51`; source paper authored by Pinki Pradhan and Sampriti Roy, 2025)
- **Source**: https://arxiv.org/abs/2504.15153 (`arXiv:2504.15153v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2504_15153.Defs` | Weighted sums, `condWeightPMF`, `weightPMF`, `uniformSubsetPMF`, `IntervalPartition`, `flattenedPMF`, `IsUnimodal`, `IsStrictUnimodal`, `neighborhood`, `weightCoverSet`, `IsWeightCover`, `weightSupport`, `supportSize`. |
| `Papers.arxiv_2504_15153.Preliminaries` | Birgé's oblivious partitioning for non-increasing and non-decreasing distributions (Theorems 1–2) and Hoeffding's inequality (Lemma 3). |
| `Papers.arxiv_2504_15153.UniformityTesting` | Algorithm 1 (`Testing Uniformity`) and Theorem 4 (completeness, soundness, and `O((1/ε) log(1/ε))` query complexity). |
| `Papers.arxiv_2504_15153.SumEstimation` | Algorithm 2 models, true expectation identity, disproofs of Theorem 5 and the non-uniformity remark, `EVAL` lower bound for non-strictly unimodal minimum finding, and proved repaired Birgé sum estimators for monotone and strictly unimodal weights. |
| `Papers.arxiv_2504_15153.LowerBoundSetup` | Non-adaptive `none`-on-empty and fallback-to-`D_{[n]}` oracle models, `2q`-query fallback simulation, Bernoulli concentration and override conditioning, query scales, blocked windows, and geometric sums. |
| `Papers.arxiv_2504_15153.LowerBoundTV` | Real vs. ideal binary-transcript total variation bound (`dist ≤ 1/10`) at unblocked scales. |
| `Papers.arxiv_2504_15153.LowerBound` | Pairwise indistinguishability, Yao's minimax principle, Theorem 7 (`Ω(log n)` lower bound under both oracle models), and joint non-vacuity witness. |
| `Papers.arxiv_2504_15153.SupportSize` | Algorithm 3 and Theorem 8, Lemmas 10–11 (weight cover), Algorithm 4 models, disproofs of Theorem 12, and a proved union-cover support-size estimator. |

## Source-to-Lean Mapping

All declarations live in `namespace Papers.arxiv_2504_15153`.

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1 (`thm: berge_1`, L160–166) | `birgePartition`, `birge_oblivious_partitioning_nonincreasing`, `birgePartition_numIntervals_le_log` | Proved |
| Theorem 2 (`thm: berge_2`, L168–174) | `birge_oblivious_partitioning_nondecreasing` | Proved |
| Lemma 3 (`lem: hoeffding`, L176–178) | `hoeffding_inequality` | Proved |
| Algorithm 1 (`alg:uniformity`, L183–200) | `uniformitySampleCount`, `uniformityTestAccepts`, `uniformityTestPMF` | Defined |
| Theorem 4 (`Testing Uniformity`, L202–225) | `uniformityTest_accept_of_uniform`, `uniformityTest_reject_of_far`, `testing_uniformity_theorem` | Proved |
| Algorithm 2 (`alg:summono`, L240–271) | `alg2MainEstimate`, `alg2Stage1PMF`, `alg2LiteralPMF`, `alg2CharitablePMF` | Defined |
| Theorem 5 (`thm: sum mono`, L272–286) | `not_alg2_spec`, `not_alg2_literal_upper_constant`, `sumMono_hypotheses_nonvacuous`; repaired: `birgeSumEstimate_approx` | Refuted as stated; repaired alternative proved |
| Remark (L288–290) | `totalWeight_eq_mul_of_antitone_endpoints_eq`, `not_empty_reject_implies_uniform` | First claim proved; second claim refuted |
| Theorem 6 (`thm: sum unimodal`, L305–307) | `not_eval_findMin_unimodal_sublinear`; repaired (strict unimodality): `findMinStrictUnimodal_spec`, `birgeUnimodalSumEstimate_approx` | Refuted / depends on Theorem 5; strict-unimodal alternative proved |
| Theorem 7 ([ACK15], L313–316) | `ack15_nonadaptive_lower_bound`, `ack15_nonadaptive_fallback_lower_bound`, `ack15_lower_bound_hypotheses_nonvacuous` | Proved unconditionally |
| Algorithm 3 (`alg:estimate_neigh`, L352–371) | `neighborhoodError`, `neighborhoodSampleCount`, `estimateNeighborhoodFracPMF` | Defined |
| Theorem 8 (`Estimate Neighborhood Fraction`, L372–384) | `estimate_neighborhood_fraction_theorem` | Proved |
| Definition 9 (`def: weight_cover`, L388–390) | `weightCoverSet`, `IsWeightCover`, `IsWeightCoverWeight` | Defined |
| Lemma 10 (`lem: weight_cover`, [CRS15], L392–394) | `weightCoverSampleCount`, `weight_cover_lemma` | Proved |
| Lemma 11 (`lem: weightcover_new`, L396–398) | `weight_cover_weight_lemma` | Proved |
| Algorithm 4 (`alg:estimate_sup`, L399–416) | `alg4MultisetPMF`, `alg4DedupPMF` | Defined |
| Theorem 12 (`Estimate Support Size`, L417–432) | `not_alg4Multiset_spec`, `not_alg4Dedup_spec`, `supportSize_hypotheses_nonvacuous`; repaired: `estimateSupportSizeUnion_spec` | Refuted as stated; union-cover alternative proved |

## Formalization Notes

During formalization of `arXiv:2504.15153`, we identified four mathematical discrepancies in the compiled source (`main.tex`, `arXiv:2504.15153v1`). Each is documented with a compiling standard-Lean-axioms disproof theorem and, for the three algorithmic results, a formally proved alternative estimator.

1. **Algorithm 2 (`alg:summono`) and Theorem 5 (`thm: sum mono`, `main.tex:240-286`, `arXiv:2504.15153`):**
   - In the proof of Theorem 5 (`main.tex:278-279`), the expectation of the sample-average estimator $\widehat{W} = \frac{1}{T} \sum_{t=1}^T w(i_t)\,\mathbf{1}[i_t \notin J]$ for $i_t \sim D_{[n]}$ is written as $\sum_{i \in J'} \frac{W(J')}{W} w(i) = W(J')^2 / W$. Under weighted sampling $\Pr[i_t = i] = w(i)/W$, the exact expectation is instead $\frac{1}{W} \sum_{i \in J'} w(i)^2$ (proved in `Papers.arxiv_2504_15153.alg2MainEstimate_expectation`).
   - Moreover, since every term $w(i_t)\,\mathbf{1}[i_t \notin J]$ lies in $[0, w(0)]$ for any antitone nonnegative $w$, the estimator satisfies $\widehat{W} \le w(0)$ deterministically (`alg2MainEstimate_le_first`), regardless of $J$ and $T$.
   - On a concrete strictly positive antitone universe with $w(0) \neq w(n - 1)$ where a Birgé interval of size $s \ge 10$ has one heavy element of weight $20s$ and all subsequent elements have weight $1$ (with total weight $W \ge 100s$), Algorithm 1 rejects that interval with probability at least $6/7$. Thus `J ≠ ∅` with probability at least $6/7$, and Algorithm 2 outputs at most $20s < 50s \le (1 - 2\varepsilon)W$, yielding success probability at most $1/7 < 2/3$ under the charitable `if J = ∅` control flow and $0$ under the literal line order (`Papers.arxiv_2504_15153.not_alg2_spec`; joint standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2504_15153.sumMono_hypotheses_nonvacuous`).
   - Additionally, `main.tex:273` writes the approximation guarantee as $(1 - \varepsilon)W \le \widehat{W} \le (1 - \varepsilon)W$; on the constant universe $w \equiv 1$ (where $J = \emptyset$), the fallback branch outputs $W > (1 - \varepsilon)W$ (`Papers.arxiv_2504_15153.not_alg2_literal_upper_constant`).
   - **Verified alternative:** Drawing one uniform conditional sample $i_j \sim \mathcal{U}_{I_j}$ per Birgé interval (with parameter $\eta = \varepsilon/6$) and returning $\sum_j |I_j|\,w(i_j)$ achieves $(1 - \varepsilon)W \le \widehat{W} \le (1 + \varepsilon)W$ with probability $1$ in $O(\frac{1}{\varepsilon}\log(n\varepsilon))$ non-adaptive queries (`Papers.arxiv_2504_15153.birgeSumEstimate_approx`).

2. **Remark on empty rejected set (`main.tex:288-290`, `arXiv:2504.15153`):**
   - The first assertion — that $w(0) = w(n - 1)$ implies $W = n \cdot w(0)$ for antitone $w$ — holds unconditionally (`Papers.arxiv_2504_15153.totalWeight_eq_mul_of_antitone_endpoints_eq`).
   - The second assertion — that Algorithm 1 returning `Accept` on every interval ($J = \emptyset$) implies each $D_{I_j}$ is uniform so that $\sum_j |I_j|\,w(i_j) = W$ — does not hold as stated: on the two-element antitone universe $w = (1 + \varepsilon/4, 1)$, Algorithm 1 accepts with probability $1$ because $\max w / \min w = 1 + \varepsilon/4 < 1 + \varepsilon/2$, yet $D_{[2]}$ is non-uniform and $2 w(0) \neq W$ (`Papers.arxiv_2504_15153.not_empty_reject_implies_uniform`).

3. **Unimodal minimum finding and Theorem 6 (`thm: sum unimodal`, `main.tex:293-307`, `arXiv:2504.15153`):**
   - The argument at `main.tex:303` invokes Algorithm 2 / Theorem 5 on the two monotone halves, so Theorem 6 depends directly on the refuted claim above.
   - Separately, `main.tex:297,306-307` states that the minimum index of a unimodal (non-increasing then non-decreasing) weight vector can be located using $O(\log n)$ adaptive `EVAL` queries. On flat plateaus, any deterministic adaptive `EVAL` decision tree making fewer than $n - 1$ queries can be fooled by hiding a single lower value at an unqueried index (`Papers.arxiv_2504_15153.not_eval_findMin_unimodal_sublinear`).
   - **Verified alternative:** Under strict unimodality (`IsStrictUnimodal`), adaptive binary search (`findMinStrictUnimodal`) finds the unique minimum in at most $2(\lfloor \log_2 n \rfloor + 1)$ `EVAL` queries (`Papers.arxiv_2504_15153.findMinStrictUnimodal_spec`), and combining it with the Birgé interval estimator on both halves gives a probability-$1$ $(1 \pm \varepsilon)$-approximation (`Papers.arxiv_2504_15153.birgeUnimodalSumEstimate_approx`).

4. **Algorithm 4 (`alg:estimate_sup`) and Theorem 12 (`Estimate Support Size`, `main.tex:399-432`, `arXiv:2504.15153`):**
   - Algorithm 4 sums $\widehat{f}_i \cdot n$ over all $i \in R$ (`main.tex:413-415`), and the proof (`main.tex:426`) treats $\sum_{i \in R} |U_\varepsilon(i)|$ as if it equaled $|\bigcup_{i \in R} U_\varepsilon(i)| = k - |T|$, neglecting overlaps between neighborhoods $U_\varepsilon(i)$ for distinct $i \in R$.
   - On the uniform universe $w \equiv 1$ (which satisfies $\min_{x \in \operatorname{supp}} w(x) = 1 = W/n$ and $k = n$), every $i \in R$ has $U_\varepsilon(i) = [n]$ and $\widehat{f}_i = 1$ deterministically. When $R$ is summed as a multiset of $m \ge 2$ samples, Algorithm 4 deterministically returns $m \cdot n \ge 2n > k + \varepsilon n$ (`Papers.arxiv_2504_15153.not_alg4Multiset_spec`). Even when $R$ is deduplicated to a set (`Finset`), for every $n \ge 2$ and $m \ge 3$ the probability of drawing at least two distinct elements is $1 - n^{1-m} \ge 3/4$, causing the deduplicated sum $|R|\,n$ to exceed $k + \varepsilon n$ with probability at least $3/4$ (`Papers.arxiv_2504_15153.not_alg4Dedup_spec`; joint standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2504_15153.supportSize_hypotheses_nonvacuous`).
   - **Verified alternative:** Estimating the union fraction $|\bigcup_{r \in R} U_\varepsilon(r)| / n$ directly via $O(1/\varepsilon^2)$ uniform samples (testing membership $j \in \bigcup_{r \in R} U_\varepsilon(r)$ using `EVAL` queries on $j$ and the cover sample $R$) avoids overlap double-counting and yields $k - 2\varepsilon n \le \widehat{k} \le k + \varepsilon n$ with probability at least $98/100 \ge 2/3$ (`Papers.arxiv_2504_15153.estimateSupportSizeUnion_spec`).

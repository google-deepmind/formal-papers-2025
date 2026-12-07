# Extending Characterizations of Multivariate Laws via Distance Distributions (`arXiv:2511.04870`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of *Extending Characterizations of Multivariate Laws via Distance Distributions* by Annika Betken, Aljosa Marjanovic, and Katharina Proksch (`arXiv:2511.04870`, `2025`, `math.ST`), built from `main.tex`.

## Source & Attribution

- **Title**: *Extending Characterizations of Multivariate Laws via Distance Distributions*
- **Author(s)**: Annika Betken, Aljosa Marjanovic, Katharina Proksch
- **Copyright**: Copyright © 2025 Annika Betken, Aljosa Marjanovic, Katharina Proksch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04870 (`arXiv:2511.04870v2`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

All declarations live inside `namespace Papers.arxiv_2511_04870`, with zero `sorry`s, zero external megatheorems, and zero open-conjecture axioms.

Every compiled mathematical definition, lemma, theorem, corollary, quantitative bound, and illustrative example in `main.tex` (`arXiv:2511.04870`) is formalized. Five minor statement discrepancies encountered in Section 3 (in Examples 2, 3, and 4) are documented below under `## Formalization Notes` together with formal counterexample theorems and sharp repairs; all downstream theorems are proved under their sharp repaired hypotheses.

- **Figures** (`Figure_1.jpg`, `Figure_2.jpg`): illustrative level-set plots of 1D and 2D Canberra balls whose mathematical definitions and volume formulas appear verbatim in `main.tex` and are formalized in [Canberra.lean](Papers/arxiv_2511_04870/Canberra.lean).
- **Prose remarks & conclusion**: Remark 1 is built into the hypotheses of `main_characterization`; Remark 3 (`main.tex:542-544`) and Section 4 (Conclusion, `main.tex:795-800`) discuss non-boundedness of `δ` for Canberra, Bray–Curtis, and entropic distances (`not_bddAbove_canberraDelta`, `not_bddAbove_brayCurtisDelta`) and outline localization on truncated domains, which is carried out in full for the entropic distance in [Entropic.lean](Papers/arxiv_2511_04870/Entropic.lean).

## Formalization Notes

All five minor discrepancies below admit clean counterexamples and sharp repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream theorems are proved in their repaired form.

1. **One-dimensional Canberra ball at the origin for `t = 1`** (`main.tex:644-654`, `arXiv:2511.04870`, Section 3, Example 2):
   - Compiled text lists $B_t(0) = \{0\}$ and $\Phi(0, t) = 0$ for $t < 1$, and $B_t(0) = \mathbb{R}$ and $\Phi(0, t) = \infty$ for $t \ge 1$. However, Definition 1 (`main.tex:181`) defines strict open balls $B_t^{(h)}(x) = \{y \in \mathbb{R}^k \mid h(x, y) < t\}$, and at $x = 0, y \neq 0$ we have $h(0, y) = 1$, so $B_1(0) = \{0\}$ while $B_t(0) = \mathbb{R}$ holds strictly for $t > 1$.
   - Formalized in [Canberra.lean](Papers/arxiv_2511_04870/Canberra.lean): `Papers.arxiv_2511_04870.hBall_canberra1D_zero_one` (`hBall canberra1D 0 1 = {0}`), alongside the exact repairs `Papers.arxiv_2511_04870.hBall_canberra1D_zero_lt_one` ($0 < t < 1$) and `Papers.arxiv_2511_04870.hBall_canberra1D_zero_gt_one` ($t > 1$).

2. **Missing dimension exponent in the multivariate standard normal density** (`main.tex:688,695`, `arXiv:2511.04870`, Section 3, Example 2):
   - Compiled text writes $f(x) = \frac{1}{\sqrt{2\pi}} e^{-\|x\|^2/2}$ (line 688) and bounds $f^2(x)\Phi(x,t) \le \frac{1}{2\pi} \left(\frac{4t}{1-t^2}\right)^k \prod_{i=1}^k |x_i| e^{-\|x\|^2}$ (line 695). For $k \ge 2$, the normalizing factor requires the exponent $k$, i.e. $(2\pi)^{-k/2}$ (and $(2\pi)^{-k}$ in the $f^2$ bound); without it, the integral over $\mathbb{R}^k$ is $(2\pi)^{(k-1)/2} \neq 1$.
   - Formalized in [Canberra.lean](Papers/arxiv_2511_04870/Canberra.lean): `Papers.arxiv_2511_04870.claimed_stdNormal_integral_ne_one` proves the unnormalized formula does not integrate to `1` for `k ≥ 2`, while `Papers.arxiv_2511_04870.stdNormalPi`, `Papers.arxiv_2511_04870.isProbDensity_stdNormalPi`, and `Papers.arxiv_2511_04870.canberra_stdNormal_characterization` use the properly normalized $(2\pi)^{-k/2} e^{-\|x\|^2/2}$ density.

3. **One-dimensional entropic ball inclusions and radius threshold** (`main.tex:714-746`, `arXiv:2511.04870`, Section 3, Example 3):
   - Compiled text claims `(x - \sqrt{\tfrac{11}{6}xt}, x + \sqrt{\tfrac{11}{6}xt}) \subset B_t^{(h)}(x) \subset (x - \sqrt{3xt}, x + \sqrt{3xt})` for $t < x/2$ (lines 745–746; lines 741–745 swap the reciprocal $6/11$ of line 730 with $11/6$, whereas line 750 reverts to $6/11$). Both inclusions fail for $t < x/2$: at $(x, t, y) = (1, 9/50, 1/2)$ the inner bound fails ($h(1, 1/2) = \log 2 - 1/2 > 9/50$), and at $(x, t, y) = (1, 9/20, e^{4/5})$ the outer bound fails ($h(1, e^{4/5}) = e^{4/5} - 9/5 < 9/20$ while $e^{4/5} > 1 + \sqrt{27/20}$).
   - Formalized in [Entropic.lean](Papers/arxiv_2511_04870/Entropic.lean): `Papers.arxiv_2511_04870.entropic1D_claimed_lower_inclusion_false` and `Papers.arxiv_2511_04870.entropic1D_claimed_upper_inclusion_false` refute the claimed $t < x/2$ inclusions, while `Papers.arxiv_2511_04870.entropic1D_Ioo_subset_ball`, `Papers.arxiv_2511_04870.entropic1D_ball_subset_Ioo`, and `Papers.arxiv_2511_04870.entropic1D_ball_volume_bounds` prove the sharp inclusions with factor $6/11$ and corresponding volume bounds for $0 < t \le x/16$.

4. **Failure of global volume regularity for the entropic distance on $\mathbb{R}^k_{>0}$** (`main.tex:748-776`, `arXiv:2511.04870`, Section 3, Example 3):
   - Compiled text concludes that `IsVolumeRegular` holds globally on $\mathbb{R}^k_{>0}$ with $\delta(x, y) = \prod_{i=1}^k (x_i / y_i)^{1/2}$. However, `IsVolumeRegular` requires a single $\epsilon > 0$ and uniform constants $c, C > 0$ for a.e. $x \in \mathbb{R}^k_{>0}$ and all $t \in (0, \epsilon)$. As $x_i \to 0^+$ at fixed $t \in (0, \epsilon)$, the asymmetric right branch keeps $\Phi(x, t) \ge (t / (2k))^k$, whereas small-radius comparisons force $\delta(x, \xi) \le K \prod_{i=1}^k \sqrt{x_i / \xi_i} \to 0$.
   - Formalized in [Entropic.lean](Papers/arxiv_2511_04870/Entropic.lean): `Papers.arxiv_2511_04870.entropicDist_not_isVolumeRegular` refutes global `IsVolumeRegular` on `PosVec k` for every $k \ge 1$ and every candidate $(\delta, \xi)$, while `Papers.arxiv_2511_04870.isVolumeRegular_entropicDist_trunc`, `Papers.arxiv_2511_04870.ae_isHLebesgueDiffAt_entropicDist_trunc`, and `Papers.arxiv_2511_04870.entropic_trunc_characterization` prove that restricting to any axis-separated domain `TruncPosVec k a` ($[a, \infty)^k$, $a > 0$) restores uniform volume regularity on $(0, a/16)$, almost-everywhere $h$-Lebesgue differentiability for all $L^1$ functions, and the full Theorem 3 characterization.

5. **Spatial volume factor of Bray–Curtis balls for `k ≥ 2`** (`main.tex:792`, `arXiv:2511.04870`, Section 3, Example 4):
   - Compiled text writes that because Bray–Curtis is a weighted Canberra distance with weights $0 < \omega_i(x, y) < 1$, the volume of a Bray–Curtis ball satisfies the same asymptotics as $t \to 0$ as in the Canberra case. Although the radius scaling $t^k$ matches Canberra and Bray–Curtis is globally volume-regular on $\mathbb{R}^k_{>0}$ (so Theorem 3 holds), the weights $\omega_i(x, y) = (x_i + y_i) / \sum_{j=1}^k (x_j + y_j)$ are not uniformly bounded away from $0$, so for $k \ge 2$ the ball volume scales spatially as $(\sum_{i=1}^k x_i)^k$ rather than Canberra's $\prod_{i=1}^k x_i$.
   - Formalized in [BrayCurtis.lean](Papers/arxiv_2511_04870/BrayCurtis.lean): `Papers.arxiv_2511_04870.brayCurtis_not_volumeRegular_canberraDelta` proves for every $k \ge 2$ and $\xi \in \mathbb{R}^k_{>0}$ that `brayCurtisDist k` is not volume-regular with `canberraDelta k`, while `Papers.arxiv_2511_04870.brayCurtisDelta`, `Papers.arxiv_2511_04870.isVolumeRegular_brayCurtisDist`, `Papers.arxiv_2511_04870.ae_isHLebesgueDiffAt_brayCurtisDist`, and `Papers.arxiv_2511_04870.brayCurtis_characterization` establish global volume regularity with the true spatial ratio `((∑ i, x_i) / (∑ i, ξ_i)) ^ k`, almost-everywhere Lebesgue differentiability, and the full Theorem 3 characterization.

## Module Map

| Module | Summary |
| :--- | :--- |
| [Papers/arxiv-2511.04870.lean](Papers/arxiv_2511_04870/) | Public root module re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2511_04870/Defs.lean) | Definitions 1–5 (`IsGenDist`, `hBall`, `hBallVolume`, `IsVolumeRegular`, `IsAhlforsRegularDist`, `IsHLebesgueDiffAt`, `centeredOsc`, `HasUnifBoundedCenteredOsc`), Theorem 2, and Fubini/DCT helpers |
| [Characterization.lean](Papers/arxiv_2511_04870/Characterization.lean) | Theorem 3 (`main_characterization`) and Remark 2 (`oscillating_volumeRatio_nonconvergent`) |
| [Quantitative.lean](Papers/arxiv_2511_04870/Quantitative.lean) | Theorem 4 (`quantitative_l2_kolmogorov_bounds`), Corollary 3 (`ahlfors_holder_kolmogorov_rate`), and Remark 4 (`lp_lipschitz_kolmogorov_rate`) |
| [MaaRecovery.lean](Papers/arxiv_2511_04870/MaaRecovery.lean) | Corollary 1 (`monotone_homogeneous_characterization`), Theorem 1 (`maa_pearl_bartoszynski_theorem`), Example 1 (`lp_power_characterization`), and $l_p$ Remark 4 (`piLp_lipschitz_kolmogorov_rate`) |
| [Manifold.lean](Papers/arxiv_2511_04870/Manifold.lean) | Geodesic ball regularity (`isAhlforsRegularDist_riemannianVolume`) and Corollary 2 (`compact_riemannian_manifold_characterization`) |
| [Canberra.lean](Papers/arxiv_2511_04870/Canberra.lean) | Example 2: 1D & $k$-D Canberra ball bounds, `isVolumeRegular_canberraDist`, `not_isAhlforsRegularDist_canberraDist`, `canberra_stdNormal_characterization`, and two counterexamples |
| [Entropic.lean](Papers/arxiv_2511_04870/Entropic.lean) | Example 3: 1D & $k$-D entropic ball bounds, three counterexamples, and sharp axis-separated repairs on `TruncPosVec k a` |
| [BrayCurtis.lean](Papers/arxiv_2511_04870/BrayCurtis.lean) | Example 4: Ricotta–Podani decomposition, global volume bounds, `isVolumeRegular_brayCurtisDist`, `brayCurtis_characterization`, and counterexample to Canberra asymptotics (`k ≥ 2`) |
| [Witnesses.lean](Papers/arxiv_2511_04870/Witnesses.lean) | Unconditional non-degenerate (`k = 2`) joint-hypothesis witnesses (`canberra_stdNormal_joint_witness`, `euclidean_gaussian_quantitative_joint_witness`) |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Description | Lean Declaration(s) (`Papers.arxiv_2511_04870.*`) |
| :--- | :--- | :--- |
| Sec. 1, Thm. 1 (lines 109–126) | Maa–Pearl–Bartoszyński characterization | `maa_pearl_bartoszynski_theorem` |
| Sec. 1, Canberra eqs. (lines 141–153) | Canberra distance and 1D ball volume | `canberra1D`, `canberraDist`, `hBallVolume_canberra1D` |
| Sec. 2, Def. 1 (lines 174–184) | Generalized distance, $h$-ball, and volume | `IsGenDist`, `hBall`, `hBallVolume` |
| Sec. 2, Def. 2 (lines 189–215) | Volume ratio and volume-regular distances | `volumeRatio`, `IsVolumeRegular` |
| Sec. 2, Def. 3 (lines 219–228) | Ahlfors $\alpha$-regularity and implication | `IsAhlforsRegularDist`, `IsAhlforsRegularDist.isVolumeRegular` |
| Sec. 2, Def. 4 & Thm. 2 (lines 231–250) | $h$-Lebesgue differentiability on doubling spaces | `IsHLebesgueDiffAt`, `lebesgue_diff_of_doubling_metric` |
| Sec. 2, Def. 5 (lines 255–265) | Centered oscillation functional | `centeredOsc`, `HasUnifBoundedCenteredOsc` |
| Sec. 2, Thm. 3 (lines 271–355) & Rmk. 1 | Main characterization equivalence | `dist_identDistrib_of_ae_eq`, `ae_eq_of_dist_identDistrib`, `main_characterization` |
| Sec. 2, Rmk. 2 (lines 363–385) | Non-convergent volume ratio example | `oscillating_volumeRatio_nonconvergent` |
| Sec. 2, Cor. 1 (lines 391–418) | Monotone continuous compositions | `isVolumeRegular_monotoneComp`, `monotone_homogeneous_characterization` |
| Sec. 2, Cor. 2 (lines 422–443) | Compact Riemannian manifolds | `isAhlforsRegularDist_riemannianVolume`, `isVolumeRegular_riemannianVolume`, `compact_riemannian_manifold_characterization` |
| Sec. 2, Thm. 4 (lines 449–541) | Quantitative $L^2$–Kolmogorov inequalities | `distCdf`, `kolmogorovDiscrepancy`, `l2OscRemainder`, `tendsto_l2OscRemainder_zero`, `l2_sq_le_kolmogorov_add_remainder`, `kolmogorov_le_mul_l2`, `quantitative_l2_kolmogorov_bounds` |
| Sec. 2, Cor. 3 (lines 550–583) | Ahlfors $\alpha$-regular / $\beta$-Hölder rate | `globalKolmogorovDiscrepancy`, `IsHHolderContinuous`, `ahlfors_holder_kolmogorov_rate` |
| Sec. 2, Rmk. 4 (lines 585–595) | $l_p$ Lipschitz Kolmogorov rate | `lp_lipschitz_kolmogorov_rate`, `piLp_lipschitz_kolmogorov_rate` |
| Sec. 3, Ex. 1 (lines 603–605) | $\|x - y\|_p^p$ distance characterization | `piLpLebesgue`, `piLp_dist_rpow_eq_sum`, `lp_power_characterization` |
| Sec. 3, Ex. 2 (lines 610–698) | Canberra volume regularity & normal law (with formalization notes) | `isVolumeRegular_canberraDist`, `not_isAhlforsRegularDist_canberraDist`, `canberra_characterization`, `canberra_stdNormal_characterization`, `hBall_canberra1D_zero_one`, `claimed_stdNormal_integral_ne_one` |
| Sec. 3, Ex. 3 (lines 703–776) | Entropic ball bounds, counterexamples & truncated repair | `entropic1D_ball_volume_bounds`, `entropic1D_claimed_lower_inclusion_false`, `entropic1D_claimed_upper_inclusion_false`, `entropicDist_not_isVolumeRegular`, `isVolumeRegular_entropicDist_trunc`, `entropic_trunc_characterization` |
| Sec. 3, Ex. 4 (lines 779–793) | Bray–Curtis dissimilarity & counterexample (`k ≥ 2`) | `brayCurtisDist_eq_sum_brayCurtisWeight_mul_canberra1D`, `isVolumeRegular_brayCurtisDist`, `ae_isHLebesgueDiffAt_brayCurtisDist`, `brayCurtis_characterization`, `brayCurtis_not_volumeRegular_canberraDelta` |
| Sec. 4 (Conclusion, lines 795–800) | Unbounded global `δ` for Canberra & Bray–Curtis | `not_bddAbove_canberraDelta`, `not_bddAbove_brayCurtisDelta` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_04870'
```

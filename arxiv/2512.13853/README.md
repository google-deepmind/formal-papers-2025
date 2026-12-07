# Formalization of `arXiv:2512.13853v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Finley Devlin and Jaron Sanders, *Dropout Neural Network Training Viewed
from a Percolation Perspective* (`arXiv:2512.13853v3`), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

This section records the mathematical discrepancies observed in Finley Devlin and Jaron Sanders,
*Dropout Neural Network Training Viewed from a Percolation Perspective* (`arXiv:2512.13853v3`),
together with compiling counterexamples and sharp repairs verified under standard Lean axioms in
[`Papers/arxiv_2512_13853/Errata.lean`](Papers/arxiv_2512_13853/Errata.lean) and the companion modules below.

### 1. Connectivity Graph Indexing in Definition 2.2 and Figure 2

- **Source location**: `background.tex:51-56`
  (`\label{def:2:NN_connec}`, Definition 2.2) and `background.tex:58-66` (`\label{fig:2:nncongraph}`,
  `img/2_NN_con_graph.pdf`).
- **Source statement**: Definition 2.2 places a directed edge $((i, \ell), (j, \ell + 1)) \in E$
  when $[A_\ell]_{ij} \neq 0$, and Figure 2 draws edges $((i, \ell), (j, \ell + 1))$ using the
  row-first matrix index $[A_{\ell + 1}]_{i, j} \neq 0$ (`(1, 0) → (1, 1)`, `(1, 0) → (2, 1)`,
  `(2, 1) → (1, 2)` for $A_1 = \bigl(\begin{smallmatrix} a & b \\ 0 & 0 \end{smallmatrix}\bigr)$
  and $A_2 = \bigl(\begin{smallmatrix} 0 & 0 \\ c & 0 \end{smallmatrix}\bigr)$).
- **Note**:
  1. **Layer-index shift**: Definition 2.1 (`background.tex:16`) indexes affine weight matrices as
     $A_1, \dots, A_{L + 1}$ with $S_\ell(x) = A_\ell x + b_\ell$, so at the input layer $\ell = 0$
     there is no matrix $A_0$; edges from layer $\ell$ to layer $\ell + 1$ depend on $A_{\ell + 1}$.
  2. **Transposed matrix entry**: Under $S_{\ell + 1}(x) = A_{\ell + 1} x + b_{\ell + 1}$, output
     coordinate $j$ depends on input coordinate $i$ through $[A_{\ell + 1}]_{j, i}$, not
     $[A_{\ell + 1}]_{i, j}$ (which the paper itself uses in the proof of Lemma 4.7 at
     `remaining_proofs.tex:536,542`).
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2512_13853.exists_transposedConnectedOutputs_empty_eval_ne_zero` exhibits a
    bias-free width-$2$, $L = 1$ network (`linearDeepArch 1 2`) whose `transposedConnectedOutputs`
    set under $[A_{\ell + 1}]_{i, j} \neq 0$ is empty while `eval arch w ![1, 0] ≠ eval arch w 0`,
    refuting Lemma 4.7 under the transposed edge convention.
  - `Papers.arxiv_2512_13853.fig2_nncongraph_mismatch` verifies on the Figure 2 weights ($a = b
    = c = 1$) that `connectedOutputs` is `{1}` (`eval ... ![1, 0] 1 = 1`, `eval ... ![1, 0] 0 = 0`)
    whereas `transposedConnectedOutputs` yields `{0}`.
- **Formalized resolution**: `Papers.arxiv_2512_13853.connectivityDigraph`
  (`Papers/arxiv_2512_13853/FeedforwardNetwork.lean`) defines edges $((i, \ell), (j, \ell + 1))$
  via `(w ℓ).weight j i ≠ 0` (i.e., $[A_{\ell + 1}]_{j, i} \neq 0$), under which
  `eval_eq_eval_zero_of_connectedOutputs_empty` (Lemma 4.7) holds cleanly.

### 2. Discrete Width Condition in Proposition 3.3(iii)

- **Source location**: `percolation_theory.tex:41,47` (`\label{prop:3:site:2:critical}`,
  Proposition 3.3(iii)) and `introduction.tex:65`, under `background.tex:304,308` ($W : \mathbb{N}
  \to \mathbb{N}$).
- **Source statement**: For $p = p_c = \exp(-1/c)$ ($c > 0$) and $L(n) = n$, item (iii) states
  that if $W(n) = c \log n + o(1)$, then $\theta_n^{\mathrm{site}}(p) \to e^{-1}$ as $n \to
  \infty$.
- **Note**:
  1. For integer-valued width sequences $W : \mathbb{N} \to \mathbb{N}$, the hypothesis
     $W(n) - c \log n \to 0$ with $c > 0$ is uninhabited: since $c (\log(n + 1) - \log n) \to 0$,
     any such integer sequence satisfies $W(n + 1) - W(n) \to 0$, forcing $W$ to be eventually
     constant and contradicting $W(n) - c \log n \to 0$.
  2. For the closest integer-valued approximation $W(n) = \lfloor c \log n \rfloor$ (which
     satisfies $W(n)/\log n \to c$ and $W(n) = c \log n + O(1)$), $\theta_n^{\mathrm{site}}(\exp(-1/c))$
     does not converge to $e^{-1}$, instead remaining asymptotically within distance $0$ of the
     non-degenerate interval $[\exp(-\exp(1/c)), e^{-1}]$.
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2512_13853.not_tendsto_natCast_sub_mul_log_zero` proves that for every $c > 0$
    and every integer sequence $W : \mathbb{N} \to \mathbb{N}$,
    `¬ Tendsto (fun n ↦ (W n : ℝ) - c * Real.log (n : ℝ)) atTop (nhds 0)`.
  - `Papers.arxiv_2512_13853.not_tendsto_thetaSite_floor_exp_neg_one` proves for every $c > 0$
    that `thetaSite (Real.exp (-1 / c)) (Nat.floor (c * Real.log (n : ℝ))) n` does not converge to
    `Real.exp (-1)`.
- **Formalized resolution**: Proposition 3.3 ($p_c = \exp(-1/c)$ and items (i)–(ii)) is proved
  for general integer-valued $W : \mathbb{N} \to \mathbb{N}$ satisfying $W(n)/\log n \to c$ in
  `SitePercolation.lean`, alongside both the real-valued width version of item (iii)
  (`tendsto_one_sub_rpow_pow_exp_neg_one_of_sub_mul_log_tendsto_zero` for $w : \mathbb{N} \to
  \mathbb{R}$ with $w(n) = c \log n + o(1)$) and the discrete-width interval accumulation result
  (`tendsto_sInf_abs_thetaSite_sub_Icc_zero_of_tau_eq_one_of_eq`). No downstream results in the
  paper depend on part (iii).

### 3. Lower Bound Sign Condition in Proposition 3.5

- **Source location**: `percolation_theory.tex:110-125` (`\label{prop:3:bond:1}`, Proposition 3.5)
  and proof at `remaining_proofs.tex:174-213`.
- **Source statement**: Without restricting $p, W$, or taking a positive-part truncation, the
  proposition states $(1 - p^{\frac{W^2}{4} + W \frac{\log 2}{\log p}})^{L + 1} \le
  \theta^{\mathrm{bond}}(p, W, L) \le (1 - p^{W^2})^{L + 1}$.
- **Note**:
  1. When $2^W p^{W^2 / 4} > 1$ (equivalently $\frac{W^2}{4} + W \frac{\log 2}{\log p} < 0$, so
     $1 - p^{\frac{W^2}{4} + W \frac{\log 2}{\log p}} < 0$) and $L$ is odd (so $L + 1$ is even),
     raising the negative base to the $(L + 1)$-st power yields a positive lower bound that can
     exceed $\theta^{\mathrm{bond}}(p, W, L)$ (and even exceed $1$, e.g., at $p = 3/4, W = 2,
     L = 1$).
  2. In the proof at `remaining_proofs.tex:191-212`, for even $W$ the complement of
     $\mathrm{Bin}(W, 1 - p^n) > W/2$ is $\mathrm{Bin}(W, p^n) \ge W/2$ rather than $> W/2$, and
     Mulzer's Chernoff bound requires $p^n \le 1/2$ (plus layer $\ell = 0$ is needed in the
     product).
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2512_13853.thetaBond_half_two_one` computes `thetaBond (1 / 2) 2 1 = 207 / 256`
    from `thetaBond_eq_sum_prod`.
  - `Papers.arxiv_2512_13853.prop3_5_lower_bound_counterexample` proves that at $p = 1/2, W = 2,
    L = 1$, `(1 - (1 / 2) ^ (2^2 / 4 + 2 * log 2 / log (1/2))) ^ (1 + 1) = 1 > 207 / 256 =
    thetaBond (1 / 2) 2 1`.
- **Formalized resolution**: `one_sub_max_zero_chernoff_pow_le_thetaBond`
  (`Papers/arxiv_2512_13853/BondPercolation.lean`) proves the unconditional lower bound
  $(\max(0, 1 - p^{\frac{W^2}{4} + W \frac{\log 2}{\log p}}))^{L + 1} \le \theta^{\mathrm{bond}}(p, W, L)$
  for all $p \in (0, 1)$ and $W, L \in \mathbb{N}$ via an exact algebraic Binomial tail bound, and
  `one_sub_chernoff_pow_le_thetaBond` proves the literal lower bound whenever
  $0 \le 1 - p^{\frac{W^2}{4} + W \frac{\log 2}{\log p}}$ (which holds for all sufficiently large
  $W$ at fixed $p \in (0, 1)$ and is witnessed at $p = 1/2, W = 5, L = 2$ in `DomainInstances.lean`).

### 4. Site/Bond Notation Typo in Proposition 3.7

- **Source location**: `percolation_theory.tex:148-156` (`\label{prop:3:bond:2:critical}`,
  Proposition 3.7) and `remaining_proofs.tex:224,239,275`.
- **Source statement**: Under $W(n) / \sqrt{\log n} \to \sqrt{c}$ ($c > 0$), items (i) and (ii)
  write $\theta_n^{\mathrm{site}}(p) \to 1$ for $p < \exp(-4/c)$ and $\theta_n^{\mathrm{site}}(p)
  \to 0$ for $p > \exp(-1/c)$ (and the proofs of Propositions 3.6–3.7 in `remaining_proofs.tex`
  similarly write $\theta_n^{\mathrm{site}}$ for $\theta_n^{\mathrm{bond}}$).
- **Note**: Under $W(n) / \sqrt{\log n} \to \sqrt{c}$, we have $W(n) = o(\log n)$, so
  Proposition 3.2(ii) implies $\theta_n^{\mathrm{site}}(p) \to 0$ for every $p \in (0, 1)$. Thus
  item (i) fails literally for $\theta_n^{\mathrm{site}}$; the intended notation in Section 3.2 is
  $\theta_n^{\mathrm{bond}}(p)$.
- **Counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2512_13853.prop3_7_literal_site_counterexample` constructs explicit parameters
    ($c = 1, p = \exp(-5), W(n) = \lfloor \sqrt{\log n} \rfloor$) satisfying $W(n)/\sqrt{\log n}
    \to \sqrt{c}$ and $p < \exp(-4/c)$ yet $\theta_n^{\mathrm{site}}(p) \to 0 \neq 1$.
- **Formalized resolution**: `BondPercolationBounds.lean` proves all conclusions of Propositions
  3.6 and 3.7 (`p_c^{\mathrm{bond}} \in [\exp(-4/c), \exp(-1/c)]`, (i), and (ii)) for the
  intended bond percolation function $\theta_n^{\mathrm{bond}}(p)$.

## Source & Attribution

- **Title**: *Dropout Neural Network Training Viewed from a Percolation Perspective*
- **Author(s)**: Finley Devlin, Jaron Sanders
- **Copyright**: Copyright © 2026 Finley Devlin, Jaron Sanders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.13853 (`arXiv:2512.13853v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, assumption, lemma, proposition, theorem, corollary, and
quantitative remark in the `v3` source archive (compiled from `arxiv.tex` through
`\end{document}`) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2512_13853`, backed by non-degenerate intended-domain
witnesses in `DomainInstances.lean` and compiling formalization notes counterexamples in
`Errata.lean` (with Proposition 3.3(iii) handled via its real-width theorem, discrete-width
oscillation theorem, and uninhabited-integer-hypothesis disproofs as detailed in Note 2).
Discursive philosophical remarks (e.g., heuristic motivation for modified dropout and open
questions regarding biased networks without `HasZeroUpdatesOnNoPath` in Section 4.2.2 and Section 5)
lie outside theorem-level claims.

## Module Map

- `Papers/arxiv_2512_13853.lean`: Umbrella export module for the paper formalization.
- `PaperLib/NumericalAnalysis/NeuralNetwork/ParameterSpace.lean`: Reusable real vector space,
  Hadamard product, Euclidean topology, and Borel measurability API for `NeuralNetwork.AffineLayer`.
- `Papers/arxiv_2512_13853/FeedforwardNetwork.lean`: Feedforward architectures, Hadamard filtering,
  Riesz parameter gradients, connectivity digraphs, Lemma 4.7, SGD, and dropout SGD.
- `Papers/arxiv_2512_13853/LayeredPercolation.lean`: Rectangular layered networks, bond and site
  percolation models, dropconnect and original-dropout filter distributions, and critical thresholds.
- `Papers/arxiv_2512_13853/SitePercolation.lean`: Exact site percolation crossing probability,
  noncritical and critical logarithmic width scaling phase transitions (Propositions 3.2–3.3), and
  Auxiliary Lemmas A.1–A.2.
- `Papers/arxiv_2512_13853/BondPercolation.lean`: Bond percolation Markov chain path-sum formula,
  transition matrix representation, and Chernoff / two-sided upper and lower crossing bounds
  (Proposition 3.5).
- `Papers/arxiv_2512_13853/BondPercolationBounds.lean`: Noncritical and critical bond percolation
  scaling regimes (Propositions 3.6–3.7), coupling monotonicity in parameter and width, and
  site–bond coupling comparison.
- `Papers/arxiv_2512_13853/DropoutBreakdown.lean`: Uniform moment bounds, step-wise dropout
  SGD breakdown bound (Theorem 4.3, including almost-sure zero updates), and dropconnect /
  original-dropout collapse regimes (Corollary 4.4).
- `Papers/arxiv_2512_13853/BiasFreeDropout.lean`: Bias-free zero-gradient criterion (Lemma 4.8),
  modified dropout filter, and unmodified / modified dropout risk decompositions.
- `Papers/arxiv_2512_13853/Errata.lean`: Compiling counterexamples documenting the source
  discrepancies in [Formalization Notes](#formalization-notes).
- `Papers/arxiv_2512_13853/DomainInstances.lean`: Concrete intended-domain non-vacuity witnesses
  for nonlinear SGD (`IsSGDProcess`), deep bias-free dropconnect breakdown, deep biased nonlinear
  modified dropout risk decomposition, and `v3` scaling regimes.

## Source Correspondence

| Source Item (`arXiv:2512.13853v3`) | Lean 4 Declaration(s) (`Papers.arxiv_2512_13853`) | Module |
|:--- |:--- |:--- |
| Def 2.1 (`\label{def:2:deep_feedforward_nn}`, `background.tex:14`) | `Architecture`, `constWidthArch`, `IsDeep`, `IsShallow`, `NetworkParams`, `layerMap`, `evalUpTo`, `eval` | `FeedforwardNetwork.lean` |
| Def 2.2 & Fig 2 (`\label{def:2:NN_connec}`, `background.tex:51,58`) | `Neuron`, `connectivityDigraph`, `IsReachableAt`, `connectedOutputs`; see `## Formalization Notes` | `FeedforwardNetwork.lean`, `Errata.lean` |
| Def 2.3 & Ass 2.4–2.5 (`\label{def:2:SGD}`, `ass:2:SO:*`, `background.tex:91`) | `HasBoundedSecondMoment`, `IsUnbiasedGradientEstimator`, `IsSGDStepSize`, `IsSGDProcess`, `sgdStep`, `sgdIter`, `isSGDProcess_sgdGradEst` | `FeedforwardNetwork.lean`, `DomainInstances.lean` |
| Def 2.6 (`\label{def:2:dropout_sgd}`, `background.tex:135`, `fig:2:dropout_samples`) | `dropoutSgdStep`, `dropoutSgdIter`, `dropconnectPMF`, `siteDropoutPMF` | `FeedforwardNetwork.lean`, `LayeredPercolation.lean` |
| Remark 2.7 (`background.tex:197`, removal probability convention) | `bondLayerProbWeight`, `siteLayerProbWeight`, `dropconnectPMF`, `siteDropoutPMF` | `LayeredPercolation.lean` |
| Def 2.8 & Remark 2.9 (`background.tex:207,217`, Rectangular Layered Network) | `RectVertex`, `rectLayeredDigraph` | `LayeredPercolation.lean` |
| Def 2.10 (`\label{def:rect_layered_perc}`, `background.tex:227`, Bond & Site Percolation) | `BondConfig`, `bondSubdigraph`, `bondPercolationPMF`, `SiteConfig`, `siteInducedDigraph`, `sitePercolationPMF` | `LayeredPercolation.lean` |
| Def 2.11 (`\label{def:2:percolation_function}`, `background.tex:267`) | `bondConnectedOutputs`, `siteConnectedOutputs`, `thetaBond`, `thetaSite`, `hasLaw_dropconnectPMF_real_pathEvent`, `hasLaw_siteDropoutPMF_real_pathEvent` | `LayeredPercolation.lean` |
| Def 2.12 & Remark 2.13 (`background.tex:307,324`, Critical Threshold) | `critThreshold`, `siteCritThreshold`, `bondCritThreshold` | `LayeredPercolation.lean` |
| Prop 3.1 (`\label{prop:3:site:1}`, `percolation_theory.tex:14`) | `thetaSite_eq` | `SitePercolation.lean` |
| Prop 3.2 (`\label{prop:3:site:2:trivial}`, `percolation_theory.tex:20`) | `tendsto_thetaSite_one_of_omega_log`, `siteCritThreshold_eq_one_of_omega_log`, `tendsto_thetaSite_zero_of_isLittleO_log`, `siteCritThreshold_eq_zero_of_isLittleO_log` | `SitePercolation.lean`, `DomainInstances.lean` |
| Prop 3.3 (`\label{prop:3:site:2:critical}`, `percolation_theory.tex:33`) | `tendsto_thetaSite_one_of_tendsto_div_log_lt`, `tendsto_thetaSite_zero_of_tendsto_div_log_gt`, `siteCritThreshold_eq_exp_neg_inv_of_tendsto_div_log`, `tendsto_one_sub_rpow_pow_exp_neg_one_of_sub_mul_log_tendsto_zero`, `tendsto_sInf_abs_thetaSite_sub_Icc_zero_of_tau_eq_one_of_eq`; see `## Formalization Notes` | `SitePercolation.lean`, `Errata.lean`, `DomainInstances.lean` |
| Remark (`percolation_theory.tex:62`, $W = O(\log L)$) | `exists_prob_tendsto_thetaSite_zero_of_isBigO_log`, `tendsto_width_div_depth_zero_of_isBigO_log` | `SitePercolation.lean` |
| Lemma 3.4 (`\label{lemma:3:bond:complete}`, `eq:3:bond:theta_exact`, `percolation_theory.tex:86`) | `bondTransitionProb`, `thetaBond_eq_sum_prod` | `BondPercolation.lean` |
| Prop 3.5 (`\label{prop:3:bond:1}`, `percolation_theory.tex:110`) | `rpow_bondChernoffExponent_eq`, `one_sub_max_zero_chernoff_pow_le_thetaBond`, `one_sub_chernoff_pow_le_thetaBond`, `one_sub_pow_le_thetaBond`, `thetaBond_le_one_sub_pow_sq`; see `## Formalization Notes` | `BondPercolation.lean`, `Errata.lean`, `DomainInstances.lean` |
| Prop 3.6 (`\label{prop:3:bond:2:trivial}`, `percolation_theory.tex:135`) | `tendsto_thetaBond_one_of_omega_sqrt_log`, `bondCritThreshold_eq_one_of_omega_sqrt_log`, `tendsto_thetaBond_zero_of_isLittleO_sqrt_log`, `bondCritThreshold_eq_zero_of_isLittleO_sqrt_log` | `BondPercolationBounds.lean`, `DomainInstances.lean` |
| Prop 3.7 (`\label{prop:3:bond:2:critical}`, `percolation_theory.tex:148`) | `tendsto_thetaBond_one_of_tendsto_div_sqrt_log_lt`, `tendsto_thetaBond_zero_of_tendsto_div_sqrt_log_gt`, `bondCritThreshold_mem_Icc_of_tendsto_div_sqrt_log`; see `## Formalization Notes` | `BondPercolationBounds.lean`, `Errata.lean`, `DomainInstances.lean` |
| Remark 3.8 (`percolation_theory.tex:174`, Markov transition matrix) | `bondTransitionMatrix`, `thetaBond_eq_one_sub_matrix_pow` | `BondPercolation.lean` |
| Lemma 3.9 (`\label{lemma:3:bond:monotonic_p}`, `percolation_theory.tex:185`) | `thetaBond_antitone_prob` | `BondPercolationBounds.lean` |
| Lemma 3.10 (`\label{lemma:3:bond:monotonic_w}`, `percolation_theory.tex:190`) | `thetaBond_mono_width` | `BondPercolationBounds.lean` |
| Lemma 3.11 (`\label{lemma:3:connection}`, `percolation_theory.tex:211`) | `thetaBond_le_thetaSite_pow`, `thetaBond_le_one_sub_pow_sq_pow` | `BondPercolationBounds.lean` |
| Ass 4.1 (`\label{ass:4:second_moment}`, `breakdown_dropout.tex:37`) | `HasUniformSecondMomentBound`, `HasUniformGradientMomentBound`, `hasUniformGradientMomentBound_of_secondMoment` | `DropoutBreakdown.lean` |
| Ass 4.2 (`\label{ass:4:zero_updates}`, `breakdown_dropout.tex:41`) | `HasZeroUpdatesOnNoPath`, `HasZeroUpdatesOnNoPathAE`, `pathEvent` | `FeedforwardNetwork.lean`, `DomainInstances.lean` |
| Theorem 4.3 (`\label{thm:4:main}`, `breakdown_dropout.tex:47`) | `exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_ae`, `exists_pos_integral_paramNorm_dropoutSgdIter_sub_le`, `exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_of_iIndepFun_ae`, `dropconnect_sub_le_ae_concrete` | `DropoutBreakdown.lean`, `DomainInstances.lean` |
| Corollary 4.4 & gradient norm bound (`\label{cor:4:constantW}`, `breakdown_dropout.tex:85,157,171`) | `exists_pos_integral_paramNorm_dropconnect_sub_le_ae`, `exists_pos_integral_paramNorm_dropconnect_sub_le`, `tendsto_integral_paramNorm_dropconnect_sub_zero_of_*`, `tendsto_mul_pow_sq_atTop_of_isLittleO_sqrt_log`, `exists_pos_integral_paramNorm_siteDropout_sub_le_ae`, `exists_pos_integral_paramNorm_siteDropout_sub_le`, `tendsto_integral_paramNorm_siteDropout_sub_zero_of_*`, `expected_filtered_grad_le_ae`, `exists_pos_expected_filtered_grad_le_ae`, `tendsto_integral_paramNorm_dropconnect_concrete` | `DropoutBreakdown.lean`, `DomainInstances.lean` |
| Ass 4.5 (`\label{ass:4:int:no_bias}`, `breakdown_dropout.tex:186`) | `HasZeroAtOriginActivations`, `IsBiasFreeParams`, `evalBiasFree` | `BiasFreeDropout.lean` |
| Ass 4.6 (`\label{ass:4:int:grad_est}`, `breakdown_dropout.tex:190`) | `empiricalGradEst`, `biasFreeEmpiricalGradEst` | `BiasFreeDropout.lean` |
| Lemma 4.7 (`\label{lemma:4:no_path}`, `breakdown_dropout.tex:214`) | `eval_eq_eval_zero_of_connectedOutputs_empty` | `FeedforwardNetwork.lean` |
| Lemma 4.8 (`\label{lemma:4:no_bias_works}`, `breakdown_dropout.tex:220`) | `hasZeroUpdatesOnNoPath_of_biasFree`, `hasZeroUpdatesOnNoPath_empiricalGradEst_of_isBiasFreeFilter`, `hasZeroUpdatesOnNoPath_sqLoss_of_biasFree`, `hasZeroUpdatesOnNoPath_linearDeepArch_sqLoss` | `BiasFreeDropout.lean` |
| Modified dropout & risk decompositions (`\label{sec:4:int:algo}`, `breakdown_dropout.tex:224`) | `modifiedFilter`, `hasZeroUpdatesOnNoPath_modifiedFilter`, `dropoutRisk`, `dropoutPathRisk`, `dropoutNoPathRisk`, `modifiedDropoutRisk`, `dropoutRisk_eq_decomp`, `dropoutNoPathRisk_eq_zero_input`, `modifiedDropoutRisk_eq_decomp`, `mod_*` | `BiasFreeDropout.lean`, `DomainInstances.lean` |
| Lemmas A.1–A.2 & Remark A.3 (`\label{lemma:3:proofs:np0}`, `npinfty`, `remaining_proofs.tex:5,26,39`) | `tendsto_one_sub_pow_pow_one_of_tendsto_mul_pow_zero`, `tendsto_one_sub_pow_pow_zero_of_tendsto_mul_pow_atTop`, `tendsto_one_sub_pow_scaled_one`, `tendsto_one_sub_pow_scaled_zero` | `SitePercolation.lean` |

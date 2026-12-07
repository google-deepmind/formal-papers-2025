# Study of Weaving Frames in Krein Spaces (`arXiv:2502.20716v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Avinash Bhardwaj and Animesh Bhandari, *Study of weaving frames in Krein
spaces* (`arXiv:2502.20716v1`, *Can. Math. Bull.* 69 (2026), 456–471), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source
`Bhardwaj_Bhandari.tex` of Avinash Bhardwaj and Animesh Bhandari,
*Study of weaving frames in Krein spaces* (`arXiv:2502.20716v1`, *Can. Math. Bull.* 69 (2026),
456–471).

### 1. Theorem 2.11 (`Bhardwaj_Bhandari.tex`, lines 468–521)

#### 1(a). Orthogonal projection restriction $P|_{Z_{\sigma^c}}$ (line 476 and line 488)

Item (2) of Theorem 2.11 states that for two frames $\{z_n\}_{n=1}^\infty$ and
$\{z'_n\}_{n=1}^\infty$ on a Krein space $(\mathcal{K}, [\cdot, \cdot])$, every
$\sigma \subset \mathbb{N}$, $Z_\sigma = \overline{\operatorname{span}}\{z_n\}_{n \in \sigma}$,
$Z_{\sigma^c} = \overline{\operatorname{span}}\{z'_n\}_{n \in \sigma^c}$, and $P$ the orthogonal
projection of $\mathcal{K}$ onto $Z_\sigma^\perp$, the restriction $P|_{Z_{\sigma^c}}$ is the
orthogonal projection onto $Z_\sigma^\perp$ (and the proof on line 488 states that
$\{z'_n\}_{n \in \sigma^c}$ spans $Z_\sigma^\perp$).

In general, $Z_{\sigma^c}$ need not contain $Z_\sigma^\perp$, and $P(Z_{\sigma^c})$ need not even
lie inside $Z_{\sigma^c}$. In `Papers.arxiv_2502_20716.theorem_2_11_counterexample_proj_restriction`
and `Papers.arxiv_2502_20716.theorem_2_11_counterexample_orth_proj_restriction`
(`Papers/arxiv_2502_20716/ProjectionAndJWeaving.lean`), we construct an explicit counterexample on
$(\mathbb{C}^2, \operatorname{diag}(1, -1))$ with
$$z_1 = (1, 0), \quad z_2 = (0, 1), \quad z'_1 = (1, 0), \quad z'_2 = (1, 1), \quad \sigma = \{1\}.$$
Here $\{z_n\}_{n=1}^2$ and $\{z'_n\}_{n=1}^2$ are Krein weaving frames with universal bounds
$(1/3, 3)$, $Z_\sigma^\perp = \operatorname{span}\{(0, 1)\}$, and
$Z_{\sigma^c} = \operatorname{span}\{(1, 1)\}$, so $P(z'_2) = (0, 1) \notin Z_{\sigma^c}$ and
$Z_\sigma^\perp \not\subseteq Z_{\sigma^c}$ for the orthogonal projection $P = P_{Z_\sigma^\perp}$
(and likewise for $P_{K_\sigma}$).

What holds unconditionally in the forward direction is that for every $\sigma$, the projected
families $\{P_{K_\sigma}(J z'_i)\}_{i \in \sigma^c}$ on $K_\sigma = Z_\sigma^{[\perp]}$ and
$\{P_{Z_\sigma^\perp}(z'_i)\}_{i \in \sigma^c}$ on $Z_\sigma^\perp$ are $(\alpha, \beta)$-Hilbert
frames (`Papers.arxiv_2502_20716.theorem_2_11_forward`).

#### 1(b). Uniformity of subspace frame bounds, cross-term coupling, and failure of the literal converse (lines 498–521)

In the converse proof (`Bhardwaj_Bhandari.tex`, lines 500–520), line 500 claims that $\{z_n\}_{n \in \sigma}$
is always a frame for $Z_\sigma$ with bounds $(\alpha_1, \beta_1)$ (and $\{P z'_n\}_{n \in \sigma^c}$
has bounds $(\alpha_2, \beta_2)$) chosen per $\sigma$ without uniformity across $\sigma$, and the
final step drops cross terms between $k_\sigma$ and $k_\sigma^\perp$ to claim universal weaving
bounds $(\min(\alpha_1, \alpha_2), \beta_1 + \beta_2)$. In infinite dimensions, $\{z_n\}_{n \in \sigma}$
need not be a frame for $Z_\sigma$: in `Papers.arxiv_2502_20716.theorem_2_11_counterexample_converse`,
we construct two Krein frames on $(\ell^2(\mathbb{N}, \mathbb{C}), \operatorname{diag}(-1, 1, -1, \dots))$
that satisfy every condition of Theorem 2.11(2) for every $\sigma \subseteq \mathbb{N}$—including
$Z_\sigma^\perp \subseteq Z_{\sigma^c}$ (so $P|_{Z_{\sigma^c}}$ is the orthogonal projection onto
$Z_\sigma^\perp$) and $\{P z'_n\}_{n \in \sigma^c}$ being a $(1, 1)$-frame for $Z_\sigma^\perp$—yet
fail to be Krein weaving frames at $\sigma = \{2k + 1 : k \ge 0\}$.

Because Definition 2.1 requires universal frame bounds $0 < \alpha \le \beta < \infty$ independent of
$\sigma$, `Papers.arxiv_2502_20716.theorem_2_11_converse` (and its literal-$P_{Z_\sigma^\perp}$
form `Papers.arxiv_2502_20716.theorem_2_11_converse_orth`) assumes uniform subspace frame bounds
$(\alpha_1, \beta_1)$ on $\{z_i \mid i \in \sigma\}$ over $Z_\sigma$ and $(\alpha_2, \beta_2)$ on
the projected family over $K_\sigma$ or $Z_\sigma^\perp$ (with $\alpha_1, \alpha_2 > 0$ independent of
$\sigma$), alongside the global frame upper bounds $B_1, B_2$ of $\{z_i\}$ and $\{z'_i\}$. Resolving
the cross-term coupling in the orthogonal decomposition $k = k_\sigma + k_\sigma^\perp$ via
$\delta = \frac{\alpha_2}{4(B_2 + 1)}$ yields the universal Krein weaving frame bounds
$$\alpha^* = \min\!\left(\frac{\alpha_1 \delta}{1 + \delta},\; \frac{\alpha_2}{4(1 + \delta)}\right),
  \qquad \beta^* = \max(B_1 + B_2, \alpha^*).$$
As shown by `Papers.arxiv_2502_20716.theorem_2_11_hZ_not_necessary`, the uniform subspace lower
bound hypothesis on $\{z_i \mid i \in \sigma\}$ is strictly sufficient rather than necessary in
infinite dimensions.

### 2. Examples 2.8–2.9 (`Bhardwaj_Bhandari.tex`, lines 411–427)

In Example 2.8 (line 414) and Example 2.9 (line 422), the text lists upper frame bounds $\beta = 2$
and $\beta = 3$ for $\{k_1, k_2\} = \{(1, 0), (0, 2)\}$ and $\{(1, 0), (0, 3)\}$, respectively.
Because $|[(x_1, x_2), (0, 2)]|^2 = 4 x_2^2$ and $|[(x_1, x_2), (0, 3)]|^2 = 9 x_2^2$, the sharp
upper frame bounds are $\beta = 4$ and $\beta = 9$. The formalizations `example_2_8` and
`example_2_9` use the true bounds $(1, 4)$ and $(1, 9)$, for which the perturbation inequalities
$\|I - U\|^2 = 0.04 < 1/4$ and $\|I - U\|^2 = 4 \ge 1/9$ hold as claimed.

### 3. Section 3: Error Operator $E$ and Theorem 3.1 (`Bhardwaj_Bhandari.tex`, lines 698–763)

#### Countably infinite erasure error operator $E$ (lines 698–702)

In `Bhardwaj_Bhandari.tex` (lines 698–702), the auxiliary erasure error operator
$$E = \sum_{n \in \sigma} \delta_n\, z_n \otimes S_1^{-1} z_n +
  \sum_{n \in \sigma^c} \delta_n\, z'_n \otimes S_2^{-1} z'_n$$
is defined for infinite-index Krein frames $\{z_n\}_{n=1}^\infty$, $\{z'_n\}_{n=1}^\infty$ and
$\sigma \subset \mathbb{N}$ with Dirac-delta erasure indicators $\delta_n$. In
`Papers/arxiv_2502_20716/ProbabilisticErasure.lean`, `erasureErrorOp` is defined on arbitrary
(possibly countably infinite) index types $\iota$ via bounded-weight synthesis and analysis
operators under the bounded-weights guard `∃ C : ℝ, ∀ i, |δ i| ≤ C` (automatically satisfied by
$\{0, 1\}$-valued indicators and finite index types), converging strongly in norm on $\mathcal{K}$
(`erasureErrorOp_apply`, `hasSum_erasureErrorOp_weaveFamily`, `erasureErrorOp_one_self_apply`, and
the $\mathbb{N}$-indexed witness `erasureErrorOp_nat_witness`).

#### Missing outer fundamental symmetry $J$ in the reconstruction formula $\hat{k}$ (lines 715–720)

Theorem 3.1 considers uniform tight weaving frames $\{z_n\}_{n=1}^m$ and $\{z'_n\}_{n=1}^m$ in
$(\mathbb{R}^n, [\cdot, \cdot]_J)$ with $\|z_n\|_J = \sqrt{n} = \|z'_n\|_J$ (which forces the
tight frame constant to equal $m$ whenever $n > 0$, proved in
`Papers.arxiv_2502_20716.isKreinFrame_tight_const_eq_card`) and defines the reconstructed vector
under Bernoulli($1/2$) erasures $\tilde{\delta}_n^{p_n}$ by
$$\hat{k} = \frac{2}{m}\left[\sum_{n \in \sigma} \tilde{\delta}_n^{p_n} [k, z_n] z_n +
  \sum_{n \in \sigma^c} \tilde{\delta}_n^{p_n} [k, z'_n] z'_n\right],$$
claiming $\mathbb{E}\|\hat{k} - k\|_J \le M \epsilon \|k\|_J$ whenever
$\epsilon^2 \ge \frac{n}{m}\log(n)$.

For a tight Krein frame $\{w_n\}_{n=1}^m$ with frame bound $m$, the Krein frame operator satisfies
$$S_w k = \sum_{n=1}^m [k, w_n] J w_n = m k, \qquad\text{so}\qquad
  \sum_{n=1}^m [k, w_n] w_n = m J k$$
(`Papers.arxiv_2502_20716.sum_kreinInner_smul_eq_smul_J` in
`Papers/arxiv_2502_20716/ProbabilisticErasure.lean`). Taking expectations over
$\tilde{\delta}_n^{p_n} \sim \operatorname{Bernoulli}(1/2)$ therefore gives
$\mathbb{E}[\hat{k}] = J k$ rather than $k$. On any indefinite Krein space where
$J \ne \mathcal{I}_{\mathbb{R}^n}$, the unadjusted estimator $\hat{k}$ retains a deterministic
bias $(J - \mathcal{I}_{\mathbb{R}^n})k$ independent of $m$, violating
$\mathbb{E}\|\hat{k} - k\|_J \le M \epsilon \|k\|_J$ for arbitrarily large $m$ and small $\epsilon$
(`Papers.arxiv_2502_20716.theorem_3_1_counterexample_indefinite_unadjusted` on
$(\mathbb{R}^2, \operatorname{diag}(1, -1))$).

Applying the outer fundamental symmetry $J$ to define the Krein-adjusted estimator
$$\hat{k}_J = J \hat{k} = \frac{2}{m} J \left[\sum_{n \in \sigma} \tilde{\delta}_n^{p_n}
  [k, z_n] z_n + \sum_{n \in \sigma^c} \tilde{\delta}_n^{p_n} [k, z'_n] z'_n\right]$$
(`Papers.arxiv_2502_20716.kHatKrein`) yields the exact Rademacher error representation
$$\hat{k}_J - k = \frac{1}{m} J \sum_{n=1}^m (2\tilde{\delta}_n^{p_n} - 1)[k, w_n] w_n$$
(`Papers.arxiv_2502_20716.kHatKrein_sub_eq`), for which the error estimate
$\mathbb{E}\|\hat{k}_J - k\|_J \le 17 \epsilon \|k\|_J$ holds unconditionally in every Krein
signature (`Papers.arxiv_2502_20716.theorem_3_1`, illustrated on a signature-$(1, 1)$ tight
weaving frame in `theorem_3_1_nonvacuity_indefinite_witness`) and coincides with the paper's formula
$\hat{k}$ in the positive-definite case $J = \mathcal{I}_{\mathbb{R}^n}$
(`Papers.arxiv_2502_20716.theorem_3_1_positive_definite`).

#### Dimension condition $n \ge 2$

The formalization (`Papers.arxiv_2502_20716.theorem_3_1` and
`Papers.arxiv_2502_20716.theorem_3_1_positive_definite`) includes the explicit dimension hypothesis
`hn : 2 ≤ n` (together with `hm : 0 < m`). At $n = 1$, $\log(1) = 0$ renders the condition
$\frac{n}{m}\log(n) \le \epsilon^2$ vacuous for every $\epsilon > 0$ regardless of $m$, whereas for
fixed $m$ the expected erasure error remains bounded away from $0$ as $\epsilon \to 0^+$
(`Papers.arxiv_2502_20716.theorem_3_1_counterexample_dim_one`).

## Source & Attribution

- **Title**: *Study of weaving frames in Krein spaces*
- **Author(s)**: Avinash Bhardwaj, Animesh Bhandari
- **Copyright**: Copyright © 2025 Avinash Bhardwaj, Animesh Bhandari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20716 (`arXiv:2502.20716v1`); DOI: https://doi.org/10.4153/S0008439525101264; Can. Math. Bull. 69 (2026) 456-471
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, examples, propositions, theorems, and remarks in Sections 2
and 3 of `arXiv:2502.20716v1`:

- **Section 2 (`Papers.arxiv_2502_20716.Weaving`,
  `Papers.arxiv_2502_20716.ProjectionAndJWeaving`, and `Papers.arxiv_2502_20716.JWeaving`)**:
  Krein weaving frames (Definition 2.1), the weaving Krein frame operator and its $J$-adjoint,
  fundamental-symmetry equivalence (Theorem 2.3), perturbation and operator-image stability results
  (Propositions 2.5, 2.7, and 2.10), orthogonal-projection characterizations (Theorem 2.11),
  $J$-frames and $J$-weaving frames (Definitions 2.12 and 2.14, Remark 2.13, Proposition 2.17, and
  Theorem 2.18), and all concrete examples and non-examples (Examples 2.2, 2.4, 2.6, 2.8, 2.9,
  2.15, and 2.16).
- **Section 3 (`Papers.arxiv_2502_20716.ProbabilisticErasure`)**: Rank-one Krein tensor operators
  and the woven erasure error operator $E$ on arbitrary (including countably infinite $\mathbb{N}$)
  index sets, the exact Rademacher expansion of the Krein-adjusted reconstruction $\hat{k}_J$, and
  the probabilistic erasure expectation bound $\mathbb{E}\|\hat{k}_J - k\|_J \le 17\epsilon\|k\|_J$
  (Theorem 3.1), together with counterexamples for the unadjusted estimator $\hat{k}$ and $n = 1$,
  plus a joint non-vacuity witness on $(\mathbb{R}^2, \operatorname{diag}(1, -1))$.

Mathematical discrepancies in the source paper—regarding projection restrictions, subset frame
claims, and uniform bounds in Theorem 2.11, upper frame bounds in Examples 2.8–2.9, and the missing
outer fundamental symmetry $J$ and dimension guard $n \ge 2$ in Section 3—are documented with
compiling counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Item (`arXiv:2502.20716v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Definition 2.1 & weaving frame operator | `Papers/arxiv_2502_20716/Weaving.lean` | `weavingFrames_iff`, `weavingFrames_iff_split`, `weavingFrameOp`, `kreinAdjoint_weavingFrameOp` |
| Example 2.2 | `Papers/arxiv_2502_20716/Weaving.lean` | `example_2_2_positive`, `example_2_2_negative` |
| Theorem 2.3 | `Papers/arxiv_2502_20716/Weaving.lean` | `fundamentalSymmetry_sq_eq_id`, `fundamentalSymmetry_kreinSelfAdjoint`, `theorem_2_3` |
| Example 2.4 | `Papers/arxiv_2502_20716/Weaving.lean` | `EllTwoComplex`, `example24J`, `example_2_4` |
| Proposition 2.5 & Example 2.6 | `Papers/arxiv_2502_20716/Weaving.lean` | `proposition_2_5_lower_bound`, `proposition_2_5`, `example_2_6` |
| Proposition 2.7 & Examples 2.8–2.9 | `Papers/arxiv_2502_20716/Weaving.lean` | `proposition_2_7`, `example_2_8`, `example_2_9` |
| Proposition 2.10 | `Papers/arxiv_2502_20716/Weaving.lean` | `proposition_2_10` |
| Theorem 2.11 | `Papers/arxiv_2502_20716/ProjectionAndJWeaving.lean` | `theorem_2_11_forward`, `theorem_2_11_converse`, `theorem_2_11_converse_orth`, `theorem_2_11_counterexample_proj_restriction`, `theorem_2_11_counterexample_orth_proj_restriction`, `theorem_2_11_counterexample_converse`, `theorem_2_11_hZ_not_necessary` |
| Definition 2.12 & Remark 2.13 | `Papers/arxiv_2502_20716/JWeaving.lean` | `posSynthesisRange`, `negSynthesisRange`, `isJFrame_iff`, `remark_2_13_span_le_pos`, `remark_2_13_span_le_neg`, `remark_2_13_range_synthesis_eq_sup` |
| Definition 2.14, Examples 2.15–2.16 | `Papers/arxiv_2502_20716/JWeaving.lean` | `areJWeavingFrames_iff`, `areJWeavingFrames_sup_eq_top`, `example_2_15`, `example_2_16` |
| Proposition 2.17 & Theorem 2.18 | `Papers/arxiv_2502_20716/JWeaving.lean` | `proposition_2_17`, `theorem_2_18` |
| Section 3 error operator & Theorem 3.1 | `Papers/arxiv_2502_20716/ProbabilisticErasure.lean` | `kreinRankOneOp`, `erasureErrorOp`, `erasureErrorOp_apply`, `erasureErrorOp_nat_witness`, `kHatKrein`, `isKreinFrame_tight_const_eq_card`, `theorem_3_1`, `theorem_3_1_positive_definite`, `theorem_3_1_counterexample_indefinite_unadjusted`, `theorem_3_1_counterexample_dim_one`, `theorem_3_1_nonvacuity_indefinite_witness` |

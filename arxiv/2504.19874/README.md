# TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate (`arXiv:2504.19874v1`)

Lean 4 formalization of *TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate*
by Amir Zandieh, Majid Daliri, Majid Hadian, and Vahab Mirrokni (`arXiv:2504.19874v1`).

All modules compile `sorry`-free with zero warnings under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate*
- **Author(s)**: Amir Zandieh, Majid Daliri, Majid Hadian, Vahab Mirrokni
- **Copyright**: Copyright © 2025 Amir Zandieh, Majid Daliri, Majid Hadian, Vahab Mirrokni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19874 (`arXiv:2504.19874v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2504_19874.SphereCoord` | Exact coordinate marginal density on $S^{d-1}$ (Lemma 1), moments, pointwise & $L^1$/total-variation Gaussian convergence, Haar orthogonal rotation distribution. |
| `Papers.arxiv_2504_19874.QJL` | 1-bit Quantized Johnson–Lindenstrauss (QJL) transform (Definition 1), unbiasedness and variance bound (Lemma 4), and norm-rescaled residual error bounds. |
| `Papers.arxiv_2504_19874.PanterDite` | Local non-asymptotic Panter–Dite variance bound for strictly positive $C^1$ log-concave densities via optimal companding coordinates. |
| `Papers.arxiv_2504_19874.ScalarQuantizer` | 1D $k$-means / Lloyd–Max scalar quantization objective (Equation 4), measurable nearest-centroid encoding, existence of optimal codebooks, exact $b = 0$ and sharp $b = 1$ bounds, and non-asymptotic distortion rate bound $d \cdot \mathcal{C}(f_X, b) \le \frac{\sqrt{3}\pi}{2} \cdot 4^{-b}$ for all $d \ge 2, b \ge 0$. |
| `Papers.arxiv_2504_19874.TurboQuant` | $\mathrm{TurboQuant}_{\mathrm{mse}}$ (Algorithm 1, Theorem 1), exact 1-bit inner-product bias analysis (Section 3.2), and $\mathrm{TurboQuant}_{\mathrm{prod}}$ (Algorithm 2, Theorem 2). |
| `Papers.arxiv_2504_19874.LowerBounds` | Shannon Lower Bound for MSE (Lemma 2) with unit-ball corollary, sharp spherical-cap measure bound, repaired $(d-1)$-dimensional sphere SLB (Lemma 3), repaired minimax lower bounds for randomized quantizers (Theorem 3) with asymptotic recovery as $d \to \infty$, and exact $b = 0$ lower bound. |
| `Papers.arxiv_2504_19874.Counterexamples` | Formal counterexamples to the literal finite-$d$ statements of Lemma 3 and Theorem 3 ($d = 1$ and $d = 2$), plus unconditional non-vacuity witnesses for headline theorems. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2504_19874`.

| Paper Reference | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| **Section 3.1, Lemma 1** (`lem_coord_dist`) | Exact coordinate PDF $f_X(x) = \frac{\Gamma(d/2)}{\sqrt{\pi}\Gamma((d-1)/2)}(1 - x^2)^{(d-3)/2}$ on $(-1, 1)$ for $X \sim \mathrm{Unif}(S^{d-1})$, and convergence to $\mathcal{N}(0, 1/d)$ | `sphereCoordPDF`, `lemma_coordinate_distribution`, `tendsto_rescaled_sphereCoordPDF_gaussian`, `tendsto_l1_sphereCoordPDF_gaussian`, `map_coord_rotateUnitVec_haarOrthogonalMeasure` |
| **Section 3.1, Eq. (4)** | 1D continuous $k$-means scalar quantization cost $\mathcal{C}(f_X, b)$ and optimal codebook | `scalarQuantCost`, `scalarQuantCost_eq_sum_voronoi`, `optimalScalarCost`, `optimalCodebook`, `d_mul_optimalScalarCost_le`, `d_mul_optimalScalarCost_one_le`, `optimalScalarCost_zero` |
| **Section 3.1, Algorithm 1** | $\mathrm{TurboQuant}_{\mathrm{mse}}$ quantizer & dequantizer | `turboQuantMseCodebook`, `turboQuantMseQuant`, `turboQuantMseDeQuant`, `turboQuantMseReconstruct` |
| **Section 3.1, Theorem 1** (`thrm_mse`) | MSE distortion bound $D_{\mathrm{mse}} \le \frac{\sqrt{3}\pi}{2} \cdot 4^{-b}$ (and exact $b = 0$, sharp $b = 1$) | `theorem_turboQuant_mse`, `theorem_turboQuant_mse_eq`, `theorem_turboQuant_mse_oneBit`, `theorem_turboQuant_mse_zeroBit` |
| **Section 3.2** | Multiplicative inner-product bias of 1-bit $\mathrm{TurboQuant}_{\mathrm{mse}}$ ($\to 2/\pi$ as $d \to \infty$) | `turboQuantMse_oneBit_inner_bias`, `tendsto_oneBit_inner_bias_factor` |
| **Section 3.2, Definition 1** (`def:QJL`) | 1-bit QJL transform $Q_{\mathrm{qjl}}, Q_{\mathrm{qjl}}^{-1}$ | `qjlSign`, `qjlQuant`, `qjlDeQuant`, `qjlMatrixMeasure` |
| **Section 3.2, Lemma 4** (`lem:QJL`) | QJL unbiasedness and variance bound $\mathrm{Var} \le \frac{\pi}{2d}\|y\|_2^2$ | `lemma_qjl_unbiased`, `lemma_qjl_variance_le`, `qjl_scaled_unbiased`, `qjl_scaled_mse_le` |
| **Section 3.2, Algorithm 2** | $\mathrm{TurboQuant}_{\mathrm{prod}}$ two-stage inner-product quantizer | `turboQuantProdMeasure`, `turboQuantProdQuant`, `turboQuantProdDeQuant`, `turboQuantProdReconstruct` |
| **Section 3.2, Theorem 2** (`thrm_prod`) | Unbiasedness and inner-product distortion bound $D_{\mathrm{prod}} \le \frac{\sqrt{3}\pi^2\|y\|_2^2}{d} \cdot 4^{-b}$ | `theorem_turboQuant_prod_unbiased`, `theorem_turboQuant_prod_distortion`, `theorem_turboQuant_prod_oneBit`, `theorem_turboQuant_prod_twoBit` |
| **Section 4, Lemma 2** (`lem_slb`) | Shannon Lower Bound $D(B) \ge \frac{d}{2\pi e} \cdot 2^{\frac{2}{d}(h(X) - B)}$ for absolutely continuous $p_X$ | `mseDistortionRate`, `lemma_slb_pointwise`, `lemma_slb`, `lemma_slb_uniformBall` |
| **Section 4, Lemma 3** (`lem_slb_random_sphere`) | Repaired sphere distortion-rate lower bound & finite-$d$ counterexamples to the literal bound | `lemma_slb_random_sphere_repaired`, `counterexample_lemma_slb_random_sphere_dim_one`, `counterexample_lemma_slb_random_sphere_dim_two` |
| **Section 4, Theorem 3** (`thrm_lower_bound`) | Repaired minimax lower bounds for randomized quantizers, asymptotic recovery as $d \to \infty$, exact $b = 0$ bound, and finite-$d$ counterexamples to the literal bound | `theorem_lower_bound_repaired`, `tendsto_lower_bound_repaired_factor`, `theorem_lower_bound_zeroBit`, `counterexample_theorem_lower_bound_dim_one`, `counterexample_theorem_lower_bound_mse_dim_two`, `counterexample_theorem_lower_bound_dim_two` |
| **Non-Vacuity Witnesses** | Concrete $d = 2, 3$ instantiations verifying joint-hypothesis satisfiability | `witness_sphereCoord_and_scalarQuant_dim_three`, `witness_qjl_and_turboQuant_dim_three`, `witness_slb_and_repaired_lower_bound` |

## Formalization Notes

During formalization, we verified all core algorithmic guarantees and identified several minor
hypotheses and finite-dimensional edge cases in the source preprint:

1. **Coordinate density domain (Lemma 1):** The continuous Beta-type density $f_X(x)$ on $(-1, 1)$
   requires $d \ge 2$ (at $d = 1$, $S^0 = \{-1, +1\}$ is discrete). For $d \ge 2$, we prove both the
   exact marginal density identity and both pointwise and $L^1$/total-variation convergence of the
   rescaled density $\frac{1}{\sqrt{d}} f_X(t / \sqrt{d})$ to the standard Gaussian density.
2. **Non-asymptotic proof of Theorem 1:** The preprint motivates the upper bound in Theorem 1 via
   the asymptotic Panter–Dite formula for high resolution. In `PanterDite.lean` and
   `ScalarQuantizer.lean`, we prove a strictly non-asymptotic local Panter–Dite inequality for
   log-concave densities and deduce that $D_{\mathrm{mse}} \le \frac{\sqrt{3}\pi}{2} \cdot 4^{-b}$
   holds unconditionally for **all** $d \ge 1$ and **all** $b \ge 0$ (together with the exact $b = 0$
   distortion $1$ and sharp $b = 1$ bound $1 - 2/\pi$).
3. **Bit-width hypothesis in Theorem 2:** Theorem 2's header assumes $b \ge 1$, while its second
   bullet writes "for any $b \ge 0$". Since Algorithm 2 allocates $b - 1$ bits to
   $\mathrm{TurboQuant}_{\mathrm{mse}}$ and $1$ bit to QJL, $b \ge 1$ is required, and our
   formalization states Theorem 2 for all $d \ge 1, b \ge 1$ (with refined $b = 1$ and $b = 2$
   corollaries matching the paper's explicit constants).
4. **Finite-dimensional counterexamples and sharp repair for Lemma 3 & Theorem 3:** The preprint
   applies the $d$-dimensional Lebesgue Shannon Lower Bound (Lemma 2) to $X \sim \mathrm{Unif}(S^{d-1})$
   by treating the $(d - 1)$-dimensional surface area of $S^{d-1}$ as a $d$-dimensional differential
   entropy, yielding the literal bounds $D(B) \ge 2^{-2B/d}$ (Lemma 3) and
   $D_{\mathrm{mse}} \ge 4^{-b}$, $D_{\mathrm{prod}} \ge d^{-1} 4^{-b}$ (Theorem 3) for all $d, b$.
   In fact, $S^{d-1}$ has $d$-dimensional Lebesgue measure $0$ and intrinsic dimension $d - 1$, so
   the literal finite-$d$ statements fail in low dimensions:
   - At **$d = 1$**: $S^0 = \{-1, +1\}$ has cardinality $2$, so any $1$-bit code achieves exact
     zero distortion ($D_{\mathrm{mse}} = D_{\mathrm{prod}} = 0 < 4^{-b}$) for every $b \ge 1$
     (`counterexample_lemma_slb_random_sphere_dim_one`,
     `counterexample_theorem_lower_bound_dim_one`).
   - At **$d = 2$**: a Haar-rotated regular $4^b$-gon on $S^1$ uses $2b$ bits per vector and
     achieves $D_{\mathrm{mse}} \le \frac{\pi^2}{3 \cdot 16^b} < 4^{-b}$ for every $b \ge 1$ and
     every $x \in S^1$, and simultaneously $D_{\mathrm{prod}} \le \frac{\pi^2}{3 \cdot 16^b} <
     \frac{1}{2} \cdot 4^{-b}$ for every $b \ge 2$ and every $x, y \in S^1$
     (`counterexample_lemma_slb_random_sphere_dim_two`,
     `counterexample_theorem_lower_bound_mse_dim_two`,
     `counterexample_theorem_lower_bound_dim_two`).

   In `LowerBounds.lean`, we prove both the exact $d$-dimensional Lebesgue SLB (Lemma 2, plus its
   unit-ball corollary `lemma_slb_uniformBall`) and sharp intrinsic $(d - 1)$-dimensional sphere
   repairs valid for all $d \ge 2$:
   - **Repaired Lemma 3 (`lemma_slb_random_sphere_repaired`):**
     $$
     \mathbb{E}[\|X - Y\|_2^2] \ge
       \frac{d - 1}{2e} \cdot \Gamma\!\left(\frac{d + 1}{2}\right)^{-\frac{2}{d - 1}} \cdot
       2^{-\frac{2B}{d - 1}} \qquad (d \ge 2,\ B \ge 0).
     $$
   - **Repaired Theorem 3 (`theorem_lower_bound_repaired`):** For all $d \ge 2$ and $b \ge 1$, every
     randomized $b$-bit quantizer satisfies
     $$
     D_{\mathrm{mse}}(Q, x) \ge \frac{d - 1}{d + 1} \cdot 2^{-\frac{2(b - 1)}{d - 1}} \cdot 4^{-b},
     \qquad
     D_{\mathrm{prod}}(Q, x, y) \ge
       \frac{1}{d} \cdot \frac{d - 1}{d + 1} \cdot 2^{-\frac{2(b - 1)}{d - 1}} \cdot 4^{-b}
     $$
     for some $x, y \in S^{d-1}$. The dimension-dependent prefactor
     $\frac{d - 1}{d + 1} \cdot 2^{-2(b - 1)/(d - 1)}$ converges to $1$ as $d \to \infty$
     (`tendsto_lower_bound_repaired_factor`), recovering the paper's exact asymptotic constants
     $4^{-b}$ and $d^{-1} 4^{-b}$. At $b = 0$, the literal bounds $1$ and $1/d$ hold
     unconditionally for all $d \ge 1$ (`theorem_lower_bound_zeroBit`).

## Building

```bash
lake build
```

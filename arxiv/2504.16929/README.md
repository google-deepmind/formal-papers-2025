# I-Con: A Unifying Framework for Representation Learning (`arXiv:2504.16929v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, equivalences, asymptotic limits, variational identities, and debiasing results from Shaden Alshammari, John Hershey, Axel Feldmann, William T. Freeman, and Mark Hamilton, *I-Con: A Unifying Framework for Representation Learning* (`arXiv:2504.16929v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Shaden Alshammari, John Hershey, Axel Feldmann, William T. Freeman, and Mark Hamilton, *I-Con: A Unifying Framework for Representation Learning*, `arXiv:2504.16929v1` (`iclr2025_conference.tex` through `\end{document}` at line 123, excluding uncompiled post-`\end{document}` lines 124–156 and un-`\input`ed draft files `sections/table-orig.tex` and `sections/table_merged.tex`). Every item below includes both a compiling Lean 4 counterexample on genuine Euclidean carriers satisfying all standing assumptions of the paper and the amended theorem.

---

### 1. Cohesion-Variance Wide-Gaussian Limit (`supplment/dimensionality-reduction.tex`, Proposition `\label{prop:var}`, lines 39–88)

#### Compiled Statement and Proof Discrepancy
Proposition `\label{prop:var}` states:
$$\mathcal{L}_{\text{cohesion-var}} = \frac{1}{n} \sum_{i,j} w_{ij} \|f_\phi(x_i) - f_\phi(x_j)\|^2 - 2\operatorname{Var}(X)$$
is an instance of I-Con in the limit $\sigma \to \infty$ when $w_{ij} = p(j \mid i)$ and $q_\phi$ is a wide Gaussian kernel. In the compiled source:
1. **Input vs. embedding variance**: Lines 41 and 76–77 subtract $2\operatorname{Var}(X)$ (the sample variance of the fixed input data $X = \{x_i\}_{i=1}^n$) rather than $2\operatorname{Var}(f_\phi(X))$ (the sample variance of the learned embeddings $f_\phi(x_i)$), even though lines 68–75 expand $\frac{1}{n^2}\sum_{i,j,k} p(j\mid i)\|f_\phi(x_i) - f_\phi(x_k)\|^2 = 2\operatorname{Var}(f_\phi(X))$.
2. **Diagonal support at $k = i$**: Line 63 defines $q_\phi(j\mid i)$ with denominator $\sum_{k \neq i} \exp(-\|f_\phi(x_i) - f_\phi(x_k)\|^2 / \sigma^2)$ ($q_\phi(i\mid i) = 0$), whereas Theorem `\label{thm:pca}` (lines 97–102) immediately specializes Proposition `\label{prop:var}` to $p_{j\mid i} = \mathbf{1}[i = j]$, where $\operatorname{supp}(p(\cdot \mid i)) = \{i\} \not\subseteq \operatorname{supp}(q_\phi(\cdot \mid i))$ and the cross-entropy diverges to $+\infty$.
3. **Proof inequalities and constant sign**: Lines 55 and 68–76 reverse the sign of $\log n$ between lines 75 and 76 ($-\log n$ becomes $+\log n$), line 74 fails to reverse $\le$ to $\ge$ when multiplying the log-sum-exp lower bound by $-p(j\mid i) \le 0$, and line 81 omits the leading minus sign on $-\log\bigl(1 - \frac{1}{n}\sum_k z_k + \frac{1}{2n}\sum_k z_k^2\bigr)$ (as well as the factor $1/2$ on $z_k^2$).

#### Compiling Lean Counterexample
In [`Papers.arxiv_2504_16929.prop_var_literal_counterexample`](Papers/arxiv_2504_16929/DimensionalityReduction.lean), on $\iota = \operatorname{Fin} 2$ with $x = (0, 1) \in \mathbb{R}^2$, $w_{ij} = \mathbf{1}[i = j]$ (`pointMassKernel id`), and embeddings $f = (0, 0)$ versus $f' = (0, 2)$:
- With full-support Gaussian $q_\sigma$, $\lim_{\sigma \to \infty} 2\sigma^2 (H(w, q_\sigma) - \log 2) = 0$ at $f = (0, 0)$ (and likewise without the factor of $2$ in the exponent) and $-2$ at $f' = (0, 2)$, whereas the literal expression with $-2\operatorname{Var}(X)$ evaluates to $-1/2$ for both $f$ and $f'$, so no $f$-independent additive constant reconciles the two.
- With off-diagonal $q_\sigma^{\text{off}}$, $q_\sigma^{\text{off}}(0 \mid 0) = 0$ while $w_{00} = 1$, so $w(\cdot \mid 0) \not\ll q_\sigma^{\text{off}}(\cdot \mid 0)$ and $D_{\mathrm{KL}}(w(\cdot \mid 0) \,\Vert\, q_\sigma^{\text{off}}(\cdot \mid 0)) = +\infty$ (`= ⊤`) for every $\sigma \in \mathbb{R}$.

#### Amended Statement
Using full-support `gaussianKernel` and $2\operatorname{Var}(f)$ (`sampleVariance f`), [`Papers.arxiv_2504_16929.cohesionVariance_gaussian_sandwich`](Papers/arxiv_2504_16929/DimensionalityReduction.lean) and [`Papers.arxiv_2504_16929.tendsto_cohesionVariance_gaussian`](Papers/arxiv_2504_16929/DimensionalityReduction.lean) prove non-asymptotic bounds and exact $\sigma \to \infty$ convergence to `cohesionVarianceLoss p f` (and [`Papers.arxiv_2504_16929.offDiagCohesion_gaussianOffDiag_sandwich`](Papers/arxiv_2504_16929/DimensionalityReduction.lean) proves the $(n-1)$-normalized off-diagonal limit when $p_{ii} = 0$).

---

### 2. Harmonic Loss Asymptotic Limit and Logarithm (`supplment/feature-learning.tex`, Theorem `\label{thm:harmonic}`, lines 179–201)

#### Compiled Statement and Proof Discrepancy
In the proof of Theorem `\label{thm:harmonic}` (`arXiv:2504.16929v1`, lines 191–200), after writing the Student-$t$ conditional distribution with $\lim_{\sigma \to 0}$ in lines 191–197 (matching Table 1, `sections/table.tex`, line 174), line 198 instead takes $\sigma \to \infty$:
$$\text{``As }\sigma \to \infty\text{, the loss function approaches }\mathcal{L} = \sum_{i \in C} \frac{(\|f_\phi(x_i) - \phi_j\|^2)^{-n}}{\sum_{k \in C} (\|f_\phi(x_i) - \phi_k\|^2)^{-n}}\text{''}$$
1. **Limit direction ($\sigma \to \infty$ vs. $\sigma \to 0^+$)**: As $\sigma \to \infty$, $(1 + \|f_\phi(x_i) - \phi_j\|^2 / ((2n-1)\sigma^2))^{-n} \to 1$, so $q(j \mid i)$ converges to the uniform distribution $1/|C|$ rather than the inverse-distance harmonic distribution; the harmonic limit occurs as $\sigma \to 0^+$ (for $n > 1/2$).
2. **Omitted $-\log$ and summation index**: Line 199 omits $-\log(\cdot)$ around the class probability and writes $\sum_{i \in C}$ instead of summing over data samples $i$.

#### Compiling Lean Counterexample
In [`Papers.arxiv_2504_16929.harmonicLoss_erratum_counterexample`](Papers/arxiv_2504_16929/SupervisedLearning.lean), on $\iota = \operatorname{Fin} 1$, $\gamma = \operatorname{Fin} 2$, $f(x_0) = 0 \in \mathbb{R}$, class prototypes $\phi = (1, 2)$, true label $y_0 = 0$, and degree $n = 1$:
- As $\sigma \to \infty$, $q_\sigma(0 \mid 0) \to 1/2$ and the I-Con loss converges to $\log 2$, whereas as $\sigma \to 0^+$, $q_\sigma(0 \mid 0) \to 4/5$ and the I-Con loss converges to $\log(5/4) \notin \{1/2, 4/5, \log 2\}$.

#### Amended Statement
[`Papers.arxiv_2504_16929.tendsto_iconDiscreteLoss_harmonicStudentTKernel_nhdsGT_zero`](Papers/arxiv_2504_16929/SupervisedLearning.lean) proves convergence as $\sigma \to 0^+$ (`𝓝[>] 0`) to the Harmonic cross-entropy loss $\sum_i -\log \frac{\|f(x_i) - \phi_{y_i}\|^{-2n}}{\sum_k \|f(x_i) - \phi_k\|^{-2n}}$ when $f(x_i) \neq \phi_k$ for all $k$ (and [`Papers.arxiv_2504_16929.tendsto_iconDiscreteLoss_harmonicStudentTKernel_match_nhdsGT_zero`](Papers/arxiv_2504_16929/SupervisedLearning.lean) proves convergence to $0$ when $f(x_i) = \phi_{y_i}$ uniquely).

---

### 3. Probabilistic K-Means I-Con Identity (`supplment/cluster-learning.tex`, Theorem `\label{thm:kmeans}`, lines 107–152)

#### Compiled Statement and Proof Discrepancy
Theorem `\label{thm:kmeans}` (`arXiv:2504.16929v1`, lines 118–120) states:
$$\mathcal{L}_{\text{c-SNE}} = \frac{1}{2\sigma^2} \mathcal{L}_{\text{Prob-k-Means}} - \sum_i H(q_\phi(\cdot \mid i)).$$
1. **Factor of $2$ in the WCSS coefficient**: By Corollary `\label{cor:1}` (lines 90–96) and the centroid expansion (lines 67–77), $\sum_{i,j} \|x_i - x_j\|^2 q_\phi(j\mid i) = 2\mathcal{L}_{\text{Prob-k-Means}}$ (at optimal centroids $\mu_c$). Dividing by $2\sigma^2$ in $\log p_\theta(j\mid i) = -\|x_i - x_j\|^2 / (2\sigma^2) - \log Z_i$ cancels the factor of $2$, yielding $\frac{1}{\sigma^2}\mathcal{L}_{\text{Prob-k-Means}}$ rather than $\frac{1}{2\sigma^2}\mathcal{L}_{\text{Prob-k-Means}}$. (In line 124 of the proof, the paper sets $2\sigma^2 = 1$, i.e. $\sigma^2 = 1/2$, where $1/\sigma^2 = 2$, and then writes $1/(2\sigma^2)$ in line 149.)
2. **Omitted partition-function term $\sum_i \log Z_i$**: The theorem display (line 119) omits $+\sum_i \log Z_i(\sigma)$ where $Z_i(\sigma) = \sum_k \exp(-\|x_i - x_k\|^2 / (2\sigma^2))$ (noted only in prose at line 151 as "up to an additive constant").

#### Compiling Lean Counterexample
In [`Papers.arxiv_2504_16929.thm_kmeans_erratum_counterexample`](Papers/arxiv_2504_16929/Clustering.lean), on $N = 2$ points $x = (0, 2) \in \mathbb{R}^2$, $m = 2$ clusters, and $\sigma = 1$, comparing the two-cluster assignment $\phi_0 = I_2$ against the merged one-cluster assignment $\phi_1 = \bigl(\begin{smallmatrix}1 & 0 \\ 1 & 0\end{smallmatrix}\bigr)$:
- The true difference $\mathcal{L}_{\text{c-SNE}}(\phi_1) - \mathcal{L}_{\text{c-SNE}}(\phi_0)$ is $2 - 2\log 2$, whereas the literal formula $\frac{1}{2\sigma^2}\mathcal{L}_{\text{Prob-k-Means}} - \sum_i H(q_\phi(\cdot \mid i))$ changes by $1 - 2\log 2$. Hence there is no $\phi$-independent constant $C$ for which the literal $1/(2\sigma^2)$ formula holds.

#### Amended Statement
[`Papers.arxiv_2504_16929.thm_kmeans_repaired`](Papers/arxiv_2504_16929/Clustering.lean) proves the exact identity for all $\sigma \neq 0$ and all row-stochastic soft cluster assignments $\phi$:
$$\mathcal{L}_{\text{c-SNE}} = \frac{1}{\sigma^2} \mathcal{L}_{\text{Prob-k-Means}} - \sum_i H(q_\phi(\cdot \mid i)) + \sum_i \log Z_i(\sigma).$$

---

### 4. Sign in Pairwise Squared-Distance Contrastive K-Means (`supplment/cluster-learning.tex`, Corollary `\label{cor:1}`, lines 81–99)

#### Compiled Statement and Proof Discrepancy
Corollary `\ref{cor:1}` (`arXiv:2504.16929v1`, lines 81–87) states that minimizing
$$\mathcal{L} = -\sum_{i,j} \|x_i - x_j\|^2 q_\phi(j \mid i)$$
with respect to $\{\phi_{ic}\}$ yields the same optimal clustering assignments as K-means. In line 96 of the proof, expanding $\|x_i - x_j\|^2 = \|x_i\|^2 - 2 x_i \cdot x_j + \|x_j\|^2$ inside the negated sum drops the minus sign and writes $\mathcal{L} = 2(-\sum_{i,j} x_i \cdot x_j q_\phi(j \mid i))$ instead of $-2\mathcal{L}_{\text{Prob-k-Means}}$. Minimizing the literal negated sum therefore **maximizes** within-cluster squared-distance distortion rather than minimizing it.

#### Compiling Lean Counterexample
In [`Papers.arxiv_2504_16929.cor_1_erratum_counterexample`](Papers/arxiv_2504_16929/Clustering.lean), on $\iota = \operatorname{Fin} 2$ with $x = (0, 2) \in \mathbb{R}^2$, the optimal two-cluster assignment $\phi_0 = I_2$ achieves K-means distortion $0$ and positive pairwise sum $0$, whereas the merged one-cluster assignment $\phi_1 = \bigl(\begin{smallmatrix}1 & 0 \\ 1 & 0\end{smallmatrix}\bigr)$ has K-means distortion $2$ and positive pairwise sum $4$; under the literal negated formula, $-\sum_{i,j} \|x_i - x_j\|^2 q_{\phi_1}(j \mid i) = -4 < 0 = -\sum_{i,j} \|x_i - x_j\|^2 q_{\phi_0}(j \mid i)$, strictly preferring the suboptimal merged clustering.

#### Amended Statement
[`Papers.arxiv_2504_16929.cor_1_pairwise_sq`](Papers/arxiv_2504_16929/Clustering.lean) and [`Papers.arxiv_2504_16929.pairwiseSqClusterLoss_le_iff_contrastiveKMeansLoss_le`](Papers/arxiv_2504_16929/Clustering.lean) prove that minimizing the positive pairwise squared-distance objective $\sum_{i,j} \|x_i - x_j\|^2 q_\phi(j \mid i) = 2\mathcal{L}_{\text{Prob-k-Means}}(x, \mu(\phi), \phi)$ over row-stochastic $\phi$ is equivalent to minimizing the contrastive inner-product objective and classical K-means.

## Source & Attribution

- **Title**: *I-Con: A Unifying Framework for Representation Learning*
- **Author(s)**: Shaden Alshammari, John Hershey, Axel Feldmann, William T. Freeman, Mark Hamilton
- **Copyright**: Copyright © 2025 Shaden Alshammari, John Hershey, Axel Feldmann, William T. Freeman, Mark Hamilton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16929 (`arXiv:2504.16929v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers all formalizable compiled mathematical definitions, propositions, theorems, and corollaries in `iclr2025_conference.tex` through `\end{document}` (`sections/3-methods.tex`, `sections/table.tex`, and `supplment/{dimensionality-reduction,feature-learning,cluster-learning,variational_methods}.tex` of `arXiv:2504.16929v1`). Empirical benchmark evaluations (`sections/4-expirments.tex`, `supplment/additional-expirment.tex`), post-`\end{document}` draft remarks (`iclr2025_conference.tex`, lines 124–156), and un-`\input`ed table drafts (`sections/table-orig.tex`, `sections/table_merged.tex`) are excluded.
- **Repaired source discrepancies**: Four compiled appendix statements (`prop:var`, `thm:harmonic`, `cor:1`, and `thm:kmeans`) contain sign, limit-direction, or constant-factor discrepancies; each is repaired with an exact theorem and accompanied by a compiling Lean counterexample documented in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2504_16929` and are re-exported by [`Papers/arxiv_2504_16929.lean`](Papers/arxiv_2504_16929/):

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2504_16929/Defs.lean) | `sections/3-methods.tex` (§3.1, Eq. `\label{eqn:icon-loss}`) | Measure-theoretic `iconMeasureLoss` (`D_KL(μ ⊗ₘ p ‖ μ ⊗ₘ q)` equivalence, a.e. zero characterization, constant-kernel mutual-information decomposition), discrete `iconDiscreteLoss` / `iconAvgLoss`, cross-entropy minus entropy decomposition, Gibbs' inequality, and bridge to `InformationTheory.klDiv` and `InformationTheory.discreteKLDiv`. |
| [`Kernels.lean`](Papers/arxiv_2504_16929/Kernels.lean) | `sections/3-methods.tex` (§§3.2–3.3.2), `sections/table.tex` | Softmax `expScoreKernel` (shift invariance, row-stochasticity), `gaussianKernel`, `gaussianKernelOffDiag`, `cosineGaussianKernel`, `cauchyKernelOffDiag`, `studentTKernel`, `uniformSetKernel`, `pointMassKernel`, `uniformDebias`, `clusterCondProb`, and `degWeightedClusterCondProb`. |
| [`AnalyticBounds.lean`](Papers/arxiv_2504_16929/AnalyticBounds.lean) | `supplment/dimensionality-reduction.tex` (L47–86), `supplment/feature-learning.tex` (L94–97) | Empirical `sampleMeanVec` and `sampleVariance` (`2 Var(f) = n⁻² ∑_{i,j} ‖f_i - f_j‖²`), AM-GM log-sum-exp lower bound, second-order bounds for `exp(-z)` and `log(1 + u)`, and softplus sandwich inequalities. |
| [`DimensionalityReduction.lean`](Papers/arxiv_2504_16929/DimensionalityReduction.lean) | `supplment/dimensionality-reduction.tex` | SNE and t-SNE as I-Con instances, non-asymptotic sandwich and $\sigma \to \infty$ cohesion-variance convergence (`prop:var` repaired + `prop_var_literal_counterexample`), and PCA variance maximization over orthogonal projections (`thm:pca`). |
| [`ContrastiveLearning.lean`](Papers/arxiv_2504_16929/ContrastiveLearning.lean) | `supplment/feature-learning.tex`, `sections/table.tex` | InfoNCE (with SimCLR, MoCo v3, LGSimCLR, and unit-norm Euclidean/cosine equivalence), t-SimCLR & t-SimCNE, VICReg (1:2 invariance-to-variance limit), Triplet Loss (non-asymptotic softplus bounds and $\sigma \to 0^+$ limit), SupCon, X-Sample Contrastive Learning, and CMC / CLIP. |
| [`SupervisedLearning.lean`](Papers/arxiv_2504_16929/SupervisedLearning.lean) | `supplment/feature-learning.tex` | Multiclass Cross-Entropy classification, Harmonic Loss ($\sigma \to 0^+$ Student-$t$ limit + `harmonicLoss_erratum_counterexample`), and Masked Language Modeling (corpus empirical distribution and single-token collapse). |
| [`Clustering.lean`](Papers/arxiv_2504_16929/Clustering.lean) | `supplment/cluster-learning.tex`, `sections/table.tex` | Classical K-means and zero-gap probabilistic relaxation, contrastive K-means optimization equivalence (`cor:1` repaired + `cor_1_erratum_counterexample`), probabilistic K-means as I-Con (`thm_kmeans_repaired` + `thm_kmeans_erratum_counterexample`), Spectral Clustering on symmetric affinity matrices and simple graphs (`cor:spectral`), Normalized Cuts (`thm:normcuts`), PMI / Mutual Information Clustering (`thm:pmi`), and Debiased InfoNCE Clustering. |
| [`VariationalAndDebiasing.lean`](Papers/arxiv_2504_16929/VariationalAndDebiasing.lean) | `supplment/variational_methods.tex`, `sections/3-methods.tex` (§§3.3.2–3.3.3) | Barber–Agakov mutual information identity and uniform-marginal lower bound, Variational Bayes ELBO and constant-kernel I-Con decomposition, uniform debiasing label-smoothing and entropy growth, and multi-step random-walk neighbor propagation. |

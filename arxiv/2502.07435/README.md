# Enhancing Finite-Difference-Based Derivative-Free Optimization Methods with Machine Learning (`arXiv:2502.07435`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Timothé Taminiau, Estelle Massart, and Geovani Nunes Grapiglia, *Enhancing finite-difference-based derivative-free optimization methods with machine learning* (`arXiv:2502.07435`).

## Formalization Notes

Source checked: `preprint.tex` (`arXiv:2502.07435v1`, dated February 10, 2025).

### 1. Exponent sign in the $S(T(\varepsilon)) \ge n$ evaluation bound (`preprint.tex:506`)

- **Location**: Section 2, `preprint.tex:501-507`, following Theorem 2.4 (Eq. (8)).
- **Printed statement**: When $S(T(\varepsilon)) \ge n$, the paper states $\eta(S(T(\varepsilon))) \le \frac{3}{2(n+1)}$ and substitutes this bound into Eq. (8) to write
  $$\mathrm{FE}(\varepsilon) \le 6 C_{\max} (f(x_0) - f_{\mathrm{low}}) \varepsilon^2 + \log_2\Big(\frac{\sigma_{\max}}{\sigma_0}\Big)(n+1) + T(\varepsilon).$$
- **Note**: In Eq. (8) (`preprint.tex:463`), the leading complexity term carries $\varepsilon^{-2}$ rather than $\varepsilon^2$. Substituting $\eta(S(T(\varepsilon))) \le \frac{3}{2(n+1)}$ into $4 \eta(S(T(\varepsilon))) (n+1) C_{\max} (f(x_0) - f_{\mathrm{low}}) \varepsilon^{-2}$ yields $6 C_{\max} (f(x_0) - f_{\mathrm{low}}) \varepsilon^{-2}$. With $\varepsilon^2$ instead of $\varepsilon^{-2}$, the printed inequality fails for small $\varepsilon > 0$.
- **Counterexample & repair (`Complexity.lean`)**:
  - `Papers.arxiv_2502_07435.printed_eq506_counterexample` constructs an explicit $n = 1$ instance on $f(x) = \frac{1}{2}\|x\|_2^2$ with $x_0 = e_0$, $\sigma_0 = \sigma_{\min} = 4$, $\rho = \frac{1}{4}$, $\gamma = 1$, $\varepsilon = \frac{1}{20}$, and exact surrogate $m_\theta = f$, verifying all standing hypotheses A1–A2 and $S(T(\varepsilon)) \ge 1$ while $\mathrm{FE}(\varepsilon)$ strictly exceeds the printed right-hand side with $\varepsilon^2$.
  - `Papers.arxiv_2502_07435.alg5State_evalCount_bound_of_ge_dim` proves the sharp bound with $\varepsilon^{-2}$:
    $$\mathrm{FE}(\varepsilon) \le 6 C_{\max} (f(x_0) - f_{\mathrm{low}}) \varepsilon^{-2} + \log_2\Big(\frac{\sigma_{\max}}{\sigma_0}\Big)(n+1) + T(\varepsilon).$$

### 2. Exponent sign in Table 1 for Sigmoid and SiLU activations (`preprint.tex:713-714`)

- **Location**: Appendix A, Table 1 (`preprint.tex:713-714`).
- **Printed statement**: Table 1 lists the Sigmoid NN and SiLU NN activation functions as
  $$[\phi(x)]_i = \frac{1}{1 + e^{[x]_i}}, \qquad [\phi(x)]_i = \frac{[x]_i}{1 + e^{[x]_i}},$$
  with $+[x]_i$ in the exponential rather than the standard sigmoid $(1 + e^{-[x]_i})^{-1}$ and SiLU $[x]_i (1 + e^{-[x]_i})^{-1}$ definitions.
- **Formalization note (`SurrogateModels.lean`)**: Both the standard definitions (`Papers.arxiv_2502_07435.logisticSigmoid` and `Papers.arxiv_2502_07435.siluAct`, with $-t$) and the literal printed Table 1 formulas (`Papers.arxiv_2502_07435.table1Sigmoid` and `Papers.arxiv_2502_07435.table1Silu`, with $+t$) are defined and proved $C^2$ (`contDiff_sigmoidNN`, `contDiff_siluNN`, `contDiff_table1SigmoidNN`, `contDiff_table1SiluNN`).

## Source & Attribution

- **Title**: *Enhancing finite-difference based derivative-free optimization methods with machine learning*
- **Author(s)**: Timothé Taminiau, Estelle Massart, Geovani Nunes Grapiglia
- **Copyright**: Copyright © 2025 Timothé Taminiau, Estelle Massart, Geovani Nunes Grapiglia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07435 (`arXiv:2502.07435`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, algorithms, lemmas, propositions, and theorems in Sections 1–3 and Appendix Table 1 of `arXiv:2502.07435` (`preprint.tex`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Sobolev learning and algorithms (`Defs.lean`)**: empirical MSE loss $L_{\mathcal{F}}(\theta)$ (Eq. (1)), Sobolev loss $L_{\mathcal{F},\mathcal{G}}(\theta)$ (Eq. (2)), forward finite-difference gradient $g_h(z)$ (Eq. (11)), standing assumptions A1–A2, `Surrogate` (Algorithm 1), Base Method (Algorithm 2), and Base Method with Surrogate Heuristic (Algorithm 3).
- **Finite-difference accuracy and Lemma 2.2 (`SmoothnessBounds.lean`)**: coordinatewise and Euclidean finite-difference error bounds, inner-loop acceptance, uniform scale bounds $\sigma_{\min} \le \sigma_k \le \sigma_{\max}$ (Eq. (4)), and per-iteration base decrease $f(x_k) - f(x_k^+) \ge \frac{1}{2 C_f} \|\nabla f(x_k)\|_2^2$ (Lemma 2.2, Eq. (5)).
- **Termination and oracle complexity (`Complexity.lean`)**: finite termination and telescopic decrease of `Surrogate` (Lemma 2.1, Eq. (3)), Armijo backtracking termination for Lipschitz-gradient surrogates, outer iteration bound $T(\varepsilon)$ (Lemma 2.3, Eq. (6)), function-evaluation complexity bound $\mathrm{FE}(\varepsilon)$ (Theorem 2.4, Eq. (8)), surrogate gain $\eta(S)$ bounds (Section 2, following Theorem 2.4), and the corrected dimension-independent rate when $S(T(\varepsilon)) \ge n$.
- **Sobolev curvature regularization and surrogate families (`SurrogateModels.lean`)**: Proposition 3.1, $C^2$ smoothness of one-hidden-layer neural network surrogates (Section 3) with SoftPlus, Sigmoid, and SiLU activations and radial basis function surrogates (Eq. (14), Table 1) with Gaussian, multiquadratic, and cubic kernels, plus concrete non-degenerate instantiation witnesses.

Section 4 and Appendix A (excluding Table 1) report empirical CUTEst numerical experiments and data profiles rather than mathematical theorems.

## Module Map

- [`Papers/arxiv_2502_07435.lean`](Papers/arxiv_2502_07435/): root module importing all components.
- [`Papers/arxiv_2502_07435/Defs.lean`](Papers/arxiv_2502_07435/Defs.lean): core losses, finite-difference operators, standing assumptions, and algorithmic trajectories.
- [`Papers/arxiv_2502_07435/SmoothnessBounds.lean`](Papers/arxiv_2502_07435/SmoothnessBounds.lean): finite-difference error analysis and Lemma 2.2.
- [`Papers/arxiv_2502_07435/Complexity.lean`](Papers/arxiv_2502_07435/Complexity.lean): Lemma 2.1, Lemma 2.3, Theorem 2.4, surrogate gain bounds, and formalization note witness.
- [`Papers/arxiv_2502_07435/SurrogateModels.lean`](Papers/arxiv_2502_07435/SurrogateModels.lean): Proposition 3.1, neural network and RBF surrogate smoothness, and instantiation witnesses.
- `## Formalization Notes`: formalization notes on source statement discrepancies.

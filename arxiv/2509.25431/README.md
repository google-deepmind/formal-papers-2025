# Generating Differentially Private Networks with a Modified Erdős-Rényi Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, mechanisms, differential privacy theorems,
distributional equivalence, and graph Laplacian spectral privacy results from
*Generating Differentially Private Networks with a Modified Erdős-Rényi Model* (`arXiv:2509.25431v1`).

## Source & Attribution

- **Title**: *Generating Differentially Private Networks with a Modified Erdős-Rényi Model*
- **Author(s)**: Huaiyuan Rao, Calvin Hawkins, Alexander Benvenuti, Matthew Hale
- **Copyright**: Copyright © 2025 Huaiyuan Rao, Calvin Hawkins, Alexander Benvenuti, Matthew Hale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25431 (`arXiv:2509.25431v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

One boundary condition in Lemma `\label{lem:norm_const}` (`root.tex:500-543`, `arXiv:2509.25431v1`, Section `\label{sec:exp_mech}`) is made explicit and repaired:

- Equation `\label{eq:og_c}` defines the normalization constant $C = \sum_{H \in \mathcal{G}_n} \exp\bigl(\varepsilon u(G, H) / \Delta u\bigr)$ using the global sensitivity $\Delta u$, while Lemma `\label{lem:norm_const}` (line 537, Equation `\label{eq:mid_c}`) substitutes $\Delta u = A$ to conclude $C = \bigl(1 + \exp(-\varepsilon / A)\bigr)^{\binom{n}{2}}$ in Equation `\label{eq:big_C}` for every $A \in \mathbb{N}$ and $\varepsilon \ge 0$.
- By Definition `\label{def:sensitivity}` and Lemma `\label{lem:sensitivity}`, the exact global sensitivity on $n = |V|$ vertices is $\Delta u = \min\bigl(A, \binom{|V|}{2}\bigr)$ (`Papers.arxiv_2509_25431.globalSensitivity_eq_min`). Thus $\Delta u = A$ holds if and only if $A \le \binom{|V|}{2}$ (for $|V| \ge 2$). Whenever $|V| \ge 2$, $\varepsilon > 0$, and $A > \binom{|V|}{2}$, we have $0 < \Delta u = \binom{|V|}{2} < A$, so `normConstDelta` equals $\bigl(1 + \exp(-\varepsilon / \binom{|V|}{2})\bigr)^{\binom{|V|}{2}}$, which is strictly smaller than $\bigl(1 + \exp(-\varepsilon / A)\bigr)^{\binom{|V|}{2}}$.
- **Downstream impact**: Mechanism `\label{mech:em}`, Mechanism `\label{mech:2}`, Theorem `\label{thm:mech1_dp}`, and Theorem `\label{thm:equiv}` are completely unaffected because they use $A$ directly in place of $\Delta u$ and rely only on the valid upper bound $\Delta u \le A$.
- **Counterexample witness** (for $n = 4$ on `Fin 4`, $A = 7 > \binom{4}{2} = 6$, $\varepsilon = 1$, and $G = K_4$ = `fig1OrigGraph`, satisfying all standing positivity assumptions $n > 0$, $A > 0$, $\varepsilon \ge 0$, and $\Delta u = 6 > 0$):
  - `Papers.arxiv_2509_25431.normConstDelta_lt_of_choose_two_lt`
  - `Papers.arxiv_2509_25431.normConstDelta_counterexample_fin4`
- **Repaired and unconditional formal statements**:
  - `Papers.arxiv_2509_25431.normConstDelta_eq` and `Papers.arxiv_2509_25431.normConstDelta_indep_of_graph`: unconditional closed form $\bigl(1 + \exp(-\varepsilon / \Delta u)\bigr)^{\binom{|V|}{2}}$ and $G$-independence for all $A \in \mathbb{N}$ and $\varepsilon \in \mathbb{R}$.
  - `Papers.arxiv_2509_25431.normConstDelta_eq_graphExpNormConst_of_le_choose_two` and `Papers.arxiv_2509_25431.normConstDelta_eq_graphExpNormConst_iff`: sharp Lemma `\label{lem:norm_const}` under $A \le \binom{|V|}{2}$.
  - `Papers.arxiv_2509_25431.sum_exp_graphUtility_div_eq_graphExpNormConst`: unconditional $A$-normalized partition sum $\bigl(1 + \exp(-\varepsilon / A)\bigr)^{\binom{|V|}{2}}$ for all $A \in \mathbb{N}$.

## Scope

- **Formalized results**: Formalizes all mathematical definitions, mechanisms, theorems, lemmas, and algorithmic
  constructions in Sections II–V of `root.tex` (`arXiv:2509.25431v1`)
  together with the four-vertex adjacency example in `Figure/Adj_pretty.tex`, including an
  edge-by-edge independent product realization of the modified Erdős–Rényi model and Algorithm 1,
  distributional equivalence with the graph exponential mechanism, and post-processing and
  budget-calibration guarantees for graph Laplacian spectra, with zero `sorry`s.
- **Outside formal theorem scope**: Empirical Monte Carlo simulation runs ($M = 1{,}000$) on the
  168-node Facebook network (`user ID 686`) and numerical plots comparing against the bounded Laplace
  mechanism in Section IV.B and Figures 2a–2b (`Figure/expn.tex`, `Figure/var.tex`) lie outside the
  formal theorem scope, while the relative spectral error metric `meanRelSpectralError` and its
  sample mean `sampleMeanRelSpectralError` are formalized with positive-denominator and zero-error
  guarantees on connected graphs.
- **Boundary condition note**: The missing upper bound $A \le \binom{n}{2}$ in Lemma `\label{lem:norm_const}`
  is documented with a counterexample and repaired statement under `## Formalization Notes` above.

## Module Architecture

All paper declarations and scoped instances live inside `namespace Papers.arxiv_2509_25431`,
exported by [Papers/arxiv_2509_25431.lean](Papers/arxiv_2509_25431/):

| Module | Source correspondence (`root.tex` / `Figure/`) | Contents |
| :--- | :--- | :--- |
| [Foundations.lean](Papers/arxiv_2509_25431/Foundations.lean) | Sections II & III.A | Discrete measurable space on `SimpleGraph V`, Fréchet–Nikodym edge metric, $A$-edge adjacency and Figure 1 4-vertex witnesses, measure/RV/graph differential privacy, sequential composition, post-processing invariance, utility function, and exact global sensitivity $\Delta u = \min(A, \binom{|V|}{2})$. |
| [GraphExponential.lean](Papers/arxiv_2509_25431/GraphExponential.lean) | Section III.B | Distance spheres $\mathcal{X}(G, k)$ and binomial cardinalities, standard $2\Delta u$-scaled exponential mechanism, normalization constant analysis with `Fin 4`, $A = 7$ counterexample and repaired $A \le \binom{|V|}{2}$ theorem, Mechanism 1 kernel/`PMF`/`Measure`, and pure $\varepsilon$-edge DP (Theorem 1). |
| [ModifiedErdosRenyi.lean](Papers/arxiv_2509_25431/ModifiedErdosRenyi.lean) | Section IV | Edge retention probability $p = 1/(1 + \exp(-\varepsilon/A))$, genuine edge-by-edge `prodPMF` construction over `OffDiagPair V`, exact edge marginals and mutual edge independence (`iIndepFun`), Algorithm 1 upper-triangular sampling on `Fin n`, Chu–Vandermonde addition/deletion decomposition, $\varepsilon = 0$ bridge to `SimpleGraph.binomialRandom`, and $\varepsilon \to \infty$ concentration. |
| [SpectralPrivacy.lean](Papers/arxiv_2509_25431/SpectralPrivacy.lean) | Section IV–V | Distributional equivalence across Mechanism 1, Mechanism 2, Algorithm 1, and distance spheres; uniqueness of $p$; edge DP for Mechanism 2 and Algorithm 1; nontrivial combinatorial Laplacian spectrum post-processing; $(|V|-1)$-query budget calibration; positive-denominator relative spectral error; and joint intended-domain non-vacuity witness `intendedDomain_nonvacuity_fig1AdjGraph`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2509_25431'
```

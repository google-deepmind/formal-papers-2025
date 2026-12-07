# Stability of Axial Free-Boundary Hyperplanes in Circular Cones

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gian Paolo Leonardi** and **Giacomo Vianello**, *"Stability of axial free-boundary hyperplanes in circular cones"*, `arXiv:2502.21205v3` (resubmission dated September 14, 2025; published in *Calculus of Variations and Partial Differential Equations*, 2025, DOI: `10.1007/s00526-025-03145-9`).

## Formalization Notes

Formalization notes for the staged LaTeX source `ArXiv_resub_14_09_25.tex` of Gian Paolo Leonardi and Giacomo Vianello, *"Stability of axial free-boundary hyperplanes in circular cones"*, `arXiv:2502.21205v3` (September 14, 2025 resubmission). All main theorems of the paper (Lemma 2.1, Lemma 3.1, Lemma 3.2, Theorem 3.3, Theorem 3.4, Theorem 3.5, and Lemma 3.6) hold with their stated conclusions. Two minor typographical slips appear in intermediate formulas at the start of Section 3:

### 1. Horizontal Norm $|x'|$ vs. Full Slice Norm $|x|$ in Equations (3.1), (3.3), and (3.9)

- **Source location**: `arXiv:2502.21205v3` (`ArXiv_resub_14_09_25.tex`), Section 3, Equations (3.1), (3.3), and (3.9).
- **Note**: For $1 \le i \le n - 1$, expanding $-\partial_i \omega_\lambda(x', 0)$ where $\omega_\lambda(x', 0) = \lambda |x'|$, Equations (3.1) and (3.3) write $-\frac{x_i}{|x|}$ (using the full Euclidean norm $|x| = \sqrt{|x'|^2 + x_n^2}$ of $x = (x', x_n) \in \Sigma$) in place of $-\frac{x_i}{|x'|}$. Because every point $x \in \Sigma$ with $x' \ne 0$ and $\lambda > 0$ satisfies $x_n > \lambda |x'| > 0$, one has $|x| > |x'|$, so $\frac{x_i}{|x|} \ne \frac{x_i}{|x'|}$ whenever $x_i \ne 0$; in particular, with $-\frac{x_i}{|x|}$ the limit in Equation (3.9) as $t \to 0^+$ equals $\lambda x_i (|x'|^{-1} - |x|^{-1}) \ne 0$ rather than $0$.
- **Counterexample in Lean**: `Papers.arxiv_2502_21205.sliceHoriz_div_norm_ne_div_norm_slice` and `Papers.arxiv_2502_21205.cone_de_i_literal_norm_counterexample` (`Papers/arxiv_2502_21205/Jacobian.lean`), exhibiting $n = 2$ ($d = 1$), $\lambda = 1$, $x = (1, 2) \in \Sigma$, and $f \equiv 0 \in C^{0,1}_c(\overline{\Sigma})$, where the true $e_2$-component of $\partial_1 \Phi{[f]}(x, t)$ vanishes identically while the literal $|x|$-expression evaluates to $1 - 1 / \sqrt{5} \ne 0$.
- **Formalized statement**: `Papers.arxiv_2502_21205.flowAlpha` and `Papers.arxiv_2502_21205.fderiv_deformationFlow_cone` (`Papers/arxiv_2502_21205/Jacobian.lean`) use the horizontal norm `‖sliceHoriz x‖` ($|x'|$), for which Equations (3.1), (3.5), (3.9), and Lemma 3.1 (`Papers.arxiv_2502_21205.jacobian_sq_expansion`) hold verbatim.

### 2. Exclusion of the Vertical Axis $x' = 0$ in the Differentiability Locus $\Delta_f$

- **Source location**: `arXiv:2502.21205v3` (`ArXiv_resub_14_09_25.tex`), Section 3 (unnumbered display defining $\Delta_f$) and Equations (3.9)–(3.10).
- **Note**: Section 3 states that $y \mapsto \Phi{[f]}(y, t)$ is differentiable on $\Delta_f := \{x \in \mathrm{spt}(f) : x \ne 0,\; f \text{ is differentiable at } x\} \cup (\Sigma \setminus \mathrm{spt}(f))$. On $\Sigma = \{x \in \mathbb{R}^n : x_n > \lambda |x'|\}$ with $\lambda > 0$, the origin $x = 0$ already lies outside $\Sigma$, whereas along the vertical half-axis $\{x \in \Sigma : x' = 0\} = \{(0, x_n) : x_n > 0\}$ the term $-\lambda |x'|$ in $\Phi{[f]}(x, t)$ is non-differentiable whenever $t f(0, x_n) \ne 0$ (since $\sqrt{|x'|^2 + t^2 f(x)^2}$ is smooth at $x' = 0$ when $t f(0, x_n) \ne 0$, while $|x'|$ has a cone singularity at $x' = 0$). Because $\{x \in \Sigma : x' = 0\}$ is a $1$-dimensional ray inside $\mathbb{R}^n$ with $n \ge 2$, it still has $\mathcal{H}^n$-measure zero, so $\mathcal{H}^n(\Sigma \setminus \Delta_f) = 0$ and all subsequent a.e. identities remain unaffected.
- **Counterexample in Lean**: `Papers.arxiv_2502_21205.cone_not_differentiableAt_vertical_axis_counterexample` (`Papers/arxiv_2502_21205/Jacobian.lean`), exhibiting $n = 2$ ($d = 1$), $\lambda = 1$, $x = (0, 2) \in \Sigma$ ($x \ne 0$, $x' = 0$), and an explicit $2$-Lipschitz $f \in C^{0,1}_c(\overline{\Sigma})$ constant equal to $1$ on $B_{1/2}(x)$ (hence smooth at $x$ with $x \in \mathrm{spt}(f)$) such that $y \mapsto \Phi{[f]}(y, 1)$ is not differentiable at $x$.
- **Formalized statement**: `Papers.arxiv_2502_21205.flowDiffSet` (`Papers/arxiv_2502_21205/Jacobian.lean`) replaces $x \ne 0$ by `sliceHoriz x ≠ 0` ($x' \ne 0$), proving both differentiability on `flowDiffSet` (`Papers.arxiv_2502_21205.differentiableAt_deformationFlow_cone_of_mem_flowDiffSet`) and $\mathcal{L}^n(\Sigma \setminus \Delta_f) = 0$ for all $n \ge 2$ (`Papers.arxiv_2502_21205.volume_coneSlice_diff_flowDiffSet_eq_zero`).

## Source & Attribution

- **Title**: Stability of axial free-boundary hyperplanes in circular cones
- **Authors**: Gian Paolo Leonardi and Giacomo Vianello
- **Copyright**: Copyright © 2025 Gian Paolo Leonardi and Giacomo Vianello (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2502.21205 (`arXiv:2502.21205v3`, LaTeX source `ArXiv_resub_14_09_25.tex`), published in *Calculus of Variations and Partial Differential Equations* (2025-10-10), https://doi.org/10.1007/s00526-025-03145-9
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" and "as-available" without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2502_21205/` and `README.md` constitute an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, lemmas, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, and theorem of the compiled paper (`ArXiv_resub_14_09_25.tex`) is formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero open-conjecture assumptions:

- Given dimension $n = d + 1 \ge 2$ (`d ≥ 1`) and aperture parameter $\lambda > 0$, the ambient circular cone $\Omega_\lambda = \{ (x', x_n, t) \in \mathbb{R}^{n+1} : x_n > \lambda \sqrt{\lVert x'\rVert^2 + t^2} \}$ and its axial hyperplane slice $\Sigma = \Omega_\lambda \cap \{x_{n+1} = 0\} \cong \{ (x', x_n) \in \mathbb{R}^n : x_n > \lambda \lVert x'\rVert \}$ are modeled directly as subsets of `EuclideanSpace ℝ (Fin (d + 2))` and `EuclideanSpace ℝ (Fin (d + 1))`.
- The deformed surface area $A{[f]}(t) = \mathcal{H}^n(\Phi{[f]}(\Sigma \cap \mathrm{spt}(f), t))$ is defined via the $n$-dimensional Euclidean Hausdorff measure `μHE[d + 1]` and identified with $\int_{\mathrm{spt}(f)} J{[f]}(x, t)\,dx$ via the Lipschitz area formula.
- Kato's sharp trace Hardy inequality on the half-space $H^1(\mathbb{R}^n_+)$ with optimal constant $K_n = 2\,\Gamma(n/4)^2 / \Gamma((n-2)/4)^2$ (cited from Herbst 1977 and Dávila–Dupaigne–Montenegro 2008) is proved from scratch in `PaperLib.Analysis.Sobolev.KatoTrace.Supersolution` and `PaperLib.Analysis.Sobolev.KatoTrace.Inequality` via an explicit Newtonian-superposition harmonic supersolution, a cutoff Picone divergence identity, and reflection-density in `TauCeti.W1p`, and transferred to $H^1(\Sigma)$ (`TauCeti.W1p volume (coneSliceOpens d lam) 2`).

Note: The staged LaTeX source `ArXiv_resub_14_09_25.tex` corresponds to the September 14, 2025 resubmission of `arXiv:2502.21205` (`arXiv:2502.21205v3`). Minor typographical discrepancies in an intermediate partial-derivative formula and differentiability-locus description in Section 3 are documented with concrete counterexamples and amended statements in `## Formalization Notes`.

## Module Overview & Section Correspondence

| Source section & references | Module | Contents |
|:--- |:--- |:--- |
| §1 & §2.1 ($\Omega_\lambda$, $\omega_\lambda$, $\Sigma$, Eq. (2.1)) | `Papers/arxiv_2502_21205/Defs.lean` | Euclidean splitting $(x', x_n, t)$, Lipschitz epigraphs, axial slices, topological slice support, circular cone $\Omega_\lambda$ and convexity |
| §2.1–§2.2 (Eq. (2.2), Lemma 2.1, Eqs. (2.3)–(2.7), $\underline{\partial_t}$, $\underline{\partial_t^2}$) | `Papers/arxiv_2502_21205/Foliation.lean` | Foliation curves $\Gamma_x$ of $\overline{\Omega}$, disjointness and boundary preservation, deformation flow $\Phi[f]$, Lipschitz area formula for $A{[f]}(t)$, and lower-right first and second variations |
| §3 (Lemma 3.2, Eq. (3.8)) | `Papers/arxiv_2502_21205/Determinant.lean` | Exact Gram matrix determinant and squared geometric Jacobian `normDet ^ 2` for flow-column linear maps, plus algebraic remainder decomposition |
| §3 (Eqs. (3.1)–(3.5), Lemma 3.1, Eqs. (3.6)–(3.7)) | `Papers/arxiv_2502_21205/Jacobian.lean` | Full-measure differentiability locus, partial derivatives of $\Phi[f]$, squared Jacobian expansion, global dimension-free bound $\lvert R{[f]}(x, t) / t^2\rvert \le (3\lambda^2 + 1) L^2$, and `s = t^2` slope asymptotics |
| §3 & §3.1 (Theorem 3.3, Eqs. (3.14), (3.16), Theorem 3.4) | `Papers/arxiv_2502_21205/FirstSecondVariation.lean` | Unconditional vanishing of the first variation $\underline{\partial_t} A{[f]}(0^+) = 0$, exact second-variation formula for $\underline{\partial_s} \mathcal{A}{[f]}(0^+)$, stability inequality characterization, and universal instability for $n = 2$ whenever $f(0) \ne 0$ |
| §3.2 (Lemma 3.6, Eqs. (3.19), (3.23), Theorem 3.5, Eq. (3.18)) | `Papers/arxiv_2502_21205/Stability.lean` | Sobolev trace operator and Kato's inequality on $H^1(\Sigma)$ ($n \ge 3$), unique threshold $\lambda^*(n) > 0$ solving $\lambda^*(1 + \lambda^*)^2 = K_n$, and strict stability $\underline{\partial_s} \mathcal{A}{[f]}(0^+) > 0$ for all $0 < \lambda \le \lambda^*(n)$ and nonzero $f \in C^{0,1}_c(\overline{\Sigma})$ |

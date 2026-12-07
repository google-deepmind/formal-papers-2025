# On the Existence and the Stability of Solutions in Nonconvex Vector Optimization (`arXiv:2502.17974v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the existence and the stability of solutions in nonconvex vector optimization* (`arXiv:2502.17974v2`, `Arxiv_v2.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2502_17974`.

## Formalization Notes

The notes below record four mathematical statement discrepancies and formula refinements encountered when formalizing `Arxiv_v2.tex` (`arXiv:2502.17974v2`) in Lean 4 under standard Lean axioms. All core stability theorems of the paper — Theorem 3.1, Lemma 4.1, Theorems 4.2–4.4, and Propositions 5.2–5.3 — hold as stated under the paper's standing assumptions.

---

### 1. Lemma 5.1 (`\label{lemma-51}`, `Arxiv_v2.tex:777-815`, `arXiv:2502.17974v2`): Plain vs. $\alpha$-Robust Orthant Quasiconvexity

- **Source statement (`Arxiv_v2.tex:777-784`)**: For a convex constraint set $X \subseteq \mathbb{R}^n$ (under Section 3's standing closedness and lower-semicontinuity assumptions) and an $\mathbb{R}^m_+$-quasiconvex mapping $f : \mathbb{R}^n \to \mathbb{R}^m$, $(a)$ nonemptiness and compactness of $\mathrm{Sol}^w(\mathrm{VP})$ is stated to be equivalent to $(b)$ $X^\infty \cap \bigl(\bigcup_{i \in I} \mathcal{K}_q(f_i)\bigr) = \{0\}$.
- **Source proof step (`Arxiv_v2.tex:789-805`)**: The proof writes $(f_i + \delta_X)_q^\infty(d) = (f_i)_q^\infty(d) + \delta_{X^\infty}(d)$ by equating $\sup_{x \in X} \sup_{t > 0} (f_i(x + t d) - f_i(x)) / t$ (for $d \in X^\infty$) with $(f_i)_q^\infty(d) = \sup_{x \in \mathbb{R}^n} \sup_{t > 0} (f_i(x + t d) - f_i(x)) / t$, and then invokes Proposition 4.5 of Flores-Bazán, López, and Vera (*SIAM J. Optim.* 34, 2024).
- **Discrepancy and compiling counterexamples (`QuasiconvexCase.lean`)**:
  1. *Constrained scalar gap ($n = 1, m = 1$)*: On the closed, unbounded, convex half-line $X = [0, +\infty) \subseteq \mathbb{R}$ (`nonnegHalflineSet`) with continuous quasiconvex objective $f_1(x) = \min(x, 0)$ (`boundaryQuasiconvexObj`), evaluating difference quotients at $x = -1 \notin X$ yields $(f_1)_q^\infty(d) \ge d > 0$ for all $d > 0$, so $X^\infty \cap \mathcal{K}_q(f_1) = \{0\}$ (`asymptoticCone_inter_qHorizonKernel_boundaryQuasiconvexObj`), whereas $(f_1 + \delta_X)_q^\infty(1) = 0$ (`qAsymptoticFunction_indicator_boundaryQuasiconvexObj_unit`) and $\mathrm{Sol}^w(\mathrm{VP}) = [0, +\infty)$ is noncompact (`not_isCompact_weakParetoSolSet_boundaryQuasiconvexObj`).
  2. *Unconstrained vector gap ($n = 1, m = 2, X = \mathbb{R}$)*: Even when $X = \mathbb{R}$ ($\delta_X \equiv 0$), let $\varphi(t) = 0$ for $t \le 0$, $-t$ for $0 \le t \le 1$, and $t - 2$ for $t \ge 1$ (`tentQuasiconvex`), and set $f(x) = (\varphi(x), \varphi(x - 3))$ (`shiftedTentObj`). Both components are continuous and quasiconvex (`isOrthantQuasiconvex_shiftedTentObj`) with $\mathcal{K}_q(f_1) = \mathcal{K}_q(f_2) = \{0\}$ (`asymptoticCone_univ_inter_qHorizonKernel_shiftedTentObj`), yet $\{y : f_1(y) < 0\} \cap \{y : f_2(y) < 0\} = (0, 2) \cap (3, 5) = \emptyset$, so $(-\infty, 0] \subseteq \mathrm{Sol}^w(\mathrm{VP})$ and $\mathrm{Sol}^w(\mathrm{VP})$ is noncompact (`not_isCompact_weakParetoSolSet_shiftedTentObj`).
- **Formalization**: Strengthening plain $\mathbb{R}^m_+$-quasiconvexity to $\mathbb{R}^m_+$-$\alpha$-robust quasiconvexity ($\alpha > 0$) — the exact assumption already imposed in Propositions 5.2 and 5.3 where Lemma 5.1 is applied — yields $\mathcal{K}_q(f_i) = \mathcal{K}(f_i)$ (`qHorizonKernel_coord_eq_horizonKernel_of_isOrthantRobustlyQuasiconvex`) and restores the full equivalence $(a) \Leftrightarrow (b)$ (`weakParetoSolSet_nonempty_and_isCompact_iff_qHorizonKernel_iUnion`). Propositions 5.2 and 5.3 therefore remain completely unaffected in their stated hypotheses.

---

### 2. Example 4.2 (`Arxiv_v2.tex:727-740`, `arXiv:2502.17974v2`): Perturbed Weak Pareto Interval Endpoint

- **Source formula (`Arxiv_v2.tex:738`)**: For $X = [-1, +\infty) \subseteq \mathbb{R}$ and $f(x) = (x, x^2)$ with perturbed objective $f^u(x) = ((1 - u_1)x,\, x^2 - u_2 x)$, the text displays $\mathrm{Sol}^w(u) = \bigl[-1, \frac{u_2}{2(1 - u_1)}\bigr]$.
- **Discrepancy and compiling counterexample (`LinearStability.lean`)**: For $u_1 < 1$, the first component $(1 - u_1)x$ is strictly increasing regardless of the positive factor $1 - u_1$, while the second component $x^2 - u_2 x = (x - u_2/2)^2 - u_2^2/4$ attains its unconstrained minimum at $x = u_2 / 2$. Hence for $u_1 < 1$ and $u_2 \ge -2$ (in particular for all $\lVert u \rVert < 1$), the exact perturbed weak Pareto set is $\mathrm{Sol}^w(u) = [-1, u_2 / 2]$ (`perturbedWeakParetoSolSet_linearQuadObj`, `perturbedWeakParetoSolSet_linearQuadObj_of_norm_lt_one`). At $u_0 = (1/2, 1/2)$ ($\lVert u_0 \rVert = 1/2$), the printed right endpoint equals $\frac{1/2}{2(1 - 1/2)} = 1/2$, which is strictly dominated on $X$ by $y = 1/4$ (`not_mem_perturbedWeakParetoSolSet_linearQuadObj_printed_endpoint`). The qualitative conclusion of Example 4.2 — that $\mathrm{Sol}^w(0) = [-1, 0]$ is not a singleton while $\mathrm{Sol}^w(\cdot)$ is lower semicontinuous at $0$ — holds (`isSetValuedLscAt_perturbedWeakParetoSolSet_linearQuadObj_zero`).

---

### 3. Example 4.1 (`Arxiv_v2.tex:664-676`, `arXiv:2502.17974v2`): Index $k \ge 2$ vs. $k = 1$

- **Source formula (`Arxiv_v2.tex:671-675`)**: For $X = \mathbb{R}$, $f(x) = (0, x)$, and $u^k = (-1/k, 1/k)$ ($k \in \mathbb{N}$), the example states $\mathrm{Sol}^w(u^k) = \emptyset$.
- **Discrepancy and compiling witness (`LinearStability.lean`)**: For every integer $k \ge 2$, both perturbed coordinates $\frac{1}{k} x$ and $(1 - \frac{1}{k}) x$ have strictly positive slope, so $\mathrm{Sol}^w(u^k) = \emptyset$ (`perturbedWeakParetoSolSet_flatLinearObj_of_two_le`), and the shifted sequence $v^k = u^{k+2} \to 0$ confirms the example's qualitative claim (`tendsto_flatLinearPerturbSeq_add_two`). At $k = 1$, however, $1 - \frac{1}{1} = 0$, giving $f^{u^1}(x) = (x, 0)$ and $\mathrm{Sol}^w(u^1) = \mathbb{R} \neq \emptyset$ (`perturbedWeakParetoSolSet_flatLinearObj_one`).

---

### 4. Section 5 Motivating Display (`Arxiv_v2.tex:762-768`, `arXiv:2502.17974v2`): Upper Bound on $f_\lambda^\infty(u)$ for $\sqrt{\lvert x \rvert}$

- **Source formula (`Arxiv_v2.tex:762-765`)**: For $f(x) = \sqrt{\lvert x \rvert}$ on $\mathbb{R}$ and every $\lambda \in \mathbb{R}$ with $\mathrm{lev}(f, \lambda) \neq \emptyset$ (i.e., $\lambda \ge 0$), the motivating prose writes $0 < f_\lambda^\infty(u) \le 2$ for all $u \neq 0$, concluding $X^\infty \cap \mathcal{K}_\lambda(f) = \{0\}$.
- **Discrepancy and compiling witness (`QuasiconvexCase.lean`)**: Evaluating the supremum directly gives $f_0^\infty(u) = +\infty$ at $\lambda = 0$ (`levelAsymptoticFunction_sqrt_abs_zero_of_ne_zero`) and $f_\lambda^\infty(u) = \lvert u \rvert / (2\lambda)$ for $\lambda > 0$ (`levelAsymptoticFunction_sqrt_abs_of_pos`). Thus $f_\lambda^\infty(u) > 0$ and $\mathcal{K}_\lambda(f) = \{0\}$ hold for every $\lambda \ge 0$ (`levelAsymptoticFunction_sqrt_abs_pos_of_ne_zero`, `levelHorizonKernel_sqrt_abs`), whereas the upper bound $f_\lambda^\infty(u) \le 2$ fails at $(\lambda, u) = (0, 1)$ and $(\lambda, u) = (1, 5)$ (`not_levelAsymptoticFunction_sqrt_abs_zero_one_le_two`, `not_levelAsymptoticFunction_sqrt_abs_one_five_le_two`).

## Source & Attribution

- **Title**: *On the existence and the stability of solutions in nonconvex vector optimization*
- **Author(s)**: Tran Van Nghi, Le Ngoc Kien, Nguyen Van Tuyen
- **Copyright**: Copyright © 2025 Tran Van Nghi, Le Ngoc Kien, Nguyen Van Tuyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17974 (`arXiv:2502.17974v2`); DOI: https://doi.org/10.1007/s10957-025-02831-0; *J. Optim. Theory Appl.* 208:2 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage & Statement Notes**: All definitions, propositions, lemmas, theorems, claims, remarks, and examples of Sections 2–5 of `arXiv:2502.17974v2` are formalized on canonical Euclidean, simplex, asymptotic-cone, and multiobjective carriers. In Section 5, Lemma 5.1 is proved under $\mathbb{R}^m_+$-$\alpha$-robust quasiconvexity ($\alpha > 0$) — the hypothesis class used throughout Propositions 5.2 and 5.3 — accompanied by compiling counterexamples showing why plain $\mathbb{R}^m_+$-quasiconvexity does not suffice for $(b) \Rightarrow (a)$; three minor formula refinements in Examples 4.1 and 4.2 and the motivating $f_\lambda^\infty$ display in Section 5 are likewise documented with compiling witnesses in `## Formalization Notes`.

## Module Architecture

- `PaperLib/Optimization/VariationalAnalysis/AsymptoticFunction.lean`: reusable extended-real theory of effective domains, sublevel sets, the Auslender–Teboulle asymptotic function $\varphi^\infty$ and horizon kernel $\mathcal{K}(\varphi)$, proper-space linear lower growth and compact minimizer attainment, the $q$-asymptotic function $\varphi_q^\infty$ and kernel $\mathcal{K}_q(\varphi)$, $\alpha$-robust quasiconvexity, Hahn–Banach coincidence $\mathcal{K}_q(f) = \mathcal{K}(f)$ for lower semicontinuous $\alpha$-robustly quasiconvex functions ($\alpha > 0$), and $x \mapsto \sqrt{\lvert x \rvert}$ separating witnesses.
- `Papers/arxiv_2502_17974/ParetoDefs.lean`: Section 2 and preliminary Section 3 definitions and characterizations, including asymptotic and recession cones, set-valued Painlevé–Kuratowski outer limits, upper and lower semicontinuity, closedness, local boundedness, the reciprocal counterexample of Remark 2.8(ii), orthant convexity/quasiconvexity/$\alpha$-robust quasiconvexity, scalarization inclusions (Proposition 3.1 and Remark 3.2), and the achievement-function estimates (Claims 2 and 3).
- `Papers/arxiv_2502_17974/ExistenceWeakSharp.lean`: Section 3 existence, scalarized coercivity, compactness of $\mathrm{Sol}^w(\mathrm{VP})$, Claim 1, weak sharp minima at infinity (Theorem 3.1), nonemptiness and boundedness of $\mathrm{Sol}(\mathrm{VP})$ (Remark 3.2), and the planar nonclosed Pareto-set example (Example 3.1 / Figure 1).
- `Papers/arxiv_2502_17974/LinearStability.lean`: Section 4 linear-perturbation shift identities (equations (2)–(3)), persistence of the asymptotic qualification condition (Lemma 4.1), stability and upper semicontinuity at $0$ (Theorem 4.2), lower semicontinuity under singleton unperturbed solution sets (Theorem 4.3), the convex equivalence between boundedness of $\mathrm{Sol}^w(0)$ and $X^\infty \cap \bigcup_{i \in I} \mathcal{K}(f_i) = \{0\}$ (Theorem 4.4), and Examples 4.1 and 4.2.
- `Papers/arxiv_2502_17974/QuasiconvexCase.lean`: Section 5 motivating $f_\lambda^\infty$ analysis on $x \mapsto \sqrt{\lvert x \rvert}$, coordinate horizon-kernel coincidence under $\alpha$-robust orthant quasiconvexity, the repaired $q$-horizon-kernel compactness equivalence (Lemma 5.1), and constrained/unconstrained counterexamples for plain quasiconvexity.
- `Papers/arxiv_2502_17974/QuasiconvexStability.lean`: Section 5 perturbation persistence and stability under $\mathbb{R}^m_+$-$\alpha$-robust quasiconvexity (Proposition 5.2), sufficient and necessary conditions for lower semicontinuity at $0$ (Proposition 5.3), and a concrete nonconvex $1$-robustly orthant-quasiconvex bi-objective problem on an unbounded closed convex set jointly inhabiting all Section 5 hypotheses.

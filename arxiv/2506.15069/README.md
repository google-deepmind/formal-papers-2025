# On the Solvability of Some Systems of Quadratic Integral Equations in Dimensions Two and Three

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vitali Vougalter, *On the solvability of some systems of quadratic integral equations in dimensions two and three* (`arXiv:2506.15069v1`).

## Source & Attribution

- **Title**: *On the solvability of some systems of quadratic integral equations in dimensions two and three*
- **Author**: Vitali Vougalter (Department of Mathematics, University of Toronto)
- **Source**: [arXiv:2506.15069v1](https://arxiv.org/abs/2506.15069) (`https://arxiv.org/abs/2506.15069`, submitted 2025-06-18; compiled LaTeX source `int23sf.tex`)
- **Public-Domain Dedication**: Dedicated to the public domain under the [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) (`https://creativecommons.org/publicdomain/zero/1.0/`, legal code at `https://creativecommons.org/publicdomain/zero/1.0/legalcode`)
- **Disclaimer of Warranties**: Provided "as-is", without warranties or conditions of any kind, as described in Section 4(b) of CC0 1.0 (`https://creativecommons.org/publicdomain/zero/1.0/legalcode`)
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2506_15069.lean` and `Papers/arxiv_2506_15069/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the `arXiv:2506.15069v1` preprint
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies any endorsement by Vitali Vougalter or any affiliated institution

## Scope

Every mathematical definition, assumption, preliminary analytical inequality, and main theorem (Theorems 1.3 and 1.4, together with nontriviality of the resulting cumulative solution and concrete admissible examples realizing $T_m = (-\Delta + 1)^{-1}$) in `arXiv:2506.15069v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or conditional open-conjecture hypotheses.

## Mathematical Summary

For spatial dimension $d \in \{2, 3\}$ and system dimension $N \ge 1$, the paper studies the coupled system of quadratic integral equations on $\mathbb{R}^d$
$$
u_m(x) = u_{0,m}(x) + \bigl(T_m u_m\bigr)(x) \int_{\mathbb{R}^d} K_m(x - y)\,g_m\bigl(u(y)\bigr)\,dy
\qquad (1 \le m \le N),
$$
in the vector Sobolev space $H^2(\mathbb{R}^d, \mathbb{R}^N)$ equipped with the exact weak-Laplacian graph norm
$$
\|u\|_{H^2(\mathbb{R}^d, \mathbb{R}^N)}^2 = \sum_{m=1}^N \|u_m\|_{L^2(\mathbb{R}^d)}^2 + \sum_{m=1}^N \|\Delta u_m\|_{L^2(\mathbb{R}^d)}^2.
$$

1. **Function spaces, kernels, resolvent model, and $C^1$ nonlinearities (`Defs.lean`, `Nonlinearity.lean`, `PaperLib.Analysis.FractionalSobolev.LaplacianGraph`, `PaperLib.Analysis.FractionalSobolev.SupercriticalAlgebra`)**:
   - Scalar $H^2(\mathbb{R}^d)$ (`Papers.arxiv_2506_15069.SobolevH2 d`) is modeled on `TauCeti.RealFracSobolev (EuclideanSpace ℝ (Fin d)) 2` with bounded whole-space distributional Laplacian `TauCeti.RealFracSobolev.laplacianCLM`, exact norm identity `Papers.arxiv_2506_15069.norm_sobolevH2_sq`, and weak-Laplacian membership characterization `Papers.arxiv_2506_15069.mem_realSobolevSubmodule_sobolevH2_iff`.
   - Kernels $K_m \in \tilde{W}^{2,1}(\mathbb{R}^d)$ (`TauCeti.MemLaplacianL1`) satisfy $K_m \in L^1(\mathbb{R}^d)$ and $\Delta K_m \in L^1(\mathbb{R}^d)$ in the whole-space distributional sense, with norm $\|K_m\|_{\tilde{W}^{2,1}(\mathbb{R}^d)} = \sqrt{\|K_m\|_{L^1}^2 + \|\Delta K_m\|_{L^1}^2}$ (`TauCeti.laplacianL1Norm`) and bounded convolution smoothing $L^2(\mathbb{R}^d) \to H^2(\mathbb{R}^d)$ (`TauCeti.RealFracSobolev.kernelConvCLM`, `Papers.arxiv_2506_15069.norm_kernelConvH2_le`).
   - Assumption 1.1 (`Papers.arxiv_2506_15069.IsAdmissibleKernelOperator`) requires nontrivial kernels $K_m \in \tilde{W}^{2,1}(\mathbb{R}^d)$, a base profile $u_0 \in H^2(\mathbb{R}^d, \mathbb{R}^N)$ with at least one nonzero component, and bounded linear operators $T_m : H^2(\mathbb{R}^d) \to H^2(\mathbb{R}^d)$ with $\|T_m\| > 0$, ensuring $Q = \sqrt{\sum_{m=1}^N \|T_m\|^2 \|K_m\|_{\tilde{W}^{2,1}}^2} > 0$ (`Papers.arxiv_2506_15069.IsAdmissibleKernelOperator.kernelOperatorConstQ_pos`). The concrete shifted Laplacian resolvent $(-\Delta + 1)^{-1}$ (`Papers.arxiv_2506_15069.unitLaplacianResolvent`) satisfies Assumption 1.1 (`Papers.arxiv_2506_15069.isAdmissibleKernelOperator_unitLaplacianResolvent`).
   - Because $d/2 < 2$ for $d \in \{2, 3\}$, $H^2(\mathbb{R}^d)$ embeds continuously into $C_0(\mathbb{R}^d, \mathbb{R})$ (`Papers.arxiv_2506_15069.sobolevH2Eval`) and isometrically from there into $L^\infty(\mathbb{R}^d)$ (`Papers.arxiv_2506_15069.sobolevH2ToLpTop`, constant $c_e > 0$ in `Papers.arxiv_2506_15069.sobolevConstCe`), and forms a commutative Banach algebra under pointwise multiplication (`Papers.arxiv_2506_15069.sobolevH2Mul`, constant $c_a > 0$ in `Papers.arxiv_2506_15069.sobolevConstCa`).
   - On the compact convex Euclidean ball $I = \{z \in \mathbb{R}^N : \|z\| \le c_e(\|u_0\|_{H^2} + 1)\}$ (`Papers.arxiv_2506_15069.targetBallI`), Assumption 1.2 (`Papers.arxiv_2506_15069.IsAdmissibleNonlinearity`) requires $g(0) = 0$, $g|_I \in D_M$ under the coordinate-partial $C^1(I, \mathbb{R}^N)$ norm (`Papers.arxiv_2506_15069.c1BallVecNorm`, `Papers.arxiv_2506_15069.c1BallDM`), and non-vanishing of $g$ on $I$.

2. **Theorem 1.3 — Perturbative fixed point and nontrivial solution (`Existence.lean`)**:
   - Writing $u = u_0 + u_p$ with $u_p$ in the closed ball $B_\rho = \{v \in H^2(\mathbb{R}^d, \mathbb{R}^N) : \|v\|_{H^2} \le \rho\}$ ($0 < \rho \le 1$, `Papers.arxiv_2506_15069.sobolevClosedBall`), the auxiliary map $t_g$ (`Papers.arxiv_2506_15069.quadraticAuxMap`) maps $B_\rho$ into $B_\rho$ (`Papers.arxiv_2506_15069.mapsTo_quadraticAuxMap_sobolevClosedBall`) and is a strict contraction with constant $\sigma = 2 c_a Q M (\|u_0\|_{H^2} + 1) < 1$ (`Papers.arxiv_2506_15069.contractingWith_quadraticAuxMap`) whenever
     $$
     c_a M \bigl(\|u_0\|_{H^2(\mathbb{R}^d, \mathbb{R}^N)} + 1\bigr)^2 Q \le \frac{\rho}{2}.
     $$
   - Its canonical fixed point $u_p = \text{perturbedFixedPoint}$ is the unique solution of the perturbative equation in $B_\rho$ (`Papers.arxiv_2506_15069.existsUnique_perturbedIntegralSolution_in_ball`, `Papers.arxiv_2506_15069.existsUnique_pointwise_perturbedSolution_in_ball`), and $u = u_0 + u_p$ (`Papers.arxiv_2506_15069.cumulativeSolution`) is a nontrivial solution of the full quadratic integral system (`Papers.arxiv_2506_15069.isQuadraticIntegralSolution_cumulativeSolution`, `Papers.arxiv_2506_15069.sobolevVecEval_cumulativeSolution_eq`, `Papers.arxiv_2506_15069.cumulativeSolution_ne_zero`).

3. **Theorem 1.4 — Lipschitz continuity with respect to the nonlinearity (`Continuity.lean`)**:
   - For any two admissible nonlinearities $g_1, g_2$ with perturbed solutions $u_{p,1}, u_{p,2} \in B_\rho$ and cumulative solutions $u_j = u_0 + u_{p,j}$,
     $$
     \|u_1 - u_2\|_{H^2(\mathbb{R}^d, \mathbb{R}^N)} \le \frac{\sigma}{2 M (1 - \sigma)} \bigl(\|u_0\|_{H^2(\mathbb{R}^d, \mathbb{R}^N)} + 1\bigr) \|g_1 - g_2\|_{C^1(I, \mathbb{R}^N)}
     $$
     (`Papers.arxiv_2506_15069.norm_add_sub_add_le_of_isPerturbedIntegralSolution`, `Papers.arxiv_2506_15069.norm_cumulativeSolution_sub_le`).

4. **Concrete admissible multi-component examples (`Examples.lean`)**:
   - Smooth radial bump kernels in $\tilde{W}^{2,1}(\mathbb{R}^d)$, nonzero $H^2(\mathbb{R}^d, \mathbb{R}^N)$ bump profiles, $T_m = (-\Delta + 1)^{-1}$, and distinct smooth coupled quadratic maps $z \mapsto \varepsilon \|z\|^2 (1, \dots, 1)$ simultaneously satisfy all hypotheses of Theorems 1.3 and 1.4 for $d \in \{2, 3\}$ and every $N \ge 1$ (`Papers.arxiv_2506_15069.exists_admissible_quadratic_system_data`, with explicit benchmarks at $(d, N) = (2, 2)$ and $(d, N) = (3, 2)$).

## Section-to-Module Mapping

| Source section (`int23sf.tex`) | Lean module | Principal contents |
|:--- |:--- |:--- |
| General $H^2$ graph norm, resolvent, and supercritical algebra | `PaperLib/Analysis/FractionalSobolev/LaplacianGraph.lean`, `PaperLib/Analysis/FractionalSobolev/SupercriticalAlgebra.lean` | Whole-space weak Laplacian, $H^2(E)$ graph norm, $(-\Delta + c)^{-1}$, $\tilde{W}^{2,1}(E)$ convolution into $H^2(E)$, $L^\infty$ embedding, and supercritical Banach algebra product |
| Section 1 (`\label{vf}`–`\label{yd}`, Assumption 1.1) | `Papers/arxiv_2506_15069/Defs.lean` | $H^2(\mathbb{R}^d)$ and $H^2(\mathbb{R}^d, \mathbb{R}^N)$, $Q$, $(-\Delta + 1)^{-1}$, $c_e$, $c_a$, and Young / $H^2$ convolution bounds |
| Section 1 (`\label{p}`, `\label{r}`–`\label{sig}`, Assumption 1.2) | `Papers/arxiv_2506_15069/Nonlinearity.lean` | $B_\rho$, $I$, $D_M$, $C^1(I, \mathbb{R}^N)$ norm and mean-value bounds, Nemytskii $L^2$ estimates, $t_g$, $\sigma$, and solution predicates |
| Section 1 (Theorem 1.3) & Section 2 (`\label{auxub}`–`\label{sigm}`) | `Papers/arxiv_2506_15069/Existence.lean` | Self-map invariance on $B_\rho$, strict contraction `ContractingWith`, unique perturbed solution, and nontrivial cumulative solution |
| Section 1 (Theorem 1.4) & Section 3 (`\label{up1up2}`–`\label{p1p2}`) | `Papers/arxiv_2506_15069/Continuity.lean` | Nonlinearity-difference bounds and $H^2(\mathbb{R}^d, \mathbb{R}^N)$ Lipschitz continuity of cumulative solutions with respect to $g \in C^1(I, \mathbb{R}^N)$ |
| Concrete realizations of Assumptions 1.1–1.2 & Theorems 1.3–1.4 | `Papers/arxiv_2506_15069/Examples.lean` | Smooth bump kernels, $(-\Delta + 1)^{-1}$, and coupled quadratic nonlinearities in dimensions $d = 2, 3$ for all $N \ge 1$ |
| Paper umbrella | `Papers/arxiv_2506_15069.lean` | Public re-export of all paper modules |

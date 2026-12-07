# Bifurcations of Polynomial Functions with Diffeomorphic Fibers (`arXiv:2508.01104v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Francisco Braun and Filipe Fernandes, *"Bifurcations of polynomial functions with diffeomorphic fibers"* (`arXiv:2508.01104v1`), constructing explicit polynomial submersions $\mathbb{R}^3 \to \mathbb{R}$ (with connected mutually diffeomorphic nearby fibers) and $\mathbb{R}^2 \to \mathbb{R}$ (with $4$-component disconnected mutually diffeomorphic nearby fibers) for which $0$ lies in the bifurcation set.

## Source & Attribution

- **Title**: *Bifurcations of polynomial functions with diffeomorphic fibers*
- **Author(s)**: Francisco Braun, Filipe Fernandes
- **Copyright**: Copyright © 2025 Francisco Braun, Filipe Fernandes (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2508.01104](https://arxiv.org/abs/2508.01104) (`arXiv:2508.01104v1`, 2025-08-01; compiled TeX source `Example_Arxiv.tex`, lines 1–201)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The licensed material is offered as-is and as-available, without representations or warranties of any kind (see Section 5 of the CC BY 4.0 legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2508_01104.lean`, `Papers/arxiv_2508_01104/*.lean`, and `README.md`) is an AI-generated adapted work translating the mathematical definitions, theorem statements, and proofs of `arXiv:2508.01104v1` into formal Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Mapping

| Source section (`Example_Arxiv.tex`) | Lean module | Summary of contents |
| :--- | :--- | :--- |
| Section 1 ("Introduction", lines 63–74) | [Fibration.lean](Papers/arxiv_2508_01104/Fibration.lean) | `IsLocallyTrivialAt`, diagrammatic equivalence, `bifurcationSet`, invariance under homeomorphisms and open preimage restrictions, loop-contraction and splitting bifurcation criteria |
| Section 2 ("The answer is no", lines 104–127) | [AdmissiblePolynomial.lean](Papers/arxiv_2508_01104/AdmissiblePolynomial.lean) | `IsAdmissibleBifurcationPoly`, `exists_local_extrema_neighborhoods`, `exists_eps_three_roots`, local splitting/vanishing, `concretePoly`, `erratumPoly`, sharp transversality characterization, `not_forall_admissible_transversal_graph` |
| Section 2 & Example 2.1 (punctured fibers) | [PuncturedDiff.lean](Papers/arxiv_2508_01104/PuncturedDiff.lean) | `puncturedOpens`, `canonicalPuncturedPlane` connectedness and `3`-point diffeomorphism universality, `realPuncturedOpens`, `diffeomorphRealPuncturedThree`, `card_connectedComponents_realPuncturedThree`, regular-level diffeomorphism builders |
| Section 2 ("The answer is no", lines 88–90, 95–164, Equations (1) and (2)) | [ThreeDimConstruction.lean](Papers/arxiv_2508_01104/ThreeDimConstruction.lean) | `tildeF`, `isSubmersion_tildeF`, `T3`, `f3`, `f3MvPoly`, global submersion `isSubmersion_f3` / `isRegularValue_f3`, Equation (2) preimage equalities (`f3_preimage_singleton_eq`, `f3_preimage_Ioo_eq`), tangency/transversality along $\Gamma$ (`not_forall_admissible_transversal_tildeF_zero`), connected `canonicalPuncturedPlane` fibers (`fibers_f3_over_Ioo`), `0 ∈ B(f)` (`zero_mem_bifurcationSet_f3`), concrete existence (`exists_polynomial_submersion_R3_connected_fibers`) |
| Section 1 (line 76) & Example 2.1 (lines 165–190) | [TwoDimExample.lean](Papers/arxiv_2508_01104/TwoDimExample.lean) | `tildeH`, `isSubmersion_tildeH`, `J2`, `h2`, `h2MvPoly`, global submersion `isSubmersion_h2` / `isRegularValue_h2`, `J2` preimage equalities (`h2_preimage_singleton_eq`, `h2_preimage_Ioo_eq`), $4$-component mutually diffeomorphic fibers (`fibers_h2_over_Ioo`), `zero_mem_bifurcationSet_h2`, `h2_vanishing_and_splitting`, concrete existence (`exists_polynomial_submersion_R2_disconnected_fibers`) |
| Umbrella re-export | [Papers/arxiv_2508_01104.lean](Papers/arxiv_2508_01104/) | Public re-export of all five modules in `Papers.arxiv_2508_01104` with source correspondence and formalization notes summary |

## Formalization Notes

### Transversality at the intermediate root $x_b$ (`arXiv:2508.01104v1`)

- **Source location (`arXiv:2508.01104v1`)**: Section 2 ("The answer is no"), `Example_Arxiv.tex:104-105` and `Example_Arxiv.tex:127`.
- **Source statement**: Line 104 specifies an admissible polynomial $p : \mathbb{R} \to \mathbb{R}$ having a local minimum $x_m > 0$ and a local maximum $x_M > 0$, both with value $0$, together with a root $x_b$ strictly between $x_m$ and $x_M$ such that $p(x_b) = 0$ and $p(c) \neq 0$ for all $c \notin \{x_m, x_b, x_M\}$. Line 105 then asserts: *"In particular, the graphic of $p$ at $(x_b, c_0)$ is transversal to the $x$ axis..."* (writing $(x_b, c_0)$ for $(x_b, 0)$), and line 127 states: *"...the intersections of $\tilde f^{-1}(0)$ with $\Gamma$ are tangent at $(x_m, 0, 0)$ and $(x_M, 0, 0)$, and transversal at $(x_b, 0, 0)$."*
- **Observation**: The hypotheses of line 104 force $p$ to change sign across $x_b$ (from $p \ge 0$ near $x_m$ to $p \le 0$ near $x_M$), so $x_b$ must be a root of odd multiplicity, not necessarily multiplicity $1$. When $x_b$ has odd multiplicity $\ge 3$, $p'(x_b) = 0$, so the graph of $p$ is tangent rather than transversal to the $x$-axis at $(x_b, 0)$, and likewise $\tilde{f}^{-1}(0)$ fails to intersect $\Gamma$ transversally at $(x_b, 0, 0)$.
- **Formal counterexample**: Let
  $$p_{\mathrm{err}}(x) = (x - 3)^2 (x - 2)^3 (x - 1)^2,$$
  formalized as `Papers.arxiv_2508_01104.erratumPoly` in [AdmissiblePolynomial.lean](Papers/arxiv_2508_01104/AdmissiblePolynomial.lean). It satisfies every hypothesis of line 104 with $(x_m, x_b, x_M) = (3, 2, 1)$ (`Papers.arxiv_2508_01104.isAdmissibleBifurcationPoly_erratumPoly`), yet `erratumPoly.derivative.eval 2 = 0` (`Papers.arxiv_2508_01104.derivative_eval_two_erratumPoly`), so:
  - In $\mathbb{R}^2$, the tangent line to the graph $t \mapsto (t, p_{\mathrm{err}}(t))$ at $t = 2$ and the $x$-axis do not span $\mathbb{R}^2$ (`Papers.arxiv_2508_01104.not_transversal_graph_erratumPoly`, `Papers.arxiv_2508_01104.not_transversal_fderiv_graph_erratumPoly`, and the universal refutation `Papers.arxiv_2508_01104.not_forall_admissible_transversal_graph`).
  - In $\mathbb{R}^3$, $\ker D\tilde{f}(2, 0, 0) \sqcup \mathrm{span}\{(1, 0, 0)\} \neq \mathbb{R}^3$ (`Papers.arxiv_2508_01104.not_transversal_tildeF_zero_erratumPoly` and the universal refutation `Papers.arxiv_2508_01104.not_forall_admissible_transversal_tildeF_zero` in [ThreeDimConstruction.lean](Papers/arxiv_2508_01104/ThreeDimConstruction.lean)).
- **Sharp characterization and impact**:
  - Graph transversality at $(x_b, 0)$ holds if and only if $p'(x_b) \neq 0$ (`Papers.arxiv_2508_01104.transversal_graph_iff_derivative_ne_zero`).
  - Transversality of $\tilde{f}^{-1}(0)$ with $\Gamma$ at $(x_b, 0, 0)$ holds if and only if $p'(x_b) \neq 0$ (`Papers.arxiv_2508_01104.transversal_tildeF_gamma3_iff` and `Papers.arxiv_2508_01104.transversal_tildeF_zero_xb`).
  - For the concrete polynomial $p_0(x) = (x - 3)^2 (x - 2) (x - 1)^2$ (`Papers.arxiv_2508_01104.concretePoly`), $p_0'(2) = 1 \neq 0$ (`derivative_eval_two_concretePoly`), so transversality holds in both $\mathbb{R}^2$ and $\mathbb{R}^3$ (`transversal_graph_concretePoly`, `transversal_tildeF_zero_concretePoly`).
  - All subsequent root-counting, submersion, connectedness, fiber-diffeomorphism, and bifurcation theorems (`exists_eps_three_roots`, `isSubmersion_f3`, `fibers_f3_over_Ioo`, `zero_mem_bifurcationSet_f3`, `isSubmersion_h2`, `fibers_h2_over_Ioo`, `zero_mem_bifurcationSet_h2`) hold unconditionally for every `IsAdmissibleBifurcationPoly` without needing $p'(x_b) \neq 0$: strict monotonicity on $(x_b - r, x_b + r)$ still yields a unique root $x'_b$ of $p(x) + c = 0$ near $x_b$ for small $c$, with $p'(x'_b) \neq 0$ whenever $c \neq 0$.

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_01104
```

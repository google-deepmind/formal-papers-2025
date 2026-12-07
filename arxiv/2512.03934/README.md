# Discontinuous Strongly Quasiconvex Functions (`arXiv:2512.03934`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All observations below refer to the compiled LaTeX source `SQC_functions_arXiv.tex` (`arXiv:2512.03934v1`, submitted 2025-12-03), using the compiled section-numbered theorem and remark counters (`envcountsect`).

1. **Proof of Theorem 4.1 (`SQC_functions_arXiv.tex`, line 257)**:
   - *Statement discrepancy*: For $C = \overline{B}_n(0, 1)$ ($n \ge 2$), $f_0(x) = \|x\|^2$, $\alpha > 0$, and $A \subset \mathrm{bd}\, C$ such that both $A$ and $\mathrm{bd}\, C \setminus A$ are dense in $\mathrm{bd}\, C$, the proof defines $f(x) = f_0(x)$ on $C \setminus A$ and $f(x) = f_0(x) + \alpha$ on $A$, and writes: *"Clearly, this function $f:C\to\mathbb R$ is continuous on ${\rm int}\, C$, u.s.c. on $C$, but discontinuous at every point in ${\rm bd}\,C$."* When $\alpha > 0$ and $A$ is dense in $\mathrm{bd}\, C$ with $\mathrm{bd}\, C \setminus A \neq \emptyset$, $f$ fails upper semicontinuity within $C$ at every point $x \in \mathrm{bd}\, C \setminus A$ (since points of $A \subset C$ with values $\|y\|^2 + \alpha \to 1 + \alpha > 1 = f(x)$ accumulate at $x$). Instead, $f$ is upper semicontinuous within $C$ on $\mathrm{int}\, C \cup A$ and lower semicontinuous within $C$ on $C \setminus A$, and discontinuous within $C$ at every point of $\mathrm{bd}\, C$, so Theorem 4.1 itself remains valid. (In the statement of Theorem 4.1 at line 244, "$C \subset \mathbb{R}$" is also a minor typographic omission of the exponent $n$ for $C \subset \mathbb{R}^n$, as used throughout the proof.)
   - *Formal counterexample and repair*: `Papers.arxiv_2512_03934.not_upperSemicontinuousOn_bdJumpFun` disproves upper semicontinuity on $C$ under these hypotheses; `bdJumpFun_sq_upperSemicontinuousWithinAt`, `bdJumpFun_sq_lowerSemicontinuousWithinAt`, `bdJumpFun_sq_not_continuousWithinAt`, and `thm1` in [Multivariable.lean](Papers/arxiv_2512_03934/Multivariable.lean) formalize the sharp semicontinuity properties and Theorem 4.1.

2. **Remark 4.1 (Remark after Theorem 4.2, `SQC_functions_arXiv.tex`, lines 307–313)**:
   - *Statement discrepancy*: The remark states that the single-point drop construction $f(x) = f_0(x)$ on $C \setminus \{c\}$ and $f(c) = f_0(c) - \alpha$ ($\alpha > 0$) yields a strongly quasiconvex function on $C$ *"where $f_0:C\to \mathbb R$ is a continuous function defined on a convex set $C\subset\mathbb R^n$, provided that ${\rm int}\, C\neq\emptyset$ and $f$ attains its global minimum on $C$ at a point $c\in {\rm int}\, C$."* Two adjustments to the stated hypotheses are needed for $f$ to be strongly quasiconvex on $C$:
     1. $f_0$ must itself be assumed strongly quasiconvex on $C$. Taking the continuous constant function $f_0 \equiv 0$ on $C = \mathbb{R}^2$ with $c = 0 \in \mathrm{int}\, \mathbb{R}^2$ and $\alpha = 1$ satisfies continuity and global minimality at $c$, yet $f$ fails $\gamma$-strong quasiconvexity on $\mathbb{R}^2$ for every $\gamma > 0$.
     2. The global minimum hypothesis must apply to $f_0$ rather than only to $f$. Taking the strongly convex function $f_0(x) = \|x\|^2$ on $C = \mathbb{R}^2$ with $c = (1, 0)$ and $\alpha = 2$, the modified function $f$ attains its global minimum on $\mathbb{R}^2$ at $c$ ($f(c) = -1 < 0 \le \|x\|^2$), yet $f$ fails $\gamma$-strong quasiconvexity for every $\gamma > 0$ along the segment between $0$ and $c$.
   - *Formal counterexamples and repair*: `Papers.arxiv_2512_03934.pointDropFun_not_sqc_without_f0_sqc` and `Papers.arxiv_2512_03934.pointDropFun_not_sqc_when_only_f_has_min` exhibit both counterexamples on $\mathbb{R}^2$, and `Papers.arxiv_2512_03934.pointDropFun_properties` in [Multivariable.lean](Papers/arxiv_2512_03934/Multivariable.lean) proves the remark under the amended assumptions (`StrongQuasiconvexOn C γ f₀` and `IsMinOn f₀ C c`).

## Source & Attribution

- **Title**: *Discontinuous Strongly Quasiconvex Functions*
- **Author(s)**: Nguyen Thi Van Hang, Felipe Lara, Nguyen Dong Yen
- **Copyright**: Copyright © 2025 Nguyen Thi Van Hang, Felipe Lara, Nguyen Dong Yen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.03934 (`arXiv:2512.03934`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Hang, Lara, and Yen's paper *Discontinuous Strongly Quasiconvex Functions* (`arXiv:2512.03934`, submitted 2025-12-03, source file `SQC_functions_arXiv.tex`), which resolves in the negative the open question from Grad, Lara, and Marcavillaca (2025) asking whether real-valued strongly quasiconvex functions on $\mathbb{R}^n$ must be continuous.

Every definition, example, proposition, theorem, and remark in Sections 2–4 is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), exported through [Papers/arxiv_2512_03934.lean](Papers/arxiv_2512_03934/). Sections 1 and 5 consist of informal introduction and concluding commentary. Two compiled-source discrepancies in Section 4 are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Correspondence

| Source section | Lean module | Main formalized items |
|:--- |:--- |:--- |
| Section 2 | [Preliminaries.lean](Papers/arxiv_2512_03934/Preliminaries.lean) | Properness (`IsProper`), effective domain (`effectiveDomain`), canonical $+\infty$-extension (`canonicalExt`), domain convexity (`convex_effectiveDomain_of_sqc_ineq`), open-neighborhood l.s.c./u.s.c. characterizations, minimizer uniqueness (`unique_isMinOn_of_sqc`), quadratic squared norm (Example 2.1), and nonconvex strongly quasiconvex example (Example 2.2, `ex1aFun`) |
| Section 3 | [Univariable.lean](Papers/arxiv_2512_03934/Univariable.lean) | Boundary discontinuities on $[a,b]$ (Proposition 3.1, Remark 3.1, `prop1`, `endpointJumpFun_remark`), single interior discontinuity (Proposition 3.2, Remark 3.2, `prop2`, `prop2_usc`, `interiorStepLsc`, `interiorStepUsc`), and infinitely many interior discontinuities on $[0,1]$ (Proposition 3.3, `prop3`, `stepShift`, `infDiscFun`) |
| Section 4 | [Multivariable.lean](Papers/arxiv_2512_03934/Multivariable.lean) | Dense/codense sphere partition (`sphereRationalPart`), boundary discontinuities on $\overline{B}_n(0,1)$ (Theorem 4.1, `thm1`), single interior discontinuity on $\mathbb{R}^n$ (Theorem 4.2, `thm2`, repaired Remark 4.1 after Theorem 4.2), sphere-jump constructions with infinitely many interior discontinuities (Theorem 4.3, Remark 4.2, Theorem 4.4, and Remark 4.3 for nonconvex `ex1aFun`), bounded-domain extensions (Remark 4.4, `rem4_4`), and affine invariance (Proposition 4.1, `minModulus`, `prop4_pos_dim`, `prop4`) |
| Umbrella export | [arxiv_2512_03934.lean](Papers/arxiv_2512_03934/) | Re-exports all three section modules under `Papers.arxiv_2512_03934` |

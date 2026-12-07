# Hyers–Ulam Type Stability of the Pexiderized Cauchy Functional Equation in Locally Convex Cones

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source: `main.tex` (`arXiv:2504.07546`).

1. **Reverse direction of Lemma 2.3 (`main.tex`, lines 163–165):**
   - **Compiled claim:** For an element $a$ of a locally convex cone $(\mathscr{P}, \mathcal{V})$ and a sequence $(\lambda_n)_{n \ge 1}$ in $\mathbb{R}_{\ge 0}$ converging to $0$, "$a$ is bounded if and only if $\lambda_n a \to 0$ with respect to the symmetric topology of $\mathscr{P}$."
   - **Mathematical issue:** If $\lambda_n = 0$ for all $n$ (or for all sufficiently large $n$), then $\lambda_n a = 0$ for all large $n$, so $\lambda_n a \to 0$ symmetrically regardless of whether $a$ is bounded.
   - **Counterexample (`erratum_lemma_2_3_converse_counterexample` in `VectorSpaceUcCone.lean`):** In the separated, symmetrically complete full locally convex cone $(\overline{\mathbb{R}}, \xi)$ (`FullLocallyConvexCone.extendedReal`), take $a = +\infty$ (`ExtendedRealCone.top`) and $\lambda_n = 0$ for all $n \in \mathbb{N}$. Then $\lambda_n a = 0 \to 0$ symmetrically, whereas $a = +\infty$ is not upper bounded.
   - **Repair (`lemma_2_3_mpr` in `PexiderStability.lean`):** Require that $\lambda_n > 0$ holds frequently ($\exists^\infty n,\, 0 < \lambda_n$), under which the paper's proof applies verbatim.

2. **Omitted boundedness of $f(0)$ in Theorem 2.4 (`main.tex`, lines 169–175) and Corollary 2.8 (`main.tex`, lines 345–356):**
   - **Compiled claim:** Let $(\mathscr{P}_1, \mathcal{V}_1)$ be a locally convex cone, $(\mathscr{P}_2, \mathcal{V}_2)$ a separated, sequentially symmetrically complete full locally convex cone, and $v \in \mathcal{V}_2$ bounded. Both Theorem 2.4 and Corollary 2.8 assert that every mapping $f : \mathscr{P}_1 \to \mathscr{P}_2$ satisfying $f(\alpha x + y) \in v(\alpha f(x) + f(y))v$ for all $\alpha > 0$ and $x, y \in \mathscr{P}_1$ is approximated by a unique $\mathbb{R}_{\ge 0}$-linear operator $L : \mathscr{P}_1 \to \mathscr{P}_2$ (within $v(f(x))v$ in Theorem 2.4, and within $(\gamma v)(f(x))(\gamma v)$ for some $\gamma > 0$ in Corollary 2.8).
   - **Mathematical issue:** In the proof of Corollary 2.8 (`main.tex`, line 358), the authors invoke Theorem 2.6 with $g(x) := \alpha f(x/\alpha)$ and $h(x) := f(x)$ for $\alpha > 0$ (specializing to $g = h = f$ at $\alpha = 1$), which requires $f(0)$ to be bounded. Without assuming that $f(0)$ is bounded, an $\mathbb{R}_{\ge 0}$-linear operator $L$ satisfies $L(0) = 0$, whereas $f(0)$ can be unbounded above and hence outside every symmetric neighborhood $(\gamma v)(0)(\gamma v)$.
   - **Counterexample (`erratum_theorem_2_4_and_cor_2_8_counterexample` in `VectorSpaceUcCone.lean`):** Take $\mathscr{P}_1 = \mathscr{P}_2 = (\overline{\mathbb{R}}, \xi)$, $v = 1 \in \xi$, and the constant map $f(x) = +\infty$. For every $\alpha > 0$ and $x, y \in \overline{\mathbb{R}}$, $\alpha f(x) + f(y) = +\infty = f(\alpha x + y) \in v(+\infty)v$, so the functional inequality holds; however, for any $\mathbb{R}_{\ge 0}$-linear map $L$ and $\gamma > 0$, $L(0) = 0$ cannot satisfy $+\infty \le L(0) + \gamma v = \gamma$.
   - **Repair (`theorem_2_4` and `corollary_2_8` in `Corollaries.lean`):** Include `IsConeBounded C₂.zeroNhds (f 0)` among the hypotheses.

## Source & Attribution

- **Title**: *Hyers-Ulam Type Stability of the Pexiderized Cauchy Functional Equation in Locally Convex Cones*
- **Author(s)**: Jafar Mohammadpour, Abbas Najati, Iz-iddine EL-Fassi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.07546 (`arXiv:2504.07546v1`); arXiv math.FA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the results of Mohammadpour, Najati, and EL-Fassi (`arXiv:2504.07546`) on the Hyers–Ulam stability of the Pexiderized Cauchy functional equation

$$f(x + y) \in v(g(x) + h(y))v$$

and its specializations (Cauchy, Jensen, $\mathbb{R}_{\ge 0}$-linear operators, extended real cones $\overline{\mathbb{R}} = \mathbb{R} \cup \{+\infty\}$ and $\overline{\mathbb{R}}_+ = [0, +\infty]$, full uc-cones, and vector-space uc-cones) in locally convex cones. All proofs are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `sorry`s.

Foundational locally convex cone and uniform cone (uc-cone) definitions and textbook prerequisites (Keimel–Roth separation, symmetric net completeness, boundedness criteria, and the Minkowski gauge seminorm/norm on vector-space uc-cones) reside in the reusable modules:
- `PaperLib.Analysis.LocallyConvex.LocallyConvexCone`
- `PaperLib.Analysis.LocallyConvex.UniformCone`

## Module Map

- [`Papers/arxiv_2504_07546.lean`](Papers/arxiv_2504_07546/): Top-level umbrella re-exporting the paper modules below.
- [`Papers/arxiv_2504_07546/PexiderStability.lean`](Papers/arxiv_2504_07546/PexiderStability.lean):
  - **Lemma 2.1** (`lemma_2_1`): Keimel–Roth separation criterion ($a \le b + v$ and $b \le a + v$ for all $v \in \mathcal{V}$ implies $a = b$).
  - **Corollary 2.2** (`corollary_2_2`): Additive absorption cancellation ($a + v = b + v$ for all $v \in \mathcal{V}$ implies $a = b$).
  - **Lemma 2.3** (`lemma_2_3_mp`, `lemma_2_3_mpr`): Boundedness criterion via symmetric convergence $\lambda_n a \to 0$ as $\lambda_n \to 0^+$ (with the non-vanishing hypothesis $\exists^\infty n,\, 0 < \lambda_n$ in the reverse implication; see `## Formalization Notes`).
  - **Theorem 2.6** (`theorem_2_6`) and intermediate dyadic steps (`pexider_sub_eval_zero` through `pexiderHyersLimit_unique`): Existence and uniqueness of the additive approximation $A : \mathscr{P}_1 \to \mathscr{P}_2$ with $A(x) \in (\delta v)(f(x))(\delta v)$, $A(x) \in ((1 + \delta)v)(g(x) + h(0))((1 + \delta)v)$, and $A(x) \in ((1 + \delta)v)(h(x) + g(0))((1 + \delta)v)$.
- [`Papers/arxiv_2504_07546/Corollaries.lean`](Papers/arxiv_2504_07546/Corollaries.lean):
  - **Corollary 2.7** (`corollary_2_7`): Hyers–Ulam stability of the Jensen equation $2f\bigl(\tfrac{x+y}{2}\bigr) \in v(f(x) + f(y))v$ (modified `[NR2, Theorem 1]`).
  - **Theorem 2.5** (`theorem_2_5`): Hyers–Ulam stability of additive Jensen operators satisfying $2f\bigl(\tfrac{x+y}{2}\bigr) \in v(f(x) + f(y))v$ (`[NR2, Theorem 1]`).
  - **Corollary 2.8** (`corollary_2_8`) and **Theorem 2.4** (`theorem_2_4`): Stability and superstability of $\mathbb{R}_{\ge 0}$-linear operators $f(\alpha x + y) \in v(\alpha f(x) + f(y))v$ for $\alpha > 0$ (with the boundedness hypothesis on $f(0)$; see `## Formalization Notes`).
  - **Corollary 2.9** (`corollary_2_9_extendedReal`, `corollary_2_9_ennreal`): Specializations to $\overline{\mathbb{R}} = \mathbb{R} \cup \{+\infty\}$ and $\overline{\mathbb{R}}_+ = [0, +\infty]$.
  - **Corollary 2.10** (`corollary_2_10`): Specialization to separated, sequentially symmetrically complete full uc-cones $(\mathscr{P}_2, v)$.
- [`Papers/arxiv_2504_07546/VectorSpaceUcCone.lean`](Papers/arxiv_2504_07546/VectorSpaceUcCone.lean):
  - Intermediate Minkowski gauge estimates (`pexider_gauge_eq_p1` through `pexider_gauge_eq_p5`, `pexider_gauge_four_eps`, `pexider_gauge_telescoping`, `pexider_gauge_limit_bound`).
  - **Theorem 2.11** (`theorem_2_11`): Hyers–Ulam stability of the Pexiderized Cauchy equation in a separated, complete, full uc-cone $(\mathscr{P}_2, \mathcal{V}_2)$ that simultaneously forms a real vector space.
  - Non-vacuity witnesses (`intended_domain_witness_theorem_2_6`, `intended_domain_witness_theorem_2_11`) and compiling counterexamples (`erratum_lemma_2_3_converse_counterexample`, `erratum_theorem_2_4_and_cor_2_8_counterexample`).

## Scope & Verification Notes

- All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Where the compiled preprint `arXiv:2504.07546` omits a side condition required for validity (non-vanishing scalars in the reverse direction of Lemma 2.3, and boundedness of $f(0)$ in Theorem 2.4 and Corollary 2.8), the formal statements include the minimal hypotheses under which the results hold, and `## Formalization Notes` documents each discrepancy alongside a compiling counterexample in `VectorSpaceUcCone.lean`.
- Theorem 2.4 is proved directly from Corollary 2.8 and Lemma 2.1 without requiring antisymmetry of the cone preorder or any additional order-closure hypothesis.

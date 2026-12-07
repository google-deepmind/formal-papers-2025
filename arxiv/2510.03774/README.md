# Hölder property of the resolvent of a monotone operator in Banach spaces (`arXiv:2510.03774v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `Holder_property_of_resolvent_of_a_monotone_operator_in_Banach_spaces_2_.tex` (`arXiv:2510.03774v1`, excluding `%`-commented text).

### Missing Radial Term in Section 3, Lemma 3.1 (lines 173–179)

**Statement in `arXiv:2510.03774v1` (lines 173–179):**
For a uniformly smooth Banach space $E$ and $x, y \in E$ with $x \neq y$, $x \neq 0$, and $y \neq 0$, the lemma states
\[
  \|J(x) - J(y)\| \le 2 \max\{\|x\|, \|y\|\}\,\frac{\rho_E\!\left(2\left\|\frac{x}{\|x\|} - \frac{y}{\|y\|}\right\|\right)}{\left\|\frac{x}{\|x\|} - \frac{y}{\|y\|}\right\|}.
\]

**Discrepancy:**
Lines 193–198 of the proof hold as written, since $\langle j(v), z\rangle \le \|v + z\| - 1$ and $1 - \langle j(u), v\rangle \ge 0$ for unit vectors $u = x/\|x\|$, $v = y/\|y\|$. The proof breaks at **lines 197–199**, where the estimate
\[
  \|y\|(\|u + w\| - 1) + \|x\|(\|u - w\| - 1)
  \le \max\{\|x\|, \|y\|\} \cdot 2\rho_E(\|w\|)
  \qquad (w = v - u + z)
\]
replaces the distinct coefficients $\|y\|$ and $\|x\|$ by $\max\{\|x\|, \|y\|\}$ even though one of the individual summands $\|u \pm w\| - 1$ can be strictly negative when $\|x\| \neq \|y\|$ (for instance, on the non-collinear counterexample below with $z = (-\|u - v\|, 0)$, $\|u + w\| - 1 < 0$ and line 198 strictly exceeds line 199), and at **lines 205–208**, which divide by $\|x/\|x\| - y/\|y\|\|$ without excluding the collinear case $x/\|x\| = y/\|y\|$ (where $\|z\| = 0$ at line 187). Consequently, the printed inequality fails whenever $\|x\| \neq \|y\|$ and $x/\|x\|$ is sufficiently close to $y/\|y\|$:
- **Non-collinear distinct-direction counterexample (`E = EuclideanSpace ℝ (Fin 2)`, `x = !₂[1, 0]`, `y = !₂[9999/100010000, 200/100010000]`)**: here $E$ is a uniformly smooth Banach space, $x \neq y$, $x \neq 0$, $y \neq 0$, and $\|x/\|x\| - y/\|y\|\| = \sqrt{4/10001} > 0$ (strictly positive denominator, with no division by zero), yet $\|J(x) - J(y)\| = \|x - y\| \ge 9999/10000$ strictly exceeds $2 \max\{\|x\|, \|y\|\}\,\rho_E(2\|\hat{x} - \hat{y}\|) / \|\hat{x} - \hat{y}\| \le 16 / \sqrt{10001} < 9999/10000$. Formalized in [`exists_counterexample_keylem1_noncollinear`](Papers/arxiv_2510_03774/Errata.lean).
- **Collinear nonzero pair (`E = ℝ`, `x = 1`, `y = 2`)**: $x \neq y$, $x \neq 0$, $y \neq 0$, yet $x/\|x\| - y/\|y\| = 0$ makes the denominator vanish while $\|J(1) - J(2)\| = 1$. Formalized in [`exists_counterexample_keylem1_collinear`](Papers/arxiv_2510_03774/Errata.lean).

**Adjusted formulations:**
1. **Unit-sphere form (`‖u‖ = ‖v‖ = 1`, `0 < ‖u - v‖`)**: proved directly via the supporting-functional inequality (3.2) ([`supportingFunctional_apply_le_norm_add_sub`](Papers/arxiv_2510_03774/Errata.lean)) in [`keylem_1_unit_sphere`](Papers/arxiv_2510_03774/Errata.lean).
2. **Equal-norm specialization (`‖x‖ = ‖y‖`, `x ≠ y`)**: the radial difference vanishes and the printed bound holds unconditionally ([`keylem_1_norm_eq`](Papers/arxiv_2510_03774/Errata.lean)).
3. **General distinct-direction two-radius bound (`x ≠ 0`, `y ≠ 0`, `‖x‖⁻¹ • x ≠ ‖y‖⁻¹ • y`)**:
   \[
     \|J(x) - J(y)\| \le 2 \min\{\|x\|, \|y\|\}\,\frac{\rho_E\!\left(2\left\|\frac{x}{\|x\|} - \frac{y}{\|y\|}\right\|\right)}{\left\|\frac{x}{\|x\|} - \frac{y}{\|y\|}\right\|} + \bigl|\|x\| - \|y\|\bigr|,
   \]
   proved in [`keylem_1_general`](Papers/arxiv_2510_03774/Errata.lean). Combining this amended inequality with the collinear case (`‖x‖⁻¹ • x = ‖y‖⁻¹ • y`, where $\|J(x) - J(y)\| = |\|x\| - \|y\|| \le \|x - y\|$) proves Theorem 3.2 (lines 212–218) in full with constant $M = 2^{2q} K + 2^{2 - q}$ (in place of $2^{2q} K$ at line 241) in [`dualityMap_holder_of_pUniformlySmooth`](Papers/arxiv_2510_03774/MainResults.lean); note also that uniform smoothness (`IsUniformlySmooth E`) follows automatically from $\rho_E(\tau) \le K \tau^q$ whenever $K \ge 0$.

### Domain Quantification and Generality Notes

- **Domain quantification in Theorems 3.3 and 3.4**: In the preprint statements (lines 267 and 304), $T \colon C \to E$ and $J_r \colon C \to D(A)$ are defined on $C$, while the quantifier reads $x, y \in E$. Matching the domain of definition and line 292 of the proof, [`firmlyNonexpansiveType_holder_on_closedBall`](Papers/arxiv_2510_03774/MainResults.lean) and [`dualResolvent_holder_on_closedBall`](Papers/arxiv_2510_03774/MainResults.lean) quantify over $x, y \in C$ with $\|x\| \le R$ and $\|y\| \le R$.
- **Unneeded ambient hypotheses in Section 2**: Lemmas 2.1–2.4 hold without completeness, reflexivity, strict convexity, or closedness/convexity of $C$, so [`Preliminaries.lean`](Papers/arxiv_2510_03774/Preliminaries.lean) states them in full generality; under `[StrictConvexSpace ℝ E]`, [`dualResolvent_eq_iff_of_strictConvex`](Papers/arxiv_2510_03774/Preliminaries.lean) additionally provides uniqueness of `dualResolvent A r`.

## Source & Attribution

- **Title**: *Hölder property of the resolvent of a monotone operator in Banach spaces*
- **Author(s)**: Changchi Huang, Jigen Peng, Yuchao Tang
- **Copyright**: Copyright © 2025 Changchi Huang, Jigen Peng, Yuchao Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03774 (`arXiv:2510.03774v1`); arXiv math.FA (2025-10-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, preliminary lemmas, main theorems, and proved remarks in the compiled preprint `arXiv:2510.03774v1` (`Holder_property_of_resolvent_of_a_monotone_operator_in_Banach_spaces_2_.tex`, lines 33–339), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses. For mappings $T \colon C \to E$ and resolvents $J_r \colon C \to D(A)$ defined on $C$, Theorems 3.3 and 3.4 quantify over $x, y \in C$ matching their domain of definition and line 292 of the proof. Remark 3.2's closing bibliographic reference to Beauzamy [BB] (that $2$-uniformly smooth and $2$-uniformly convex Banach spaces are isomorphic to Hilbert spaces) is background context not used in any proof and is not formalized separately.

## Section-to-Module Mapping

| Source Section & Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1–2 Preliminaries ((1.2), (2.2), Lemmas 2.1–2.4) | [`Preliminaries.lean`](Papers/arxiv_2510_03774/Preliminaries.lean) | [`lyapunov_add_symm_eq`](Papers/arxiv_2510_03774/Preliminaries.lean), [`exists_mul_norm_sub_sq_le_lyapunov`](Papers/arxiv_2510_03774/Preliminaries.lean), [`exists_mul_norm_sub_sq_le_dualityMap`](Papers/arxiv_2510_03774/Preliminaries.lean), [`exists_two_le_mul_norm_sub_sq_le_dualityMap`](Papers/arxiv_2510_03774/Preliminaries.lean), [`dualResolvent_isFirmlyNonexpansiveType_of_monotone`](Papers/arxiv_2510_03774/Preliminaries.lean), [`dualResolvent_eq_iff_of_strictConvex`](Papers/arxiv_2510_03774/Preliminaries.lean) |
| §3 Main results (Theorem 3.2, Remark 3.1 Kim–Xu, (1.4), Theorems 3.3–3.4, Remark 3.2) | [`MainResults.lean`](Papers/arxiv_2510_03774/MainResults.lean) | [`dualityMap_holder_of_pUniformlySmooth`](Papers/arxiv_2510_03774/MainResults.lean), [`dualityMap_lipschitz_of_two_uniformlySmooth`](Papers/arxiv_2510_03774/MainResults.lean), [`dualityMap_lipschitzWith_one_iff_innerProductSpaceable`](Papers/arxiv_2510_03774/MainResults.lean), [`firmlyNonexpansiveType_norm_sub_le_dualityMap_sub`](Papers/arxiv_2510_03774/MainResults.lean), [`firmlyNonexpansiveType_holder_on_closedBall`](Papers/arxiv_2510_03774/MainResults.lean), [`firmlyNonexpansiveType_lipschitzOn_two`](Papers/arxiv_2510_03774/MainResults.lean), [`dualResolvent_holder_on_closedBall`](Papers/arxiv_2510_03774/MainResults.lean), [`dualResolvent_lipschitzOn_two`](Papers/arxiv_2510_03774/MainResults.lean), [`exists_infiniteDimensional_joint_main_thm2_witness`](Papers/arxiv_2510_03774/MainResults.lean) |
| §3 Statement Discrepancy & Repairs ((3.2), Lemma 3.1) | [`Errata.lean`](Papers/arxiv_2510_03774/Errata.lean) | [`exists_counterexample_keylem1_collinear`](Papers/arxiv_2510_03774/Errata.lean), [`exists_counterexample_keylem1_noncollinear`](Papers/arxiv_2510_03774/Errata.lean), [`supportingFunctional_apply_le_norm_add_sub`](Papers/arxiv_2510_03774/Errata.lean), [`keylem_1_unit_sphere`](Papers/arxiv_2510_03774/Errata.lean), [`keylem_1_norm_eq`](Papers/arxiv_2510_03774/Errata.lean), [`keylem_1_general`](Papers/arxiv_2510_03774/Errata.lean) |
| Public root export | [`../arxiv_2510_03774.lean`](Papers/arxiv_2510_03774/) | Public re-export of `Preliminaries`, `MainResults`, and `Errata` |

See `## Formalization Notes` for the statement discrepancy in Section 3, Lemma 3.1, its compiling counterexamples, and its amended inequalities.

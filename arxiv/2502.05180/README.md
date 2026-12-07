# On a Conjecture with Implications for Multicriteria Decision Making (`arXiv:2502.05180`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Anas Mifrani, *On a conjecture with
implications for multicriteria decision making* (cataloged on arXiv as *Proof of Soland's
conjecture on the efficient solutions to a multicriteria optimization problem*, `arXiv:2502.05180`;
staged at `main.tex`, compiled lines 1–282 up to `\end{document}`).
Because `arxiv_metadata.json` is not present in the staged source directory, no `vN` revision
suffix is recorded locally.

## Formalization Notes

Compiled source audited: `main.tex` (Anas Mifrani, *On a conjecture
with implications for multicriteria decision making*, cataloged on arXiv as *Proof of Soland's
conjecture on the efficient solutions to a multicriteria optimization problem*, `arXiv:2502.05180`,
lines 1–282 up to `\end{document}`; note that `arxiv_metadata.json` is not present in the staged
source directory, so no `vN` revision suffix is recorded locally).

None.

## Source & Attribution

- **Title**: On a conjecture with implications for multicriteria decision making (cataloged on
  arXiv as *Proof of Soland's conjecture on the efficient solutions to a multicriteria optimization
  problem*)
- **Author**: Anas Mifrani
- **Copyright**: Copyright © Anas Mifrani (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2502.05180> (`arXiv:2502.05180v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2502_05180/`,
  `README.md`, and `Papers/arxiv_2502_05180.lean`) is an AI-generated Lean 4
  formalization adapted from the source preprint, translating and formalizing the multicriteria
  efficiency definitions, Soland's Lemma 3, nonsmooth convex KKT necessity under LICQ, and
  Mifrani's bicriteria counterexample (including Section 3's strengthened non-existence result) into
  Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2502_05180.lean`](Papers/arxiv_2502_05180/)
  (`'Papers.arxiv_2502_05180'`, with declarations in `namespace Multiobjective` and
  `namespace Optimization`).
- Every formalizable definition, lemma, and theorem in `main.tex`
  (lines 1–282) is formalized completely under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- For the equality constraint $h_1(y) = y_2 + y_1^{3/2}$ on the criterion space
  $Y = \{y \in \mathbb{R}^2 : g_1(y) \le 0,\, h_1(y) = 0\}$, `Multiobjective.mifraniH1` defines
  `y 1 + (max (y 0) 0) ^ (3 / 2 : ℝ)`, which agrees identically with `y 1 + (y 0) ^ (3 / 2 : ℝ)`
  on the feasible half-plane `0 ≤ y 0` (`mifraniH1_eq_of_nonneg`, `criterionSpace_mifrani_eq_rpow`)
  while remaining genuinely $C^1$ on all of $\mathbb{R}^2$ for the KKT condition at $(0, 0)$.

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2502_05180/Basic.lean) | Section 1 (`\label{sec1}`, lines 151–166) | `Multiobjective.IsEfficientMax`, `Multiobjective.efficientSet`, `Multiobjective.IsProperlyEfficientMax`, `Multiobjective.properlyEfficientSet`, `Multiobjective.properlyEfficientSet_subset_efficientSet`, `Multiobjective.isEfficientMax_iff_multiobjective`, `Multiobjective.isProperlyEfficientMax_iff_multiobjective`, `Multiobjective.criterionSpace`, `Multiobjective.criterionSpacePi`, `Multiobjective.IsUniqueMaxOn`, `Multiobjective.soland_lemma`, `Multiobjective.soland_lemma_pi` |
| [`ConvexKKT.lean`](Papers/arxiv_2502_05180/ConvexKKT.lean) | KKT and subdifferential framework (lines 174–202) | `Optimization.NonlinearProgram.rightDirDeriv_obj_nonneg_of_isLocalMinOn_hasLICQ`, `Optimization.NonlinearProgram.exists_subgradient_kkt_of_isLocalMinOn_hasLICQ`, `Optimization.NonlinearProgram.exists_inner_subgradient_kkt_of_isLocalMinOn_contDiffAt_hasLICQ`, `Optimization.exists_inner_subgradient_kkt_max_of_isMaxOn_contDiffAt`, `Optimization.le_sub_inner_of_mem_subdifferential_neg`, `Optimization.lt_sub_inner_of_strictConcaveOn_mem_subdifferential_neg` |
| [`Counterexample.lean`](Papers/arxiv_2502_05180/Counterexample.lean) | Sections 2 & 3 (`\label{sec3}`, lines 167–202) | `Multiobjective.mifraniFeasible`, `Multiobjective.mifraniObj`, `Multiobjective.mifraniG1`, `Multiobjective.mifraniH1`, `Multiobjective.mifraniProgram`, `Multiobjective.criterionSpace_mifrani_eq`, `Multiobjective.criterionSpace_mifrani_eq_rpow`, `Multiobjective.forall_mem_mifraniFeasible_isEfficientMax`, `Multiobjective.mifrani_tradeoff_ratio`, `Multiobjective.zero_not_isProperlyEfficientMax_mifrani`, `Multiobjective.contDiff_mifraniG1`, `Multiobjective.contDiff_mifraniH1`, `Multiobjective.hasLICQ_mifraniProgram_zero`, `Multiobjective.no_strictMono_concaveOn_isMaxOn_mifrani`, `Multiobjective.no_continuous_strictMono_strictConcaveOn_isUniqueMaxOn_mifrani`, `Multiobjective.soland_conjecture_counterexample`, `Multiobjective.soland_conjecture_strengthened`, `Multiobjective.soland_conjecture_counterexample_pi`, `Multiobjective.soland_conjecture_strengthened_pi` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2502_05180'
```

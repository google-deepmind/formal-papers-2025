# Separating domains from algebraic domains (`arXiv:2504.04189`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Separating domains from algebraic domains* (`arXiv:2504.04189`, submitted 2025-04-08, updated 2025-04-09) by Xiaodong Jia, Qingguo Li, and Wei Luan.

## Source & Attribution

- **Title**: *Separating domains from algebraic domains*
- **Authors**: Xiaodong Jia, Qingguo Li, Wei Luan
- **Copyright**: Copyright © 2025 the authors (retained under the Creative Commons license; no separate copyright notice is embedded in the source `.tex`)
- **Source**: [https://arxiv.org/abs/2504.04189](https://arxiv.org/abs/2504.04189) (`arXiv:2504.04189v2`, submitted 2025-04-08, updated 2025-04-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The adapted source material and formalization are provided without warranties, as set forth in Section 5 of the CC BY 4.0 legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2504_04189.lean`, `Papers/arxiv_2504_04189/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

This formalization is proved completely in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no unformalized sections. It covers all formalizable definitions, examples, background statements, and results in `main.tex`:

- Order-theoretic definitions of dcpo (`Order.IsDirectedComplete`), way-below (`Order.WayBelow`), domain (`Order.IsDirectedComplete` + `Order.IsContinuousPreorder`), compact elements (`IsCompactElement`), algebraic domain (`Order.IsAlgebraicPreorder`), and Scott-continuous maps and retracts (`ScottContinuous`, `Order.IsScottRetract`, and the `Topology.WithScott` equivalence).
- Background examples and cited domain-theory facts from the introduction: finite / finite-height posets are algebraic domains (`Order.isDirectedComplete_of_wellFoundedGT`, `Order.isAlgebraicPreorder_of_wellFoundedGT`), the compact real unit interval `[0, 1]` satisfies `x ≪ y ↔ x < y ∨ x = 0` with `0` as its sole compact element (`unitInterval.wayBelow_iff`, `unitInterval.isCompactElement_iff`, `unitInterval.not_isAlgebraicPreorder`), compact interpolation (`Order.isAlgebraicPreorder_iff_exists_isCompactElement_between`), and the ideal-completion retract theorem (`Order.Ideal.isScottRetract_of_isContinuousPreorder`).
- **Main Theorem (unnumbered main theorem in `main.tex`)**: Every non-algebraic domain admits `[0, 1]` as a Scott-continuous retract (`Papers.arxiv_2504_04189.isScottRetract_unitInterval_of_not_isAlgebraicPreorder`, plus topological `Topology.WithScott` realization `Papers.arxiv_2504_04189.exists_continuousMap_retract_withScott_unitInterval_of_not_isAlgebraicPreorder`).
- **Corollary**: Every countable domain is algebraic (`Papers.arxiv_2504_04189.isAlgebraicPreorder_of_countable`).
- Concrete intended-domain instantiations on the bottomless, non-complete-lattice domain `Set.Ioc (0 : ℝ) 1` (`Papers.arxiv_2504_04189.isScottRetract_unitInterval_Ioc_zero_one`) and the countable infinite domain `WithTop ℕ` (`Papers.arxiv_2504_04189.isAlgebraicPreorder_withTop_nat`).

## Source-to-Module Mapping

| Source item (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Definitions & `[0, 1]` / finite-poset / ideal-retract preliminaries (L61–69) | `PaperLib.Order.Domain.Algebraic` | `Order.IsAlgebraicPreorder`, `Order.isAlgebraicPreorder_iff_exists_isCompactElement_between`, `Order.isAlgebraicPreorder_of_wellFoundedGT`, `Order.IsScottRetract`, `Order.Ideal.isScottRetract_of_isContinuousPreorder`, `unitInterval.wayBelow_iff`, `unitInterval.not_isAlgebraicPreorder` |
| Non-algebraic gap & dyadic interpolation chain (L74–77) | `Papers.arxiv_2504_04189.DyadicChain` | `Papers.arxiv_2504_04189.exists_wayBelow_no_compact_between`, `Papers.arxiv_2504_04189.dyadicGrid`, `Papers.arxiv_2504_04189.dyadicFamily`, `Papers.arxiv_2504_04189.dyadicFamily_wayBelow_iff`, `Papers.arxiv_2504_04189.dyadicFamily_strictMono`, `Papers.arxiv_2504_04189.dyadicFamily_injective` |
| Section `g`, retraction `f`, and `f ∘ g = id` (L78–91) | `Papers.arxiv_2504_04189.MainTheorem` | `Papers.arxiv_2504_04189.retractSection`, `Papers.arxiv_2504_04189.scottContinuous_retractSection`, `Papers.arxiv_2504_04189.retractProj`, `Papers.arxiv_2504_04189.scottContinuous_retractProj`, `Papers.arxiv_2504_04189.retractProj_comp_retractSection` |
| Main Theorem (unnumbered, L70–72) | `Papers.arxiv_2504_04189.MainTheorem` | `Papers.arxiv_2504_04189.isScottRetract_unitInterval_of_not_isAlgebraicPreorder`, `Papers.arxiv_2504_04189.exists_continuousMap_retract_withScott_unitInterval_of_not_isAlgebraicPreorder` |
| Countable-domain Corollary (L93–96) | `Papers.arxiv_2504_04189.MainTheorem` | `Papers.arxiv_2504_04189.isAlgebraicPreorder_of_countable` |
| Umbrella export | `Papers.arxiv_2504_04189` | Re-exports all paper modules |

## Verification

```bash
lake build --no-ansi -q PaperLib.Order.Domain.Algebraic PaperLib.Order.Domain Papers.arxiv_2504_04189
lake exe runLinter --no-build PaperLib.Order.Domain.Algebraic PaperLib.Order.Domain Papers.arxiv_2504_04189
lake exe axioms --module Papers.arxiv_2504_04189
lake exe module-system PaperLib Papers
```

# Formalization of `arXiv:2505.12295`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rank Of bicomplex matrices and system of algebraic equations* (`arXiv:2505.12295`) by Amita Amita, Akhil Prakash, Mamta Amol Wagh, and Suman Kumar.

## Formalization Notes

### 1. Definition 1.11: typographical misprint in the displayed formula

- **Source location**: `Amita_paper.tex` (`arXiv:2505.12295`), Section 1, Definition 1.11, line 224.
- **Note**: The displayed rule for $T : \mathbb{C}_2^n \to \mathbb{C}_2^m$ prints
  $$T(\xi_1, \xi_2, \ldots, \xi_n) = T_1({}^1\xi_1, {}^1\xi_2, \ldots, {}^1\xi_n) e_2 + T_2({}^2\xi_1, {}^2\xi_2, \ldots, {}^2\xi_n) e_2,$$
  with $e_2$ in the first term in place of $e_1$, whereas lines 227, 229, 255, and 370 consistently write $T = T_1 e_1 + T_2 e_2$ and $T(X) = T_1({}^1X) e_1 + T_2({}^2X) e_2$.
- **Consequence**: Under the literal $e_2 + e_2$ formula, every value of $T$ lies in $(\mathbb{C}^m) e_2$, so $\mathrm{range}(T)$ omits $(\mathrm{range}\, T_1) e_1$ whenever $T_1 \neq 0$, falsifying Theorem 1.15(2) and Theorem 2.7.
- **Counterexample & repair in Lean**: [`literalDef11Map_counterexample`](Papers/arxiv_2505_12295/RankAndSystems.lean) constructs `T₁ = id`, `T₂ = 0` on `Fin 1 → ℂ` and proves that `embedE1 (fun _ ↦ 1)` lies in `(LinearMap.range T₁).map embedE1 ⊔ (LinearMap.range T₂).map embedE2` while lying outside `Set.range (literalDef11Map T₁ T₂)`. The formalization defines [`idemLinearMap`](Papers/arxiv_2505_12295/IdempotentLinearMap.lean) as the intended $T_1({}^1x) e_1 + T_2({}^2x) e_2$, for which Theorems 1.15 and 2.7 and all subsequent results hold.

## Source & Attribution

- **Title**: *Rank Of bicomplex matrices and system of algebraic equations*
- **Author(s)**: Amita Amita, Akhil Prakash, Mamta Amol Wagh, Suman Kumar
- **Copyright**: Copyright © 2025 Amita Amita, Akhil Prakash, Mamta Amol Wagh, Suman Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12295 (`arXiv:2505.12295v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, theorems, corollaries, and examples from Sections 1 and 2 of `Amita_paper.tex` (`arXiv:2505.12295`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Branches (1)–(4) of the final classification (Theorem 2.20) are proved without requiring `B ≠ 0`, `n < m` in (1), or `k ≠ 2m` in (4), strictly generalizing the paper's hypotheses on those four branches, while branch (5) assumes `B ≠ 0`.

One typographical misprint in Definition 1.11 (`\label{28}`, where the first term prints `e₂` instead of `e₁` in the displayed rule for `T₁ e₁ + T₂ e₂`) is documented with a counterexample in `## Formalization Notes`; all results in the formalization use the paper's intended definition `T₁(¹x) e₁ + T₂(²x) e₂`.

## Section-to-Module Mapping

| Source Section | Content | Lean Module |
|:--- |:--- |:--- |
| §1 (Defs 1.1–1.7, Thms 1.8–1.9) | Bicomplex numbers `QuadraticAlgebra ℂ (-1) 0`, classification of the four idempotents `0, 1, e₁, e₂`, idempotent coordinates on `ℂ₂`, `ℂ₂ⁿ`, `ℂ₂^{m × n}`, row/column and idempotent spaces and ranks | [Bicomplex.lean](Papers/arxiv_2505_12295/Bicomplex.lean) |
| §1 (Thm 1.10, Defs 1.11–1.13, Thms 1.14–1.15) | Field range/column-space theorem, idempotent product maps `L₁^{nm} ×_e L₁^{nm}` (dimension `2mn`, isomorphism with `ℂ₂^{m × n}`), matrix and idempotent matrix representations, kernel/range splitting | [IdempotentLinearMap.lean](Papers/arxiv_2505_12295/IdempotentLinearMap.lean) |
| §2 (Def 2.1–Thm 2.20, Example 2.16) | Modified rank `ρ_{mr}(A)`, equality `ρ_{ir} = ρ_{ic} = ρ_{mr} = rank(¹A) + rank(²A) = rank(T_A)`, augmented-matrix solvability criteria, homogeneous/inhomogeneous solution spaces, 5-case classification for `A X = B`, concrete bicomplex witnesses for all five branches, and Definition 1.11 counterexample | [RankAndSystems.lean](Papers/arxiv_2505_12295/RankAndSystems.lean) |
| Umbrella export | Re-exports all three modules under `Papers.arxiv_2505_12295` | [../arxiv-2505.12295.lean](Papers/arxiv_2505_12295/) |

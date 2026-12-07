# Formalization of `arXiv:2504.09545v2` — *Note on a problem of Sárközy on multiplicative representation functions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Yuchen Ding, *Note on a problem of
Sárközy on multiplicative representation functions* (`arXiv:2504.09545v2`).

## Formalization Notes

The notes below record statement-level discrepancies between the compiled source preprint
(`Sarkozy-Problem-v2.tex`, `arXiv:2504.09545v2`) and the
formalized Lean 4 results in `Papers.arxiv_2504_09545`.

### 1. Case I index swap in Theorem 1 (`Sarkozy-Problem-v2.tex:148`)

- **Source location**: `Sarkozy-Problem-v2.tex`, line 148
  (`Theorem 1`, `arXiv:2504.09545v2`).
- **Note**: In the printed statement of Theorem 1, Case I reads:
  > I. $b = c = e = 0$ and $f \neq 0$; or $b = c = f = 0$ and $e \neq 0$;

  The second disjunct ($b = c = f = 0$ and $e \neq 0$) is already contained in Case II
  ($b = 0$, $e \neq 0$, and $c = 0$), whereas the symmetric constant-pair condition
  $b = e = f = 0$ and $c \neq 0$ is omitted from Case I. Notice that Case 1 of the author's
  necessity proof (lines 162–168) assumes $b = e = 0$ and establishes that not both $c, f$ vanish
  and not both are nonzero, which yields $(b = c = e = 0 \text{ and } f \neq 0)$ or
  $(b = e = f = 0 \text{ and } c \neq 0)$.
- **Formalized counterexample**: For $(b, c, e, f) = (0, 1, 0, 0)$ (satisfying the standing
  hypothesis $b, c, e, f \in \mathbb{Z}$), every infinite $\mathcal{A} \subset \mathbb{N}$
  satisfies $d(\mathcal{A}, 0 \cdot n + 1) = d(\mathcal{A}, 1) \le 1$ and
  $d(\mathcal{A}, 0 \cdot n + 0) = d(\mathcal{A}, 0) = \infty$, so
  $\limsup_{n \to \infty} \lvert d(\mathcal{A}, b n + c) - d(\mathcal{A}, e n + f) \rvert = \infty$
  holds, yet $(0, 1, 0, 0)$ satisfies none of the literal Cases I–IV (`IsSourceClassification`).
  - `Papers.arxiv_2504_09545.erratum_thm2_counterexample` (`MainTheorem.lean`): proves
    `HasUnboundedLinearDiff 0 1 0 0 ∧ ¬ IsSourceClassification 0 1 0 0`.
  - `Papers.arxiv_2504_09545.not_thm2_literal_iff` (`MainTheorem.lean`): proves
    `¬ (∀ b c e f : ℤ, HasUnboundedLinearDiff b c e f ↔ IsSourceClassification b c e f)`.
- **Formalized statement**: Replacing the second disjunct of Case I by $b = e = f = 0$ and
  $c \neq 0$ (`IsCaseI`, `IsClassification`) restores symmetry and yields the exact equivalence
  proved in `Papers.arxiv_2504_09545.hasUnboundedLinearDiff_iff_isClassification`
  (`MainTheorem.lean`), while sufficiency of the unedited statement still holds in
  `Papers.arxiv_2504_09545.thm2_literal_sufficiency`.

## Source & Attribution

- **Title**: *Note on a problem of Sárközy on multiplicative representation functions*
- **Author**: Yuchen Ding (School of Mathematics, Yangzhou University)
- **Copyright**: Copyright © 2025 Yuchen Ding (retained by the author under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2504.09545 (`arXiv:2504.09545v2`, 2025-10-03; compiled LaTeX
  source `Sarkozy-Problem-v2.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed and provided without warranties of any
  kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the Lean modules under
  [`Papers/arxiv-2504.09545/`](./) and [`Papers/arxiv-2504.09545.lean`](Papers/arxiv_2504_09545/),
  together with `README.md`) is an AI-generated adaptation translated and
  formalized from the preprint. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Formalization Scope

- **Scope**: Formalizes Sárközy's Problem 25 (Problem 1) and its Dirichlet prime proof,
  Yong-Gao Chen's consecutive-triple counterexample $\mathcal{A} = \{4m : m \ge 1\}$, the full
  necessity and sufficiency proofs of Chen's linear classification problem (Problem 2 and
  Theorem 1), the degree $\le 1$ specialization of Problem 3, and
  positive/negative witnesses across Cases I–IV. Problem 3 for higher-degree integer polynomials
  ($r, s \ge 2$) is an open problem posed at the end of the paper; its predicate
  `HasUnboundedPolyDiff` is defined in `Defs.lean`.
- **Statement discrepancy (`## Formalization Notes`)**: Case I of Theorem 1 (`Sarkozy-Problem-v2.tex:148`)
  prints "$b = c = f = 0$ and $e \neq 0$" instead of the symmetric condition
  "$b = e = f = 0$ and $c \neq 0$" established by Case 1 of the proof (lines 162–168). Both the
  literal statement counterexample at $(0, 1, 0, 0)$ and the full equivalence for the symmetric
  classification are proved; see `## Formalization Notes`.

## Module Breakdown & Source Correspondence

| Module | Source correspondence (`Sarkozy-Problem-v2.tex`) | Key declarations (`namespace Papers.arxiv_2504_09545`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2504_09545/Defs.lean) | Abstract, Problem 1, triple diff, Problem 2, Theorem 1, Problem 3 (lines 98–155, 317–327) | `divisorCount`, `enatAbsDiff`, `sarkozyTripleMinDiff`, `limsup_enat_eq_top_iff`, `HasUnboundedLinearDiff`, `HasUnboundedLinearDiffPos`, `HasUnboundedPolyDiff`, `IsSourceCaseI`, `IsCaseI`–`IsCaseIV`, `IsSourceClassification`, `IsClassification` |
| [`SarkozyAndChen.lean`](Papers/arxiv_2504_09545/SarkozyAndChen.lean) | Problem 1 and Chen's triple-difference counterexample (lines 106–129) | `sarkozy_problem_25_direct_bound`, `sarkozy_problem_25`, `sarkozy_problem_25_unbounded_pos`, `chenSet`, `sarkozyTripleMinDiff_chenSet`, `chen_triple_counterexample` |
| [`Necessity.lean`](Papers/arxiv_2504_09545/Necessity.lean) | Necessities of Theorem 1, Cases 1–3 (lines 159–215) | `case1_necessity`, `case2_necessity_left`, `case2_necessity_right`, `case3_nonzero_const`, `case3_dvd_const`, `case3_cross_ne`, `case3_necessity`, `hasUnboundedLinearDiff_imp_isClassification` |
| [`Sufficiency.lean`](Papers/arxiv_2504_09545/Sufficiency.lean) | Sufficiencies of Theorem 1, Cases I–IV (lines 216–312) | `caseI_sufficiency`, `caseII_sufficiency`, `caseIII_sufficiency`, `caseIV_sufficiency`, `isClassification_imp_hasUnboundedLinearDiff`, `isSourceClassification_imp_hasUnboundedLinearDiff` |
| [`MainTheorem.lean`](Papers/arxiv_2504_09545/MainTheorem.lean) | Theorem 1 equivalence, Formalization note witness, Problem 3 for $r, s \le 1$ (lines 140–155, 317–328) | `hasUnboundedLinearDiff_iff_isClassification`, `hasUnboundedLinearDiffPos_iff_isClassification`, `thm2_literal_sufficiency`, `erratum_thm2_counterexample`, `not_thm2_literal_iff`, `sarkozy_problem_3_linear`, `sarkozy_problem_25_from_thm2`, positive/negative case witnesses |
| [`../arxiv-2504.09545.lean`](Papers/arxiv_2504_09545/) | Umbrella module (`'Papers.arxiv_2504_09545'`) | Re-exports all five modules above |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2504_09545'
```

Every `.lean` file in `Papers/arxiv-2504.09545.lean` and `Papers/arxiv-2504.09545/` begins with
`module` and compiles to an `.olean` with `ModuleData.isModule = true` (unrelated unmigrated
legacy entries in `Papers/` may still be flagged by `lake exe module-system PaperLib Papers`).

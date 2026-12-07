# A higher arithmetic on the ordinals (`arXiv:2508.13334v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A higher arithmetic on the ordinals*
- **Author(s)**: Adrian Ducourtial
- **Copyright**: Copyright © 2026 Adrian Ducourtial (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13334 (`arXiv:2508.13334v3`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `MainNumberConjecture` ([`Papers/arxiv_2508_13334/MainNumbers.lean`](Papers/arxiv_2508_13334/MainNumbers.lean)) is formalized as a `Prop` definition rather than an axiom.

## Formalization Notes

All theorems, definitions, examples, and remarks in Adrian Ducourtial's *A higher arithmetic on the ordinals* (`arXiv:2508.13334v3`, `main.tex`, lines 1–317) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In `v3`, the author switched from limit suprema to ordinal limits (`\limsup` / `\liminf`) in Section 3, resolving the earlier non-standard `0 ^ ω = 1` limit behavior so that `paperOpow` and `ordinalHyperop 2` now match Mathlib's `α ^ β` unconditionally.

Three minor formalization notes apply to `arXiv:2508.13334v3`:

1. **Parenthesization of Definition `\label{def:fold}` (`main.tex:219`, `arXiv:2508.13334v3`)**:
   Line 219 writes $\alpha *' (\beta_H + \beta_T) = \lim_{\gamma < \beta_H} (\alpha *' \gamma) * (\alpha *' \beta_T)$ for $\beta > 0$ with $\beta_H > 1$, omitting outer parentheses around $\lim_{\gamma < \beta_H} (\alpha *' \gamma)$. Reading $\lim_{\gamma < \beta_H}$ as scoping over the entire product $(\alpha *' \gamma) * (\alpha *' \beta_T)$ evaluates $\langle 1, \omega + 1 \rangle_1$ to $\lim_{\gamma < \omega} (1 \cdot \gamma + 1) = \omega \ne 1 \cdot (\omega + 1)$ (verified in `Papers.arxiv_2508_13334.ordLiminf_add_one_ne_mul`), contradicting the paper's motivating distributive formula (`main.tex:201–205`) and its proofs of $\langle \alpha, \beta \rangle_1 = \alpha \cdot \beta$ and $\langle \alpha, \beta \rangle_2 = \alpha^\beta$ (`main.tex:281–308`). Following those identities and the Section 4 Remark (`main.tex:225–227`, amending limits to limit infima for totality when $n \ge 3$, $\alpha = 0$, $\beta \ge \omega$), `fold` implements $(\liminf_{\gamma < \beta_H} (\alpha *' \gamma)) * (\alpha *' \beta_T)$, under which every theorem in Sections 1–4 holds.
2. **Naive ordinal multiplication prose index (`main.tex:142`, `arXiv:2508.13334v3`)**:
   The prose introducing `naiveOrdinalMul` refers to multiplication as the ordinal analogue of $[-,-]_2$ (a remnant of earlier 1-based indexing), while Definition `\label{hypop}` (`main.tex:56–66`) and the following theorem (`main.tex:70–76`) index natural multiplication as $[-,-]_1$ and exponentiation as $[-,-]_2$. Both `natHyperop 1` and `naiveOrdinalMul` match the multiplication extension discussed in Section 3.
3. **Well-foundedness of `fold` (`main.tex:214–221`, `arXiv:2508.13334v3`)**:
   Termination of `fold` is established by well-founded ordinal descent via `cnfTail_lt_self_of_ne_zero` and `γ < cnfHead β ≤ β`, and uniqueness of the recursive specification is proved in `eq_fold_of_spec` and `eq_ordinalHyperop_of_spec`.

## Overview & Mathematical Scope

This formalization covers Sections 1–4 of Adrian Ducourtial's preprint *A higher arithmetic on the ordinals* (`arXiv:2508.13334v3`, `main.tex`, lines 1–317) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

1. **Natural-number hyperoperations (Section 2)**: rightward iteration `rightIter` and uniqueness of `0` as a right identity of addition (`zero_unique_rightId_add`), the 0-indexed Goodstein hyperoperation sequence `[a, b]_n` (`natHyperop`, defined as `hyperoperation (n + 1)`) and uniqueness (`eq_natHyperop_of_spec`), identification of `n = 1, 2` with multiplication and exponentiation (`natHyperop_one_and_two`), and leftward iteration `leftIter` together with non-existence of a left identity for exponentiation (`not_exists_leftId_pow`).
2. **Ordinal limits, arithmetic, and naive extension (Section 3)**: ordinal limit supremum (`ordLimsup`), limit infimum (`ordLiminf`), and limit existence (`HasOrdLimit`); transfinite recursive ordinal multiplication (`paperMul`, proved equal to `α * β` in `paperMul_eq_mul`) and exponentiation (`paperOpow`, proved unconditionally equal to `α ^ β` in `paperOpow_eq_opow`, including at base `0` and limit ordinals); and the naive leftward extension (`naiveOrdinalMul`) collapsing to `α * ω` for all `β ≥ ω` (`naiveOrdinalMul_eq_of_omega0_le`).
3. **Cantor Normal Form and head/tail decomposition (Section 4)**: additive principal ordinals (`IsAdditivePrincipal`) characterized as powers `ω ^ α` (`isAdditivePrincipal_iff_exists_omega0_opow`), absorption `ω ^ α + ω ^ β = ω ^ β ↔ α < β`, Cantor Normal Form (`IsCNF`, `cnfExps`) and uniqueness (`existsUnique_isCNF`), examples, length characterizations, and head/tail decomposition (`cnfHead`, `cnfTail`).
4. **Fold and ordinal hyperoperations (Section 4)**: the general `fold` operation and `0`-indexed sequence `ordinalHyperop n α β` (`⟨α, β⟩_n`), uniqueness of right identities (`zero_unique_rightId_ordinalHyperop_zero`, `one_unique_rightId_ordinalHyperop`) and recursive specification (`eq_fold_of_spec`, `eq_ordinalHyperop_of_spec`), right-associative distributive identities for finite and CNF sums (`rightAssocFold`, `natHyperop_succ_eq_rightAssocFold`, `ordinalHyperop_succ_eq_rightAssocFold_cnf`), verification of the Section 4 Remark on `(n ≥ 3, α = 0, β ≥ ω)` oscillation (`ordinalHyperop_zero_base_not_hasOrdLimit`) and `ordLiminf` continuation (`ordinalHyperop_zero_base_of_isAdditivePrincipal`), embedding of natural hyperoperations for all `n : ℕ` (`ordinalHyperop_natCast`), unconditional embedding of ordinal addition, multiplication, and exponentiation (`ordinalHyperop_zero_eq_add`, `ordinalHyperop_one_eq_mul`, `ordinalHyperop_two_eq_opow`), strict monotonicity (`ordinalHyperop_strictMono`), and left cancellativity (`ordinalHyperop_left_cancel`).
5. **Infinite main numbers and conjecture (Section 1)**: infinite main numbers (`infiniteMainNumbers`, `infiniteMainNumber`), the Section 1 open main-number conjecture `MainNumberConjecture : Prop` (`∀ n α, infiniteMainNumber n α = ordinalHyperop (n + 1) ω (ω ^ α)`), and unconditional proofs for `α = 0` at every `n : ℕ` (`infiniteMainNumber_zero`, `infiniteMainNumber_zero_eq_omega0`) as well as for `n = 0` (`infiniteMainNumber_zero_index`) and `n = 1` (`infiniteMainNumber_one`).

## Section-to-Module Mapping

| Paper section (`arXiv:2508.13334v3`) | Source items | Lean module | Key declarations |
| :--- | :--- | :--- | :--- |
| Section 2 (Hyperoperations) | Rightward iteration, `0` unique right identity of `+`, Definition `\label{hypop}`, Theorem (`n = 1, 2`), leftward iteration, non-existence of left identity for `^` | `Papers/arxiv_2508_13334/Hyperoperations.lean` | `rightIter`, `zero_unique_rightId_add`, `natHyperop`, `eq_natHyperop_of_spec`, `natHyperop_one_and_two`, `leftIter`, `not_exists_leftId_pow` |
| Section 3 (Ordinals) | `ordLimsup`, `ordLiminf`, `HasOrdLimit`, transfinite `·` and `^`, naive leftward extension `*` and collapse for `β ≥ ω` | `Papers/arxiv_2508_13334/Hyperoperations.lean` | `ordLimsup`, `ordLiminf`, `HasOrdLimit`, `paperMul`, `paperMul_eq_mul`, `paperOpow`, `paperOpow_eq_opow`, `naiveOrdinalMul`, `naiveOrdinalMul_eq_of_omega0_le` |
| Section 4 (Synthesis: CNF preliminaries) | Additive principal ordinals, `ω`-power characterization, absorption law, Definition `\label{cnf}`, uniqueness of CNF, examples, head/tail `β_H`, `β_T` | `Papers/arxiv_2508_13334/CantorNormalForm.lean` | `IsAdditivePrincipal`, `isAdditivePrincipal_iff_exists_omega0_opow`, `omega0_opow_add_omega0_opow_eq_right_iff`, `IsCNF`, `cnfExps`, `existsUnique_isCNF`, `cnfHead`, `cnfTail`, `cnfHead_add_cnfTail` |
| Section 4 (Synthesis: fold & ordinal hyperoperations) | Distributive identities, Definition `\label{def:fold}`, `⟨α, β⟩_n`, unique right identities, Remark oscillation & `liminf`, embedding of `[a, b]_n`, embedding of `+`, `·`, `^` | `Papers/arxiv_2508_13334/OrdinalHyperop.lean` | `fold`, `ordinalHyperop`, `eq_fold_of_spec`, `eq_ordinalHyperop_of_spec`, `one_unique_rightId_ordinalHyperop`, `rightAssocFold`, `ordinalHyperop_succ_eq_rightAssocFold_cnf`, `ordinalHyperop_zero_base_not_hasOrdLimit`, `ordinalHyperop_natCast`, `ordinalHyperop_zero_eq_add`, `ordinalHyperop_one_eq_mul`, `ordinalHyperop_two_eq_opow` |
| Section 1 (Introduction: main numbers) | Infinite main numbers, Section 1 main-number conjecture (`Prop`), proved `α = 0` (all `n : ℕ`) and `n = 0, 1` instances | `Papers/arxiv_2508_13334/MainNumbers.lean` | `infiniteMainNumbers`, `infiniteMainNumber`, `MainNumberConjecture`, `omega0_mem_infiniteMainNumbers`, `infiniteMainNumber_zero_eq_omega0`, `infiniteMainNumber_zero`, `infiniteMainNumber_zero_index`, `infiniteMainNumber_one` |
| Umbrella re-export | Full paper API | `Papers/arxiv_2508_13334.lean` | Re-exports `CantorNormalForm`, `Hyperoperations`, `MainNumbers`, and `OrdinalHyperop` |

## Verification

From the repository root, build and check the umbrella module with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2508_13334'
```

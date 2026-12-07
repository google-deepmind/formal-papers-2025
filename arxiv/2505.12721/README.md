# On the Existence of Stable Contract Systems (`arXiv:2505.12721v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found while formalizing V. I. Danilov, *On the existence of stable contract systems* (`arXiv:2505.12721v1`, `main.tex`).

### Note

#### 1. Inclusion-Maximal Modest Systems Need Not Be Stable (`main.tex:226`, Conclusion)

- **Compiled location**: `main.tex`, line 226 (Conclusion), `arXiv:2505.12721v1`.
- **Source statement**: *"A minimal ample system $B$ yields a stable $S=W B=F W B$. And a maximal modest $Q$ is stable."*
- **Note**: In Section 4 (`main.tex:206`), the Theorem establishes stability of $S = F(W(D_F(Q)))$ under the hypothesis that $Q$ is a modest system whose firm desirability set $D_F(Q)$ is inclusion-minimal (`MinimalFor (IsModest F W) (desirability F) Q`). Under ample–modest duality (`minimal_isAmple_desirability_iff`), minimality of $D_F(Q)$ among modest systems corresponds to inclusion-minimality of the ample system $B = D_F(Q)$. However, plain inclusion-maximality of $Q$ itself among modest systems (`Maximal (IsModest F W) Q`) does not imply that $Q$ is stable: enlarging a modest system can strictly shrink $D_F$, so an inclusion-maximal modest set $Q$ can remain strictly smaller than $W(D_F(Q))$ without admitting any modest proper superset.
- **Counterexample (`Papers/arxiv_2505_12721/Existence.lean`, under standard Lean axioms)**:
  Consider the finite 1-firm (`Unit`), 2-worker (`Bool`) classical bipartite marriage market with contract set `Bool`, firm preference `false < true` (`errataFirmLe`), worker identity preferences (`errataWorkerLe`), and induced Plott choice functions `errataFirmChoice` and `errataWorkerChoice` (`isPlott_errataFirmChoice`, `isPlott_errataWorkerChoice`).
  - `{false}` is modest (`isModest_errata_singleton_false`).
  - `{false}` is inclusion-maximal among all modest systems (`maximal_isModest_errata_singleton_false`): the unique proper superset `{false, true}` fails modesty because `desirability errataFirmChoice {false, true} = {true}` does not contain `false`.
  - Nevertheless, `{false}` is neither two-agent stable (`not_isStable_errata_singleton_false`) nor classically stable (`not_isClassicalStable_errata_singleton_false`), because `true` is classically blocking (`isClassicalBlocking_errata_true`).
- **Adjusted formulation (`Papers/arxiv_2505_12721/Existence.lean`)**:
  - Keeping Section 4's hypothesis `MinimalFor (IsModest F W) (desirability F) Q` yields stability of `F (W (desirability F Q))` (`isStable_of_minimalFor_isModest`).
  - Combining inclusion-maximality of `Q` among modest systems with inclusion-minimality of `desirability F Q` among modest systems ensures stability of `Q` itself (`isStable_of_maximal_isModest_of_minimalFor`).

## Source & Attribution

- **Title**: *On the existence of stable contract systems*
- **Author(s)**: V. I. Danilov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.12721 (`arXiv:2505.12721v1`); arXiv econ.TH (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes V. I. Danilov's paper *On the existence of stable contract systems* (`arXiv:2505.12721v1`, `main.tex`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders, zero external axioms, and zero open-conjecture hypotheses.

- All formalizable definitions, lemmas, propositions, theorems, and corollaries across Sections 1–4 and the Conclusion are proved in Lean 4 inside `namespace Papers.arxiv_2505_12721`.
- The general paper-independent theory of set choice functions, consistency, substitutability, Plott path independence, the Komornik–Komornik–Viauroux criterion, finite union path independence, maximal-element choice on preorders, and bridges to `Order.ChoiceFunction` and `Finset.IsCoViolatorOp` is formalized in `PaperLib.Order.ChoiceFunction.SetPlott`.
- In the Conclusion (`main.tex`, line 226), the informal remark *"And a maximal modest $Q$ is stable"* is false under set inclusion (`Maximal (IsModest F W) Q`); a 1-firm, 2-worker counterexample and the adjusted formulation (`isStable_of_maximal_isModest_of_minimalFor`) are formalized in `Papers/arxiv_2505_12721/Existence.lean` and documented in `## Formalization Notes`.
- Expository historical remarks in Section 1 (Gale–Shapley trace, Adachi's Tarski fixed-point argument, Dworczak's compensation chains) and Section 3's analogy with Beklemishev–Gabelaia provability logic are historical background rather than formal claims of the paper; the classical linear-order matching specialization and multi-agent Fleiner reduction are proved in full.

## Module Map

| Module | File | Contents |
|:--- |:--- |:--- |
| `PaperLib.Order.ChoiceFunction.SetPlott` | `PaperLib/Order/ChoiceFunction/SetPlott.lean` | Choice functions, consistency, substitutability, Plott path independence equivalences, KKV criterion, finite union path independence, `maximalChoice`, and `Order.ChoiceFunction` / `Finset.IsCoViolatorOp` bridges |
| `Papers.arxiv_2505_12721.Defs` | `Papers/arxiv_2505_12721/Defs.lean` | Two-agent (`IsAcceptable`, `IsUnblocked`, `IsStable`), multi-agent (`IsMultiAcceptable`, `IsMultiUnblocked`, `IsMultiStable`), Fleiner's two-agent reduction (`aggChoice`, `liftFiberChoice`, `fiberChoice`), and classical linear-order matching equivalence |
| `Papers.arxiv_2505_12721.Desirability` | `Papers/arxiv_2505_12721/Desirability.lean` | Desirability operator `desirability C A`, Lemma 1, fixed-point consequence, Lemma 2 (antimonotonicity and `D (C A) = D A`), Löb identity, and bijection with abstract desirability operators `IsDesirabilityOp` |
| `Papers.arxiv_2505_12721.Existence` | `Papers/arxiv_2505_12721/Existence.lean` | Symmetric and asymmetric stability characterizations (Proposition 1), Alkan–Gale ample existence (Lemmas 3–4, Corollary), Sotomayor–Yang modest existence (Lemmas 5–6, Theorem), multi-agent and classical existence, ample–modest duality, 2×2 marriage witness, and `main.tex:226` formalization note counterexample and repair |
| `Papers.arxiv_2505_12721` | `Papers/arxiv_2505_12721.lean` | Root module re-exporting `Defs`, `Desirability`, and `Existence` |

## Source Correspondence Summary

- **Sections 1–2 (`main.tex:23–84`)**: `IsClassicalMatching`, `IsClassicalBlocking`, `IsClassicalStable`, `IsAcceptable`, `IsUnblocked`, `IsStable`, `IsMultiStable`, `isPlott_aggChoice`, `isMultiStable_iff_isStable_aggChoice`, and `isClassicalStable_iff_isStable_fiberChoice_maximalChoice` in `Defs.lean`.
- **Section 3 (`main.tex:86–123`)**: `desirability`, `desirability_inter_self` (Lemma 1), `eq_choice_iff_subset_desirability` (Consequence), `desirability_anti` & `desirability_choice` (Lemma 2), `desirability_loeb` (Eq. (2)), and `isPlott_iff_isDesirabilityOp_desirability` in `Desirability.lean`.
- **Section 4 (`main.tex:124–223`)**: `isStable_iff_eq_inter_desirability` (Eq. (3)), `isStable_iff_eq_apply_desirability` (Proposition 1), `IsAmple`, `isStable_of_isAmple_of_eq` (Lemma 3), `isAmple_alkanGaleStep` (Lemma 4), `isStable_of_minimal_isAmple` (Corollary), `exists_isStable_via_ample`, `isAmple_desirability_of_isStable`, `IsModest`, `isAcceptable_of_isModest` (Lemma 5), `isModest_step` (Lemma 6), `isStable_of_minimalFor_isModest` (Theorem), `exists_isStable_via_modest`, `isModest_of_isStable`, `exists_isMultiStable`, and `exists_isClassicalStable` in `Existence.lean`.
- **Conclusion (`main.tex:224–236`)**: `isModest_of_isAmple`, `isAmple_desirability_of_isModest`, `minimal_isAmple_desirability_iff`, plus the counterexample and adjusted formulation for `main.tex:226` in `Existence.lean`.

## Verification

Run from the repository root:

```bash
lake build PaperLib.Order.ChoiceFunction.SetPlott
lake exe runLinter --no-build PaperLib.Order.ChoiceFunction.SetPlott
lake exe module-system Papers.arxiv_2505_12721 PaperLib.Order.ChoiceFunction.SetPlott
lake exe axioms --module Papers.arxiv_2505_12721
lake exe axioms --module PaperLib.Order.ChoiceFunction.SetPlott
```

# Formalization of `arXiv:2510.26439v2` — When Is the Operation $\tau_{T, L}$ a Triangle Function on $\Delta^+$?

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `main.tex` (*"When is the operation $\tau_{_{T,L}}$ a triangle function on $\Delta^+$?"*, Hongliang Lai, Mengyu Luo, and Jie Zhang, `arXiv:2510.26439v2`).

Each statement discrepancy listed below is backed by a compiling Lean 4 counterexample satisfying all remaining hypotheses, together with the repaired Lean 4 formalization. Minor typographical observations are listed separately under [Minor Typographical & Notation Notes](#minor-typographical--notation-notes).

---

### 1. Printed Formula for the Dual Łukasiewicz T-Conorm $W^*$

1. **Source location**: `main.tex`, Section 2, line 693 (`arXiv:2510.26439v2`):
   $$W^*(x, y) = -\ln\bigl(1 - \min\{\mathrm{e}^{-x} + \mathrm{e}^{-y}, 1\}\bigr).$$
2. **Discrepancy & counterexample**:
   - Under the exponential–logarithmic duality $T^*(x, y) = -\ln T(\mathrm{e}^{-x}, \mathrm{e}^{-y})$ (`main.tex`, line 688) applied to the Łukasiewicz t-norm $W(a, b) = \max\{a + b - 1, 0\}$ (`main.tex`, line 637), the dual t-conorm is
     $$W^*(x, y) = -\ln\bigl(\max\{\mathrm{e}^{-x} + \mathrm{e}^{-y} - 1, 0\}\bigr) = -\ln\bigl(1 - \min\{(1 - \mathrm{e}^{-x}) + (1 - \mathrm{e}^{-y}), 1\}\bigr).$$
   - In the printed display on line 693, each exponential term appears as $\mathrm{e}^{-x}$ and $\mathrm{e}^{-y}$ instead of $1 - \mathrm{e}^{-x}$ and $1 - \mathrm{e}^{-y}$. At $(x, y) = (0, 1)$, the printed formula evaluates to $-\ln(1 - \min\{1 + \mathrm{e}^{-1}, 1\}) = -\ln 0 = \infty$, whereas $W^*(0, 1) = -\ln W(1, \mathrm{e}^{-1}) = 1$. Consequently, $0$ is not an identity element for the printed expression, so it is not a t-conorm on $[0, \infty]$.
3. **Lean counterexamples** (`Papers/arxiv_2510_26439/Preliminaries.lean`):
   - `Papers.arxiv_2510_26439.misprintedLukasiewiczDual`
   - `Papers.arxiv_2510_26439.erratum_lukasiewicz_tconorm_formula_false`
   - `Papers.arxiv_2510_26439.not_isTConorm_misprintedLukasiewiczDual`
4. **Repaired Lean theorems** (`Papers/arxiv_2510_26439/Preliminaries.lean`, `PaperLib/Probability/ProbabilisticMetric/TConormDuality.lean`):
   - `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_one_sub_min`
   - `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_max`
   - `ProbabilityTheory.tconormLukasiewicz_eq`

---

### 2. Domain $[0, 1]$ in the Quasi-Inverse Formula $f^\wedge(1)$ (Example 2.13)

1. **Source location**: `main.tex`, Section 2, Example 2.13, lines 767–768 (`arXiv:2510.26439v2`):
   $$\tau_{_D}(f, g)(x) = \max\bigl\{f(\max\{0, x - g^\wedge(1)\}),\, g(\max\{0, x - f^\wedge(1)\})\bigr\}, \qquad f^\wedge(1) = \sup\{t \in [0, 1] \mid f(t) < 1\}.$$
2. **Discrepancy & counterexample**:
   - Because elements $f \in \Delta^+$ have domain $[0, \infty]$, the quasi-inverse at $1$ is $f^\wedge(1) = \sup\{t \in [0, \infty] \mid f(t) < 1\}$. Restricting the supremum to $t \in [0, 1]$ truncates $f^\wedge(1)$ at $1$ whenever $f(1) < 1$.
   - Taking $f = g = \varepsilon_2 \in \Delta^+$ and $x = 7/2 \in [0, \infty)$, we have $\sup\{t \in [0, 1] \mid \varepsilon_2(t) < 1\} = 1$, which gives $\max\{\varepsilon_2(7/2 - 1), \varepsilon_2(7/2 - 1)\} = \varepsilon_2(5/2) = 1$, whereas $\tau_{_D}(\varepsilon_2, \varepsilon_2)(7/2) = 0$ (matching the full quasi-inverse $\varepsilon_2^\wedge(1) = 2$, which gives $\varepsilon_2(3/2) = 0$).
   - Note also that at the endpoint $x = \infty$, $\tau_{_D}(f, g)(\infty) = 1$ always holds, whereas the expression $x - g^\wedge(1)$ encounters the indeterminate form $\infty - \infty$ when $g^\wedge(1) = \infty$ (e.g., $g = \varepsilon_\infty$); the closed-form formula applies to finite $x \in [0, \infty)$ while $\tau_{_D}(f, g)(\infty) = 1$.
3. **Lean counterexample** (`Papers/arxiv_2510_26439/ExampleDrastic.lean`):
   - `Papers.arxiv_2510_26439.unitTruncQuasiInvOne`
   - `Papers.arxiv_2510_26439.erratum_example_drastic_unit_domain_false`
4. **Repaired Lean theorems** (`Papers/arxiv_2510_26439/ExampleDrastic.lean`, `PaperLib/Probability/ProbabilisticMetric/CanonicalDistributions.lean`):
   - `ProbabilityTheory.DistanceDistributionFun.quasiInv`
   - `Papers.arxiv_2510_26439.tauAddOp_drastic_apply_of_lt_top`
   - `Papers.arxiv_2510_26439.tauAddOp_drastic_top`

---

### 3. Omitted `(LCS)` Hypothesis in the Sufficiency Proposition (Proposition 3.5)

1. **Source location**: `main.tex`, Section 3, Proposition 3.5, lines 1022–1024 and line 1125 (`arXiv:2510.26439v2`):
   > *Given a continuous t-conorm $L$ on $[0, \infty]$ and a t-norm $T$ on $[0, 1]$, if $L$ is Archimedean and $T$ is weakly left continuous, or $L$ is non-Archimedean and $T$ is left continuous, then $\tau_{T, L}$ is a triangle function on $\Delta^+$.*
2. **Discrepancy & counterexample**:
   - The proposition statement omits the condition that $L$ satisfies `(LCS)` (which appears in Theorem 3.1 and is used in Part II of the proof on line 1125; the final sentence of line 1125 also writes "Archimedean" in place of "non-Archimedean satisfying `(LCS)`"). While every continuous Archimedean t-conorm automatically satisfies `(LCS)`, a continuous non-Archimedean t-conorm need not satisfy `(LCS)`.
   - Let $L$ be the continuous non-Archimedean ordinal-sum t-conorm on $[0, \infty]$ defined by $L(u, v) = \min(u + v, 1)$ when $\max(u, v) \le 1$ and $L(u, v) = \max(u, v)$ otherwise (`ordinalTruncAddMax`), which has the nontrivial idempotent $1 \in (0, \infty)$ and fails `(LCS)` on $[0, 1]^2$, and let $T = M = \min$ (a continuous, hence left-continuous, t-norm). Every hypothesis stated in Proposition 3.5 is satisfied, yet $\tau_{M, L}(\varepsilon_{1/2}, \varepsilon_{1/2})$ equals $0$ on $[0, 1)$ and $1$ at $x = 1$, so it is not left-continuous at $x = 1$ and does not map $\Delta^+ \times \Delta^+$ into $\Delta^+$.
3. **Lean counterexamples** (`Papers/arxiv_2510_26439/Sufficiency.lean`):
   - `Papers.arxiv_2510_26439.ordinalTruncAddMax`
   - `Papers.arxiv_2510_26439.isTConorm_ordinalTruncAddMax`
   - `Papers.arxiv_2510_26439.continuous_ordinalTruncAddMax`
   - `Papers.arxiv_2510_26439.not_isArchimedeanTConorm_ordinalTruncAddMax`
   - `Papers.arxiv_2510_26439.not_satisfiesLCS_ordinalTruncAddMax`
   - `Papers.arxiv_2510_26439.not_isRawTriangleFunction_tauOp_godel_ordinalTruncAddMax`
   - `Papers.arxiv_2510_26439.erratum_suff_proo_missing_lcs`
4. **Repaired Lean theorem** (`Papers/arxiv_2510_26439/Sufficiency.lean`):
   - `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_archimedean_or_leftContinuous` (with `SatisfiesLCS L` included in the statement).

---

### Minor Typographical & Notation Notes

* **Section 2, Corollary 2.8 (`main.tex`, line 723, `arXiv:2510.26439v2`)**: The second sentence writes "each continuous Archimedean t-conorm $L$ on $[0, 1]$" where $[0, \infty]$ is intended, matching the first sentence of the same corollary and the surrounding definitions of `(LS)` and `(LCS)`. The formalization states this result on `[0, \infty]` (`ℝ≥0∞`).
* **Section 3 (`main.tex`, lines 864, 1038, 1062, `arXiv:2510.26439v2`)**: Line 864 writes $L(v, 0) = v$ from $\tau_{T,L}(\varepsilon_0, \varepsilon_v) = \varepsilon_{L(0, v)}$ (the left identity $L(0, v) = v$ follows directly, and $\tau_{T,L}(\varepsilon_v, \varepsilon_0) = \varepsilon_{L(v, 0)}$ gives $L(v, 0) = v$ symmetrically); line 1038 writes $u + v = x_0$ for $u_0 + v_0 = x_0$; line 1062 writes "Since $\varepsilon_0(0)$ and $\varepsilon_0(v) = 1$ if $v > 0$" with "$= 0$" omitted after $\varepsilon_0(0)$.

## Source & Attribution

- **Title**: *When is the operation $\tau_{_{T,L}}$ a triangle function on $\Delta^+$?*
- **Authors**: Hongliang Lai, Mengyu Luo, and Jie Zhang
- **Source**: [arXiv:2510.26439](https://arxiv.org/abs/2510.26439) (`arXiv:2510.26439v2`, 2025-11-03; compiled TeX source in `main.tex`)
- **Copyright**: Copyright © 2025 Hongliang Lai, Mengyu Luo, and Jie Zhang (retained under the Creative Commons Attribution 4.0 International License)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the modules under `Papers/arxiv_2510_26439/` and this `README.md`) is an AI-generated formalization adapted from the source preprint, translating its definitions, theorems, examples, and proofs into Lean 4 (`v4.36.0`, `module` system) and documenting three verified statement discrepancies with formal counterexamples in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of every compiled definition, lemma, proposition, example, theorem, and corollary in `main.tex` (`arXiv:2510.26439v2`), resolving Schweizer and Sklar's Problem 7.9.6 (Problem 2.14 in `main.tex`) via the exact necessity-and-sufficiency characterizations in Theorem 3.1 and Corollary 3.6.
- **Reusable foundations**: Built directly over `Mathlib`, `PaperLib.Order.Lattice.TriangularNormDuality`, and the ten probabilistic-metric leaf modules under `PaperLib.Probability.ProbabilisticMetric` (`TNorm`, `TConormDuality`, `IdempotentBlock`, `Archimedean`, `LingMostertShields`, `DistanceDistribution`, `CanonicalDistributions`, `SibleyMetric`, `TriangleFunction`, and `TriangleConvolution`).
- **Formalization notes**: Three statement discrepancies in `arXiv:2510.26439v2` are verified with compiling Lean 4 counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Architecture

| Module | Mathematical Scope |
|:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2510_26439/Preliminaries.lean) | Section 2 repaired $W^*$ formulas and Note 1 counterexample, continuous Archimedean t-conorm classification and strictness, basic monotonicity of $\tau_{T,L}$, and `(LS)` sufficiency |
| [`ExampleDrastic.lean`](Papers/arxiv_2510_26439/ExampleDrastic.lean) | Example 2.13: closed-form formula for $\tau_{_D}$, quasi-inverse additivity, direct proof that $\tau_{_D}$ is a triangle function while $D$ is not left-continuous, and Note 2 counterexample |
| [`Necessity.lean`](Papers/arxiv_2510_26439/Necessity.lean) | Section 3 necessity direction: `(LCS)` for $L$, unit-step and interior-constant monoid identities, continuity and t-conorm axioms for $L$, t-norm axioms for $T$, weak left-continuity of $T$, and left-continuity of $T$ when $L$ has an interior idempotent |
| [`Sufficiency.lean`](Papers/arxiv_2510_26439/Sufficiency.lean) | Section 3 sufficiency direction: strict-level attainment Lemma 3.4, closure and associativity of $\tau_{T,L}$ for continuous Archimedean $L$ and weakly left-continuous $T$, combined amended Proposition 3.5 with `(LCS)`, and Note 3 counterexample |
| [`MainTheorem.lean`](Papers/arxiv_2510_26439/MainTheorem.lean) | Theorem 3.1, bundled `tauTriangleFunOfConditions`, monoid embeddings $p \mapsto V_p$ and $r \mapsto \varepsilon_r$, Corollary 3.6 (continuity and uniform continuity on $(\Delta^+, d_L)$), and regime-separation witnesses |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Module / Library | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Def. 2.1 (`:585–589`) | `DistanceDistribution` | `ProbabilityTheory.DistanceDistributionFun`, `instCompleteLattice` |
| Sec. 2, $\varepsilon_r$, $V_p$, embeddings (1)–(2) (`:591–619`) | `CanonicalDistributions` | `step`, `constInterior`, `step_le_step_iff`, `step_sSup`, `step_sInf`, `step_iSup`, `step_iInf`, `constInterior_le_constInterior_iff`, `constInterior_sSup`, `constInterior_sInf`, `constInterior_iSup`, `constInterior_iInf`, `constInterior_one_eq_step_zero`, `constInterior_zero_eq_step_top` |
| Sec. 2, Def. 2.2 (`:621–622`) | `TriangleFunction` | `ProbabilityTheory.IsTriangleFunction` |
| Sec. 2, Def. 2.3 & basic t-norms (`:624–657`) | `TriangularNormDuality`, `TNorm` | `IsTNormPreOp`, `IsTNorm`, `IsLeftContinuousOp`, `IsWeaklyLeftContinuousOp`, `TNorm.godel`, `TNorm.product`, `TNorm.lukasiewicz`, `TNorm.nilpotentMin`, `TNorm.drastic`, `tnormClosedNilpotentMin`, `IsTNormPreOp.drastic_le`, `IsTNormPreOp.le_min`, `isLeftContinuousOp_nilpotentMin`, `TNorm.not_continuous_nilpotentMin`, `isWeaklyLeftContinuousOp_drastic`, `not_isLeftContinuousOp_drastic`, `tnormClosedNilpotentMin_half_ne_iSup`, `not_isWeaklyLeftContinuousOp_tnormClosedNilpotentMin` |
| Sec. 2, Def. 2.4 & Prop. 2.5 (`:663–674`) | `TNorm` | `IsTConormPreOp`, `continuous_of_isTConormPreOp_zero_id` |
| Sec. 2, `(LS)`, `(LCS)`, t-conorms, duality & $W^*$ formalization note (`:676–702`) | `TNorm`, `TConormDuality`, `Preliminaries` | `SatisfiesLS`, `SatisfiesLCS`, `IsTConorm`, `tnormDual`, `tconormDual`, `isTConorm_tnormDual_iff`, `tconormMax`, `tconormAdd`, `tconormLukasiewicz`, `tconormDrastic`, `IsTConorm.max_le_and_le_drastic`, `satisfiesLCS_tconormMax`, `satisfiesLCS_tconormAdd`, `satisfiesLCS_tconormLukasiewicz`, `not_satisfiesLS_tconormLukasiewicz`, `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_one_sub_min`, `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_max`, `Papers.arxiv_2510_26439.erratum_lukasiewicz_tconorm_formula_false`, `Papers.arxiv_2510_26439.not_isTConorm_misprintedLukasiewiczDual` |
| Sec. 2, Prop. 2.6 (`:711–712`) | `LingMostertShields` | `ling_mostert_shields_tnorm_block`, `ling_mostert_shields_tnorm` |
| Sec. 2, Prop. 2.7 (`:715–716`) | `LingMostertShields`, `Preliminaries` | `ling_mostert_shields_block_lukasiewicz`, `Papers.arxiv_2510_26439.orderedOpIso_tconormAdd_or_lukasiewicz_of_no_nontrivial_idempotent` |
| Sec. 2, Archimedean & $\oplus$ isomorphism (`:718–720`) | `TConormDuality`, `Archimedean` | `IsArchimedeanTConorm`, `isArchimedeanTConorm_iff_forall_not_isIdempotentElem`, `SNorm.lukasiewicz`, `truncAddIsoLukasiewicz`, `isOrderedOpIso_truncAddIsoLukasiewicz` |
| Sec. 2, Cor. 2.8 (`:722–724`) | `Archimedean`, `LingMostertShields`, `Preliminaries` | `ling_mostert_shields_archimedean`, `satisfiesLCS_of_isArchimedeanTConorm`, `satisfiesLS_iff_orderedOpIso_tconormAdd_of_isArchimedean`, `Papers.arxiv_2510_26439.archimedean_tconorm_classification_and_strictness` |
| Sec. 2, Cor. 2.9 (`:726–729`) | `LingMostertShields` | `satisfiesLS_iff_forall_block_orderedOpIso_tconormAdd`, `satisfiesLCS_iff_forall_block_orderedOpIso_tconormAdd` |
| Sec. 2, Def. 2.10 & Prop. 2.11 (`:732–744`) | `TriangleFunction`, `Preliminaries` | `tauOp`, `tauAddOp`, `tauOp_monotone`, `tauOp_top`, `tauOp_mono_args`, `Papers.arxiv_2510_26439.tauOp_monotone_and_top_and_mono_args` |
| Sec. 2, Thm. 2.12 (`:759–761`) | `Preliminaries` | `Papers.arxiv_2510_26439.tauTriangleFunOfSatisfiesLS`, `Papers.arxiv_2510_26439.isTriangleFunction_tauTriangleFunOfSatisfiesLS`, `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_isLeftContinuousOp_of_satisfiesLS` |
| Sec. 2, Ex. 2.13 (`:763–770`) | `ExampleDrastic` | `Papers.arxiv_2510_26439.tauAddOp_drastic_apply_of_lt_top`, `Papers.arxiv_2510_26439.tauAddOp_drastic_top`, `Papers.arxiv_2510_26439.mapsIntoDistanceDistribution_tauAddOp_drastic`, `Papers.arxiv_2510_26439.tauDrastic`, `Papers.arxiv_2510_26439.quasiInv_one_tauDrastic`, `Papers.arxiv_2510_26439.isTriangleFunction_tauDrastic`, `Papers.arxiv_2510_26439.isRawTriangleFunction_tauAddOp_drastic`, `Papers.arxiv_2510_26439.not_isLeftContinuousOp_drastic_and_isRawTriangleFunction`, `Papers.arxiv_2510_26439.erratum_example_drastic_unit_domain_false` |
| Sec. 2, Problem 2.14 (`:773–775`) | `MainTheorem` | Resolved by `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_iff` and `Papers.arxiv_2510_26439.isContinuousRawTriangleFunction_tauOp_iff` |
| Sec. 3, Lemma 3.3 (`:803–811`) | `TriangleConvolution` | `ProbabilityTheory.tauOp_eq_iSup_lt_of_isRawTriangleFunction` |
| Sec. 3, Thm. 3.1 necessity (`:815–991`) | `Necessity`, `MainTheorem` | `Papers.arxiv_2510_26439.satisfiesLCS_of_isRawTriangleFunction_tauOp`, `Papers.arxiv_2510_26439.tauOp_step_step_of_isRawTriangleFunction`, `Papers.arxiv_2510_26439.isTConorm_of_isRawTriangleFunction_tauOp`, `Papers.arxiv_2510_26439.continuous_of_isRawTriangleFunction_tauOp`, `Papers.arxiv_2510_26439.necessity_part_a`, `Papers.arxiv_2510_26439.tauOp_constInterior_of_isRawTriangleFunction`, `Papers.arxiv_2510_26439.isTNorm_of_isRawTriangleFunction_tauOp`, `Papers.arxiv_2510_26439.isWeaklyLeftContinuousOp_of_isRawTriangleFunction_tauOp`, `Papers.arxiv_2510_26439.isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_exists_idempotent`, `Papers.arxiv_2510_26439.necessity_of_isRawTriangleFunction_tauOp`, `Papers.arxiv_2510_26439.isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_not_isArchimedean` |
| Sec. 3, Lemma 3.4 (`:997–1019`) | `Sufficiency` | `Papers.arxiv_2510_26439.exists_eq_and_tauOp_le_of_lt` |
| Sec. 3, Prop. 3.5 (`:1022–1126`) | `Sufficiency` | `Papers.arxiv_2510_26439.mapsIntoDistanceDistribution_tauOp_of_isArchimedean`, `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_isArchimedean`, `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_archimedean_or_leftContinuous`, `Papers.arxiv_2510_26439.erratum_suff_proo_missing_lcs` |
| Sec. 3, Thm. 3.1 (`:788–794`) | `MainTheorem` | `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_iff`, `Papers.arxiv_2510_26439.mapsIntoDistanceDistribution_tauOp_of_conditions`, `Papers.arxiv_2510_26439.tauTriangleFunOfConditions`, `Papers.arxiv_2510_26439.isTriangleFunction_tauTriangleFunOfConditions` |
| Sec. 3, Monoid embeddings & Cor. 3.6 (`:1130–1134`) | `MainTheorem` | `Papers.arxiv_2510_26439.constInterior_monoid_embedding_of_isRawTriangleFunction`, `Papers.arxiv_2510_26439.step_monoid_embedding_of_isRawTriangleFunction`, `Papers.arxiv_2510_26439.isContinuousRawTriangleFunction_tauOp_iff`, `Papers.arxiv_2510_26439.uniformContinuous_of_isContinuousRawTriangleFunction_tauOp` |

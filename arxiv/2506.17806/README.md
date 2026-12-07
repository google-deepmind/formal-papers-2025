# Convergence of $C$-Class Enriched Hardy–Rogers Contractions in Some Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Arsalan Hojjat Ansari and Olaoluwa Jeremiah Omidire
- **Source**: `arXiv:2506.17806v1` (`MANUSCRIPT_ANSARI_OMIDIRE__1_.tex`)
- **Modules**: `Papers/arxiv_2506_17806/{ControlFunctions,Contractions,MainTheorems,ErrataDisproofs}.lean`

## Formalization Notes

All references below are to the compiled LaTeX source
`MANUSCRIPT_ANSARI_OMIDIRE__1_.tex` (`arXiv:2506.17806v1`, Arsalan
Hojjat Ansari and Olaoluwa Jeremiah Omidire, *Convergence of $C$-class Enriched Hardy–Rogers
Contractions in Some Banach Spaces*). Each discrepancy is accompanied by compiling Lean
counterexamples on canonical real normed/Banach spaces in
[ErrataDisproofs.lean](Papers/arxiv_2506_17806/ErrataDisproofs.lean) and sharp amended theorems in
[ControlFunctions.lean](Papers/arxiv_2506_17806/ControlFunctions.lean), [Contractions.lean](Papers/arxiv_2506_17806/Contractions.lean), and
[MainTheorems.lean](Papers/arxiv_2506_17806/MainTheorems.lean).

### 1. Universal Quantification over $(\delta, c_1, \dots, c_5)$ in Contraction Definitions

- **Source location**: `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex`, Definitions 2.9–2.10 (lines
  207–235) and Definitions 3.1–3.2 (lines 265–301).
- **Note**: Each definition is phrased as holding "for any $\delta \in [0, \infty)$ and
  non-negative $c_i \in \mathbb{R}_+$ with $\sum_{i=1}^5 c_i < 1$ (resp. $= 1$)". If read
  literally as universal quantification over $(\delta, c)$ for a fixed operator $P$ (or commuting
  pair $(S, P)$), no mapping $P : Z \to Z$ on a nontrivial real normed space satisfies either
  single-map definition, and any pair $(S, P)$ with $\mathrm{range}(P) \subseteq
  \mathrm{range}(S)$ satisfying the Jungck $C$-class condition for all $(\delta, c)$ collapses to
  identical constant maps ($S u = P v$). Even the standard contraction pair $(S, P) =
  (\mathrm{id}, x \mapsto x / 2)$ on $\mathbb{R}$ fails universal quantification over
  $(\delta, c)$.
- **Lean counterexamples** ([ErrataDisproofs.lean](Papers/arxiv_2506_17806/ErrataDisproofs.lean)):
  `Papers.arxiv_2506_17806.not_forall_delta_coeffs_enrichedHardyRogers`,
  `Papers.arxiv_2506_17806.not_forall_delta_coeffs_enrichedHardyRogersCClass`,
  `Papers.arxiv_2506_17806.forall_delta_coeffs_enrichedJungck_eq_const`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersCClassContraction_id_half`, and
  `Papers.arxiv_2506_17806.not_forall_delta_coeffs_enrichedJungck_id_half`.
- **Repaired formalization** ([Contractions.lean](Papers/arxiv_2506_17806/Contractions.lean),
  [MainTheorems.lean](Papers/arxiv_2506_17806/MainTheorems.lean)): Each contraction class is parameterized explicitly by
  $\delta$ and $c$ (and $S, \psi, \varphi, G$), with positive witnesses on $\mathbb{R}$ and
  `EuclideanSpace ℝ (Fin 2)`.

### 2. Swapped Weights in Scalar Convexity and Unneeded / False Iterate Identity

- **Source location**: `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex`, Definition 2.11 (lines 236–239),
  Theorems 2.12–2.13 (lines 240–250), Theorem 4.1 statement and proof (lines 310–314, 341), and
  Theorem 4.2 statement (lines 505–508).
- **Note**:
  1. Definition 2.11 for $S : \mathbb{R}^n \to \mathbb{R}$ writes
     $S(x + \aleph(y - x)) \le \aleph S(x) + (1 - \aleph) S(y)$ for all $\aleph \in [0, 1]$,
     interchanging the weights $\aleph$ and $1 - \aleph$. Evaluating at $\aleph = 1$ yields
     $S(y) \le S(x)$ for all $x, y$, forcing every map satisfying the literal inequality to be
     constant and failing for the convex map $x \mapsto x_0^2$ on $\mathbb{R}^1$.
  2. Theorems 2.12, 2.13, 4.1, and 4.2 assume that $f, S : B \to B$ on an arbitrary real Banach
     space $B$ are "convex mappings" (undefined for Banach-space codomains), and Theorem 4.1's
     proof (line 341) writes $f_c^2 u = (1 - c) f u + c f^2 u$ "since $f$ is a convex mapping".
     That identity fails even for the linear contraction $f(x) = x / 2$ on $\mathbb{R}$ at
     $c = 1 / 2$ and $u = 1$ ($9 / 16 \ne 3 / 8$).
- **Lean counterexamples** ([ErrataDisproofs.lean](Papers/arxiv_2506_17806/ErrataDisproofs.lean)):
  `Papers.arxiv_2506_17806.forall_literal_convex_eq_const`,
  `Papers.arxiv_2506_17806.not_literal_convex_sq`, and
  `Papers.arxiv_2506_17806.not_averagedMap_iterate_two_linear`.
- **Repaired formalization** ([MainTheorems.lean](Papers/arxiv_2506_17806/MainTheorems.lean)): Theorem 4.1
  (`Papers.arxiv_2506_17806.tendsto_schaeferIterate_of_isEnrichedHardyRogersCClassContraction`,
  `Papers.arxiv_2506_17806.existsUnique_fixedPt_of_isEnrichedHardyRogersCClassContraction`) and
  Theorem 2.12
  (`Papers.arxiv_2506_17806.existsUnique_fixedPt_of_isEnrichedHardyRogersContraction`) require no
  convexity hypothesis on $f$; Theorems 2.13 and 4.2 replace map convexity by
  `δ = 0 ∨ Convex ℝ (Set.range S)` (see Item 6), which holds automatically for any continuous
  affine map `S : B →ᴬ[ℝ] B`
  (`Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_continuousAffineMap`).

### 3. Endpoint $c = 0$ in the Averaged-Mapping Fixed-Point Identity

- **Source location**: `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex`, Lemma 2.14 (lines 251–257).
- **Note**: Lemma 2.14 states $\mathrm{Fix}(f_c) = \mathrm{Fix}(f)$ for all $c \in [0, 1]$
  (also writing $\forall u \in N$ rather than $u \in K$). At $c = 0$, $f_0(u) = (1 - 0) u + 0 \cdot
  f(u) = u$ is the identity map, so $\mathrm{Fix}(f_0) \ne \mathrm{Fix}(f)$ whenever $f \ne
  \mathrm{id}$ (for example $f(x) = 0$ on $\mathbb{R}$).
- **Lean counterexample** ([ErrataDisproofs.lean](Papers/arxiv_2506_17806/ErrataDisproofs.lean)):
  `Papers.arxiv_2506_17806.not_fixedPoints_averagedMap_zero`.
- **Repaired formalization** ([ControlFunctions.lean](Papers/arxiv_2506_17806/ControlFunctions.lean)):
  `Papers.arxiv_2506_17806.isFixedPt_averagedMap_iff` (`c ≠ 0`),
  `Papers.arxiv_2506_17806.fixedPoints_averagedMap_eq` (`0 < c`), and
  `Papers.arxiv_2506_17806.inter_fixedPoints_averagedMap_eq` (`0 < c`).

### 4. Remark 3.3 on Taking $G = \mathrm{id}$ and Weight Normalization

- **Source location**: `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex`, Remark 3.3 (lines 302–307).
- **Note**: Remark 3.3 claims that Definitions 3.1 and 3.2 reduce to Definitions 2.9 and 2.10 by
  setting $G, \psi, \varphi$ to the "identity operator". The coordinate projection $(s, t) \mapsto
  s$ on $[0, \infty)^2$ is not a $C$-class function (since $G(s, t) = s$ holds for all $s, t > 0$,
  violating axiom (2) of Definition 2.1), and Definitions 3.1–3.2 assume $\sum_{i=1}^5 c_i = 1$
  whereas Definitions 2.9–2.10 assume $\sum_{i=1}^5 c_i < 1$.
- **Lean counterexample** ([ErrataDisproofs.lean](Papers/arxiv_2506_17806/ErrataDisproofs.lean)):
  `Papers.arxiv_2506_17806.not_isCClassFunction_fst_remark`.
- **Repaired formalization** ([Contractions.lean](Papers/arxiv_2506_17806/Contractions.lean)):
  `Papers.arxiv_2506_17806.IsEnrichedHardyRogersContraction.cClass_const_mul`, `.exists_cClass`,
  `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersContraction.cClass_const_mul`, and
  `.exists_cClass` embed every ordinary enriched contraction ($\sum c_i < 1$) into the $C$-class
  definitions via rescaled weights $c'_i = c_i / L$ ($L = \sum c_i$), $\psi = \varphi =
  \mathrm{id}$, and $G(s, t) = L s$ (or $G = 0$ with $c' = (1, 0, 0, 0, 0)$ when $L = 0$).

### 5. Proof Steps in Theorems 4.1 and 4.2: Symmetry $c_3 = c_4$ and Additivity of $\psi$

- **Source location**: `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex`, Theorem 4.1 proof (lines 365 and 458)
  and Theorem 4.2 proof (lines 579 and 619); both Theorems 4.1 and 4.2 also share a duplicate
  TeX label in the source (lines 310 and 505).
- **Note**:
  1. Lines 365, 579, and 619 assert that "without loss of generality we can choose our $c_3 = c_4$"
     to deduce $\|f_c u - f_c^2 u\| \le \|u - f_c u\|$ from $(1 - c_5 - c_3) \|f_c u - f_c^2 u\| \le
     (c_1 + c_2 + c_3) \|u - f_c u\|$. Because the weights $c$ are supplied by the contraction
     hypothesis, $c_3$ need not equal $c_4$; for $c = (1/4, 0, 3/4, 0, 0)$ (in 1-based indexing),
     $f(x) = 0$ on $\mathbb{R}$ is a valid $C$-class contraction at $\delta = 0$ yet
     $c_1 + c_2 + c_3 = 1 \not\le 1/4 = 1 - c_5 - c_3$.
  2. Line 458 writes $\psi(\|u^* - f_c^{n+1} u\| + \|f_c^{n+1} u - f_c u^*\|) =
     \psi(\|u^* - f_c^{n+1} u\|) + \psi(\|f_c^{n+1} u - f_c u^*\|)$, treating an arbitrary altering
     distance function $\psi \in \Psi$ as additive. The manuscript's own Section 2 example
     `Papers.arxiv_2506_17806.examplePsi` (Examples 2.5–2.6) satisfies
     $\psi(2 + 2) = 16 \ne 8 = \psi(2) + \psi(2)$.
     (The Theorem 4.2 proof also contains auxiliary presentation slips such as writing $v > u$ in a
     general Banach space at line 513 and interchanging $f_c$ and $f$ at line 613.)
- **Lean counterexamples** ([ErrataDisproofs.lean](Papers/arxiv_2506_17806/ErrataDisproofs.lean)):
  `Papers.arxiv_2506_17806.isEnrichedHardyRogersCClassContraction_zero_asym`,
  `Papers.arxiv_2506_17806.not_c3_eq_c4_reduction_asym`,
  `Papers.arxiv_2506_17806.not_isAlteringDistance_add_examplePsi`, and
  `Papers.arxiv_2506_17806.not_forall_isAlteringDistance_add`.
- **Repaired formalization** ([MainTheorems.lean](Papers/arxiv_2506_17806/MainTheorems.lean)): Theorems 4.1 and 4.2 are
  proved for arbitrary weights $c_i \ge 0$ summing to $1$ (by averaging $(n, n+1)$ and $(n+1, n)$
  in `iter_step_antitone` and splitting on $c_3 \le c_4$ vs. $c_4 \le c_3$ in
  `iter_step_tendsto_zero`) and by passing to the limit using continuity of $\psi$ and $G$ directly
  without additivity of $\psi$.

### 6. Missing Regularity and Range-Convexity Hypotheses in Theorems 2.13 and 4.2

- **Source location**: `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex`, Theorem 2.13 (lines 245–250) and
  Theorem 4.2 (lines 505–508).
- **Note**: Both common fixed-point theorems assert that commuting self-maps $S, f : B \to B$
  on a real Banach space $B$ with $f(B) \subseteq S(B)$ satisfying the Jungck-type contraction
  condition have a unique common fixed point, without assuming continuity of $S$ or closedness of
  $S(B)$, and (when $\delta > 0$) without assuming convexity of $S(B)$ so that $(1 - c) S u_n +
  c f u_n \in S(B)$ for the Jungck–Schaefer iteration.
  1. At $\delta = 0$ (where range convexity holds trivially for the iteration step), the
     discontinuous commuting pair $S(0) = 1$, $S(x) = x / 2$ ($x \ne 0$) and $F(x) = S(x) / 2$ on
     $\mathbb{R}$ satisfies $F(\mathbb{R}) \subseteq S(\mathbb{R})$, all four Banach operator pair
     clauses on $\mathbb{R}$, and both Jungck contraction conditions, yet has no fixed points and no
     common fixed point (here $S$ is discontinuous and $\mathrm{range}(S) = \mathbb{R} \setminus
     \{0\}$ is not closed).
  2. When $\mathrm{range}(S)$ is closed and $\delta > 0$, omitting convexity of $\mathrm{range}(S)$
     still admits counterexamples: for $S(x) = -1$ ($x < 0$), $S(x) = 1$ ($x \ge 0$) and $F(x) =
     -S(x)$ on $\mathbb{R}$, the pair commutes, $\mathrm{range}(F) \subseteq \mathrm{range}(S) =
     \{-1, 1\}$ is closed (though non-convex), and both $\delta = 1$ Jungck contraction conditions
     hold, yet $F$ has no fixed points and no common fixed point exists.
- **Lean counterexamples** ([ErrataDisproofs.lean](Papers/arxiv_2506_17806/ErrataDisproofs.lean)):
  `Papers.arxiv_2506_17806.discontinuousJungckS`,
  `Papers.arxiv_2506_17806.discontinuousJungckF`,
  `Papers.arxiv_2506_17806.commute_discontinuousJungck`,
  `Papers.arxiv_2506_17806.range_discontinuousJungckF_subset`,
  `Papers.arxiv_2506_17806.isBanachOperatorPairOn_discontinuousJungck_clauses`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersContraction_discontinuousJungck`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersCClassContraction_discontinuousJungck`,
  `Papers.arxiv_2506_17806.not_exists_commonFixedPt_discontinuousJungck`,
  `Papers.arxiv_2506_17806.nonconvexRangeJungckS`,
  `Papers.arxiv_2506_17806.nonconvexRangeJungckF`,
  `Papers.arxiv_2506_17806.isClosed_range_nonconvexRangeJungckS`,
  `Papers.arxiv_2506_17806.not_convex_range_nonconvexRangeJungckS`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersContraction_nonconvexRangeJungck`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersCClassContraction_nonconvexRangeJungck`, and
  `Papers.arxiv_2506_17806.not_exists_commonFixedPt_nonconvexRangeJungck`.
- **Repaired formalization** ([MainTheorems.lean](Papers/arxiv_2506_17806/MainTheorems.lean)):
  `Papers.arxiv_2506_17806.exists_jungckSchaefer_of_isEnrichedJungckHardyRogersCClassContraction`,
  `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction`
  (with specializations `_of_continuous`, `_of_isClosed_range`, `_of_delta_zero`, and
  `_of_continuousAffineMap`), and
  `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersContraction`,
  making explicit `δ = 0 ∨ Convex ℝ (Set.range S)` and `Continuous S ∨ IsClosed (Set.range S)`.

## Source & Attribution

- **Title**: *Convergence of C-Class Enriched Hardy-Rogers Contractions in some Banach Spaces*
- **Author(s)**: Arsalan Hojjat Ansari, Olaoluwa Jeremiah Omidire
- **Copyright**: Copyright © 2025 Arsalan Hojjat Ansari, Olaoluwa Jeremiah Omidire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17806v1 (`arXiv:2506.17806v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, example, lemma, remark, and theorem in
Sections 1–4 of the compiled manuscript (Sections 5 and 6 are prose discussion and conclusion),
proved in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on
canonical Mathlib normed/Banach spaces and `IsCClassFunction`.

Several manuscript statements require repaired quantifiers or explicit hypotheses in order to hold
without collapse or counterexample (detailed with compiling counterexamples in
`## Formalization Notes`):

- The four contraction definitions (Definitions 2.9–2.10 and 3.1–3.2) are parameterized explicitly
  by $\delta \ge 0$ and weights $c : \mathrm{Fin}\ 5 \to \mathbb{R}$ (and $S, \psi, \varphi, G$),
  rather than quantified universally over $(\delta, c)$.
- The averaged-mapping fixed-point identity $\mathrm{Fix}(f_c) = \mathrm{Fix}(f)$ (Lemma 2.14) is
  proved for $c > 0$ (failing at $c = 0$).
- Theorem 4.1 and Theorem 2.12 (fixed-point convergence of Schaefer iteration) are proved in full
  without the manuscript's scalar-convexity assumption, without choosing $c_3 = c_4$, and without
  additivity of $\psi$.
- Theorem 4.2 and Theorem 2.13 (common fixed point via Jungck–Schaefer iteration) make explicit
  the range-convexity condition `δ = 0 ∨ Convex ℝ (Set.range S)` and regularity condition
  `Continuous S ∨ IsClosed (Set.range S)`, both justified by counterexamples on $\mathbb{R}$ in
  `ErrataDisproofs.lean`.

## Module Structure

| Module | Manuscript Coverage | Main Declarations |
|:--- |:--- |:--- |
| [ControlFunctions.lean](Papers/arxiv_2506_17806/ControlFunctions.lean) | Sections 1–2 (Definition 1.1, Definitions 2.1–2.4, Examples 2.5–2.6, Lemma 2.7, Definition 2.8, Lemma 2.14) | `Papers.arxiv_2506_17806.IsAlteringDistance`, `Papers.arxiv_2506_17806.examplePsi`, `Papers.arxiv_2506_17806.IsAnsariControlPhi`, `Papers.arxiv_2506_17806.IsMonotoneTriple`, `Papers.arxiv_2506_17806.exists_subseq_dist_tendsto_five_of_not_cauchySeq`, `Papers.arxiv_2506_17806.IsBanachOperatorPairOn`, `Papers.arxiv_2506_17806.averagedMap`, `Papers.arxiv_2506_17806.fixedPoints_averagedMap_eq` |
| [Contractions.lean](Papers/arxiv_2506_17806/Contractions.lean) | Sections 2–3 (Definitions 2.9–2.10, Definitions 3.1–3.2, Remark 3.3) | `Papers.arxiv_2506_17806.IsEnrichedHardyRogersContraction`, `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersContraction`, `Papers.arxiv_2506_17806.IsEnrichedHardyRogersCClassContraction`, `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersCClassContraction`, `.cClass_const_mul`, `.exists_cClass`, $\mathbb{R}$ witnesses |
| [MainTheorems.lean](Papers/arxiv_2506_17806/MainTheorems.lean) | Section 2 (Theorems 2.12–2.13), Section 4 (Theorems 4.1–4.2) | `Papers.arxiv_2506_17806.schaeferIterate`, `Papers.arxiv_2506_17806.tendsto_schaeferIterate_of_isEnrichedHardyRogersCClassContraction`, `Papers.arxiv_2506_17806.existsUnique_fixedPt_of_isEnrichedHardyRogersCClassContraction`, `Papers.arxiv_2506_17806.exists_jungckSchaefer_of_isEnrichedJungckHardyRogersCClassContraction`, `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction`, 2D Euclidean Banach witnesses |
| [ErrataDisproofs.lean](Papers/arxiv_2506_17806/ErrataDisproofs.lean) | Discrepancies in Sections 2–4 (Definitions 2.9–2.11, Theorem 2.13, Lemma 2.14, Definitions 3.1–3.2, Remark 3.3, Theorems 4.1–4.2) | Counterexamples for universal $(\delta, c)$, swapped convexity weights, $c = 0$, $G = \mathrm{id}$, nonlinear $f_c^2$, non-additive $\psi$, $c_3 = c_4$, and missing regularity / range-convexity hypotheses |

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2506_17806.ControlFunctions \
  Papers.arxiv_2506_17806.Contractions Papers.arxiv_2506_17806.MainTheorems \
  Papers.arxiv_2506_17806.ErrataDisproofs
lake exe axioms --module Papers.arxiv_2506_17806.MainTheorems \
  --module Papers.arxiv_2506_17806.ErrataDisproofs
```

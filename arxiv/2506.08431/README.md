# Formalization of `arXiv:2506.08431v1` — *Softly $\pi g\widehat{D}$-Normal Spaces*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Neeraj Kumar Tomar, Fahed Zulfeqarr, and M. C. Sharma,
*Softly $\pi g\widehat{D}$-Normal Spaces* (`arXiv:2506.08431v1`). All sound definitions, propositions,
theorems, corollaries, examples, and sharp positive repairs are formalized in
`namespace Papers.arxiv_2506_08431` under standard Lean axioms, while five compiled key claims
(`Remark 3.6` weak non-reversibility, `Theorem 3.14` Urysohn necessity, `Lemma 3.17`,
`Theorem 4.4`, and `Lemma 5.2` backward direction) together with four example and proof-step
discrepancies are formally refuted by public standard-Lean-axiom counterexamples in
`Papers/arxiv-2506.08431/Errata.lean` (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Softly $\pi g\widehat{D}$-Normal Spaces*
- **Authors**: Neeraj Kumar Tomar, Fahed Zulfeqarr, M. C. Sharma
- **Copyright**: Copyright © 2025 the author(s), retained under the Creative Commons Attribution
  4.0 International license.
- **Source**: <https://arxiv.org/abs/2506.08431> (`arXiv:2506.08431v1`;
  published in *The Mathematics Education*, Vol. LIX, No. 1, pp. 1–17, March 2025;
  DOI: `10.5281/zenodo.15551191`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source preprint and this adaptation are provided on an as-is
  basis without warranties of any kind (see Section 5 of the `CC BY 4.0` license at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2506.08431/`, the
  umbrella module `Papers/arxiv-2506.08431.lean`, and this `README.md` are an AI-generated Lean 4
  formalization adapted from the source preprint `arXiv:2506.08431v1` (with formalization notes,
  counterexamples, and sharp repairs documented below under `## Formalization Notes`). No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structural Findings

- **Umbrella Target**: `Papers.arxiv_2506_08431` (`Papers/arxiv_2506_08431.lean`)
- **Coverage**: Every formalizable definition, proposition, theorem, lemma, corollary, and valid
  example from `main.tex` (`arXiv:2506.08431v1`) is formalized
  inside `namespace Papers.arxiv_2506_08431`. Discrepancies identified during formalization are
  refuted with machine-checked counterexamples on genuine `TopologicalSpace` instances in
  `Papers/arxiv-2506.08431/Errata.lean` and repaired where applicable (see
  `## Formalization Notes` below).
- **Key Structural Finding**: Every regular closed subset is both closed (`IsPiGDHatClosed`) and
  semi-open (`IsPiGDHatOpen`). Consequently, taking `(U, V) = (Bᶜ, B)` shows that **every**
  topological space is unconditionally almost-, softly-, and mildly-$\pi g\widehat{D}$-normal.
  Accordingly, `Theorem 3.12`, `Theorem 3.13`, `Theorem 3.18` (generalized to arbitrary subspaces),
  and the Section 5 `IsSoftlyPiGDHatNormal` conclusions (`Theorems 5.1`, `5.5`, `5.6`, `5.7`, and
  `Corollary 5.3`, generalized by dropping redundant domain/codomain/map hypotheses) hold
  unconditionally, while `Theorem 3.21` ($\pi g\widehat{D}$-$T_1 \implies \pi g\widehat{D}$-$T_2$)
  is proved directly without invoking the faulty singleton normality step in the source proof,
  `Corollary 3.19` is proved via direct clopen preimage preservation (`IsClopen` preserves
  `IsPiGDHatOpen`), `Theorem 5.5` is also proved genuinely for almost continuous and almost
  $\pi g\widehat{D}$-continuous $rc$-preserving injections into softly normal spaces, and
  strengthened genuine versions of `Theorems 5.6` and `5.7` are proved under `(hX : IsQuasiNormal X)`.

## Formalization Notes

All items below concern compiled statements and proofs in `arXiv:2506.08431v1` (`main.tex`
before `\end{document}`) under standard Lean axioms and are backed by machine-checked Lean 4
counterexamples on genuine `TopologicalSpace` instances in `Papers/arxiv-2506.08431/Errata.lean`.

1. **Example 2.8 (`main.tex:144`, `arXiv:2506.08431v1`)**:
   On $X = \{a, b, c\}$ with $\tau = \{X, \emptyset, \{a\}, \{b\}, \{a, b\}\}$, the sets $\{a\}$
   and $\{b\}$ are regular open ($\mathrm{cl}(\{a\}) = \{a, c\}$ and
   $\mathrm{cl}(\{b\}) = \{b, c\}$), so $\{a, b\}$ is $\pi$-open; yet the only $D$-open supersets
   of $\{a, b\}$ force $\widehat{D}\text{-}\mathrm{cl}(\{a, b\}) = X \not\subseteq \{a, b\}$, so
   $\{a, b\}$ is neither $g\widehat{D}$-closed nor $\pi g\widehat{D}$-closed.
   - Disproof: `Papers.arxiv_2506_08431.erratum_ex2_8_not_isPiGDHatClosed`.
   - Repaired witnesses: `Papers.arxiv_2506_08431.ex2_8_isPiGDHatClosed_not_isGDHatClosed_fin3`
     ($\{\emptyset, \{0\}, \{0, 1\}, X\}$ with $A = \{0, 1\}$) and
     `Papers.arxiv_2506_08431.ex2_8_isPiGDHatClosed_not_isGDHatClosed_cofiniteReal`
     (`CofiniteTopology ℝ` with $A = \{0\}^c$).

2. **Example 2.15(2) (`main.tex:177`, `arXiv:2506.08431v1`)**:
   On $X = \{a, b, c\}$ with $\tau = \{\emptyset, \{a\}, \{b\}, \{a, b\}, X\}$, item (2) asserts
   that the $g$-closed sets are $\emptyset, X, \{a\}, \{c\}, \{a, c\}, \{a, b, c\}, \{a, c, d\}$.
   However, $\{a\}$ is not $g$-closed ($\mathrm{cl}(\{a\}) = \{a, c\} \not\subseteq \{a\}$), the
   closed set $\{b, c\}$ is omitted, $X = \{a, b, c\}$ is duplicated, and $\{a, c, d\}$ references
   $d \notin X$.
   - Disproof: `Papers.arxiv_2506_08431.erratum_ex2_15_gClosed_discrepancy`.
   - Repaired exact list: `Papers.arxiv_2506_08431.ex2_15_gClosed_sets`.

3. **Proposition 2.12 Proof Step (`main.tex:163-165`, `arXiv:2506.08431v1`)**:
   The proof asserts $\mathrm{cl}(A) \subseteq \mathrm{pcl}(A) \subseteq w\text{-}\mathrm{cl}(A)$,
   which runs in the opposite direction: every closed set is preclosed, so
   $\mathrm{pcl}(A) \subseteq \mathrm{cl}(A)$. On indiscrete `Fin 2`, $\{0\}$ is $w$-closed with
   $\mathrm{pcl}(\{0\}) = \{0\} \subsetneq X = \mathrm{cl}(\{0\})$. Proposition 2.12 itself holds
   unconditionally (`Papers.arxiv_2506_08431.isPreclosed_of_isWClosed` and
   `Papers.arxiv_2506_08431.isPiGDHatClosed_of_isWClosed`).
   - Disproofs: `Papers.arxiv_2506_08431.erratum_prop2_12_wClosed_closure_not_subset_preClosure`
     (`Fin 2` indiscrete) and
     `Papers.arxiv_2506_08431.erratum_prop2_12_fin4_closure_not_subset_preClosure` (`Fin 4`).

4. **Remark 3.6, Example 3.9, and Example 3.11 (`main.tex:204-229`, `arXiv:2506.08431v1`)**:
   - **Remark 3.6** (`main.tex:204-211`): Every topological space is unconditionally almost-,
     softly-, and mildly-$\pi g\widehat{D}$-normal (`Papers.arxiv_2506_08431.weak_piGDHatNormal_tfae`),
     showing that the weak $\pi g\widehat{D}$-normality implications are reversible
     (`Papers.arxiv_2506_08431.erratum_remark3_6_weak_implications_reversible`).
   - **Example 3.9** (`main.tex:221`): On $X = \{a, b, c\}$,
     $\tau = \{\emptyset, \{a\}, \{a, b\}, \{a, c\}, X\}$, the only $\pi$-closed sets are
     $\emptyset$ and $X$, so $X$ is in fact $\pi g\widehat{D}$-normal (and $\{b\}$, $\{c\}$ are
     disjoint $\pi g\widehat{D}$-open sets), as proved in
     `Papers.arxiv_2506_08431.erratum_ex3_9_isPiGDHatNormal`. The valid assertion that $X$ is
     almost normal and not normal is proved in
     `Papers.arxiv_2506_08431.ex3_9_almost_not_normal`.
   - **Example 3.11** (`main.tex:228-229`): The printed family
     $\{\emptyset, \{a\}, \{b\}, \{d\}, \{a, b\}, \{b, d\}, \{a, b, c\}, \{a, b, d\}, X\}$ omits
     $\{a\} \cup \{d\} = \{a, d\}$ (`Papers.arxiv_2506_08431.erratum_ex3_11_not_union_closed`).
     Adjoining $\{a, d\}$ yields a valid normal (hence $\pi g\widehat{D}$-normal) topology
     (`Papers.arxiv_2506_08431.ex3_11_repaired_piGDHatNormal`).

5. **Theorem 3.14 Necessity Direction (`main.tex:273`, `arXiv:2506.08431v1`)**:
   On a connected softly $\pi g\widehat{D}$-normal five-point preorder space ($1 \to 0, 4$ and
   $3 \to 2, 4$), every continuous map into $[0, 1]$ is constant, so disjoint closed $\pi$-closed
   ($A = \{0, 1\}$) and regular closed ($B = \{2, 3\}$) sets admit no continuous separating
   function into $[0, 1]$ (`¬ ContinuousUrysohnPiRegular X`, proved in
   `Papers.arxiv_2506_08431.erratum_thm3_14_no_urysohn_function`). The sufficiency direction holds
   (`Papers.arxiv_2506_08431.isSoftlyNormal_of_continuousUrysohnPiRegular`,
   `Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_continuousUrysohnPiRegular`, and
   `Papers.arxiv_2506_08431.continuousUrysohnPiRegular_symm_iff`).

6. **Lemma 3.17 (`main.tex:285`, `arXiv:2506.08431v1`)**:
   On $X = \{0, 1, 2, 3\}$ with open sets $\{U \subseteq X \mid 0 \in U \implies U = X\}$,
   $M = \{0, 1, 2\}$ is regular closed and $A = \{0, 3\}$ is $\pi g\widehat{D}$-open, yet
   $A \cap M = \{0\}$ fails to be $\pi g\widehat{D}$-open in $M$
   (`Papers.arxiv_2506_08431.erratum_lem3_17_not_hereditary`). Both `Theorem 3.18`
   (`Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_closedDomain_subtype`, holding unconditionally
   for all subspaces via `instIsSoftlyPiGDHatNormal`) and `Corollary 3.19`
   (`Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_clopen_subtype`, proved directly via clopen
   preimage preservation `Papers.arxiv_2506_08431.isPiGDHatOpen_preimage_of_isClopen`) are
   formalized without relying on `Lemma 3.17`.

7. **Example 4.3 (`main.tex:349`, `arXiv:2506.08431v1`)**:
   On $X = \{a, b, c, d\}$ with
   $\sigma = \{\emptyset, \{a\}, \{c, d\}, \{a, c, d\}, \{d\}, \{a, d\}, X\}$, $\{a\}$ is
   $\pi g\widehat{D}$-closed in $(X, \sigma)$ and $\mathrm{id} : (X, \tau) \to (X, \sigma)$ is
   $\pi g\widehat{D}$-closed (`Papers.arxiv_2506_08431.erratum_ex4_3_piGDHatClosed`). A repaired
   three-point separation witness is proved in
   `Papers.arxiv_2506_08431.ex4_3_repaired_almostPiGAlpha_and_almostPiGDHat_not_piGDHatClosed`.

8. **Theorem 4.4 (`main.tex:353`, `arXiv:2506.08431v1`)**:
   The proof (`main.tex:356`) assumes $\widehat{D}\text{-}\mathrm{cl}(A)$ is closed in $X$. Without
   extra control, almost $\pi$-continuity and $\pi g\widehat{D}$-closedness of $f$ do not preserve
   $\pi g\widehat{D}$-closedness of $A$ on a four-point space
   (`Papers.arxiv_2506_08431.erratum_thm4_4_counterexample`). Sharp positive repairs are proved in
   `Maps.lean` when $A$ is $\pi g$-closed
   (`Papers.arxiv_2506_08431.isPiGDHatClosed_image_of_isAlmostPiContinuous_of_isPiGClosed`) or
   when $f(\widehat{D}\text{-}\mathrm{cl}(A))$ is $\pi g\widehat{D}$-closed
   (`Papers.arxiv_2506_08431.isPiGDHatClosed_image_of_dHatClosure`), jointly witnessed in
   `Papers.arxiv_2506_08431.thm4_4_repaired_witness`.

9. **Lemma 5.2 Backward Direction and Section 5 Terminology Notes (`main.tex:370-390`, `arXiv:2506.08431v1`)**:
   - **Lemma 5.2** (`main.tex:377`): While the forward direction holds unconditionally
     (`Papers.arxiv_2506_08431.subset_piGDHatInterior_of_isPiGDHatOpen_of_subset`), on a
     four-point space $\pi g\widehat{D}\text{-}\mathrm{int}(A) = A$ does not imply
     `IsPiGDHatOpen A` (`Papers.arxiv_2506_08431.erratum_lem5_2_backward_counterexample`).
   - **Section 5 map terms and generalized preservation theorems**: `Theorems 5.1`, `5.5`, and
     `Corollary 5.3` invoke "softly $\pi g\widehat{D}$-closed", "$\pi g\widehat{D}$-irresolute", and
     "softly $\pi g\widehat{D}$-continuous", which are absent from `Definition 4.1`, and the source
     proofs of `Theorems 5.6` and `5.7` (`main.tex:395, 403-404`) assume $\mathrm{int}(\mathrm{cl}(U))$
     and $\mathrm{int}(\mathrm{cl}(V))$ remain disjoint for disjoint $\pi g\widehat{D}$-open sets.
     Because every topological space is unconditionally `IsSoftlyPiGDHatNormal`
     (`Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_topologicalSpace`), all five Section 5
     `IsSoftlyPiGDHatNormal` preservation conclusions (`Theorems 5.1`, `5.5`, `5.6`, `5.7`, and
     `Corollary 5.3`) hold unconditionally in generalized form (dropping redundant domain, codomain,
     and map hypotheses: `Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_continuous_surjection`,
     `Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_closed_irresolute_injection`,
     `Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_almostPiGDHatContinuous_rcPreserving`,
     `Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_piContinuous_piGDHatClosed`, and
     `Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_almostPiContinuous_almostPiGDHatClosed`).
     Moreover, genuine non-trivial preservation theorems using every map hypothesis are proved for
     `Theorem 5.5` under `(hY : IsSoftlyNormal Y)`
     (`Papers.arxiv_2506_08431.isSoftlyNormal_of_isAlmostContinuous_of_isRcPreserving_injective`
     and
     `Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_isSoftlyNormal_of_isAlmostPiGDHatContinuous_of_isRcPreserving_injective`),
     for `Theorems 5.6` and `5.7` under `(hX : IsQuasiNormal X)`
     (`Papers.arxiv_2506_08431.isPiGDHatNormal_of_isPiContinuous_of_isPiGDHatClosedMap`,
     `Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_isQuasiNormal_of_isPiContinuous_of_isPiGDHatClosedMap`,
     `Papers.arxiv_2506_08431.isQuasiPiGDHatNormal_of_isAlmostPiContinuous_of_isAlmostPiGDHatClosedMap`,
     and
     `Papers.arxiv_2506_08431.isSoftlyPiGDHatNormal_of_isQuasiNormal_of_isAlmostPiContinuous_of_isAlmostPiGDHatClosedMap`),
     and for `Corollary 5.8` (preserving `IsQuasiNormal`, `IsSoftlyNormal`, `IsMildlyNormal`, and
     `IsSoftlyPiGDHatNormal`) in `Maps.lean`.

## Module Structure

| Module | Contents | Source Anchor (`main.tex`) |
| :--- | :--- | :--- |
| `Papers/arxiv-2506.08431.lean` | Umbrella re-export module | `arXiv:2506.08431v1` |
| `Papers/arxiv-2506.08431/Defs.lean` | Core subset, normality, separation, and map definitions | Secs. 2–4 |
| `Papers/arxiv-2506.08431/GeneralizedSets.lean` | Generalized closed sets, `Remark 2.6` lattice, `Props 2.9`, `2.12` | Sec. 2 (ll. 76–166) |
| `Papers/arxiv-2506.08431/FiniteTopologies.lean` | Alexandrov preorder `topologyOfPreorder` and `Finset` bridges | Secs. 2–5 |
| `Papers/arxiv-2506.08431/SetExamples.lean` | `Remark 2.6` 12 strictness witnesses, `Exs 2.7`, `2.8`, `2.11`, `2.14`, `2.15` | Sec. 2 (ll. 124–182) |
| `Papers/arxiv-2506.08431/RealPiOpen.lean` | Proof that every open/closed subset of `ℝ` is $\pi$-open/closed | Secs. 2, 5 |
| `Papers/arxiv-2506.08431/SoftlyNormal.lean` | `Remark 3.6`, unconditional collapse, `Thms 3.12–3.15`, `3.18`, `3.21`, `Cor 3.16` | Sec. 3 (ll. 185–307) |
| `Papers/arxiv-2506.08431/SoftlyNormalExamples.lean` | Clopen heredity (`Cor 3.19`), `Exs 3.7–3.11`, `ℝ` witnesses | Sec. 3 (ll. 213–296) |
| `Papers/arxiv-2506.08431/Maps.lean` | Section 4 10-arrow diagram, `Thms 4.4`, `4.5`/`5.4`, `5.1`, `5.5–5.7`, `Cors 5.3`, `5.8`, `ℝ` witness | Secs. 4–5 (ll. 310–412) |
| `Papers/arxiv-2506.08431/MapExamples.lean` | Section 4 10 strictness witnesses, `Def 4.1`, `Exs 4.2`, `4.3`, `Thm 4.4` witness | Sec. 4 (ll. 310–357) |
| `Papers/arxiv-2506.08431/Errata.lean` | Compiling counterexamples for all verified source discrepancies | Secs. 2–5 |

## Verification Summary

| Source Item | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Defs. 2.1–2.5 | `IsPreOpen`..`IsPiGDHatOpen`, `dHatClosure`, `piGDHatClosure`, `piGDHatInterior` | Faithful |
| Remark 2.6 & Exs. 2.7, 2.8, 2.11, 2.14, 2.15 | 12 diagram implications + strictness witnesses, `ex2_7_*`, `ex2_8_*` (repaired), `ex2_11_*`, `ex2_14_*`, `ex2_15_*` | Faithful / Repaired (`Ex 2.8`, `Ex 2.15(2)`) |
| Props. 2.9, 2.12 | `isPiGDHatClosed_of_isClosed`..`isPiGDHatClosed_of_isWClosed` | Faithful (proof-step note in `Prop 2.12`) |
| Defs. 3.1–3.5, 3.20 & Remark 3.6 | `IsSoftlyNormal`..`IsMildlyPiGDHatNormal`, `IsPiGDHatT1`..`T3`, `weak_piGDHatNormal_tfae` | Faithful / Refutes reversibility of weak collapse |
| Exs. 3.7–3.11 | `ex3_7_*`, `ex3_8_*`, `ex3_9_*`, `ex3_11_repaired_piGDHatNormal` | Faithful / Repaired (`Ex 3.9` note, `Ex 3.11`) |
| Thms. 3.12, 3.13 | `isSoftlyPiGDHatNormal_tfae`, `isSoftlyPiGDHatNormal_three_tfae` | Faithful |
| Thm. 3.14 | `isSoftlyNormal_of_continuousUrysohnPiRegular`, `isSoftlyPiGDHatNormal_of_continuousUrysohnPiRegular`, `continuousUrysohnPiRegular_symm_iff`, `isPiClosed_preimage_of_isOpenMap`, `isRegularClosed_preimage_of_isOpenMap` | Repaired sufficiency (`erratum_thm3_14_no_urysohn_function` refutes necessity) |
| Thm. 3.15, Cor. 3.16 | `isSoftlyPiGDHatNormal_range_of_isOpenMap_injective`, `isSoftlyPiGDHatNormal_iff_of_homeomorph` | Faithful |
| Lem. 3.17, Thm. 3.18, Cor. 3.19 | `isSoftlyPiGDHatNormal_closedDomain_subtype`, `isPiGDHatOpen_preimage_of_isClopen`, `isSoftlyPiGDHatNormal_clopen_subtype` | `Lem 3.17` refuted; `Thm 3.18` generalized; `Cor 3.19` faithful |
| Thm. 3.21 | `isPiGDHatT2_of_isPiGDHatT1`, `isPiGDHatT2_of_isPiGDHatT3` | Faithful (alternative proof) |
| Def. 4.1, Sec. 4 diagram, Ex. 4.2, Ex. 4.3, Thm. 4.4 | All 10 implications + strictness witnesses, `def4_1_continuity_witnesses`, `ex4_2_*`, `ex4_3_repaired_*`, `isPiGDHatClosed_image_of_isAlmostPiContinuous_of_isPiGClosed`, `isPiGDHatClosed_image_of_dHatClosure`, `thm4_4_repaired_witness` | Faithful; `Ex 4.3` & `Thm 4.4` refuted in `Errata.lean` and repaired in `Maps.lean`/`MapExamples.lean` |
| Thm. 4.5, Lem. 5.4 | `isAlmostPiGDHatClosedMap_iff` | Generalizes `Thm 4.5` (omits surjectivity), faithful to `Lem 5.4` |
| Thms. 5.1, 5.5–5.7, Lem. 5.2, Cors. 5.3, 5.8 | `isSoftlyPiGDHatNormal_of_continuous_surjection`, `subset_piGDHatInterior_of_isPiGDHatOpen_of_subset`, `isSoftlyPiGDHatNormal_of_closed_irresolute_injection`, `isSoftlyPiGDHatNormal_of_almostPiGDHatContinuous_rcPreserving`, `isSoftlyPiGDHatNormal_of_piContinuous_piGDHatClosed`, `isSoftlyPiGDHatNormal_of_almostPiContinuous_almostPiGDHatClosed`, `IsAlmostClosedMap.isAlmostPiGDHatClosedMap`, `isSoftlyNormal_of_isAlmostContinuous_of_isRcPreserving_injective`, `isSoftlyPiGDHatNormal_of_isSoftlyNormal_of_isAlmostPiGDHatContinuous_of_isRcPreserving_injective`, `isPiGDHatNormal_of_isPiContinuous_of_isPiGDHatClosedMap`, `isSoftlyPiGDHatNormal_of_isQuasiNormal_of_isPiContinuous_of_isPiGDHatClosedMap`, `isQuasiPiGDHatNormal_of_isAlmostPiContinuous_of_isAlmostPiGDHatClosedMap`, `isSoftlyPiGDHatNormal_of_isQuasiNormal_of_isAlmostPiContinuous_of_isAlmostPiGDHatClosedMap`, `isQuasiNormal_of_isAlmostContinuous_of_isAlmostClosedMap`, `isSoftlyNormal_of_isAlmostContinuous_of_isAlmostClosedMap`, `isMildlyNormal_of_isAlmostContinuous_of_isAlmostClosedMap`, `isSoftlyPiGDHatNormal_of_isAlmostContinuous_of_isAlmostClosedMap`, `sec5_preservation_real_witness` | `Lem 5.2` (←) refuted; `Thms 5.1, 5.5–5.7` & `Cor 5.3` generalized + strengthened companions proved; `Cor 5.8` proved; `sec5_preservation_real_witness` & `real_normality_and_separation_witness` proved on `ℝ` |

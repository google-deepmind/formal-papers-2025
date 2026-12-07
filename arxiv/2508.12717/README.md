# New $r$-Euler-Mahonian Statistics Involving Denert's Statistic (`arXiv:2508.12717`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Shao-Hua Liu, *New $r$-Euler-Mahonian
Statistics Involving Denert's Statistic*, `arXiv:2508.12717v1` (`New_r_Euler_Mahonian_statistics.tex`,
corresponding to DOI https://doi.org/10.37236/15094 in *The Electronic Journal of Combinatorics*,
2026).

## Formalization Notes

Source: Shao-Hua Liu, *New $r$-Euler-Mahonian Statistics Involving Denert's Statistic*,
`arXiv:2508.12717v1` (`New_r_Euler_Mahonian_statistics.tex`, DOI
https://doi.org/10.37236/15094).

### 1. Boundary Case $\ell = 1$, $h = g + 2$ in the Remark Following Theorem 1.4

- **Source location**: `New_r_Euler_Mahonian_statistics.tex`, lines
  368--373 (Remark 1.2 immediately following Theorem 1.4).
- **Mathematical observation**: Under the standing assumptions $g, \ell \ge 1$, the Remark states
  that small examples show $(g\textsf{exc}_{\ell}, g\textsf{den}_{h})$ is not
  $(g + \ell - 1)$-Euler--Mahonian when $h > g + \ell$. When $\ell = 1$ and
  $h = g + 2 = g + \ell + 1$, however, the two statistics $g\textsf{den}_{g+2}$ and
  $g\textsf{den}_{g+1}$ coincide on every permutation $\sigma \in \mathfrak{S}_n$:
  - In $1$-indexed notation, any position $i \in g\textsf{Exclp}_{g+1}(\sigma) \setminus
    g\textsf{Exclp}_{g+2}(\sigma)$ satisfies $\sigma_i \ge i + g$ and $\sigma_i \le g + 1$, which
    forces $i = 1$ and $\sigma_1 = g + 1$.
  - Every $j \in g\textsf{Exclp}_{g+2}(\sigma)$ satisfies $j \ge 2$ and
    $\sigma_j \ge j + g \ge g + 2 > \sigma_1$, so removing position $1$ from the excedance-letter
    block leaves $\textsf{inv}(g\textsf{EXCL})$ unchanged while decreasing the position weight sum
    $\sum (i + g - 1)$ by $g$.
  - Meanwhile, all $g$ values $\{1, \dots, g\}$ lie outside $g\textsf{Exclp}_{g+2}(\sigma)$ and
    appear at positions $> 1$, so prepending $\sigma_1 = g + 1$ to $g\textsf{NEXCL}_{g+2}(\sigma)$
    increases $\textsf{inv}(g\textsf{NEXCL})$ by $g$, leaving $g\textsf{den}_{g+2}(\sigma) =
    g\textsf{den}_{g+1}(\sigma)$.
  - Consequently, by Theorem 1.4 at $(\ell, h) = (1, g + 1)$, the pair
    $(g\textsf{exc}_{1}, g\textsf{den}_{g+2})$ is $g$-Euler--Mahonian for every $g \ge 1$ (for
    example, at $g = 1$, $(\textsf{exc}, \textsf{den}_{3})$ is Euler--Mahonian).
- **Counterexample in Lean (`Papers/arxiv_2508_12717/GapLevelSharpness.lean`, under standard Lean
  axioms)**:
  - `Papers.arxiv_2508_12717.gGapLevelDenert_add_two_eq_add_one`: proves
    `σ.gGapLevelDenert g (g + 2) = σ.gGapLevelDenert g (g + 1)` for all `n g : ℕ` and
    `σ : Equiv.Perm (Fin n)`.
  - `Papers.arxiv_2508_12717.erratum_remark_gapLevel_add_two_isREulerMahonian`: proves
    `Equiv.Perm.IsREulerMahonian (g + 1 - 1) (fun _ σ ↦ (σ.gGapLevelExcedanceCount g 1, σ.gGapLevelDenert g (g + 2)))`
    for every `1 ≤ g`.
- **Sharp amended statement (`Papers/arxiv_2508_12717/GapLevelSharpness.lean`)**:
  - `Papers.arxiv_2508_12717.not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_repaired`:
    for all `1 ≤ g`, `1 ≤ l`, and `g + l < h` with `¬ (l = 1 ∧ h = g + 2)` (equivalently, either
    `2 ≤ l` and `g + l < h`, or `l = 1` and `g + 3 ≤ h`), the pair
    `(gGapLevelExcedanceCount g l, gGapLevelDenert g h)` is not `(g + l - 1)`-Euler--Mahonian. In
    particular, for $\ell \ge 2$ the bound $h \le g + \ell$ of Theorem 1.4 is tight, whereas for
    $\ell = 1$ the tight bound is $h \le g + 2$, as summarized by the exact equivalence
    `Papers.arxiv_2508_12717.isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_iff`.

## Source & Attribution

- **Title**: *New $r$-Euler-Mahonian Statistics Involving Denert's Statistic*
- **Author(s)**: Shao-Hua Liu
- **Copyright**: Copyright © 2025–2026 Shao-Hua Liu (retained under CC BY 4.0; 2025 arXiv preprint, 2026 EJC publication).
- **Source**: https://arxiv.org/abs/2508.12717 (`arXiv:2508.12717v1`); DOI: https://doi.org/10.37236/15094; *The Electronic Journal of Combinatorics* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every definition, explicit bijective construction ($\phi_n^{\mathrm{den}}$,
  $\psi_n^{\mathrm{den}}$, $\phi_{g,h,n}^{\mathrm{den}}$, $\psi_{g,h,n}^{\mathrm{den}}$), lemma
  (Lemmas 2.1, 2.2, and 4.1), theorem (Theorems 1.1, 1.2, 1.3, 1.4, 2.1, and 4.1, plus Denert's
  conjecture and the Mahonian / $r$-Eulerian corollaries in Section 1), corollary (Corollary 1.1),
  worked example and figure/table illustration (Section 1 examples, Examples 2.1--2.2 with
  `Fig_exm_1.pdf` / `Fig_exm_2.pdf`, and Section 3 Table 1), and sharpness remark in
  `New_r_Euler_Mahonian_statistics.tex` is formalized in Lean 4 on
  canonical `Equiv.Perm (Fin n)` ($0$-indexed) carriers. See `## Formalization Notes`
  for the boundary case $\ell = 1$, $h = g + 2$ in the Remark following Theorem 1.4.

## Module Map

### Shared `PaperLib` Prerequisites (`PaperLib/Combinatorics/Enumerative/EulerMahonian/`)

- `PaperLib/Combinatorics/Enumerative/EulerMahonian/Basic.lean`: `Equiv.Perm.inversionsSet`,
  MacMahon's $q$-factorial identity (`sum_pow_card_inversionsSet_eq_qFactorial`), Rawlings's $r$-gap
  statistics (`rDescentSet`, `rDescentCount`, `rExcedanceSet`, `rExcedanceCount`, `rInversions`,
  `rMajorIndex`), and permutation-statistic equidistribution predicates (`IsStatEquidistributedOn`,
  `IsStatEquidistributed`, `IsEulerian`, `IsMahonian`, `IsEulerMahonian`, `IsREulerian`,
  `IsREulerMahonian`).
- `PaperLib/Combinatorics/Enumerative/EulerMahonian/Denert.lean`: `Finset.crossInversions`,
  block inversion decompositions, Denert's statistic `denert`, Han's $r$-Denert `rDenert`, $r$-level
  statistics (`rLevelExcedanceSet`, `rLevelExcedanceCount`, `rLevelExcedanceLetterPos`,
  `rLevelDenert`), two-parameter $(g, \ell)$ / $(g, h)$ gap-level statistics
  (`gGapLevelExcedanceSet`, `gGapLevelExcedanceCount`, `gGapLevelExcedanceLetterPos`,
  `gGapLevelDenert`), backward cross-inversion vanishing, and Dumont position-value dualities
  (`card_filter_le_lt_add`, `card_filter_gGap_dumont`, `card_filter_dumont`).
- `PaperLib/Combinatorics/Enumerative/EulerMahonian/ActiveInsertion.lean`: maximum-value
  insertion `insertMaxPerm`, product bijection `insertMaxPermEquiv`, active insertion slots
  `IsActiveInsertPos`, active-slot count `card_filter_isActiveInsertPos`, and active/inactive step
  updates for `(rDescentCount r, rMajorIndex r)`.
- `PaperLib/Combinatorics/Enumerative/EulerMahonian/RawlingsCriterion.lean`: step summation
  recurrence `sum_perm_succ_rDescentCount_rMajorIndex`, Rawlings's step-bijection criteria
  (`isREulerMahonian_of_step_bijection`, `isREulerMahonian_of_step_bijection_forall`,
  `isEulerMahonian_of_step_bijection`, `isMahonian_of_step_bijection`), and Mahonianity / $[n]_q!$
  identities for `rMajorIndex` and `majorIndex`.

### Paper Formalization (`Papers/arxiv_2508_12717/`, `namespace Papers.arxiv_2508_12717`)

- `Papers/arxiv_2508_12717/CycleShift.lean`: last-element deletion `removeLastPerm`, sorted
  position and value-sorted position lists (`sortedPosList`, `sortedByValPosList`), and
  `List.formPerm` evaluation lemmas.
- `Papers/arxiv_2508_12717/CycleInversions.lean`: forward value-replacement cycle and right-shift
  cycle inversion and cross-inversion updates, critical non-$g$-gap excedance-letter positions
  (`IsCriticalNonGGapExcedanceAt`, `maxCriticalNonGGapPos`, `maxCriticalNonGGapVal`), and
  `cycleShift_witness`.
- `Papers/arxiv_2508_12717/GapLevelBijection.lean`: Section 4 forward map `phiGapLevelDen`
  ($\phi_{g,h,n}^{\mathrm{den}}$), Case 1 statistic updates, and Case 2 / Case 3 pointwise
  evaluation formulas (`case2_apply_eval`, `case3_apply_eval`).
- `Papers/arxiv_2508_12717/GapLevelUpdate.lean`: Section 4 Case 2 and Case 3 proofs of Eq. (4.7)
  (`gGapLevelExcedanceLetterPos_phiGapLevelDen`, `gGapLevelDenert_phiGapLevelDen`).
- `Papers/arxiv_2508_12717/GapLevelCritical.lean`: Section 4 Case 2 and Case 3 characterizations
  of `maxCriticalNonGGapVal` (`maxCriticalNonGGapVal_phiGapLevelDen_case2`,
  `phiGapLevelDen_case3_not_case2Cond`).
- `Papers/arxiv_2508_12717/GapLevelInverse.lean`: explicit inverse `psiGapLevelDen`
  ($\psi_{g,h,n}^{\mathrm{den}}$), `psiGapLevelDen_phiGapLevelDen`, `phiGapLevelDen_bijective`,
  `phiGapLevelDenEquiv`, Theorem 4.1 (`newBijection_gGapLevelDenert`), Mahonianity of
  $g\mathrm{den}_h$ and $r\mathrm{den}$ (`gGapLevelDenert_isMahonian`, `rDenert_isMahonian`), and
  `gapLevelInverse_witness`.
- `Papers/arxiv_2508_12717/DenertBijection.lean`: Section 1 inline examples
  (`section1_denert_example`, `section1_rLevel_example`) and Section 2 specialization
  (`phiDen`, `psiDen`, `phiDenEquiv`), Lemma 2.1 (`excedanceSet_phiDen`, `denert_phiDen`),
  Lemma 2.2 (`phiDen_bijective`, `maxCriticalNonGGapVal_phiDen_case2`), Theorem 2.1
  (`newBijection_denert`), Denert's conjecture (`excedanceCount_denert_isEulerMahonian`),
  `denert_isMahonian`, and Examples 2.1--2.2 (`example_case2_phiDen`, `example_case3_phiDen`).
- `Papers/arxiv_2508_12717/LevelExcedanceMain.lean`: Section 3 step updates (Eqs. (3.5)--(3.6):
  `rLevelExcedanceSet_phiDen_br`, `rLevelExcedanceSet_phiDen`, `rLevelExcedanceCount_phiDen`),
  Theorem 1.3 (`rLevelExcedanceCount_denert_isREulerMahonian`), and Table 1
  (`denertBijection_witness`).
- `Papers/arxiv_2508_12717/GapLevelMain.lean`: Section 4 Lemma 4.1
  (`gGapLevelExcedanceSet_eq_filter_gGapLevelExcedanceLetterPos`), Eq. (4.8)
  (`gGapLevelExcedanceSet_phiGapLevelDen_b`, `gGapLevelExcedanceSet_phiGapLevelDen`,
  `gGapLevelExcedanceCount_phiGapLevelDen`), Theorem 1.4
  (`gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian`), Corollary 1.1
  (`rLevelExcedanceCount_rLevelDenert_isREulerMahonian_of_le`), Theorem 1.1
  (`rLevelExcedanceCount_rLevelDenert_isREulerMahonian`), Theorem 1.2
  (`gGapLevelExcedanceCount_gGapLevelDenert_self_isREulerMahonian`,
  `gGapLevelExcedanceCount_gGapLevelDenert_add_isREulerMahonian`), and Section 1.2 corollaries
  (`rExcedanceCount_rDenert_isREulerMahonian`, `rExcedanceCount_isREulerian`,
  `excedanceCount_isEulerian`).
- `Papers/arxiv_2508_12717/GapLevelSharpness.lean`: Section 1 Remark 1.1 sharpness
  (`not_isREulerMahonian_rExcedanceCount_denert`, `isREulerMahonian_rExcedanceCount_denert_iff`),
  Remark 1.2 boundary coincidence (`gGapLevelDenert_add_two_eq_add_one`,
  `erratum_remark_gapLevel_add_two_isREulerMahonian`), sharp repaired non-equidistribution
  (`not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_repaired`), complete parameter
  classification (`isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_iff`), and
  `gapLevelMain_witness`.
- `Papers/arxiv_2508_12717.lean`: top-level umbrella module exporting all paper modules.

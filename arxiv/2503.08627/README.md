# Counting Cospectral Graphs Obtained via Switching (`arXiv:2503.08627`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Aida Abiad, Nils van de Berg, and Robin
Simoens, *"Counting cospectral graphs obtained via switching"* (`arXiv:2503.08627`, DOI
`10.1016/j.disc.2025.114775`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiomatic pillars (`megatheorem`s).

## Formalization Notes

This document records the four compiled-source discrepancies identified while formalizing
`paper_enumeration.tex` (Aida Abiad, Nils van de Berg, and Robin
Simoens, *Counting cospectral graphs obtained via switching*, `arXiv:2503.08627`, DOI
`10.1016/j.disc.2025.114775`). In `paper_enumeration.tex`, `theorem`, `corollary`, and `lemma`
share a single sequential counter (`1`–`24`), while `definition` uses its own counter (`1`–`8`);
compiled numbers below match that exact LaTeX numbering. Each discrepancy has a compiling
counterexample/disproof theorem and an adjusted formulation proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Lemma 16 (`paper_enumeration.tex:627–632`): omitted distinguishing and mate-producing hypotheses

- **Compiled source statement**: States that if `(Q, Γ₁)`-switching and `(Q, Γ₂)`-switching are
  switching methods with `Γ₁` and `Γ₂` non-isomorphic, then the number of unlabeled graphs on `n`
  vertices having a cospectral mate through either method is
  `(1 / |Aut_Q(Γ₁)| + 1 / |Aut_Q(Γ₂)|) * |𝒱_Q|^(n - m) * g_{n - m} * (1 - o(1))`.
- **Note**: The lemma omits the hypotheses from Theorem 2 that
  both `(Q, Γ₁)` and `(Q, Γ₂)` are distinguishing and that each produces at least one cospectral
  mate. (As a minor typographic detail, the displayed fraction at line 630 also omits cardinality
  bars around `Aut_Q(Γ₁)` and `Aut_Q(Γ₂)`.)
- **Counterexample (`Papers/arxiv-2503.08627/AppendixAndErrata.lean`)**:
  - `Papers.arxiv_2503_08627.erratum_lem_combine_counterexample` (via
    `Papers.arxiv_2503_08627.qMethodMateCount_qReg3x3_pair_eq_zero`) takes
    `Q = Matrix.qReg3x3 = (1 / 3) (2 J₃ - 3 I₃)` and the non-isomorphic `Q`-switching graphs
    `Γ₁ = (⊥ : SimpleGraph (Fin 3))` and `Γ₂ = (⊤ : SimpleGraph (Fin 3))`. Here `Q` is regular
    orthogonal with no integral columns (`IsQSwitchingMatrix Matrix.qReg3x3`) and
    `⊥, ⊤ ∈ switchingGraphs Matrix.qReg3x3`, yet `𝒱_{qReg3x3} = {0, 1}` so switching never changes
    the graph and `qMethodMateCount Matrix.qReg3x3 {⊥, ⊤} n = 0` for all `n : ℕ`, giving a counterexample to the
    claimed positive asymptotic.
- **Adjusted formulation (`Papers/arxiv-2503.08627/Aggregation.lean`)**:
  - `Papers.arxiv_2503_08627.qMethodMateCount_pair_asymptotic_of_nonIso` restores
    `SimpleGraph.IsDistinguishing` and mate-existence hypotheses for both `Γ₁` and `Γ₂`.
  - `Papers.arxiv_2503_08627.qMethodMateCount_pair_asymptotic` further relaxes non-isomorphism to
    `¬ AreStabQEquivalent Q Γ₁ Γ₂` (capturing the Remark at lines 640–642).

---

### 2. Remark on `AH_6` (`paper_enumeration.tex:929`): base asymptotic exponent and constant

- **Compiled source statement**: Line 929 writes
  `16^{n-6} g_{n-6} = n^6 g_{n-2}(1+o(1))`.
- **Note**: Using Corollary 4 (Oberschelp's formula
  `g_k ~ 2^(k choose 2) / k!`), replacing `g_{n-6}` by `g_{n-2}` introduces
  `(n-2)(n-3)(n-4)(n-5) ~ n^4` in the denominator and `2^(4n - 18) = 2^(-18) * 16^n` in the
  numerator, while `16^(n-6) = 2^(-24) * 16^n`. Hence the power of `n` is `4` (not `6`) and the
  constant factor is `2^(-6) = 1/64`, matching the heuristic observation immediately following in
  the paper that `AH_6` arises from `O(n^4)` choices over `(n-2)`-vertex graphs.
- **Disproof (`Papers/arxiv-2503.08627/AppendixAndErrata.lean`)**:
  - `Papers.arxiv_2503_08627.not_ah6_base_asymptotic_line929` disproves
    `16^(n - 6) * g_{n - 6} ~ n^6 * g_{n - 2}`.
- **Adjusted formulation (`Papers/arxiv-2503.08627/FanoAndAH6.lean`)**:
  - `Papers.arxiv_2503_08627.ah6_base_asymptotic_sharp` proves
    `16^(n - 6) * g_{n - 6} ~ (1 / 64) * n^4 * g_{n - 2}`.
  - `Papers.arxiv_2503_08627.ah6_method_asymptotic_n4` deduces
    `qMethodMateCount qAH6 ah6IrredGraphs n ~ (1 / 96) * n^4 * g_{n - 2}`.

---

### 3. `WQH_8`-switching orbit count and asymptotic coefficient (`paper_enumeration.tex:607, 934, 940`)

- **Compiled source statements**:
  - Table 1 (line 607) and Corollary 22 (line 940) give the `WQH_8`
    asymptotic count as `(20213 / 576) * 72^(n - 8) * g_{n - 8} * (1 + o(1))`.
  - Section 4.2.3 (line 934) states that there are `98` `WQH_8`-switching graphs up to
    `stab_Q`-equivalence.
- **Note**:
  - **3a (Asymptotic coefficient)**: Via the half-complementation bijection
    (`halfCompl`, complementing edges inside `{0..3}` and `{4..7}`),
    `|ℬ_{WQH_8}| = |ℬ_{GM_8}| = 45936` (`card_switchingGraphs_qWQH_four`), while
    `|stab_{WQH_8}| = 2 * (4!)^2 = 1152` (`card_respectingVecsStab_qWQH`). By Orbit–Stabilizer
    aggregation (`qMateCount_qWQH_eq_card_div`), the exact leading coefficient is
    `45936 / 1152 = 319 / 8 = 22968 / 576`, rather than `20213 / 576`.
  - **3b (`stab_{WQH_8}`-orbit count)**: Under `stab_{WQH_8} ≅ S_4 ≀ S_2`, graphs whose `S_8`-orbit
    is single under `GM_8` can split into multiple `S_4 ≀ S_2`-orbits after half-complementation.
    In particular, there are at least `100` distinct `stab_{WQH_8}`-orbits in `ℬ_{WQH_8}` (rather
    than `98`).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2503_08627.not_wqh8_asymptotic_20213_576` (`SmallOrderApplications.lean`)
    disproves the `20213 / 576` asymptotic coefficient.
  - `Papers.arxiv_2503_08627.wqh8_stabQ_orbits_ge_100` and
    `Papers.arxiv_2503_08627.not_wqh8_orbits_eq_98` (`AppendixAndErrata.lean`) exhibit `100`
    regular graphs on `Fin 8` (via `wqh8Masks` and their complements) separated by the
    `S_4 ≀ S_2`-invariant `regHalfStat`, proving `100 ≤ Nat.card (Quotient (stabQSetoid (qWQH 4)))`
    and `Nat.card (Quotient (stabQSetoid (qWQH 4))) ≠ 98`.
- **Adjusted formulation (`Papers/arxiv-2503.08627/SmallOrderApplications.lean`)**:
  - `Papers.arxiv_2503_08627.wqh8_asymptotic_sharp` proves
    `qMateCount (qWQH 4) n ~ (319 / 8) * 72^(n - 8) * g_{n - 8}`.

---

### 4. Appendix `WQH_{2k}` construction (`paper_enumeration.tex:1150–1167`): matrix `B` order and `O` blocks in `A`

- **Compiled source statements**: Line 1150 introduces `ℓ ≥ 2` and `k × ℓ` matrices `V₁, V₂` with
  `1 ≤ t ≤ k - 1` ones per column, then writes "any adjacency matrix `B` of order `k`", and
  lines 1152–1155 write the `6`-block adjacency matrix `A` with `O` blocks at `(1,5)`, `(2,6)`, and
  `(3,4)` (and the same off-diagonal `O` blocks in `A'` at lines 1159–1162).
- **Note**:
  1. The blocks `B` sit on the diagonal of `C_4, C_5, C_6` (each of size `ℓ`), so `B` must have
     order `ℓ` rather than `k`.
  2. With `O` at `(1,5)` (`C_1` to `C_5`) and `V₁` at `(2,5)` (`C_2` to `C_5`), each vertex in `C_5`
     has `0` neighbors in `C_1` and `t` neighbors in `C_2`. Because `1 ≤ t ≤ k - 1`,
     `0 ≢ t [MOD k]`, so the literal matrix `A` violates the `WQH_{2k}`-switching condition on
     `C_1 ∪ C_2`.
- **Counterexamples (`Papers/arxiv-2503.08627/AppendixWQH.lean`)**:
  - `Papers.arxiv_2503_08627.appendixLiteralGraph_not_isWQHSwitchingPair` proves that the
    literal block matrix `A` (`appendixLiteralGraph`) fails `IsWQHSwitchingPair` whenever `2 ≤ k`,
    `2 ≤ ℓ`, `1 ≤ t ≤ k - 1`, and each column of `V₁` has `t` ones.
  - `Papers.arxiv_2503_08627.appendixLiteralGraph_two_two_not_isWQHSwitchingPair` instantiates a
    concrete `k = 2, ℓ = 2, t = 1` witness.
- **Adjusted formulation (`Papers/arxiv-2503.08627/AppendixWQH.lean`)**:
  - Taking `B` of order `ℓ ≥ 2` (with `k ≥ 2`) and replacing the three `O` blocks `(1,5), (2,6),
    (3,4)` in `A` and `A'` by `V₂` (`appendixWQHGraph`, `appendixWQHSwitchedGraph`) restores all
    claimed properties: `appendixWQHGraph_isWQHSwitchingPair`, `appendixWQHGraph_wqhSwitch_eq`,
    `appendixWQHGraph_iso_switched` (block permutation `(321)(654)`), and
    `appendixWQHGraph_no_fixing_iso` (no isomorphism fixes `C_1 ∪ C_2` setwise).

## Source & Attribution

- **Title**: *Counting cospectral graphs obtained via switching*
- **Author(s)**: Aida Abiad, Nils van de Berg, Robin Simoens
- **Copyright**: Copyright © 2026 Aida Abiad, Nils van de Berg, Robin Simoens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.08627 (`arXiv:2503.08627v2`); DOI: https://doi.org/10.1016/j.disc.2025.114775; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Compiled TeX source**: `paper_enumeration.tex` (1170 lines, `arXiv:2503.08627`). Note
  that `paper_enumeration.tex` shares one `[theorem]` counter across `theorem`, `corollary`, and
  `lemma` (`1`–`24`), while `definition` has its own counter (`1`–`8`).
- **Axioms**: Every definition, theorem, lemma, corollary, and counterexample is proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Section 5 computer enumeration tables**: Section 5 (lines 1031–1116, Tables 2–5)
  reports empirical SageMath cluster enumerations for graphs up to 10
  vertices (~1,000 CPU hours for `GM_4` at `n = 10`) and contains no mathematical theorem statements;
  those computational tables are not formalized.
- **Compiled-source discrepancies (`## Formalization Notes`)**: Four statement discrepancies in
  `paper_enumeration.tex` are formally disproved and amended under standard Lean axioms
  (details in `## Formalization Notes`):
  1. Lemma 16 (line 627–632): omits distinguishing and mate-producing
     hypotheses (`erratum_lem_combine_counterexample`, repaired in
     `qMethodMateCount_pair_asymptotic[_of_nonIso]`).
  2. Line 929 (`AH_6` remark): writes `16^{n-6} g_{n-6} = n^6 g_{n-2}(1+o(1))` instead of
     `(1/64) n^4 g_{n-2}(1+o(1))` (`not_ah6_base_asymptotic_line929`, repaired in
     `ah6_base_asymptotic_sharp` and `ah6_method_asymptotic_n4`).
  3. Line 607 / 934 / Corollary 22 (line 940) (`WQH_8`): reports `98` `stab_{WQH_8}`-orbits and
     asymptotic coefficient `20213 / 576`; at least `100` `stab_{WQH_8}`-orbits exist
     (`wqh8_stabQ_orbits_ge_100`, `not_wqh8_orbits_eq_98`) and the sharp asymptotic coefficient is
     `45936 / 1152 = 319 / 8` (`wqh8_asymptotic_sharp`, refuting `20213 / 576` in
     `not_wqh8_asymptotic_20213_576`).
  4. Appendix (`paper_enumeration.tex:1150–1167`): assigns order `k` instead of `ℓ` to `B` and
     places `O` blocks at `(1,5), (2,6), (3,4)`, violating `WQH_{2k}`-switching
     (`appendixLiteralGraph_not_isWQHSwitchingPair`, repaired in `appendixWQHGraph`).

## Module Map

### Shared Library Foundations (`PaperLib/`)

- `PaperLib/Combinatorics/SpectralGraph/OrthogonalSwitching.lean`: Real cospectrality
  (`SimpleGraph.AreRCospectral`), regular orthogonal matrices (`Matrix.IsRegularOrthogonal`),
  absence of integral columns (`Matrix.HasNoIntegralCols`), permutation equivalence
  (`Matrix.AreMatrixEquivalent`), respecting vectors (`Matrix.respectingVecs`), switching graphs
  (`Matrix.IsSwitchingGraph`), host `Q`-switching (`SimpleGraph.HasQSwitchingTuple`,
  `SimpleGraph.qSwitch`), `SimpleGraph.autQ`, `SimpleGraph.IsDistinguishing`,
  `SimpleGraph.IsSwitchingDistinguishing`, and sharpness witnesses (`Matrix.qGM4`,
  `Matrix.qReg3x3`, `SimpleGraph.gm4MateGraph`).
- Reused existing library modules:
  `PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics` (Oberschelp's formula and Erdős–Rényi
  rigidity), `PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic` (`SimpleGraph.IsAsymmetric`),
  `PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral`.

### Paper Modules (`Papers.arxiv_2503_08627`)

- `Papers/arxiv-2503.08627.lean`: Root export module importing all 15 paper leaves.
- `Papers/arxiv-2503.08627/Defs.lean`: Mate predicates, unlabeled counting functions, Erdős–Rényi /
  Oberschelp theorems, `IsQSwitchingMatrix`, `switchingGraphs`, `IsQGammaSwitchingMethod`,
  reducibility/irreducibility, Lemma 9 (`isSwitchingDistinguishing_of_produces_mate`), and
  `calT`, `calS`, `IsExceptional`, `HasUniqueSwitching`, `calSPrime`.
- `Papers/arxiv-2503.08627/SwitchingOverview.lean`: `qGM`, `qWQH`, equivalence for `k ≤ 2` and
  inequivalence for `3 ≤ k`, Householder characterization, Theorem 5 (`gmSwitch`), Theorem 6
  (`wqhSwitch`).
- `Papers/arxiv-2503.08627/SporadicSwitchings.lean`: `qAH6`, Theorem 7 (`ah6Switch`), `qFano`,
  Fano plane lines/ovals, Theorem 8 (`fanoSwitch`).
- `Papers/arxiv-2503.08627/AsymptoticCount.lean`: Lemma 10 (`card_calT`, `isEquivalent_card_calS`),
  Lemma 11 (`qGammaMateCount_upperBound`, plus `qGammaMateCount_upperBound_without_distinguishing`),
  and Lemma 12 (`eq_of_hasQGammaSwitchingTuple_eq_outside`).
- `Papers/arxiv-2503.08627/AsymptoticLowerBound.lean`: Lemma 13 (`isEquivalent_card_calSPrime`),
  Lemma 14 (`card_isoClass_calSPrime_le`), Lemma 15 (`qGammaMateCount_lowerBound`), and Theorem 2
  (`qGammaMateCount_asymptotic`).
- `Papers/arxiv-2503.08627/Aggregation.lean`: `AreStabQEquivalent`, overlap decay
  (`isLittleO_qGammaOverlapCount`), amended Lemma 16 (`qMethodMateCount_pair_asymptotic_of_nonIso`,
  `qMethodMateCount_pair_asymptotic`), finite-list aggregation, and Orbit–Stabilizer aggregation
  (`qMethodMateCount_asymptotic_of_stabQ_invariant`, `qMateCount_asymptotic`).
- `Papers/arxiv-2503.08627/InfiniteFamily.lean`: `qInfFam` (`Q(a, b, c)`), regular orthogonality,
  `Q(2, b, 1) ~ Q(2, b, -1)`, Lemma 17 (`mem_respectingVecs_qInfFam_iff`), and Lemma 18
  (`card_respectingVecs_qInfFam`).
- `Papers/arxiv-2503.08627/InfiniteFamilyDistinguishing.lean`: Lemma 19 (`distinguishing_qInfFam`).
- `Papers/arxiv-2503.08627/FamilyBridge.lean`: Identification of `qGM` / `qWQH` with `qInfFam`,
  stabilizer cardinalities `(2k)!` and `2(k!)^2`, `halfCompl` bijection, and regular-graph
  symmetry / degree-`0` and degree-`1` counts.
- `Papers/arxiv-2503.08627/RegularGraphCounts.lean`: Exact counts of `2`-regular graphs on `4, 5, 6, 8`
  vertices (`3, 12, 70, 3507`).
- `Papers/arxiv-2503.08627/RegularGraph3Counts.lean`: Exact count of `3`-regular graphs on `8`
  vertices (`19355`) and exact switching-graph cardinalities `8`, `172`, `45936` for `GM_4`/`WQH_4`,
  `GM_6`/`WQH_6`, and `GM_8`/`WQH_8`.
- `Papers/arxiv-2503.08627/FanoAndAH6.lean`: `AH_6` asymptotic (`(2/3) 16^(n-6) g_{n-6}` and sharp
  `(1/96) n^4 g_{n-2}`), `card_respectingVecs_qFano`, Lemma 23 (`isDistinguishing_qFano`,
  `isSwitchingDistinguishing_qFano`), and Corollary 24 (`fano_method_asymptotic`).
- `Papers/arxiv-2503.08627/SmallOrderApplications.lean`: `AreMatrixEquivalent` invariance of
  `qMateCount`, Corollary 20 (`GM_4`), Theorem 1 (`gm4_lowerBound_n3`,
  `cospectralMateCount_lowerBound_n3`), Corollary 21 (`WQH_6`, `GM_6`), Corollary 22 (`GM_8` and
  repaired `WQH_8`), Table 1 rows, and Formalization note 3a disproof (`not_wqh8_asymptotic_20213_576`).
- `Papers/arxiv-2503.08627/AppendixWQH.lean`: Literal Appendix `O`-block disproof (Note 4) and
  repaired `WQH_{2k}` construction (`appendixWQHGraph`, `appendixWQHGraph_iso_switched`,
  `appendixWQHGraph_no_fixing_iso`).
- `Papers/arxiv-2503.08627/AppendixAndErrata.lean`: Counterexamples/disproofs for Note 1
  (`erratum_lem_combine_counterexample`), Note 2 (`not_ah6_base_asymptotic_line929`), and
  Formalization note 3b (`wqh8_stabQ_orbits_ge_100`, `not_wqh8_orbits_eq_98`).

## Source Correspondence

| Compiled Source Item (`paper_enumeration.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Theorem 1 (L111–115) | `gm4_lowerBound_n3`, `cospectralMateCount_lowerBound_n3` |
| Theorem 2 (L119–125, L434–440) | `qGammaMateCount_asymptotic` |
| Theorem 3 (L156–158) | `almostAll_asymmetric_labeled`, `almostAll_asymmetric_unlabeled` |
| Corollary 4 (L160–162) | `nonisomorphic_graphs_asymptotic` |
| Theorem 5 (Godsil–McKay switching, L177–184) | `IsGMSwitchingSet`, `gmSwitch`, `gmSwitch_eq_qSwitch`, `areRCospectral_gmSwitch`, `areCospectral_gmSwitch` |
| Theorem 6 (Wang–Qiu–Hu switching, L188–195) | `IsWQHSwitchingPair`, `wqhSwitch`, `wqhSwitch_eq_qSwitch`, `areRCospectral_wqhSwitch`, `areCospectral_wqhSwitch` |
| Equivalence `WQH_{2k} ~ GM_{2k}` (`k ≤ 2` vs `k ≥ 3`, L203) | `areMatrixEquivalent_qWQH_qGM`, `not_areMatrixEquivalent_qWQH_qGM` |
| Theorem 7 (L206–255) | `qAH6`, `IsAH6SwitchingTriple`, `ah6Switch`, `ah6Switch_eq_qSwitch`, `areRCospectral_ah6Switch` |
| Theorem 8 (L259–359) | `qFano`, `IsFanoSwitchingSet`, `fanoSwitch`, `fanoSwitch_eq_qSwitch`, `areRCospectral_fanoSwitch` |
| Definition 1 (L369–371) | `IsQSwitchingMatrix` |
| Definition 2 (`ℬ_Q`, `𝒱_Q`, L383–385) | `switchingGraphs`, `Matrix.respectingVecs` |
| Definition 3 (L388–390) | `IsQGammaSwitchingMethod`, `SimpleGraph.HasQGammaSwitchingTuple` |
| Definition 4 (L393–397) | `IsDecomposableMatrix`, `IsIndecomposableMatrix`, `IsReducibleSwitching`, `IsIrreducibleSwitching` |
| Definition 5 (`Aut_Q(Γ)`, L401–403) | `SimpleGraph.autQ` |
| Definition 6 (L409–412) | `SimpleGraph.IsDistinguishing`, `SimpleGraph.IsSwitchingDistinguishing` |
| Lemma 9 (unlabelled mate → switching-distinguishing, L416–422) | `isSwitchingDistinguishing_of_produces_mate` |
| Definition 7 (`𝒮_n(Q, Γ)`, `𝒯_n(Q, Γ)`, L452, L463–465) | `calT`, `calS` |
| Lemma 10 (L469–480) | `card_calT`, `isEquivalent_card_calS` |
| Definition 8 (L489–491) | `IsExceptional`, `HasUniqueSwitching`, `calSPrime` |
| Lemma 11 (L501–518) & Remark (L520) | `qGammaMateCount_upperBound`, `qGammaMateCount_upperBound_without_distinguishing` |
| Lemma 12 (L526–532) | `eq_of_hasQGammaSwitchingTuple_eq_outside` |
| Lemma 13 (L536–544) | `isEquivalent_card_calSPrime` |
| Lemma 14 (L548–556) | `card_isoClass_calSPrime_le` |
| Lemma 15 (L561–577) | `qGammaMateCount_lowerBound` |
| Table 1 (L597–614) | `gm4_asymptotic`, `wqh6_asymptotic`, `gm6_asymptotic`, `ah6_method_asymptotic`, `fano_method_asymptotic`, `wqh8_asymptotic_sharp` (repaired), `not_wqh8_asymptotic_20213_576`, `gm8_asymptotic` |
| Lemma 16 (L627–632) & Remarks (L640–645) | `erratum_lem_combine_counterexample`, `qMethodMateCount_pair_asymptotic_of_nonIso`, `qMethodMateCount_pair_asymptotic`, `qMethodMateCount_asymptotic_of_pairwise_not_stabQEquiv` |
| Infinite family `Q(a, b, c)` (L665–677) | `qInfFam`, `qInfFam_isRegularOrthogonal`, `qInfFam_two_areMatrixEquivalent`, `areMatrixEquivalent_qGM_qInfFam`, `areMatrixEquivalent_qWQH_qInfFam` |
| Lemma 17 (L680–685) | `mem_respectingVecs_qInfFam_iff` |
| Lemma 18 (L687–702) | `card_respectingVecs_qInfFam` |
| Lemma 19 (L704–719) | `isDistinguishing_qInfFam`, `isSwitchingDistinguishing_qInfFam`, `distinguishing_qInfFam` |
| Corollary 20 (`GM_4`-switching, L730–735) | `gm4_asymptotic_n3`, `wqh4_asymptotic_n3`, `qGM4_asymptotic_n3` |
| Corollary 21 (`WQH_6`, `GM_6`, `AH_6`, L829–836) & Remark (L929) | `wqh6_asymptotic`, `gm6_asymptotic`, `ah6_method_asymptotic`, `not_ah6_base_asymptotic_line929`, `ah6_base_asymptotic_sharp`, `ah6_method_asymptotic_n4` |
| Section 4.2.3 (`WQH_8` orbits, L934) & Corollary 22 (`WQH_8`, `GM_8`, L937–943) | `wqh8_stabQ_orbits_ge_100`, `not_wqh8_orbits_eq_98`, `wqh8_asymptotic_sharp`, `not_wqh8_asymptotic_20213_576`, `gm8_asymptotic` |
| Lemma 23 (L1001–1016) | `isDistinguishing_qFano`, `isSwitchingDistinguishing_qFano` |
| Corollary 24 (Fano switching, L1020–1026) | `fano_method_asymptotic` |
| Appendix (WQH non-fixing isomorphism, L1146–1167) | `appendixLiteralGraph_not_isWQHSwitchingPair`, `appendixLiteralGraph_two_two_not_isWQHSwitchingPair`, `appendixWQHGraph_isWQHSwitchingPair`, `appendixWQHGraph_wqhSwitch_eq`, `appendixWQHGraph_iso_switched`, `appendixWQHGraph_no_fixing_iso` |

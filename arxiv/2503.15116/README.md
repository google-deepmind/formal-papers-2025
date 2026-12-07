# Maximum Size $t$-Intersecting Families and Anticodes (`arXiv:2503.15116`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Maximum Size $t$-Intersecting Families and Anticodes* by Xuan Wang, Tuvi
Etzion, Denis S. Krotov, and Minjia Shi, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Formalization Notes

Source paper: Xuan Wang, Tuvi Etzion, Denis S. Krotov, and Minjia Shi, *Maximum Size
$t$-Intersecting Families and Anticodes*, `arXiv:2503.15116`, DOI `10.37236/14074`
(`main.tex`).

All items below concern statements or intermediate proof claims in `main.tex`
(`arXiv:2503.15116`) under the paper's standing assumptions ($q > 2$, $0 \le t < k \le n$), each
accompanied by a compiling counterexample on `Fin n → ZMod q` and a proved adjusted formulation in
`namespace Papers.arxiv_2503_15116`.

1. **Alphabet threshold $q \ge t + 2$ and length bound $n \ge t + 2$ in Theorem 3 (`\label{thm:FFintersect}`, `main.tex`, lines 324–330)**
   - *Source statement*: For a maximum-size $(t, k)_q$-intersecting family $\mathcal{F}$ of length
     $n$ with $k = n$ and $t \ge 15$, $|\mathcal{F}| = (q - 1)^{n - t}$ if and only if
     $q \ge t + 1$.
   - *Discrepancy*: Words of full weight $k = n$ over $\mathbb{Z}_q$ have no zero coordinates and
     therefore range over the $(q - 1)$-letter nonzero alphabet $\mathbb{Z}_q \setminus \{0\}$. In
     the cited theorem of Frankl and Füredi (*SIAM J. Algebraic Discrete Methods* 1 (1980),
     376–381), the alphabet size of nowhere-zero sequences is $q - 1$, so the threshold
     $(q - 1) \ge t + 1$ translates to $q \ge t + 2$ over $\mathbb{Z}_q$. In addition, when
     $n = t + 1$ (or $n = t$), every maximum-size $(t, n)_q$-intersecting family has cardinality
     $(q - 1)^{n - t}$ even when $q < t + 2$, so the $\Rightarrow$ implication also requires
     $n \ge t + 2$.
   - *Counterexamples and repair*: `not_thm_FFintersect_at_q_eq_t_add_one` disproves the
     $\Leftarrow$ direction at $(t, q, n) = (15, 16, 17)$ (where $q = t + 1 > 2$, yet the maximum
     size strictly exceeds $15^2$), and `not_thm_FFintersect_only_if_n_eq_t_add_one` disproves the
     $\Rightarrow$ direction at $(t, q, n) = (15, 3, 16)$ (where $q = 3 > 2$ and maximum size
     equals $(3 - 1)^{16 - 15} = 2$, yet $q < t + 1$). `thm_FFintersect_repaired` proves that for
     $2 \le t$, $3 \le q$, and $t + 2 \le n$, a maximum-size $(t, n)_q$-intersecting family has
     cardinality $(q - 1)^{n - t}$ if and only if $t + 2 \le q$.

2. **Alphabet threshold $q \ge t + 2$ in Theorem 4 (`\label{thm:bestFrankl}`, `main.tex`, lines 332–338)**
   - *Source statement*: For a maximum-size $(t, k)_q$-intersecting family $\mathcal{F}$ of length
     $n$ with $k = n$ and $q \ge t + 1$, $|\mathcal{F}| = (q - 1)^{n - t}$.
   - *Discrepancy*: For the same reason as in item 1, nowhere-zero words of length $n$ over
     $\mathbb{Z}_q$ have $q - 1$ available nonzero symbols per coordinate, so the Frankl–Tokushige
     (*Combinatorica* 19 (1999), 55–63) and Ahlswede–Khachatrian (*Adv. Appl. Math.* 20 (1998),
     429–449) bound requires $q - 1 \ge t + 1$, i.e., $q \ge t + 2$ (unless $t \le 1$ or
     $n \le t + 1$). Note that Theorems 5 and 6
     for $k < n$ remain valid for all $q \ge 2$ (and in particular for $q = t + 1$), proved in
     `IntersectingFamily.lean` via symbol compression and Wilson's theorem.
   - *Counterexample and repair*: `not_thm_bestFrankl_at_q_eq_t_add_one` exhibits a $(2, 4)_3$
     full-weight intersecting family on `Fin 4 → ZMod 3` ($t = 2, q = 3 > 2, n = 4$, satisfying
     $q \ge t + 1$) of size strictly greater than $(3 - 1)^{4 - 2} = 4$. `thm_bestFrankl_repaired`
     proves $|\mathcal{F}| = (q - 1)^{n - t}$ whenever $t \le n$, $2 \le q$, and
     $t \le 1 \lor q \le 2 \lor n \le t + 1 \lor t + 2 \le q$.

3. **Heavy-fiber case in the proof of Theorem 7 (`\label{thm:asymA}`, `main.tex`, lines 527–542)**
   - *Source claim*: In Case 1 ($\mathcal{C}_2 = \varnothing$) of the proof of Theorem 7, lines
     527–542 claim that for every support $\mathbf{u} \in \mathcal{C}$, choosing a support
     $\mathbf{v} \in \mathcal{C}$ with $|\mathbf{u} \cap \mathbf{v}| = t + 1$ forces at most $q - 1$
     distinct assignments to $\mathbf{u} \cap \mathbf{v}$ among codewords of $\mathcal{B}$ supported
     on $\mathbf{u}$, and hence $|\mathcal{B}_{\mathbf{u}}| \le (q - 1)^{k - t}$.
   - *Discrepancy*: Cross-distance $\le 1$ on $\mathbf{u} \cap \mathbf{v}$ bounds the number of
     projected patterns on $\mathbf{u}$ by $q - 1$ whenever $\mathcal{B}_{\mathbf{v}}$ projects to
     at least two distinct patterns on $\mathbf{u} \cap \mathbf{v}$. However, when $t \ge 1$ and
     $\mathcal{B}_{\mathbf{v}}$ projects to a single pattern $c$ on $\mathbf{u} \cap \mathbf{v}$,
     the Hamming ball of radius $1$ around $c$ in $(\mathbb{Z}_q \setminus \{0\})^{t + 1}$ has size
     $1 + (t + 1)(q - 2) > q - 1$. Theorem 7 itself and the explicit threshold on line 579 remain
     true without change.
   - *Counterexample and repair*: `not_forall_fiber_le_of_cwAnticode_odd` constructs a $7$-word
     $(5, 3, 3)_3$ constant-weight anticode on `Fin 5 → ZMod 3` ($q = 3, t = 1, k = 3, n = 5$) with
     $\mathcal{C}_2 = \varnothing$ whose fiber over $\{0, 1, 2\}$ has size $6 > 4 = (q - 1)^{k - t}$.
     `card_lt_anticodeA_of_exists_fiber_gt` repairs Case 1 globally by showing that if any fiber
     exceeds $(q - 1)^{k - t}$, then every neighbor support $\mathbf{w} \in \mathcal{C}$ with
     $|\mathbf{u}_0 \cap \mathbf{w}| = t + 1$ has $|\mathcal{B}_{\mathbf{w}}| \le (q - 1)^{k - t - 1}$,
     yielding $|\mathcal{B}| < |\mathcal{A}_q(t, k, n)|$ above the unchanged line 579 threshold.

4. **Parameter symbol $\epsilon$ vs. $t$ in Section 4 (`\label{sec:conclusion}`, `main.tex`, line 867)**
   - *Source statement*: After identifying the first constant-weight anticode of Shi, Xia, and
     Krotov (*J. Combin. Theory Ser. A* 200 (2023), 105700) as $\mathcal{A}_q(0, \epsilon, k, n)$
     (so $t = 0$), line 867 writes that it is an $(n, 2k - t, k)$ anticode with
     $\binom{n - t}{k - t}(q - 1)^k$ codewords.
   - *Discrepancy*: Specializing Lemmas 4 and 5
     at $t = 0$ gives diameter $2k - \epsilon$ and cardinality
     $\binom{n - \epsilon}{k - \epsilon}(q - 1)^k$; line 867 writes $t$ in place of $\epsilon$.
   - *Counterexample and repair*: `not_sxk23_first_anticode_line867_typo` certifies at
     $(q, t, \epsilon, k, n) = (3, 0, 1, 2, 4)$ on `Fin 4 → ZMod 3` that
     `hierarchyAnticode 3 0 1 2 4` has exact Hamming diameter $3 \ne 4 = 2k - t$ and cardinality
     $12 \ne 24 = \binom{n - t}{k - t}(q - 1)^k$, while `sxk23_first_anticode_props` proves exact
     diameter $2k - \epsilon$ and cardinality $\binom{n - \epsilon}{k - \epsilon}(q - 1)^k$.

## Source & Attribution

- **Title**: *Maximum Size $t$-Intersecting Families and Anticodes*
- **Author(s)**: Xuan Wang, Tuvi Etzion, Denis S. Krotov, Minjia Shi
- **Copyright**: Copyright © 2026 Xuan Wang, Tuvi Etzion, Denis S. Krotov, Minjia Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.15116 (`arXiv:2503.15116v1`); DOI: https://doi.org/10.37236/14074; *The Electronic Journal of Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, corollary, explicit threshold bound, uniqueness proof (including
the $q = 3$ extension for odd-diameter anticodes), hierarchy sequence comparison, and literature
comparison in `main.tex` is formalized inside
`namespace Papers.arxiv_2503_15116` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Fin n → ZMod q`, `hammingDist`, `hammingNorm`, `Set.hammingMinDist`, `TauCeti.weightShell`,
`TauCeti.IsAnticode`, `TauCeti.maxAnticodeCard`, `TauCeti.hammingIsometry`,
`InformationTheory.IsWordTIntersecting`, `Finset.trivialIntersectingStar`, and `Johnson.Space`).
All declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero megatheorem axioms and zero open-conjecture hypotheses. Minor source discrepancies and
their verified repairs are documented in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2503_15116/`)

| Module | Contents (`main.tex`) |
|:--- |:--- |
| `Papers/arxiv_2503_15116.lean` | Umbrella export re-exporting all paper modules |
| `Papers/arxiv_2503_15116/Defs.lean` | `IsCWCode`, `IsCWAnticode`, `IsMaxSizeCWAnticode`, `IsDiameterPerfectCWCode`, `IsKTQIntersecting`, `HasHammingDiameter`, and zero-preserving monomial equivalence `AreCodesEquiv` |
| `Papers/arxiv_2503_15116/Families.lean` | Canonical constructions $\mathcal{F}_q(t, k, n)$ (`wordTStar`), $\mathcal{A}_q(t, \epsilon, k, n)$ (`hierarchyAnticode`), $\mathcal{A}_q(t, k, n)$ (`anticodeA`), and $\mathcal{A}'_q(t, k, n)$ (`anticodeA'`), exact cardinalities, and fixed-core equivalences |
| `Papers/arxiv_2503_15116/Introduction.lean` | Section 1: Wilson's exact $t$-intersecting EKR theorem (`wilson_ekr_bound_and_uniqueness`), Delsarte–Etzion code–anticode bound (`delsarte_etzion_cw_code_anticode_bound`, `delsarte_etzion_isCWCode_bound_and_equality`), full-weight $(t, n)_q$ dichotomy and bound (`thm_FFintersect_repaired`, `thm_bestFrankl_repaired`), and unrestricted $(n - t)$-anticode size (`max_anticode_unrestricted_sub`) |
| `Papers/arxiv_2503_15116/IntersectingFamily.lean` | Section 2 (Part 1): Lemma 1 (`wordTStar_props`), Theorem 5 (`wordTStar_maximum_size`), Theorem 6 (`wordTStar_unique_maximum`, `areCodesEquiv_of_isWordTIntersecting_maximum`), and anticode diameter/separation properties |
| `Papers/arxiv_2503_15116/AsymptoticAnticodes.lean` | Section 2 (Part 2): Lemma 2 (`anticodeA_props`), Theorem 7 and explicit bound (`anticodeA_maximum_size_of_gt`, `anticodeA_eventually_maximum_size`), Lemma 3 (`anticodeA'_props`), and Theorem 8 and explicit bound (`anticodeA'_maximum_size_of_gt`, `anticodeA'_eventually_maximum_size`) |
| `Papers/arxiv_2503_15116/AnticodeUniqueness.lean` | Section 2 (Part 3): Theorem 9 (`anticodeA'_unique_maximum_of_gt`, `anticodeA'_eventually_unique_maximum`) and Theorem 10 together with the $q = 3$ extension (`anticodeA_unique_maximum_of_gt`, `anticodeA_unique_maximum_of_gt_three`, `anticodeA_eventually_unique_maximum`) |
| `Papers/arxiv_2503_15116/Hierarchy.lean` | Section 3: Lemma 4 (`hierarchyAnticode_hasHammingDiameter`), Lemma 5 (`hierarchyAnticode_card`), Lemma 6 (`hierarchyAnticode_step_gt_iff`), and pairwise asymptotic incomparability along even/odd hierarchy sequences (`even_hierarchyAnticode_sequence_incomparable`, `odd_hierarchyAnticode_sequence_incomparable`) |
| `Papers/arxiv_2503_15116/LiteratureAnticodes.lean` | Section 4: Equivalence and exact parameter characterizations for the constant-weight anticodes of Etzion (2022) and Shi–Xia–Krotov (2023) (`etzion22_anticode_equiv`, `sxk23_first_anticode_props`, `sxk23_second_anticode_props`) |

### Shared `PaperLib/` Prerequisite Leaves Added

- `PaperLib/Combinatorics/SetFamily/WilsonRigidity.lean`: injectivity of upward inclusion
  operators `Johnson.inclOpAdj` and general-$t$ Wilson star rigidity strictly above
  $(t + 1)(k - t + 1) < n$.
- `PaperLib/Combinatorics/SetFamily/WeightedIntersection.lean`: the Frankl–Tokushige $p$-biased
  $t$-intersection theorem (`BooleanFunction.pBiasedMeasure`) and integer coding-theory bounds.
- `PaperLib/InformationTheory/Coding/WordIntersection.lean`: nonzero agreement counts
  (`InformationTheory.nonzeroAgreeCount`), word $t$-intersection
  (`InformationTheory.IsWordTIntersecting`), slice enumerations, and generalized symbol compression
  (`InformationTheory.valueCompress`).
- `PaperLib/InformationTheory/Coding/FullWeightIntersection.lean`: full-weight ($k = n$)
  Frankl–Füredi / Frankl–Tokushige / Ahlswede–Khachatrian word $t$-intersection dichotomy.
- `PaperLib/InformationTheory/Coding/ConstantWeightAnticode.lean`: monomial transitivity on
  weight shells, the Delsarte–Etzion constant-weight code–anticode bound, and the
  Ahlswede–Khachatrian diameter-$(n - t)$ anticode bound.

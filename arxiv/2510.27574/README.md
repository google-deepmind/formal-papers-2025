# Formalization of `arXiv:2510.27574`: *Lucky Cars in Fubini Rankings and Unit Fubini Rankings*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lucky Cars in Fubini Rankings and Unit Fubini Rankings* (`arXiv:2510.27574`,
submitted `2025-10-31`) in namespace `Papers.arxiv_2510_27574`, built on canonical shared carriers
from `Mathlib` and `PaperLib`.

## Source & Attribution

- **Title**: *Lucky Cars in Fubini Rankings and Unit Fubini Rankings*
- **Author(s)**: Camilo Barreto, Melissa Beerbower, Jennifer Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley, Julio C. Vásquez
- **Copyright**: Copyright © 2025 Camilo Barreto, Melissa Beerbower, Jennifer Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley, Julio C. Vásquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27574 (`arXiv:2510.27574v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Compiled TeX coverage**: All 37 core compiled definitions, theorems, lemmas, propositions, and
  corollaries (as well as core numerical examples) from `main.tex`
  are formalized in `Papers/arxiv_2510_27574/`. Section 4 (`\label{sec:future}`, *Future Directions*)
  collects prior literature definitions and open research directions without new claims.
- **Indexing (`0`-based vs. `1`-based)**: Tuples `α ∈ [n]^n` and indices `I ⊆ [n]` are represented as
  `0`-indexed maps `Fin n → Fin n` and subsets `Finset (Fin n)`, so `1`-based ranks `1..n` and car
  indices `1..n` correspond to `0..n-1`.
- **Explicit boundary and totalization guards**: Truncated `ℕ` subtraction, square roots, denominators,
  and analytic convergence domains are guarded by explicit hypotheses matching the paper's intended
  mathematical scope (`1 ≤ n`, `1 ≤ k` in `\label{teor: weakly increasing Fubini}`,
  and `\label{cor:expected number of lucky cars in a weakly increasing Fubini ranking}`; `1 + q ≠ 0`
  in `\label{egfluckypw}`; `k ≤ n` in `\label{thm:unit fubini with k lucky}`, and
  `n ≤ 2k + 1` in the `ℕ`-valued recurrence `\label{recSec3}` alongside the unguarded `ℤ` recurrence
  `ufrLuckyCount_rec_int`; `0 < 1 + 4x` in `\label{prop:general polys}`; `0 < q * (q + 2)` in
  `\label{cor:lucky poly for unit fubini ranking}`; `0 < q * (q + 4)` in `\label{lucpolsec3}`;
  `0 < q ^ 2 + 4 * q` in `\label{EGFWUFR}`; and explicit radius conditions for convergent EGFs).
- **Statement discrepancies and repairs**: Three minor compiled-text discrepancies
  (`main.tex:745, 750–752`; `main.tex:997`; `main.tex:1165–1167`) are documented under
  `## Formalization Notes` below, disproved in their literal compiled wording under standard Lean
  axioms in [`ErrataWitnesses.lean`](Papers/arxiv_2510_27574/ErrataWitnesses.lean), and formalized in sharp repaired form
  across all downstream results.

## Formalization Notes

Three compiled-text statements in `main.tex` (`arXiv:2510.27574`,
submitted `2025-10-31`) differ slightly from the mathematically intended statements needed for the
proofs and downstream results. Each literal discrepancy is refuted under standard Lean axioms in
[`ErrataWitnesses.lean`](Papers/arxiv_2510_27574/ErrataWitnesses.lean) and repaired cleanly in the main development:

1. **Ordered vs. unordered restricted set partitions in `S_{≤ 2}(n, k)` (`main.tex:745, 750–752`)**:
   - *Compiled text*: Lines 741–745 define a *restricted ordered set partition* of `[n]` into `k`
     blocks (a sequence `(B_1, ..., B_k)` of disjoint nonempty subsets covering `[n]` with `|B_i| ≤ 2`)
     and write: *"Let $S_{\leq 2}(n,k)$ denote the number of restricted ordered set partitions of $[n]$
     into $k$ blocks."* Corollary `\label{coro: k lucky unit fub}` (`main.tex:750–752`) then states
     $f_{\mathrm{UFR}}(n,k) = k!\, S_{\leq 2}(n,k)$.
   - *Finding*: Under the literal ordered definition (`restrictedOrderedSetPartitions n k`), the
     bijection from `\label{BijFR}` maps `f_UFR(n, k)` directly to
     `(restrictedOrderedSetPartitions n k).card` without an additional `k!` factor
     (`Papers.arxiv_2510_27574.ufrLuckyCount_eq_card_restrictedOrderedSetPartitions`). For example,
     at `(n, k) = (2, 2)` and `(n, k) = (4, 2)`:
     - `ufrLuckyCount 2 2 = 2`, whereas `2! * (restrictedOrderedSetPartitions 2 2).card = 4`;
     - `ufrLuckyCount 4 2 = 6`, whereas `2! * (restrictedOrderedSetPartitions 4 2).card = 12`.
   - *Disproof & repair*: Literal disproof and witnesses are proved in
     `Papers.arxiv_2510_27574.not_ufrLuckyCount_eq_factorial_mul_restrictedOrderedSetPartitions`
     and `Papers.arxiv_2510_27574.erratum_coro_k_lucky_unit_fub_witness`
     ([`ErrataWitnesses.lean`](Papers/arxiv_2510_27574/ErrataWitnesses.lean)). Defining `stirlingSecondLeTwo n k` via
     **unordered** restricted set partitions (`restrictedSetPartitions n k`, matching the cited
     literature and the EGF in `\label{EGFUFR}` at `main.tex:908–909`), we prove
     `Papers.arxiv_2510_27574.card_restrictedOrderedSetPartitions_eq_factorial_mul_stirlingSecondLeTwo`,
     `Papers.arxiv_2510_27574.ufrLuckyCount_eq_factorial_mul_stirlingSecondLeTwo`, and the unordered
     witness `Papers.arxiv_2510_27574.stirlingSecondLeTwo_four_two_witness`
     (`stirlingSecondLeTwo 4 2 = 3`, `ufrLuckyCount 4 2 = 2! * 3`).

2. **Base case `L_{UFR_0^↑}(q) = 1` (`main.tex:997`)**:
   - *Compiled text*: Theorem `\label{lucpolsec3}` (`main.tex:991–998`) appends *"where
     $L_{\mathrm{UFR}_0^\uparrow}(q)=0$."*
   - *Finding*: For `n = 0`, `weaklyIncUnitFubiniRankings 0` is the singleton `{Fin.elim0}`
     consisting of the empty ranking of length `0`, which has `0` lucky cars, so
     $L_{\mathrm{UFR}_0^\uparrow}(q) = q^0 = 1 \neq 0$ (as also used later in the paper at
     `main.tex:1087`, where $S_0(q) = 1$, and matching $L_{\mathrm{FR}_0}(q) =
     L_{\mathrm{FR}_0^\uparrow}(q) = L_{\mathrm{UFR}_0}(q) = 1$).
   - *Disproof & repair*: Literal disproofs and singleton characterization are proved in
     `Papers.arxiv_2510_27574.not_luckyPoly_weaklyIncUnitFubiniRankings_zero_eq_zero`,
     `Papers.arxiv_2510_27574.eval_luckyPoly_weaklyIncUnitFubiniRankings_zero_ne_zero`, and
     `Papers.arxiv_2510_27574.weaklyIncUnitFubiniRankings_zero_eq_singleton`
     ([`ErrataWitnesses.lean`](Papers/arxiv_2510_27574/ErrataWitnesses.lean)). The repaired identity
     `Papers.arxiv_2510_27574.luckyPoly_weaklyIncUnitFubiniRankings_zero`
     (`luckyPoly R (weaklyIncUnitFubiniRankings 0) = 1`) in [`UnitFubiniInc.lean`](Papers/arxiv_2510_27574/UnitFubiniInc.lean)
     matches `Papers.arxiv_2510_27574.eval_luckyPoly_weaklyIncUnitFubiniRankings` at `n = 0`.

3. **Right-endpoint bound in lucky sets of `UFR_n^↑` (`main.tex:1165–1167, 1176–1177`)**:
   - *Compiled text*: Theorem `\label{thm:lucky-characterization}` (`main.tex:1165–1167`) states:
     *"A subset $I = \{1 = i_1 < i_2 < \cdots < i_k\} \subseteq [n]$ is a lucky set of
     $\mathrm{UFR}_n^\uparrow$ if and only if $|I| \geq \lceil n/2 \rceil$ and $i_{j+1} - i_j \le 2$
     for all $j \in [k-1]$."*
   - *Finding*: The stated conditions omit the final-block size bound $n - i_k \le 1$ (note that
     the proof of Corollary `\label{corosec3cardlu}` at `main.tex:1179` explicitly invokes
     "(and $n - i_k \in \{0, 1\}$)"). For `n = 4`, the subset `{1, 2}` (`{0, 1}` in `0`-indexed
     `Fin 4`) contains `1`, has cardinality `2 ≥ ⌈4/2⌉`, and has gap `2 - 1 = 1 ≤ 2`, yet is not a
     lucky set of `UFR_4^↑` because cars `2, 3, 4` would form a block of size `3 > 2`.
   - *Disproof & repair*: Literal disproof and counterexample witnesses are proved in
     `Papers.arxiv_2510_27574.UnguardedWeakIncUfrLuckyCond`,
     `Papers.arxiv_2510_27574.unguarded_fin4_counterexample_witness`,
     `Papers.arxiv_2510_27574.not_isLuckySet_weaklyIncUnitFubiniRankings_iff_unguarded`
     ([`ErrataWitnesses.lean`](Papers/arxiv_2510_27574/ErrataWitnesses.lean)), and
     `Papers.arxiv_2510_27574.not_isLuckySet_weaklyIncUnitFubiniRankings_fin4_witness`
     ([`FixedLuckySets.lean`](Papers/arxiv_2510_27574/FixedLuckySets.lean)), alongside the non-vacuity witness
     `Papers.arxiv_2510_27574.weaklyIncUnitFubiniRankings_fin4_nonvacuity_witness` for `{0, 2}`.
     The repaired characterization `Papers.arxiv_2510_27574.isLuckySet_weaklyIncUnitFubiniRankings_iff`
     adds the sharp right-endpoint condition `∀ (hpos : 0 < I.card), (n - 1) - i_{k-1} ≤ 1`, under
     which `Papers.arxiv_2510_27574.existsUnique_weaklyIncUnitFubiniRankings_withLuckySet` and
     `Papers.arxiv_2510_27574.card_withLuckySet_weaklyIncUnitFubiniRankings` hold for every
     admissible lucky set of `weaklyIncUnitFubiniRankings n`.

### Proof-Text Formula Notes

The following local notation typos occur inside informal prose/proofs in `main.tex` without
affecting the formalized theorem statements:

- `main.tex:658`: In the display of the bijection $\psi : \mathrm{FR}_n \to \mathrm{UPF}_n$ on a
  tie block of size $j$ at rank $x$, the compiled formula writes $x, x, x+1, x+2, \dots, x+j-1$
  (which has $j+1$ entries) rather than $x, x, x+1, \dots, x+j-2$ for $j \ge 2$ (`psiMap` in
  `UnitIntervalBijection.lean`, witnessed at `j = 3` by
  `Papers.arxiv_2510_27574.psiMap_all_zeros_fin3_witness`).
- `main.tex:856`: The proof of `\label{teor: exp number for ufp}` writes $R_1(n,k) = F_1(n,k)/G_1(n,k)$
  rather than $R_1(n,k) = G_1(n,k)/F_1(n,k)$ (`G_1 = R_1 * F_1`, verified by
  `Papers.arxiv_2510_27574.zeilberger_F1_G1_ratio_witness`).
- `main.tex:1096, 1098`: The proof of `\label{EGFWUFR}` writes $A(0, q) = 0$ instead of
  $A(0, q) = 1$ (contradicting $S_0(q) = 1$ at `main.tex:1087` and $A + B = 1$ at `main.tex:1101`)
  and prints $\lambda_1$ twice in place of $\lambda_1, \lambda_2$; the formal proof uses the
  generating recurrence directly (`UnitFubiniSums.lean`, `UnitFubiniInc.lean`).

## Module Map

- [`Papers/arxiv_2510_27574.lean`](Papers/arxiv_2510_27574/) — root export importing all submodules.
- [`Defs.lean`](Papers/arxiv_2510_27574/Defs.lean) — core definitions (`luckyCars`, `luckyCount`, `IsFubiniRanking`,
  `IsOrderedSetPartition`, `weaklyIncUnitIntervalPFs`, `IsUnitFubiniRanking`,
  `restrictedOrderedSetPartitions`, `restrictedSetPartitions`, `stirlingSecondLeTwo`, `luckyPoly`,
  `expectedLucky`, `IsLuckySet`, `withLuckySet`), decidability instances, and `@[simp]`/`_def`/`_iff` API.
- [`FubiniPartitions.lean`](Papers/arxiv_2510_27574/FubiniPartitions.lean) — Section 2 parking property, lucky-rank theorem,
  bijection with ordered set partitions and surjections, composition multinomial sum, and recurrence.
- [`UnitIntervalBijection.lean`](Papers/arxiv_2510_27574/UnitIntervalBijection.lean) — Section 3 characterization
  `UFR_n = UPF_n ∩ FR_n` and explicit bijection `ψ : FR_n ≃ UPF_n` preserving `luckyCars` and
  weak monotonicity.
- [`UnitFubiniSums.lean`](Papers/arxiv_2510_27574/UnitFubiniSums.lean) — binomial sum closed forms, recurrences,
  Zeilberger creative telescoping identities, Fibonacci-sum evaluations, asymptotics, and EGFs.
- [`FubiniPolyAndInc.lean`](Papers/arxiv_2510_27574/FubiniPolyAndInc.lean) — Sections 2 & 2.1 polynomials, expectations,
  asymptotics, EGFs, weakly increasing Fubini rankings (`FR_n^↑`), and transfers to `UPF_n`, `UPF_n^↑`.
- [`UnitFubiniCountAndPoly.lean`](Papers/arxiv_2510_27574/UnitFubiniCountAndPoly.lean) — Section 3 enumeration `f_UFR(n, k)`,
  recurrence, unordered `S_{≤ 2}(n, k)` relation, lucky polynomial, expectation, asymptotics, and EGFs.
- [`UnitFubiniInc.lean`](Papers/arxiv_2510_27574/UnitFubiniInc.lean) — Section 3.1 `{1, 2}`-composition bijection, binomial
  counts, recurrence, lucky polynomial, Fibonacci-linear expectation, and EGFs for `UFR_n^↑`.
- [`FixedLuckySets.lean`](Papers/arxiv_2510_27574/FixedLuckySets.lean) — Sections 2.2 & 3.2 fixed-lucky-set characterizations
  and enumeration formulas for `FR_n`, `FR_n^↑`, `UPF_n`, `UPF_n^↑`, `UFR_n`, and `UFR_n^↑`.
- [`ErrataWitnesses.lean`](Papers/arxiv_2510_27574/ErrataWitnesses.lean) — standard-Lean-axioms disproofs for the three
  source discrepancies together with concrete examples and boundary guards.

Canonical shared upstream modules reused include `PaperLib.Combinatorics.ParkingFunction.*`
(`IsParkingFunction`, `IsUnitIntervalParkingFunction`, `parkingOutcome`, `IsLuckyCar`),
`PaperLib.Combinatorics.Enumerative.{BooleanChainBound,BooleanChainSum,Twelvefold,WeakComposition,OrderedBellAsymptotics}`,
and `PaperLib.Combinatorics.OrderedTuplePartition.Basic`.

## Statement Mapping

| Source label (`main.tex`) | Description | Lean declaration(s) (`Papers.arxiv_2510_27574.*`) |
| :--- | :--- | :--- |
| `\label{def:fubini_rank}` | Fubini rankings `FR_n` | `IsFubiniRanking`, `fubiniRankings`, `isFubiniRanking_iff_omitted_ranks` |
| `\label{eq:fubini numbers2}` | Cayley / ordered Bell count `\|FR_n\|` | `card_fubiniRankings_eq_orderedBell`, `card_fubiniRankings_eq_sum_Icc` |
| `\label{teor:lucky count is equal to number of ranks}` | Lucky cars = first cars in ranks | `isParkingFunction_of_isFubiniRanking`, `luckyCars_of_isFubiniRanking`, `luckyCount_of_isFubiniRanking` |
| `\label{BijFR}` | Ordered set partition bijection | `IsOrderedSetPartition`, `fubiniEquivOrderedSetPartitions`, `orderedSetPartitionsEquivSurjections` |
| `\label{coro: k lucky fub}` | `f_FR(n, k) = k! * S(n, k)` | `fubiniLuckyCount_eq_factorial_mul_stirlingSecond` |
| `\label{formula1FR}` | Composition multinomial sum | `fubiniLuckyCount_eq_sum_posCompositions`, `fubiniLuckyCount_eq_sum_posCompositions_div` |
| `\label{recSec1}` | Recurrence for `f_FR(n, k)` | `fubiniLuckyCount_rec` |
| `\label{cor:lucky poly for fubini}` | Lucky polynomial `L_{FR_n}(q)` | `luckyPoly_fubiniRankings_eq`, `luckyPoly_fubiniRankings_zero` |
| `\label{cor:expected number of lucky cars in a Fubini ranking}` | Expected lucky count & `~ n / (2 log 2)` | `expectedLucky_fubiniRankings_eq`, `isEquivalent_expectedLucky_fubiniRankings` |
| `\label{egfluckyp}` | Bivariate EGF for `f_FR(n, k)` | `fubiniLuckyCount_powerSeries_mul_one_sub`, `luckyPoly_fubiniRankings_powerSeries_eq_inv`, `hasSum_fubiniLuckyCount_*` |
| `\label{coroEGF1}` | EGF for `\|FR_n\|` | `card_fubiniRankings_powerSeries_mul_two_sub_exp`, `card_fubiniRankings_powerSeries_eq_inv`, `hasSum_card_fubiniRankings_*` |
| `\label{teor: weakly increasing Fubini}` | `f_FR^↑(n, k) = C(n-1, k-1)` & `2^(n-1)` | `weakIncFubiniLuckyCount_eq_choose`, `card_weaklyIncFubiniRankings` |
| `\label{recFRI}` | Pascal recurrence for `f_FR^↑(n, k)` | `weakIncFubiniLuckyCount_rec` |
| `\label{coro:FRn lucky poly}` | `L_{FR_n^↑}(q) = q(q + 1)^(n - 1)` | `luckyPoly_weaklyIncFubiniRankings_zero`, `luckyPoly_weaklyIncFubiniRankings_eq` |
| `\label{cor:expected number of lucky cars in a weakly increasing Fubini ranking}` | `𝔼[lucky : FR_n^↑] = (n + 1)/2` | `expectedLucky_weaklyIncFubiniRankings_eq` |
| `\label{egfluckypw}`, `\label{coroEGF1b}` | EGFs for `f_FR^↑` and `\|FR_n^↑\|` | `luckyPoly_weaklyIncFubiniRankings_powerSeries_eq`, `card_weaklyIncFubiniRankings_powerSeries_eq`, `hasSum_weakIncFubiniLuckyCount_*`, `hasSum_card_weaklyIncFubiniRankings_*` |
| `\label{closed formula FR}` | Fixed lucky set count `\|Lucky_{FR_n}(I)\|` | `isLuckySet_fubiniRankings_iff`, `card_withLuckySet_fubiniRankings` |
| `\label{closed formula FRW}` | Unique realization in `FR_n^↑` | `isLuckySet_weaklyIncFubiniRankings_iff`, `existsUnique_weaklyIncFubiniRankings_withLuckySet`, `card_withLuckySet_weaklyIncFubiniRankings` |
| `\label{def:unit interval pfs}`, `ψ` bijection (`main.tex:656–668`) | `UPF_n`, `ψ : FR_n ≃ UPF_n`, transfers | `occupationCount_le_two_of_isUnitIntervalParkingFunction`, `fubiniEquivUnitIntervalPFs`, `weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs`, `upfLuckyCount_eq_factorial_mul_stirlingSecond`, `card_unitIntervalParkingFunctions_eq_orderedBell`, `expectedLucky_unitIntervalParkingFunctions_eq_fubiniRankings`, `isEquivalent_expectedLucky_unitIntervalParkingFunctions`, `weakIncUpfLuckyCount_eq_choose`, `card_weaklyIncUnitIntervalPFs_eq`, `luckyPoly_weaklyIncUnitIntervalPFs_eq`, `expectedLucky_weaklyIncUnitIntervalPFs_eq` |
| `\label{def: unit fubini rankings}` | `UFR_n = UPF_n ∩ FR_n` | `IsUnitFubiniRanking`, `unitFubiniRankings_eq_inter`, `weaklyIncUnitFubiniRankings_eq_inter` |
| `\label{thm:unit fubini with k lucky}` | `f_UFR(n, k) = n!/2^(n-k) * C(k, n-k)` | `ufrLuckyCount_eq_card_restrictedOrderedSetPartitions`, `ufrLuckyCount_mul_two_pow`, `ufrLuckyCount_eq_factorial_div_mul_choose`, `ufrLuckyCount_cast_eq` |
| `\label{recSec3}` | Recurrence for `f_UFR(n, k)` | `ufrLuckyCount_rec_int`, `ufrLuckyCount_rec` |
| `\label{coro: k lucky unit fub}` | `f_UFR(n, k) = k! * S_{≤ 2}(n, k)` (note #1) | `not_ufrLuckyCount_eq_factorial_mul_restrictedOrderedSetPartitions`, `card_restrictedOrderedSetPartitions_eq_factorial_mul_stirlingSecondLeTwo`, `ufrLuckyCount_eq_factorial_mul_stirlingSecondLeTwo` |
| `\label{prop:general polys}` | General alternating binomial sum | `sum_choose_sub_mul_pow_eq`, `sum_choose_sub_mul_pow_eq_real` |
| `\label{cor:lucky poly for unit fubini ranking}` | Lucky polynomial `L_{UFR_n}(q)` | `luckyPoly_unitFubiniRankings_eq`, `eval_luckyPoly_unitFubiniRankings` |
| `\label{teor: exp number for ufp}` | Expected lucky count in `UFR_n` & limit | `expectedLucky_unitFubiniRankings_eq`, `isEquivalent_expectedLucky_unitFubiniRankings` |
| `\label{EGFUFR}`, `\label{corosumF}` | EGFs for `f_UFR(n, k)` and `\|UFR_n\|` | `coeff_pow_X_add_half_X_sq`, `ufrEgf_mul_one_sub`, `hasSum_ufrEgf_*`, `hasSum_card_unitFubiniRankings_*` |
| `\label{numWIFR}`, `\label{recWFRI}` | `\|UFR_n^↑\| = F_{n+1}`, `f_UFR^↑(n, k) = C(k, n-k)`, recurrence | `weaklyIncUfrEquivCompositions`, `card_weaklyIncUnitFubiniRankings`, `weakIncUfrLuckyCount_eq_choose`, `weakIncUfrLuckyCount_rec` |
| `\label{lucpolsec3}` | Lucky polynomial `L_{UFR_n^↑}(q)` (note #2) | `luckyPoly_weaklyIncUnitFubiniRankings_eq`, `luckyPoly_weaklyIncUnitFubiniRankings_zero`, `not_luckyPoly_weaklyIncUnitFubiniRankings_zero_eq_zero`, `eval_luckyPoly_weaklyIncUnitFubiniRankings` |
| `\label{corosec3b}` | Expected lucky count in `UFR_n^↑` & limit | `expectedLucky_weaklyIncUnitFubiniRankings_eq`, `expectedLucky_weaklyIncUnitFubiniRankings_eq_fib`, `isEquivalent_expectedLucky_weaklyIncUnitFubiniRankings` |
| `\label{EGFWUFR}`, `\label{EGFWUFRcoro}` | EGFs for `f_UFR^↑` and `\|UFR_n^↑\|` | `hasSum_weakIncUfrLuckyCount_*`, `hasSum_card_weaklyIncUnitFubiniRankings_div_factorial` |
| `\label{luckySec3a}` | Fixed lucky set count `\|Lucky_{UFR_n}(I)\|` | `isLuckySet_unitFubiniRankings_iff`, `card_withLuckySet_unitFubiniRankings`, `card_withLuckySet_unitFubiniRankings_cast` |
| `\label{thm:lucky-characterization}`, `\label{corosec3cardlu}` | Lucky set characterization & uniqueness in `UFR_n^↑` (note #3) | `isLuckySet_weaklyIncUnitFubiniRankings_iff`, `existsUnique_weaklyIncUnitFubiniRankings_withLuckySet`, `card_withLuckySet_weaklyIncUnitFubiniRankings`, `not_isLuckySet_weaklyIncUnitFubiniRankings_iff_unguarded` |
| Examples & `UPF` fixed-set transfers | Paper examples (`main.tex:174–980`) and `UPF_n`, `UPF_n^↑` lucky sets | `isLuckySet_unitIntervalParkingFunctions_iff`, `card_withLuckySet_unitIntervalParkingFunctions_eq`, `isLuckySet_weaklyIncUnitIntervalPFs_iff`, `card_withLuckySet_weaklyIncUnitIntervalPFs`, `ErrataWitnesses` |

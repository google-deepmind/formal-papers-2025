# Enumerating Vector Parking Functions and their Outcomes Based on Specified Lucky Cars

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Enumerating Vector Parking Functions and their Outcomes Based on Specified Lucky Cars* by Melanie Ferreri, Pamela E. Harris, Lucy Martinez, and Eric Swartz (`arXiv:2508.13917v2`, dated `2025-09-10`).

## Formalization Notes

Source: Melanie Ferreri, Pamela E. Harris, Lucy Martinez, and Eric Swartz, *Enumerating Vector Parking Functions and their Outcomes Based on Specified Lucky Cars*, `arXiv:2508.13917v2` (`Article.tex`, dated `2025-09-10`).

Environment numbers below follow the compiled `amsart` shared `[theorem]` counter in `Article.tex:55–64`.

### 1. Lemma 3.3 (`Article.tex:585–590`)

- **Compiled statement**: *"If $m_1(\boldsymbol{u}) = m$, i.e. the multiplicity of $1$ in $\boldsymbol{u}$ is $m$, then every car with preference $1$ is lucky."*
- **Discussion**: As written, the conclusion quantifies over every car whose *preference* is $1$, whereas the proof (`Article.tex:588–590`) shows that every car *parking* in spot $1$ is lucky (*"As in the classical case, the car that parks in spot $1$ is lucky [Harris–Martinez, Theorem 2.3]. Hence, if spot $1$ has capacity $m$, all $m$ cars that park in spot $1$ are lucky"*). When more than $m$ cars prefer spot $1$, only the first $m$ such cars park in spot $1$; subsequent cars preferring spot $1$ park in spots $> 1$ and are unlucky. Downstream in Theorem 3.7 (`Article.tex:640–641`), Lemma 3.3 is invoked solely in this parked-spot form ($B_1 \subseteq I$).
- **Counterexample**: `Papers.arxiv_2508_13917.erratum_lemma_3_3_counterexample` (`Papers/arxiv_2508_13917/VectorOutcomeCharacterization.lean`) exhibits $n = 2$, $\boldsymbol{u} = (1, 2)$ (satisfying $1 \le u_1 \le u_2$ with $m_1(\boldsymbol{u}) = 1$), and $\boldsymbol{a} = (1, 1) \in \mathrm{PF}(\boldsymbol{u})$, where the second car has preference $1$ yet parks in spot $2$ and is not in `uLuckySet`.
- **Formalized statement**: `Papers.arxiv_2508_13917.mem_uLuckySet_of_uParkSpotOf_eq_one` (`Papers/arxiv_2508_13917/VectorOutcomeCharacterization.lean`) proves that for every $\boldsymbol{u}$-parking function $\boldsymbol{a}$, any car whose parked spot equals $1$ belongs to `uLuckySet`.

### 2. Definition 4.1 (`Article.tex:909–921`)

- **Compiled statement**: Defines the associated weak composition $\delta_{\boldsymbol{u}, L} = (\delta_1, \ldots, \delta_k)$ of $n$ by placing a bar to the left of the first entry in $\boldsymbol{u}$, a bar to the right of $i \in \boldsymbol{u}$ whenever $i + 1 \notin \boldsymbol{u}$, and a bar to the left of the first occurrence of each $\ell \in L$ with $\ell > 1$, stating that $k$ is the total number of contiguous blocks of unavailable spots plus $|L|$.
- **Discussion**: Because step (3) (`Article.tex:914`) places a bar only for each $\ell \in L$ with $\ell > 1$ (since spot $1$ already follows the initial left bar placed in step (1)), the number of parts of $\delta_{\boldsymbol{u}, L}$ is `unavailableBlockCount u + (L.erase 1).card + 1`. When $1 \in L$, this equals `unavailableBlockCount u + L.card`; when $1 \notin L$, the bar construction produces `unavailableBlockCount u + L.card + 1` parts instead.
- **Formalized statement**: `Papers.arxiv_2508_13917.associatedComposition` (`Papers/arxiv_2508_13917/LuckySpots.lean`) implements the bar construction verbatim, and `Papers.arxiv_2508_13917.associatedComposition_length` verifies that its length equals `unavailableBlockCount u + L.card` under the condition $1 \in L$ (corresponding to the realizability condition for Theorem 4.5 when $m_1(\boldsymbol{u}) > 0$).

### 3. Theorem 4.5 (`Article.tex:943–960`)

- **Compiled statement**: *"Let $\boldsymbol{u}$ be a vector of length $n$, and let $L$ be a subset of the entries in $\boldsymbol{u}$ indexing the lucky spots. Let $\delta_{\boldsymbol{u}, L} = (\delta_1, \ldots, \delta_k)$ be the associated composition of $n$. Then the number of outcomes for $\boldsymbol{u}$-parking functions with lucky spots indexed by $L$ is $\binom{n}{\delta_{\boldsymbol{u}, L}} = \binom{n}{\delta_1, \ldots, \delta_k} = \frac{n!}{\delta_1! \delta_2! \cdots \delta_k!}$."*
- **Discussion**: Whenever spot $1$ is available ($m_1(\boldsymbol{u}) > 0$), at least one car parks in spot $1$ and every car parking in spot $1$ is lucky (`one_mem_uLuckySpotSet_of_spotCapacity_pos`), so $1$ belongs to the lucky spot set of every $\boldsymbol{u}$-parking function. Consequently, if $1$ appears in $\boldsymbol{u}$ ($m_1(\boldsymbol{u}) > 0$) and $L$ is a subset of the entries of $\boldsymbol{u}$ with $1 \notin L$, there are $0$ outcomes with lucky spot set $L$ (`uOutcomeLuckySpotSet_eq_empty_of_one_notMem`), whereas the multinomial coefficient $\binom{n}{\delta_{\boldsymbol{u}, L}}$ is at least $1$.
- **Counterexample**: `Papers.arxiv_2508_13917.erratum_thm_4_5_counterexample` (`Papers/arxiv_2508_13917/LuckySpots.lean`) exhibits $n = 2$, $\boldsymbol{u} = (1, 2)$ ($1 \le u_1 \le u_2$), and $L = \{2\} \subseteq \{1, 2\}$, where `uOutcomeLuckySpotSet` has cardinality $0$ while $\delta_{\boldsymbol{u}, L} = (1, 1)$ has multinomial coefficient $\binom{2}{1, 1} = 2 \ne 0$.
- **Formalized statement**: `Papers.arxiv_2508_13917.card_uOutcomeLuckySpotSet` (`Papers/arxiv_2508_13917/LuckySpots.lean`) establishes the multinomial formula under the necessary condition `0 < spotCapacity u 1 → 1 ∈ L` (which holds automatically whenever `uOutcomeLuckySpotSet` is nonempty, `card_uOutcomeLuckySpotSet_of_nonempty`), while `Papers.arxiv_2508_13917.card_uOutcomeLuckySpotSet_ite` records the unconditional piecewise count (`Nat.multinomial` when `0 < spotCapacity u 1 → 1 ∈ L`, and `0` otherwise).

## Source & Attribution

- **Title**: *Enumerating Vector Parking Functions and their Outcomes Based on Specified Lucky Cars*
- **Author(s)**: Melanie Ferreri, Pamela E. Harris, Lucy Martinez, Eric Swartz
- **Copyright**: Copyright © 2025 Melanie Ferreri, Pamela E. Harris, Lucy Martinez, Eric Swartz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13917 (`arXiv:2508.13917v2`, dated `2025-09-10`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, mathematical remarks, and worked examples in Sections 1–5 of `Article.tex` are formalized in `namespace Papers.arxiv_2508_13917` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional conjecture or preprint hypotheses. Section 6 (*Further directions*, `Article.tex:1300–1325`) consists solely of open problems and future research directions and contains no formal definitions or claims.

Note on indexing conventions: the source paper uses 1-indexed cars $\{1, \ldots, n\}$ while Lean uses 0-indexed `Fin n` for cars and outcome positions, retaining 1-indexed positive integers `ℕ` for street spot capacities and preferences in vector parking functions so that `IsUParkingFunction` and `uParkingFunctions` match upstream `PaperLib` carriers directly. Two minor statement discrepancies in Lemma 3.3 and Theorem 4.5 (both involving spot $1$) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Shared Upstream Foundations

The formalization builds directly on canonical `Mathlib` and `PaperLib` carriers:

- `PaperLib.Combinatorics.ParkingFunction.Basic`: `Combinatorics.IsParkingFunction`, `Combinatorics.parkingFunctions`
- `PaperLib.Combinatorics.ParkingFunction.UnitInterval`: `Combinatorics.parkSpot?`, `Combinatorics.parkPrefix`, `Combinatorics.parkCar?`, `Combinatorics.parkingOutcome`, `Combinatorics.IsLuckyCar`
- `PaperLib.Combinatorics.ParkingFunction.UParking`: `Combinatorics.IsUParkingFunction`, `Combinatorics.uParkingFunctions`, `Combinatorics.uParkingStaircaseEquiv`
- `PaperLib.Combinatorics.Derangements.Excedance`: `Nat.eulerianNumber`, `Equiv.Perm.descentSet`, `Equiv.Perm.descentCount`, `Equiv.Perm.card_filter_descentCount_eq_eulerianNumber`
- `PaperLib.Combinatorics.Enumerative.BoundedWeakComposition`: `Combinatorics.boundedWeakCompositions`
- `Mathlib.Data.Nat.Choose.Multinomial`: `Nat.multinomial`, `List.multinomial`

## Module Map

| Module | Compiled Source Coverage (`Article.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2508_13917/VectorParkingProcess.lean` | Section 1 (`L196–251`): sequential $\boldsymbol{u}$-parking rule and rearrangement characterization | `spotCapacity`, `maxSpot`, `uParkSpot?`, `uParkPrefix`, `uParkCar?`, `isUParkingFunction_iff_uParkPrefix_isSome`, `uParkSpotOf` |
| `Papers/arxiv_2508_13917/VectorOutcomeCharacterization.lean` | Section 1 (`L253–288`) & Section 3 (`L573–655`): Definitions 3.1 & 3.4, Lemma 3.3 (repaired + counterexample), Theorem 3.7 | `uLuckySet`, `uLuckyPF`, `uOutcome`, `uOutcomeSpace`, `uOutcomeSet`, `mem_uLuckySet_of_uParkSpotOf_eq_one`, `erratum_lemma_3_3_counterexample`, `mem_uOutcomeSet_iff` |
| `Papers/arxiv_2508_13917/ClassicalOutcomes.lean` | Section 1 (`L182–188`) & Section 2 (`L295–404`): Theorems 2.1, 2.2, 2.4, Corollary 2.4.1, Examples 2.3 & 2.5 | `classicalLuckySet`, `classicalOutcome`, `classicalOutcomeSet`, `mem_classicalOutcomeSet_iff`, `card_classicalOutcomeSet`, `card_classicalOutcomeSet_pow`, `card_classicalOutcomeSet_Iio_eq_sum_multinomial`, `card_classicalOutcomeSet_Iio` |
| `Papers/arxiv_2508_13917/MNOutcomes.lean` | Section 2 (`L405–500`): Definition 2.6, Theorems 2.7 & 2.8, Corollary 2.8.1 | `IsMNParkingFunction`, `mnOutcome`, `mnOutcomeSet`, `mem_mnOutcomeSet_iff`, `card_mnOutcomeSet`, `card_mnOutcomeSet_pow`, `card_mnOutcomeSet_Iio` |
| `Papers/arxiv_2508_13917/MNOutcomesSizeK.lean` | Section 2 (`L501–562`): Example 2.9, Lemma 2.10, Theorem 2.11, Corollary 2.11.1 | `example_two_lucky_sets_same_outcome`, `mnOutcomesExact`, `mnOutcomesExact_subset_of_le`, `card_mnOutcomesExact`, `card_classicalOutcomesExact` |
| `Papers/arxiv_2508_13917/VectorOutcomes.lean` | Section 1 Figure 1 (`L204–242`), Section 3 Examples 3.5 & 3.6 (`L609–624`), Section 3.1 (`L659–750`): Examples 3.8 & 3.9, Theorem 3.10 & Classical Remark | `availableSpots`, `availableVector`, `gapLengths`, `uOutcomesExact`, `card_uOutcomesExact_unavailable`, `card_uOutcomesExact_empty`, `example_figure1_uOutcome` |
| `Papers/arxiv_2508_13917/ForbiddenSpotOne.lean` | Section 3.2.1 (`L753–817`): Theorem 3.11, Remark, Corollary 3.11.1 | `forbiddenSpotVector`, `forbiddenPermSet`, `card_uOutcomeSet_forbiddenSpotOne`, `card_uOutcomeSet_forbiddenSpotOne_pow`, `card_uOutcomeSet_forbiddenSpotOne_mul_succ_eq_classical`, `card_uOutcomeSet_forbiddenSpotOne_Iio` |
| `Papers/arxiv_2508_13917/ForbiddenSpotOutcomes.lean` | Sections 3.2.2 & 3.2.3 (`L819–896`): Definitions 3.12 & 3.14, Examples 3.13 & 3.15, Theorems 3.16 & 3.17 | `shiftLuckySet`, `shiftLuckySetOne`, `shiftLuckySetPair`, `forbiddenSpotOutcomeCount`, `forbiddenSpotOutcomeCount_one`, `forbiddenSpotOutcomeCount_two`, `forbiddenSpotOutcomeCount_three` |
| `Papers/arxiv_2508_13917/LuckySpots.lean` | Section 3 Example 3.2 (`L579–581`) & Section 4 (`L899–1020`): Definitions 4.1 & 4.3, Theorem 4.5 (repaired + counterexample), Examples 4.2, 4.4, 4.6, & 4.7 | `uLuckySpotSet`, `uOutcomeLuckySpotSet`, `associatedBars`, `associatedComposition`, `underlyingPerm`, `card_uOutcomeLuckySpotSet`, `card_uOutcomeLuckySpotSet_ite`, `erratum_thm_4_5_counterexample` |
| `Papers/arxiv_2508_13917/VectorParkingFixedLucky.lean` | Section 5.1 (`L1028–1116`): Definitions 5.1 & 5.3, Lemma 5.5, Theorem 5.7, Examples 5.2, 5.4, & 5.6 | `blockMax?`, `leftStreak`, `spotOf`, `uLuckyPFWithOutcome`, `luckyPrefSet`, `card_luckyPrefSet`, `card_uLuckyPFWithOutcome`, `card_uLuckyPF_eq_sum_prod_leftStreak` |
| `Papers/arxiv_2508_13917/VectorParkingSizeK.lean` | Section 5.2 (`L1118–1298`): Example 5.8, Definition 5.9, Lemma 5.10, Theorem 5.11, Corollary 5.11.1, & Remarks | `uLuckyPFSizeSet`, `expandVector`, `compressedOutcomes`, `uOutcomeCompressedEquiv`, `ellCount_eq_card_filter_max'`, `card_uLuckyPFSizeSet_eq`, `card_uLuckyPFSizeSet_almostConst`, `card_parkingFunctions_lucky_eq_staircase` |

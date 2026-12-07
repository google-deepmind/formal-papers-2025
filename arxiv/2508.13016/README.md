# Bounded Ranges of Cardinal Functions (`arXiv:2508.13016v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacek Marchwicki and Błażej Żmija, *"Bounded ranges of cardinal functions"*,
`arXiv:2508.13016v1` (https://arxiv.org/abs/2508.13016).

## Formalization Notes

Source: Jacek Marchwicki and Błażej Żmija, *"Bounded ranges of cardinal functions"*,
`arXiv:2508.13016v1` (`Bounded-ranges-of-cardinal-functions-FIN.tex`).

Three boundary hypotheses are omitted in compiled statements of `arXiv:2508.13016v1`; in each
case the intended hypothesis is clear from the accompanying proof and all downstream applications
in the paper remain unaffected. Machine-checked boundary examples on the canonical carriers appear
in `Papers/arxiv_2508_13016/Errata.lean`.

1. **Section 5, Example 5.4 (`Bounded-ranges-of-cardinal-functions-FIN.tex:635`, unlabelled in TeX)**
   - **Compiled statement**: *"Let $\mathbf{x} = (x_n)$ be a sequence such that $x_1$ is a non-dyadic number and $x_{n+1} = \frac{1}{2^n}$ for all $n \in \mathbb{N}$. Clearly $\sum_{n=1}^{\infty} x_n = x_1 + 1 \in \mathrm{Cis}(\mathbf{x})$. Now we show that also $1 \in \mathrm{Cis}(\mathbf{x})$."*
   - **Boundary case**: While $x_1 + 1 \in \mathrm{Cis}(\mathbf{x})$ holds for every $x_1 > 0$ (`add_one_mem_cis_consSeq_dyadicSeq_of_not_dyadic`), the paper's argument—and the claim $1 \in \mathrm{Cis}(\mathbf{x})$ for non-dyadic $x_1 \in (0, 2)$—requires $x_1 < 1$ (matching the proof's appeal to Theorem 4.4 for both $\mathbf{x}$ and $(\frac{x_1}{2}, \frac{1}{2}, \frac{1}{4}, \ldots)$ with cardinal range $\{1, 2, 3\}$; note that for $x_1 > 2$ both ranges instead equal $\{1, 2\}$). Under all standing assumptions (`IsPositiveAntitone`), taking $x_1 = 4/3$ gives a nonincreasing positive sequence $(4/3, 1/2, 1/4, \ldots)$ with non-dyadic first term whose cardinal range is $\{1, 2\}$, whereas prepending $1$ produces cardinal range $\{1, 2, 3\}$ (at $t = 3/2$ the multiplicity is $3$), so $1 \notin \mathrm{Cis}(\mathbf{x})$ (`counterexample_unrepaired_sec5_example`, `not_forall_unrepaired_sec5_example`).
   - **Formalized statement**: `one_mem_cis_consSeq_dyadicSeq_of_not_dyadic` in `Papers/arxiv_2508_13016/CardinalityInvariant.lean` adds `(ha1 : a < 1)` alongside `0 < a` and `¬ isDyadicReal a`, while `add_one_mem_cis_consSeq_dyadicSeq_of_not_dyadic` establishes $x_1 + 1 \in \mathrm{Cis}(\mathbf{x})$ for all $x_1 > 0$.

2. **Section 6, Corollary 6.12 (`Bounded-ranges-of-cardinal-functions-FIN.tex:985`)**
   - **Compiled statement**: *"If $M \in \mathcal{I}_1$ is bounded and $3, 4, 5, \ldots, m \notin M$ then $\max M \ge 2m$."*
   - **Boundary case**: The dyadic sequence $\mathbf{b} = (1 / 2^n)_{n \ge 1}$ (`dyadicSeq`) is positive, nonincreasing, summable, and interval-filling (`IsIntervalFilling dyadicSeq`), and its cardinal range $M = \{1, 2\} \in \mathcal{I}_1$ is bounded and omits $3, \ldots, m$ for every $m \ge 3$, yet $\max M = 2 < 2m$ (`counterexample_unrepaired_niematrojkitojestszostka`, `not_forall_unrepaired_niematrojkitojestszostka`). The proof uses a non-geometric prefix term $x_{k-1}$ before the geometric tail (compare Theorem 7.4, `Bounded-ranges-of-cardinal-functions-FIN.tex:1182`, which explicitly includes $M \neq \{1, 2\}$). Likewise, the notation "$3, 4, 5, \ldots, m \notin M$" implicitly means $m \ge 3$ (at $m = 2$, $M = \{1, 2, 3\} \in \mathcal{I}_1$ satisfies $M \neq \{1, 2\}$ and vacuously omits $3 \le j \le 2$, yet $\max M = 3 < 4$; see `counterexample_unrepaired_niematrojkitojestszostka_m2`).
   - **Formalized statement**: `exists_ge_two_mul_of_mem_I1Class_of_disjoint_Icc` in `Papers/arxiv_2508_13016/IntervalUnions.lean` adds `M ≠ {1, 2}` and `3 ≤ m`. All six concrete exclusions in Corollary 6.13 (`Bounded-ranges-of-cardinal-functions-FIN.tex:1004`) satisfy `M ≠ {1, 2}` and follow unchanged.

3. **Section 8, Theorem 8.2 (`Bounded-ranges-of-cardinal-functions-FIN.tex:1449`) and Corollary 8.3 (`Bounded-ranges-of-cardinal-functions-FIN.tex:1473`)**
   - **Compiled statements**: Theorem 8.2 states that for $k \ge 4$ and $A \subseteq \{k, k+1, \ldots, \binom{k}{\lfloor k/2 \rfloor} - 1\}$, one has $\{1\} \cup A \notin \mathcal{F}$; Corollary 8.3 states that if $A \subseteq \{1, 4, 5\}$, $A \subseteq \{1, 5, 6, 7, 8, 9\}$, or $A \subseteq \{1, 6, 7, \ldots, 19\}$, then $A \notin \mathcal{F}$.
   - **Boundary case**: Taking $A = \emptyset$ in Theorem 8.2 (respectively $A = \{1\}$ in Corollary 8.3) gives $\{1\} \in \mathcal{F}$, realized by the positive one-term sequence $(1)$ (`extendFin ![1]`), as noted in Section 1 and used in the proof of Lemma 2.1 (`singleton_one_mem_FClass`; see `not_forall_unrepaired_thm_one_union_A` and `counterexample_unrepaired_subset_notMem_FClass_cor`). The proof of Theorem 8.2 selects the smallest $y \in \mathcal{A}(\mathbf{x})$ with $f(y) > 1$, which requires $A \neq \emptyset$. Additionally, `exists_pos_nat_of_mem_FClass` (Theorem 8.1, `Bounded-ranges-of-cardinal-functions-FIN.tex:1333`) explicitly enforces $1 \le k$ so that $\{1\}$ is realized by a nonempty positive-integer sequence rather than the empty sequence.
   - **Formalized statements**: `insert_one_notMem_FClass_of_subset_Icc` in `Papers/arxiv_2508_13016/FiniteCantor.lean` adds `A.Nonempty`, and `notMem_FClass_of_subset_insert_Icc` / `subset_notMem_FClass_cor` add `A ≠ {1}` (note `∅ ∉ FClass` holds unconditionally since `1 ∈ M` for every `M ∈ RClass`). All Section 10 table exclusions (`{1, 4}`, `{1, 5}`, `{1, 4, 5}`, `{1, 6}`, `{1, 5, 6} ∉ FClass`) satisfy `A ≠ {1}` and follow unchanged.

## Source & Attribution

- **Title**: *Bounded ranges of cardinal functions*
- **Author(s)**: Jacek Marchwicki, Błażej Żmija
- **Copyright**: Copyright © 2025 Jacek Marchwicki, Błażej Żmija (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13016 (`arXiv:2508.13016v1`, `arXiv:2508.13016`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

The authors' open problem `Problem 6.4` (`Bounded-ranges-of-cardinal-functions-FIN.tex:875`) is formalized as the explicit `Prop` predicate `ProblemIClassEqMulFClassI1Class` (`IClass = mulFamily FClass I1Class`) in `Papers/arxiv_2508_13016/IntervalUnions.lean`, and `Corollary 6.8` (`mem_I1Class_of_problem_of_isPrimeSet`, `Bounded-ranges-of-cardinal-functions-FIN.tex:896`) takes `(hProb : ProblemIClassEqMulFClassI1Class)` as an explicit hypothesis. The other two open problems (`Problem 2.2` and `Problem 8.4`) are likewise formalized as `Prop` predicates (`ProblemRClassMulClosed` and `ProblemFClassEqCClassFin`).

## Scope

Every numbered/labelled definition, construction, lemma, proposition, theorem, corollary, example,
remark, and all 33 Section 10 summary-table entries in `arXiv:2508.13016v1` are formalized inside
`namespace Papers.arxiv_2508_13016` (for Section 9, the Guthrie–Nymann multigeometric sequence
`(3, 2; 1/4)`, `[BPW, Theorem 6.1]`, and all stated propositions are formalized rather than the
unnumbered prose remark on general multigeometric sequences `(a_1, ..., a_m; q)`), and proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems or unproved assumptions. The
three open research questions posed by the authors (`Problem 2.2`, `Problem 6.4`, and
`Problem 8.4`) are formalized as `Prop` definitions (`ProblemRClassMulClosed`,
`ProblemIClassEqMulFClassI1Class`, and `ProblemFClassEqCClassFin`), with the paper's conditional
corollary (`Corollary 6.8`) proved under `ProblemIClassEqMulFClassI1Class`. Three boundary
hypotheses omitted in the preprint statements of `Example 5.4`, `Corollary 6.12`, and
`Theorem 8.2` / `Corollary 8.3` are documented with machine-checked boundary examples in `## Formalization Notes`
and `Papers/arxiv_2508_13016/Errata.lean`.

## Module Map

- `Papers/arxiv_2508_13016/Defs.lean`: canonical carriers for `subsum`, `achievementSet`,
  `cardinalFun`, `cardinalRange`, sequence operations (`consSeq`, `tailSeq`, `tailSum`, `extendFin`,
  `prependFin`), dyadic numbers (`isDyadicReal`, `dyadicUnit`), cardinality invariant sets (`cis`),
  multiplicative set operations (`mulSet`, `mulFamily`, `IsPrimeSet`), topological achievement-set
  predicates (`IsSingleInterval`, `IsFiniteUnionIntervals`, `IsMultiUnionIntervals`, `IsCantorSet`,
  `IsCantorval`), and the range classes (`FClass`, `IClass`, `I1Class`, `IGt1Class`, `CClass`,
  `CvClass`, `RClass`).
- `Papers/arxiv_2508_13016/AchievementTopology.lean`: bounded-range and interval-filling predicates,
  Brouwer's Cantor-set characterization for uniquely represented infinite achievement sets, and
  stability of Cantor sets and Cantorvals under separated translates and self-sum unions.
- `Papers/arxiv_2508_13016/General.lean`: Section 2 general properties (`1 ∈ M`, singleton `{1}`
  classification, multiplicative closure under `FClass`, `ProblemRClassMulClosed`, repeated-term
  lower bound `≥ 4`, and closure of `FClass`, `IClass`, `I1Class`, `CClass`, `CvClass` under
  `M ↦ M ∪ {2}`).
- `Papers/arxiv_2508_13016/Lockers.lean`: Section 3 midpoint parity, Kakeya's interval-filling
  criterion, locker lemmas, `{1, m} ∉ I1Class` for `m ≥ 3`, strict-gap lower bound `≥ 3`, and
  geometric characterization of `{1, 2}`.
- `Papers/arxiv_2508_13016/Dyadic.lean`: Section 4 (first half) analysis of `dyadicSeq` and
  single-term dyadic and non-dyadic prepends (`{1, 2}`, `{1, 2, 3, 4}`, `{1, 2, 3} ∈ I1Class`).
- `Papers/arxiv_2508_13016/Kakeya.lean`: Section 4 (second half) Kakeya's theorem for finite unions
  of intervals and Cantor sets, geometric-tail characterization of bounded ranges in `I1Class`,
  necessity of `2 ∈ M`, strict-gap bounds `2 ^ (k + 1)` with sharp examples, and two-gap bound `≥ 4`.
- `Papers/arxiv_2508_13016/CardinalityInvariant.lean`: Section 5 cardinality invariant sets `cis x`,
  `dupDyadicSeq` (`{1, 𝔠} ∈ I1Class`, `cis = (0, ∞) \ {2}`), `interleaveTailSeq` (`cis = (0, ∞)`
  with range `ℕ₊ ∪ {ℵ₀, 𝔠}`), the one-way implication `cis x = (0, ∞) ⇒ ℕ₊ ⊆ cardinalRange x`
  (with `cis x ⊂ (0, ∞)` and `cardinalFun x t < sSup (cardinalRange x)` on
  `cis x ∩ achievementSet x` when `cardinalRange x` is bounded), and the characterization of
  unbounded cardinal ranges (`not_isBoundedRange_cardinalRange_iff`).
- `Papers/arxiv_2508_13016/IntervalUnions.lean`: Section 6 superset reduction from `IClass` to
  `I1Class`, necessity of `2 ∈ M` for bounded `M ∈ IClass`, `mulFamily FClass I1Class ⊆ IClass`,
  `ProblemIClassEqMulFClassI1Class`, prime sets, `IGt1Class = IClass`, `{1, 2, 4} ∈ IClass \ I1Class`,
  and the `2m` lower bound when `3, …, m ∉ M`.
- `Papers/arxiv_2508_13016/IntervalConstructions.lean`: Section 7 (first half) double-prepend upper
  bound `3 * B`, constructions of `{1, 2, 3}`, `{1, 2, 3, 4}`, `{1, 2, 3, 4, 5}`, `{1, 2, 3, 4, 6}`,
  and `{1, 2, 3, 4, 5, 6}` in `I1Class`, and two-parameter remark constructions.
- `Papers/arxiv_2508_13016/IntervalBounds.lean`: Section 7 (second half) lower bound `≥ 7` when
  `3 ∉ M` (`M ≠ {1, 2}`), upper bound `≤ 4` for quickly convergent prefixes before a non-dyadic
  term, and lower bound `≥ 7` when `4 ∉ M` and `max M ≥ 5`.
- `Papers/arxiv_2508_13016/FiniteCantor.lean`: Section 8 reduction of `FClass` to positive integer
  sequences, explicit finite constructions, central-binomial exclusion theorem and corollaries,
  `FClass ⊆ CClass`, and `ProblemFClassEqCClassFin`.
- `Papers/arxiv_2508_13016/Cantorval.lean`: Section 9 Guthrie–Nymann Cantorval sequence `gnSeq`
  (`{1, 2} ∈ CvClass`) and constructions of `{1, 2, 4}`, `{1, 2, 3, 6}`, `{1, 2, 3, 4, 6}`,
  `{1, 2, 3, 4}`, and `{1, 2, 3, 4, 5, 6}` in `CvClass`.
- `Papers/arxiv_2508_13016/Summary.lean`: Section 10 complete 33-row classification table.
- `Papers/arxiv_2508_13016/Errata.lean`: machine-checked boundary examples corresponding to
  `## Formalization Notes`.

# Note on a theorem of Birch--Erdős and $m$-ary partitions (`arXiv:2503.11676v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuchen Ding, Honghu Liu, and Zi Wang, *Note on a theorem of Birch--Erdős and $m$-ary partitions* (`arXiv:2503.11676v3`).

## Formalization Notes

- **Authors**: Yuchen Ding, Honghu Liu, Zi Wang
- **Source**: https://arxiv.org/abs/2503.11676 (`arXiv:2503.11676v3`, 2025-05-11)

- **Corollary 5 (`corollary5`)**: The source statement includes a stray `for any n ≥ 1` binder before the natural-density limit, where `n` is already a bound variable inside the counted set `{1 ≤ n ≤ x : f_{2,q}(n + 1) = f_{2,q}(n)}`; the formalization omits this vacuous outer binder.
- **Corollary 7 (`corollary7`)**: The source statement writes "Let $q_2 > q_1$ be odd integers", omitting the lower bound $q_1 > 2$; the formalization makes explicit the section-wide standing assumption `2 < q₁` (inherited from $q > p > 1$ with $p = 2$ and Theorem 2), which is required because $f_{2,1}(3) = 1 < 2 = f_{2,3}(3)$.
- **Compiled lemma numbering**: Because the LaTeX source formats lemma numbers as `<section>.<lemma>` without resetting the `lemma` counter per section, the compiled PDF numbers the five lemmas as Lemmas 2.1, 3.2, 3.3, 5.4, and 5.5. Lean declaration names (`lemma2_1`, `lemma3_1`, `lemma3_2`, `lemma5_1`, `lemma5_2`) follow section-local numbering and are mapped to the compiled PDF numbers in the Source Correspondence table below.

## Source & Attribution

- **Title**: *Note on a theorem of Birch--Erdős and $m$-ary partitions* (arXiv metadata title: *Note on a theorem of Birch and Erdős*)
- **Author(s)**: Yuchen Ding, Honghu Liu, Zi Wang
- **Copyright**: Copyright © 2025 Yuchen Ding, Honghu Liu, Zi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11676 (`arXiv:2503.11676v3`, 2025-05-11); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2503.11676v3` — together with the cited Birch--Erdős completeness theorem and Yu's lower-bounded exponential-type representation theorem (Lemma 2.1; W.-X. Yu, *Publ. Math. Debrecen* **104** (2024), 253–261, Theorem 1.1) — is formalized and proved in `namespace Papers.arxiv_2503_11676` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external axiom declarations. The four open problems proposed in Section 1 (compiled Conjectures 1–4) are stated as `Prop` definitions (`conjecture1`–`conjecture4`).

## Module Map

- `Papers/arxiv-2503.11676.lean`: top-level umbrella module re-exporting the formalization.
- `Papers/arxiv-2503.11676/Basic.lean`: exponential-type sets `expPairSet`, representation sets `expRepSet` and counts `expRepCount` ($f_{p,q}(n)$), bounded exponent-pair sets `expPairBoundFinset`, the $m$-ary partition function `mAryPartitionCount` ($b_m(n)$, Definition 1), and open conjectures `conjecture1`–`conjecture4`.
- `Papers/arxiv-2503.11676/ShiftDiff.lean`: finite rectangle subset-sum helpers, symmetric-difference shift metric on `Finset ℤ`, Bezout step, and interval block extraction.
- `Papers/arxiv-2503.11676/IntervalCover.lean`: Finite Interval Lemma (`exists_interval_subsetSums_expPair`) covering arbitrary-width intervals by subset sums of a bounded rectangle $\{p^a q^b : a < k, b \le B\}$.
- `Papers/arxiv-2503.11676/Completeness.lean`: irrationality of $\log q / \log p$, dense power-ratio blocks, and the Birch--Erdős completeness theorem (`birch_theorem`).
- `Papers/arxiv-2503.11676/LargeTerms.lean`: Lemma 2.1 (`lemma2_1`), proving that for coprime $p, q > 1$ and $\varepsilon > 0$, every sufficiently large $n$ is a sum of distinct integers $p^\alpha q^\beta > c n / (\log n)^{1 + \varepsilon}$.
- `Papers/arxiv-2503.11676/LatticeCount.lean`: Section 2 lattice-triangle cardinality formulas (2.1) and (2.2) (`card_expPairBoundFinset_eq_sum`, `card_expPairBoundFinset_approx`, `card_truncExpPairFinset_approx`) and subset-sum remainder estimates (2.3)–(2.4).
- `Papers/arxiv-2503.11676/Asymptotics.lean`: Theorem 1 (`theorem1`, `theorem1_bounds`) and Corollaries 1–3 (`corollary1`, `corollary2`, `corollary3`).
- `Papers/arxiv-2503.11676/Recurrence.lean`: Section 3 restricted counts (`expRepRestrictCount`, `expRepIncCount`, `expRepExcCount`), Lemmas 3.2 and 3.3 (`lemma3_1`, `lemma3_2`), and Theorem 2 (`theorem2`).
- `Papers/arxiv-2503.11676/MAryPartitions.lean`: Corollaries 4–7 (`corollary4`–`corollary7`), reduction `conjecture4_iff_gt_two` of Conjecture 4, $m$-ary partition recurrence (`mAryPartitionCount_succ`), and Proposition 1 (`proposition1`).
- `Papers/arxiv-2503.11676/Parity.lean`: Section 4 sequence `gSeq`, recurrence (4.1) (`gSeq_succ`, `gSeq_succ_ceil`), and Theorem 3(i) (`theorem3_even_liminf`).
- `Papers/arxiv-2503.11676/ParityOdd.lean`: Section 4 odd-value growth, Theorem 3(ii) (`theorem3_odd_lower_bound`), Theorem 3(iii) (`theorem3_odd_infinitely_often`), and combined parity infinitude (`theorem3_even_and_odd_infinitely_often`).
- `Papers/arxiv-2503.11676/RatioBound.lean`: Section 5 sequence `hSeq` and Lemma 5.4 (`lemma5_1`, `hSeq_ge_floor_log`).
- `Papers/arxiv-2503.11676/RatioLimit.lean`: Lemma 5.5 (`lemma5_2`), Theorem 4 (`theorem4`), and Corollary 8 (`corollary8`).

## Source Correspondence

| Paper item | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Definition of $f_{p,q}(n)$ (Section 1) | `expPairSet`, `expRepSet`, `expRepCount` | `Basic.lean` |
| Birch--Erdős theorem (Section 1) | `birch_theorem` | `Completeness.lean` |
| Theorem 1 | `theorem1`, `theorem1_bounds` | `Asymptotics.lean` |
| Corollary 1 | `corollary1`, `corollary1_tendsto` | `Asymptotics.lean` |
| Corollary 2 | `corollary2` | `Asymptotics.lean` |
| Corollary 3 | `corollary3` | `Asymptotics.lean` |
| Conjectures 1–4 | `conjecture1`, `conjecture2`, `conjecture3`, `conjecture4`, `conjecture4_iff_gt_two` | `Basic.lean`, `MAryPartitions.lean` |
| Theorem 2 | `theorem2` | `Recurrence.lean` |
| Corollaries 4–7 | `corollary4`, `corollary5`, `corollary6`, `corollary7` | `MAryPartitions.lean` |
| Theorem 3 | `theorem3_even_liminf`, `theorem3_odd_lower_bound`, `theorem3_odd_infinitely_often` | `Parity.lean`, `ParityOdd.lean` |
| Definition 1 | `mAryPartitionCount` | `Basic.lean` |
| Proposition 1 | `proposition1` | `MAryPartitions.lean` |
| Theorem 4 | `theorem4` | `RatioLimit.lean` |
| Corollary 8 | `corollary8` | `RatioLimit.lean` |
| Lemma 2.1 | `lemma2_1` | `LargeTerms.lean` |
| Lemmas 3.2–3.3 | `lemma3_1`, `lemma3_2` | `Recurrence.lean` |
| Lemmas 5.4–5.5 | `lemma5_1`, `lemma5_2` | `RatioBound.lean`, `RatioLimit.lean` |

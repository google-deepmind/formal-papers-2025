# Formalization of `arXiv:2509.01240v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Viet Hai Le, Thanh Phong Pham, Tuan Thanh Nguyen, Kui Cai, and Kees A. Schouhamer Immink, *From One-Dimensional Codes to Two-Dimensional Codes: A Universal Framework for the Bounded-Weight Constraint* (`arXiv:2509.01240v1`).

## Formalization Notes

The notes below record discrepancies observed between compiled statements in the source archive (`arXiv:2509.01240v1`) and the formalized results under the paper's standing hypotheses.

### 1. Row-weight indexing overflow in the interleaved redundancy array $C$

- **Location**: `3.tex` (Section 3, Section 3.3, lines 191–200, `arXiv:2509.01240v1`).
- **Paper statement**: Letting $s = \lceil n / f(n) \rceil$, lines 192–197 define the $i$-th column $C^i$ for all $1 \le i \le n$ by writing $i = i_0 \cdot s + j$ ($1 \le j \le s$) and placing bit $x_{(\log n + 6)(i-1)+1}$ at row $j$ of column $i$ (and similarly across all $\log n + 6$ blocks). Line 200 then concludes that the weight of every row of $C$ is at most $n / \lceil n / f(n) \rceil \le f(n)$.
- **Note**: Because $i$ runs over all $1 \le i \le n$, when $s \nmid n$ the columns with $j = 1$ ($i \equiv 1 \pmod s$) have cardinality $\lceil n / s \rceil = \lfloor n / s \rfloor + 1 > n / s$, which can exceed $f(n)$. This occurs even under the paper's simplifying assumption $\log_2 n \in \mathbb{Z}$ stated on line 192.
- **Formal counterexamples** (`Papers/arxiv-2509.01240/ExamplesAndErrata.lean`):
  - `errata_paper_row_weight_n23`: For $n = 23$ and $f(23) = 11.5$, we have $s = \lceil 23 / 11.5 \rceil = 2$, and row $0$ of the literal placement (`paperRedundancyArrayRow0 23 f (fun _ ↦ 1)`) has Hamming weight $\lceil 23 / 2 \rceil = 12 > 11.5$, violating `IsBoundedWeightSeq f`.
  - `errata_paper_row_weight_n64`: For $n = 64$ ($\log_2 64 = 6 \in \mathbb{Z}$) and $f(64) = 21.5$, we have $s = \lceil 64 / 21.5 \rceil = 3$ and $c = 36 < 64$, yet row $0$ of the literal placement (`paperRedundancyArrayRow0 64 f (fun _ ↦ 1)`) has Hamming weight $\lceil 64 / 3 \rceil = 22 > 21.5$, violating `IsBoundedWeightSeq f`.
- **Adjusted formulation** (`Papers/arxiv-2509.01240/MainTheorem.lean`, `Papers/arxiv-2509.01240/RedundancySerialization.lean`):
  - Restrict active interleaved slots to the first $s \lfloor n / s \rfloor$ columns (`encodeRedundancyArray` with capacity `slotCapacity n f = L * s * (n / s)`). Then every row of $C$ contains at most $\lfloor n / s \rfloor \le n / s \le f(n)$ active slots, unconditionally yielding `IsBoundedWeightSeq f` for every row (`encodeRedundancyArray_row_weight_le`).
  - With $m = n - c$ and $c < n$, the tightened divide-and-conquer recurrence bound `dcRedundancyBits_le_tight` (`RedundancySerialization.lean`) proves `dcRedundancyBits m n ≤ slotCapacity n f` unconditionally (`dcRedundancyBits_le_slotCapacity`), so all redundancy bits still fit into the restricted $s \lfloor n / s \rfloor$-column grid (verified explicitly at $(64, 21.5)$ in `errata_paper_row_weight_n64`).

### 2. Strict versus weak inequality in the column-weight bound for $C$

- **Location**: `3.tex` (Section 3, Section 3.3, line 201, `arXiv:2509.01240v1`).
- **Paper statement**: "Since the weight is an integer number, it is then less than $\lfloor c f(n) / n \rfloor$."
- **Note**: Because $c = s L$ and each column of $C$ contains at most $L \le c f(n) / n$ active slots, column weight is *at most* ($\le$) $\lfloor c f(n) / n \rfloor$, not strictly less ($<$). Equality holds whenever $n / f(n) \in \mathbb{N}$ and a column's $L$ redundancy bits are all $1$.
- **Formal witness & repair**:
  - `errata_paper_col_weight_equality_n64` (`Papers/arxiv-2509.01240/ExamplesAndErrata.lean`) proves for $n = 64$ and $f(64) = 32$ ($c = 24$, $\lfloor c f(n)/n \rfloor = 12$) that column $0$ of `encodeRedundancyArray` on the all-`1` redundancy vector has Hamming weight literally equal to $12$.
  - `encodeRedundancyArray_col_weight_le` (`Papers/arxiv-2509.01240/MainTheorem.lean`) establishes the sharp non-strict bound $\le \lfloor c f(n) / n \rfloor$.

## Source & Attribution

- **Title**: *From One-Dimensional Codes to Two-Dimensional Codes: A Universal Framework for the Bounded-Weight Constraint*
- **Author(s)**: Viet Hai Le, Thanh Phong Pham, Tuan Thanh Nguyen, Kui Cai, Kees A. Schouhamer Immink
- **Copyright**: Copyright © 2025 Viet Hai Le, Thanh Phong Pham, Tuan Thanh Nguyen, Kui Cai, Kees A. Schouhamer Immink (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01240 (`arXiv:2509.01240v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv-2509.01240.lean`](Papers/arxiv_2509_01240/) — Top-level entry point re-exporting all submodules.
- [`Papers/arxiv-2509.01240/Defs.lean`](Papers/arxiv_2509_01240/Defs.lean) — Preliminary definitions (Definitions 1–3), concatenation/complement/prefix-swap operations, asymptotic relations ($O, o, \Omega, \omega$), row-major/column-major array flattenings, 1D/2D $f$-bounded sets, channel capacities $\mathbf{c}_f, \mathbf{cap}_f$, and redundancy/payload row parameters $c, m$.
- [`Papers/arxiv-2509.01240/SwapLemmas.lean`](Papers/arxiv_2509_01240/SwapLemmas.lean) — Lemma 1 discrete intermediate value theorem, Lemma 2 minimal-index prefix-swap results with bit-value tracking and forced $1 \to 0$ bit flip, and column-major subarray swapping.
- [`Papers/arxiv-2509.01240/DivideAndConquer.lean`](Papers/arxiv_2509_01240/DivideAndConquer.lean) — Sections 3.1–3.2 recursive divide-and-conquer balancing and deterministic unbalancing (`DCHistory`, `dcRedundancyBits`, `dcUnbalance`, `exists_dcBalance`), plus the Figure 2 $3 \times 5$ worked balancing/unbalancing example (`figure2_worked_example`).
- [`Papers/arxiv-2509.01240/RedundancySerialization.lean`](Papers/arxiv_2509_01240/RedundancySerialization.lean) — Section 3.3 redundancy recurrence bounds (`dcRedundancyBits_le`: $|{\rm Re}(n)| \le n(6 + \log_2 m)$ for all $m, n \ge 1$, and sharpened `dcRedundancyBits_le_tight` for $n \ge 16$) and lossless prefix-free bit serialization/deserialization (`encodeDCHistory`, `decodeDCHistory`).
- [`Papers/arxiv-2509.01240/MainTheorem.lean`](Papers/arxiv_2509_01240/MainTheorem.lean) — Slot-capacity verification (`dcRedundancyBits_le_slotCapacity`), interleaved redundancy array $C$ (`encodeRedundancyArray`, `decodeRedundancyArray`), full 2D encoder/decoder (`encode2D`, `decode2D`, `isBoundedWeightEncoder2D_encode2D`), and **Theorem 1** (`capacity2D_eq_capacity1D_and_capacityApproaching`).
- [`Papers/arxiv-2509.01240/ExamplesAndErrata.lean`](Papers/arxiv_2509_01240/ExamplesAndErrata.lean) — Remark 1 / Section 2.2 analysis for $f(n) = n/2 - \log_2 n$ (`redundancyRows_half_sub_log_isBigO`, `nguyen_divisibility_lower_bound`, `remark1_half_sub_log_n128_comparison`), concrete polarity-bit instantiation of Theorem 1 (`theorem1_concrete_half_sub_log_example`), and formal counterexamples for `## Formalization Notes`.

## Paper-to-Lean Correspondence

| Paper Location (`arXiv:2509.01240v1`) | Mathematical Item | Lean Declaration(s) |
| --- | --- | --- |
| `2.tex` lines 8–20, Definition 1 | Concatenation, complement, $\mathrm{Swap}_t$ | `seqConcat`, `bitComplement`, `swapPrefix` (`Defs.lean`) |
| `2.tex` lines 22–26 | $O, o, \Omega, \omega$ on $\mathbb{N} \to \mathbb{R}$ | `IsBigOSeq`, `IsLittleOSeq`, `IsBigOmegaSeq`, `IsLittleOmegaSeq` (`Defs.lean`) |
| `2.tex` lines 29–50, Definitions 2–3 | $\mathcal{B}_{1\mathrm{D}}(n; f)$, $\mathcal{B}(n; f)$, $\mathbf{c}_f, \mathbf{cap}_f$, encoders | `IsBoundedWeightSeq`, `boundedWeightArraySet`, `capacity1D`, `capacity2D`, `IsBoundedWeightEncoder1D`, `IsBoundedWeightEncoder2D`, `IsCapacityApproaching2D` (`Defs.lean`) |
| `2.tex` Eq. (3), `3.tex` line 8 | $c = \lceil n/f(n)\rceil\lceil\log_2 n + 6\rceil$, $m = n - c$ | `redundancyRows`, `payloadRows` (`Defs.lean`) |
| `3.tex` lines 62–64, Lemma 1 | Prefix-swap discrete IVT | `exists_hammingNorm_swapPrefix_eq` (`SwapLemmas.lean`) |
| `3.tex` lines 67–88, Lemma 2 | Minimal-index prefix-swap & bit flip | `exists_minimal_swapPrefix_ceil`, `exists_minimal_swapPrefix_floor`, `exists_balanceEqualSubarrays` (`SwapLemmas.lean`) |
| `3.tex` lines 91–170, Figure 2 | Divide-and-conquer balancing & Fig. 2 | `DCHistory`, `dcUnbalance`, `exists_dcBalance`, `figure2_worked_example` (`DivideAndConquer.lean`) |
| `3.tex` lines 171–180 | $|{\rm Re}(n)| \le n(6 + \log_2 m)$ & encoding of indices | `dcRedundancyBits_le`, `dcRedundancyBits_le_tight`, `encodeDCHistory`, `decodeDCHistory` (`RedundancySerialization.lean`) |
| `3.tex` lines 191–209 | Interleaved redundancy array $C$ & $(B; C)$ | `dcRedundancyBits_le_slotCapacity`, `encodeRedundancyArray`, `decodeRedundancyArray`, `encode2D`, `decode2D`, `isBoundedWeightEncoder2D_encode2D` (`MainTheorem.lean`) |
| `3.tex` lines 215–229, Theorem 1 | 2D capacity-approaching & $\mathbf{cap}_f = \mathbf{c}_f$ | `capacity2D_eq_capacity1D_and_capacityApproaching` (`MainTheorem.lean`), `theorem1_concrete_half_sub_log_example` (`ExamplesAndErrata.lean`) |
| `2.tex` lines 130–152, `3.tex` lines 237–239, Remark 1 | Removal of $cf(n)/n \in \mathbb{N}$ ($n/2 - \log_2 n$) | `redundancyRows_half_sub_log_isBigO`, `nguyen_divisibility_lower_bound`, `remark1_half_sub_log_n128_comparison` (`ExamplesAndErrata.lean`) |

## Scope & Verification

All definitions, lemmas, Theorem 1, Remark 1, and concrete instantiations compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib and TauCeti carriers (`ZMod 2`, `Fin n → ZMod 2`, `Matrix (Fin m) (Fin n) (ZMod 2)`, `hammingNorm`, `Real.logb`, `Nat.clog`, `Filter.Tendsto`, `limUnder`). Two minor indexing and inequality details in `3.tex` (lines 191–202) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

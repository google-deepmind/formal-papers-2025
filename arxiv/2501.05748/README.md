# From Bit to Block: Decoding on Erasure Channels (`arXiv:2501.05748v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Henry D. Pfister, Oscar Sprumont, and Gilles Zémor, *From Bit to Block: Decoding on Erasure Channels* (`arXiv:2501.05748v2`).

## Source & Attribution

- **Title**: *From Bit to Block: Decoding on Erasure Channels*
- **Author(s)**: Henry D. Pfister, Oscar Sprumont, Gilles Zémor
- **Copyright**: Copyright © 2025 Henry D. Pfister, Oscar Sprumont, Gilles Zémor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.05748 (`arXiv:2501.05748v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization compiles **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems. All four cited preliminary theorems (the Kudekar–Kumar–Mondelli–Pfister–Şaşoğlu–Urbanke 2-transitive bit-erasure decay bound, Wei's generalized Hamming weight theorem for binary Reed–Muller codes, the Margulis–Russo downward-boundary derivative formula, and Tillich–Zémor's boundary-weight bound) are proved from first principles in `PaperLib` under standard Lean axioms.

Every compiled definition, lemma, theorem, corollary, and quantitative remark in `main.tex` (`arXiv:2501.05748v2`) is formalized. As detailed in [Formalization Notes](#formalization-notes), the compiled source defines the half-threshold $p^*$ intrinsically via $\Pr_{x \sim p^*}[i \in \mathrm{supp}(S_C(x))] = 1/2$ (and writes $1 \in S_C(x)$ in Theorem 8), under which the literal statements of Theorem 2, Theorem 8, and Theorem 11 fail for high-rate doubly transitive codes (`not_bitcapacity_intrinsic`, `not_thm2transitive_intrinsic`, `not_rmcapacity_intrinsic`). Replacing the intrinsic threshold with the intended **extrinsic** bit-erasure half-threshold `IsExtrinsicBitHalfThreshold` repairs all three results (`bitcapacity_extrinsic`, `thm2transitive_extrinsic`, `rmcapacity_extrinsic`), and all downstream theorems are proved in full.

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2501_05748`)

- [Papers/arxiv_2501_05748.lean](Papers/arxiv_2501_05748/) — Root entry point re-exporting all six paper modules.
- [Defs.lean](Papers/arxiv_2501_05748/Defs.lean) — Covered subcodes `coveredSubcode`, block-erasure events `blockErasureEvent`, dimension-threshold probabilities `erasureDimProb`, inverse threshold curves `invThreshold`, intrinsic/extrinsic half-threshold predicates `IsIntrinsicBitHalfThreshold` and `IsExtrinsicBitHalfThreshold`, minimum generalized Hamming weight ratio `minGhwRatio`, and clamped shifts `shiftUnitInterval`.
- [GeneralCodes.lean](Papers/arxiv_2501_05748/GeneralCodes.lean) — Paper-level statements of the four known results, the inverse-threshold gap theorem `straightshot`, the general bit-to-block theorems `bittoblock` and `bittoblock_of_lt_one`, the repaired doubly transitive theorem `thm2transitive_extrinsic`, and the concrete witness `exists_generalCodes_spc_witness` on `[16, 15, 2]_2`.
- [ReedMuller.lean](Papers/arxiv_2501_05748/ReedMuller.lean) — Wei's optimal prefix-subcode characterization `wei_rm_prefix_subcode_optimal`, quadratic binary-entropy bounds, prefix-subcode support and dimension bounds `rmbounds`, generalized Hamming weight ratio asymptotics `ratiorm`, and near-half-rate Reed–Muller dimension bounds (`dim_reedMullerCode_ge_of_near_half`, `card_sub_dim_reedMullerCode_le`).
- [ReedMullerCapacity.lean](Papers/arxiv_2501_05748/ReedMullerCapacity.lean) — Repaired Reed–Muller block-erasure capacity theorem `rmcapacity_extrinsic`, weaker bit-decay remark bounds (`rm_ghw_ratio_ge_pow_ten`, `rmcapacity_of_weaker_bit_decay`), extrinsic threshold existence `exists_extrinsicBitHalfThreshold_reedMullerCode`, and concrete `RM(4, 2)` witness `exists_rm_extrinsic_capacity_witness`.
- [Counterexamples.lean](Papers/arxiv_2501_05748/Counterexamples.lean) — Exact single-parity-check intrinsic/extrinsic bit-erasure probabilities, literal refutation `not_bitcapacity_intrinsic` on `SPC(1024)`, rank-nullity/Markov lower bounds on block-erasure probability, and standing-hypothesis non-vacuity witness `exists_standing_hypotheses_witness`.
- [ReedMullerCounterexamples.lean](Papers/arxiv_2501_05748/ReedMullerCounterexamples.lean) — Literal refutations `not_thm2transitive_intrinsic` and `not_rmcapacity_intrinsic` for high-rate near-half-degree binary Reed–Muller codes.

### Reusable `PaperLib` Infrastructure

- `PaperLib.Probability.Percolation.TransitiveSharpThreshold` — Downward boundary size `downBoundarySize`, minimal positive boundary size `minPosDownBoundarySize`, Margulis–Russo boundary derivative identities, uniform $p$-biased log-Sobolev inequality, Rossignol–Talagrand martingale inequality, and transitive sharp threshold decay.
- `PaperLib.InformationTheory.GeneralizedHammingWeight.ErasureBoundary` — Unit-interval inverse-curve layer-cake identity, erasure subcodes `TauCeti.LinearCode.erasureSubcode`, dimension/bit/extrinsic erasure events, Tillich–Zémor boundary-weight bound, inverse-threshold area gap inequality, and 2-transitive bit-erasure decay.
- `PaperLib.InformationTheory.Coding.ReedMuller.GeneralizedHammingWeight` — Exact binary Reed–Muller dimension formula, Wei's recursive dimension bound `weiMaxDim` with duality and Plotkin superadditivity, prefix subcodes `ReedMuller.reedMullerPrefixSubcode` achieving $d_{\dim S_t}(\mathsf{RM}(n, d)) = 2^{n - t}$, and 2-transitivity of `affineGeneralLinearGroup` inside `permutationAut` for $q$-ary Reed–Muller codes.

## Source-to-Lean Correspondence

| Compiled TeX Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1 (Informal, L174–183) | `bittoblock`, `bittoblock_of_lt_one` | Formalized via Theorem 7 |
| Section 2 definitions (`S_C(x)`, `g_r`, `f_r`, `θ_r`, `supp`, `d_r`, `dim RM(n, d)`, L190–267) | `coveredSubcode`, `blockErasureEvent`, `erasureDimIndicator`, `erasureDimProb`, `invThreshold`, `minGhwRatio`, `ReedMuller.finrank_reedMullerCode_zmod_two` | Exact canonical formalization |
| Theorem 2 (Known Result, L273–279) | `bitcapacity_extrinsic` (repaired); `exists_counterexample_bitcapacity_intrinsic`, `not_bitcapacity_intrinsic` (literal refutation) | Repaired + literal disproof ([Formalization Notes](#formalization-notes)) |
| Theorem 3 (Known Result, L283–287) | `wei_rm_prefix_subcode_optimal` | Proved under standard Lean axioms |
| Lemma 4 (Margulis–Russo Lemma, L301–306) | `margulis_russo_lemma` | Proved with explicit `0 < p` guard for `1 / p` |
| Lemma 5 (Known Result, L311–320) | `erasure_tillich_zemor` | Proved under standard Lean axioms |
| Theorem 6 (L350–355) | `straightshot` | Proved for `1 ≤ N₀ ≤ dim C` |
| Theorem 7 (L406–419) | `bittoblock`, `bittoblock_of_lt_one` | Proved (covers both `1 ≤ ⌊√δ N⌋` and `√δ N < 1`) |
| Theorem 8 (L464–473) | `thm2transitive_extrinsic` (repaired); `not_thm2transitive_intrinsic` (literal refutation) | Repaired + literal disproof ([Formalization Notes](#formalization-notes)) |
| Lemma 9 (L499–507) | `rmbounds` | Proved with explicit `1 ≤ n` guard |
| Corollary 10 (L531–537) | `ratiorm` | Proved with `1 ≤ r ≤ dim RM(n, d)` guard |
| Theorem 11 (L570–576) | `rmcapacity_extrinsic` (repaired); `not_rmcapacity_intrinsic` (literal refutation) | Repaired + literal disproof ([Formalization Notes](#formalization-notes)) |
| Remark 1 (L653–655) | Prose discussion citing Tillich–Zémor | Qualitative remark |
| Remark 2 (L658–663) | `rm_ghw_ratio_ge_pow_ten`, `rmcapacity_of_weaker_bit_decay` | Proved under standard Lean axioms |

## Formalization Notes

- **Block-erasure event (`c ≠ 0`)**: While the display formulas in Theorem 7 (`main.tex:417`), Theorem 8 (`main.tex:471`), and Theorem 11 (`main.tex:573`) write `\exists c \in C : x \succ c`, Section 2 (`main.tex:236, 240, 248`) and the proof of Theorem 7 (`main.tex:459`) specify that non-recoverability is `S_C(x) ≠ {0}` (equivalently `dim S_C(x) ≥ 1`, i.e., covering a nonzero codeword `c ≠ 0`). `blockErasureEvent C` captures this intended event and satisfies `blockErasureEvent C = C.erasureDimEvent 1` (`blockErasureEvent_eq_erasureDimEvent_one`).
- **Clamped erasure parameters and domain guards**: `shiftUnitInterval p hs` defines `max 0 (p - s)` inside `unitInterval` (where `prob_blockErasureEvent_zero` shows the block-erasure probability vanishes at `0`). In `margulis_russo_lemma` (Lemma 4), the identity `(p : ℝ) * deriv ... = ∫ h_g dℙ_p` holds for all `p ∈ [0, 1]` and `deriv ... = (1 / p) * ∫ h_g dℙ_p` carries the explicit `0 < (p : ℝ)` guard. In `rmbounds` (Lemma 9), `1 ≤ n` guards division by `n`; in `ratiorm` (Corollary 10), `1 ≤ r ≤ dim RM(n, d)` restricts `r` to the positive-weight generalized Hamming weight range.
- **Logarithm convention**: Matching `main.tex:213`, `log X` denotes base-2 logarithm `Real.logb 2 X` and `ln X` denotes natural logarithm `Real.log X`.

This section records statement discrepancies identified in Henry D. Pfister, Oscar Sprumont, and Gilles Zémor, *From Bit to Block: Decoding on Erasure Channels* (`arXiv:2501.05748v2`, `main.tex`), together with Lean 4 counterexample theorems and repaired statements verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Intrinsic vs. Extrinsic Bit-Erasure Half-Threshold `p^*`

- **Affected source locations (`arXiv:2501.05748v2`)**:
  - Theorem 2 (`main.tex:273-279`)
  - Theorem 8 (`main.tex:464-473`, which also writes `1 \in S_C(x)` instead of `1 \in \mathrm{supp}(S_C(x))` at `main.tex:465`)
  - Theorem 11 (`main.tex:570-576`)

### Discrepancy

The compiled manuscript defines the bit-erasure half-threshold `p* ∈ [0, 1]` *intrinsically* by requiring

$$\Pr_{x \sim p^*}\bigl[i \in \mathrm{supp}(S_C(x))\bigr] = \frac{1}{2},$$

including the erasure of coordinate `i` itself (and writes `1 ∈ S_C(x)` at `main.tex:465`). Because erasing coordinate `i` with probability `p` is independent of the remaining coordinates `ι \ {i}`, the intrinsic bit-erasure probability factors as

$$\Pr_{x \sim p}\bigl[i \in \mathrm{supp}(S_C(x))\bigr] = p \cdot \Pr_{x' \sim p}\bigl[i \in \mathrm{supp}(S_C(x' \cup \{i\}))\bigr] \le p,$$

which forces `1 / 2 ≤ p*` for every linear code (`half_le_of_isIntrinsicBitHalfThreshold`). Consequently, for high-rate doubly transitive codes (whose extrinsic recovery threshold is close to `1 - R < 1 / 2`), the intrinsic erasure probability at `p ∈ (1 - R, 1 / 2)` stays roughly `p`, whereas the exponential bound `exp(-(p* - p) * log₂(N - 1))` tends to `0` as `N → ∞` and the block-erasure probability stays bounded away from `0`:

1. **Counterexample to literal Theorem 2 (`main.tex:273-279`)**: The `[1024, 1023, 2]_2` single-parity-check code `TauCeti.singleParityCheckCode (ZMod 2) (Fin 1024)` is nontrivial, proper, and has 2-transitive permutation automorphism group. Its intrinsic half-threshold satisfies `p* ≥ 1 / 2`, yet at `p = 1 / 4` we have `Pr_{x ~ 1/4}[0 ∈ supp(S_C(x))] = 1/4 * (1 - (3/4)^1023) > 1 / 7 > exp(-(p* - 1/4) * log₂ 1023)`.
2. **Counterexample to literal Theorem 8 (`main.tex:464-473`)**: For all sufficiently large `n` and near-half-degree binary Reed–Muller codes `C = RM(n, ⌊n/2 + √(n log₂ n)⌋)` of dimension at least `(7 / 8) * 2^n`, the intrinsic half-threshold satisfies `p* ≥ 1 / 2`. At `p = 1 / 3`, all standing hypotheses hold (with `N = 2^n ≥ 10`, `2`-transitivity, `p ≤ p*`, and `N * exp(-(p* - p)/2 * log₂(N - 1)) ≤ dim C`), while `shift ≤ 1 / 12` and Markov's rank-nullity inequality yield block-erasure probability at least `1 / 7 > shift + exp(-(p* - p)/2 * log₂(N - 1))`.
3. **Counterexample to literal Theorem 11 (`main.tex:570-576`)**: For all sufficiently large `n` and `d = ⌊n/2 + √(n log₂ n)⌋ ∈ [n/2 - √(n log₂ n), n/2 + √(n log₂ n)]` with `ε = 1 / 4 ≥ 20 √(log₂ n / n)`, the intrinsic half-threshold satisfies `p* - ε ≥ 1 / 4`, so the block-erasure probability is at least `1 / 7 > 2 ^ (-(ε² n / 100))`.

### Formal Counterexample Theorems (Standard Lean Axioms)

- Non-vacuity witness for standing hypotheses (`SPC(1024)` and `RM(5, 3)`): `Papers.arxiv_2501_05748.exists_standing_hypotheses_witness` ([Counterexamples.lean](Papers/arxiv_2501_05748/Counterexamples.lean)).
- Refutation of literal Theorem 2: `Papers.arxiv_2501_05748.exists_counterexample_bitcapacity_intrinsic` and `Papers.arxiv_2501_05748.not_bitcapacity_intrinsic` ([Counterexamples.lean](Papers/arxiv_2501_05748/Counterexamples.lean)).
- Refutation of literal Theorem 8: `Papers.arxiv_2501_05748.eventually_counterexample_thm2transitive_intrinsic`, `Papers.arxiv_2501_05748.exists_counterexample_thm2transitive_intrinsic`, and `Papers.arxiv_2501_05748.not_thm2transitive_intrinsic` ([ReedMullerCounterexamples.lean](Papers/arxiv_2501_05748/ReedMullerCounterexamples.lean)).
- Refutation of literal Theorem 11: `Papers.arxiv_2501_05748.exists_counterexample_rmcapacity_intrinsic` and `Papers.arxiv_2501_05748.not_rmcapacity_intrinsic` ([ReedMullerCounterexamples.lean](Papers/arxiv_2501_05748/ReedMullerCounterexamples.lean)).

### Sharp Repair

Kudekar, Kumar, Mondelli, Pfister, Şaşoğlu, and Urbanke (*IEEE Trans. Inform. Theory*, 2017, Lemma 34 and Theorem 19) characterize the bit-MAP decoding threshold `p*` via the **extrinsic** bit-erasure event (equivalently conditioning on `x_i = 1`, i.e., `i ∈ supp(S_C(x ∪ {i}))`):

$$\Pr_{x \sim p^*}\bigl[i \in \mathrm{supp}\bigl(S_C(x \cup \{i\})\bigr)\bigr] = \frac{1}{2}$$

(`IsExtrinsicBitHalfThreshold C i₀ pStar`). Because `Pr_{x ~ p}[i ∈ supp(S_C(x))] = p * Pr_{x ~ p}[i ∈ supp(S_C(x ∪ {i}))] ≤ Pr_{x ~ p}[i ∈ supp(S_C(x ∪ {i}))]`, exponential decay of the extrinsic probability below the extrinsic half-threshold immediately implies the same bound for the intrinsic bit-erasure probability, completely repairing all three theorems (`Papers.arxiv_2501_05748.bitcapacity_extrinsic`, `Papers.arxiv_2501_05748.thm2transitive_extrinsic`, and `Papers.arxiv_2501_05748.rmcapacity_extrinsic`) with all downstream results proved in full.

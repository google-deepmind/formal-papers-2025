# Testing Suffixient Sets (`arXiv:2506.08225`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Davide Cenzato, Francisco Olivares, and Nicola Prezza,
*"Testing Suffixient Sets"* (`arXiv:2506.08225`), proving every compiled definition, observation,
lemma, corollary, and linear-time/linear-space algorithm from `main.tex`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero megatheorem axioms.

Seven minor indexing, sentinel, and precondition discrepancies in the source preprint are documented
in [Formalization Notes](#formalization-notes) with public compiling counterexample theorems under
standard Lean axioms together with the corresponding repairs used across all downstream proofs.

## Source & Attribution

- **Title**: *Testing Suffixient Sets*
- **Author(s)**: Davide Cenzato, Francisco Olivares, Nicola Prezza
- **Copyright**: Copyright © 2025 Davide Cenzato, Francisco Olivares, Nicola Prezza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08225 (`arXiv:2506.08225v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

This formalization directly reuses the following upstream `Cslib` and `CslibFrontier` components
(in addition to `Mathlib`):

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`, `LawfulMonad`):
  instantiated with the resource monoid `Papers.arxiv_2506_08225.ResourceCost` tracking both
  step count (`time`) and allocated memory words (`words`).
- `Cslib.Algorithms.Lean.SuffixArray` (`IsSuffixArray`, `suffixArray`, `lcpArray`, `rankArray`,
  `kasaiLoop`, `kasaiArray`, `isSuffixArray_suffixArray`, `IsSuffixArray.unique`,
  `kasaiArray_toList`, `size_rankArray`, `getElem!_rankArray`): canonical suffix-array, inverse
  rank-array, and Kasai LCP definitions and uniqueness theorems.
- `Cslib.Algorithms.Lean.BurrowsWheeler` (`bwtLast`): canonical Burrows–Wheeler transform,
  connected to the paper's reversed BWT by `Papers.arxiv_2506_08225.bwtRev_eq_bwtLast_reverse`.
- `CslibFrontier.Foundations.Data.List.CommonPrefix` (`List.lcpLen` and its prefix/monotonicity
  lemmas): used directly to define `lcsLen` and `lcs` on reversed strings.

## Main Formalized Results

All public declarations live in `namespace Papers.arxiv_2506_08225` (with internal DC3 helper
subroutines in `namespace Papers.arxiv_2506_08225.DC3`) across the modules under
`Papers/arxiv_2506_08225/` (following the `SLPR`/`SBPR`/`SAPR` formulation in `main.tex`).
Zero-based indices `0 ≤ i < n` correspond to the paper's
one-based indices `1 ≤ i ≤ n`, with `T[0]` representing the unique smallest leading sentinel `$`.

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2506_08225` | Summary |
| :--- | :--- | :--- |
| §2 Preliminaries (`main.tex:144–155`, App. A `448–460`) | `IsValidText`, `EffectiveAlphabet`, `slice`, `lcsLen`, `lcs`, `IsRightMaximal`, `IsCRightExtension`, `IsRightExtension`, `saRev`, `lcpRev`, `bwtRev`, `bwtRev_eq_bwtLast_reverse`, `textPos`, `bwtPos`, `psv`, `nsv`, `box`, `psvRev`, `nsvRev`, `boxRev`, `IsRunBreak`, `IsCRunBreak` | Canonical string-indexing preliminaries, valid sentinel-prefixed texts, effective integer alphabets `Fin σ`, and BWT/SA/LCP/PSV/NSV/box APIs. |
| Problem 1 (`main.tex:129–131`) | `IsSuffixient`, `algQuadraticM`, `algLinearM` | Sufficiency decision problem, solved in `O(n²)` and `O(n)` time and `O(n)` words. |
| Problem 2 (`main.tex:134–136`) | `IsMinSuffixient`, `algCardinalityM`, `algMinSufficiencyM` | Minimum-cardinality sufficiency decision problem, solved in `O(n)` time and `O(n)` words. |
| Definition 1 (`main.tex:160–162`) | `IsSuffixient`, `isSuffixient_iff` | Every one-character right-extension of a right-maximal substring suffixes `T[1..x]` for some `x ∈ S`. |
| Definition 2 (`main.tex:168–170`) | `IsSupermaximalExtension`, `isSupermaximalExtension_iff`, `supermaximalExtensions` | Right-extensions that are not proper suffixes of any other right-extension. |
| Definition 3 (`main.tex:174–176`) | `InSmallestSuffixient`, `smallestSuffixientSet`, `smallestSuffixientSet_isMinSuffixient`, `isMinSuffixient_iff_card_eq_supermaximal` | Smallest suffixient set induced by any total order `<_t`, proved to attain minimum cardinality `χ`. |
| Observation 1 (`main.tex:183–185`) | `obs_run_break_right_ext`, `obs_run_break_sentinel`, `isSuffixient_iff_run_breaks` | Every right-extension is covered by a `c`-run break in `BWT_r` (with sentinel `$` handled explicitly). |
| Definitions 4–5 (`main.tex:195–202`) | `IsABelow`, `IsBAbove` | Distance to the nearest left (`a`-below) and right (`b`-above) run break in `BWT_r`. |
| Lemma 1 (`main.tex:207–211`) | `lem_rm_from_left_aBelow`, `lem_rm_from_left_bAbove` | Exact `lcs` characterization via `argmin LCP_r` on `[i - a, i]` and `[j + 1, j + b + 1]` (for `x ≠ 0`). |
| Observation 2 (`main.tex:221–223`) | `obs_right_max_from_left` | Run breaks strictly left of `i - a` cannot yield a longer common suffix with `T[1..x]`. |
| Observation 3 (`main.tex:230–232`) | `obs_right_max_from_right` | Run breaks strictly right of `i + b + 1` cannot yield a longer common suffix with `T[1..x]`. |
| Definitions 6–7 (`SBPR`, `SAPR`, `SLPR`, `main.tex:240–254`) | `sbpr`, `sapr`, `slpr`, `maxArgmin`, `maxArgmaxPair` | Formal definitions of the `SBPR`, `SAPR`, and `SLPR` arrays. |
| Corollary 1 (`main.tex:246–248`) | `corollary_slpr` | `T[x - LCP_r[j]..x]` at `j = SLPR[bwt(x)]` is the longest right-extension suffixing `T[1..x]` (for `x ≠ 0`). |
| Algorithm 1 (`main.tex:266–289`) | `algSlprM`, `getElem_algSlprM`, `time_algSlprM_le`, `words_algSlprM` | Repaired 3-pass linear-time computation of `SLPR` (`≤ 6n + 3` steps, `3n + 3` words). |
| Linear preprocessing (`main.tex:329, 344–349, 412–417`) | `dc3M`, `saRevM`, `preprocM`, `time_preprocM_le`, `words_preprocM_le` | End-to-end verified Kärkkäinen–Sanders DC3 suffix array (`dc3M`), Kasai LCP, `BWT_r`, monotone-stack `PSV`/`NSV`, and `SLPR` (`≤ 145n + 8σ + 16` steps, `≤ 107n + 4σ + 16` words). |
| Lemma 2 (`main.tex:295–297`) | `lem_rm_suffixes_slpr`, `lem_rm_suffixes_slpr_sentinel`, `isSuffixient_iff_forall_run_break_box` | `O(1)`-time box test for right-extension suffixing, yielding the full run-break box characterization of `IsSuffixient`. |
| §4.2 Quadratic algorithm (`main.tex:308`) | `algQuadraticM`, `algQuadraticM_iff`, `time_algQuadraticM_le`, `words_algQuadraticM_le` | Baseline Problem 1 test (`≤ 2n² + 154n + 16` steps, `≤ 111n + 16` words). |
| Lemma 3 (`main.tex:315–317`) | `lem_not_in_box`, `box_inter_nonempty_iff_mem`, `box_inter_nonempty_iff_psv_lt_nsv` | Outside-of-box monotonicity and box laminarity (`box u ∩ box v` nonempty iff `psv v < nsv u` for `u ≤ v`). |
| Algorithm 2 & Lemma 4 (`main.tex:334–367`) | `algLinearM`, `algLinearM_iff`, `time_algLinearM_le`, `words_algLinearM_le` | Linear-time Problem 1 solver (`≤ 167n + 20` steps, `≤ 119n + 20` words on effective alphabets with duplicate-free input list). |
| Lemma 5 (`main.tex:375–377`) | `lem_def_smallest_suffixient` | Full `↔` characterization of `IsMinSuffixient` for suffixient sets via pairwise disjointness of `boxRev (slpr (bwtPos x))` within each character class. |
| Algorithm 3 & Lemma 6 (`main.tex:392–427`) | `algCardinalityM`, `algCardinalityM_iff`, `time_algCardinalityM_le`, `words_algCardinalityM_le`, `algMinSufficiencyM`, `algMinSufficiencyM_iff`, `time_algMinSufficiencyM_le`, `words_algMinSufficiencyM_le` | Algorithm 3 decides `IsMinSuffixient` on suffixient inputs (`≤ 165n + 20` steps, `≤ 119n + 20` words); composing Algorithms 2 and 3 (`algMinSufficiencyM`) solves Problem 2 on arbitrary sets (`≤ 332n + 40` steps, `≤ 238n + 40` words). |
| Concrete witnesses & source notes | `witness_textDollarAB`, `witness_textDollarBACA`, `counterexample_*` | Non-degenerate joint-hypothesis witnesses and seven compiling counterexample theorems under standard Lean axioms. |

## Module Structure

- `Papers/arxiv_2506_08225/Defs.lean` — Texts, effective alphabets, substrings, `lcs`, right-maximality, Definitions 1–3, `saRev`/`lcpRev`/`bwtRev`, `textPos`/`bwtPos`, `psv`/`nsv`/`box`, and run breaks.
- `Papers/arxiv_2506_08225/SuffixientTheory.lean` — `bwtRev_eq_bwtLast_reverse`, Observation 1, supermaximal-extension characterization, and minimality of `smallestSuffixientSet`.
- `Papers/arxiv_2506_08225/SlprBasic.lean` — `IsABelow`, `IsBAbove`, `sbpr`, `sapr`, `slpr`, Lemma 1, Observations 2–3, and Corollary 1.
- `Papers/arxiv_2506_08225/SlprBoxes.lean` — Lemma 2, box characterization of suffixient sets, Lemma 3, box laminarity, `SLPR` monotonicity, and Lemma 5.
- `Papers/arxiv_2506_08225/LinearPreproc.lean` — `ResourceCost` monoid on `TimeM` and linear-time/linear-space counting sort, bucket grouping, rank array, `bwtRevM`, `kasaiM`, `psvArrayM`, and `nsvArrayM`.
- `Papers/arxiv_2506_08225/DC3Helpers.lean` — Verified subroutines for Kärkkäinen–Sanders DC3 suffix sorting.
- `Papers/arxiv_2506_08225/LinearSA.lean` — Full verified linear-time, linear-space DC3 suffix array (`dc3M` and `saRevM`).
- `Papers/arxiv_2506_08225/AlgSlpr.lean` — Repaired Algorithm 1 (`algSlprM`), combined preprocessing (`preprocM`), and the `O(n²)` baseline algorithm (`algQuadraticM`).
- `Papers/arxiv_2506_08225/Algorithms.lean` — Shared bucket construction (`buildBucketsM`), Algorithm 2 (`algLinearM`), Algorithm 3 (`algCardinalityM`), and combined Problem 2 solver (`algMinSufficiencyM`).
- `Papers/arxiv_2506_08225/NotesAndWitnesses.lean` — Concrete verified texts (`$ab`, `$aa`, `$baca`, `$abaab`), non-degenerate joint-hypothesis witnesses, and seven compiling counterexample theorems.

## Formalization Notes

During formalization of `arXiv:2506.08225`, seven minor indexing, sentinel, and precondition
discrepancies were found in the compiled text of `main.tex`. Each
is repairable and verified below by a public compiling counterexample theorem in
`Papers/arxiv_2506_08225/NotesAndWitnesses.lean` under standard Lean axioms (paired with the
non-degenerate joint-hypothesis witnesses `Papers.arxiv_2506_08225.witness_textDollarAB` and
`Papers.arxiv_2506_08225.witness_textDollarBACA`).

1. **Sentinel value of `NSV` (`main.tex:148`, `arXiv:2506.08225`)**:
   Section 2 (`main.tex:148`) writes $\mathrm{NSV}(\mathcal{A})[i] = \min(\{j \mid j > i, \mathcal{A}[j] < \mathcal{A}[i]\} \cup \{|\mathcal{A}|\})$, whereas the box formula $\mathrm{box}(i) = [\mathrm{PSV}[i] + 1, \mathrm{NSV}[i] - 1]$ (`main.tex:150`) and Figure 2's $\mathrm{NSV}[20] = 21$ (`main.tex:403`) require the out-of-range sentinel $|\mathcal{A}| + 1$ (`l.length` in `0`-based indexing). On `$ab` (`n = 3`), the literal formula sets $\mathrm{NSV}[2] = 2$ (`0`-based), excluding index `2` from $\mathrm{box}(2)$.
   - **Witness**: `Papers.arxiv_2506_08225.counterexample_nsv_sentinel_main_148`.
   - **Repair**: `nsv` uses sentinel `l.length` (`1`-based `|A| + 1`).

2. **Appendix A `BWT` wrap-around branch (`main.tex:458`, `arXiv:2506.08225`)**:
   Appendix A (`main.tex:458`) writes $\mathrm{BWT}(T)[i] = T[\mathrm{SA}[i] - 1]$ if $i \in [2, n]$ and $T[n]$ otherwise, branching on the rank $i$ rather than on whether $\mathrm{SA}[i] > 1$. On the reversed text `ba$` of `$ab`, `SA(ba$) = [3, 2, 1]` (`1`-based), so the literal formula puts `$` at `i = 1` instead of `a`, and indexes out of bounds at `i = 3`.
   - **Witness**: `Papers.arxiv_2506_08225.counterexample_bwt_formula_main_458`.
   - **Repair**: `bwtRev` branches on `saRev T[i] > 0` (equivalently `1`-based `SA[i] > 1`) and matches `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast T.reverse` (`bwtRev_eq_bwtLast_reverse`).

3. **Formulas for `text(i)` and `bwt(x)` (`main.tex:150, 329, 350, 418`, `arXiv:2506.08225`)**:
   Section 2 (`main.tex:150`) states $\mathrm{text}(i) = n - \mathrm{SA}_r[i] + 1$ and $\mathrm{bwt}(x) = \mathrm{SA}_r^{-1}[n + 1 - x]$ (repeated in Algorithms 2 and 3 at `main.tex:350, 418`). Because $\mathrm{BWT}_r[i]$ is the character immediately preceding suffix $\mathrm{SA}_r[i]$ in $T^{\mathrm{rev}}$, it corresponds to position $n - \mathrm{SA}_r[i] + 2$ in $T$ when $\mathrm{SA}_r[i] > 1$ and position $1$ when $\mathrm{SA}_r[i] = 1$. On `$ab`, the literal formula gives $T[\mathrm{text}_{\mathrm{lit}}(0)] = \$ \neq a = \mathrm{BWT}_r[0]$.
   - **Witness**: `Papers.arxiv_2506_08225.counterexample_text_bwt_formula_main_150`.
   - **Repair**: `textPos` and `bwtPos` implement the shifted cyclic correspondence so that `T[textPos T i] = bwtRev T[i]` (`getElem_textPos`) and `textPos T (bwtPos T x) = x` (`textPos_bwtPos`) hold for every valid text.

4. **Sentinel position `x = 1` (`0`-based `x = 0`) underflow (`main.tex:184, 208–210, 222, 231, 247, 296`, `arXiv:2506.08225`)**:
   On `$aa`, the sentinel position `x = 1` (`0`-based `0`) has `i = bwt(1) = 3` (`0`-based `2`) and `SLPR[3] = 3` with `LCP_r[3] = 1`, so the substring endpoint $x - \mathrm{LCP}_r[\mathrm{SLPR}[\mathrm{bwt}(x)]] = 1 - 1 = 0$ falls outside $[1, n]$.
   - **Witness**: `Papers.arxiv_2506_08225.counterexample_sentinel_underflow_main_247`.
   - **Repair**: Lemma 1 (`lem_rm_from_left_aBelow`, `lem_rm_from_left_bAbove`), Observations 2–3 (`obs_right_max_from_left`, `obs_right_max_from_right`), and Corollary 1 (`corollary_slpr`) are stated for non-sentinel positions `x.val ≠ 0`; Observation 1 and Lemma 2 pair the non-sentinel case (`obs_run_break_right_ext`, `lem_rm_suffixes_slpr`) with the dedicated sentinel theorems (`obs_run_break_sentinel`, `lem_rm_suffixes_slpr_sentinel`). The full box characterization (`isSuffixient_iff_forall_run_break_box`) and all algorithms remain unconditional for all `S ⊆ [n]`.

5. **Algorithm 1 line 273 assignment (`main.tex:273`, `arXiv:2506.08225`)**:
   In Algorithm 1 (`main.tex:273`), the `if` branch writes `SBPR[i] ← LCP_r[i]` instead of `SBPR[i] ← i`. On `$aa`, this yields `SLPR_lit[2] = 1 ≠ 2 = slpr textDollarAA 2`.
   - **Witness**: `Papers.arxiv_2506_08225.counterexample_alg1_line273_main_273`.
   - **Repair**: `algSlprM` writes index `i` into `SBPR[i]` at every left run break.

6. **Algorithm 1 unguarded `else` branches (`main.tex:276, 283`, `arXiv:2506.08225`)**:
   Even with line 273 fixed, the `else` branches at `main.tex:276` and `main.tex:283` apply $\max\argmin \mathrm{LCP}_r$ inside the first and last BWT runs where the sentinel value `1` (`0`-based `0`) is stored. Whenever an interior position in such a run has $\mathrm{LCP}_r = 0$, $\max\argmin$ overwrites the sentinel with a non-sentinel index. On `$baca`, unguarded line 283 overwrites `SAPR[3]` with `4` instead of `0`, yielding `SLPR_unguarded[3] = 4 ≠ 3 = slpr textDollarBACA 3`.
   - **Witness**: `Papers.arxiv_2506_08225.counterexample_alg1_unguarded_main_283`.
   - **Repair**: `algSlprM` guards both `else` branches with a boolean flag tracking whether a run break has been encountered in that pass, recovering `slpr` identically at all positions (`getElem_algSlprM`).

7. **Missing suffixiency precondition in Lemma 6 (`main.tex:393, 410`, `arXiv:2506.08225`)**:
   Algorithm 3's input specification (`main.tex:410`) requires $\mathcal{S}$ to be a suffixient set (matching Lemma 5 at `main.tex:376`), whereas Lemma 6 (`main.tex:393`) states that Algorithm 3 solves Problem 2 for arbitrary $\mathcal{S} \subseteq [n]$. On `$ab` with `S = ∅`, `algCardinalityM` returns `true` even though `∅` is not suffixient.
   - **Witness**: `Papers.arxiv_2506_08225.counterexample_alg3_empty_main_393`.
   - **Repair**: `algCardinalityM_iff` retains the precondition `IsSuffixient T xs.toFinset` from `main.tex:410`, and `algMinSufficiencyM` composes Algorithm 2 (`algLinearM`) with Algorithm 3 (`algCardinalityM`) to decide `IsMinSuffixient` for arbitrary subsets `S ⊆ [n]` in `O(n)` time and `O(n)` words (`algMinSufficiencyM_iff`, `time_algMinSufficiencyM_le`, `words_algMinSufficiencyM_le`).

# In-Place BWT and Lyndon Array Construction in Constant Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **In-Place BWT and Lyndon Array Construction in Constant Space** by Felipe A. Louza and Arnaud Lefebvre (`arXiv:2512.20869`).

## Source & Attribution

- **Title**: *In-Place BWT and Lyndon Array Construction in Constant Space*
- **Author(s)**: Felipe A. Louza, Arnaud Lefebvre
- **Copyright**: Copyright © 2025 Felipe A. Louza, Arnaud Lefebvre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20869 (`arXiv:2512.20869v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

This package formalizes every mathematical definition, equation, lemma, algorithm, complexity bound, concrete example (Figures 1–3), and the Appendix A `bwt_lyndon_inplace` procedure from `main.tex` under `namespace Papers.arxiv_2512_20869`, reusing upstream `CslibFrontier` carriers directly:

- **Suffix arrays**: `Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray` and `Cslib.Algorithms.Lean.SuffixArray.suffixArray` (re-exported via `Papers.arxiv_2512_20869.IsSuffixArray` and `Papers.arxiv_2512_20869.suffixArray`).
- **Burrows–Wheeler transform**: `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast` (re-exported via `Papers.arxiv_2512_20869.bwtLast` and proved equal to the suffix-array BWT formula in `Papers.arxiv_2512_20869.bwt_eq_bwtLast`).
- **Word-RAM execution model**: `Cslib.WordRAM.Code`, `Cslib.WordRAM.Program`, `Cslib.WordRAM.ExecWithin`, `Cslib.WordRAM.outputList`, and `Cslib.WordRAM.Program.ComputesListInTime` over `Cslib.WordRAM.Basis.standard`.

## Module Overview

| Module | Contents |
|---|---|
| `Papers/arxiv_2512_20869.lean` | Thin public umbrella re-exporting all five submodules |
| `Papers/arxiv_2512_20869/Defs.lean` | Sentineled strings `T ∈ Σ$` (`HasUniqueEndMarker`, `IsSentineled`), `SA`, `ISA`, `BWT`, `bwt_eq_bwtLast`, Lyndon words (`IsLyndon`), Lyndon array (`lyndonLen`, `lyndonArray`), and `NSV` (`nsv`, `laFromIsa`) |
| `Papers/arxiv_2512_20869/LyndonArray.lean` | Equation (1) `LA[i] = NSV(ISA)[i] - i` (`lyndonArray_eq_laFromIsa`), in-place ISA-to-LA overwrite (`nsvOverwrite_inverseSuffixArray`), and prefix-vs-suffix counterexample/repair (`main.tex:246`) |
| `Papers/arxiv_2512_20869/InPlaceBWT.lean` | Section 3 right-to-left in-place BWT recurrence (`bwtStep_correct`, `inPlaceBwt_eq_bwtLast`), Appendix A split-count identity (`rank_zero_cons_eq_bwt_split_count`), and unshifted Step 4 counterexample (`main.tex:311`) |
| `Papers/arxiv_2512_20869/InPlaceBWTLa.lean` | Section 4 Lemma 1 (`lemma_step5_maintains_isa`), local and Appendix A joint algorithms (`bwtLyndonLocal_eq_bwtLast_lyndonArray`, `bwtLyndonAppendix_eq_bwtLast_lyndonArray`), `ISA[i] ≥ s` Step 5 counterexample (`main.tex:396`), unbounded-alphabet constant-space quadratic-time machine (`constSpaceMachine_correct_and_quadratic`), and Figures 1–3 (`figure1_banana_values`, `figure2_and_figure3_banana_step0`) |
| `Papers/arxiv_2512_20869/WordRAM.lean` | Uniform 16-register `Basis.standard` Word-RAM realization (`bwtLyndonCode`, `bwtLyndonProgram`) proving in-place BWT overwrite, Lyndon array output, zero auxiliary memory words outside `[0 .. 2n + 1]`, and `≤ 80 n²` instructions with no alphabet-size dependence (`bwtLyndonCode_exec`, `bwtLyndonProgram_computesListInTime`) |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2512_20869.*`) |
|---|---|
| §2 Sentineled text `T ∈ Σ$` (`main.tex:207-214`) | `HasUniqueEndMarker`, `IsSentineled`, `withSentinel`, `isSentineled_iff_exists_nonempty` |
| §2 Suffix array `SA` (`main.tex:217-220`) | `IsSuffixArray`, `suffixArray` (direct `CslibFrontier` abbrevs) |
| §2 Inverse suffix array `ISA` (`main.tex:221-225`) | `IsInverseSuffixArray`, `inverseSuffixArray`, `isInverseSuffixArray_iff_eq`, `inverseSuffixArray_lt_iff` |
| §2 Burrows–Wheeler transform `BWT` (`main.tex:228-232`) | `bwt`, `bwtLast`, `bwt_eq_bwtLast` |
| §2 Lyndon words and Lyndon array `LA` (`main.tex:237-249`) | `IsLyndon`, `lyndonLen`, `lyndonArray`, `lyndonLen_eq_iff_min_suffix_not_lt` |
| §2 Equation (1) `eq:NSVisa` (`main.tex:251-257`) | `nsv`, `laFromIsa`, `lyndonLen_eq_nsv_sub`, `lyndonArray_eq_laFromIsa` |
| §2 Figure 1 (`BANANA$`, `main.tex:260-291`) | `bananaText`, `figure1_banana_values` |
| §3 In-place BWT (Steps 1–4, `main.tex:296-315`) | `findEndMarker`, `localRank`, `shiftLeftLoop`, `bwtStep`, `bwtStep_correct`, `inPlaceBwt`, `inPlaceBwt_eq_bwt`, `inPlaceBwt_eq_bwtLast` |
| §3–§4 Figures 2–3 (`BANANA$` at `s = 0`, `main.tex:319-374`, `420-465`) | `figure2_and_figure3_banana_step0` |
| §4 Lemma 1 (Step 5 maintains `ISA`, `main.tex:399-415`) | `isaStep5`, `lemma_step5_maintains_isa` |
| §4 Joint BWT + ISA + in-place `ISA → LA` (`main.tex:380-478`) | `bwtLyndonLocal`, `bwtLyndonLocal_correct`, `bwtLyndonLocal_eq_bwtLast_lyndonArray`, `nsvOverwrite`, `nsvOverwrite_inverseSuffixArray` |
| §4–§5 Complexity: `O(n²)` time, `O(1)` extra space, unbounded alphabet (`main.tex:501-515`) | `ConstSpaceState`, `constSpaceMachine_correct_and_quadratic`, `bwtLyndonCode_exec`, `bwtLyndonProgram_computesListInTime`, `bwtLyndonCode_exec_banana` |
| Appendix A `bwt_lyndon_inplace` (`main.tex:554-597`) | `appendixInitLa`, `appendixStep5`, `appendixStep5_maintains_shifted_isa`, `appendixStep`, `appendixStep_eq`, `bwtLyndonAppendix`, `bwtLyndonAppendix_correct`, `bwtLyndonAppendix_eq_bwtLast_lyndonArray`, `bwtLyndonCode`, `bwtLyndonProgram` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2512.20869`), three local statement discrepancies were identified in the compiled preprint text, each straightforwardly repairable in line with the surrounding proofs and Appendix A implementation. For each item, we commit both a public counterexample theorem (on standard Lean axioms) showing why the literal wording fails and a verified proof of the intended version.

1. **Prefix-vs-suffix comparison in the Lyndon array display (`main.tex:246`):** Section 2 writes
   `LA[i] = min { j - i | j > i, T[i, j-1] is not smaller than T[j, n-1] }`.
   When the prefix `T[i, j-1]` is a proper prefix of the suffix `T[j, n-1]`, we have `T[i, j-1] < T[j, n-1]` lexicographically even though the full suffix `T[i, n-1]` is larger than `T[j, n-1]`. As witnessed by `Papers.arxiv_2512_20869.counterexample_literalLaFormula_AA` (on `T = AA$` at `i = 0`, returning `2` instead of `1`) and `Papers.arxiv_2512_20869.counterexample_literalLaFormula_banana` (on `T = BANANA$` at `i = 1`, returning `4` instead of `2`), this literal formula disagrees with `LA`. Replacing `T[i, j-1]` with the suffix `T[i, n-1]` yields the intended characterization matching Equation (1) (`eq:NSVisa`) immediately below, proved in `Papers.arxiv_2512_20869.lyndonLen_eq_iff_min_suffix_not_lt` and `Papers.arxiv_2512_20869.lyndonLen_eq_nsv_sub`.

2. **Global vs. local shift index in Section 3, Step 4 (`main.tex:311`):** Section 3 Step 2 defines `r` as the 0-based local rank of `T_s` among the suffixes `T_s, …, T_{n-1}`, while Step 4 writes `T[s+1, r]` and `T[r]` instead of `T[s+1, s+r]` and `T[s+r]`. The two expressions coincide at `s = 0` (Figure 2) and in Appendix A (where `r` is initialized to `s`), but differ for `s > 0` when `s + r` is needed: `Papers.arxiv_2512_20869.counterexample_step4_unshifted_banana` witnesses that the unshifted index produces `AN$NAA` instead of `ANN$AA` at `s = 1` on `BANANA$`. Using the global position `s + r` yields the exact step invariant proved in `Papers.arxiv_2512_20869.bwtStep_correct`.

3. **Threshold in Section 4, Step 5 (`main.tex:396`):** The bullet for Step 5 writes "for each `i ∈ [s+1, n-1]`, if `ISA[i] ≥ s`, then `ISA[i] ← ISA[i] + 1`", whereas the proof of Lemma 1 immediately below (`main.tex:411-412`) increments entries with `ISA[i] ≥ r` (and Appendix A correspondingly decrements shifted entries `≤ s + r`). As witnessed by `Papers.arxiv_2512_20869.counterexample_step5_ge_s_banana`, testing `ISA[i] ≥ s` at `s = 0` on `BANANA$` yields `[4, 4, 6, 3, 5, 2, 1]` instead of `[4, 3, 6, 2, 5, 1, 0]`. Testing `ISA[i] ≥ r` gives the exact invariant proved in `Papers.arxiv_2512_20869.lemma_step5_maintains_isa`.

4. **Minor presentation notes (`main.tex:462`, `main.tex:567, 571, 591`):** The caption of Figure 3 (`main.tex:462`) prints `s = 1`, while the body text (`main.tex:420`) and the diagram itself illustrate iteration `s = 0` (verified in `Papers.arxiv_2512_20869.figure2_and_figure3_banana_step0`). The C listing in Appendix A contains minor typographical syntax errors (`,` instead of `;` in the `for` header at `main.tex:567`, a stray `]` in `T[i++]<c]` at `main.tex:571`, and an undeclared loop variable `j` at `main.tex:591`); the underlying shifted-ISA algorithm is mathematically sound and is formalized in `bwtLyndonAppendix` and `bwtLyndonCode`.

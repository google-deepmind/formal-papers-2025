# Formalization of *Chung-Graham and Zeckendorf representations* (`arXiv:2502.18870`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Rob Burns, *Chung-Graham and Zeckendorf representations* (`arXiv:2502.18870`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. One minor boundary discrepancy in Figure 6 (`\label{cgphin}`, `cgphin.png`, where state `9` is drawn non-accepting for unpadded odd-length pairs) is documented with a formal counterexample (`Papers.arxiv_2502_18870.cgphinFig6DFA_ne_cgSyncLanguage`) and adjusted formulation (`Papers.arxiv_2502_18870.cgphinDFA_accepts_eq`) in `## Formalization Notes`.

## Scope & Verification

All theorems, constructions, Walnut regular-language specifications, and all six explicit finite-state automata displayed in Figures 1–6 of `CGZreps.tex` are formalized inside `namespace Papers.arxiv_2502_18870` on canonical `Mathlib` (`DFA`, `NFA`, `RegularExpression`, `Nat.fib`, `Nat.ofDigits`, `Real.goldenRatio`) and `PaperLib` (`Nat.IsChungGrahamRep`, `Nat.chungGraham`, `Nat.zeckendorfDigit`) carriers:

- **Section 1** (`Words.lean`): Least-significant-digit-first (LSD) Fibonacci evaluation `finWordEval`, Zeckendorf's theorem, the concrete example `17 = F_2 + F_4 + F_7 = (1, 0, 1, 0, 0, 1)`, and the Chung–Graham uniqueness theorem.
- **Section 2** (`AutomataBase.lean`, `ZeckendorfAddition.lean`, `Addition.lean`, `FibcgDFA.lean`):
  - The 5-state `cgval` DFA (Figure 1), `cgsplit` regular expression and DFA, `cg0` double-zero padding, and `cgeq` equality.
  - Explicit LSD Zeckendorf addition DFA `zeckAddDFA` (`?lsd_fib u = y + z`).
  - The `fibcg` conversion language via the Walnut `cgsplit` + Zeckendorf addition construction, plus the explicit 9-state (+ dead) Figure 2 DFA `fibcgDFA` proved equal to `fibcgLanguage`.
  - Regularity of `cgaddLanguage`, all three Walnut `eval tcg` verification theorems (existence under `cg0`, uniqueness via `cgeq`, and equivalence with Zeckendorf addition under `fibcg`), and the single-zero padding sharpness witness `x = y = [2, 0]`.
- **Section 3** (`Conversion.lean`):
  - Explicit Figure 3 MSD binary-to-Zeckendorf DFA `fibrepmsdDFA` and Figure 4 LSD DFA `fibreplsdDFA`, with exact reversal equivalence (`reverse fibreplsd fibrepmsd`).
  - Regularity of the Chung–Graham normalizer `cgrepLanguage` via the Walnut `cgsplit` / `fibreplsd` / Zeckendorf-addition / `fibcg` composition, plus unique normalization for triple-zero-padded ternary inputs.
- **Section 4** (`Synchronisation.lean`, `GoldenRatio.lean`):
  - Definitions of `(k, l)`-synchronised, `k`-synchronised, Fibonacci-synchronised, and Chung–Graham-synchronised functions on `ℕ`, and the unconditional equivalence `isFibonacciSynchronised_iff_isChungGrahamSynchronised` for every `f : ℕ → ℕ`.
  - Complete proof of Shallit (2022) Theorem 10.11.1 for `goldenBeatty n = ⌊Real.goldenRatio * n⌋₊`, the explicit 8-state (+ dead) Figure 5 DFA `phinlsdDFA`, and both Fibonacci- and Chung–Graham-synchronisation of `n ↦ ⌊φ n⌋`.
  - The explicit 11-state (+ dead) Figure 6 DFA `cgphinFig6DFA` (`\label{cgphin}`, accepting states `{0, 1}`) proved via a verified 60-state subset construction to recognize the exact equal-length Walnut formula `∃ x y, phinlsd(x, y) ∧ fibcg(x, u) ∧ fibcg(y, v)`, the formal unpadded-pair counterexample `cgphinFig6DFA_ne_cgSyncLanguage` (`u = [1, 0, 1]`, `v = [0, 0, 2]`), and the adjusted formulation `cgphinDFA` (accepting states `{0, 1, 9}`, single-zero right quotient) proved equal to the full equal-length Chung–Graham synchronising language `cgSyncLanguage goldenBeatty` (see `## Formalization Notes`).

## Module Map

| Module | Summary |
| --- | --- |
| `Papers/arxiv_2502_18870.lean` | Umbrella export module for the entire formalization |
| `Papers/arxiv_2502_18870/Words.lean` | Section 1 Zeckendorf & Chung–Graham LSD word numeration |
| `Papers/arxiv_2502_18870/AutomataBase.lean` | Parallel-track regular-language combinators; `cgval` (Fig. 1), `cgsplit`, `cg0`, `cgeq` |
| `Papers/arxiv_2502_18870/ZeckendorfAddition.lean` | Explicit LSD Zeckendorf addition DFA `zeckAddDFA` |
| `Papers/arxiv_2502_18870/Addition.lean` | Section 2 `fibcg`, `cgadd`, Walnut `eval tcg` theorems, single-zero sharpness |
| `Papers/arxiv_2502_18870/FibcgDFA.lean` | Explicit Figure 2 DFA `fibcgDFA` and `fibcgDFA.accepts = fibcgLanguage` |
| `Papers/arxiv_2502_18870/Conversion.lean` | Section 3 `fibrepmsdDFA` (Fig. 3), `fibreplsdDFA` (Fig. 4), reversal, and `cgrep` |
| `Papers/arxiv_2502_18870/Synchronisation.lean` | Section 4 general synchronisation and Fibonacci ↔ Chung–Graham equivalence |
| `Papers/arxiv_2502_18870/GoldenRatio.lean` | Section 4 `⌊φ n⌋`, Shallit Thm 10.11.1, `phinlsdDFA` (Fig. 5), `cgphinFig6DFA`/`cgphinDFA` (Fig. 6) |

## Formalization Notes

Source paper: Rob Burns, *Chung-Graham and Zeckendorf representations* (`arXiv:2502.18870`, `CGZreps.tex`).

### 1. Accepting set of Figure 6 (`\label{cgphin}`, `CGZreps.tex:287-302`, `cgphin.png`)

- **Compiled statement (`CGZreps.tex:287-302`, `cgphin.png`, `arXiv:2502.18870`)**: Section 4 defines `cgphin` via the Walnut command
  `def cgphin "?lsd_cg Ex,y $phinlsd(?lsd_fib x, ?lsd_fib y) & $fibcg(?lsd_fib x, u) & $fibcg(?lsd_fib y,v)":`
  and displays Figure 6 (`cgphin.png`) as the resulting Chung–Graham synchronising automaton for $n \mapsto \lfloor \phi n \rfloor$. In `cgphin.png`, only states `0` and `1` are drawn as accepting (double-circled), while state `9` is drawn non-accepting with a transition `9 → 1` on `[0, 0]` (whose Graphviz edge label `[0, 0]` sits directly underneath state `6`).
- **Discrepancy and formal counterexample**: Because the equal-length existential quantifier over Zeckendorf words $(x, y)$ requires both $u$ and $v$ to admit Zeckendorf representations of the same length $|u| = |v|$, Figure 6 as drawn (`Papers.arxiv_2502_18870.cgphinFig6DFA`, with accepting states `{some 0, some 1}`) accepts an equal-length pair $(u, v)$ if and only if $(u, v)$ belongs to the Chung–Graham synchronising language `cgSyncLanguage goldenBeatty` *and* both values satisfy `< F_{|u| + 2}` (`Papers.arxiv_2502_18870.cgphinFig6DFA_accepts_eq_walnut`, `Papers.arxiv_2502_18870.mem_cgphinFig6DFA_accepts_iff`). Consequently, it rejects valid unpadded odd-length Chung–Graham pairs whose second coordinate satisfies $\ge F_{|u| + 2}$: the minimal counterexample `u = [1, 0, 1]` ($4$) and `v = [0, 0, 2]` ($6 = \lfloor 4\phi \rfloor \ge F_5 = 5$) lands in non-accepting state `9` and requires one trailing `(0, 0)` to reach accepting state `1`. This is proved under standard Lean axioms in `Papers.arxiv_2502_18870.cgphinFig6DFA_ne_cgSyncLanguage`.
- **Formalization**: Taking the single-zero right quotient — equivalently, adding state `9` to the accepting set (`accept := {some 0, some 1, some 9}`), formalized as `Papers.arxiv_2502_18870.cgphinDFA` — yields an 11-state (+ dead) DFA that recognizes the exact full equal-length Chung–Graham synchronising language of $n \mapsto \lfloor \phi n \rfloor$ (`Papers.arxiv_2502_18870.cgphinDFA_eq_preimage_append`, `Papers.arxiv_2502_18870.cgphinDFA_accepts_eq`).

## Source & Attribution

- **Title**: *Chung-Graham and Zeckendorf representations*
- **Author(s)**: Rob Burns
- **Copyright**: Copyright © 2025 Rob Burns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.18870 (`arXiv:2502.18870v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

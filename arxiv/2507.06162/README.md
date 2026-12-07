# Lean 4 Formalization of "Shifting Zeckendorf and Chung-Graham representations"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Shifting Zeckendorf and Chung-Graham representations*
- **Author(s)**: Rob Burns
- **Source**: https://arxiv.org/abs/2507.06162 (`arXiv:2507.06162v1`, dated 2025-07-08; staged from `FCG.tex`)
- **Copyright**: Copyright © 2025 Rob Burns (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2507_06162.lean`, `Papers/arxiv_2507_06162/*.lean`, and `Papers/arxiv_2507_06162/README.md`) is an AI-generated adapted work translating and formalizing the mathematical definitions, statements, and proofs of the source preprint in Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and structural equations in the compiled source `FCG.tex` (`arXiv:2507.06162v1`), proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms or megatheorems.

Where the preprint discharges finite-state claims via the automaton prover `Walnut`, the Lean formalization provides direct proofs from Binet identities, golden-ratio residual bounds for the Zeckendorf and Chung–Graham shift operators, and Rayleigh's complementary Beatty partition theorem. Routine tacit positive-integer conventions from the preprint (specifically restricting set complements such as $\mathbb{N} \setminus A_2$ and $\mathbb{N} \setminus B_2$, as well as the parity split in Lemma `\ref{fibcgsh}`, to positive integers `Set.Ioi 0`) are made explicit cleanly. Two minor repairable statement discrepancies in the compiled source are documented with compiling counterexamples and repaired statements under [`## Formalization Notes`](#formalization-notes) below.

## Module Structure

### Reusable Foundations (`PaperLib`)

- `PaperLib.NumberTheory.ChungGraham.Basic`: admissibility predicate `Nat.IsChungGrahamRep`, evaluation map `Nat.chungGrahamEval`, unclosed-two predicate `Nat.HasNoUnclosedTwo`, sharp Fibonacci interval bounds, existence and uniqueness of `Nat.chungGraham` (`Nat.chungGrahamEquiv`), digit accessor `Nat.cgDigit`, small evaluations, and sharpness witness `Nat.not_isChungGrahamRep_two_two`.
- `PaperLib.NumberTheory.ChungGraham.GoldenShift`: Binet-shift Fibonacci identities (`Real.fib_mul_goldenRatio`, `Real.fib_mul_goldenRatio_sq`), Zeckendorf golden-ratio residual `Real.zeckendorfGoldenResidual` and tight interval bounds, floor formulas for `Nat.fibSuccShift`, golden-ratio floor algebra, shift action on the four Beatty–Fibonacci families, and minimal-index parity equivalence with the golden-ratio Beatty partition.
- `PaperLib.NumberTheory.ChungGraham.Shift`: Chung–Graham double-shift operator `Nat.cgDoubleShift`, range and positivity characterizations, Chung–Graham golden-ratio residual `Real.cgGoldenResidual` with unit-interval bounds, closed-form identity `Nat.cgDoubleShift n = ⌊n * φ^2⌋₊ + 1` (`n > 0`), and parity comparison with `Nat.fibSuccShift (Nat.fibSuccShift n)`.

### Paper Formalization (`Papers/arxiv_2507_06162/`)

- [`Papers/arxiv_2507_06162.lean`](Papers/arxiv_2507_06162/): top-level paper umbrella module exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2507_06162/Defs.lean): core definitions and membership equivalences for sequence-form Zeckendorf representations (`IsZeckendorfSeq`, `zeckendorfSeq`), minimal-index classes $A_k$ (`zeckendorfMinClass`), parity sets $F_{even}$ and $F_{odd}$ (`zeckendorfFibEven`, `zeckendorfFibOdd`), zero-prefix sets $U_k$ and $U_k^+$ (`zeckendorfZeroPrefix`, `zeckendorfZeroPrefixPos`), binary prefix words $R_b$ (`IsNoAdjacentOnes`, `zeckendorfPrefixSet`, `dekkingGamma`), Chung–Graham minimal-index classes $B_{2k}$, $B_{2k}^{(1)}$, $B_{2k}^{(2)}$ (`cgMinClass`, `cgMinClassOne`, `cgMinClassTwo`), and OEIS A276885 (`oeisA276885Set`).
- [`ZeckendorfRep.lean`](Papers/arxiv_2507_06162/ZeckendorfRep.lean): sequence-form Zeckendorf representation theorem (`zeckendorf_existsUnique_seq`), minimal-index partition properties, shift action `\label{shak}` (`image_fibSuccShift_zeckendorfMinClass`), and additive splitting decompositions.
- [`Zeckendorf.lean`](Papers/arxiv_2507_06162/Zeckendorf.lean): Section 4 results — Kimberling's complement characterization, Griffiths's Theorem 3.4, zero-prefix characterizations, integers omitting $F_k$, and prefix-word API.
- [`Dekking.lean`](Papers/arxiv_2507_06162/Dekking.lean): Section 4 prefix-set decompositions, Dekking's generalized Beatty characterization, and the alternating $00$-block identity for $-\gamma_b$ (`dekking_gamma_identity`).
- [`ChungGrahamRep.lean`](Papers/arxiv_2507_06162/ChungGrahamRep.lean): Chung–Graham representation theorem, Section 3 golden-ratio and shift identities (`\label{phif}`, `\label{sh1}`–`\label{sh4}`), and minimal-index class decompositions.
- [`ChungGraham.lean`](Papers/arxiv_2507_06162/ChungGraham.lean): Section 5 results — double-shift parity comparison, disjoint-union decomposition of $F_{even}$, complement inclusion in $\{\lfloor n / \varphi \rfloor + n\}$, Chu–Kanji–Vasseur Proposition 4.3 and Theorem 1.3, and splitting of $B_{2k}$ into $B_{2k}^{(1)}$ and $B_{2k}^{(2)}$.
- [`Bustos.lean`](Papers/arxiv_2507_06162/Bustos.lean): Section 5 separation lemma, intersection identity $A_{2k} \cap B_{2k}^{(1)}$, and Bustos et al. Theorem 1.2.
- [`Errata.lean`](Papers/arxiv_2507_06162/Errata.lean): compiling counterexamples on genuine carriers and sharp repaired theorem forms for the two minor compiled-source statement discrepancies documented under `## Formalization Notes`.

## Section-to-Declaration Mapping (`FCG.tex`, `arXiv:2507.06162v1`)

All declarations below live in `namespace Papers.arxiv_2507_06162`:

| Source section / label | Lean module | Main Lean declaration(s) |
| :--- | :--- | :--- |
| Section 1, `\label{zthm}` | `Defs.lean`, `ZeckendorfRep.lean` | `IsZeckendorfSeq`, `zeckendorfSeq`, `zeckendorf_existsUnique_seq`, `zeckendorf_witness_17` |
| Section 1, `\label{cglemma}` / `\label{cgthm}` | `ChungGrahamRep.lean` | `chungGraham_existsUnique_rep`, `chungGraham_finset_sum`, `chungGraham_sorted_sum` |
| Section 2, `\label{foe}` | `Defs.lean`, `ZeckendorfRep.lean` | `zeckendorfMinClass`, `zeckendorfFibEven`, `zeckendorfFibOdd`, `zeckendorfFibEven_disjoint_zeckendorfFibOdd`, `zeckendorfFibEven_union_zeckendorfFibOdd` |
| Section 3, `\label{shak}` | `ZeckendorfRep.lean` | `image_fibSuccShift_zeckendorfMinClass` |
| Section 3, `\label{fibcgsh}` | `ChungGraham.lean` | `cgDoubleShift_eq_fibSuccShift_two_iff_mem_fibEven`, `cgDoubleShift_eq_fibSuccShift_two_add_one_iff_mem_fibOdd`, `cgDoubleShift_eq_fibSuccShift_two_cases` |
| Section 3, `\label{shift}` | `ChungGrahamRep.lean` | `fib_mul_goldenRatio`, `fib_mul_goldenRatio_sq`, `fibSuccShift_eq_floor`, `fibSuccShift_two_eq_floor` |
| Section 3, `\label{sh1}`–`\label{sh4}` | `ChungGrahamRep.lean` | `fibSuccShift_beatty_inv_fib`, `fibSuccShift_beatty_add_sq_div_fib`, `fibSuccShift_beatty_mul_sub_fib`, `fibSuccShift_succ_mul_add_beatty_fib` |
| Section 4, `\label{kimb}` | `Zeckendorf.lean` | `kimberling_compl_zeckendorfMinClass_two` |
| Section 4, Griffiths Thm 3.4 | `Zeckendorf.lean` | `griffiths_zeckendorfMinClass` |
| Section 4, `\label{bklem}` | `Defs.lean`, `ZeckendorfRep.lean`, `Zeckendorf.lean`, `Errata.lean` | `image_fibSuccShift_zeckendorfZeroPrefix`, `zeckendorfZeroPrefix_eq`, `zeckendorfZeroPrefixPos_eq`, `erratum_bklem_repaired` |
| Section 4, Thm omitting $F_k$ | `Zeckendorf.lean` | `zeckendorf_not_mem_fib_eq`, `zeckendorf_not_mem_fib_eq_add` |
| Section 4, `\label{dek}` | `Defs.lean`, `Dekking.lean` | `IsNoAdjacentOnes`, `zeckendorfPrefixSet`, `dekkingGamma`, `dekking_zeckendorfPrefixSet` |
| Section 4, Prop ($T_{00}$) | `Dekking.lean` | `dekking_gamma_identity` |
| Section 5, `\label{shakcg}` | `Defs.lean`, `ChungGrahamRep.lean` | `cgMinClass`, `cgMinClassOne`, `cgMinClassTwo`, `image_cgDoubleShift_cgMinClass`, `image_cgDoubleShift_cgMinClassOne`, `image_cgDoubleShift_cgMinClassTwo` |
| Section 5, `\label{diff}` | `Bustos.lean` | `abs_sub_ge_of_mem_zeckendorfMinClass_of_mem_cgMinClassOne` |
| Section 5, `\label{feunion}` | `Defs.lean`, `ChungGraham.lean`, `Errata.lean` | `oeisA276885Set`, `fibEven_compl_cgMinClass_disjoint`, `fibEven_eq_compl_cgMinClass_union_sc` |
| Section 5, Complement inclusion | `ChungGraham.lean` | `compl_cgMinClass_two_subset_beatty_add` |
| Section 5, `\label{ckv43}` (CKV Prop 4.3) | `ChungGraham.lean` | `chuKanjiVasseur_cgClass` |
| Section 5, CKV Thm 1.3 | `ChungGraham.lean` | `chuKanjiVasseur_not_mem_cg_two_mul` |
| Section 5, $B_{2k}^{(1)}$ / $B_{2k}^{(2)}$ split | `ChungGraham.lean` | `cgClass_mem_one_iff`, `cgClass_mem_one_of_zero_or_beatty`, `cgClass_mem_two_iff`, `cgClass_mem_two_of_beatty_sq`, `beatty_succ_partition_disjoint`, `beatty_succ_partition_union` |
| Section 5, Bustos et al. Thm 1.2, `\label{abinter}` | `Bustos.lean` | `zeckendorfMinClass_inter_cgMinClassOne_eq`, `bustos_zeckendorf_and_cgClassOne` |

## Formalization Notes

All references below are to the compiled source `FCG.tex` (`arXiv:2507.06162v1`, dated 2025-07-08).

### 1. Zero Inclusion in the Zero-Prefix Sets $U_k$ (`FCG.tex:448` vs. Lemma `\ref{bklem}` `FCG.tex:462`, `FCG.tex:489`, `FCG.tex:518`)

- **Source location**: `FCG.tex` (`arXiv:2507.06162v1`), Section 2 (line 169) and Section 4 (lines 446–450, Lemma `\ref{bklem}` lines 458–464, proof line 489, and proof lines 518–519).
- **Statement note**: Line 169 defines the minimal-index classes $A_k$ ($k \ge 2$) as a partition of the positive integers, so $0 \notin A_i$ for every $i \ge 2$. Line 448 then writes $U_k = \bigcup_{i \ge k+2} A_i$, which excludes $0$. However:
  1. Line 450 describes $U_k$ as integers having a Zeckendorf representation of the form $0^k (n)_F$, and Lemma `\ref{bklem}` (line 462) states that for $k \ge 1$, $U_k = \{ \lfloor n \varphi \rfloor F_k + n F_{k-1} - F_{k+1} : n \ge 1 \}$. At $n = 1$, this expression evaluates to $\lfloor \varphi \rfloor F_k + F_{k-1} - F_{k+1} = 0$, which lies outside $\bigcup_{i \ge k+2} A_i$.
  2. The proofs on line 489 (for integers avoiding $F_k$, $k = 3$) and lines 518–519 (for $R_b$, $b = 10$) represent $1$ as $1 + 0$ with $0 \in U_2$; without $0 \in U_2$, every element of $\bigcup_{i \ge 4} A_i$ is at least $F_4 = 3$, leaving $1$ unaccounted for.
- **Lean witnesses**: `Papers.arxiv_2507_06162.erratum_bklem_zero_counterexample`, `Papers.arxiv_2507_06162.erratum_thm482_one_notMem_sum_pos`, and `Papers.arxiv_2507_06162.erratum_dekking_one_notMem_sum_pos` in [`Errata.lean`](Papers/arxiv_2507_06162/Errata.lean).
- **Repaired formalization**:
  - Including `0` in `Papers.arxiv_2507_06162.zeckendorfZeroPrefix` (matching $U_k = \{0\} \cup \bigcup_{i \ge k+2} A_i$) makes Lemma `\ref{bklem}` (`Papers.arxiv_2507_06162.zeckendorfZeroPrefix_eq`, `Papers.arxiv_2507_06162.erratum_bklem_repaired`) and the proofs of the $F_k$-omission theorem (line 482) and Dekking's Theorem `\ref{dek}` (line 497) hold verbatim for $n \ge 1$.
  - For the positive-only union `Papers.arxiv_2507_06162.zeckendorfZeroPrefixPos`, the sharp index range is $n \ge 2$ (`Papers.arxiv_2507_06162.zeckendorfZeroPrefixPos_eq` in [`Zeckendorf.lean`](Papers/arxiv_2507_06162/Zeckendorf.lean)).

### 2. Formula for Sequence A276885 in Theorem `\ref{feunion}` (`FCG.tex:640` vs. `FCG.tex:645` and `FCG.tex:650`)

- **Source location**: `FCG.tex` (`arXiv:2507.06162v1`), Section 5 (line 640, Theorem `\ref{feunion}` lines 643–646, and `Walnut` definition on line 650).
- **Statement note**: Line 640 states that OEIS sequence A276885 (`sc`) satisfies $\mathrm{sc}(n) = 2 \lfloor n / \varphi \rfloor + n + 1$ for $n \ge 0$. However, the `Walnut` definition used in the proof (line 650) reads `def sc "?lsd_fib En,y $phinlsd(n,y) & x = 2*y+n+1":`, which evaluates $2 \lfloor n \varphi \rfloor + n + 1$ (using `phinlsd` = $\lfloor n \varphi \rfloor$ rather than `noverphilsd` = $\lfloor n / \varphi \rfloor$), matching OEIS A276885 (`1, 4, 9, 12, 17, 22, ...`). With the printed formula $2 \lfloor n / \varphi \rfloor + n + 1$:
  - At $n = 1$, $2 \lfloor 1 / \varphi \rfloor + 1 + 1 = 2 = F_3 \in F_{odd}$ (so $2 \notin F_{even}$) and $2 = 2 F_2 \in B_2$.
  - Conversely, $4 = F_2 + F_4 \in F_{even} \cap B_2$ does not belong to $\{2 \lfloor n / \varphi \rfloor + n + 1 : n \ge 0\}$.
- **Lean witnesses**: `Papers.arxiv_2507_06162.erratum_feunion_two_counterexample`, `Papers.arxiv_2507_06162.erratum_feunion_four_missed`, and `Papers.arxiv_2507_06162.erratum_feunion_repaired_witnesses` in [`Errata.lean`](Papers/arxiv_2507_06162/Errata.lean).
- **Repaired formalization**: Using the repaired sequence `Papers.arxiv_2507_06162.oeisA276885Set` (matching line 650), Theorem `\ref{feunion}` holds as `Papers.arxiv_2507_06162.fibEven_compl_cgMinClass_disjoint` and `Papers.arxiv_2507_06162.fibEven_eq_compl_cgMinClass_union_sc` in [`ChungGraham.lean`](Papers/arxiv_2507_06162/ChungGraham.lean).

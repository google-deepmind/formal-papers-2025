# On the Computability of Finding Capacity-Achieving Codes (`arXiv:2511.01414v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Angelos Gkekas, Nikos A. Mitsiou, Ioannis Souldatos, and George K.
Karagiannidis, *"On the Computability of Finding Capacity-Achieving Codes"*
(`arXiv:2511.01414v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Formalization Notes

The following three minor indexing and indexing-order discrepancies in `main.tex` (`arXiv:2511.01414v2`) were identified and repaired during formalization, with compiling Lean counterexamples and adjusted formulations in `Papers.arxiv_2511_01414.ErrataAndWitnesses` and `Papers.arxiv_2511_01414.CapacityAchievingCodes`.

### 1. Missing Sequence Projection in `\FindCode` (`main.tex` lines 1522–1527, Eq. (200))

- **Source statement**: Subsection V.H defines
  $$\mathrm{FindCode}(c_H, c_R, c_\epsilon) = \mathrm{AchievesError}\bigl(C(c_H, c_R, \mathrm{MinLength}(c_H, c_R, c_\epsilon)),\, c_H,\, \mathrm{BLB}(c_\epsilon)\bigr).$$
- **Note**: Subsection V.F (lines 1457–1473, Eq. (188)–(189)) defines $\mathrm{AchievesError}(c, c_H, b)$ to return the **0-based list index** $i \in \{0, \dots, \mathrm{lh}(c) - 1\}$ of the first qualifying code in the encoded list $c = \langle c_0, \dots, c_{k-1} \rangle$, rather than the code entry $c_i = (c)_i$ itself. Returning the raw index $i$ yields $0$ whenever the first candidate code ($i = 0$) qualifies, and $0$ is never a valid Gödel sequence encoding under the prime-power encoding $\langle \cdot \rangle$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2511_01414.erratum1_index_zero_not_isCodeC` constructs a valid candidate code sequence starting with `codeC repCode2` on `BSC(1/4)` and proves that the raw index `0` satisfies `¬ classicalPrimeEncoding.seq 0` and `∀ M N m n, ¬ isCodeC 0 M N m n`, whereas projecting `(cList)_0` recovers `codeC repCode2` satisfying `isCodeC _ 2 2 2 2`.
  - `Papers.arxiv_2511_01414.findCode` projects `classicalPrimeEncoding.proj cList idx` at `idx = achievesError cList cH b`, and `Papers.arxiv_2511_01414.findCode_spec` proves full correctness.

### 2. Zero-Based Minimization Range in `\MinLength` (`main.tex` lines 1514–1518, Eq. (199))

- **Source statement**: Subsection V.H defines
  $$\mathrm{MinLength}(c_H, c_R, c_\epsilon) = \mu i : \bigl(\mathrm{AchievesError}(C(c_H, c_R, i), c_H, \mathrm{BLB}(c_\epsilon)) < \mathrm{lh}(C(c_H, c_R, i))\bigr),$$
  where $\mu i : (\dots)$ denotes unbounded minimization starting at $i = 0$ (Definition 4, lines 217–224).
- **Note**: At $i = 0$ (blocklength $n = 0$), Subsection V.C (lines 1198–1213, Eq. (149)–(152)) requires $n > 0$ in $\mathrm{isCode}_E(c, M, N, m, n)$ and $\mathrm{isCode}_{\mathbf{C}}(c, M, N, m, n)$, so zero natural numbers satisfy $\mathrm{isCode}_{\mathbf{C}}(c, M, N, m, 0)$. Meanwhile, for any $M, N, m \ge 1$, the target count $M^{m \cdot 0} m^{N^0} = m \ge 1$ in $\mathrm{Codes}(M, N, m, 0) = \mathrm{ParCodes}(m, M, N, m, 0)$ (Eq. (157)) causes the first step $\mu u : (\mathrm{isCode}_{\mathbf{C}}(u, M, N, m, 0) \land \dots)$ to diverge (`Part.none`). Under strict composition (Definition 2), divergence at $i = 0$ prevents $\mu i \ge 0$ from reaching $i \ge 1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2511_01414.erratum2_codes_zero_diverges` proves that for all $M, N, m > 0$ (including $M = 2, N = 2, m = 1$ for `BSC(1/4)` at $i = 0$), $M^{m \cdot 0} m^{N^0} = m$, `¬ (codes M N m 0).Dom`, and any 0-based minimization whose $i = 0$ test invokes `codes` diverges on every input.
  - `Papers.arxiv_2511_01414.minLength` minimizes over positive blocklengths $n = k + 1 \ge 1$, and `Papers.arxiv_2511_01414.minLength_spec` proves termination.

### 3. Reversed Subtraction Order and $n = 0$ Base Index in `\RatInterpolation` (`main.tex` lines 1639–1640, Eq. (226)–(227))

- **Source statement**: In the proof of Lemma 19, given $\alpha = \mathrm{com}(c_\alpha) < \mathrm{com}(c_\beta) = \beta$, the minimization threshold is written as
  $$N(c_\alpha, c_\beta) = \mu n : \bigl(\varphi^1(c_\alpha, n) -_{\mathbb{Q}} \varphi^1(c_\beta, n) >_{\mathbb{Q}} \langle 0, 1, 2^{n-1} \rangle\bigr).$$
- **Note**: Two minor issues occur in this displayed formula:
  1. For $\alpha < \beta$, $\mathrm{rat}(f_\beta(n)) - \mathrm{rat}(f_\alpha(n))$ is positive for large $n$ (as used in Eq. (225) and (228)–(229)), whereas the reversed difference $\mathrm{rat}(f_\alpha(n)) - \mathrm{rat}(f_\beta(n))$ is eventually negative.
  2. At $n = 0$, the truncated natural subtraction $0 \dotdiv 1 = 0$ sets $\langle 0, 1, 2^{0 \dotdiv 1} \rangle = \langle 0, 1, 1 \rangle$ (representing $1$), and valid $n = 0$ approximations with $|\alpha - \mathrm{rat}(f_\alpha(0))| < 1$ and $|\beta - \mathrm{rat}(f_\beta(0))| < 1$ can satisfy $\mathrm{rat}(f_\alpha(0)) - \mathrm{rat}(f_\beta(0)) > 1$, causing 0-based minimization to halt prematurely at $n = 0$ with a midpoint outside $(\alpha, \beta)$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2511_01414.erratum3_ratInterpolation_counterexample` constructs primitive recursive dyadic approximation streams `fAlphaBuggy` for $\alpha = 0$ and `fBetaBuggy` for $\beta = 1/100$ satisfying the $1/2^n$ error bound for every $n \in \mathbb{N}$, and proves that the unadjusted $n = 0$ test fires and outputs a rational midpoint equal to $1/8 > 1/100 = \beta$.
  - `Papers.arxiv_2511_01414.erratum3_ratInterpolation_repaired` and `Papers.arxiv_2511_01414.ratInterpolation` minimize over $n = k + 1 \ge 1$ with `ratSub qBeta qAlpha`, and `Papers.arxiv_2511_01414.ratInterpolation_spec` proves $\alpha < \mathrm{rat}(\mathrm{RatInterpolation}(c_\alpha, c_\beta)) < \beta$.

## Source & Attribution

- **Title**: *On the Computability of Finding Capacity-Achieving Codes*
- **Author(s)**: Angelos Gkekas, Nikos A. Mitsiou, Ioannis Souldatos, George K. Karagiannidis
- **Copyright**: Copyright © 2025 Angelos Gkekas, Nikos A. Mitsiou, Ioannis Souldatos, George K. Karagiannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01414 (`arXiv:2511.01414v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmata, theorems, algorithms, extensions, and
appendix constructions of `arXiv:2511.01414v2` under standard Lean axioms:

- **Recursion theory and Gödel encodings (Section III.A)**: $n$-ary partial functions `PartFn`,
  composition, primitive recursion, unbounded minimization, closure properties of primitive
  recursive and $\mu$-recursive functions/relations, and prime-power Gödel sequence encodings
  (`classicalPrimeEncoding`).
- **Turing machines, $R(\mathbb{N}) = R_\mu$, and Kleene's Normal Form Theorem (Sections III.B–C)**:
  two-way single-tape Turing machines (`TextbookTM`), general recursive partial functions
  (`IsGeneralRecursive`), bidirectional equivalence `isGeneralRecursive_iff_partrec` and
  `isGeneralRecursive_iff_isMuRecTuple`, Kleene's Normal Form and $S^m_n$ parameterization
  (`kleene_normal_form_theorem`, `universalRecFn_kleeneS_paper`), and effectiveness of
  composition, primitive recursion, and minimization (`effectiveness_lemma`).
- **Recursive rational arithmetic and computable reals (Sections III.D & IV)**: rational encodings
  (`isRat`, `ratVal`), primitive recursive rational operations and order relations, computable
  real numbers (`IsComputableReal`, `isCom`, `comVal`), primitive recursive addition (`comAdd`),
  multiplication (`comMul`), and maximum (`comMax`), and undecidability of `comEq`, `comLt`, and
  `comRatLt` via reduction from the halting problem.
- **Channel and block code encodings, error evaluation, and channel capacity (Sections V.B–E &
  Appendix A)**: Gödel encodings of finite discrete memoryless channels (`IsCodeOfChannel`) and
  deterministic block codes (`codeC`, `isCodeC`, `codeBlockEquiv`), $\mu$-recursive enumeration of
  all $(m, n)$ block codes (`codes`), primitive recursive $n$-th Kronecker power (`kronPower`) and
  maximum block error evaluator (`lambdaMaxCode`), and a constructive proof
  (`isComputableReal_infoCapacity`) that single-letter Shannon channel capacity
  `InformationTheory.infoCapacity W` is a computable real number for every computable finite DMC
  `W`.
- **Capacity-achieving code search and extensions (Sections V.A, V.F–J & Appendix A)**: binary
  lower bound (`blb`), message count (`messageNumber`), error-threshold search (`achievesError`),
  minimum blocklength search (`minLength`), capacity-achieving code finder (`findCode`,
  `findCode_spec`), Turing machine existence (`exists_turingMachine_findCode`), extension to
  computable real error tolerances (`rlb`, `findCodeExt`, `exists_turingMachine_findCodeExt`),
  impossibility of extending `MessageNumber` to computable rates
  (`not_exists_muRec_messageNumberExt`), rational interpolation (`ratInterpolation`), and
  capacity-achieving code sequences (`exists_capacityAchieving_sequence`).

Three minor indexing and indexing-order discrepancies in the formulas for `FindCode`, `MinLength`,
and `RatInterpolation` are documented with compiling Lean counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Structure

| Module | Source Section (`arXiv:2511.01414v2`) | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2511_01414` | Umbrella | Public root import of all modules |
| `Papers.arxiv_2511_01414.RecursionAndEncodings` | Section III.A | Partial functions, primitive/$\mu$-recursion, closure lemmata, prime-power Gödel encodings |
| `Papers.arxiv_2511_01414.TuringAndNormalForm` | Section III.B | `TextbookTM` operational semantics, universal codecs, `IsGeneralRecursive`, $R(\mathbb{N}) \subseteq R_\mu$ |
| `Papers.arxiv_2511_01414.TuringSimulation` | Section III.B | Shifted-tape combinators, `TM0` simulator `simTM0`, input transducer `inputTM` |
| `Papers.arxiv_2511_01414.TuringOutputSimulation` | Section III.B | Output transducer `outputTM` binary-to-base-2502 digit accumulation |
| `Papers.arxiv_2511_01414.TuringEquivalence` | Section III.B | `outputTM_reaches`, $R_\mu \subseteq R(\mathbb{N})$, `isGeneralRecursive_iff_partrec`, `isGeneralRecursive_iff_isMuRecTuple` |
| `Papers.arxiv_2511_01414.NormalFormPaper` | Section III.C | Kleene's Normal Form Theorem, $S^m_n$ parameterization, universal functions $\varphi^n$, effectiveness lemma |
| `Papers.arxiv_2511_01414.RationalsAndComputables` | Sections III.D, IV | Rational encodings, primitive recursive $\mathbb{Q}$-operations, `IsComputableReal` |
| `Papers.arxiv_2511_01414.ComputableRealOperations` | Section IV | Computable real codes (`isCom`, `comVal`), `comAdd`, `comMul`, `comMax`, undecidability of `comEq`, `comLt`, `comRatLt` |
| `Papers.arxiv_2511_01414.BlockCodeEncoding` | Sections V.C–D, V.F | Lexicographic order `lexOrder` (`LO`), `codeC`, `isCodeC`, `codeBlockEquiv`, `codes` |
| `Papers.arxiv_2511_01414.ChannelAndCodeEncoding` | Sections V.B, V.F | `IsComputableChannel`, `rowNumber`, `columnNumber`, `element`, `codeLength`, `errCondW`, `flatDmcExtend` |
| `Papers.arxiv_2511_01414.ErrorProbabilityComputation` | Sections V.B, V.E | `IsCodeOfChannel`, primitive recursive `kronPower` ($\Kron$) and `lambdaMaxCode` ($\Lambda$) |
| `Papers.arxiv_2511_01414.ChannelCapacityComputability` | Section V.H, Appendix A | Simplex grid discretization and computability of `InformationTheory.infoCapacity W` |
| `Papers.arxiv_2511_01414.FindCodeAlgorithm` | Sections V.A, V.G, Appendix A | `blb` (`BLB`), `exists_ceil_blockCode_maxBlockError_lt`, `messageNumber`, Taylor bounds |
| `Papers.arxiv_2511_01414.CapacityAchievingCodes` | Sections V.F, V.H–J, Appendix A | `achievesError`, `minLength`, `findCode`, `exists_turingMachine_findCode`, `rlb`, `findCodeExt`, `ratInterpolation`, `exists_capacityAchieving_sequence` |
| `Papers.arxiv_2511_01414.ErrataAndWitnesses` | Sections V.H, V.J | Intended-domain `BSC(1/4)` witnesses and compiling counterexamples/repairs for `## Formalization Notes` |

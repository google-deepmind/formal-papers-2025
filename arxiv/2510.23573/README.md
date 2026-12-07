# An Erdős–Szekeres Type Result for Words with Repeats (`arXiv:2510.23573`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan, *An Erdős–Szekeres type result for words with repeats* (`arXiv:2510.23573`, Discrete Mathematics & Theoretical Computer Science, vol. 28:1, Permutation Patterns 2025, DOI: `10.46298/dmtcs.16801`, 2026). Every theorem, proposition, lemma, claim, construction, and benchmark in the compiled paper is formalized inside `namespace Papers.arxiv_2510_23573` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms.

## Formalization Notes

All main results in Sections 1–3 of Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan, *An Erdős–Szekeres type result for words with repeats* (`arXiv:2510.23573`, DMTCS vol. 28:1, 2026) — Theorem 1.2, Proposition 1.3, Claim 2.1, and Lemma 3.1 — as well as Theorem 4.2 and the upper bound of Proposition 4.3 (`final.tex` lines 486–491) hold as stated (and generalize naturally to all `ℕ` parameters including `0` and arbitrary linearly ordered alphabets where applicable).

In Section 4 (Concluding remarks), two remarks concerning `k ≥ 2` and `n ≥ 2` require parameter restrictions, documented below alongside machine-checked counterexamples in `Papers/arxiv_2510_23573/UniformSharpness.lean`.

---

### 1. Proposition 4.3 Optimality Claim (`final.tex` line 492)

- **Compiled source (`final.tex`, lines 486–493, `arXiv:2510.23573`)**:
  > For every integer $k\geq 1$, any word consisting of exactly $k+1$ occurrences of each number in $[n^6+1]$ must contain one of the following patterns:
  > a) $(0^{k+1}1^{k+1}\cdots n^{k+1})^e$ for $e \in \{\mathrm{id}, \mathrm{rev}\}$.
  > b) $(012 \cdots n)^{e_1}(012 \cdots n)^{e_2}$ for $e_1, e_2 \in \{\mathrm{id}, \mathrm{rev}\}$.
  > Moreover, the choice of $n^6+1$ is best possible for every $k$.

- **Note**:
  The upper bound (`lines 486–491`) holds for all $k \ge 1$ and $n \ge 0$ (`Papers.arxiv_2510_23573.containsUniformRepeatPattern_of_exact_Icc`). However, the optimality assertion on line 492 — that there exists a word consisting of $k + 1$ occurrences of each number in $[n^6]$ avoiding all patterns in (a) and (b) — holds if and only if $k = 1$ or $n \le 1$.

  When $n \ge 2$ and $k \ge 2$, every letter $x$ has at least $k + 1 \ge 3$ occurrences: a first occurrence $f(x)$, an intermediate occurrence $m(x)$, and a last occurrence $\ell(x)$ with $f(x) < m(x) < \ell(x)$. Coloring an alphabet $S$ by poset ranks under $(x < y \wedge \ell(x) < f(y))$ and $(y < x \wedge \ell(x) < f(y))$ avoids pattern (a) only if some color class $T \subseteq S$ has all first occurrences strictly before all last occurrences. If $|T| \ge n^4$, avoiding pattern (b) forces the poset ranks on $T$ under first and reversed-last occurrence orderings to form bijections $T \to \{0,\dots,n^2-1\}^2$ mapping $\max T$ to $(n^2-1, 0)$ in both bijections; applying Erdős–Szekeres to the resulting chains of length $n^2 - 1 > n(n-1)$ and inserting the intermediate occurrence $m(\max T)$ produces $(01\cdots n)(n\cdots 10)$ (`biMonotonePattern n .id .rev`). Consequently, $n^2(n^4 - 1) + 1 \le n^6$ distinct $(k+1)$-repeated letters already force one of the patterns in (a) or (b).

- **Formalized theorems & counterexample (`Papers/arxiv_2510_23573/UniformSharpness.lean` & `Extremal.lean`)**:
  - Sharpened upper bound for $2 \le n, 2 \le k$: `Papers.arxiv_2510_23573.containsUniformRepeatPattern_of_card_ge_two_le`.
  - Refutation of $[n^6]$ avoidance for $2 \le n, 2 \le k$: `Papers.arxiv_2510_23573.not_sharp_uniformRepeatPattern_of_two_le`.
  - Exact parameter characterization for $1 \le k$ (`↔ k = 1 ∨ n ≤ 1`): `Papers.arxiv_2510_23573.sharp_uniformRepeatPattern_iff` (combining `sharp_uniformRepeatPattern_at_k_one`, `sharp_uniformRepeatPattern_zero`, and `sharp_uniformRepeatPattern_one`).

---

### 2. Modified Construction Replacing $t = 12\cdots n$ with $1^k 2^k \cdots n^k$ (`final.tex` line 464)

- **Compiled source (`final.tex`, line 464, `arXiv:2510.23573`)**:
  > For $k>1$, by changing the word $t$ in the construction of Proposition~\ref{prop: bound is tight} from $12\cdots n$ to $1^k2^k\cdots n^k$ while keeping everything else the same, essentially the same proof shows that the resulting word $s$ consists of exactly $k+1$ occurrences of every number in $[n]$, and thus $kn^6$ repeats, but does not contains any of the seven patterns $0^{k+2}$, $(0^{k+1}1^{k+1}\cdots n^{k+1})^e$, and $(012 \cdots n)^{e_1}(012 \cdots n)^{e_2}$, where $e,e_1,e_2\in\{\mathrm{id},\mathrm{rev}\}$.

- **Note**:
  Aside from the minor typographical slip $[n]$ for $[n^6]$, the modified word (`modifiedExtremalS k n`) indeed consists of $k + 1$ occurrences of every number in $[n^6]$ (`count_modifiedExtremalS`) and has $k n^6$ repeats (`repeatCount_modifiedExtremalS`). However, when $k \ge 2$ and $n \ge 2$, each letter already appears $k \ge 2$ times inside the $r'$-suffix of $q$, so both halves of a bimonotone pattern $(01\cdots n)(n\cdots 10)$ can share their largest value inside $r'$ while drawing the remaining $n$ values once from $p^{\ominus n^2}$ and once from $r'$.

  Specifically, at $k = 2, n = 2$, the 48-letter building block `modifiedExtremalQ 2 2` contains the subword `[9, 11, 16, 16, 11, 9]` at 0-based indices `[4, 6, 34, 35, 40, 44]`, which standardizes to `012210 = biMonotonePattern 2 .id .rev`. Since `modifiedExtremalQ 2 2` is a subword of `modifiedExtremalS 2 2`, the full word `modifiedExtremalS 2 2` also contains `012210`. (Note that Open Question 4.1 on lines 465–472 remains unaffected as an open question.)

- **Formalized construction & counterexample (`Papers/arxiv_2510_23573/UniformSharpness.lean`)**:
  - Modified construction & multiplicity/repeat-count properties: `Papers.arxiv_2510_23573.modifiedExtremalT`, `modifiedExtremalT_eq_flatMap`, `modifiedExtremalQ`, `modifiedExtremalS`, `count_modifiedExtremalS`, `repeatCount_modifiedExtremalS`.
  - Explicit $k = 2, n = 2$ disproof: `Papers.arxiv_2510_23573.modifiedExtremalQ_two_two_contains_biMonotone`, `modifiedExtremalS_two_two_contains_biMonotone`, `modifiedExtremalS_two_two_containsUniformRepeatPattern`, `modifiedExtremalS_two_two_containsUnavoidableRepeatPattern`.

## Source & Attribution

- **Title**: *An Erdős–Szekeres type result for words with repeats*
- **Author(s)**: Kyle Celano, Abigail Ollson, Niraj Velankar, Jun Yan
- **Copyright**: Copyright © 2026 Kyle Celano, Abigail Ollson, Niraj Velankar, Jun Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23573 (`arXiv:2510.23573v4`); DOI: https://doi.org/10.46298/dmtcs.16801; Discrete Mathematics & Theoretical Computer Science, vol. 28:1, Permutation Patterns 2025, Special issues (May 20, 2026) dmtcs:16801
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Source Correspondence

All declarations in `Papers/arxiv_2510_23573/` reside inside `namespace Papers.arxiv_2510_23573` and build on shared carriers in `PaperLib.Combinatorics.Words.WordPattern` (Cayley standardization `List.cayleyStandardize`, word pattern containment `List.ContainsPattern`, repeat count `List.repeatCount`, and direct/skew sums `List.wordDirectSum` / `List.wordSkewSum`), `PaperLib.Combinatorics.ParkingFunction.InversionSequence` (`Combinatorics.InversionSequence`), and `PaperLib.Order.Monotone.ErdosSzekeres`.

| Source item (`final.tex`) | Lean module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1: Monotone words & Erdős–Szekeres Theorem (`\label{thm:ES}`, lines 119–129) | `Defs.lean` | `IsNonDecreasing`, `IsStrictlyIncreasing`, `IsNonIncreasing`, `IsStrictlyDecreasing`, `erdos_szekeres_sublist_of_le`, `erdos_szekeres_sublist`, `erdos_szekeres_strict_of_nodup`, `erdos_szekeres_pattern_of_nodup` |
| Section 1: Inversion sequences (lines 133–135) | `Defs.lean` | `IsInversionSequence`, `ofInversionSequence`, `toInversionSequence`, `inversionSequenceSubtypeEquiv`, `invSeq002135` |
| Section 1: Word orientations & repeat pattern families (lines 160–185) | `Defs.lean`, `Patterns.lean`, `Characterizations.lean` | `WordDir`, `orient`, `constPattern`, `blockRepeatPattern`, `doublePattern`, `incWord`, `biMonotonePattern`, `ContainsUnavoidableRepeatPattern`, `ContainsAsymmetricRepeatPattern`, `ContainsUniformRepeatPattern` |
| Section 1 & 2: Unavoidable patterns theorem (`\label{prop: word with m repeats}`, lines 164–172, 195–217) & Claim (`\label{claim:main}`, lines 207–213) | `Unavoidable.lean` | `claim_biMonotone_of_second_occ_after`, `claim_biMonotone_of_second_occ_after_sq`, `containsUnavoidableRepeatPattern_of_repeatCount_ge`, `containsUnavoidableRepeatPattern_of_repeatCount_eq` |
| Section 3: Building blocks `p, t, r, r', q` & Lemma (`\label{claim: p and r concat containment}`, lines 251–416) | `ExtremalQ.lean` | `asymT`, `asymP`, `asymR`, `asymR'`, `asymQ`, `symExtremalQ`, `length_le_of_sublist_asymR_isNonDecreasing`, `length_le_of_sublist_asymR_isNonIncreasing`, `symExtremalQ_avoids` |
| Section 1 & 3: Tightness at `k = 1` (`\label{prop: bound is tight}`, lines 175–183, 418–460) | `Extremal.lean` | `symExtremalS`, `symExtremalS_avoids`, `exists_word_avoids_unavoidableRepeatPattern` |
| Section 4: Asymmetric theorem (`\label{thm:asym}`, lines 475–483) | `Unavoidable.lean`, `Extremal.lean` | `containsAsymmetricRepeatPattern_of_repeatCount_ge`, `containsAsymmetricRepeatPattern_of_repeatCount_eq`, `asymS`, `asymS_avoids`, `exists_word_avoids_asymmetricRepeatPattern`, `asymmetric_repeat_pattern_theorem` |
| Section 4: Uniform `(k + 1)`-occurrence proposition — upper bound (lines 486–491) | `Uniform.lean` | `containsUniformRepeatPattern_of_card_ge`, `containsUniformRepeatPattern_of_exact_Icc` |
| Section 4: Uniform `(k + 1)`-occurrence optimality & modified `1^k 2^k ⋯ n^k` construction (lines 464, 492) | `Extremal.lean`, `UniformSharpness.lean` | `sharp_uniformRepeatPattern_at_k_one`, `sharp_uniformRepeatPattern_zero`, `sharp_uniformRepeatPattern_one`, `containsUniformRepeatPattern_of_card_ge_two_le`, `not_sharp_uniformRepeatPattern_of_two_le`, `sharp_uniformRepeatPattern_iff`, `modifiedExtremalS`, `modifiedExtremalS_two_two_containsUnavoidableRepeatPattern` |

See `## Formalization Notes` for two formalization notes on Section 4 (`final.tex` lines 464 and 492) regarding the `k ≥ 2, n ≥ 2` case of the modified `1^k 2^k ⋯ n^k` construction and the uniform `(k + 1)`-occurrence optimality threshold.

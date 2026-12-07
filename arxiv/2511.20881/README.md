# Formalization of `arXiv:2511.20881v1`: Kernel Words and Gap Sequences of Generalized Period-Doubling Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of K. Ernest Bognini and Hamdi Ammar,
*A new factorization of the generalized period-doubling sequences through kernel words and gaps
sequences* (`arXiv:2511.20881v1`).

## Formalization Notes

Statement discrepancies and formalization notes observed in
`Ernest-Hamdi_Kernel_words.tex`
(K. Ernest Bognini and Hamdi Ammar, *A new factorization of the generalized period-doubling sequences
through kernel words and gaps sequences*,
[`arXiv:2511.20881v1`](https://arxiv.org/abs/2511.20881)) are documented below together with exact
source locations, mathematical explanations, compiling Lean 4 counterexamples, and repaired
theorems.

---

### 1. Modular Reduction Modulo $k - 1$ vs Divisors $d \mid k$ (Section 3, line 216)

1. **Source location**: `arXiv:2511.20881v1`,
   `Ernest-Hamdi_Kernel_words.tex`, Section 3,
   lines 215–217.
2. **Explanation**:
   The text states that for every $k \ge 3$,
   $\mathbf{P}_k \equiv \mathbf{P}_2 \pmod{k - 1}$. Because
   $\mathbf{P}_k(n) = \nu_2(n + 1) \bmod k$ (`genPeriodDoublingSeq_eq_padicValNat`), reducing
   $\mathbf{P}_k(n)$ modulo $k - 1$ cannot equal $\mathbf{P}_2(n)$ everywhere for any $k \ge 3$:
   - at $k = 3$ and $n = 7$ ($2^3 - 1$), $\mathbf{P}_3(7) = 0$ so
     $\mathbf{P}_3(7) \bmod 2 = 0 \neq 1 = \mathbf{P}_2(7)$;
   - for every $k \ge 4$, at $n = 3$ ($2^2 - 1$) we have
     $\mathbf{P}_k(3) = 2 < k - 1$ so $\mathbf{P}_k(3) \bmod (k - 1) = 2 \neq 0 = \mathbf{P}_2(3)$.

   In general, modular compatibility $\mathbf{P}_k(n) \bmod d = \mathbf{P}_d(n)$ holds for all
   $n \ge 0$ precisely when $d \mid k$ (in particular, $\mathbf{P}_k(n) \bmod 2 = \mathbf{P}_2(n)$
   when $2 \mid k$).
3. **Compiling Lean counterexamples and amended theorems** ([`Defs.lean`](Papers/arxiv_2511_20881/Defs.lean)):
   - `val_genPeriodDoublingSeq_three_seven_mod_two_ne`: witnesses
     `(genPeriodDoublingSeq 3 7).1 % (3 - 1) ≠ (genPeriodDoublingSeq 2 7).1`.
   - `exists_val_genPeriodDoublingSeq_mod_pred_ne`: for every $k \ge 3$, constructs $n$ with
     `(genPeriodDoublingSeq k n).1 % (k - 1) ≠ (genPeriodDoublingSeq 2 n).1`.
   - `val_genPeriodDoublingSeq_mod_dvd` and `val_genPeriodDoublingSeq_mod_two`: prove the exact
     divisor reduction $\mathbf{P}_k(n) \bmod d = \mathbf{P}_d(n)$ for $d \mid k$ and $2 \mid k$.

---

### 2. Boundary $n = k - 1$ and $i = k - 1$ in Theorem 3 (Section 3, lines 350–376)

1. **Source location**: `arXiv:2511.20881v1`,
   `Ernest-Hamdi_Kernel_words.tex`, Section 3, Theorem 3,
   lines 350–386.
2. **Explanation**:
   Theorem 3 states for $n \ge k - 1$ and $i \in \{1, 2, \ldots, k - 1\}$ that the longest common
   prefix of $\bigl(\prod_{j = n - (i + 1)}^{n - k} W_j\bigr) W_{n - 1}
   \bigl(\prod_{j = n - 2}^{n - i} W_j\bigr)$ and $W_n$ is $p_{n - i}$. At $n = k - 1$, the
   lower product limit $n - k = -1$ references an undefined word $W_{-1}$ (explicitly written at
   lines 373–376), and when $n = k - 1$ and $i = k - 1$ ($k \ge 2$), $W_{k - 2}$ is already a
   prefix of $W_{k - 1}$ and both words begin with $0$, so their longest common prefix is never
   $p_0 = \varepsilon$. Even for $k = 3, n = 2, i = 2$, neither omitting negative indices
   ($W_1 W_0$) nor truncating bounds in $\mathbb{N}$ gives $\varepsilon$ against $W_2 = 0102$.
3. **Compiling Lean counterexamples and amended theorems** ([`MirrorProduct.lean`](Papers/arxiv_2511_20881/MirrorProduct.lean)):
   - `isPrefix_genPeriodDoublingWord_sub_two_sub_one` and
     `commonPrefix_genPeriodDoublingWord_sub_two_append_ne`: prove $W_{k - 2}$ is a prefix of
     $W_{k - 1}$ and `commonPrefix (W_{k-2} ++ extra) W_{k-1} ≠ p_0` for all $k \ge 1$.
   - `isPrefix_genPeriodDoublingWord_three_one_two` and
     `commonPrefix_genPeriodDoublingWord_three_two_ne`: explicit $k = 3, n = 2, i = 2$
     counterexamples for both omitted negative indices and $\mathbb{N}$-truncated bounds.
   - `commonPrefix_descWordProd_genPeriodDoublingWord` ($n \ge k$, $1 \le i \le k - 1$) and
     `commonPrefix_descWordProd_genPeriodDoublingWord_of_add_one_le` ($n \ge k - 1$, $i + 1 \le n$):
     exact amended statements.

---

### 3. Binary Parity vs Period-$k$ Branching in Definition 3 (Section 4.1, lines 421–439)

1. **Source location**: `arXiv:2511.20881v1`,
   `Ernest-Hamdi_Kernel_words.tex`, Section 4.1, Definition 3,
   lines 421–439.
2. **Explanation**:
   For $i > k + 2$, Definition 3 branches on whether $i$ is even ($R_i = 0^{-1} s_k(R_{i - 1})$) or
   odd ($R_i = s_k(R_{i - 1}) 0$). For $k = 2$, evenness coincides with $i \not\equiv 1 \pmod{2}$.
   For $k \ge 3$, branching literally on `Even i` disagrees with the kernel numbers $r_i$ of
   Definition 2 and with the structural decompositions of Definition 8, Theorem 5,
   Lemma 3, Proposition 3, Theorem 6, and Example 3:
   - at $k = 4, i = 7$, the literal parity recursion gives length $11 \neq 9 = r_7$;
   - at $k = 3, i = 9$, the literal parity recursion gives length $75 \neq 73 = r_9$.

   Replacing `Even i` by $i \not\equiv 1 \pmod{k}$ (equivalently, $s_k(R_{i - 1})0$ iff
   $i \equiv 1 \pmod{k}$) yields $|R_i| = r_i$ and makes every subsequent theorem in Section 4 hold.
3. **Compiling Lean counterexamples and amended definitions** ([`KernelWords.lean`](Papers/arxiv_2511_20881/KernelWords.lean)):
   - `kernelWord_two_eq_kernelWordLiteralParity`: proves agreement for $k = 2$.
   - `length_kernelWordLiteralParity_four_seven_ne` and
     `length_kernelWordLiteralParity_three_nine_ne`: prove the length mismatches at $(k, i) = (4, 7)$
     and $(3, 9)$.
   - `kernelWord` and `length_kernelWord`: period-$k$ kernel words satisfying $|R_i| = r_i$ for all
     $k \ge 2$ and $i \ge 0$.

---

### 4. Gap Sequences in Definition 7 and Period-$k$ Scope of Proposition 4 (Section 4.2.2, lines 511–526, 798–812)

1. **Source location**: `arXiv:2511.20881v1`,
   `Ernest-Hamdi_Kernel_words.tex`, Section 4.2.2, Definition 7
   (lines 511–526), Theorem 6 (lines 707–724), Corollary 1 (lines 787–796), and Proposition 4
   (lines 798–812).
2. **Explanation**:
   - **Definition 7**: The display writes $G_n = p_n$ for $0 \le n \le k - 2$, applies
     $s_k / \tilde{s}_k$ for $n \in \{k - 1, k\}$, and writes $G_n = s_k(G_{n - 1})0$ for all
     $n \ge k + 1$. For every $k \ge 3$, this literal formula gives $G_1 = p_1 = 0$ of length $1$
     rather than the empty gap $\varepsilon$ between the adjacent first occurrences of $R_1 = 0$ and
     $R_2 = 1$ in $\mathbf{P}_k$, and for $k = 3$ it also disagrees at $n = 2, 3, 4, 6$ (for instance
     $|G_4| = 9 \neq 4$ and $|G_6| = 39 \neq 18$). Comparing against Example 2 ($k = 3$:
     $G_1 = \varepsilon, G_2 = 0, G_3 = 01, G_4 = 1020, G_5 = 020100010$), Example 3 ($k = 4$:
     $G_1, \ldots, G_7$ with lengths $0, 1, 3, 6, 12, 25, 51$), and the occurrence-separation
     identity $o_{n + 1} = o_n + r_n + g_n$:
     1. the initial prefix regime is $G_n = p_{n - 1}$ for $1 \le n \le k - 1$ (with $G_0 = \varepsilon$);
     2. the $k$-periodic rule holds for **all** $n \ge 1$ ($k \ge 3$):
        $G_n = s_k(G_{n - 1})$ when $k \mid n$, $G_n = \tilde{s}_k(G_{n - 1})$ when
        $n \equiv 1 \pmod{k}$, and $G_n = s_k(G_{n - 1})0$ otherwise.
   - **Proposition 4**: The proof writes $g_n = 2 g_{n - 1} + 1$ for all $n \ge k + 1$, giving
     $g_n = (g_{k + 1} + 1) 2^{n - (k + 1)} - 1$. Because $g_n = 2 g_{n - 1}$ whenever $k \mid n$ or
     $n \equiv 1 \pmod{k}$, this formula holds on each within-period block
     $q k + 1 \le n \le (q + 1) k - 1$ (in particular $k + 1 \le n \le 2k - 1$), and fails at
     $n = 2k$ for every $k \ge 3$ (e.g. $k = 3$: $g_6 = 18 \neq 19$). Globally, for all $k \ge 2$
     and $n \ge 1$, the exact invariant $2 g_n + 3 r_n = 2^n - 1$ (if $k \mid n$) or $2^n + 1$
     (otherwise) holds.
3. **Compiling Lean counterexamples and amended theorems** ([`GapFactorization.lean`](Papers/arxiv_2511_20881/GapFactorization.lean)):
   - `gapWordLiteral`, `gapWordLiteral_one_ne`, and `gapWordLiteral_three_examples_ne`: define
     the literal Definition 7 recurrence and refute it for every $k \ge 3$ at $n = 1$ as well as at
     $(k, n) = (3, 1), (3, 2), (3, 3), (3, 4), (3, 6)$.
   - `gapWord`, `gapLen_step`, `kernelFirstOcc_succ_eq`, `infSlice_gapWord`,
     `gapWord_eq_infSlice_nthOccurrence`, `infWordProd_kernelWord_append_gapWord`,
     `example2_three_gaps`, and `example3_four_gaps_and_lengths`: prove the period-$k$ recurrence,
     match the exact occurrence-slice gaps in $\mathbf{P}_k$, and recover Examples 2 and 3.
   - `gapLen_three_six_ne_formula` and `gapLen_two_mul_lt_formula`: refute Proposition 4 at
     $(k, n) = (3, 6)$ and for all $k \ge 3$ at $n = 2k$.
   - `gapLen_eq_two_pow_on_block`, `gapLen_eq_two_pow_on_first_block`, and
     `two_mul_gapLen_add_three_mul_kernelNum`: prove the exact blockwise and global length laws.

---

### 5. Missing $+1$ in Lemma 3 Eq. (3) when $k \mid (n + 1)$ (Section 4.2.2, lines 617–623)

1. **Source location**: `arXiv:2511.20881v1`,
   `Ernest-Hamdi_Kernel_words.tex`, Section 4.2.2, Lemma 3,
   Eq. (3), lines 617–623.
2. **Explanation**:
   Eq. (2) writes $W_n = R_1 G_1 \cdots R_n G_n R_{n + 1}[1, c_n]$ where $c_n = r_n + 1$ if
   $k \mid n$ and $c_n = r_n$ otherwise. Eq. (3) then expresses
   $W_{n, 1} = W_n^{-1} W_{n + 1}$, so the trailing prefix of $R_{n + 2}$ is
   $R_{n + 2}[1, c_{n + 1}]$, which has length $r_{n + 1} + 1$ when $k \mid (n + 1)$ and $r_{n + 1}$
   otherwise. In the first branch (`line 619`, $n \equiv 0 \pmod{k}$), $k \ge 2$ implies
   $k \nmid (n + 1)$, so $R_{n + 2}[1, r_{n + 1}]$ is already exact; however, the `otherwise`
   branch (`line 620`, $n \not\equiv 0 \pmod{k}$) omits the subcase $k \mid (n + 1)$ where
   $R_{n + 2}[1, r_{n + 1} + 1]$ is needed. For $k = 3$ and $n = 2$ ($3 \mid 2 + 1$), we have
   $|W_{2, 1}| = 2^2 = 4$, whereas the literal RHS $R_3[1, r_2]^{-1} R_3 G_3 R_4[1, r_3]$ has
   $|R_3| = 1$, $r_2 = 1$, $|G_3| = 2$, and $|R_4[1, r_3]| = r_3 = 1$, giving total length
   $(1 - 1) + 2 + 1 = 3 \neq 4$ (as witnessed by `genPeriodDoublingBlock_one_three_two_ne_literal`),
   while $R_4[1, r_3 + 1] = R_4[1, 2]$ gives the true length $0 + 2 + 2 = 4$.
   Similarly, at line 717 (Theorem 6), `gapStarPrefix k n` is $R_{n + 1}[1, c_n]$ with length $c_n$.
3. **Compiling Lean counterexample and amended theorems** ([`GapFactorization.lean`](Papers/arxiv_2511_20881/GapFactorization.lean)):
   - `genPeriodDoublingBlock_one_three_two_ne_literal`: proves the literal Eq. (3) RHS disagrees
     with $W_{2, 1}$ at $k = 3, n = 2$.
   - `genPeriodDoublingBlock_one_eq_drop_kernel_gap` and `toFreeGroup_genPeriodDoublingBlock_one_eq`:
     prove the repaired `List` and `FreeGroup` identities with $R_{n + 2}[1, c_{n + 1}]$.

---

### 6. Suffix Ambient Block in Theorem 6: $s_k^{n - 2}(2)$ vs $s_k^{n - 2}(0)$ (Section 4.2.2, line 716)

1. **Source location**: `arXiv:2511.20881v1`,
   `Ernest-Hamdi_Kernel_words.tex`, Section 4.2.2, Theorem 6,
   line 716.
2. **Explanation**:
   Line 716 introduces the inverse factor $\ast$ as a suffix of $s_k^{n - 2}(0) = W_{n - 2}$, whereas
   the equation at lines 711–712 cancels $\ast$ on the right against $s_k^{n - 2}(2)$ (and the
   proof lines 756 and 781 explicitly treat $R_{n + 1}[1, c_n]$ as a suffix of $s_k^{n - 2}(2)$).
   Because $s_k^{n - 2}(2)$ ends in $\vartheta_n = n \bmod k$ while $s_k^{n - 2}(0)$ ends in
   $\vartheta_{n - 2} = (n - 2) \bmod k$ and $k \ge 3$, the nonempty prefix $R_{n + 1}[1, c_n]$
   is a suffix of $s_k^{n - 2}(2)$ and is never a suffix of $s_k^{n - 2}(0)$.
3. **Compiling Lean counterexample and amended theorems** ([`GapFactorization.lean`](Papers/arxiv_2511_20881/GapFactorization.lean)):
   - `not_gapStarPrefix_isSuffix_genPeriodDoublingWord`: proves `¬ (gapStarPrefix k n <:+ W_{n-2})`
     for all $k \ge 3$ and $n \ge k + 1$.
   - `gapStarPrefix_isSuffix_block_two`, `gapWord_append_gapStarPrefix_eq`,
     `gapWord_eq_append_take_block_two`, and `toFreeGroup_gapWord_eq`: prove the suffix property in
     $s_k^{n - 2}(2)$ and the resulting `List` and `FreeGroup` Theorem 6 identities.

---

### 7. Domain Restriction $n \ge k$ vs $n \ge 1$ in Definition 8 (Section 4.2.2, lines 540–549)

1. **Source location**: `arXiv:2511.20881v1`,
   `Ernest-Hamdi_Kernel_words.tex`, Section 4.2.2, Definition 8,
   lines 540–549.
2. **Explanation**:
   Definition 8 introduces the decomposition of $\{R_n\}_{n \ge 1}$ in terms of $W_{n - k}$, which
   references a negative word index $n - k < 0$ whenever $1 \le n < k$ (notably at $n = 1 < k$,
   where $1 \equiv 1 \pmod{k}$ selects the first branch containing $W_{1 - k}$). Requiring $n \ge k$
   ensures $W_{n - k}$ is defined (at $n = k$, the `otherwise` branch yields
   $R_k = R_k[1, 1] W_0[1, 0] = R_k \varepsilon$, while Theorem 5 applies it for $n \ge k + 1$).
3. **Formalized theorem** ([`GapFactorization.lean`](Papers/arxiv_2511_20881/GapFactorization.lean)):
   - `kernelWord_eq_wordFactor1_append_genPeriodDoublingWord`: proves the exact decomposition of
     Definition 8 for all $k \ge 2$ and $n \ge k$.

---

### 8. Minor Section 3 Display Typos

- **Line 206**: writes $m \in \mathcal{A}_{k - 2}$ instead of $m \in \mathcal{A}_{k - 1} = \{0, \ldots, k - 2\}$; Remark 1 (lines 243–249) gives the intended range $m \in [|0; k - 2|]$, matching `genPeriodDoublingMorphism` and `genPeriodDoublingExchange` in [`Defs.lean`](Papers/arxiv_2511_20881/Defs.lean).
- **Lines 228–235 and line 278**: the illustrative block display lists $W_{2, k - 2} = 0101$ (for $k \ge 3$) and $W_{3, k - 3} = 01020102$ (for $k \ge 4$), whereas $W_{n, m} = s_k^n(m)$ (line 220 and Lemma 1(2)) yields $W_{2, k - 2} = 0100$ (`genPeriodDoublingBlock_two_sub_two`) and $W_{3, k - 3} = 01020100$ (`genPeriodDoublingBlock_three_sub_three`). Line 278 in the proof of Lemma 1(2) also writes $s_k^{n + 1}(m)$ instead of $s_k^n(m)$, while the lemma statement and proof line 282 use $W_{n, m} = s_k^n(m)$.

## Source & Attribution

- **Title**: *A new factorization of the generalized period-doubling sequences through kernel words
  and gaps sequences*
- **Author(s)**: K. Ernest Bognini (Joseph KI-ZERBO University, Ouagadougou, Burkina Faso),
  Hamdi Ammar (Sfax University, Tunisia)
- **Copyright**: Copyright © 2025 K. Ernest Bognini, Hamdi Ammar (retained by the authors under the
  license)
- **Source**: [`arXiv:2511.20881v1`](https://arxiv.org/abs/2511.20881)
  (`https://arxiv.org/abs/2511.20881`; staged verbatim in
  `Ernest-Hamdi_Kernel_words.tex`;
  arXiv `math.CO`, 2025-11-25; no journal DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), canonical
  URL `https://creativecommons.org/licenses/by/4.0/`, legal code
  `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without
  warranties of any kind (Section 5 of CC BY 4.0; see
  `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules
  ([`Papers/arxiv_2511_20881.lean`](Papers/arxiv_2511_20881/) and `Papers/arxiv_2511_20881/*.lean`),
  this `README.md` are an AI-generated mathematical formalization
  adapted from the source preprint, translating the definitions, theorem statements, and proofs into
  Lean 4 and documenting statement discrepancies in `## Formalization Notes`. No endorsement by or
  affiliation with K. Ernest Bognini or Hamdi Ammar is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, lemmas, propositions, theorems,
  corollaries, remarks, and explicit numerical examples in Sections 2–4 of `arXiv:2511.20881v1`
  (`Ernest-Hamdi_Kernel_words.tex`),
  strictly inside `namespace Papers.arxiv_2511_20881`, including the `1`-indexed subword, word
  product, occurrence-position, and signed factor-gap calculus, the generalized `k`-period-doubling
  substitution and sequence $\mathbf{P}_k$, palindromic prefix and factor preimage theorems,
  longest common prefix and mirror-word product factorizations, kernel numbers and kernel words, the
  unique binary kernel-word factorization of $\mathbf{P}_2$, and the general kernel-word and
  gap-sequence factorization $\mathbf{P}_k = \prod_{i \ge 1} R_i G_i$ for $k \ge 3$ together with
  prefix splittings and gap-length laws.
- **Shared library carriers**: Built directly on `TauCeti.UniformMorphism`, `TauCeti.IsAutomatic`,
  `TauCeti.periodDoubling`, `List.commonPrefixLength`, `List.infPrefix`, `List.infSlice`,
  `List.IsFactorOfInf`, `InfiniteWord.IsRecurrentOneSided`,
  `InfiniteWord.IsUniformlyRecurrentOneSided`, `List.leadingRun`, `List.Palindrome`, and
  `FreeGroup`.
- **Source discrepancies**: Seven statement and index discrepancies in `arXiv:2511.20881v1` (modular
  reduction modulo $k - 1$, the boundary $n = k - 1$ in Theorem 3, parity vs period-$k$ branching in
  Definition 3, index and period-$k$ recurrence conventions in Definition 7 together with the block
  restriction $n \le 2k - 1$ of Proposition 4, the missing $+1$ in Lemma 3 Eq. (3), the suffix
  block $s_k^{n-2}(2)$ vs $s_k^{n-2}(0)$ in Theorem 6, and the $n \ge k$ domain restriction in
  Definition 8) are proved via compiling counterexamples and paired with exact amended theorems in
  `## Formalization Notes`.

## Module Architecture & Source Correspondence

| Module | Lines | Source Coverage (`Ernest-Hamdi_Kernel_words.tex`) |
|:--- | ---: |:--- |
| [`WordGaps.lean`](Papers/arxiv_2511_20881/WordGaps.lean) | 597 | Section 2 (lines 189–198): `wordFactor1`, `commonPrefix`, `descWordProd`, `ascWordProd`, `infWordProd`; Section 4.2.2 (lines 490–510): `occSet`, `nthOccurrence`, `WordGap`, `factorGap`, `initialFactorGap`, `factorGapSet`, `toFreeGroup_factorGap_cancellation` |
| [`Defs.lean`](Papers/arxiv_2511_20881/Defs.lean) | 807 | Section 3 (lines 201–305, 314–333, 340–348): `pdLetter`, `genPeriodDoublingExchange`, `genPeriodDoublingMorphism`, `genPeriodDoublingSubst`, `genPeriodDoublingMirrorSubst`, `genPeriodDoublingSeq`, Remark 1, Lemma 1, Proposition 1, Remark 2, Lemma 2, Definition 1, and modular-reduction formalization note |
| [`Palindromes.lean`](Papers/arxiv_2511_20881/Palindromes.lean) | 561 | Section 3 (lines 306–313, 334–339): zero-run bound `length_le_three_of_isFactorOfInf_replicate_zero`, occurrence pullbacks, Theorem 1 (`palindromic_factor_genPeriodDoublingSubst_tfae`), and Theorem 2 (`palindromic_factor_preimage_dichotomy`) |
| [`MirrorProduct.lean`](Papers/arxiv_2511_20881/MirrorProduct.lean) | 438 | Section 3 (lines 350–398): Theorem 3 (`commonPrefix_descWordProd_genPeriodDoublingWord` and $n = k - 1$ boundary counterexamples) and Theorem 4 (`infWordProd_reverse_genPeriodDoublingWord`, `genPeriodDoublingSeq_eq_mirror_product`) |
| [`KernelWords.lean`](Papers/arxiv_2511_20881/KernelWords.lean) | 771 | Section 4.1 (lines 406–469): `kernelNum`, `mul_kernelNum_sub_one`, `kernelWord`, parity counterexamples, `example1_three_kernelWords_and_nums`, `not_isInfix_kernelWord_succ`; Section 4.2.1 (lines 473–485): Proposition 2 (`infWordProd_kernelWord_two`, `eq_succ_of_strictMono_infWordProd_kernelWord_two`) |
| [`GapFactorization.lean`](Papers/arxiv_2511_20881/GapFactorization.lean) | 989 | Section 4.2.2 (lines 511–853): `gapWord`, `gapWordLiteral` counterexamples, `gapLen`, Remark 3, Example 2, `infWordProd_kernelWord_append_gapWord`, Lemma 3, Definition 8, Theorem 5, Proposition 3, Theorem 6, Corollary 1, Proposition 4 (with $n = 2k$ counterexample and global identity `two_mul_gapLen_add_three_mul_kernelNum`), Example 3, and `WordGap` realizations |
| [`../arxiv_2511_20881.lean`](Papers/arxiv_2511_20881/) | — | Top-level umbrella module `Papers.arxiv_2511_20881` |

# Formalization of arXiv:2504.10088 — *Code Size Constraints in $b$-Symbol Read Channels: A Bound Analysis*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Gyanendra K. Verma, Nupur Patanker, and Abhay Kumar Singh, *Code Size Constraints in $b$-symbol Read Channels: A Bound Analysis*, IEEE Transactions on Information Theory (2025), [arXiv:2504.10088](https://arxiv.org/abs/2504.10088)
- **Source**: `Nupur_trial.tex`
- **Root umbrella**: `Papers/arxiv-2504.10088.lean` (`Papers.arxiv_2504_10088`)
- **`PaperLib` prerequisites authored**:
  - `PaperLib.InformationTheory.Coding.JohnsonElias` (`PaperLib/InformationTheory/Coding/JohnsonElias`)
  - `PaperLib.InformationTheory.Coding.BSymbol` (`PaperLib/InformationTheory/Coding/BSymbol`)
  - `PaperLib.InformationTheory.Coding.BSymbolBounds` (`PaperLib/InformationTheory/Coding/BSymbol`)
- **Reused foundations**:
  - `PaperLib.InformationTheory.Coding.{CyclicCode,KrawtchoukPositivity,PlotkinGriesmer,PrescribedDistance,ProjectiveHamming,SpherePacking}` and `TauCeti.InformationTheory.Coding.{Krawtchouk,MacWilliams.Basic,MinimumDistance.Basic}`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

All differences from the source statements and typographical slips identified in
`Nupur_trial.tex` (*Code Size Constraints in $b$-symbol Read
Channels: A Bound Analysis*, Gyanendra K. Verma, Nupur Patanker, and Abhay Kumar Singh) are
documented below: (1) exact source location,
(2) mathematical explanation of the counterexample, (3) compiling Lean 4 counterexample satisfying
all remaining original hypotheses, and (4) sharp amended theorem(s).

---

### 1. Gilbert–Varshamov lower bound via extension embedding (Section 4, Corollary 4.10)

1. **Source location**: `Nupur_trial.tex`, Section 4, Corollary 4.10 and Example 4.11 (which invokes Corollary 4.10).
2. **Counterexample explanation**: Corollary 4.10 claims that for positive integers $n, d$ with $1 \le d \le n$ (and $1 \le b \le n$, prime power $q$),
   $$A_b(n, d, q) \ge \frac{q^{bn}}{\sum_{i=0}^{d-1} \binom{n}{i}(q^b - 1)^i},$$
   citing Proposition 4.4 ($\delta \colon \mathbb{F}_q^n \hookrightarrow \mathbb{F}_{q^b}^n$) and the Hamming Gilbert bound in $\mathbb{F}_{q^b}^n$. However, $\delta$ is only **injective**, never surjective when $b \ge 2$ and $n \ge 1$ ($\lvert\mathbb{F}_q^n\rvert = q^n < q^{bn} = \lvert\mathbb{F}_{q^b}^n\rvert$): Proposition 4.4 produces **upper** bounds $A_b(n, d, q) \le A_H(n, d, q^b)$, not lower bounds, because a greedy maximal packing of $\mathbb{F}_{q^b}^n$ need not lie in $\delta(\mathbb{F}_q^n)$. Explicitly, at $(b, q, n, d) = (2, 2, 4, 2)$ (satisfying $1 \le b \le n$ and $2 \le d \le n$), every binary code of length $4$ satisfies $A_2(4, 2, 2) \le 2^4 = 16$, whereas the claimed lower bound evaluates to
   $$\frac{2^{2 \cdot 4}}{\binom{4}{0} + \binom{4}{1} \cdot 3} = \frac{256}{13} = 19.6923\dots > 16.$$
3. **Compiling Lean counterexample** (`Papers/arxiv_2504_10088/Bounds.lean`):
   - `Papers.arxiv_2504_10088.erratum_gilbert_counterexample`
4. **Sharp amended theorems**:
   - `TauCeti.pow_le_maxBSymbolCodeCard_mul_bSymbolBallVolume`, `TauCeti.div_bSymbolBallVolume_le_maxBSymbolCodeCard` (`PaperLib/InformationTheory/Coding/BSymbolBounds.lean`): the true $b$-symbol Gilbert–Varshamov lower bound $A_b(n, d, q) \ge q^n / B_b(n, d - 1)$ via maximal packing inside $\mathbb{F}_q^n$.
   - `Papers.arxiv_2504_10088.cor_gilbert_repaired` and `Papers.arxiv_2504_10088.cor_gilbert_bridge` (`Papers/arxiv_2504_10088/Bounds.lean`): the repaired lower bound $q^n / B_b(n, d - 1) \le A_b(n, d, q)$ and the sharp conditional bridge establishing $q^{bn} / \sum_{i=0}^{d-1} \binom{n}{i}(q^b - 1)^i \le A_b(n, d, q)$ whenever $q^{(b-1)n} B_b(n, d - 1) \le \sum_{i=0}^{d-1} \binom{n}{i}(q^b - 1)^i$.

---

### 2. Unbounded linear program due to truncated Krawtchouk dual range $0 \le k \le n$ instead of $0 \le k \le N$ (Section 5, Theorem 5.6; Lemma 5.5)

1. **Source location**: `Nupur_trial.tex`, Section 5, Lemma 5.5 and Theorem 5.6 constraint (3).
2. **Counterexample explanation**: For a concatenated code $C_H \subseteq \mathbb{F}_q^N$ of length $N = \frac{q^b - 1}{q - 1} n$, Delsarte–Krawtchouk positivity holds for all $0 \le k \le N$, and boundedness $\sum_{i=0}^n B_i^b \le q^N$ relies on Krawtchouk column-sum orthogonality $\sum_{k=0}^N K_k^{(q, N)}(x) = q^N \delta_{x, 0}$ summed over **all** $0 \le k \le N$. In Theorem 5.6, constraint (3) restricts $k$ to $0 \le k \le n$ (matching Hamming distance $b = 1$, where $N = n$, but strictly weaker when $b \ge 2$). Consequently, for parameters such as $(b, q, n, d_b) = (3, 2, 5, 2)$ ($N = 35$, $q^{b-1} = 4$) and $(b, q, n, d_b) = (2, 2, 3, 1)$ ($N = 9$, $q^{b-1} = 2$), all Krawtchouk coefficients $K_k^{(2, 35)}(8)$ ($0 \le k \le 5$) and $K_k^{(2, 9)}(2)$ ($0 \le k \le 3$) are nonnegative (`[1, 19, 163, 817, 2536, 4408]` and `[1, 5, 8, 0]`, respectively). Thus $B(T) = (1, 0, T, 0, 0, 0)$ (resp. $(1, T, 0, 0)$) is feasible for every $T \ge 0$ with objective $1 + T \to +\infty$, so the feasible objective set is unbounded above and no maximum exists.
3. **Compiling Lean counterexample** (`Papers/arxiv_2504_10088/LinearProgramming.lean`):
   - `Papers.arxiv_2504_10088.erratum_lpbound_unbounded`
4. **Sharp amended theorems**:
   - `TauCeti.IsBSymbolLPFeasible`, `TauCeti.sum_le_pow_of_isBSymbolLPFeasible`, `TauCeti.exists_isGreatest_bSymbolLPObjective`, `TauCeti.bSymbolLPBound`, `TauCeti.maxBSymbolCodeCard_le_bSymbolLPBound`, `TauCeti.maxBSymbolCodeCard_le_bSymbolLPTruncatedBound` (`PaperLib/InformationTheory/Coding/BSymbolBounds.lean`).
   - `Papers.arxiv_2504_10088.lemma_bSymbol_krawtchouk_positivity`, `Papers.arxiv_2504_10088.thm_lpbound`, and `Papers.arxiv_2504_10088.thm_lpbound_truncated_of_bddAbove` (`Papers/arxiv_2504_10088/LinearProgramming.lean`): proves Krawtchouk positivity and compactness/attainment (`IsGreatest`, bounded by $q^N$) over the full dual range $0 \le k \le N$, plus the conditional truncated bound when the $0 \le k \le n$ objective happens to be `BddAbove` (e.g., at $(2, 2, 11, 10)$ in `example_lp_two_two_eleven_ten`).

---

### 3. Missing primitivity hypothesis on $\xi$ (and $\mathbb{Z}_q$ vs. $\mathbb{F}_q$ mismatch) in Lemma 5.4 (Section 5)

1. **Source location**: `Nupur_trial.tex`, Section 5, Lemma 5.4 and proof of Lemma 5.5.
2. **Counterexample explanation**: Lemma 5.4 states "Let $\xi$ be $q$-th root of unity in complex numbers" without requiring $\xi$ to be a **primitive** $q$-th root of unity. At the trivial $2$-nd root of unity $\xi = 1$ ($1^2 = 1$), taking $q = 2, b = 1, N = 3, i = 1, k = 1$, and $u = (1, 0, 0) \in \mathbb{Z}_2^3$ ($\mathrm{wt}_{\mathrm{H}}(u) = 1$) gives
   $$K_1^{(2, 3)}(1) = 1 \neq 3 = \sum_{\substack{v \in \mathbb{Z}_2^3 \\ \mathrm{wt}_{\mathrm{H}}(v) = 1}} 1^{u \cdot v}.$$
   In addition, the proof of Lemma 5.5 applies Lemma 5.4 over $\mathbb{Z}_q^N$ to vectors $x, y \in C_H \subseteq \mathbb{F}_q^N$; when $q = p^r$ with $r \ge 2$, $\mathbb{F}_q$ is not isomorphic as an additive group to $\mathbb{Z}_q$, so the character identity over $\mathbb{F}_q^N$ requires a primitive additive character of $\mathbb{F}_q$ (such as $\zeta_p^{\mathrm{Tr}_{\mathbb{F}_q / \mathbb{F}_p}(\cdot)}$).
3. **Compiling Lean counterexample** (`Papers/arxiv_2504_10088/LinearProgramming.lean`):
   - `Papers.arxiv_2504_10088.erratum_rootunity_nonprimitive`
4. **Sharp amended theorems**:
   - `TauCeti.sum_hammingNorm_eq_zmod_pow_dotProduct` and `TauCeti.sum_hammingNorm_eq_primitiveChar_to_Complex_dotProduct` (`PaperLib/InformationTheory/Coding/JohnsonElias.lean`).
   - `Papers.arxiv_2504_10088.lemma_rootunity` (requiring `IsPrimitiveRoot ξ q` over `ZMod q`) and `Papers.arxiv_2504_10088.lemma_rootunity_field` (using `AddChar.FiniteField.primitiveChar_to_Complex F` for any finite field `F`) (`Papers/arxiv_2504_10088/LinearProgramming.lean`).

---

### 4. Omitted $i = 0$ ($j = 0$) branch in Lemma 5.3(i) (Section 5)

1. **Source location**: `Nupur_trial.tex`, Section 5, Lemma 5.3(i).
2. **Counterexample explanation**: Lemma 5.3(i) defines
   $$B_j^H(C_H) = \begin{cases} B_i^b(C) & \text{if } j = i q^{b-1} \text{ for all } 1 \le i \le n, \\ 0 & \text{otherwise.} \end{cases}$$
   Restricting $i$ to $1 \le i \le n$ omits $i = 0$ ($j = 0$). For every nonempty code $C$ (e.g. $q = 2, b = 2, n = 2, C = \{0\}$), $B_0^H(C_H) = 1$, whereas $0 \ne i q^{b-1}$ for all $1 \le i \le n$, so the piecewise formula evaluates to $0 \ne 1$ at $j = 0$ (and contradicts part (ii), which sums $B_{j q^{b-1}}^H(C_H)$ starting from $j = 0$).
3. **Compiling Lean counterexample** (`Papers/arxiv_2504_10088/LinearProgramming.lean`):
   - `Papers.arxiv_2504_10088.erratum_aeqb_zero_omitted`
4. **Sharp amended theorem**:
   - `Papers.arxiv_2504_10088.lemma_aeqb` (`Papers/arxiv_2504_10088/LinearProgramming.lean`): extends the index range to $0 \le i \le n$ in part (i) alongside part (ii).

---

### 5. Typographical binder "$r, n$ be positive integers" instead of "$d, n$ be positive integers" in Corollary 4.6 (Section 4)

1. **Source location**: `Nupur_trial.tex`, Section 4, Corollary 4.6.
2. **Counterexample explanation**: The statement reads "Let $q$ be a prime power, and $r, n$ be positive integers satisfying $2 \le d \le n$ and $rn < d$, where $r = 1 - q^{-b}$." This leaves $d$ unquantified while asserting $r$ is a positive integer, whereas for every prime power $q \ge 2$ and $b \ge 1$ we have $r = 1 - q^{-b} \in (0, 1)$, so $r$ is never a positive integer.
3. **Compiling Lean counterexample** (`Papers/arxiv_2504_10088/Bounds.lean`):
   - `Papers.arxiv_2504_10088.erratum_plotb_r_not_posInt`
4. **Sharp amended theorems**:
   - `Papers.arxiv_2504_10088.cor_plotb_real` and `Papers.arxiv_2504_10088.cor_plotb` (`Papers/arxiv_2504_10088/Bounds.lean`): quantify $d, n \in \mathbb{N}$ with $r = 1 - q^{-b} \in (0, 1)$ satisfying $r n < d$.

---

### 6. Computer-search values $A_3(10, 8, 2) = 23$ and $A_3(11, 10, 2) = 12$ (Sections 3 & 4, Example 3.5 and Example 4.11)

1. **Source location**: `Nupur_trial.tex`, Section 3, Example 3.5 and Section 4, Example 4.11.
2. **Counterexample explanation**: The paper claims by computer search that $A_3(10, 8, 2) = 23$ (Example 3.5 and Example 4.11) and $A_3(11, 10, 2) = 12$ (Example 3.5). Both equalities are false:
   - The binary $[10, 5]_2$ linear code spanned by
     `0000100101`, `0001001010`, `0010001001`, `0100001110`, `1000010010`
     has $2^5 = 32$ codewords and exact minimum $3$-symbol distance $8$, proving $A_3(10, 8, 2) \ge 32 > 23$ (and independently establishing $A_3(10, 8, 2) \ge 9$ in Example 4.11 without appealing to Corollary 4.10).
   - The binary $[11, 4]_2$ linear code spanned by
     `00010010011`, `00100100101`, `01000111111`, `10001001110`
     has $2^4 = 16$ codewords and minimum $3$-symbol distance $\ge 10$, proving $A_3(11, 10, 2) \ge 16 > 12$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2504_10088/Recurrence.lean`, `Papers/arxiv_2504_10088/Bounds.lean`):
   - `Papers.arxiv_2504_10088.erratum_ex35_linearCode_ten_five`, `Papers.arxiv_2504_10088.erratum_ex35_A_3_10_8_2_ge_32`
   - `Papers.arxiv_2504_10088.erratum_ex35_linearCode_eleven_four`, `Papers.arxiv_2504_10088.erratum_ex35_A_3_11_10_2_ge_16`
   - `Papers.arxiv_2504_10088.example_gv`
4. **Amended statements**:
   - `Papers.arxiv_2504_10088.example_recurrence_three_two_eleven_ten`, `Papers.arxiv_2504_10088.erratum_ex35_A_3_10_8_2_ge_32`, `Papers.arxiv_2504_10088.erratum_ex35_A_3_11_10_2_ge_16`, and `Papers.arxiv_2504_10088.example_gv` preserve the true inequality $A_3(11, 10, 2) \le 2 A_3(10, 8, 2) \le 2^{11}/23$ (`16 ≤ A_3(11, 10, 2) ≤ 2 * A_3(10, 8, 2)`) and $A_3(10, 8, 2) \ge 32 \ge 9$.

## Source & Attribution

- **Title**: *Code size constraints in b-symbol read channels: A bound analysis*
- **Author(s)**: Gyanendra K. Verma, Nupur Patanker, Abhay Kumar Singh
- **Copyright**: Copyright © 2025 Gyanendra K. Verma, Nupur Patanker, Abhay Kumar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.10088 (`arXiv:2504.10088v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Reusable Foundations (`PaperLib/InformationTheory/Coding/`)**:
   - **`JohnsonElias.lean`**: Defines `TauCeti.maxHammingCodeCard` ($A_H(n, d, q)$) and `TauCeti.maxHammingConstWeightCodeCard` ($A_H(n, d, w, q)$), proves the restricted Johnson bound (Huffman–Pless Thm. 2.3.4), even-distance Johnson bound (Thm. 2.3.8), Elias bound (Thm. 2.5.3), character-sum Krawtchouk identities over finite rings (`ZMod q` with primitive `q`-th roots of unity) and finite fields (`AddChar.FiniteField.primitiveChar_to_Complex`), Krawtchouk column-sum orthogonality, and Delsarte's Hamming LP bound (`TauCeti.hammingLPBound`, with compactness attainment).
   - **`BSymbol.lean`**: Defines the $b$-symbol read map `TauCeti.bSymbolRead` on `TauCeti.cyclicShiftPerm`, $b$-symbol weight/distance, Ding–Zhang–Ge Hamming-to-$b$-symbol weight bounds, center-independent $b$-symbol balls and spheres across arbitrary finite alphabets, minimum $b$-symbol distance, and extremal sizes `TauCeti.maxBSymbolCodeCard` and `TauCeti.maxBSymbolConstWeightCodeCard` (with `bSymbolBallVolume 3 2 11 4 = 23`).
   - **`BSymbolBounds.lean`**: Constructs genuine degree-`b` finite-field extensions via `FiniteField.Extension` (`TauCeti.exists_bSymbolFieldExtension`) and isometric embeddings `TauCeti.bSymbolExtensionEmbed`, establishes the four-block sliding-window inequality and cyclic-splitting recurrence (covering all suffix lengths `m ≥ 0`, including `1 ≤ m < b`), proves the $b$-symbol even/restricted Johnson, Plotkin, sphere-packing, Elias, and true Gilbert–Varshamov bounds, and constructs simplex-code concatenation `TauCeti.bSymbolSimplexConcat` via `TauCeti.simplexCode`, proving $b$-symbol Krawtchouk positivity and compactness attainment for the full $0 \le k \le N$ Delsarte LP bound `TauCeti.bSymbolLPBound`.
2. **Preliminaries (`Papers/arxiv-2504.10088/Preliminaries.lean`)**:
   - Specializes the $b$-symbol metric and extremal sizes to finite-field word spaces `Fin n → F`, proves the $b = 1$ reduction to Hamming metric/balls/extremal sizes, the Ding–Zhang–Ge codeword and minimum-distance bounds, and the Liu–Pan linear $b$-symbol Singleton bound `d_b(C) ≤ min (n - dim C + b) n`, together with exact binary witnesses `A_2(4, 4, 2) = 4` and `A_2(4, 4, 4, 2) = 3`.
3. **Recurrence Relation (`Papers/arxiv-2504.10088/Recurrence.lean`)**:
   - Formalizes Lemma 3.1, Lemma 3.2, Theorem 3.3 ($A_b(n, d, q) \le \frac{q^m}{B_b(m, r)} A_b(n - m, d - 2r - b + 1, q)$), Corollary 3.4 ($b = 2$ specialization), Example 3.5 ($(3, 2, 11, 10)$ recurrence/sphere-packing comparison), and explicit $[10, 5]_2$ and $[11, 4]_2$ binary linear codes disproving the paper's computer-search claims $A_3(10, 8, 2) = 23$ and $A_3(11, 10, 2) = 12$ (Note 6).
4. **Code-Size Bounds (`Papers/arxiv-2504.10088/Bounds.lean`)**:
   - Formalizes Theorem 4.1, Proposition 4.4, Corollary 4.5, amended Corollary 4.6 + Example 4.8 (sharp $8$-word $(7, 7, 2)$ $3$-symbol Plotkin attainment `A_3(7, 7, 2) = 8`), Corollary 4.9, Corollary 4.12, compiling disproofs of Formalization notes 1 (Corollary 4.10) and 5 (`r, n` typo) alongside the repaired $b$-symbol Gilbert–Varshamov bound and Example 4.11.
5. **$b$-Symbol Linear Programming Bound (`Papers/arxiv-2504.10088/LinearProgramming.lean`)**:
   - Formalizes Lemma 5.1 (`lemma_concat_parameters`), Lemma 5.2 (`lemma_weight_enumerator_concat`), amended Lemma 5.3 and Lemma 5.4, Lemma 5.5 ($b$-symbol Krawtchouk positivity), amended Theorem 5.6 (over `0 ≤ k ≤ N`), Corollary 5.7 (Hamming LP bound), compiling disproofs of Formalization notes 2–4, and full verification of Example 5.8 (`(b, q, n, d_b) = (2, 2, 11, 10)`: all 12 Krawtchouk forms, exact LP optimum `40 / 7`, `B_2(11, 4) = 78`, and exact `A_2(11, 10, 2) = 4`).

## Source-to-Lean Correspondence

| Paper Item (`Nupur_trial.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries): $\pi$, $w_b$, $d_b$, $d_b(C)$, Ding–Zhang–Ge Prop., Liu–Pan Singleton, balls/spheres, $A_b$, $b=1$ | `Preliminaries.lean` | `card_field_isPrimePow`, `hammingNorm_add_sub_one_le_bSymbolWeight_le`, `hammingMinDist_add_sub_one_le_bSymbolMinDist_le`, `bSymbolMinDist_le_min_sub_finrank_add`, `card_bSymbolBall_eq_volume`, `maxBSymbolCodeCard_one_eq_maxHammingCodeCard` |
| Section 3, Lemma 3.1 | `Recurrence.lean` | `threeBlockB₁`, `threeBlockB₂`, `threeBlockB₃`, `lemma_three_block_ineq_nat`, `lemma_three_block_ineq` |
| Section 3, Lemma 3.2 | `Recurrence.lean` | `fourBlockA₁`, `fourBlockA₂`, `fourBlockA₃`, `fourBlockA₄`, `lemma_four_block_ineq_nat`, `lemma_four_block_ineq` |
| Section 3, Theorem 3.3 & Corollary 3.4 (`b = 2`) | `Recurrence.lean` | `thm_abnqd_mul`, `thm_abnqd`, `cor_abnqd_two` |
| Section 3, Example 3.5 | `Recurrence.lean` | `example_recurrence_three_two_eleven_ten`, `erratum_ex35_A_3_10_8_2_ge_32`, `erratum_ex35_A_3_11_10_2_ge_16` |
| Section 4, Theorem 4.1 | `Bounds.lean` | `thm_jboundeven_mul`, `thm_jboundeven_denoms_pos`, `thm_jboundeven`, `thm_jboundeven_real`, `thm_jboundeven_witness` |
| Section 4, Proposition 4.4 | `Bounds.lean` | `prop_btoham` |
| Section 4, Corollary 4.5 | `Bounds.lean` | `cor_rjbound_real`, `cor_rjbound` |
| Section 4, Corollary 4.6 & Example 4.8 | `Bounds.lean` | `erratum_plotb_r_not_posInt`, `cor_plotb_real`, `cor_plotb`, `example_plotkin_attainment` |
| Section 4, Corollary 4.9 | `Bounds.lean` | `cor_spb` |
| Section 4, Corollary 4.10 & Example 4.11 | `Bounds.lean` | `erratum_gilbert_counterexample`, `cor_gilbert_repaired`, `cor_gilbert_bridge`, `example_gv` |
| Section 4, Corollary 4.12 | `Bounds.lean` | `cor_elias` |
| Section 5, Lemma 5.1 & Lemma 5.2 | `LinearProgramming.lean` | `simplex_code_parameters`, `lemma_concat_parameters`, `lemma_weight_enumerator_concat` |
| Section 5, Lemma 5.3 | `LinearProgramming.lean` | `hammingDistDist`, `erratum_aeqb_zero_omitted`, `lemma_aeqb` |
| Section 5, Lemma 5.4 & Lemma 5.5 | `LinearProgramming.lean` | `erratum_rootunity_nonprimitive`, `lemma_rootunity`, `lemma_rootunity_field`, `lemma_bSymbol_krawtchouk_positivity` |
| Section 5, Theorem 5.6 & Corollary 5.7 | `LinearProgramming.lean` | `erratum_lpbound_unbounded`, `thm_lpbound`, `thm_lpbound_truncated_of_bddAbove`, `cor_hamming_lpbound`, `cor_hamming_lpbound_primePow` |
| Section 5, Example 5.8 `(2, 2, 11, 10)` | `LinearProgramming.lean` | `example_lp_two_two_eleven_ten` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/InformationTheory/Coding/JohnsonElias.lean` | 1,187 |
| `PaperLib/InformationTheory/Coding/BSymbol.lean` | 1,497 |
| `PaperLib/InformationTheory/Coding/BSymbolBounds.lean` | 1,489 |
| `Papers/arxiv-2504.10088/Preliminaries.lean` | 948 |
| `Papers/arxiv-2504.10088/Recurrence.lean` | 732 |
| `Papers/arxiv-2504.10088/Bounds.lean` | 677 |
| `Papers/arxiv-2504.10088/LinearProgramming.lean` | 1,101 |
| `Papers/arxiv-2504.10088.lean` | 119 |
| **Total (`Papers/arxiv-2504.10088*`)** | **3,577** |
| **Total including new `PaperLib` modules** | **7,750** |

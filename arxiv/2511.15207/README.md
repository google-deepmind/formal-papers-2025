# Generalized Repetition Codes and Their Application to HARQ (`arXiv:2511.15207v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chaofeng Guan, Gaojun Luo, Lan Luo, Yangyang Fei, and Hong Wang,
*Generalized Repetition Codes and Their Application to HARQ* (`arXiv:2511.15207v1`).

## Source & Attribution

- **Title**: *Generalized Repetition Codes and Their Application to HARQ*
- **Author(s)**: Chaofeng Guan, Gaojun Luo, Lan Luo, Yangyang Fei, Hong Wang
- **Copyright**: Copyright © 2025 Chaofeng Guan, Gaojun Luo, Lan Luo, Yangyang Fei, Hong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15207 (`arXiv:2511.15207v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope, Repaired Statements, and Empirical Content

- **Formalized mathematical theorems, definitions, and worked examples**: Every compiled definition
  (Definitions 1–3), lemma (Lemmas 1–4, Lemma 5 [Characteristic Polynomial Lemma], and Lemma 6),
  theorem (Theorems 1–9), Table I pattern count, and worked mathematical example (Examples 1–8) in
  `Generalized_Repetition_Code_A_Coding_Method_for_Boosting_Communication_Reliability.tex`
  (compiled lines 1–2252, stopping at `\end{document}`) is formalized and proved.
- **Verified statement discrepancies and repairs**: Several compiled theorems and lemmas
  (Theorems 1(1), 1(2), 3, 4, 5, 6, Lemma 5 [Characteristic Polynomial Lemma], Theorem 8, and Theorem 9)
  omit necessary side conditions in the preprint text and admit concrete finite-field
  counterexamples. Each discrepancy is established by a public counterexample theorem proved under
  standard Lean axioms and accompanied by a proved theorem with sharpened hypotheses covering all
  intended applications and examples; see [Formalization Notes](#formalization-notes) for details.
- **Empirical / numerical simulation material outside formal theorem scope**:
  - In Example 1 (Figure 5, lines 691–779), all algebraic code parameters,
    exact SBDH/SHDH hierarchies (`ex1CI` and `ex1CII`), multi-round unique-decoding radii, Chase
    majority-voting recovery, and the comparison parameters for the classical $4$-repetition Golay
    code $C_1$ (`[92, 12, 28]_2`) and $4$-symbol Golay code $C_2$ (`bSymbolMinDist 4 = 15`) are
    proved formally (`example1_golay_harq_sbdh_shdh`, `example1_golay_harq_decoding_and_comparison`).
    The Grassl codetable optimal `[92, 12, 40]_2` code $C_3$, the Monte-Carlo AWGN frame error
    rate (FER) curves at SNR = $-5$ dB (Figure 2 in Section I and
    Figure 5 in Section III.B), and the 56 Magma-searched binary $m = 2$ Type-II
    quasi-cyclic codes tabulated in Table II (lines 1829–1933)
    are empirical simulation / database search results rather than formal theorems.
  - Similarly, references to Grassl's codetable optimal `[30, 6]_2` distance $14$ in Example 5 and
    the codetable origin of the `[11, 4, 5]_2` matrix in Example 6 are provenance remarks (while
    the `[11, 4, 5]_2` distance and optimality of Example 6 are proved directly).
  - Uncompiled `%`-commented draft blocks in the source TeX (e.g., commented Algorithm blocks and
    draft theorems `A_repeated_channel_capacity` and `Theo_u_u+v`) are excluded from
    the compiled paper and not formalized.

## Module Architecture

| Module | Summary of Contents |
| :--- | :--- |
| [Papers/arxiv_2511_15207.lean](Papers/arxiv_2511_15207/) | Root export module re-exporting all 19 leaf modules |
| [Defs.lean](Papers/arxiv_2511_15207/Defs.lean) | Block representation (`\phi_m`), block weight/distance, juxtaposition, parity extension, support/full length, projective sum `N_m`, `blockGriesmerBound`, MDS/Griesmer/optimal predicates |
| [RepetitionDefs.lean](Papers/arxiv_2511_15207/RepetitionDefs.lean) | Type-I & Type-II GRCs (Definition 1), regular/non-degenerate predicates, sub-block codes, SBDH & SHDH (Definition 2), hierarchy optimality, `OutperformsExtensionField` |
| [BlockBounds.lean](Papers/arxiv_2511_15207/BlockBounds.lean) | Singleton bounds (Lemmas 1–2), projective flat expansion `projExpandCode` (Definition 3 & Lemma 4), block Griesmer bound (Lemma 3), $b$-symbol/classical/Hamming/extension bridges |
| [HierarchyDecoding.lean](Papers/arxiv_2511_15207/HierarchyDecoding.lean) | SBDH/SHDH reductions at `r = 1, m`, combinatorial multi-round decoding, Chase majority voting, Table I counts, and non-vacuity witnesses |
| [SpectralSubcode.lean](Papers/arxiv_2511_15207/SpectralSubcode.lean) | Span-to-Griesmer subcode bounds, irreducible-charpoly spectral unit & orbit independence, charpoly matrix realization (Lemma 5 + `f(0) ≠ 0` sharpness) |
| [SolomonStiffler.lean](Papers/arxiv_2511_15207/SolomonStiffler.lean) | Solomon–Stiffler punctured Simplex Griesmer codes (Lemma 6) and `[12, 4, 6]_2` concrete witness |
| [CyclicShift.lean](Papers/arxiv_2511_15207/CyclicShift.lean) | Cyclic shift polynomial divisibility bridge, `AtMostOneLinearFactor`, `HasIrredFactorDegGeTwo`, `kappaDeg`, cyclic orbit linear independence |
| [QuasiCyclicGriesmer.lean](Papers/arxiv_2511_15207/QuasiCyclicGriesmer.lean) | $1$-generator quasi-cyclic block linear independence and strict Solomon–Stiffler block-Griesmer step inequality |
| [TypeIBounds.lean](Papers/arxiv_2511_15207/TypeIBounds.lean) | Improved Griesmer bounds for Type-I GRCs (Theorem 1 + counterexamples + Example 2) and cycle-length SBDH Singleton bound (Theorem 2 + sharpness) |
| [TypeICyclicBase.lean](Papers/arxiv_2511_15207/TypeICyclicBase.lean) | Shared cyclic shift, parity-check irreducibility, and `checkPolySteps` minimum-distance verification tools |
| [TypeICyclic.lean](Papers/arxiv_2511_15207/TypeICyclic.lean) | Cyclic Type-I regular GRC SBDH bound (Theorem 3 + repeated-linear-factor counterexample + Example 3) |
| [TypeIExtendedCyclic.lean](Papers/arxiv_2511_15207/TypeIExtendedCyclic.lean) | Extended cyclic shift `extendedCyclicPerm` and SBDH bound for extended cyclic Type-I GRCs (Theorem 4) |
| [TypeIQuasiCyclic.lean](Papers/arxiv_2511_15207/TypeIQuasiCyclic.lean) | Quasi-cyclic permutation, interleaving equivalence, `deltaCount`, and Type-I QC SBDH bounds (Theorem 5) |
| [GolayExamples.lean](Papers/arxiv_2511_15207/GolayExamples.lean) | Binary `[23, 12, 7]_2` & ternary `[11, 6, 5]_3` cyclic Golay codes, 179-orbit decomposition, and exact SBDH for Type-I Golay and extended Golay GRCs (Example 4) |
| [GolayHARQExample.lean](Papers/arxiv_2511_15207/GolayHARQExample.lean) | Exact SBDH/SHDH, multi-round unique decoding, Chase majority voting, and $C_1/C_2$ comparison for binary Golay HARQ GRCs (Example 1) |
| [TypeIIBounds.lean](Papers/arxiv_2511_15207/TypeIIBounds.lean) | `IsProjectivelyInvertible`, SHDH–SBDH trade-off (Theorem 6 + counterexample + Example 5), irreducible-charpoly Type-II SBDH bound (Theorem 7 + Example 6) |
| [SolomonStifflerTypeII.lean](Papers/arxiv_2511_15207/SolomonStifflerTypeII.lean) | Solomon–Stiffler SBDH-optimal Type-II GRCs (Theorem 8 + existence + two counterexamples + Example 7) |
| [TypeIIQuasiCyclic.lean](Papers/arxiv_2511_15207/TypeIIQuasiCyclic.lean) | $1$-generator Type-II quasi-cyclic SHDH & repaired SBDH lower bounds (Theorem 9 + reducible-`h` counterexample) |
| [TypeIIQuasiCyclicExamples.lean](Papers/arxiv_2511_15207/TypeIIQuasiCyclicExamples.lean) | Type-II QC identification of Example 5 and `[30, 6, 20]_{11}` fractional-MDS / `[15, 4]_2` witness surpassing Theorem 2 (Example 8) |

## Source-to-Lean Correspondence

| Paper Item (lines) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Sec. II block metric & $\phi_m$ (L248–291) | `toBlockArray`, `toBlockMatrix`, `blockWeight`, `blockDist`, `blockMinDist`, `juxtaposeCodes`, `extendedCode`, `IsFullLength`, `projSum`, `blockGriesmerBound`, `IsBlockMDS`, `IsFractionalBlockMDS`, `IsOptimalBlockCode` | Formalized |
| Sec. II $b$-symbol bridge (L287–290, L465–466) | `toBlockArray_regularTypeIGRCMap_cyclicShiftPerm`, `regularTypeIGRC_cyclicShiftPerm_equiv_bSymbol` | Formalized |
| Lemma 1 (Singleton Bound, L295–300) | `blockSingletonBound` | Formalized |
| Lemma 2 ($b$-symbol Singleton Bound, L306–311) | `bSymbolSingletonBound` | Formalized |
| Lemma 3 (Griesmer Bound, L316–322) | `blockGriesmerBound_le_mul_projSum` | Formalized |
| Sec. II $\mathbb{F}_{q^m}$ code restriction (L328) | `restrictExtensionFieldWord`, `restrictExtensionFieldCode`, `restrictExtensionFieldCode_parameters`, `OutperformsExtensionField` | Formalized |
| Sec. II.D–E perm cycles & $\kappa(g(x))$ (L353–400) | `maxCycleLen`, `kappaDeg`, `quasiCyclicPerm`, `isQuasiCyclicCode_reindex_iff` | Formalized |
| Def. 1 (Generalized Repetition Codes, L419–439) | `typeIGRCCode`, `typeIIGRCCode`, `IsTypeIGRC`, `IsTypeIIGRC`, `IsRegularTypeIGRC`, `IsRegularTypeIIGRC`, `IsNonDegenerateTypeIGRC`, `IsNonDegenerateTypeIIGRC` | Formalized (see notation note in [RepetitionDefs.lean](Papers/arxiv_2511_15207/RepetitionDefs.lean)) |
| Classical repetition & Type-I Hamming (L430, L468) | `blockMinDist_typeIGRCCode_const_one`, `hammingMinDist_typeIGRCCode` | Formalized |
| Def. 2 (Sub-Block Distance & Hierarchies, L473–535) | `subBlockCode`, `subBlockCodeFinset`, `subBlockMinDist`, `subHammingMinDist`, `IsSBDHOptimalTypeI`, `IsSBDHOptimalTypeII`, `IsSHDHOptimalTypeII` | Formalized |
| Table I & multi-round decoding (L538–594, Fig. 2–3) | `correctable_pattern_types_counts`, `blockDist_unique_decoding`, `blockWeight_error_detection`, `subBlockCodeFinset_unique_decoding`, `subBlockCodeFinset_hamming_unique_decoding`, `chaseMajorityVote_unique_decoding` | Formalized |
| Example 1 (Figure 5, L691–748) | `example1_golay_harq_sbdh_shdh`, `example1_golay_harq_decoding_and_comparison` | Formalized (mathematical part; $C_3$/FER plot empirical) |
| Def. 3 $\mathfrak{X}_m(\mathcal{G}_m), \mathfrak{X}_m(\mathcal{C})$ (L1005–1010) | `projExpandMap`, `projExpandGenMatrix`, `projExpandCode`, `projExpandCode_generatedBy_eq` | Formalized |
| Lemma 4 (Projective Flat Expansion, L1014–1023) | `projExpandCode_parameters_and_weightDistribution` | Formalized |
| Theorem 1 (Improved Block Griesmer Bound, L1026–1085) | `typeIGRCCode_improved_griesmer_lt`, `typeIGRCCode_improved_griesmer_eq`, `counterexample_theorem1_part1_eps_pos`, `counterexample_theorem1_part2_eps_zero` | Repaired with counterexamples (see [Formalization Notes](#formalization-notes)) |
| Example 2 (L1093–1100) | `example2_nonexistence_typeIGRC` | Formalized |
| Theorem 2 (Type-I SBDH Singleton Bound, L1116–1148) | `subBlockMinDist_regularTypeIGRC_le`, `subBlockMinDist_typeIGRCCode_regular_le`, `exists_sharp_subBlockMinDist_regularTypeIGRC` | Formalized |
| Theorem 3 (Cyclic Type-I SBDH Lower Bound, L1166–1183) | `subBlockMinDist_regularTypeIGRC_cyclic_ge`, `counterexample_theorem3_repeated_linear_factor` | Repaired with counterexample (see [Formalization Notes](#formalization-notes)) |
| Example 3 (L1188–1199) | `example3_simplex_and_hamming_sbdh` | Formalized |
| Theorem 4 (Extended Cyclic Type-I SBDH Bound, L1206–1225) | `subBlockMinDist_regularTypeIGRC_extendedCyclic_ge` | Repaired parity-check condition (see [Formalization Notes](#formalization-notes)) |
| Example 4 (L1251–1257) | `example4_golay_and_extended_golay_sbdh` | Formalized |
| Theorem 5 (Quasi-Cyclic Type-I SBDH Bounds, L1262–1283) | `subBlockMinDist_regularTypeIGRC_quasiCyclic_bounds` | Repaired parity-check condition (see [Formalization Notes](#formalization-notes)) |
| Theorem 6 (Type-II SHDH–SBDH Trade-off, L1451–1475) | `subHammingMinDist_typeIIGRC_tradeoff`, `subHammingMinDist_typeIIGRC_le`, `counterexample_theorem6_singular_combination` | Repaired with counterexample (see [Formalization Notes](#formalization-notes)) |
| Example 5 (L1480–1489) | `example5_typeII_tradeoff_check`, `example5_typeIIGRCCode_eq_oneGen` | Formalized |
| Lemma 5 (Characteristic Polynomial Lemma, L1495–1497) | `exists_charpoly_eq`, `exists_isUnit_charpoly_eq`, `not_exists_isUnit_charpoly_X_pow` | Repaired with counterexample (see [Formalization Notes](#formalization-notes)) |
| Theorem 7 (Irreducible-Charpoly Type-II SBDH Bound, L1502–1532) | `subBlockMinDist_regularTypeIIGRC_irreducible_charpoly_ge` | Formalized |
| Example 6 (L1564–1583) | `example6_sbdh_optimal_eleven_four_five` | Formalized |
| Lemma 6 (Solomon–Stiffler Codes, L1587–1592) | `exists_solomonStiffler_linearCode`, `griesmerBound_solomonStiffler_eq` | Formalized |
| Theorem 8 (Solomon–Stiffler SBDH-Optimal Type-II GRCs, L1598–1709) | `sbdhOptimal_typeIIGRC_of_solomonStiffler`, `exists_sbdhOptimal_solomonStiffler_typeIIGRC`, `counterexample_theorem8_k1_eq_one_delta_max`, `counterexample_theorem8_reducible_no_eigenvalue` | Repaired with counterexamples (see [Formalization Notes](#formalization-notes)) |
| Example 7 (L1720–1725) | `example7_twentyfour_five_typeIIGRC` | Formalized |
| Theorem 9 (Type-II Quasi-Cyclic SHDH & SBDH Bounds, L1732–1760) | `subHammingMinDist_oneGenTypeIIQuasiCyclic_ge`, `subBlockMinDist_oneGenTypeIIQuasiCyclic_ge`, `subBlockMinDist_oneGenTypeIIQuasiCyclic_ge_of_strictMono_deg`, `counterexample_theorem9_reducible_h` | Repaired with counterexample (see [Formalization Notes](#formalization-notes)) |
| Example 8 (L1800–1811) | `example8_typeII_beats_typeI_mds_bound` | Formalized |
| Table II (Good Type-II GRCs, L1829–1933) | — | Empirical Magma table (not proved) |

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing Chaofeng
Guan, Gaojun Luo, Lan Luo, Yangyang Fei, and Hong Wang, *Generalized Repetition Codes and Their
Application to HARQ* (`arXiv:2511.15207v1`), in
`Generalized_Repetition_Code_A_Coding_Method_for_Boosting_Communication_Reliability.tex`.
Every theorem or lemma discrepancy in Sections 1–6 below holds under all standing assumptions of
the paper, is accompanied by a compiling counterexample theorem proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2511_15207`, and is
paired with a proved repaired theorem retaining full coverage of the paper's examples and
constructions; Section 7 records minor typographical corrections in worked examples.

---

### 1. Theorem 1 (Improved Block Griesmer Bound, lines 1026–1085)

### Statement Discrepancy

Let $N_m = (q^m - 1)/(q - 1)$, $t = \lceil q^{m-1} d_m / q^{k-1} \rceil$, $s = \mathrm{posMod}(t,
N_m) \in \{1, \ldots, N_m\}$ (representing $s \equiv \lceil d_m / q^{k-m} \rceil \pmod{N_m}$ with
$s = m$ included in Part (2)), and $n^* = \mathrm{posMod}(n, N_k)$ (or $n \bmod N_k$). For a
non-degenerate $[(n, m), k, d_m]_q$ Type-I GRC $\mathcal{C}$, Theorem 1 states:
1. If $m > s$, then $n N_m \ge g_{q, m}(k, d_m) + m - s$.
2. If $s = m$ and $m n^* > N_k$, then $n N_m \ge g_{q, m}(k, d_m) + 1$.

Both parts omit hypotheses required by the pigeonhole step in the proof:
- **Part (1) ($\epsilon \ge 1$, lines 1066–1070)**: Writing $t = \epsilon N_m + s$, the proof bounds
  the maximum point multiplicity inside $\mathcal{C}$ ($\ge m(\epsilon + 1)$) and inside the
  complementary $N_m - m$ blocks ($\ge \epsilon(N_m - m)$) separately. Because separate pigeonhole
  arguments need not select the *same* projective point $\mathbf{p} \in PG(k - 1, q)$ across the two
  parts when $\epsilon \ge 1$, total multiplicity $\epsilon N_m + m$ requires the global bound
  $n N_m > (\epsilon N_m + m - 1) N_k = (t - s + m - 1) N_k$ (whereas for $\epsilon = 0$, $t < m$,
  $k \ge 2$ and linear independence of the rows of $G$ already guarantee a nonzero column of $G$
  yielding $m$ points in $\mathfrak{X}_m(\mathcal{C})$ along one direction, without requiring
  `IsFullLength`).
- **Part (2) (lines 1073–1084)**: Even at $\epsilon = 0$, $m n^* > N_k$ does not force total
  multiplicity $m + 1$: when $q = 2, m = 2, k = 2$, $N_m = 3, N_k = 3$, and $n = n^* = 2$, we have
  $m n^* = 4 > 3 = N_k$, while $n N_m = 6$ and $g_{2, 2}(2, 2) = 6$, so $n N_m = 6 < 7 =
  g_{2, 2}(2, 2) + 1$ (because two lines in $PG(1, 2)$ can meet the complementary points with
  multiplicity $2$ instead of $3$). For any $\epsilon \ge 0$, guaranteeing a point of multiplicity
  $\epsilon N_m + m + 1$ requires $n N_m > (\epsilon N_m + m) N_k = t N_k$.

### Lean Counterexamples and Repairs (`TypeIBounds.lean`)

- **Part (1) counterexample**: `counterexample_theorem1_part1_eps_pos` constructs an explicit
  regular, non-degenerate, full-length $[(4, 2), 2, 4]_2$ Type-I GRC over $\mathbb{F}_2$ with
  $t = 4$, $s = 1 < 2$, $\epsilon = 1$, and $4 N_2 = 12 < 13 = g_{2, 2}(2, 4) + 2 - s$.
- **Part (2) counterexample**: `counterexample_theorem1_part2_eps_zero` constructs an explicit
  regular, non-degenerate, full-length $[(2, 2), 2, 2]_2$ Type-I GRC over $\mathbb{F}_2$ with
  $t = 2$, $s = 2 = m$, $n^* = 2$, $2 n^* = 4 > 3 = N_2$, and $2 N_2 = 6 < 7 = g_{2, 2}(2, 2) + 1$.
- **Repaired theorems**: `typeIGRCCode_pigeonhole_griesmer`, `typeIGRCCode_improved_griesmer_lt`
  (requiring `t < m ∨ (t - s + m - 1) * N_k < n * N_m`), and
  `typeIGRCCode_improved_griesmer_eq` (requiring `((t - 1) / N_m * N_m + m) * N_k < n * N_m`, i.e.
  $t N_k < n N_m$). The $\epsilon = 0$ (`t < m`) branch covers Example 2 in full without assuming
  `IsFullLength` (`example2_nonexistence_typeIGRC`).

---

### 2. Theorems 3, 4, and 5 (Cyclic, Extended Cyclic, and Quasi-Cyclic Type-I SBDH Bounds, lines 1166–1283)

### Statement Discrepancy

Theorem 3 (lines 1166–1183) asserts that for an $[n, k, d]_q$
cyclic code $C$ with generator polynomial $g(x)$ and $m \le \kappa(g(x))$, the regular Type-I GRC
$C_{\pi, m}$ satisfies $\mathbf{d}_r(C_{\pi, m}) \ge g_q(r, d)$ for $1 \le r \le m$. Theorems 4
(lines 1206–1225) and 5 (lines 1262–1283)
apply Theorem 3 to extended cyclic codes and $1$-generator quasi-cyclic codes under the same bound
$m \le \kappa(g(x))$.

However, $\kappa(g(x))$ (Definition at lines 381–384) takes the minimum degree over irreducible
factors of the parity-check polynomial $h(x) = (x^n - 1)/g(x)$ of degree $\ge 2$, ignoring linear
factors. When $h(x)$ has multiple linear factors (counted with multiplicity) or no irreducible
factor of degree $\ge 2$, a codeword $\mathbf{c} \in C$ of Hamming weight $< n$ can have $c(x)$
divisible by the degree-$\ge 2$ part of $h(x)$ (giving $\deg(\Delta(x)) > n - \kappa(g(x))$),
causing cyclic shifts $c(x), x c(x), \ldots, x^{m-1} c(x)$ to be linearly dependent even when
$m \le \kappa(g(x))$.

### Lean Counterexample and Repairs (`CyclicShift.lean`, `TypeICyclic.lean`, `TypeIExtendedCyclic.lean`, `TypeIQuasiCyclic.lean`)

- **Counterexample**: `counterexample_theorem3_repeated_linear_factor` (`TypeICyclic.lean`)
  constructs the binary $[14, 5, 6]_2$ cyclic code with generator
  $g(x) = x^9 + x^6 + x^5 + x^4 + x^3 + x + 1$ and parity-check polynomial
  $h(x) = (x + 1)^2 (x^3 + x + 1)$. Here $h$ has an irreducible factor of degree $\ge 2$,
  $\kappa(g(x)) = 3$, and for $m = 3 \le \kappa(g(x))$ and $r = 2$,
  $\mathbf{d}_2(C_{\pi, 3}) \le 7 < 9 = g_2(2, 6)$ because the period-$2$ codeword
  $c(x) = (x^3 + x + 1) g(x) = \sum_{j=0}^6 x^{2j}$ has weight $7 < 14$ and period $2 < 3$.
- **Repaired theorems**: Adding the explicit parity-check hypotheses `AtMostOneLinearFactor h` (the
  linear part of $h$ has degree $\le 1$) and `HasIrredFactorDegGeTwo h` yields valid lower bounds for
  cyclic codes (`subBlockMinDist_regularTypeIGRC_cyclic_ge`), extended cyclic codes
  (`subBlockMinDist_regularTypeIGRC_extendedCyclic_ge`), and $1$-generator quasi-cyclic codes
  (`subBlockMinDist_regularTypeIGRC_quasiCyclic_bounds`, with normalized base block `f 0 = 1`). All
  examples in Section IV.B (Examples 3 and 4) satisfy both hypotheses.

---

### 3. Theorem 6 (Type-II SHDH–SBDH Trade-off, lines 1451–1475)

### Statement Discrepancy

Theorem 6 states that for any $[(n, m), k, d_m]_q$ non-degenerate Type-II GRC $\mathcal{C}$,
$$
\underline{\mathbf{d}}_m(\mathcal{C}) \le q^{m-1} d_m - \left(\frac{q^m - 1}{q - 1} - m\right) \underline{\mathbf{d}}_1(\mathcal{C}).
$$
The definition of *non-degenerate* (Definition 1, line 437) requires only that $I_k, B_1, \ldots,
B_{m-1}$ be linearly independent over $\mathbb{F}_q$. In the proof (lines 1471–1473), removing the
non-basis blocks $\mathbf{p} \circ \mathcal{G}_m = \sum_{r=0}^{m-1} \alpha_r B_r G$ assumes every
nonzero projective linear combination $\sum_{r=0}^{m-1} \alpha_r B_r$ generates the full base code
$C$ (so its minimum Hamming distance is at least $\underline{\mathbf{d}}_1(\mathcal{C})$). Without
invertibility of every nonzero linear combination $\sum_r \alpha_r B_r$, a singular nonzero
combination can map nonzero messages to zero (yielding a block weight $0$ contribution on that
$\mathbf{p}$-slice rather than $\ge \underline{\mathbf{d}}_1(\mathcal{C})$).

### Lean Counterexample and Repairs (`TypeIIBounds.lean`)

- **Counterexample**: `counterexample_theorem6_singular_combination` exhibits a full-length,
  non-degenerate $[(3, 2), 2, 2]_2$ Type-II GRC with $B_0 = I_2$ and $B_1 = \begin{pmatrix} 1 & 1 \\
  0 & 1 \end{pmatrix} \in GL_2(\mathbb{F}_2)$ where $B_0 + B_1$ is singular. It satisfies
  $\underline{\mathbf{d}}_1 = 2$, $d_2 = 2$, and $\underline{\mathbf{d}}_2 = 4 > 2 = 2^{2-1} d_2 -
  (N_2 - 2) \underline{\mathbf{d}}_1$.
- **Repaired theorems**: Replacing bare non-degeneracy with `IsProjectivelyInvertible B`
  (`∀ α ≠ 0, IsUnit (∑ r, α r • B r)`, which holds automatically when $B_r = B_1^r$ for an
  irreducible-charpoly matrix $B_1$ with $m \le k$) yields `subHammingMinDist_typeIIGRC_tradeoff`
  and `subHammingMinDist_typeIIGRC_le`.

---

### 4. Lemma 5 (Characteristic Polynomial Lemma, lines 1495–1497, citing Ling–Luo–Xing 2010)

### Statement Discrepancy

Lemma 5 (the unlabelled Characteristic Polynomial Lemma) asserts that for *any* monic polynomial $f(x)$ of degree $k$ over $\mathbb{F}_q$, there
exists a matrix $B \in GL_k(\mathbb{F}_q)$ whose characteristic polynomial is $f(x)$. Because
$\det(B) = (-1)^k f(0)$, invertibility $B \in GL_k(\mathbb{F}_q)$ holds if and only if $f(0) \neq 0$
(in particular, irreducible polynomials of degree $k \ge 2$ always satisfy $f(0) \neq 0$). (The
source attributes the lemma to Ling, Luo, and Xing, *IEEE Trans. Inf. Theory* 56(8), 2010.)

### Lean Counterexample and Repairs (`SpectralSubcode.lean`)

- **Counterexample**: `not_exists_isUnit_charpoly_X_pow` proves that for every field `F` and every
  `1 ≤ k`, no `B : Matrix (Fin k) (Fin k) F` satisfies `IsUnit B ∧ B.charpoly = X ^ k`.
- **Repaired theorems**: `exists_charpoly_eq` proves companion-matrix realization over any field
  without invertibility, and `exists_isUnit_charpoly_eq` proves realization inside $GL_k(\mathbb{F}_q)$
  under the sharp hypothesis `f.eval 0 ≠ 0` (used to deduce `exists_isUnit_irreducible_charpoly`).

---

### 5. Theorem 8 (Solomon–Stiffler SBDH-Optimal Type-II GRCs, lines 1598–1709)

### Statement Discrepancy

Theorem 8 claims that for any $k > k_1 \ge 1$, $0 \le \Delta \le q - 1$, any
$[(q^k - q^{k_1})/(q - 1) - \Delta, k, q^{k-1} - q^{k_1 - 1} - \Delta]_q$ linear code $C$, and any
$B \in GL_k(\mathbb{F}_q)$ having *no eigenvalue in $\mathbb{F}_q$*, the Type-II GRC generated by
$(G, BG, \ldots, B^{k-1}G)$ is SBDH-optimal. Two conditions need strengthening:
1. **Boundary case $k_1 = 1, \Delta = q - 1$**: In line 1605 of the proof, the paper assumes
   $n = g_q(k, d)$, which fails when $k_1 = 1$ and $\Delta = q - 1$: at $q = 2, k = 3, k_1 = 1,
   \Delta = 1$, we have $n = 5, d = 2$, $g_2(3, 2) = 4 < 5$, and $g_2(2, 2) = 3$, whereas a
   non-SBDH-optimal $[5, 3, 2]_2$ code yields $d_2 = 3 < 4 = \max d_2$.
2. **Irreducibility of characteristic polynomial vs. no $\mathbb{F}_q$-eigenvalues**: Theorem 8
   applies Theorem 7, which assumes `B.charpoly` is *irreducible* over
   $\mathbb{F}_q$, not merely that $B$ has no eigenvalues in $\mathbb{F}_q$. For $k \ge 4$, a matrix
   such as $B_1 = \mathrm{diag}(C_2, C_2)$ (two companion blocks of an irreducible quadratic) has no
   eigenvalues in $\mathbb{F}_q$, yet its minimal polynomial has degree $2 < 4$ and even $B_1^3 = I_4$
   over $\mathbb{F}_2$, breaking linear independence of sub-block rows.

### Lean Counterexamples and Repairs (`QuasiCyclicGriesmer.lean`, `SolomonStifflerTypeII.lean`)

- **Boundary counterexample**: `counterexample_theorem8_k1_eq_one_delta_max` constructs a full-length
  $[5, 3, 2]_2$ code ($q = 2, k = 3, k_1 = 1, \Delta = 1$) and an irreducible-charpoly matrix
  $B_1 \in GL_3(\mathbb{F}_2)$ whose Type-II GRC has `subBlockMinDist C 2 = 3`, alongside another
  $[5, 3, 2]_2$ generator matrix achieving `blockMinDist = 4`, refuting `IsSBDHOptimalTypeII C`.
- **Reducible-charpoly counterexample**: `counterexample_theorem8_reducible_no_eigenvalue` constructs
  a punctured Simplex $[12, 4, 6]_2$ code ($q = 2, k = 4, k_1 = 2, \Delta = 0$) and
  $B_1 = \mathrm{diag}(C_2, C_2) \in GL_4(\mathbb{F}_2)$ with no left or right eigenvalues in
  $\mathbb{F}_2$, whose Type-II GRC has `subBlockMinDist C 2 < 9 = griesmerBound 2 2 6`.
- **Repaired theorems**: `sbdhOptimal_typeIIGRC_of_solomonStiffler` and unconditional existence
  `exists_sbdhOptimal_solomonStiffler_typeIIGRC` add `¬ (k₁ = 1 ∧ Δ = q - 1)` and
  `Irreducible B₁.charpoly`, covering Example 7 in full (`example7_twentyfour_five_typeIIGRC`).

---

### 6. Theorem 9 (Type-II Quasi-Cyclic SHDH & SBDH Lower Bounds, lines 1732–1760)

### Statement Discrepancy

For a $1$-generator Type-II quasi-cyclic code $\mathcal{C}$ with generator
$(f_1(x)g(x), \ldots, f_m(x)g(x))$, $g(x) \mid x^n - 1$, $h(x) = (x^n - 1)/g(x)$,
$1 \le m \le n - \deg(g)$, $\deg(f_1) < \cdots < \deg(f_m)$, and $\gcd(f_i, h) = 1$, Theorem 9
asserts both $\underline{\mathbf{d}}_r(\mathcal{C}) \ge r \cdot \mathrm{d}(C)$ and
$\mathbf{d}_r(\mathcal{C}) \ge g_q(r, \mathrm{d}(C))$.

While the SHDH lower bound $\underline{\mathbf{d}}_r(\mathcal{C}) \ge r \cdot \mathrm{d}(C)$ holds
unconditionally under $\gcd(f_i, h) = 1$, the SBDH proof (lines 1750–1752) conflates $\mathbb{F}_q$-linear
independence of the full-length polynomials $f_i(x) g(x) \bmod (x^n - 1)$ with $\mathbb{F}_q$-linear
independence of $a(x) f_i(x) g(x) \bmod (x^n - 1)$ for every $a(x)$ not divisible by $h(x)$. When
$h(x) = p(x) q(x)$ is reducible, a message polynomial $a(x) = q(x)$ cancels all multiples of $p(x)$,
so linear independence of $a(x) f_i(x) g(x) \bmod (x^n - 1)$ fails whenever the classes
$f_1(x), \ldots, f_m(x)$ are linearly dependent modulo $p(x)$ (even when $\deg(f_1) < \cdots <
\deg(f_m) < \deg(h)$ and $\gcd(f_i, h) = 1$).

### Lean Counterexample and Repairs (`QuasiCyclicGriesmer.lean`, `TypeIIQuasiCyclic.lean`)

- **Counterexample**: `counterexample_theorem9_reducible_h` (`TypeIIQuasiCyclic.lean`) uses the
  $[15, 6, 6]_2$ cyclic code with $h(x) = x^6 + x^5 + x^4 + x^3 + 1 = (x^2 + x + 1)(x^4 + x + 1)$
  and $f_0(x) = x$, $f_1(x) = x^4 + 1$ ($m = 2 \le 6$, $\deg f_0 < \deg f_1 < \deg h$,
  $\gcd(f_i, h) = 1$, $\gcd(f_0, f_1) = 1$), where $a_0(x) = x^2 + x + 1$ satisfies
  $(x^4 + x + 1) \mid (f_0 + f_1)$ and yields a nonzero codeword of block weight
  $8 < 9 = g_2(2, 6)$.
- **Repaired theorems**: `subHammingMinDist_oneGenTypeIIQuasiCyclic_ge` proves the unconditional
  SHDH bound under `∀ s, IsCoprime (f s) h`; `subBlockMinDist_oneGenTypeIIQuasiCyclic_ge` proves the
  SBDH bound under the sharp hypothesis that `f` is `F`-linearly independent modulo every irreducible
  divisor `p ∣ h`; and `subBlockMinDist_oneGenTypeIIQuasiCyclic_ge_of_strictMono_deg` derives this
  when `f` has strictly monotone degrees `< p.natDegree` for every irreducible `p ∣ h`.

---

### 7. Minor Typographical Corrections in Worked Examples

- **Example 4 (line 1252)**: The text prints $[23, 11, 7]_2$ for the binary Golay code
  $\mathcal{G}_1$, whereas line 1254 writes $[(23, 11), 12]_2$ and
  `example4_golay_and_extended_golay_sbdh` (`GolayExamples.lean`) proves `Module.finrank (ZMod 2)
  G₁ = 12` (so $\mathcal{G}_1$ has parameters $[23, 12, 7]_2$).
- **Example 5 (line 1487)**: The text states that by Theorem 6,
  when $\mathbf{d}_2(\mathcal{C}) = 11$, $\underline{\mathbf{d}}_2(\mathcal{C})$ can be at most
  $12$. Evaluating the Theorem 6 bound at $q = 2$, $m = 2$, $d_2 = 11$, and $\underline{\mathbf{d}}_1
  = 6$ gives $2^{2 - 1} \cdot 11 - ((2^2 - 1)/(2 - 1) - 2) \cdot 6 = 16$, which is verified alongside
  the exact code value $\underline{\mathbf{d}}_2(\mathcal{C}_5) = 12 \le 16$ in
  `example5_typeII_tradeoff_check` (`TypeIIBounds.lean`).

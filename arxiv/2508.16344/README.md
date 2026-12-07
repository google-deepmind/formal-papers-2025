# Formalization of `arXiv:2508.16344v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Symplectic Quasi Self-dual, Self-dual, and LCD Codes over Non-unital Rings of Order Six** by Altaf Alshuhail.

## Formalization Notes

The notes below record the statement discrepancies identified in the compiled source
`codes_of_order_6.tex` (`arXiv:2508.16344v1`), together with their
formal counterexamples on the paper's `H₂₃` and `H₃₂` coding-theoretic carriers and the repaired
theorems proved in `Papers/arxiv_2508_16344/`.

---

### 1. Binary Ambient Field Typo in Theorem 4.11 and Line 802 Divisibility Remark

- **Source location**: `codes_of_order_6.tex`
  (`arXiv:2508.16344v1`), Section 4, Theorem 4.11 (lines 774–776)
  and the subsequent prose remark on line 802.
- **Note**:
  1. Theorem 4.11 states that an $H_{32}$-code $\mathcal{C} = a\,\mathcal{C}_a \oplus b\,\mathcal{C}_b$
     of length $n = 2m$ is symplectic self-dual if and only if $\mathcal{C}_a = \mathbb{F}_3^n$ and
     $\mathcal{C}_b$ is a ternary symplectic self-dual code. Because $\mathcal{C}_a \subseteq \mathbb{F}_2^n$
     is the binary component code (compare Theorem 4.2 on line 409,
     $\mathcal{C}^{\perp_S} = a\,\mathbb{F}_2^n \oplus b\,\mathcal{C}_b^{\perp_S}$), $\mathbb{F}_3^n$
     is a typographical carry-over from Theorem 4.10 ($\mathcal{C}_b = \mathbb{F}_3^n$), and
     should read $\mathcal{C}_a = \mathbb{F}_2^n$.
  2. The prose remark at line 802 asserts that symplectic-QSD and symplectic self-dual $H_{32}$-codes
     must have length divisible by $4$ because $\mathcal{C}_b$ must be ternary symplectic self-dual.
     Unlike ternary *Euclidean* self-dual codes (which require $4 \mid n$), the symplectic form on
     $\mathbb{F}_3^{2m}$ is alternating ($\langle v, v \rangle_s = 0$ for every $v$), so every
     $1$-dimensional subspace of $\mathbb{F}_3^2$ is ternary symplectic self-dual and both symplectic
     self-dual and symplectic-QSD $H_{32}$-codes exist at every even length $n = 2m$, including
     $n = 2$ ($4 \nmid 2$).
- **Formal witnesses**:
  - `Papers.arxiv_2508_16344.erratum_sd2_witness` (`Papers/arxiv_2508_16344/QSDAndLCD.lean`):
    constructs the length-$2$ ($m = 1$) $H_{32}$-code `assemble ⊤ (Submodule.span (ZMod 3) {![1, 0]})`,
    proves it is symplectic self-dual with `compA C = ⊤ : LinearCode (ZMod 2) (Fin 2)` of
    cardinality `4 ≠ 9`.
  - `Papers.arxiv_2508_16344.h32_symplecticSelfDual_length_two_witness`
    (`Papers/arxiv_2508_16344/QSDAndLCD.lean`): exhibits both a symplectic self-dual and a
    symplectic-QSD $H_{32}$-code of length $2$ with `¬ (4 ∣ 2)`.
- **Amended statements**:
  - `Papers.arxiv_2508_16344.h32_isSymplecticSelfDual_iff` (`Papers/arxiv_2508_16344/QSDAndLCD.lean`):
    proves `C.IsSymplecticSelfDual ↔ compA C = ⊤ ∧ IsSymplecticSelfDual (compB C)`.
  - `Papers.arxiv_2508_16344.h32_exists_isSymplecticSelfDual_even` and
    `Papers.arxiv_2508_16344.h32_exists_isSymplecticQSD_even` (`Papers/arxiv_2508_16344/QSDAndLCD.lean`):
    construct symplectic self-dual and symplectic-QSD $H_{32}$-codes for every $m : \mathbb{N}$
    (every even length $2m$).

---

### 2. Coordinate Permutations Applied to $\mathcal{C}_b$ over $H_{32}$ in Theorem 5.1

- **Source location**: `codes_of_order_6.tex`
  (`arXiv:2508.16344v1`), Section 5, Theorem 5.1 (lines 933–946).
- **Note**: Theorem 5.1 states that for both $z = 23$ and $z = 32$, fixing a
  compatible pair $(\mathcal{C}_a, \mathcal{C}_b)$ and letting $\{\sigma_1, \dots, \sigma_r\} \subset S_n$
  represent $\mathrm{Aut}(\mathcal{C}_a) \backslash S_n / \mathrm{Aut}(\mathcal{C}_b)$,
  the set $S_{\mathcal{C}_a, \mathcal{C}_b} = \{a\,\mathcal{C}_a + b\,\sigma_i(\mathcal{C}_b) \mid 1 \le i \le r\}$
  is a complete set of permutation-inequivalent symplectic self-orthogonal $H_z$-codes with
  component pair $(\mathcal{C}_a, \mathcal{C}_b)$. While this holds for $z = 23$ (where symplectic
  self-orthogonality depends only on $\mathcal{C}_a$ by Theorem 4.5), over $H_{32}$
  symplectic self-orthogonality depends on $\mathcal{C}_b$, and coordinate permutations need not
  preserve ternary symplectic self-orthogonality. Consequently, for $z = 32$, an entire double coset
  in $\mathrm{Aut}(\mathcal{C}_a) \backslash S_n / \mathrm{Aut}(\mathcal{C}_b)$ can fail
  to contain *any* representative $\tau$ making $a\,\mathcal{C}_a \oplus b\,\tau(\mathcal{C}_b)$
  symplectic self-orthogonal.
- **Formal counterexample**:
  - `Papers.arxiv_2508_16344.erratum_h23sdr_h32_counterexample`
    (`Papers/arxiv_2508_16344/ClassificationErrata.lean`): at $m = 2$ ($n = 4$), take
    $\mathcal{C}_a = \langle(1, 0, 1, 0)\rangle \le \mathbb{F}_2^4$ (binary symplectic self-orthogonal)
    and $\mathcal{C}_b = \langle(1, 0, 0, 0), (0, 1, 0, 0)\rangle \le \mathbb{F}_3^4$ (ternary
    symplectic self-dual, hence symplectic self-orthogonal). For $\sigma = (1\;2) \in S_4$ and
    *every* $\tau \in \mathrm{Aut}(\mathcal{C}_a)\,\sigma\,\mathrm{Aut}(\mathcal{C}_b)$,
    $\tau$ maps $\{0, 1\}$ onto $\{0, 2\}$, so $\tau(\mathcal{C}_b) = \langle e_0, e_2 \rangle$ with
    $\langle e_0, e_2 \rangle_s^{(\mathbb{F}_3)} = 1 \neq 0$, whence
    $a\,\mathcal{C}_a \oplus b\,\tau(\mathcal{C}_b)$ is not symplectic self-orthogonal over $H_{32}$.
- **Amended statements**:
  - For $z = 23$, `Papers.arxiv_2508_16344.h23_doubleCoset_classification` and
    `Papers.arxiv_2508_16344.h23_doubleCoset_finset_classification`
    (`Papers/arxiv_2508_16344/DoubleCosetH23.lean`) prove Theorem 5.1 verbatim.
  - For $z = 32$, `Papers.arxiv_2508_16344.h32_doubleCoset_classification` and
    `Papers.arxiv_2508_16344.h32_doubleCoset_finset_classification`
    (`Papers/arxiv_2508_16344/Classification.lean`) keep $\mathcal{C}_b$ fixed and permute
    $\mathcal{C}_a$ across $\mathrm{Aut}(\mathcal{C}_b) \backslash S_{2m} / \mathrm{Aut}(\mathcal{C}_a)$,
    yielding $S'_{\mathcal{C}_a, \mathcal{C}_b} = \{a\,\sigma_i(\mathcal{C}_a) \oplus b\,\mathcal{C}_b\}$,
    every member of which is symplectic self-orthogonal over $H_{32}$, pairwise permutation-inequivalent,
    and represents every symplectic self-orthogonal $H_{32}$-code with component equivalence class
    $(\mathcal{C}_a, \mathcal{C}_b)$, with cardinality
    $\lvert \mathrm{Aut}(\mathcal{C}_b) \backslash S_{2m} / \mathrm{Aut}(\mathcal{C}_a) \rvert$.

---

### 3. Symplectic Self-Orthogonality on Both Components in Corollary 5.2

- **Source location**: `codes_of_order_6.tex`
  (`arXiv:2508.16344v1`), Section 5, Corollary 5.2 (lines 949–957)
  (contrast Algorithm Step 1 at lines 965–977, which lists only $\mathbb{F}_3^n$ / $\mathbb{F}_2^n$
  for the unconstrained component).
- **Note**: Corollary 5.2 takes both $L_a$ (binary) and $L_b$ (ternary) to consist
  solely of symplectic self-orthogonal codes, and asserts that
  $\bigcup_{\mathcal{C}_a \in L_a, \mathcal{C}_b \in L_b} S_{\mathcal{C}_a, \mathcal{C}_b}$ is the
  set of all symplectic self-orthogonal $H_z$-codes of length $n$. Because a binary (respectively ternary)
  symplectic self-orthogonal code of length $2m$ has size at most $2^m$ (respectively $3^m$), any
  assembled code with both components symplectic self-orthogonal has cardinality at most $6^m$. By
  Theorem 4.5, however, symplectic self-orthogonality over $H_{23}$ puts no constraint
  on $\mathcal{C}_b \le \mathbb{F}_3^{2m}$, and over $H_{32}$ puts no constraint on
  $\mathcal{C}_a \le \mathbb{F}_2^{2m}$; thus codes with cardinality exceeding $6^m$ (for instance
  all symplectic self-dual $H_z$-codes when $m \ge 1$) are omitted. Moreover, the union of
  double-coset families yields a complete set of *permutation-inequivalent* representatives rather than
  every code on the nose.
- **Formal counterexamples**:
  - `Papers.arxiv_2508_16344.erratum_sec5_corollary_h23_counterexample`
    (`Papers/arxiv_2508_16344/ClassificationErrata.lean`): at $m = 1$ ($n = 2$),
    $\mathcal{D} = a\,\langle(1, 0)\rangle \oplus b\,\mathbb{F}_3^2$ is a symplectic self-orthogonal
    $H_{23}$-code of cardinality $18$, whereas any $a\,\mathcal{C}_1 \oplus b\,\sigma(\mathcal{C}_2)$
    with both $\mathcal{C}_1, \mathcal{C}_2$ symplectic self-orthogonal has cardinality $\le 6$ and
    cannot be permutation equivalent to $\mathcal{D}$.
  - `Papers.arxiv_2508_16344.erratum_sec5_corollary_h32_counterexample`
    (`Papers/arxiv_2508_16344/ClassificationErrata.lean`): at $m = 1$ ($n = 2$),
    $\mathcal{D} = a\,\mathbb{F}_2^2 \oplus b\,\langle(1, 0)\rangle$ is a symplectic self-orthogonal
    $H_{32}$-code of cardinality $12$, whereas any $a\,\mathcal{C}_1 \oplus b\,\sigma(\mathcal{C}_2)$
    or $a\,\sigma(\mathcal{C}_1) \oplus b\,\mathcal{C}_2$ with both $\mathcal{C}_1, \mathcal{C}_2$
    symplectic self-orthogonal has cardinality $\le 6$ and cannot be permutation equivalent to
    $\mathcal{D}$.
- **Amended statements**:
  - `Papers.arxiv_2508_16344.h23_symplecticSO_classification` and
    `Papers.arxiv_2508_16344.h32_symplecticSO_classification`
    (`Papers/arxiv_2508_16344/Classification.lean`): for $z = 23$, taking $L_a$ to be a complete
    transversal of permutation-inequivalent binary symplectic self-orthogonal codes and $L_b$ a
    complete transversal of permutation-inequivalent *all* ternary linear codes of length $2m$
    (exchanging roles and permuting $L_a$ for $z = 32$) produces a set of pairwise
    permutation-inequivalent symplectic self-orthogonal $H_z$-codes representing every symplectic
    self-orthogonal $H_z$-codes of length $2m$ uniquely up to permutation equivalence.

---

### 4. Explicit Positivity Hypothesis $0 < m$ in Proposition 4.12

- **Source location**: `codes_of_order_6.tex` (`arXiv:2508.16344v1`), Section 4, Proposition 4.12
  (lines 805–821), invoking the Section 3 standing convention $m \ge 1$ (line 267).
- **Note**: Proposition 4.12 states that the sets $\mathcal{Q}$ and $\mathcal{S}$ of
  symplectic-QSD and symplectic self-dual $H_z$-codes of length $n = 2m$ are disjoint
  ($\mathcal{Q} \cap \mathcal{S} = \emptyset$). Its proof (line 820) explicitly relies on $m > 0$
  (from Section 3, line 267, $m \ge 1$) so that $m \neq 2m$. Because `HzCode z (2 * m)` is
  parameterized over `m : ℕ`, the formalization states `(hm : 0 < m)` explicitly and verifies
  sharpness at $m = 0$, where the trivial length-$0$ code `⊥ : HzCode z (2 * 0)` is both
  symplectic-QSD and symplectic self-dual.
- **Formal witness**:
  - `Papers.arxiv_2508_16344.bot_isSymplecticQSD_and_isSymplecticSelfDual_zero`
    (`Papers/arxiv_2508_16344/QSDAndLCD.lean`): proves `(⊥ : HzCode z (2 * 0)).IsSymplecticQSD`
    and `(⊥ : HzCode z (2 * 0)).IsSymplecticSelfDual`.
- **Formalized statements**:
  - `Papers.arxiv_2508_16344.hzCode_not_isSymplecticQSD_and_isSymplecticSelfDual`,
    `Papers.arxiv_2508_16344.hzCode_disjoint_qsd_selfDual`, and
    `Papers.arxiv_2508_16344.hzCode_qsd_inter_selfDual_eq_empty`
    (`Papers/arxiv_2508_16344/QSDAndLCD.lean`).

## Source & Attribution

- **Title**: Symplectic Quasi Self-dual, Self-dual, and LCD Codes over Non-unital Rings of Order Six
- **Authors**: Altaf Alshuhail
- **Source**: [arXiv:2508.16344](https://arxiv.org/abs/2508.16344) (`arXiv:2508.16344v1`, `codes_of_order_6.tex`)
- **Copyright**: Copyright © 2025 Altaf Alshuhail (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2508_16344/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this adapted work or its maintainers.

## Scope

This formalization covers all definitions, algebraic tables, examples, lemmas, propositions, theorems, and corollaries in the compiled LaTeX body of `arXiv:2508.16344v1` (`codes_of_order_6.tex`, Sections 2–5). Two scope details of the source preprint are noted explicitly:

1. **Unpopulated Section 6**: Section 6 contains only a placeholder line (`"I will add them later on."`) with no formal statements or tables, and the Magma enumeration runs referenced in Section 5 lie outside formal theorem scope.
2. **Compiled source scope**: Commented-out `%` draft blocks in the `.tex` source (e.g. symplectic weight and minimum distance comments) are excluded. Statement discrepancies in the compiled text—together with their formal counterexamples on the paper's genuine carriers and their amended statements—are documented in `## Formalization Notes`.

Every declaration in `Papers.arxiv_2508_16344` is proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Module and Source Map

| Source section / results | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2508_16344/SymplecticCodes.lean` | `sympLeft`, `sympRight`, `symplecticDot`, `symplecticBilin`, `nondegenerate_symplecticBilin`, `symplecticDual`, `IsSymplecticSelfOrthogonal`, `IsSymplecticSelfDual`, `IsSymplecticLCD` |
| Section 2 & Section 5 (Lemmas 5.4–5.5) | `Papers/arxiv_2508_16344/SymplecticEnumeration.lean` | `symplecticDual_symplecticDual`, `finrank_add_finrank_symplecticDual`, `natCard_mul_natCard_symplecticDual`, `permLinearCode`, `permAut`, `permAutEquivPermutationAut`, `symplecticBilin_self_eq_zero`, `natCard_symplecticSelfOrthogonal_finrank_eq`, `natCard_symplecticSelfOrthogonal_finrank_eq_rat`, `prod_symplectic_reflect` |
| Section 3 | `Papers/arxiv_2508_16344/OrderSixRings.lean` | `OrderSixKind`, `OrderSixRing`, `H23`, `H32`, `orderSixRing_add_table`, `orderSixRing_mul_table_h23`, `orderSixRing_mul_table_h32`, `not_exists_left_one`, `idealA`, `idealB`, `twoSidedIdeal_eq_cases`, `isCompl_idealA_idealB`, `idealARingEquiv`, `idealBRingEquiv` |
| Section 3 (`H_z`-codes) | `Papers/arxiv_2508_16344/HzCodes.lean` | `HzCode`, `HzCode.toAdditiveCode`, `HzCode.orderIsoAdditiveCode`, `aVec`, `bVec`, `aCode`, `bCode`, `assemble`, `compA`, `compB`, `assemble_compA_compB`, `disjoint_aCode_bCode`, `aCode_sup_bCode`, `natCard_assemble`, `natCard_hzCode_eq` |
| Section 3 (Remark 3.1, Examples 3.2–3.3) | `Papers/arxiv_2508_16344/HzCodeSymplectic.lean` | `symplecticDot_h23`, `symplecticDot_h32`, `symplecticDot_aVec_add_bVec`, `HzCode.symplecticDual`, `HzCode.IsSymplecticSelfOrthogonal`, `HzCode.IsSymplecticSelfDual`, `HzCode.IsSymplecticQSD`, `HzCode.IsSymplecticNice`, `HzCode.IsSymplecticLCD`, `HzCode.perm`, `HzCode.IsPermutationEquivalent`, `example1Code`, `example2Code` |
| Section 4 (Theorems 4.1–4.7, Corollaries 4.3–4.4) | `Papers/arxiv_2508_16344/Duality.lean` | `h23_symplecticDual_eq`, `h32_symplecticDual_eq`, `h23_natCard_mul_natCard_symplecticDual`, `h32_natCard_mul_natCard_symplecticDual`, `h23_isSymplecticNice_iff`, `h32_isSymplecticNice_iff`, `hzCode_isSymplecticSelfOrthogonal_iff`, `h23_assemble_isSymplecticSelfOrthogonal_and_qsd`, `h32_assemble_isSymplecticSelfOrthogonal_and_qsd` |
| Section 4 (Lemmas 4.8–4.9, Theorems 4.10–4.11, 4.13–4.14, Propositions 4.12, 4.15–4.16) | `Papers/arxiv_2508_16344/QSDAndLCD.lean` | `h23_isSymplecticQSD_iff`, `h32_isSymplecticQSD_iff`, `h23_isSymplecticSelfDual_iff`, `h32_isSymplecticSelfDual_iff`, `erratum_sd2_witness`, `h32_symplecticSelfDual_length_two_witness`, `hzCode_disjoint_qsd_selfDual`, `h23_isSymplecticLCD_iff`, `h32_isSymplecticLCD_iff`, `h23_isPermutationEquivalent_of_isSymplecticSelfDual`, `h23_isPermutationEquivalent_of_isSymplecticLCD`, `h32_isPermutationEquivalent_of_isSymplecticSelfDual`, `h32_isPermutationEquivalent_of_isSymplecticLCD` |
| Section 5 (Theorem 5.1, `z = 23`) | `Papers/arxiv_2508_16344/DoubleCosetH23.lean` | `isPermutationEquivalent_assemble_perm_right_iff`, `isPermutationEquivalent_assemble_perm_left_iff`, `doubleCosetFamilyH23`, `h23_doubleCoset_classification`, `h23_doubleCoset_finset_classification` |
| Section 5 (Theorem 5.1 for `z = 32`, Corollary 5.2) | `Papers/arxiv_2508_16344/Classification.lean` | `doubleCosetFamilyH32`, `h32_doubleCoset_classification`, `h32_doubleCoset_finset_classification`, `h23_symplecticSO_classification`, `h32_symplecticSO_classification`, `exists_h23_symplecticSO_classification`, `exists_h32_symplecticSO_classification` |
| Section 5 counterexamples (Theorem 5.1, Corollary 5.2) | `Papers/arxiv_2508_16344/ClassificationErrata.lean` | `erratum_h23sdr_h32_counterexample`, `erratum_sec5_corollary_h23_counterexample`, `erratum_sec5_corollary_h32_counterexample` |
| Section 5, Example 5.3 (`n = 2`, `H₂₃`) | `Papers/arxiv_2508_16344/ClassificationExamples.lean` | `A₁`, `A₂`, `B₁`, `B₂`, `B₃`, `permAut_A₁`–`permAut_B₃`, `natCard_doubleCoset_A₁_B₁`–`natCard_doubleCoset_example_sum`, `exampleC₁`–`exampleC₇`, `exampleCodes_symplecticQSD_and_card`, `exampleCodes_set_pairwise_not_isPermutationEquivalent`, `existsUnique_exampleCodes_isPermutationEquivalent` |

## Verification

- Build: `lake build`
- Lint: `lake exe runLinter --no-build`
- Module system: `lake exe module-system Papers.arxiv_2508_16344`
- Axiom audit: `lake exe axioms --module Papers.arxiv_2508_16344`

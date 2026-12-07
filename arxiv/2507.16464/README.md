# Minimal Hilbert Basis of the Face-Centered Cubic Grid (`arXiv:2507.16464v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Béla Vizvári, Gergely Kovács, Benedek Nagy, and Neşet Deniz Turgay,
*"Hilbert basis in the face-centered cubic grid"* (arXiv title: *"Hilbert basis in the face-centered
cubic grid -- mathematical proofs"*, [`arXiv:2507.16464v1`](https://arxiv.org/abs/2507.16464),
`FCCHilbert250514_arxiv.tex`), inside namespace
`Papers.arxiv_2507_16464`.

## Source & Attribution

- **Title**: *Hilbert basis in the face-centered cubic grid -- mathematical proofs* (LaTeX title: *Hilbert basis in the face-centered cubic grid*)
- **Author(s)**: Bela Vizvari, Gergely Kovacs, Benedek Nagy, Necet Deniz Turgay
- **Copyright**: Copyright © 2025 Bela Vizvari, Gergely Kovacs, Benedek Nagy, Necet Deniz Turgay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16464 (`arXiv:2507.16464v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in `Papers.arxiv_2507_16464` is proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms and zero open conjectures. The
formalization covers 100% of the mathematical definitions, lemmas, theorems, Table 1
classification, geometric unit-cube realizations (Figures 1–5), and counting proofs in
`arXiv:2507.16464v1`. In Section 5.2, the paper delegates several integer-programming feasibility
checks to LINGO 18.0 (`FCCHilbert250514_arxiv.tex:751, 765–769`); all of these infeasibility
arguments and the completeness proof `fccMinimalHilbertBasis_eq_fccTable1Set` are proved directly
by elementary linear-algebraic and case-splitting arguments in Lean. Four minor literal statement
discrepancies in the preprint are documented with counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Module Architecture

Import the umbrella module `Papers.arxiv_2507_16464` (or any individual leaf module below):

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2507_16464.HilbertBasisGeneral` | Sections 3–4 (`THB1`, `THB2`, `THB3`, `THB3.5`, `TH4`, 1D examples) | `argminSet`, `lexMinSet`, `mem_lexMinSet_iff_toLex_le`, `posSupport`, `polyhedralCone`, `ratPolyhedralCone`, `IsHilbertBasis`, `exists_hilbertBasis_ratPolyhedralCone`, `existsUnique_minimal_isHilbertBasis`, `minimal_isHilbertBasis_line_coprime`, `mem_hilbertBasis_of_support_argmin`, `mem_hilbertBasis_of_lexMin_support_sum`, `notMem_hilbertBasis_kernelNonnegCone_of_support_subset` |
| `Papers.arxiv_2507_16464.FCCGrid` | Section 2 & Section 5 setup (`e001`, Fig. 1) | `fccGrid`, `fccSubgrid`, `pairwise_disjoint_fccSubgrid`, `iUnion_fccSubgrid_eq_fccGrid`, `fccUnitStep`, `fccDiagStep`, `fccStepVec`, `fccMatrix`, `fccCone`, `fccStepSpace`, `fccMinimalHilbertBasis`, `CubeSymm`, `card_cubeSymm`, `actStepSpace_mem_fccMinimalHilbertBasis_iff` |
| `Papers.arxiv_2507_16464.FCCTable1` | Section 5 intro, Table 1 (`tab1`), exactness | `fccType1Example`–`fccType11Example`, `fccType11TwinExample`, `fccTypeSet`, `fccType179Set`, `fccTable1Set`, `pairwise_disjoint_fccTypeSet`, `fccTable1Set_subset_fccMinimalHilbertBasis` |
| `Papers.arxiv_2507_16464.StepSpaceProperties` | Section 5.1 (`TH5`–`TH8`), Thms 3–4 non-vacuity, Errata disproofs | `not_minimal_isHilbertBasis_line_four`, `lexMinSet_coneIntPoints_diff_eq_singleton_zero`, `exists_self_support_in_fccMinimalHilbertBasis`, `fccType1Example_joint_nonvacuity_theorems_three_four`, `notMem_fccMinimalHilbertBasis_of_type179_support_subset`, `notMem_fccMinimalHilbertBasis_of_two_le_unitStep`, `notMem_fccMinimalHilbertBasis_of_same_sign_unit_diag`, `notMem_fccMinimalHilbertBasis_of_three_le_same_sign_diag_sum` |
| `Papers.arxiv_2507_16464.StepSpaceCompleteness` | Section 5.2 (`e501`–`e509`, Type 8/10/11 analysis, completeness) | `SatisfiesSection52Bounds`, `SatisfiesIndicatorLinking`, `SatisfiesType179Inequalities`, `not_feasible_type8_e508`, `not_feasible_type10_e509`, `type8_partner_satisfies_literal_type11_constraints`, `not_feasible_type11_combined_of_type8_excl`, `not_feasible_type11_larger_support`, `fccMinimalHilbertBasis_eq_fccTable1Set` |
| `Papers.arxiv_2507_16464.GeometricCyclesAndCounts` | Sections 5.3 & 6 (Figs. 2–5, `THcases`, Table 1 counts `151` & `91`) | `InUnitCube`, `IsClosedUnitCubeCycle`, `figType1Steps`–`figType11Steps`, `isClosedUnitCubeCycle_figTypeSteps`, `exists_isClosedUnitCubeCycle_of_mem_fccTable1Set`, `card_fccTypeSet`, `card_fccTable1Set`, `card_fccType179Set`, `type1CountingEquiv`–`type11CountingEquiv` |

## Formalization Notes

1. **Line 220 (1D coprime line basis)**: `{p, q, -p, -q}` properly contains `{p, -q}` when `1 < p`
   or `1 < q`, so it is not minimal (`not_minimal_isHilbertBasis_line_four`); `{p, -q}` is minimal
   (`minimal_isHilbertBasis_line_coprime`).
2. **Lines 258, 284 (Theorems 3–4 feasible set `K \ L`)**: Since `0 ∈ K \ L`, `0` is the unique
   minimizer on `K \ L`, contradicting `0 ≠ x*` (`argminSet_coneIntPoints_diff_eq_singleton_zero`,
   `lexMinSet_coneIntPoints_diff_eq_singleton_zero`); puncturing `0` to `(K \ {0}) \ L` resolves
   both theorems (`fccType1Example_joint_nonvacuity_theorems_three_four`).
3. **Lines 319, 389 (Theorem 5 & FCC corollary)**: Omitting `u ≠ v` fails for `u = v`
   (`exists_self_support_in_fccMinimalHilbertBasis`); adding `u ≠ v` matches line 334 of the
   paper's proof (`notMem_fccMinimalHilbertBasis_of_type179_support_subset`).
4. **Lines 756–761 (Section 5.2 Type-11 MIP)**: Without Type-8 support exclusion, `a_1 + a_2 + 2d_4`
   remains feasible (`type8_partner_satisfies_literal_type11_constraints`); adding `x_1 + x_2 + y_{10} ≤ 2`
   (`not_feasible_type11_combined_of_type8_excl`) or `1 ≤ x_{13}, 1 ≤ x_{18}`
   (`not_feasible_type11_larger_support`) restores infeasibility.

All items below concern literal statement discrepancies in the compiled source
`FCCHilbert250514_arxiv.tex` (`arXiv:2507.16464v1`). Each
discrepancy is minor and locally repairable; every literal statement has a public counterexample
theorem proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with a verified sharp repair used to complete all downstream results.

### 1. Coprime 1D Line Basis Minimality (`FCCHilbert250514_arxiv.tex:220`, Section 4)

- **Compiled statement**: For coprime positive integers $p$ and $q$, Section 4 states that
  $H_{p,q} = \{p, q, -p, -q\}$ is a Hilbert basis of the 1D line $\mathbb{R}$ such that none of
  its elements can be deleted without losing the Hilbert basis property.
- **Discrepancy**: Whenever $1 < p$ or $1 < q$, Bézout's identity already generates every integer
  in $\mathbb{Z}$ as a nonnegative integer combination of the strict subset $\{p, -q\}$ (or
  $\{-p, q\}$), so deleting $q$ (and $-p$) preserves the Hilbert basis property.
- **Counterexample theorem**:
  `Papers.arxiv_2507_16464.not_minimal_isHilbertBasis_line_four`
  (`Papers/arxiv_2507_16464/StepSpaceProperties.lean`).
- **Repair**: For coprime $1 < p$ and $1 < q$, the two-element set $\{p e_0, -q e_0\}$ is a
  minimal Hilbert basis distinct from $\{e_0, -e_0\}$, proved in
  `Papers.arxiv_2507_16464.minimal_isHilbertBasis_line_coprime`
  (`Papers/arxiv_2507_16464/HilbertBasisGeneral.lean`).

### 2. Unpunctured Optimization Domain in Theorems 3 and 4 (`FCCHilbert250514_arxiv.tex:258, 284`)

- **Compiled statement**: Theorem 3 minimizes
  $\lvert\mathrm{supp}(x)\rvert$ over $x \in K \setminus L$, and Theorem 4 lexicographically minimizes $(\lvert\mathrm{supp}(x)\rvert, \sum_i x_i)^T$ over
  $x \in K \setminus L$, while  and  require $0 \ne x^*$.
- **Discrepancy**: For any pointed rational polyhedral cone $C \subseteq \mathbb{R}_+^n$ and
  any $L \subseteq H$, the minimal Hilbert basis satisfies $0 \notin H$, so $0 \in K \setminus L$.
  Since $\lvert\mathrm{supp}(0)\rvert = 0$ and $\sum_i 0_i = 0$, the zero vector is the unique
  minimizer on $K \setminus L$, making / incompatible with $0 \ne x^*$.
- **Counterexample theorems**:
  `Papers.arxiv_2507_16464.argminSet_coneIntPoints_diff_eq_singleton_zero`
  (`Papers/arxiv_2507_16464/HilbertBasisGeneral.lean`) and
  `Papers.arxiv_2507_16464.lexMinSet_coneIntPoints_diff_eq_singleton_zero`
  (`Papers/arxiv_2507_16464/StepSpaceProperties.lean`).
- **Repair**: Puncturing the origin from the feasible set to $(K \setminus \{0\}) \setminus L$
  restores consistency and joint non-vacuity. The repaired criteria are proved in
  `Papers.arxiv_2507_16464.mem_hilbertBasis_of_support_argmin` and
  `Papers.arxiv_2507_16464.mem_hilbertBasis_of_lexMin_support_sum`
  (`Papers/arxiv_2507_16464/HilbertBasisGeneral.lean`), and jointly inhabited on `fccCone` in
  `Papers.arxiv_2507_16464.fccType1Example_joint_nonvacuity_theorems_three_four`
  (`Papers/arxiv_2507_16464/StepSpaceProperties.lean`).

### 3. Omitted `u ≠ v` Condition in Theorem 5 and Corollary (`FCCHilbert250514_arxiv.tex:319, 389`)

- **Compiled statement**: Theorem 5 (, line 319) states that if
  $C = \{x \in \mathbb{R}_+^n \mid A' x = 0\}$ and $v \le e$ belongs to $H$, then there is no
  $u \in H$ with $\mathrm{supp}(v) \subseteq \mathrm{supp}(u)$. Its FCC corollary (,
  line 389) asserts the same for $v$ of Types 1–7 and 9.
- **Discrepancy**: Taking $u = v \in H$ gives $\mathrm{supp}(v) \subseteq \mathrm{supp}(v)$
  trivially; line 334 of the source proof explicitly invokes $v \ne u$.
- **Counterexample theorem**:
  `Papers.arxiv_2507_16464.exists_self_support_in_fccMinimalHilbertBasis`
  (`Papers/arxiv_2507_16464/StepSpaceProperties.lean`), witnessing
  $u = v = \mathrm{fccType1Example}$.
- **Repair**: Adding `u ≠ v` yields the sharp statements
  `Papers.arxiv_2507_16464.notMem_hilbertBasis_kernelNonnegCone_of_support_subset`
  (`Papers/arxiv_2507_16464/HilbertBasisGeneral.lean`) and
  `Papers.arxiv_2507_16464.notMem_fccMinimalHilbertBasis_of_type179_support_subset`
  (`Papers/arxiv_2507_16464/StepSpaceProperties.lean`).

### 4. Section 5.2 Type-11 MIP Constraints Without Type-8 Exclusion (`FCCHilbert250514_arxiv.tex:756–761`)

- **Compiled statement**: In Section 5.2, for the Type-11 example $a_1 + a_2 + 2d_7 + 2d_{12} = 0$,
  the text introduces constraints $x_1 = 1$, $x_2 = 1$, $x_{13} + x_{18} \le 3$, and
  $x_{14} + x_{17} \le 3$ alongside `e501`–`e507` and the Type-179 inequalities, asserting that
  after adding the fourth constraint no feasible solution remains.
- **Discrepancy**: The Type-8 minimal Hilbert basis vector $a_1 + a_2 + 2d_4 = 0$
  (in 1-based coordinates, $x_1 = 1, x_2 = 1, x_{10} = 2$, and all other coordinates $0$) has
  $x_{13} + x_{18} = 0 \le 3$ and $x_{14} + x_{17} = 0 \le 3$, avoids every Type-179 support, and
  therefore remains feasible under `e501`–`e507`, Type-179 inequalities, and the four stated
  constraints for every big-$M$ constant $M \ge 2$. (In the full completeness MIP at lines
  765–769, Type-8 constraints would likewise exclude it only via Type-8 support-exclusion or
  larger-support lower bounds.)
- **Counterexample theorem**:
  `Papers.arxiv_2507_16464.type8_partner_satisfies_literal_type11_constraints`
  (`Papers/arxiv_2507_16464/StepSpaceCompleteness.lean`).
- **Repair**: Two complementary repairs restore infeasibility and complete the Section 5.2
  argument:
  1. Adding the Type-8 support-exclusion inequality $x_1 + x_2 + y_{10} \le 2$ gives unique
     characterization `eq_fccType11TwinExample_of_type11_single_constraint_and_type8_excl` under
     $x_{13} + x_{18} \le 3$ and infeasibility `not_feasible_type11_combined_of_type8_excl` when
     combined with $x_{14} + x_{17} \le 3$.
  2. Adding the larger-support lower bounds $1 \le x_{13}$ and $1 \le x_{18}$ directly yields
     infeasibility `not_feasible_type11_larger_support`.

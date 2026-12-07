# Formalization of `arXiv:2501.01152` — *Lattice paths enumerations weighted by ascent lengths*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Discrepancies and omitted hypotheses identified in `main.tex`
(*Lattice paths enumerations weighted by ascent lengths* by Jun Yan, `arXiv:2501.01152`) are
documented below with their exact locations, mathematical explanations, compiling Lean 4
counterexamples satisfying all remaining original assumptions, and amended theorems.

---

### 1. Omitted step-parametrization injectivity and $\mathcal{U} \cap \mathcal{V} = \emptyset$ in Theorems `\label{thm:master}` and `\label{thm:main}` (Section 1, line 60; Section 2, lines 76–79 and 138–146)

1. **Source location**: `main.tex`, Section 1 (line 60), Section 2 Theorem `\label{thm:master}` (lines 76–79), and Section 2 Theorem `\label{thm:main}` Parts A1–A2 (lines 138–146).
2. **Explanation**: Line 60 defines $\mathcal{U} = \{(r_i, s_i) \mid i \in I\}$, $\mathcal{V} = \{(r_i, s_i) \mid i \in J\}$, and $\mathcal{W} = \{(r_i, -1) \mid i \in K\}$ as *sets*, while Theorem `\label{thm:master}` defines the generating functions $U(x, y) = \sum_{i \in I} x^{r_i} y^{s_i}$, $V(x, y) = \sum_{i \in J} x^{r_i} y^{s_i}$, and $W(x) = \sum_{i \in K} x^{r_i}$ as sums over the index sets $I, J, K$.
   - If any of the parametrizations $i \mapsto (r_i, s_i)$ on $I$, $j \mapsto (r_j, s_j)$ on $J$, or $k \mapsto r_k$ on $K$ fails to be injective, the generating series $U, V, W$ count repeated step vectors with multiplicity $\ge 2$, whereas the path set $\mathcal{P}_n$ and ascent-block weight depend only on the underlying sets $\mathcal{U}, \mathcal{V}, \mathcal{W} \subseteq \mathbb{Z}^2$. For example, taking `I = Fin 2` with `(rU, sU) ≡ (1, 1)`, `V = ∅`, `W = {(1, -1)}`, and `f ≡ 1` gives `[x^2] P(x) = 1` (unique Dyck path `[(1, 1), (1, -1)]`), whereas the right-hand side of `\label{thm:master}` has `[x^2] RHS = 2`. Similarly, doubling `V = {(1, 0), (1, 0)}` (`[x^1] LHS = 1 ≠ 2 = [x^1] RHS`) or doubling `W = {(1, -1), (1, -1)}` with `V = {(1, 1)}` (`[x^2] LHS = 1 ≠ 2 = [x^2] RHS`) gives a counterexample to `\label{thm:master}`.
   - Moreover, if $\mathcal{U} \cap \mathcal{V} \neq \emptyset$, then a step in $\mathcal{U} \cap \mathcal{V}$ is summed in both $U(x, y)$ and $V(x, y)$, and the maximal-prefix case split between $\mathcal{U}$ and $\mathcal{V}$ ceases to be disjoint. Explicitly, for $\mathcal{U} = \{(1, 0)\}$, $\mathcal{V} = \{(1, 0)\}$, $\mathcal{W} = \emptyset$ (or $\mathcal{W} = \{(1, -1)\}$ for `\label{thm:main}`), and $f \equiv 1$, we have $p_1 = 1$ (unique path `[(1, 0)]`), whereas both `\label{thm:master}` and `\label{thm:main}` Parts A1 and A2 evaluate the right-hand side at $n = 1$ to $2 \neq 1$.
   - In Theorem `\label{thm:main}`, the hypotheses of `\label{thm:master}` sharpen as follows: Part A1 assumes singleton $\mathcal{U} = \{(1, s)\}$ and $\mathcal{W} = \{(1, -1)\}$ while summing over $J$ in $V(1, x)$, so it requires `Function.Injective fun j ↦ (rV j, sV j)` (without which `V = {(1, 0), (1, 0)}` over `Fin 2`, `U = {(1, 1)}`, `W = {(1, -1)}`, `f ≡ 1`, `n = 1` gives `LHS = 1 ≠ 2 = RHS`) and `Disjoint (stepSetU rU sU) (stepSetV rV sV)`, without needing injectivity on $I$ or $K$. Part A2 assumes singleton $\mathcal{U}, \mathcal{V}, \mathcal{W}$ and has no generating series $U, V, W$ on its right-hand side, so it requires only `Disjoint (stepSetU rU sU) (stepSetV rV sV)`.
3. **Compiling Lean counterexamples** (`MasterCounterexamples.lean` and `LagrangeCounterexamples.lean`):
   - `Papers.arxiv_2501_01152.master_formula_false_without_step_injectivity`
   - `Papers.arxiv_2501_01152.master_formula_false_without_stepV_injectivity`
   - `Papers.arxiv_2501_01152.master_formula_false_without_stepW_injectivity`
   - `Papers.arxiv_2501_01152.master_formula_false_without_disjoint_UV`
   - `Papers.arxiv_2501_01152.main_A1_false_without_disjoint_UV`
   - `Papers.arxiv_2501_01152.main_A1_false_without_stepV_injectivity`
   - `Papers.arxiv_2501_01152.main_A2_false_without_disjoint_UV`
4. **Amended theorems** (`MasterFormula.lean` and `LagrangeFormula.lean`):
   - `Papers.arxiv_2501_01152.master_functional_equation_ring`,
     `Papers.arxiv_2501_01152.master_functional_equation` (adds `Function.Injective fun i ↦ (rU i, sU i)`, `Function.Injective fun j ↦ (rV j, sV j)`, `Function.Injective rW`, and `Disjoint (stepSetU rU sU) (stepSetV rV sV)`).
   - `Papers.arxiv_2501_01152.weightedPathSum_main_A1_ring`,
     `Papers.arxiv_2501_01152.weightedPathSum_main_A1` (adds sharp `Function.Injective fun j ↦ (rV j, sV j)` and `Disjoint (stepSetU rU sU) (stepSetV rV sV)`).
   - `Papers.arxiv_2501_01152.weightedPathSum_main_A2_ring`,
     `Papers.arxiv_2501_01152.weightedPathSum_main_A2` (adds sharp `Disjoint (stepSetU rU sU) (stepSetV rV sV)`).

---

### 2. Boundary failure at $n = 0$ in Corollary `\label{cor:cat2}` (Section 3, lines 273 and 279–280)

1. **Source location**: `main.tex`, Section 3, Corollary `\label{cor:cat}`, Part `\label{cor:cat2}` (lines 273 and 279–280): *"For every $k \in \mathbb{Z}_+$ and $n \in \mathbb{Z}_{\ge 0}$, we have $\sum_{C \in \mathcal{C}_n^{(k)}} \prod_{i=1}^{|\mathbf{u}(C)|} m \mathbf{u}(C)_i = \frac{1}{kn + 1} \sum_{i=1}^n \binom{kn+1}{i}\binom{n+i-1}{n-i} m^i$."*
2. **Explanation**: When $n = 0$, the set $\mathcal{C}_0^{(k)}$ consists solely of the empty path `[]` with $\mathbf{u}([]) = ()$, whose empty product equals $1$, so the left-hand side equals $1$. However, the right-hand side sums over $1 \le i \le 0$ (an empty sum), giving $\frac{1}{1} \cdot 0 = 0 \ne 1$ for every $k \in \mathbb{Z}_+$ and $m \in \mathbb{C}$. In the proof (line 293), expanding $\bigl(1 + \frac{mx}{(1 - x)^2}\bigr)^{kn+1}$ omits the $i = 0$ constant term $1$, which vanishes for $n \ge 1$ (`[x^n] 1 = 0`) but equals $1$ at $n = 0$.
3. **Compiling Lean counterexample** (`CatalanMain.lean`):
   - `Papers.arxiv_2501_01152.cor_cat2_erratum_at_zero`
4. **Amended theorems** (`CatalanMain.lean`):
   - `Papers.arxiv_2501_01152.catalanWeightedSum_mul_id_zero` ($n = 0$: equals `1`)
   - `Papers.arxiv_2501_01152.catalanWeightedSum_mul_id_of_pos` (adds domain guard `1 ≤ n`)

---

### 3. Index shift (`size n` vs `size n + 1`) for $2$-Schröder paths starting with a $(2, 1)$-step (Section 4, line 424)

1. **Source location**: `main.tex`, Section 4, prose following Corollary `\label{cor:schr}` (line 424): *"For `\ref{cor:schr4}`, when $k = 1$ this coincides with A032349, which counts the number of $2$-Schröder paths of size $n$ that start with a $(2, 1)$-step."*
2. **Explanation**: At $k = 1$, Corollary `\label{cor:schr4}` evaluates to $1$ at $n = 0$ and $4$ at $n = 1$. However:
   - A $2$-Schröder path of size $0$ is the empty path `[]` from $(0, 0)$ to $(0, 0)$, which has no first step, so $0 \ne 1$ paths of size $0$ start with $(2, 1)$.
   - A $2$-Schröder path of size $1$ from $(0, 0)$ to $(3, 0)$ using steps $\{(1, 2), (2, 1), (1, -1)\}$ starting with $(2, 1)$ must end with $(1, -1)$, so there is only $1 \ne 4$ such path.
   In fact, decomposing any $2$-Schröder path $P \in \mathcal{S}_{n+1}^{(2)}$ starting with $(2, 1)$ at its first return to the $x$-axis gives $P = (2, 1) \cdot A \cdot (1, -1) \cdot B$ with $A \in \mathcal{S}_a^{(2)}$, $B \in \mathcal{S}_b^{(2)}$, and $a + b = n$. Thus the generating function of $2$-Schröder paths of size $n + 1$ starting with $(2, 1)$ is $S_2(x)^2$, which satisfies $T(x) = \bigl(\frac{1 + x T(x)}{1 - x T(x)}\bigr)^2$, matching `\label{cor:schr4}` at $k = 1$ for every $n \ge 0$.
3. **Compiling Lean counterexample** (`SchroderConnections.lean`):
   - `Papers.arxiv_2501_01152.cor_schr4_twoSchroder_erratum_size_n`
4. **Amended theorem** (`SchroderConnections.lean`):
   - `Papers.arxiv_2501_01152.cor_schr4_eq_card_twoSchroder_succ_head`

## Source & Attribution

- **Title**: *Lattice paths enumerations weighted by ascent lengths*
- **Author(s)**: Jun Yan
- **Copyright**: Copyright © 2026 Jun Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01152 (`arXiv:2501.01152v2`); DOI: https://doi.org/10.1016/j.disc.2025.114783; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

- **Root umbrella**: `Papers/arxiv_2501_01152.lean` (`Papers.arxiv_2501_01152`)
- **Compiled source**: `main.tex`
- **Authored `PaperLib` prerequisite**:
  - `PaperLib.Combinatorics.Enumerative.LatticePath`: linearly bounded and nonnegative lattice paths, general finiteness criteria for finite and infinite step sets, reversal-and-shear bijection (`Combinatorics.latticePathReversalEquiv`), and maximal contiguous run-block length vectors (`Combinatorics.runBlockLengths`).
- **Reused upstream `PaperLib` and `Mathlib` modules**:
  - `PaperLib.Combinatorics.Analytic.LagrangeInversion` (`PowerSeries.lagrangeSeries`, `Nat.raneyCatalan`)
  - `PaperLib.Combinatorics.Enumerative.Motzkin` (`Nat.motzkin`, `PowerSeries.eq_motzkinSeries_iff`)
  - `PaperLib.RingTheory.PowerSeries.Sqrt` (`PowerSeries.posSqrt`)
  - `Mathlib.Combinatorics.Enumerative.Catalan.Basic` (`catalan`)
  - `Mathlib.Combinatorics.Enumerative.Schroder` (`Nat.largeSchroder`)
- **Verification**: `0` errors, `0` warnings, and `0` `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars or conjecture hypotheses. All definitions, constructions, worked examples, tables, lemmas, theorems, and corollaries in Sections 1–5 are formalized (Section 6 poses two open enumeration questions—weighted enumeration of even $k$-Motzkin paths and nested suffix-weighted Catalan sums `\label{q:2}`—which are not claims requiring proof).

## Mathematical Highlights

1. **Step Sets, Ascent Lengths & Generating Functions (`Basic.lean`, `GeneratingFunctions.lean`)**:
   - Models $\mathcal{U}, \mathcal{V}, \mathcal{W} \subseteq \mathbb{Z}^2$ (`stepSetU`, `stepSetV`, `stepSetW`), finite nonnegative path collections $\mathcal{P}_n$ (`allowedPathFinset`), maximal contiguous $\mathcal{U}$-block length vectors $\mathbf{u}(P)$ (`ascentLengths`), weighted path sums $p_n$ (`weightedPathSum`), formal generating series (`weightSeries`, `pathSeries`, `bivariateStepSeries`, `univarStepSeries`, `evalOuter`, `evalFstOne`), and rational closed forms of `weightSeries` for linear weights.
2. **Master Functional Equation (`PathDecomposition.lean`, `MasterFormula.lean`, `MasterCounterexamples.lean`)**:
   - Proves Theorem `\label{thm:master}` over any commutative ring `R` (`master_functional_equation_ring`) and over $\mathbb{C}$ (`master_functional_equation`):
     $$P(x) = F\bigl(U(x, W(x)P(x))\bigr)\bigl(1 + P(x) V(x, W(x)P(x))\bigr),$$
     via the first-drop altitude split (`splitFirstDrop`) and maximal leading $\mathcal{U}$-prefix decomposition (`splitLeadingU`).
   - Includes compiling witnesses (`master_formula_false_without_step_injectivity`, `master_formula_false_without_stepV_injectivity`, `master_formula_false_without_stepW_injectivity`, `master_formula_false_without_disjoint_UV`) for Note 1.
3. **Lagrange Inversion & Explicit Path Formulas (`UniquenessAndLift.lean`, `BivariateEvalZOne.lean`, `LagrangeFormula.lean`, `LagrangeCounterexamples.lean`)**:
   - Proves uniqueness of solutions to the master equation (`master_equation_unique_solution`) and bridges Lemma `\label{lift}` (`lift_existsUnique_ne_zero`, `lift_coeff_subst`, `lift_constantCoeff_and_coeff`, `lift_implicit_function`).
   - Formalizes Theorem `\label{thm:main}` Parts A1 (`weightedPathSum_main_A1_ring`, `weightedPathSum_main_A1`) and A2 (`weightedPathSum_main_A2_ring`, `weightedPathSum_main_A2`) together with sharp Note 1 witnesses (`main_A1_false_without_disjoint_UV`, `main_A1_false_without_stepV_injectivity`, `main_A2_false_without_disjoint_UV`).
4. **Generalized Catalan Paths (`CatalanSetup.lean`, `CatalanMain.lean`, `CatalanHeightShift.lean`, `CatalanDropFirst.lean`, `CatalanDropLast.lean`)**:
   - Formalizes the Section 1 line 66 example `UUWUUUWWUWWW` (`catalan_example_UUWUUUWWUWWW`), the two reversal-and-shear bijections (`catalanEastNorthEquiv`, `catalanDyckSlopeEquiv`), Theorem `\label{thm:catalan}` (`catalanWeightedSum_eq`, `catalanSeries_eq`), Corollary `\label{cor:cat}` (`cor:cat1`–`cor:cat3` with `Nat.raneyCatalan`/`catalan` bridges and Note 2 witness `cor_cat2_erratum_at_zero`), and the dropped-block identities from lines 318–328 (`catalanWeightedSum_dropFirst_one_add_id`, `catalanWeightedSum_dropFirst_one_add_mul_id_zero`, `catalanWeightedSum_dropFirst_one_add_mul_id_of_pos`, `catalanWeightedSum_dropLast_one_add_id`), noting that line 326 requires $n \ge 1$ for its $1/n$ factor and $0 \le i \le n - 1$ summation range while `n = 0` evaluates to `1`.
5. **Generalized Schröder Paths (`SchroderSetup.lean`, `SchroderMain.lean`, `SchroderConnections.lean`)**:
   - Formalizes the reversal-and-shear bijections (`schroderEastNorthDiagEquiv`, `schroderStandardDiagEquiv`, `schroderLevelEquiv`), Theorem `\label{thm:schroeder}` (`schroderWeightedSum_eq`, `schroderSeries_eq`), Corollary `\label{cor:schr}` (`cor:schr1`–`cor:schr4` plus the `k = 1` bridge `card_schroderPathFinset_one_eq_largeSchroder`), cross-section matches with Section 3 (`schroder_one_add_id_eq_catalan_one_add_two_mul_id`, `schroder_one_add_two_mul_id_eq_catalan_four_mul_id`), and Note 3 (`cor_schr4_twoSchroder_erratum_size_n`, `cor_schr4_eq_card_twoSchroder_succ_head`).
6. **Odd $k$-Motzkin Paths (`MotzkinOddSetup.lean`, `MotzkinOddMain.lean`)**:
   - Formalizes the standard Motzkin diagonal bijection (`motzkinStandardDiagEquiv`), odd $k$-Motzkin bijections (`oddMotzkinDiagEquiv`, `oddMotzkinLevelEquiv`), axis-return divisibility $\frac{k+1}{2} \mid x$ (`oddMotzkin_return_dvd_iff`), Theorem `\label{thm:motzkin}`, and Corollary `\label{cor:motz}` (`cor:motz1`–`cor:motz2`, bridging $k = 1$ to `Nat.motzkin` via `card_oddMotzkinPathFinset_one_eq_motzkin`).
7. **Even $k$-Motzkin Paths via Kernel Method (`MotzkinEvenBijections.lean`, `MotzkinEvenKernel.lean`, `MotzkinEvenFormula.lean`)**:
   - Formalizes even $k$-Motzkin bijections (`evenMotzkinDiagEquiv`, `evenMotzkinLevelEquiv`), axis-return divisibility $(k + 1) \mid x$ (`evenMotzkin_return_dvd_iff`), the algebraic kernel method (`evalPolySeries`, `evenMotzkinHeightPoly_recurrence`, `\label{eq:dagger}` `evenMotzkin_functional_eq`, small roots $y_1, y_2$, and $F_0(Z^2) = -y_1 y_2$), the generalized binomial formula (`evenMotzkin_card_eq`), and exact verification of all 40 table entries (`evenMotzkin_table_values`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 setup (lines 60–65) | `Basic.lean` | `stepSetU`, `stepSetV`, `stepSetW`, `allowedStepSet`, `allowedPathFinset`, `ascentLengths`, `weightedPathSum` |
| Sec. 2–5 formal series & linear weights | `GeneratingFunctions.lean` | `weightSeries`, `pathSeries`, `bivariateStepSeries`, `univarStepSeries`, `evalOuter`, `evalFstOne` |
| Sec. 2, Thm. `\label{thm:master}` (lines 76–99) | `PathDecomposition.lean`, `MasterFormula.lean`, `MasterCounterexamples.lean` | `master_functional_equation_ring`, `master_functional_equation`, `master_formula_false_without_*` |
| Sec. 1 line 64, Sec. 2 Lem. `\label{lift}` & `\label{thm:main}` (lines 131–190) | `UniquenessAndLift.lean`, `BivariateEvalZOne.lean`, `LagrangeFormula.lean`, `LagrangeCounterexamples.lean` | `weightedPathSum_const_one_eq_card`, `master_equation_unique_solution`, `lift_existsUnique_ne_zero`, `lift_coeff_subst`, `lift_implicit_function`, `weightedPathSum_main_A1`, `weightedPathSum_main_A2`, `main_A1_false_*`, `main_A2_false_*` |
| Sec. 1 line 66 & Sec. 3 bijections (lines 242–251) | `CatalanSetup.lean` | `catalanStepSet`, `catalanPathFinset`, `catalan_example_UUWUUUWWUWWW`, `catalanEastNorthEquiv`, `catalanDyckSlopeEquiv` |
| Sec. 3 Thm. `\label{thm:catalan}`, Cor. `\label{cor:cat1}`–`\label{cor:cat3}` (lines 252–318) | `CatalanMain.lean` | `catalanWeightedSum_eq`, `catalanSeries_eq`, `card_catalanPathFinset`, `card_catalanPathFinset_eq_raneyCatalan`, `card_catalanPathFinset_one_eq_catalan`, `cor_cat2_erratum_at_zero`, `catalanWeightedSum_mul_id_zero`, `catalanWeightedSum_mul_id_of_pos`, `catalanWeightedSum_one_add_mul_id`, `catalanWeightedSum_one_add_id` |
| Sec. 3 dropped-block sums (lines 319–329) | `CatalanHeightShift.lean`, `CatalanDropFirst.lean`, `CatalanDropLast.lean` | `catalanFromFinset`, `sum_catalanFromFinset_succ`, `sum_catalanPathFinset_of_pos`, `catalanWeightedSum_dropFirst_one_add_id`, `catalanWeightedSum_dropFirst_one_add_mul_id_zero`, `catalanWeightedSum_dropFirst_one_add_mul_id_of_pos`, `catalanWeightedSum_dropLast_one_add_id` |
| Sec. 4 setup & bijections (lines 337–345) | `SchroderSetup.lean` | `schroderStepSet`, `schroderPathFinset`, `schroderEastNorthDiagEquiv`, `schroderStandardDiagEquiv`, `schroderLevelEquiv` |
| Sec. 4 Thm. `\label{thm:schroeder}`, Cor. `\label{cor:schr1}`–`\label{cor:schr4}` (lines 346–418) | `SchroderMain.lean` | `schroderWeightedSum_eq`, `schroderSeries_eq`, `card_schroderPathFinset`, `card_schroderPathFinset_one_eq_largeSchroder`, `schroderWeightedSum_id`, `schroderWeightedSum_one_add_id`, `schroderWeightedSum_one_add_two_mul_id` |
| Sec. 4 lines 422, 424 | `SchroderConnections.lean` | `cor_schr4_twoSchroder_erratum_size_n`, `cor_schr4_eq_card_twoSchroder_succ_head`, `schroder_one_add_id_eq_catalan_one_add_two_mul_id`, `schroder_one_add_two_mul_id_eq_catalan_four_mul_id` |
| Sec. 5 line 432, odd-$k$ bijections & return rule (lines 436–448) | `MotzkinOddSetup.lean` | `motzkinStandardDiagEquiv`, `oddMotzkinDiagEquiv`, `oddMotzkinLevelEquiv`, `oddMotzkin_return_dvd_iff` |
| Sec. 5.1 Thm. `\label{thm:motzkin}`, Cor. `\label{cor:motz1}`–`\label{cor:motz2}` (lines 454–503) | `MotzkinOddMain.lean` | `oddMotzkinWeightedSum_eq`, `oddMotzkinSeries_eq`, `card_oddMotzkinPathFinset`, `card_oddMotzkinPathFinset_one_eq_motzkin`, `oddMotzkinWeightedSum_one_add_id` |
| Sec. 5 even-$k$ bijections & return rule (lines 442–448) | `MotzkinEvenBijections.lean` | `evenMotzkinDiagEquiv`, `evenMotzkinLevelEquiv`, `evenMotzkin_return_dvd_iff` |
| Sec. 5.2 table (lines 514–518) & kernel-method theorem (lines 523–567) | `MotzkinEvenKernel.lean`, `MotzkinEvenFormula.lean` | `evalPolySeries`, `evenMotzkin_functional_eq`, `evenMotzkinF0Series_subst_sq_eq`, `muEvenMotzkin`, `evenMotzkin_card_eq`, `evenMotzkin_table_values` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Combinatorics/Enumerative/LatticePath.lean` | 1,011 |
| `Papers/arxiv_2501_01152/Basic.lean` | 302 |
| `Papers/arxiv_2501_01152/GeneratingFunctions.lean` | 671 |
| `Papers/arxiv_2501_01152/PathDecomposition.lean` | 750 |
| `Papers/arxiv_2501_01152/MasterFormula.lean` | 579 |
| `Papers/arxiv_2501_01152/MasterCounterexamples.lean` | 386 |
| `Papers/arxiv_2501_01152/UniquenessAndLift.lean` | 269 |
| `Papers/arxiv_2501_01152/BivariateEvalZOne.lean` | 589 |
| `Papers/arxiv_2501_01152/LagrangeFormula.lean` | 640 |
| `Papers/arxiv_2501_01152/LagrangeCounterexamples.lean` | 240 |
| `Papers/arxiv_2501_01152/CatalanSetup.lean` | 421 |
| `Papers/arxiv_2501_01152/CatalanMain.lean` | 538 |
| `Papers/arxiv_2501_01152/CatalanHeightShift.lean` | 558 |
| `Papers/arxiv_2501_01152/CatalanDropFirst.lean` | 340 |
| `Papers/arxiv_2501_01152/CatalanDropLast.lean` | 515 |
| `Papers/arxiv_2501_01152/SchroderSetup.lean` | 491 |
| `Papers/arxiv_2501_01152/SchroderMain.lean` | 555 |
| `Papers/arxiv_2501_01152/SchroderConnections.lean` | 449 |
| `Papers/arxiv_2501_01152/MotzkinOddSetup.lean` | 740 |
| `Papers/arxiv_2501_01152/MotzkinOddMain.lean` | 418 |
| `Papers/arxiv_2501_01152/MotzkinEvenBijections.lean` | 460 |
| `Papers/arxiv_2501_01152/MotzkinEvenKernel.lean` | 556 |
| `Papers/arxiv_2501_01152/MotzkinEvenFormula.lean` | 620 |
| `Papers/arxiv_2501_01152.lean` | 176 |
| **Total (`Papers/arxiv-2501.01152*`)** | **11,263** |
| **Total including new `PaperLib` module** | **12,274** |

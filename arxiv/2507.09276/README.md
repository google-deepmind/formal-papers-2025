# Certain Positive $q$-Series and Inequalities for Two-Color Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George E. Andrews and Mohamed El Bachraoui, *"Certain positive $q$-series
and inequalities for two-color partitions"*, `arXiv:2507.09276v1` (`2025-07-12`).

## Source & Attribution

- **Title**: *Certain positive $q$-series and inequalities for two-color partitions*
- **Author(s)**: George E. Andrews, Mohamed El Bachraoui
- **Copyright**: Copyright © 2025 George E. Andrews, Mohamed El Bachraoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09276 (`arXiv:2507.09276v1`, `arXiv:2507.09276v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjectures 1–5 and Open Problem 1 (`PositiveSeriesCk1Conjecture`, `PositiveSeriesC24Conjecture`, `PositiveSeriesD22Conjecture`, `NegativeCoeffsD23Conjecture`, `EventuallyPositiveDkmConjecture`, `ExistsPositiveSeriesC2mGtFourConjecture`) are formalized as explicit `Prop` predicates, with conditional partition-inequality corollaries taking them as explicit hypotheses.

## Scope & Foundations

All definitions, lemmas, main theorems (Theorems 1–5), partition-inequality corollaries
(Corollaries 1–4), and repaired shift-series formulas (Corollary 5 under $A \le N$ or
$A \le 2n + 3$) of `arXiv:2507.09276v1` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorem axioms, alongside explicit
disproofs of the unamended shift guard in Corollary 5 (`not_unamended_cor1_C23`,
`not_unamended_cor1_C23_complex`) and the $k = 0$ boundary of Conjecture 1
(`coeffC_zero_one_seven`, `not_isPositiveSeries_coeffC_zero_one`,
`not_unamended_conj_positiveCk1`):

- **Formal and complex-analytic $q$-series**: The series $\sum_{n \ge 0} C'(k, m, n)\, q^n$ and
  $\sum_{n \ge 0} D'(k, m, n)\, q^n$ are constructed both as formal power series in
  `PowerSeries ℤ` (`seriesC`, `seriesD`, `coeffC`, `coeffD`) and as absolutely convergent complex
  analytic series on the open unit disk $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$
  (`hasSum_coeffC`, `tsum_coeffC_eq`, `hasSum_coeffD`, `tsum_coeffD_eq`).
- **Two-color partition models**: The sets $\mathcal{C}(k, m, n)$ (`oddSmallestPartitions`) and
  $\mathcal{D}(k, m, n)$ (`evenSmallestPartitions`) are modeled directly on two-color integer
  partitions `Combinatorics.ColoredPartition (fun _ ↦ 2) n`, and both their unsigned and
  $(-1)^j$-weighted analytic generating functions are proved on $\lVert q \rVert < 1$, yielding
  $C'(k, m, n) = C_0(k, m, n) - C_1(k, m, n)$ and $D'(k, m, n) = D_0(k, m, n) - D_1(k, m, n)$.
- **Heine transformations, positivity theorems, and partition inequalities**: Theorems 1–5 and
  Corollaries 1–4 are proved in full, establishing positivity of $\sum_{n \ge 0} C'(k, m, n)\, q^n$
  for $(k, m) \in \{(1, 1), (2, 1), (2, 2), (3, 1), (2, 3), (4, 1)\}$ and of
  $\sum_{n \ge 0} D'(2, 1, n)\, q^n$, together with the corresponding partition inequalities
  $C_1(k, m, n) \le C_0(k, m, n)$ and $D_1(2, 1, n) \le D_0(2, 1, n)$.
- **Open conjectures and open problem**: Conjectures 1–5 and Open Problem 1 are stated as `Prop`
  predicates (`PositiveSeriesCk1Conjecture`, `PositiveSeriesC24Conjecture`,
  `PositiveSeriesD22Conjecture`, `NegativeCoeffsD23Conjecture`, `EventuallyPositiveDkmConjecture`,
  `ExistsPositiveSeriesC2mGtFourConjecture`) along with conditional partition-inequality corollaries
  and proved special/boundary evaluations (`isPositiveSeries_coeffC_one_of_le_four` for
  $1 \le k \le 4$, `coeffC_zero_one_seven`, `not_unamended_conj_positiveCk1`, and
  `coeffD_two_three_ten_and_twentyTwo` verifying $D'(2, 3, 10) = D'(2, 3, 22) = -1$).
- **Statement discrepancy note**: In Section 5, Corollary 5, shifting
  $\frac{1}{(1 + q)(1 - q^{2n + 3})}$ by $q^A$ requires $A \le N$ in the nonzero branch when
  $A > 2n + 3$; see `## Formalization Notes` below for the counterexample at $(n, A, N) = (0, 5, 0)$,
  the quantified disproofs `not_unamended_cor1_C23` and `not_unamended_cor1_C23_complex`, and both
  the general $A \le N$ statement and the $A \le 2n + 3$ specialization used in Theorem 2.

## Section-to-Module Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2507_09276` and are exported
by the umbrella module `Papers/arxiv_2507_09276.lean`.

| Paper section | Module | Main formalized contents |
| :--- | :--- | :--- |
| Section 1 (Introduction) | `Papers/arxiv_2507_09276/Defs.lean` | `IsPositiveSeries`, $q$-Pochhammer shift identities (`qPochhammer_add_eq`, `qPochhammerInf_eq_mul_shift_pow`), formal carriers `seriesC`, `seriesD`, `coeffC`, `coeffD`, unit-disk coefficient uniqueness, and analytic convergence on $\lVert q \rVert < 1$ (`hasSum_coeffC`, `hasSum_coeffD`). |
| Sections 2 & 3 (Definitions 1 & 2) | `Papers/arxiv_2507_09276/Partitions.lean` | `TwoColorPartition`, `smallestPart`, `oddSmallestPartitions`, `countC0`, `countC1`, `evenSmallestPartitions`, `countD0`, `countD1`, unsigned and signed analytic generating functions, and `coeffC_eq_countC0_sub_countC1`, `coeffD_eq_countD0_sub_countD1`. |
| Sections 2, 3 & 4 (Theorems 1 & 4; `(2.2)`–`(2.5)`) | `Papers/arxiv_2507_09276/Transformations.lean` | Heine ${}_2\phi_1$ transformation proof of `tsum_coeffC_piecewise` (Theorem 1), shift relation `tsum_coeffD_eq_zpow_mul_tsum_coeffC_sub` and `tsum_coeffD_piecewise` (Theorem 4), and closed forms and positivity for $(k, m) \in \{(1, 1), (2, 1), (2, 2), (3, 1)\}$. |
| Sections 2, 5 & 6 (Theorems 2 & 3; Corollaries 1–3, 5; Lemmas 1 & 2) | `Papers/arxiv_2507_09276/OddPositivity.lean` | Corollary 1 (`countC1_one_one_le_countC0`, `countC1_two_le_countC0`, `countC1_three_one_le_countC0`), Lemma 1 (`coeff_altGeomSeries`, `coeff_eq_of_hasSum_altGeomSeries`), Corollary 5 (`coeff_shiftedAltGeomSeries`, `coeff_eq_of_hasSum_shiftedAltGeomSeries`, `ratCast_coeff_shiftedAltGeomSeries_of_le`, `counterexample_unamended_shiftedAltGeom_zero_five_zero`, `not_unamended_cor1_C23`, `not_unamended_cor1_C23_complex`), Lemma 2 (`c23Summand_eq_partialFractions`), Theorem 2 & Corollary 2 (`isPositiveSeries_coeffC_two_three`, `countC1_two_three_le_countC0`), and Theorem 3 & Corollary 3 (`isPositiveSeries_coeffC_four_one`, `countC1_four_one_le_countC0`). |
| Sections 2, 3, 7 & 8 (Theorem 5; Corollary 4; Conjectures 1–5; Open Problem 1) | `Papers/arxiv_2507_09276/EvenPositivity.lean` | `triangular`, `twoTriangularCount`, Gauss's triangular series (`tsum_pow_triangular_eq`), `tsum_twoTriangularCount_eq`, lattice bound `sum_twoTriangularCount_step_two_le`, Theorem 5 & Corollary 4 (`isPositiveSeries_coeffD_two_one`, `countD1_two_one_le_countD0`), negative-coefficient evaluations (`coeffC_zero_one_seven`, `not_unamended_conj_positiveCk1`, `coeffD_two_three_ten_and_twentyTwo`), and Conjectures 1–5 & Open Problem 1. |

## Formalization Notes

All main theorems (Theorems 1–5) and partition-inequality corollaries (Corollaries 1–4) of
`arXiv:2507.09276v1` (`GEAMELp7positivity.tex`) hold unconditionally under standard Lean axioms.
Two localized statement repairs and minor intermediate display adjustments are documented
below.

### 1. Shift Guard $N \ge A$ in Section 5, Corollary 5 (`\label{cor-1 C23}`, `GEAMELp7positivity.tex:463-475`, `arXiv:2507.09276v1`)

For any nonnegative integer $n$ and positive integer $A$, writing
$$\frac{q^A}{(1 + q)(1 - q^{2n + 3})} = \sum_{N \ge 0} a(N)\, q^N,$$
Corollary 5 states
$$a(N) = \begin{cases}
  (-1)^{N - A} & \text{if } \left\lfloor \dfrac{N - A}{2n + 3} \right\rfloor \equiv 0 \pmod{2}, \\
  0 & \text{otherwise.}
\end{cases}$$
Multiplying $\frac{1}{(1 + q)(1 - q^{2n + 3})} = \sum_{M \ge 0} b(M)\, q^M$ by $q^A$ gives $a(N) = 0$
for $0 \le N < A$ and $a(N) = b(N - A)$ for $N \ge A$. Whenever $1 \le A \le 2n + 3$, every
$N \in \{0, \dots, A - 1\}$ satisfies $-1 \le \frac{N - A}{2n + 3} < 0$, so
$\lfloor \frac{N - A}{2n + 3} \rfloor = -1$ is odd and the unamended display vanishes. However, when
$A \ge 2n + 4$ (for example at $n = 0$, $A = 5$, $N = 0$), one has $a(0) = 0$ whereas
$\lfloor \frac{0 - 5}{3} \rfloor = -2 \equiv 0 \pmod{2}$, causing the unamended display to return
$(-1)^{0 - 5} = -1 \ne 0$.

- **Compiled disproofs and counterexample** (`Papers/arxiv_2507_09276/OddPositivity.lean`):
  `Papers.arxiv_2507_09276.hasSum_coeff_shiftedAltGeomSeries`,
  `Papers.arxiv_2507_09276.counterexample_unamended_shiftedAltGeom_zero_five_zero`,
  `Papers.arxiv_2507_09276.not_unamended_cor1_C23`, and
  `Papers.arxiv_2507_09276.not_unamended_cor1_C23_complex`.
- **Sharp repaired formulation and valid $A \le 2n + 3$ regime**:
  `Papers.arxiv_2507_09276.coeff_shiftedAltGeomSeries`,
  `Papers.arxiv_2507_09276.ratCast_coeff_shiftedAltGeomSeries`, and
  `Papers.arxiv_2507_09276.coeff_eq_of_hasSum_shiftedAltGeomSeries` incorporate the explicit guard
  $A \le N$ in the nonzero branch for all $n, A, N \in \mathbb{N}$;
  `Papers.arxiv_2507_09276.coeff_shiftedAltGeomSeries_of_le`,
  `Papers.arxiv_2507_09276.ratCast_coeff_shiftedAltGeomSeries_of_le`, and
  `Papers.arxiv_2507_09276.coeff_eq_of_hasSum_shiftedAltGeomSeries_of_le` prove the unamended
  display for all $A \le 2n + 3$, covering the specializations $A = 2$ and $A = 3$ used in
  Theorem 2 (`isPositiveSeries_coeffC_two_three`) and Corollary 2 (`countC1_two_three_le_countC0`).

### 2. Standing Parameter Domain in Section 2, Conjecture 1 (`\label{conj positiveCk1}`, `GEAMELp7positivity.tex:252-254`, `arXiv:2507.09276v1`)

Equations `\eqref{main series1}`–`\eqref{main series2}` (`GEAMELp7positivity.tex:126`) and
Definition 1 (`GEAMELp7positivity.tex:157`) define $C'(k, m, n)$ for positive integers
$k, m \ge 1$. Conjecture 1 writes "For any nonnegative integer $k$", whereas substituting $k = 0$
into `\eqref{main series1}` annihilates the $n = 0$ summand via $(1; q^2)_\infty = 0$ and yields
$C'(0, 1, 7) = -1 < 0$.

- **Compiled boundary disproofs and formalization** (`Papers/arxiv_2507_09276/EvenPositivity.lean`):
  `Papers.arxiv_2507_09276.coeffC_zero_one_seven`,
  `Papers.arxiv_2507_09276.not_isPositiveSeries_coeffC_zero_one`, and
  `Papers.arxiv_2507_09276.not_unamended_conj_positiveCk1`. Accordingly,
  `Papers.arxiv_2507_09276.PositiveSeriesCk1Conjecture` quantifies over positive integers $k > 0$,
  matching the paper's standing parameter domain.

### 3. Minor Intermediate Proof-Display Notes in Sections 5 and 7 (No Impact on Proved Theorems)

- In Section 5 (`GEAMELp7positivity.tex:414`), the display for $\sum_{n \ge 0} C'(2, 3, n)\, q^n$
  writes $q^3$ in place of $q^{n + 3}$ in the numerator; `tsum_coeffC_two_three` and `seriesC_two_three`
  formalize the true $q^{n + 3}$ factor, and nonnegativity of each normalized summand
  `c23CoreSeries n` preserves nonnegativity after shifting by $q^n$.
- In Section 7, display `\eqref{eight-1}` (`GEAMELp7positivity.tex:609`) repeats $(5, 5)$ in place
  of $(5, 3)$, display `\eqref{sum-inequality}` (`GEAMELp7positivity.tex:627`) omits the factor $\pi$
  on the radical term (with the exact term $2\pi\sqrt{2N + 1/4}$, the calculus function $f(x)$ at
  line 631 is positive for $x \ge 482$ rather than $x \ge 90$), and line 656 writes $2N \le 90$ for
  the finite verification. The target inequality `\eqref{key-sum}`
  (`sum_twoTriangularCount_step_two_le`), Theorem 5 (`isPositiveSeries_coeffD_two_one`), and
  Corollary 4 (`countD1_two_one_le_countD0`) hold unconditionally for all $N \in \mathbb{N}$ and are
  proved directly in `EvenPositivity.lean` by parity-halving lattice compression and Cauchy–Schwarz.

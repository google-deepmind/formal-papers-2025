# Common Fixed Points for Weakly Compatible Mappings via Bivariate Auxiliary Functions (`arXiv:2508.08260`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Babu G. V. R., Alemayehu G. Negash, and Meaza F. Bogale, *"Common Fixed Points for Weakly Compatible Mappings via Bivariate Auxiliary Functions"* (`arXiv:2508.08260`).

## Scope & Verification

All definitions, cited background lemmas, main common fixed-point theorems, corollaries, specializations, and concrete instantiations from `main.tex` (`arXiv:2508.08260`) are formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Paper Modules (`Papers/arxiv_2508_08260/`)

- [`Papers/arxiv_2508_08260.lean`](Papers/arxiv_2508_08260/): Root export module re-exporting all paper modules.
- [`Papers/arxiv_2508_08260/Defs.lean`](Papers/arxiv_2508_08260/Defs.lean): Six-term bivariate contraction functionals (`bivariateMaxTerm`, `sastryMaxTerm`), diagonal monotonicity (`bivariateMaxTerm_le_diag_of_le`), sequential limit bounds (`tendsto_bivariateMaxTerm_of_tendsto`, `tendsto_sastryMaxTerm_of_tendsto`), and interlaced Jungck iteration sequences (`exists_jungckIterSeq`).
- [`Papers/arxiv_2508_08260/MainTheorem.lean`](Papers/arxiv_2508_08260/MainTheorem.lean): Cauchy convergence of interlaced Jungck sequences (`jungckIterSeq_cauchySeq`), coincidence extraction, weak-compatibility promotion, and the main four-mapping common fixed-point theorem (`main_theorem`, Theorem 2.1).
- [`Papers/arxiv_2508_08260/Corollaries.lean`](Papers/arxiv_2508_08260/Corollaries.lean): Linear gauge corollary (`corollary_2_2`, Corollary 2.2), two-mapping specialization (`corollary_2_3` and `corollary_2_3_literal`, Corollary 2.3), weighted power-sum theorem (`theorem_2_5`, Theorem 2.5), and Boyd–Wong and Banach reductions (`remark_2_6_boyd_wong`, `remark_2_6_banach`, Remark 2.6).
- [`Papers/arxiv_2508_08260/Examples.lean`](Papers/arxiv_2508_08260/Examples.lean): Cited Choudhury–Dutta theorem (`theorem_1_6`, Theorem 1.6), Sastry–Krishna Murthy theorem (`theorem_1_9`, Theorem 1.10), linear weightless specialization (`remark_2_6_jungck_linear`, Remark 2.6), non-degenerate concrete instantiation on $[0, 1]$ (`theorem_2_1_concrete_example`), and the counterexample and repair for Example 1.4(ii) (`erratum_example_1_4_ii_counterexample`, `example_1_4_ii_repair`).

### Reusable Library Prerequisites (`PaperLib/Topology/FixedPoint/`)

- [`PaperLib/Topology/FixedPoint/AlteringDistance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/AlteringDistance.lean): Khan–Swaleh–Sessa altering distance functions (`IsAlteringDistance`), sublinear and continuous contractive gauges (`IsSublinearGauge`, `IsContractiveGauge`), and upper semicontinuous contractive-gauge majorization (`exists_contractiveGauge_of_upperSemicontinuous`, Lemma 1.12).
- [`PaperLib/Topology/FixedPoint/BivariateGauge.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/BivariateGauge.lean): Choudhury–Dutta bivariate auxiliary functions (`IsBivariateAuxiliary`, `bivariateAuxiliarySet`), first-coordinate zero reflection (`IsBivariateAuxiliary.fst_eq_zero_of_eq_zero`, Remark 1.3), diagonal reduction, and parametric families (`isBivariateAuxiliary_rpow_add`, `isBivariateAuxiliary_max_rpow`, `isBivariateAuxiliary_rpow_add_mul_rpow`).
- [`PaperLib/Topology/FixedPoint/SeqWeakCompatible.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/SeqWeakCompatible.lean): Antony sequential weak compatibility (`IsSeqWeakCompatible`), the implication hierarchy from commutativity and Jungck metric compatibility through sequential weak compatibility to algebraic weak compatibility, and Antony's separating counterexample on $\mathbb{R}$ (`antonyMapT`, `antonyMapA`, Example 1.9).

## Statement Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1.1 (Khan et al. 1984) | `IsAlteringDistance`, `alteringDistanceSet` |
| Definition 1.2 (Choudhury & Dutta 2000) | `IsBivariateAuxiliary`, `bivariateAuxiliarySet` |
| Remark 1.3 | `IsBivariateAuxiliary.fst_eq_zero_of_eq_zero` |
| Example 1.4 (i), (iii), (iv) | `isBivariateAuxiliary_rpow_add`, `isBivariateAuxiliary_max_rpow`, `isBivariateAuxiliary_rpow_add_mul_rpow` |
| Example 1.4 (ii) | `Papers.arxiv_2508_08260.erratum_example_1_4_ii_counterexample`, `Papers.arxiv_2508_08260.example_1_4_ii_repair` (see `## Formalization Notes`) |
| Theorem 1.6 (Choudhury & Dutta 2000) | `Papers.arxiv_2508_08260.theorem_1_6` |
| Definition 1.7 (Jungck 1986) | `Function.MetricCompatible` |
| Definition 1.8 (Antony 1991) | `IsSeqWeakCompatible` |
| Example 1.9 | `antonyMapT`, `antonyMapA`, `not_metricCompatible_antonyMap`, `isSeqWeakCompatible_antonyMapT_antonyMapA`, `not_isSeqWeakCompatible_antonyMapA_antonyMapT`, `weaklyCompatible_antonyMapA_antonyMapT` |
| Theorem 1.10 | `Papers.arxiv_2508_08260.theorem_1_9` |
| Definition 1.11 (Jungck 1994) | `Function.WeaklyCompatible` |
| Lemma 1.12 | `exists_contractiveGauge_of_upperSemicontinuous`, `exists_monotone_continuous_lt_id_iff_map_zero` |
| Theorem 2.1, Equation (2.1) | `Papers.arxiv_2508_08260.main_theorem`, `Papers.arxiv_2508_08260.jungckIterSeq_cauchySeq`, `Papers.arxiv_2508_08260.theorem_2_1_concrete_example` |
| Corollary 2.2 | `Papers.arxiv_2508_08260.corollary_2_2` |
| Corollary 2.3 | `Papers.arxiv_2508_08260.corollary_2_3`, `Papers.arxiv_2508_08260.corollary_2_3_literal` |
| Theorem 2.5 | `Papers.arxiv_2508_08260.theorem_2_5` |
| Remark 2.6 | `Papers.arxiv_2508_08260.remark_2_6_boyd_wong`, `Papers.arxiv_2508_08260.remark_2_6_jungck_linear`, `Papers.arxiv_2508_08260.remark_2_6_banach` |

## Formalization Notes

The notes below record mathematical clarifications and adjustments identified during the formalization of Babu G. V. R., Alemayehu G. Negash, and Meaza F. Bogale, *"Common Fixed Points for Weakly Compatible Mappings via Bivariate Auxiliary Functions"* (`arXiv:2508.08260`, `main.tex`).

### 1. Example 1.4(ii): Zero Reflection Fails for $q > 0$ (`main.tex`, line 104)

- **Source location**: `main.tex`, Section 1, Example 1.4(ii), line 104 (`arXiv:2508.08260`).
- **Published statement**: The function $\psi \colon \mathbb{R}_+ \times \mathbb{R}_+ \to \mathbb{R}_+$ defined by
  $$\psi(s, t) = s^p t^q + t^r \qquad (p > 0,\; q \ge 0,\; r > 0)$$
  is listed as an element of $\Psi$, i.e., satisfying Condition-A (Definition 1.2).
- **Note**: Condition-A(iii) requires $\psi(t, 0) = 0 \implies t = 0$ for all $t \in \mathbb{R}_+$. Whenever $q > 0$ (and $p, r > 0$), evaluating at $(s, t) = (1, 0)$ yields
  $$\psi(1, 0) = 1^p \cdot 0^q + 0^r = 0$$
  even though $1 \ne 0$. Hence $\psi \notin \Psi$ whenever $q > 0$. The formula belongs to $\Psi$ if and only if $q = 0$, in which case $\psi(s, t) = s^p + t^r$ (reducing to Example 1.4(i)).
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2508_08260.erratum_example_1_4_ii_counterexample` in [`Papers/arxiv_2508_08260/Examples.lean`](Papers/arxiv_2508_08260/Examples.lean) (and `not_isBivariateAuxiliary_mul_add_rpow` in [`PaperLib/Topology/FixedPoint/BivariateGauge.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/BivariateGauge.lean)) exhibits $p = q = r = 1$ with $\neg \mathrm{IsBivariateAuxiliary}(\psi)$.
  - Repair: `Papers.arxiv_2508_08260.example_1_4_ii_repair` proves $\mathrm{IsBivariateAuxiliary}(\psi)$ when $q = 0$ and $p, r > 0$.

### 2. Lemma 1.12 and Remark 2.6(i): Boundary Condition $\psi_0(0) = 0$ (`main.tex`, lines 192 and 521)

- **Source location**: `main.tex`, Section 1, Lemma 1.12 (line 192) and Section 2, Remark 2.6(i) (line 521).
- **Note**: Lemma 1.12 states that any upper semicontinuous function $\psi_0 \colon \mathbb{R}_+ \to \mathbb{R}_+$ satisfying $\psi_0(t) < t$ for all $t > 0$ is majorized by a monotone increasing continuous function $\phi \colon \mathbb{R}_+ \to \mathbb{R}_+$ with $\phi(t) < t$ for all $t > 0$. Because any continuous $\phi \colon \mathbb{R}_+ \to \mathbb{R}_+$ with $\phi(t) < t$ for $t > 0$ must satisfy $\phi(0) = \lim_{t \to 0^+} \phi(t) \le 0$ and hence $\phi(0) = 0$, the inequality $\psi_0(0) \le \phi(0)$ forces the boundary condition $\psi_0(0) = 0$. Without $\psi_0(0) = 0$ (for example, an upper semicontinuous function with a positive jump at $0$ and vanishing on $(0, \infty)$), no continuous majorant $\phi$ with $\phi(t) < t$ on $(0, \infty)$ exists.
- **Formalization**: `exists_contractiveGauge_of_upperSemicontinuous` (in [`PaperLib/Topology/FixedPoint/AlteringDistance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/AlteringDistance.lean)) and `Papers.arxiv_2508_08260.remark_2_6_boyd_wong` (in [`Papers/arxiv_2508_08260/Corollaries.lean`](Papers/arxiv_2508_08260/Corollaries.lean)) include the necessary boundary hypothesis `ψ₀ 0 = 0` (`hψ₀_zero`). Moreover, `exists_monotone_continuous_lt_id_iff_map_zero` establishes that $\psi_0(0) = 0$ is both necessary and sufficient, and `uscJumpAtZero` witnesses the counterexample when $\psi_0(0) > 0$.

### Notes on Minor Notational Conventions

- **Boundary exponent $0^0$ in Example 1.4(iv) and Theorem 2.5 (`main.tex`, lines 108 and 510)**: For $\psi(s, t) = (s^p + r t^q)^\lambda$ with $p, \lambda > 0$ and $q, r \ge 0$, under the convention $0^0 = 1$ the condition $r = 0 \lor q > 0$ ensures $\psi(0, 0) = 0$ (`isBivariateAuxiliary_rpow_add_mul_rpow` and `Papers.arxiv_2508_08260.theorem_2_5`).
- **Domain quantifier and second-argument typo in Corollaries 2.2–2.3 (`main.tex`, lines 467, 482, 485)**: Corollaries 2.2 and 2.3 state the contractive inequality for all $x, y \in X$ while assuming $A, B, S, T$ are self-maps on $K \subseteq X$, and Corollary 2.3 writes $d(Ty, Ty)$ in place of $d(Ay, Ty)$ in its second term. `Papers.arxiv_2508_08260.corollary_2_2` and `Papers.arxiv_2508_08260.corollary_2_3` prove the sharper versions quantified over $x, y \in K$ (with $d(Ay, Ty)$ in Corollary 2.3), and `Papers.arxiv_2508_08260.corollary_2_3_literal` also deduces the literal $d(Ty, Ty)$ variant.

## Source & Attribution

- **Title**: *Common Fixed Points for Weakly Compatible Mappings via Bivariate Auxiliary Functions*
- **Author(s)**: Babu G. V. R., Alemayehu G. Negash, Meaza F. Bogale
- **Copyright**: Copyright © 2025 Babu G. V. R., Alemayehu G. Negash, Meaza F. Bogale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08260 (`arXiv:2508.08260v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

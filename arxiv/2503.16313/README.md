# Area Functional and Majorant Series Estimates in the Class of Bounded Functions in the Disk

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of R. S. Khasyanov, *"Area functional and majorant series estimates in the class of bounded functions in the disk"* (`arXiv:2503.16313v1`), built on canonical holomorphic, subordination, and majorization infrastructure in `Mathlib`, `TauCeti`, and `PaperLib`.

All results are proved under standard Lean axioms with zero custom axioms. The conditional derivative Bohr radius formula (`Papers.arxiv_2503_16313.bohrRadiusInit_deriv_eq_upperBound_of_conjecture`) explicitly takes the open conjecture predicate `Complex.KhasyanovDerivBohrConjecture` (`PaperLib/Analysis/UnivalentFunctions/SubordinationMajorization.lean`) as a hypothesis; every other definition, theorem, corollary, extremal characterization, and table bound is proved unconditionally under standard Lean axioms. Minor statement and proof discrepancies in the source preprint are paired with formal counterexamples and sharp repaired theorems documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Area functional and majorant series estimates in the class of bounded functions in the disk*
- **Author(s)**: R.S. Khasyanov
- **Copyright**: Copyright © 2025 R.S. Khasyanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.16313 (`arXiv:2503.16313v1`); DOI: https://doi.org/10.1016/j.jmaa.2024.129049; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib/Analysis/UnivalentFunctions/SubordinationMajorization.lean` | Reusable closed-ball Schwarz characterizations, disc Möbius automorphisms, Parseval and area identities, Littlewood–Rogosinski–Goluzin subordination bounds, Bohr's `1/3` theorem, and `Complex.KhasyanovDerivBohrConjecture`. |
| `Papers/arxiv_2503_16313.lean` | Root umbrella re-exporting all formalization submodules. |
| `Papers/arxiv_2503_16313/WeightedSubordination.lean` | Section 1–2 functionals (`discSupNorm`, `discAreaFunctional`, `circleL2NormSq`, `majorantSeries`), Theorems A–C, Proposition 1, Theorem 1 (`G(r)`), Remark 1, and Theorem 1(iv) endpoint counterexample. |
| `Papers/arxiv_2503_16313/AreaFunctional.lean` | Section 3 `(m, p)`-lacunary series (`IsLacunarySeries`), Reich's `f(0) = 0` bound, Theorem 2 (`S_r f ≤ π(ms+p) r^{2(ms+p)} ‖f‖_∞^2`), Corollary 1 sharp extremal classifications + closed-interval counterexample, and Corollary 2 (`r ≤ 3^{-1/6}`). |
| `Papers/arxiv_2503_16313/WeightedMajorant.lean` | Section 4 definitions (`IsAnalyticOrderOnDisc`, `majorantFun`, `bohrRadius`, `bohrBombieriFun`, `bohrRadiusInit`, `bohrBombieriInit`, unnormalized variants, `shiftOp`, `hadamardShiftOp`), derivative/integral shift realizations, and classical `id₀` evaluations. |
| `Papers/arxiv_2503_16313/HadamardMajorization.lean` | Theorem D, Bombieri's `R_{id₀}(a) = 1/(1+2a)` on `(1/2, 1)` (`R_{id₀}(1) = 1`), and repaired Lemma 1 (condition (9)) & Theorem 3. |
| `Papers/arxiv_2503_16313/HadamardErrata.lean` | Counterexamples refuting literal unnormalized Definition 4 (in Theorems D and 3), the missing `c_{m+1}` base factor in Lemma 1, and the `s = 2, c_{m+1} = 1` exemptions in Lemma 1 and Theorem 3. |
| `Papers/arxiv_2503_16313/DerivativeEquation.lean` | Section 4B real-analysis helpers: thresholds `a₀ ∈ (0.429, 0.430)` and `a₁ ∈ (0.321, 0.322)`, continuity/monotonicity/unboundedness of `derivUravAux`, and unique root `derivUravRoot a`. |
| `Papers/arxiv_2503_16313/BohrEvaluations.lean` | Binomial convolution kernel `derivKernel`, Bombieri's `R_{id₁} = 1/√2`, Bombieri–Ricci's `m_{id₀}(r)` on `[1/3, 1/√2]`, Goluzin's `R_{id₁ → ∂} = 1 - √(2/3)`, classical `R_{id₁ → ∂}(a)` bounds (with `a = 0` limit `≤ 1/2`), and `a = 1` / `id₀` disproofs. |
| `Papers/arxiv_2503_16313/DifferentiationBohr.lean` | Theorem E (general `m ≥ 1` and `m = 1` specialization), Theorem 4 (and inequality (12)), table verification at `a = 2/5` (`main.tex:780`), and the conditional conjecture theorem (`bohrRadiusInit_deriv_eq_upperBound_of_conjecture`). |

## Notes

- All declarations in `Papers/arxiv_2503_16313/` reside strictly inside `namespace Papers.arxiv_2503_16313`.
- The numerical comparison table at `main.tex:771–807` is formally verified at the representative interior improvement row `a = 2/5` (`derivBohr_table_two_fifths`), matching the general bounds of Theorem 4 and `derivBohrLowerBound`.
- Detailed source discrepancies, formal counterexamples, and repaired statements are documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

This note documents statement and proof discrepancies observed while formalizing R. S. Khasyanov, *"Area functional and majorant series estimates in the class of bounded functions in the disk"* (`main.tex`, `arXiv:2503.16313v1`, DOI `https://doi.org/10.1016/j.jmaa.2024.129049`). Each discrepancy below belongs to the minor/repairable category: each false statement claim is paired with a compiling counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired theorem proved in `Papers.arxiv_2503_16313`, while typographical slips in formulas, proofs, and notation are documented alongside their corrected formalizations.

---

### 1. Proposition 1 RHS Typo (`main.tex:220`)

- **Source text (`main.tex:220`)**: Writes
  $$\sum_{n \ge 1} c_n |a_n|^2 r^{2n} \le \sum_{n \ge 1} c_n |a_n|^2 r^{2n}, \quad r^2 \le \inf_{n \ge 1} \frac{c_n}{c_{n+1}},$$
  printing `|a_n|^2` on the right-hand side where `|b_n|^2` (the coefficients of the superordinate function `g`) is intended.
- **Formalization**: Proved with `|b_n|^2` on the right-hand side in `Papers.arxiv_2503_16313.weightedCoeffSq_le_of_isSubordinate` (`WeightedSubordination.lean`).

### 2. Theorem 1(iv) Secondary Extremals (`main.tex:258-268`)

- **Source text (`main.tex:258-268`)**: Claims that whenever $s \ge 2$ and $r^2 = \inf_{n \ge s} c_n / c_{n+1}$ (under $c_1 = 1$ and the standing assumptions of Theorem 1), the supremum $G(r) = c_s r^{2s-2}$ is attained both by $g(z) = C_0 + C_1 z, f(z) = C_0 + e^{i\phi} C_1 z^s$ and by $g(z) = C_0 + C_1 z, f(z) = C_0 + e^{i\phi} C_1 z^{s+1}$.
- **Discrepancy**: For the pair $(g, f)$ of degree $s + 1$, the quotient is $c_{s+1} r^{2s}$, which equals $c_s r^{2s-2}$ if and only if $r^2 = c_s / c_{s+1}$. When $\inf_{n \ge s} c_n / c_{n+1} < c_s / c_{s+1}$, $f(z) = C_0 + e^{i\phi} C_1 z^{s+1}$ gives a strictly smaller ratio than $G(r)$.
- **Counterexample (`WeightedSubordination.lean`)**: `Papers.arxiv_2503_16313.not_forall_succ_attains_subordinateWeightSup_at_right_endpoint` refutes the universal statement at $s = 2$, $r = 1/2$, with weights $c_1 = 1, c_2 = 8, c_3 = 16$, and $c_n = 64$ ($n \ge 4$), where $\inf_{n \ge 2} c_n / c_{n+1} = 1/4 = r^2 < 1/2 = c_2 / c_3$.
- **Repair (`WeightedSubordination.lean`)**:
  - `Papers.arxiv_2503_16313.weightedCoeffSq_succ_div_eq_subordinateWeightSup_iff` proves that the $z^{s+1}$ pair attains $G(r)$ at $r^2 = \inf_{n \ge s} c_n / c_{n+1}$ if and only if $r^2 = c_s / c_{s+1}$.
  - `Papers.arxiv_2503_16313.weightedCoeffSq_succ_div_eq_subordinateWeightSup_of_monotoneOn` proves that this endpoint condition holds automatically under the monotone-ratio hypothesis of Remark 1 (`main.tex:274`).

### 3. Corollary 1 Closed-Interval Extremal Uniqueness and Theorem 2 Proof Typos (`main.tex:341, 383, 391, 414, 526`)

- **Source text (`main.tex:341`, Corollary 1 / (2))**: After stating $S_r f \le \pi s r^{2s} \|f\|_\infty^2$ on the closed interval $(s-1)/s \le r^2 \le s/(s+1)$, claims that *"All extremal functions are of the form $f(z) = C z^s, \: C \in \mathbb{C}$."*
- **Discrepancy**: Uniqueness of $C z^s$ holds on the open interval $(s-1)/s < r^2 < s/(s+1)$; at the shared endpoints $r^2 = s/(s+1)$ (equivalently $r^2 = ((s+1)-1)/(s+1)$), both $f(z) = C z^s$ and $f(z) = C z^{s+1}$ achieve equality (and at $r = 0, s = 1$, every $f$ satisfies $S_0 f = 0$).
- **Counterexample (`AreaFunctional.lean`)**: `Papers.arxiv_2503_16313.not_forall_extremal_eq_const_mul_pow_on_Icc` refutes closed-interval uniqueness at $s = 1$, $r = \sqrt{1/2}$, via $f(z) = z^2$.
- **Repair (`AreaFunctional.lean`)**:
  - `Papers.arxiv_2503_16313.discAreaFunctional_eq_pi_mul_pow_iff_of_mem_Ioo` proves exact uniqueness $f(z) = C z^s$ on $(s-1)/s < r^2 < s/(s+1)$.
  - `Papers.arxiv_2503_16313.discAreaFunctional_eq_pi_mul_pow_iff_at_right_endpoint` proves that at $r^2 = s/(s+1)$, extremals are precisely $f(z) = C z^s$ or $f(z) = C z^{s+1}$.
- **Proof typos in Theorem 2**:
  - `main.tex:383`: Prints $\rho^{2s}$ instead of $\rho^2$ in the $s = 0$ bound (since $s = 0$ uses Theorem C rather than $\rho^{2s}$).
  - `main.tex:391`: Writes $I_0 = [0, \frac{m}{m+p}]$ instead of $[0, \frac{p}{m+p}]$ (corrected at line 427).
  - `main.tex:414`: Writes $-6 b^2 p x^2 + b(5p + 2m + 2pb - 2mb - pb^2)x + p + b(-2m - 2p + 2mb + pb)$ for $(1 - bx)^3 h_x'(x, b)$, differing by $6 b p x (1 - b x)$ because the $x^2$ and $x^3$ terms cancel and $(1 - b x)^3 h_x'(x, b)$ is affine in $x$; `AreaFunctional.lean` verifies the sign and endpoint maxima on $[0, 1]$ directly via exact polynomial identities.
  - `main.tex:526`: Writes $\phi_s(\frac{(s-1)m+p}{sm+p})$ instead of $\phi_{s-1}$ when comparing $h_x'(x, b)$ with the left endpoint; in `AreaFunctional.lean`, inequality (3) is proved directly by differentiating $b \mapsto k_x'(x, b) b^s$ on $I_s$.

### 4. Definition 4 Missing Normalization (`main.tex:576-585`)

- **Source text (`main.tex:576-585`)**: Fixes $|a_m| = a$ without normalizing by $\|T_1 f\|_\infty$ while taking $m_{T_1 \to T_2}(r, a) = \sup |T_2 M_r f| / \|T_1 f\|_\infty$ over all functions with $\|T_1 f\|_\infty \ne 0$ and $|a_m| = a$, and stating the constraint in (5) ($\|T_1 f\|_\infty \le 1 \implies |T_2 M_r f| \le 1$) for $R_{T_1 \to T_2}(a)$.
- **Discrepancy**: For positively homogeneous $T_1, T_2$, dropping the factor $\|T_1 f\|_\infty$ from $|a_m| = a \|T_1 f\|_\infty$ breaks scale invariance: one can satisfy $|a_m| = 1$ with $\|f\|_\infty > 1$ (increasing the ratio $|T_2 M_r f| / \|T_1 f\|_\infty$ beyond the $a = 1$ unit-norm bound).
- **Counterexamples (`HadamardErrata.lean`)**: Using the literal unnormalized definitions `bohrRadiusInitUnnorm` and `bohrBombieriInitUnnorm`:
  - `Papers.arxiv_2503_16313.not_bohrBombieriInitUnnorm_theorem_d` refutes literal unnormalized Theorem D (`main.tex:620-623`) at $m = 0, l = 0, r = 1/2, a = 1$ with $h(w) = (1-w)^{-1}$ via $f(z) = \frac{4}{3}\frac{z + 3/4}{1 + \frac{3}{4} z}$.
  - `Papers.arxiv_2503_16313.not_bohrBombieriInitUnnorm_main_theorem` refutes literal unnormalized Theorem 3 (`main.tex:632-651`) at $m = 0, l = 0, s = 2, r = 1/2, a = 1$ with $c = [1, 1, 2, 4, 4, \dots]$.
- **Repair (`WeightedMajorant.lean`, `HadamardMajorization.lean`)**: Normalizing the initial-coefficient constraint as $\|a_m\| = a \|T_1 f\|_\infty$ (`bohrRadiusInit`, `bohrBombieriInit`) restores homogeneity (`bohrBombieriInit_eq_sSup_unit`) and makes Theorem D, Theorem 3, and Bombieri's formula hold.

### 5. Bombieri's `R_{id_0}(a)` Right Endpoint `a = 1` (`main.tex:590`)

- **Source text (`main.tex:590`)**: States $R_{id_0}(a) = \frac{1}{1 + 2a}$ for $1/2 < a \le 1$.
- **Discrepancy**: At $a = 1$, Parseval's identity forces $f$ to be constant ($a_n = 0$ for all $n \ge 1$), so $M_r f = |a_0| = \|f\|_\infty$ for every $r \in [0, 1)$ and hence $R_{id_0}(1) = 1 \ne 1/3$.
- **Counterexample & Repair (`HadamardMajorization.lean`)**:
  - `Papers.arxiv_2503_16313.not_bohrRadiusInit_id_zero_at_one` refutes $R_{id_0}(1) = 1/3$, and `bohrRadiusInit_id_zero_one` proves $R_{id_0}(1) = 1$.
  - `Papers.arxiv_2503_16313.bohrRadiusInit_id_zero` proves $R_{id_0}(a) = 1 / (1 + 2a)$ on the open interval $(1/2, 1)$.

### 6. Theorem 3 and Lemma 1: Missing `c_{m+1}` Factor and `s = 2, c_{m+1} = 1` Exemption (`main.tex:636, 649, 658-663`)

- **Source text (`main.tex:636, 659`, conditions (7) and (9))**: Writes
  $$r/a \le c_{n+m}(r/a)^n \le c_{m+s}(r/a)^s \quad (1 \le n < s) \quad \text{and} \quad x^2 \le c_{n+m} x^{2n} \le c_{m+s} x^{2s} \quad (1 \le n < s),$$
  and claims at `main.tex:649, 663` that *"For $s = 2$ and $c_{m+1} = 1$, the condition (7) / (9) is unnecessary."*
- **Discrepancies**:
  1. In the proof of Lemma 1 (`main.tex:669-670`), Theorem 1 is applied to the rescaled weight sequence $\tilde{c}_n := c_{n+m} / c_{m+1}$ (which satisfies $\tilde{c}_1 = 1$). Rewriting Theorem 1's structural condition (1) in terms of $c$ requires multiplying the lower bound by $c_{m+1}$:
     $$c_{m+1} x^2 \le c_{n+m} x^{2n} \le c_{m+s} x^{2s} \quad (1 \le n < s).$$
     (In Theorem 3, the proof at `main.tex:688` also omits the denominator $c_{m+1}^{1/2}$ present in the statement at `main.tex:647`.)
  2. When $s = 2$ and $c_{m+1} = 1$, condition (9) reduces to $x^2 \le c_{m+2} x^4$ (equivalently $1 \le c_{m+2} x^2$), which is **not** automatic from $\inf_{n \ge m+1} c_n / c_{n+1} \le x^2$: if $c_{m+2} < 1 / x^2$ while some later ratio $c_k / c_{k+1}$ is even smaller, $c_{m+2} x^2 < 1$ and the $n = 2$ term violates the bound.
- **Counterexamples (`HadamardErrata.lean`)**:
  - `Papers.arxiv_2503_16313.not_weightedCoeffSq_lemma_one_missing_base`: Refutes literal Lemma 1 (without $c_{m+1}$ on the lower bound) at $m = 0, s = 3, x = 19/20, a = 9/16$ with $c = [1, 1000, 10, 1000/x^4, \dots]$ via $f(z) = (16z^2 + 20z + 9)/(9z^2 + 20z + 16)$.
  - `Papers.arxiv_2503_16313.not_weightedCoeffSq_lemma_one_of_s_eq_two`: Refutes the $s = 2, c_{m+1} = 1$ exemption in Lemma 1 at $m = 0, x = 1/\sqrt{2}, a = 1/2$ with $c = [1, 1, 1/2, 1, 1, \dots]$ via $f(z) = (z + 1/2)/(1 + z/2)$.
  - `Papers.arxiv_2503_16313.not_bohrBombieriInit_main_theorem_of_s_eq_two`: Refutes the $s = 2, c_{m+1} = 1$ exemption in Theorem 3 for the same weight sequence at $m = 0, l = 0, r = 1/4, a = 1/2$.
- **Repairs (`HadamardMajorization.lean`)**:
  - `Papers.arxiv_2503_16313.weightedCoeffSq_shift_le_of_isAnalyticOrderOnDisc` proves repaired Lemma 1 with $c_{m+1} x^2 \le c_{n+m} x^{2n} \le c_{m+s} x^{2s}$ for $1 \le n < s$.
  - `Papers.arxiv_2503_16313.bohrBombieriInit_hadamardShiftOp_le_and_ge` proves repaired Theorem 3 with $c_{m+1} (r/a) \le c_{n+m} (r/a)^n \le c_{m+s} (r/a)^s$ for $1 \le n < s$.

### 7. Section 4B Derivative Bohr Endpoints and Notation (`main.tex:695, 701, 717, 815`)

- **Line 695 ($R_{id \to \partial}$ domain notation)**: Writes $R_{id \to \partial} = 1 - \sqrt{2/3}$ without the subscript $1$ on $id$; since `main.tex:607-608` defines $\partial := \partial^1$ on $\mathcal{H}_1(\mathbb{D})$, this denotes $R_{id_1 \to \partial}$. In $\mathcal{H}_0(\mathbb{D})$, `Papers.arxiv_2503_16313.bohrRadius_id_zero_deriv_eq_zero` proves $R_{id_0 \to \partial} = 0$ (`not_bohrRadius_id_zero_deriv_eq`), contrasting with Goluzin's `bohrRadius_id_one_deriv_eq` ($R_{id_1 \to \partial} = 1 - \sqrt{2/3}$).
- **Line 701 (extremal witness typo)**: Prints $f_a(z) = \frac{z-a}{1-az}$ instead of $z \frac{z-a}{1-az}$ (the leading $z$ factor is required to belong to $\mathcal{H}_1(\mathbb{D})$ and have $f_a'(0) = -a$; used to prove `bohrRadiusInit_le_derivBohrUpperBound`).
- **Lines 717 and 815 ($a = 1$ right endpoint)**: Both the $m = 1$ specialization of Theorem E (`main.tex:717`) and the Conjecture (`main.tex:815`) write $a \in (a_0, 1]$ and $a \in (a_1, 1]$ with upper formula $\frac{1}{a}(1 - \sqrt{\frac{1+a}{1+2a}})$. At $a = 1$, Parseval forces $f(z) = c z$, so `bohrRadiusInit_id_one_deriv_one_eq` proves $R_{id_1 \to \partial}(1) = 1 \ne 1 - \sqrt{2/3}$ (`not_bohrRadiusInit_deriv_eq_upperBound_at_one`). Both theorems hold on the open interval $(a_0, 1)$ and $(a_1, 1)$ (`bohrRadiusInit_deriv_eq_upperBound_of_threshold_lt`, `bohrRadiusInit_deriv_eq_upperBound_of_conjecture`).

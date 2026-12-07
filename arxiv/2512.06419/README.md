# Formalization of `arXiv:2512.06419v1`: Multidimensional Analogues of the Improved Bohr's Inequality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Molla Basir Ahamed, Sujoy Majumder, Nabadwip Sarkar, and Ming-Sheng Liu, *"Multidimensional analogues of the improved Bohr's inequality"* (`arXiv:2512.06419v1`, submitted `2025-12-06`; compiled source `P4-Aha_Maj_Sar-25-11-2025.tex`).

## Overview & Scope

All declarations in `Papers/arxiv_2512_06419/` (and the supporting library leaf `PaperLib/Analysis/Complex/BohrInequality/Goluzin.lean`) are verified with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

While all underlying 1D background theorems (Bohr 1914, Theorems A–E, and amended Lemma A) and the repaired multidimensional inequalities (Lemma 3.1(a)–(c), Lemma 3.2, and Theorems 2.1–2.3 on unit-polydisc bounded maps `IsBoundedByOneOnPolydisc n`, with sharpness in dimension $n = 1$) are proved in full, **several key literal statements and all dimension-$n \ge 2$ extremal and sharpness claims in `arXiv:2512.06419v1` do not hold as stated and are formally disproved** under standard Lean axioms in `Refutations.lean`, `ExtremalRefutations.lean`, `NonSharpness.lean`, `PolydiskLemmas.lean`, and `Background1D.lean` (see `## Formalization Notes`). Standing-hypothesis non-vacuity in dimension $n \ge 2$ is confirmed by `Papers.arxiv_2512_06419.standing_hypotheses_nonvacuous`.

## Formalization Notes

Source checked: `P4-Aha_Maj_Sar-25-11-2025.tex` (`arXiv:2512.06419v1`, submitted 2025-12-06; Molla Basir Ahamed, Sujoy Majumder, Nabadwip Sarkar, and Ming-Sheng Liu, *"Multidimensional analogues of the improved Bohr's inequality"*).

All counterexamples, refutations, and amended results below are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. Joint non-vacuity of the standing polydisc hypotheses in dimension $n \ge 2$ is witnessed by `Papers.arxiv_2512_06419.standing_hypotheses_nonvacuous`.

Downstream results not formalized: None. Every main theorem and background lemma in `arXiv:2512.06419v1` has its repaired positive inequality formalized in `Background1D.lean`, `PolydiskLemmas.lean`, and `MainResults.lean`, while the extremal, literal, and $n \ge 2$ sharpness assertions that fail as stated are formally disproved.

---

### 1. Boundedness Domain Hypothesis $\mathbb{P}\Delta(0; 1/n)$ vs. $\mathbb{P}\Delta(0; 1_n)$ in Theorems 2.1–2.3

- **Source locations**: Theorem 2.1 (`P4-Aha_Maj_Sar-25-11-2025.tex:195-196`), Theorem 2.2 (`P4-Aha_Maj_Sar-25-11-2025.tex:207`), Theorem 2.3 (`P4-Aha_Maj_Sar-25-11-2025.tex:213`), `arXiv:2512.06419v1`.
- **Note**: The statements in Section 2 assume $f$ is holomorphic in $\mathbb{P}\Delta(0; 1_n)$ with $|f(z)| \le 1$ only on the shrunk polydisc $\mathbb{P}\Delta(0; 1/n)$, whereas the Section 4 proofs (`P4-Aha_Maj_Sar-25-11-2025.tex:360, 473, 560`) require $|f(z)| \le 1$ on the full unit polydisc $\mathbb{P}\Delta(0; 1_n)$. Under the literal $\mathbb{P}\Delta(0; 1/n)$ hypothesis, all three theorems are false: in dimension $n = 2048$, the entire Walsh–Hadamard bilinear form `walshFun` satisfies $|f(z)| \le 1$ on $\mathbb{P}\Delta(0; 1/2048)$, yet $\mathcal{A}_f$, $\mathcal{B}_f$, and $\mathcal{C}_f$ (under both the repaired and literal definitions) strictly exceed $1$ at $z_j = 1/(3 \cdot 2048)$ (Theorems 2.1 and 2.2) and $z_j = r_0/2048$ (Theorem 2.3), with $r_j = |z_j|$.
- **Formal disproofs** (`Papers/arxiv_2512_06419/Refutations.lean`):
  - `Papers.arxiv_2512_06419.theorem2_1_scaledPolydisc_refutation`
  - `Papers.arxiv_2512_06419.theorem2_2_scaledPolydisc_refutation`
  - `Papers.arxiv_2512_06419.theorem2_3_scaledPolydisc_refutation`
- **Repairs** (`Papers/arxiv_2512_06419/MainResults.lean`):
  - `Papers.arxiv_2512_06419.theorem2_1`, `Papers.arxiv_2512_06419.theorem2_2`, and `Papers.arxiv_2512_06419.theorem2_3` replace the $\mathbb{P}\Delta(0; 1/n)$ boundedness condition with unit-polydisc boundedness `IsBoundedByOneOnPolydisc n f`, matching the Section 4 proofs.

---

### 2. Double-Counted Constant Term and Extra Area Terms in $\mathcal{B}(z, r)$ and $\mathcal{C}_f(r)$

- **Source locations**: Eq. (2.3) in Theorem 2.2 (`P4-Aha_Maj_Sar-25-11-2025.tex:208`) and Eq. (2.4) in Theorem 2.3 (`P4-Aha_Maj_Sar-25-11-2025.tex:215`), `arXiv:2512.06419v1`.
- **Note**: In the printed displays, Theorem 2.2 defines $\mathcal{B}(z, r) := |f(z)|^2 + \mathcal{A}_f(r)$ (Eq. (2.3), `L208`) and Theorem 2.3 defines $\mathcal{C}_f(r) := |f(z)| + \mathcal{A}_f(r) + p \sum_{k=1}^\infty k \sum_{|\alpha|=k} |a_\alpha|^2 r^{2\alpha}$ (Eq. (2.4), `L215`). Because $\mathcal{A}_f(r)$ (Eq. (2.1), `L198`) includes $M_f(|z|) = |a_0| + \sum_{|\alpha|\ge 1}|a_\alpha||z|^\alpha$ as well as $\frac{16}{9} S + \lambda_1 S^2$, both printed formulas double-count $|a_0|$ at $z = 0$ (and Eq. (2.4) also retains the $\frac{16}{9} S + \lambda_1 S^2$ terms). Even under `IsBoundedByOneOnPolydisc n f`, the constant map $f \equiv 4/5$ at $z = 0, r = 0$ gives $\mathcal{B}(0,0) = (4/5)^2 + 4/5 = 41/25 > 1$ and $\mathcal{C}_f(0) = 4/5 + 4/5 = 8/5 > 1$. By contrast, the Section 4 proofs (`L479, 562`) drop $|a_0|$ in the majorant (summing $|\alpha| \ge 1$) and use `functionalB` and `functionalC`.
- **Formal disproofs** (`Papers/arxiv_2512_06419/Refutations.lean`):
  - `Papers.arxiv_2512_06419.theorem2_2_literal_refutation`
  - `Papers.arxiv_2512_06419.theorem2_3_literal_refutation`
- **Repairs**: `functionalB` and `functionalC` in `Papers/arxiv_2512_06419/Defs.lean`, proved for all $n \ge 1$ in `theorem2_2` and `theorem2_3`.

---

### 3. Dimension-$n \ge 2$ Failure of the Extremal $f_a$ and Non-Sharpness in Theorems 2.1–2.3

- **Source locations**: Abstract (`P4-Aha_Maj_Sar-25-11-2025.tex:105`), Theorem 2.1 and Eq. (2.2) (`L196-205, 428-468`), Theorem 2.2 (`L207-211, 514-550`), and Theorem 2.3 (`L213-218, 587-599`), `arXiv:2512.06419v1`.
- **Note**: In dimension $n = 1$, equality is achieved and all five constants ($\lambda_1, \lambda_2, p_0, 1/3, r_0$) are sharp (`Papers.arxiv_2512_06419.theorem2_1_eq_n_one`, `theorem2_1_sharp_coeff_n_one`, `theorem2_1_sharp_radius_n_one`, `theorem2_2_eq_n_one`, `theorem2_2_sharp_coeff_n_one`, `theorem2_2_sharp_radius_n_one`, `theorem2_3_sharp_radius_n_one`, `theorem2_3_sharp_coeff_n_one`). For every $n \ge 2$, however, neither the extremal-equality assertions nor the five sharpness statements extend to the unit-polydisc class `IsBoundedByOneOnPolydisc n`:
  1. **Boundedness failure of $f_a$**: For every $n \ge 2$ and $a \in [0, 1)$, the map `polydiscExtremal n a` ($f_a(z) = (a - \sum_{j=1}^n z_j)/(1 - a \sum_{j=1}^n z_j)$, Eq. (2.2), `L203`) violates $|f_a(z)| \le 1$ on $\mathbb{P}\Delta(0; 1_n)$ (for example at $z = (-3/4, -3/4, 0, \dots, 0) \in \mathbb{P}\Delta(0; 1_n)$).
  2. **Strict inequality in the area-sum evaluation (`L436, 528, 588`)**: Evaluating `polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ)` at $z_j = r_j = \rho$ yields strictly less than the claimed $(n\rho)^2 (1-a^2)^2/(1-a^2(n\rho)^2)^2$ for every $n \ge 2$, $a \in (0, 1)$, and $0 < n\rho \le 1/\sqrt{2}$ (and for $a = 0$ equals $n\rho^2 < n^2\rho^2$). Consequently, even without checking unit-polydisc boundedness, equality fails strictly (`< 1`) in Theorems 2.1 and 2.2 at $f_a$ for every $n \ge 2$ and $a \in [0, 1)$.
  3. **Non-sharpness of all five constants for $n \ge 2$**: On `IsBoundedByOneOnPolydisc n` for $n \ge 2$, because the radial slice bound has a factor $\sqrt{n}$ rather than $n$ in Lemma 3.1(c) and $(r / 1_n)^2 \le 1/4$ for the area term, every theorem holds with strictly larger coefficients and strictly larger radii:
     - `lam₁` enlarges to `16 * lam₁` in Theorem 2.1 (`1/(3n)` enlarges to `11/(30n)`).
     - `lam₂` enlarges to `16 * lam₂` in Theorem 2.2 (`1/(3n)` enlarges to `11/(30n)`).
     - `p₀` enlarges to `4 * p₀` in Theorem 2.3 (`r₀/n` enlarges to `6 * r₀ / (5n)`).
- **Lean 4 counterexample and formalization**:
  - `Papers/arxiv_2512_06419/ExtremalRefutations.lean`: `Papers.arxiv_2512_06419.polydiscExtremal_not_boundedByOne`, `Papers.arxiv_2512_06419.polydiscAreaSum_polydiscExtremal_strict_lt`, `Papers.arxiv_2512_06419.polydiscExtremal_functionalA_lt_one`, `Papers.arxiv_2512_06419.polydiscExtremal_functionalB_lt_one`, `Papers.arxiv_2512_06419.polydiscExtremal_functionalA_lt_one_all`, `Papers.arxiv_2512_06419.polydiscExtremal_functionalB_lt_one_all`.
  - `Papers/arxiv_2512_06419/NonSharpness.lean`: `Papers.arxiv_2512_06419.theorem2_1_coeff_sharpness_ge_two_refutation`, `Papers.arxiv_2512_06419.theorem2_2_coeff_sharpness_ge_two_refutation`, `Papers.arxiv_2512_06419.theorem2_3_coeff_sharpness_ge_two_refutation`, `Papers.arxiv_2512_06419.theorem2_1_radius_sharpness_ge_two_refutation`, `Papers.arxiv_2512_06419.theorem2_2_radius_sharpness_ge_two_refutation`, `Papers.arxiv_2512_06419.theorem2_3_radius_sharpness_ge_two_refutation` (via the strict-enlargement bounds `theorem2_1_not_sharp_coeff_ge_two`, `theorem2_2_not_sharp_coeff_ge_two`, `theorem2_3_not_sharp_coeff_ge_two`, `theorem2_1_not_sharp_radius_ge_two`, `theorem2_2_not_sharp_radius_ge_two`, `theorem2_3_not_sharp_radius_ge_two`).
- **Minor notation typos in the Section 2 and Section 4 text**:
  - `L210` prints $\lambda$ for $\lambda_2$; `L380, 398-423, 441-460, 479-548` write $\lambda$, $\lambda_1$, and $\lambda_3$ inconsistently; `L428` writes $\lambda_2$ in the sharpness paragraph of Theorem 2.1.
  - `L412, 447` write $\psi(s)$ for $\psi_1(s)$ and `L504` writes $\psi(s)$ for $\psi_2(s)$.
  - `L413, 426` write $|a_0| \in [1/3, 1]$ and $[0, 1/3)$ instead of $[1/(3n), 1]$ and $[0, 1/(3n))$.
  - `L436` omits $n^2$ in the series $(a^2 \mathbf{r}^2)^k$ on the middle expression, and `L593` writes $|f(z)|$ instead of $|f_a(z)|$.

---

### 4. Scaled Extremal Eq. (3.10) and Minor Proof Typos in Lemma 3.1(a)–(b)

- **Source locations**: Lemma 3.1, Eq. (3.1), Eq. (3.2), Eq. (3.10), and Eq. (3.11) (`P4-Aha_Maj_Sar-25-11-2025.tex:228-235, 296-308, 332-336`), `arXiv:2512.06419v1`.
- **Note**: The inequalities Eq. (3.1) (Lemma 3.1(a)) and Eq. (3.2) (Lemma 3.1(b)) hold for all $n \ge 1$ (`Papers.arxiv_2512_06419.lemma1_part_a`, `Papers.arxiv_2512_06419.lemma1_part_b`), and are sharp for every $n \ge 1$ via the single-coordinate extremal `coordZeroExtremal n hn a` (`Papers.arxiv_2512_06419.lemma1_part_a_eq_coordZeroExtremal`, `Papers.arxiv_2512_06419.lemma1_part_b_eq_coordZeroExtremal`). However, the paper's sharpness proofs (`L297-308, L332-336`) evaluate the scaled extremal `polydiscExtremalScaled n a` (Eq. (3.10)), claiming exact equality in Eq. (3.1) and Eq. (3.2). Because $\sum_{|\alpha|=k} |a_\alpha|^2 < (\sum_{|\alpha|=k} |a_\alpha|)^2$ for $n \ge 2$ and $k \ge 1$, the evaluation on `polydiscExtremalScaled n a` gives strict `<` whenever $n \ge 2$ and $0 < a < 1$.
- **Formal disproofs** (`Papers/arxiv_2512_06419/PolydiskLemmas.lean`):
  - `Papers.arxiv_2512_06419.lemma1_part_a_scaledExtremal_strict_lt`
  - `Papers.arxiv_2512_06419.lemma1_part_b_scaledExtremal_strict_lt`
- **Minor print typos in Lemma 3.1(a)–(b)**: `L234` prints `||a_\alpha|^2`; `L270` starts the LHS sum index with $k=1$ instead of $|\alpha|=k$; `L282` inserts an extraneous factor `||a_\alpha r^\alpha||_1^2`; `L288` prints $\mathbf{r}^{2(\alpha+1)}$ and $\mathbf{r}^{2\alpha}$ for $\mathbf{r}^{2(k+1)}$ and $\mathbf{r}^{2k}$; `L323` prints $P_k(z)$ without normalizing by $\mathbf{r}$.

---

### 5. Missing Domain Guards and Notation Typos in Lemma 3.1(c)

- **Source locations**: Lemma 3.1(c) (`P4-Aha_Maj_Sar-25-11-2025.tex:236-240, 338-352`), `arXiv:2512.06419v1`.
- **Note**: The literal statement in `L236-240` (and `L347-351`) omits the domain guards $n|a_0|\mathbf{r} < 1$ (Case $|a_0| \ge \mathbf{r}$) and $n\mathbf{r}^2 < 1$ (Case $|a_0| < \mathbf{r}$), and writes $\mathbf{r}^\alpha$ rather than $\mathbf{r}^{|\alpha|}$ (the Section 4 citation at `L366` writes $\mathbf{r}^{|\alpha|}$). Without those domain guards, both branches fail on $\mathbb{P}\Delta(0; 1_n)$ under all standing hypotheses ($r_j > 0$, $\mathbf{r} = \|r\|_\infty < 1$) for $n = 2$:
  - Case $|a_0| \ge \mathbf{r}$: for `coordZeroExtremal 2 _ (3/4)` and $r_j = \mathbf{r} = 3/4$, $1 - 2(3/4)^2 = -1/8 < 0$ (nonzero denominator), making the RHS strictly negative while the tail majorant is nonnegative.
  - Case $|a_0| < \mathbf{r}$: at $f(z) = z_0$ and $r_j = \mathbf{r} = 4/5$, $1 - 2(4/5)^2 = -7/25 \le 0$ exits the positive real radical domain $\sqrt{1 - n\mathbf{r}^2}$ and causes the geometric series $\sum_{k=1}^\infty (n\mathbf{r}^2)^k$ used in `L342` (after substituting $\rho = 1/\mathbf{r}$ at `L346`) to diverge.
  - Additionally, the proof line `L346` substitutes $\rho = 1/|a_0|$ and $\rho = 1/\mathbf{r}$ despite assuming $\rho > 1$ and $\rho\mathbf{r} \le 1$ at `L338` (which fails when $|a_0| = 1$ or $\mathbf{r} = 0$) and reverses the inequality sign in $1 - n|a_0|\mathbf{r} < 1 - |a_0|\mathbf{r}$.
- **Lean 4 counterexample and amended statement** (`Papers/arxiv_2512_06419/PolydiskLemmas.lean`):
  - Literal disproof (standing-hypothesis complete, totalization-free): `Papers.arxiv_2512_06419.lemma1_part_c_literal_refutation`.
  - Domain-guarded proofs: `Papers.arxiv_2512_06419.lemma1_part_c_of_le_norm_zero`, `Papers.arxiv_2512_06419.lemma1_part_c_of_norm_zero_lt`, and `Papers.arxiv_2512_06419.lemma1_part_c`. All Section 4 applications satisfy both guards because $n \cdot \mathbf{r} \le 1/3 < 1$.

---

### 6. Missing Constant Term $b_0$ in Lemma A

- **Source location**: Lemma A (`P4-Aha_Maj_Sar-25-11-2025.tex:221-225`), `arXiv:2512.06419v1`.
- **Note**: Line `L221` writes $|b_0| < 1$ and $g(z) = \sum_{k=1}^\infty b_k z^k$, omitting $b_0$ from the series of $g$ and decoupling $b_0$ from $g(0)$. Taking $b_0 = 4/5$ and $g(z) = z$ violates both parts (a) and (b).
- **Lean 4 counterexample and amended statement** (`Papers/arxiv_2512_06419/Background1D.lean`):
  - Literal disproof: `Papers.arxiv_2512_06419.lemmaA_literal_refutation`.
  - Amended lemmas (with $b_0 = g(0)$): `Papers.arxiv_2512_06419.lemmaA_part_a` and `Papers.arxiv_2512_06419.lemmaA_part_b`.

## Source & Attribution

- **Title**: *Multidimensional analogues of the improved Bohr's inequality*
- **Author(s)**: Molla Basir Ahamed, Sujoy Majumder, Nabadwip Sarkar, Ming-Sheng Liu
- **Copyright**: Copyright © 2025 Molla Basir Ahamed, Sujoy Majumder, Nabadwip Sarkar, Ming-Sheng Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06419v1 (`arXiv:2512.06419v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- **`PaperLib/Analysis/Complex/BohrInequality/Goluzin.lean`**: Reusable library module establishing Rogosinski's partial-sum $L^2$ subordination inequality (`Complex.rogosinski_partialSum_norm_sq_le`), Goluzin's truncated Parseval bound (`Complex.IsBoundedByOneOnDisc.sum_norm_taylorCoeffAtZero_sq_le`), and Goluzin's sharp subdisk area inequality on $0 \le r \le 1/\sqrt{2}$ (`Complex.IsBoundedByOneOnDisc.discSubdiskArea_div_pi_le_inv_sqrt_two`), together with equality on `Complex.bohrExtremal` and sharpness of $1/\sqrt{2}$ via $z \mapsto z^2$.
- **`Papers/arxiv_2512_06419.lean`**: Top-level paper entry point exporting all seven paper submodules (`Papers.arxiv_2512_06419`).
- **`Papers/arxiv_2512_06419/Defs.lean`**: Defines the extremal polynomials $\psi_1, \psi_2$, unique positive roots $a_1, a_2 \in (0, 1)$, sharp constants $\lambda_1, \lambda_2, r_0 = \sqrt{5} - 2, p_0 = 2(\sqrt{5} - 1)$, the polydisc boundedness predicate `IsBoundedByOneOnPolydisc`, majorants/area series (`polydiscBohrMajorant`, `polydiscTailMajorant`, `polydiscAreaSum`), functionals (`functionalA`, `functionalB`, `functionalB_literal`, `functionalC`, `functionalC_literal`), and extremal maps (`polydiscExtremal`, `polydiscExtremalScaled`, `coordZeroExtremal`).
- **`Papers/arxiv_2512_06419/Background1D.lean`**: Formalizes Eq. (1.1), Theorems A–E (with equality on `bohrExtremal` and sharpness of all parameters), Lemma A (repaired + literal refutation), and the sharp 1D algebraic case bounds used in Section 4.
- **`Papers/arxiv_2512_06419/PolydiskLemmas.lean`**: Formalizes 1D radial slices, the unit-torus Parseval identity, summability and radial monotonicity of majorants and area sums, Lemma 3.1(a)–(b) (with `coordZeroExtremal` equality and `polydiscExtremalScaled` strict inequality for $n \ge 2$), repaired domain-guarded Lemma 3.1(c) (plus literal refutation), and Lemma 3.2 (multivariate Schwarz–Pick bound).
- **`Papers/arxiv_2512_06419/MainResults.lean`**: Formalizes the amended Theorems 2.1, 2.2, and 2.3 on `IsBoundedByOneOnPolydisc n` for all $n \ge 1$, dimension-$1$ equality attainment and parameter sharpness, and standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`).
- **`Papers/arxiv_2512_06419/Refutations.lean`**: Formalizes the $n = 2048$ Walsh–Hadamard counterexamples refuting the literal $\mathbb{P}\Delta(0; 1/n)$ boundedness hypotheses of Theorems 2.1–2.3, and the counterexamples refuting the literal double-counted $\mathcal{B}(z, r)$ and $\mathcal{C}_f(r)$ formulas.
- **`Papers/arxiv_2512_06419/ExtremalRefutations.lean`**: Formalizes the dimension-$n \ge 2$ failures of `polydiscExtremal n a` (Eq. (2.2)): failure of unit-polydisc boundedness, strict inequality in the area-sum formulas (`L436, 528, 588`), and strict `< 1` failure of equality attainment in Theorems 2.1 and 2.2.
- **`Papers/arxiv_2512_06419/NonSharpness.lean`**: Formalizes the dimension-$n \ge 2$ non-sharpness theorems showing that on `IsBoundedByOneOnPolydisc n` for $n \ge 2$, $\lambda_1, \lambda_2, p_0, 1/(3n), r_0/n$ can all be strictly improved to $16\lambda_1, 16\lambda_2, 4p_0, 11/(30n), 6r_0/(5n)$.
- **`## Formalization Notes`**: Detailed line-by-line documentation of all verified source discrepancies, disproofs, and repairs.

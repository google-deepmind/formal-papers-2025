# Explicit Solution of Second-Order Delayed Discrete Equations (`arXiv:2502.19814v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Nazim I. Mahmudov, *Explicit solution of second-order delayed discrete equations* (`arXiv:2502.19814v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Formalization Notes

While formalizing Nazim I. Mahmudov, *Explicit solution of second-order delayed discrete equations* (`arXiv:2502.19814v1`, `main.tex`), six statement discrepancies were identified (index shifts, summation bounds, a base-case domain boundary, and a sign typo in the printed explicit formula), together with three implicit/intermediate clarifications noted below. For each statement discrepancy below, the Lean development includes both a counterexample theorem falsifying the literal printed statement and a proved theorem establishing the corrected mathematical statement under standard Lean axioms.

### 1. Determining Matrix Specialization at $A = \Theta$ (Section 2, Remark 1(3), lines 313–322)

- **Printed statement (`arXiv:2502.19814v1`)**: For $A = \Theta$, the determining matrix $Q(t + 1; j)$ is stated to equal $B^j$ when $t + 1 = j$ and $\Theta$ otherwise.
- **Mathematical resolution**: Because the first argument of $Q(t + 1; j)$ is already shifted by $+1$, the recurrence $Q(t + 1; j) = A Q(t; j) + B Q(t; j - 1)$ (`main.tex:260`) with $A = \Theta$ and $Q(1; 0) = I$ evaluates to $B^t = B^j$ when $t = j$ (equivalently $t + 1 = j + 1$) and $\Theta$ otherwise.
- **Lean declarations (`Papers/arxiv_2502_19814/DeterminingMatrix.lean`)**:
  - Counterexample: `Papers.arxiv_2502_19814.not_determiningMatrix_zero_left_paper` ($d = 1, B = 1, t = 0, j = 0$, where $Q(1; 0) = 1 \neq 0$).
  - Corrected identity: `Papers.arxiv_2502_19814.determiningMatrix_zero_left`.

### 2. Inverse $\mathcal{Z}$-Transform of $(z - 1)^{-l}$ at $l = 0$ (Section 2, Lemma 2(5), lines 238–245)

- **Printed statement (`arXiv:2502.19814v1`)**: The inverse $\mathcal{Z}$-transform identity $\mathcal{Z}^{-1}\{(z - 1)^{-l}\}(t) = \binom{t - 1}{l - 1}\sigma(t - l)$ is stated without restricting to $l \ge 1$.
- **Mathematical resolution**: At $l = 0$, $(z - 1)^{-0} = 1 = \mathcal{Z}\{\delta_0\}(z)$ corresponds to the Kronecker delta at $t = 0$, whereas $\binom{t - 1}{-1}\mathbf{1}_{t \ge 0}$ vanishes identically on $\mathbb{N}$. The binomial formula holds for all $l \ge 1$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2502_19814.not_zTransform_choose_zero` (`Papers/arxiv_2502_19814/ZTransformResolvent.lean`).
  - Corrected identity (`1 ≤ l`): `Analysis.zTransform_choose_sub_one` (`PaperLib/Analysis/ZTransform/BasicExt.lean`).

### 3. Summation Upper Bounds in $\mathrm{Sin}^{A,B}(t)$, $\mathrm{Cos}^{A,B}(t)$, and Lemma 5 (Section 2, Definition 4 & Lemma 5, lines 366–391, 467–498)

- **Printed statements (`arXiv:2502.19814v1`)**:
  1. Definition 4 (lines 366–391) writes $\mathrm{Sin}^{A,B}(t)$ with upper summation limit $\lfloor \frac{t - 1}{m + 2} \rfloor$ and $\mathrm{Cos}^{A,B}(t)$ with upper summation limit $\lfloor \frac{t}{m + 2} \rfloor$, whereas Definition 5 (lines 576–599) later writes the full series up to $\infty$.
  2. Lemma 5 (lines 467–474) restricts the index $i$ in $(A + B \sigma^{-m})^t$ and $(A + B z^{-m})^t = \sum_{i=0}^t z^{-im} Q(t + 1; i)$ to $i(m + 1) \le t$ (alongside a $Q(t + 1 - im; i)$ first-argument typo in the operator expansion).
- **Mathematical resolution**: In Definition 4, the binomial coefficient $\binom{t - im}{2l + 1}$ (respectively $\binom{t - im}{2l}$) requires $2l + 1 \le t - im$ (respectively $2l \le t - im$), which allows $l$ up to $\lfloor \frac{t - 1}{2} \rfloor$ (respectively $\lfloor \frac{t}{2} \rfloor$) rather than $\lfloor \frac{t - 1}{m + 2} \rfloor$ (respectively $\lfloor \frac{t}{m + 2} \rfloor$). For $d = 1, A = 1, B = 0, m = 1, t = 3$, the $l = 1, i = 0$ term contributes $(-1)^1 \binom{3}{3} Q(2; 0) = -1$ so $\mathrm{Sin}^{1,0}(3) = 3 - 1 = 2$, whereas $\lfloor \frac{3 - 1}{1 + 2} \rfloor = 0$ drops the $l = 1$ term and gives $3$. Likewise, in $(A + B z^{-m})^t = \sum_{i=0}^t z^{-im} Q(t + 1; i)$ (used over $0 \le i \le t$ on line 524 of the paper's proof), the full range $0 \le i \le t$ is required. Identities (3)–(5) of Lemma 5 are formalized both multiplicatively (`characteristicPoly_mul_zTransform_*`) and in explicit inverse-resolvent form (`zTransform_*_eq_inverse` using `Ring.inverse`).
- **Lean declarations**:
  - Counterexamples: `Papers.arxiv_2502_19814.not_delayedSin_trunc_paper` (`DelayedTrig.lean`, $d = 1, A = 1, B = 0, m = 1, t = 3$), `Papers.arxiv_2502_19814.not_delayShiftOp_trunc_paper` ($d = 1, A = 1, B = 1, m = 1, t = 1$), and `Papers.arxiv_2502_19814.not_polynomial_trunc_paper` ($d = 1, A = 0, B = 1, z = 2, m = 1, t = 1$) (`ZTransformResolvent.lean`).
  - Corrected identities: `Papers.arxiv_2502_19814.delayedCos`, `Papers.arxiv_2502_19814.delayedSin` (`DelayedTrig.lean`), and `Papers.arxiv_2502_19814.delayShiftOp_iterate_eq_sum_determiningMatrix`, `Papers.arxiv_2502_19814.add_zPow_inv_smul_pow`, `Papers.arxiv_2502_19814.characteristicPoly_mul_zTransform_*`, `Papers.arxiv_2502_19814.zTransform_*_eq_inverse` (`ZTransformResolvent.lean`).

### 4. Product Factor Index & Implicit Nonnegativity in Discrete Gronwall (Section 2, Lemma 4, lines 450–465)

- **Printed statement (`arXiv:2502.19814v1`)**: The discrete Gronwall bound is written with product $\prod_{i=j+1}^{t-1} (1 + a(j) f(i))$, using $a(j)$ instead of $a(i)$, and omits explicit nonnegativity hypotheses on $a$ and $f$.
- **Mathematical resolution**: At step $i$, the recurrence multiplies the accumulated sum by $(1 + a(i) f(i))$, yielding $\prod_{i=j+1}^{t-1} (1 + a(i) f(i))$. When $a$ increases with $i$, replacing $a(i)$ by $a(j)$ underestimates the bound. Moreover, $0 \le a(t)$ and $0 \le f(t)$ are implicitly assumed (as in Agarwal's cited monograph and satisfied in Lemma 7 where $a(t) = t(\|A\| + \|B\|)$ and $f(j) = 1$) and are required for the inequality to hold.
- **Lean declarations (`Papers/arxiv_2502_19814/ZTransformResolvent.lean`)**:
  - Counterexample: `Papers.arxiv_2502_19814.not_discrete_gronwall_paper`.
  - Corrected inequality: `Papers.arxiv_2502_19814.discrete_gronwall_sum`.

### 5. Delay Shift in $\Delta^2 \mathrm{Cos}^{A,B}(t)$ (Section 3, Lemma 8, Eq. (3.4), lines 979–993)

- **Printed statement (`arXiv:2502.19814v1`)**: Lemma 8, Eq. (3.4) (line 988) prints $\Delta^2 \mathrm{Cos}^{A,B}(t) = -A \mathrm{Cos}^{A,B}(t - 1) - B \mathrm{Cos}^{A,B}(t - 1 - m)$ for $t \in \mathbb{Z}_0^\infty$ ($t \ge 0$), shifting the right-hand arguments by $-1$.
- **Mathematical resolution**: Since $\Delta \mathrm{Sin}^{A,B}(t) = \mathrm{Cos}^{A,B}(t)$ (Eq. (3.3)) and $\Delta \mathrm{Cos}^{A,B}(t) = -A \mathrm{Sin}^{A,B}(t) - B \mathrm{Sin}^{A,B}(t - m)$ (Eq. (3.2)), applying $\Delta$ to Eq. (3.2) yields $\Delta^2 \mathrm{Cos}^{A,B}(t) = -A \mathrm{Cos}^{A,B}(t) - B \mathrm{Cos}^{A,B}(t - m)$ for all $t \ge 0$ without the $-1$ shift. At $t = 0$ with $d = 1, m = 1, A = 1, B = 0$, $\mathrm{Cos}^{1,0}(0) = 1$ while $\mathrm{Cos}^{1,0}(-1) = 0$, so $\Delta^2 \mathrm{Cos}^{1,0}(0) = -1 \neq 0 = -A \mathrm{Cos}^{1,0}(-1) - B \mathrm{Cos}^{1,0}(-2)$.
- **Lean declarations (`Papers/arxiv_2502_19814/DelayedTrig.lean`)**:
  - Counterexample: `Papers.arxiv_2502_19814.not_fwdDiffSq_delayedCos_paper` ($d = 1, m = 1, A = 1, B = 0, t = 0$).
  - Corrected identities: `Papers.arxiv_2502_19814.fwdDiffSq_delayedCos` (`0 ≤ t`) and `Papers.arxiv_2502_19814.fwdDiffSq_delayedSin` (`0 ≤ t`).

### 6. Sign of the Initial-History Sum in Theorem 1 and Theorem 2 (Section 3, Eq. (3.1), line 849 & Eq. (3.6), line 1131)

- **Printed statements (`arXiv:2502.19814v1`)**: Both Theorem 1, Eq. (3.1) (line 849) and Theorem 2, Eq. (3.6) (line 1131) display a leading `+` sign before the initial-history sum:
  \[
    y(t) = \mathrm{Cos}^{A,B}(t)\varphi(0) + \mathrm{Sin}^{A,B}(t)\Delta\varphi(0) + \sum_{i=-m}^{-1} \mathrm{Sin}^{A,B}(t - i - m - 1) B \varphi(i) + \sum_{j=0}^{t-2} \mathrm{Sin}^{A,B}(t - j - 1) f(j).
  \]
- **Mathematical resolution**: Transposing the delayed history term $z^{-m} \sum_{k=1}^m z^k B \varphi(-k)$ from the left-hand side of the $\mathcal{Z}$-transformed equation to the right-hand side produces a minus sign, as derived on line 950 of the paper's proof of Theorem 1:
  \[
    y(t) = \mathrm{Cos}^{A,B}(t)\varphi(0) + \mathrm{Sin}^{A,B}(t)\Delta\varphi(0) - \sum_{i=-m}^{-1} \mathrm{Sin}^{A,B}(t - i - m - 1) B \varphi(i) + \sum_{j=0}^{t-2} \mathrm{Sin}^{A,B}(t - j - 1) f(j).
  \]
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2502_19814.not_explicitDelayedSol_plus_paper` (`Papers/arxiv_2502_19814/DirectVerification.lean`, with $d = 1, m = 1, A = 0, B = 1, \varphi(-1) = 1, \varphi(0) = \varphi(1) = 0, f = 0, t = 2$, where $y(2) = -1$ while the `+`-sign formula gives $+1$).
  - Corrected definition & theorems: `Papers.arxiv_2502_19814.explicitDelayedSol`, `Papers.arxiv_2502_19814.explicitDelayedSol_eq_of_isExpBounded` (`Papers/arxiv_2502_19814/ExplicitSolution.lean`), and `Papers.arxiv_2502_19814.explicitDelayedSol_eq` (`Papers/arxiv_2502_19814/DirectVerification.lean`).

### 7. Concrete Norm Majorants $l_s(t), l_c(t)$ (Section 2, Lemma 6, Eq. (2.3), lines 601–640)

- **Printed statement (`arXiv:2502.19814v1`)**: Lemma 6 states $\|\mathrm{Sin}^{A,B}(t)\| \le l_s(t)$ and $\|\mathrm{Cos}^{A,B}(t)\| \le l_c(t)$ without defining $l_s(t)$ or $l_c(t)$ explicitly, and its proof writes the outer summation limit $\lfloor \frac{t - m - 1}{m + 2} \rfloor$ (which drops nonzero terms, e.g., at $t = 1, m = 1$ where $\lfloor -1/(m+2) \rfloor = -1$).
- **Mathematical resolution**: `DelayedTrig.lean` defines `delayedSinBound` (`l_s(t)`) and `delayedCosBound` (`l_c(t)`) as the concrete full binomial-norm majorants summing over all $0 \le l \le t$ and proves `norm_delayedSin_le`, `norm_delayedCos_le`, and the exponential growth bounds `delayedSinBound_le_pow` and `delayedCosBound_le_pow`.

### 8. Intermediate Volterra Weight in Lemma 7 Proof (Section 2, Lemma 7, lines 701–716)

- **Printed proof (`arXiv:2502.19814v1`)**: Summing $\sum_{r=0}^{t-1} \sum_{j=0}^{r-1} g(j)$ in Lemma 7 prints the weight $(t - j)$ instead of $(t - 1 - j)$.
- **Mathematical resolution**: Reversing the order of summation over $0 \le j < r \le t - 1$ gives weight $(t - 1 - j)$, proved in `Papers.arxiv_2502_19814.isDelayedDiscreteSol_volterra_eq` (`Papers/arxiv_2502_19814/ZTransformResolvent.lean`).

## Source & Attribution

- **Title**: *Explicit solution of second-order delayed discrete equations*
- **Author**: Nazim I. Mahmudov
- **Source**: <https://arxiv.org/abs/2502.19814> (`arXiv:2502.19814v1`)
- **Copyright / Public Domain Dedication**: Dedicated to the public domain by the creator under CC0 1.0 Universal (`CC0 1.0`).
- **Source Paper License**: CC0 1.0 Universal (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code at <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see CC0 1.0 Universal Section 4(b), <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2502_19814/`) and accompanying documentation (`README.md`) are an AI-generated adaptation of the preprint `arXiv:2502.19814v1`. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope & Module Map

Every compiled definition, remark, lemma, and theorem in `main.tex` (`arXiv:2502.19814v1`) is formalized on real $d \times d$ matrices `Matrix (Fin d) (Fin d) ℝ` acting on `EuclideanSpace ℝ (Fin d)` via `Matrix.toEuclideanCLM` and the unilateral $\mathcal{Z}$-transform (`PaperLib.Analysis.ZTransform.BasicExt`):

| Module | Source Reference (`arXiv:2502.19814v1`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| `PaperLib.Analysis.ZTransform.BasicExt` | Section 2, Definition 1, Lemma 1, Lemma 2 (lines 170–254) | `Analysis.IsExpBounded`, `Analysis.causalConv`, `Analysis.zTransform`, `Analysis.eq_of_zTransform_eq_on_gt`, `Analysis.zTransform_choose_sub_one`, `Analysis.zTransform_shift`, `Analysis.zTransform_int_sub`, `Analysis.zTransform_causalConv` |
| `Papers.arxiv_2502_19814.DeterminingMatrix` | Section 1, Eqs. (1.1)–(1.2); Section 2, determining matrix equation (lines 257–274), Remark 1 (Eq. (2.1)), Lemma 3 (Eq. (2.2)) | `fwdDiff`, `fwdDiffSq`, `IsDelayedDiscreteSol`, `existsUnique_isDelayedDiscreteSol`, `determiningMatrix`, `determiningMatrix_zero_left`, `not_determiningMatrix_zero_left_paper`, `add_pow_eq_sum_determiningMatrix`, `add_smul_pow_eq_sum_determiningMatrix` |
| `Papers.arxiv_2502_19814.DelayedTrig` | Section 2, Definitions 2–5 (lines 327–391, 576–599), Remark 2 (lines 393–414), Lemma 6 (Eq. (2.3)); Section 3, Lemma 8 (Eqs. (3.2)–(3.5)) | `delayedMatrixCos`, `delayedMatrixSin`, `delayedCos`, `delayedSin`, `not_delayedSin_trunc_paper`, `delayedCos_zero_left`, `delayedSin_zero_left`, `norm_delayedCos_le`, `norm_delayedSin_le`, `fwdDiff_delayedSin`, `fwdDiff_delayedCos`, `fwdDiffSq_delayedCos`, `fwdDiffSq_delayedSin`, `not_fwdDiffSq_delayedCos_paper` |
| `Papers.arxiv_2502_19814.ZTransformResolvent` | Section 2, Lemma 2(5) (lines 238–245), Lemma 4 (lines 450–465), Lemma 5, Lemma 7 | `discrete_gronwall_sum`, `not_discrete_gronwall_paper`, `isDelayedDiscreteSol_volterra_eq`, `IsDelayedDiscreteSol.isExpBounded`, `delayShiftOp`, `delayShiftOp_iterate_eq_sum_determiningMatrix`, `not_delayShiftOp_trunc_paper`, `not_zTransform_choose_zero`, `not_polynomial_trunc_paper`, `characteristicPoly`, `isUnit_characteristicPoly`, `characteristicPoly_mul_zTransform_delayedSin_sub_one`, `characteristicPoly_mul_zTransform_delayedSin_sub_nat`, `characteristicPoly_mul_zTransform_delayedSin_nat`, `characteristicPoly_mul_zTransform_delayedCos_nat`, `zTransform_delayedSin_sub_one_eq_inverse`, `zTransform_delayedSin_sub_nat_eq_inverse`, `zTransform_delayedCos_nat_eq_inverse` |
| `Papers.arxiv_2502_19814.ExplicitSolution` | Section 3, Theorem 1, Eq. (3.1) | `explicitDelayedSol`, `explicitDelayedSol_nat_eq`, `explicitDelayedSol_eq_of_isExpBounded`, `explicitDelayedSol_eq_of_isExpBounded_of_two_le` |
| `Papers.arxiv_2502_19814.DirectVerification` | Section 3, Theorem 2, Eq. (3.6) | `isDelayedDiscreteSol_explicitDelayedSol`, `explicitDelayedSol_eq`, `explicitDelayedSol_eq_of_two_le`, `not_explicitDelayedSol_plus_paper` |

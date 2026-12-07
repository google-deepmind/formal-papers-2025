# `arXiv:2509.03532`: Bohr-Type Inequalities for Vector-Valued Holomorphic Functions with Lacunary Series in Complex Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sabir Ahammed, Molla Basir Ahamed, and Rajesh Hossain, *The Bohr
inequality for vector-valued holomorphic functions with lacunary series in complex Banach spaces*
(`arXiv:2509.03532v1`).

**Scope and verification status:** All formal results in this directory are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. The independent main
results **Theorem 2.1** (Section 2.1, with unique root characterization and sharpness) and
**Corollary 2.1** (Section 2.1, with sharpness), together with all sound upstream lemmas (generalized
Schwarz lemma from Section 1.4, Lemma A with full $[0, 1]$ sharpness, Lemma B, Lemma C, Fréchet
Taylor expansion, Wiener vector coefficient bound `(4.1)`, and difference estimate `(4.2)`), the
repaired $n = 1$ case of **Lemma 3.1**, and all surviving one-dimensional ($n = 1$) positive
specializations (**Theorem 2.2**, **Theorem 2.3**, **Corollary 2.2**, and **Theorem 2.4**, each
with root uniqueness where applicable and sharpness), are formally proved. **However**, **Lemma 3.1**
(Section 3) and its four dependent multi-dimensional claims (**Theorem 2.2**, **Theorem 2.3**,
**Corollary 2.2**, and **Theorem 2.4**) do not hold as stated for any dimension $n \ge 2$ and
$1 \le t \le \infty$; each is formally disproved under all standing and local hypotheses below, and
no conditional multi-dimensional proofs are included.

## Module Map

| File | Contents |
| --- | --- |
| `Papers/arxiv_2509_03532/Defs.lean` | Bounded holomorphic & balanced constant-term predicates, functionals `bohrFunctionalN1`, `areaFunctionalS`, `bohrFunctionalMN`, weight polynomial `weightPolyW`, and characteristic equations `xiEq`, `thm22Eq`, `thm24Eq` on `PiLp t (fun _ : Fin n ↦ ℂ)` |
| `Papers/arxiv_2509_03532/Lemmas.lean` | Generalized Schwarz lemma (`schwarz_order_bound`), Lemma A (`lemma_A`, `lemma_A_sharp`), Lemma B (`lemma_B`), Lemma C (`lemma_C`), Fréchet Taylor expansion (`hasSum_taylorHomogPoly`), Wiener vector coefficient bound (`norm_taylorHomogPoly_le_one_sub_sq`), difference bound (`norm_comp_sub_zero_le`), witness builders, and non-vacuity (`standing_hypotheses_nonvacuous`) |
| `Papers/arxiv_2509_03532/MainTheorems.lean` | Unique root of `xiEq` (`existsUnique_root_xiEq`), Theorem 2.1 (`theorem_2_1`, `theorem_2_1_sharp`), Corollary 2.1 (`corollary_2_1`, `corollary_2_1_sharp`), and repaired $n = 1$ Lemma 3.1 (`lemma_3_1_dim_one_repaired`) |
| `Papers/arxiv_2509_03532/DimOneTheorems.lean` | Surviving one-dimensional ($n = 1$) positive specializations and sharpness proofs for Theorem 2.2 (`existsUnique_root_thm22Eq`, `theorem_2_2_dim_one`, `theorem_2_2_dim_one_sharp`), Theorem 2.3 (`theorem_2_3_dim_one`, `theorem_2_3_dim_one_sharp`), Corollary 2.2 (`corollary_2_2_dim_one`, `corollary_2_2_dim_one_sharp`), and Theorem 2.4 (`existsUnique_root_thm24Eq`, `theorem_2_4_dim_one`, `theorem_2_4_dim_one_sharp`) |
| `Papers/arxiv_2509_03532/Refutations.lean` | Formal disproofs `lemma_3_1_printed_false`, `lemma_3_1_false_of_two_le`, `theorem_2_2_false_of_two_le`, `corollary_2_2_false_of_two_le`, `theorem_2_3_false_of_two_le`, and `theorem_2_4_false_of_two_le` |

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled source
`Aha-Aha-Hos-26-08-2025.tex` of Sabir Ahammed, Molla Basir Ahamed,
and Rajesh Hossain, *The Bohr inequality for vector-valued holomorphic functions with lacunary
series in complex Banach spaces* (`arXiv:2509.03532v1`). All disproofs and non-vacuity witnesses
below are formally proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All standing hypotheses of Sections 2–3 (holomorphicity on $B_{\ell_t^n}$, values in
$\overline{\mathbb{D}}^n$, balanced constant term $|f(0)_j| = \|f(0)\|_\infty$ for all $j$, and
Schwarz mappings of exact orders $m_1, m_2 \ge 1$) are jointly inhabited on non-constant mappings
for every $n \ge 1$ and $1 \le t \le \infty$
(`Papers.arxiv_2509_03532.standing_hypotheses_nonvacuous`).

### 1. Lemma 3.1 (Section 3, `Aha-Aha-Hos-26-08-2025.tex:656-662`)

1. **Printed denominator typo (false for all $n \ge 1$)**: The stated inequality in
   `Aha-Aha-Hos-26-08-2025.tex:659` writes the right-hand side as
   $(1 - \|a\|_\infty^2) \|z\|_t^N / (1 - \|z\|_t^2)$ (and repeats the denominator $1 - |\zeta|^2$
   on lines 671 and 677), whereas Lemma C (line 651) and the downstream proofs of Theorems 2.2, 2.3,
   and 2.4 use denominator $1 - \|z\|_t$. For $n \ge 1$, $1 \le t \le \infty$, $N = 1$,
   $f(z) = (z_1, \dots, z_1)$, and $z = (1/2, 0, \dots, 0)$, the left-hand side equals $1$ while
   the printed right-hand side equals $2/3 < 1$.
   - Formal disproof: `Papers.arxiv_2509_03532.lemma_3_1_printed_false`.
   - Repaired $n = 1$ version (with denominator $1 - \|z\|_t$):
     `Papers.arxiv_2509_03532.lemma_3_1_dim_one_repaired`.

2. **Multi-dimensional counterexample for all $n \ge 2$**: Even after replacing
   $1 - \|z\|_t^2$ by the intended denominator $1 - \|z\|_t$, Lemma 3.1 is false for every
   $n \ge 2$ and every $1 \le t \le \infty$. In the proof (`Aha-Aha-Hos-26-08-2025.tex:671-677`),
   Lemma C is applied coordinatewise to each $h_j(\zeta) = f_j(\zeta z_0)$, and then
   $\max_{1 \le j \le n}$ is moved inside the series over $s$, which is invalid when distinct
   coordinates achieve the maximum at different homogeneous degrees $s$. Taking $N = 1$,
   $f(z) = (z_1, z_1^2, 0, \dots, 0) \in \mathcal{H}(B_{\ell_t^n}, \overline{\mathbb{D}}^n)$
   (which satisfies $|a_j| = \|a\|_\infty = 0$ for all $j$), and $z = (1/2, 0, \dots, 0)$ yields
   $\mathcal{M}_f^1(1/2) = 11/8 > 1 = (1 - \|a\|_\infty^2) \cdot (1/2)/(1 - 1/2)$.
   - Formal disproof: `Papers.arxiv_2509_03532.lemma_3_1_false_of_two_le`.
   - Standing-hypothesis non-vacuity: `Papers.arxiv_2509_03532.standing_hypotheses_nonvacuous`.

### 2. Theorem 2.2 (Section 2.1, `Aha-Aha-Hos-26-08-2025.tex:560-570`)

The proof (`Aha-Aha-Hos-26-08-2025.tex:770`) relies on Lemma 3.1 for $N = 1$, and the theorem
statement itself is false for every $n \ge 2$ and every $1 \le t \le \infty$. Taking $p = 2$,
$m_1 = 2$ (where the minimal root in $(0, 1)$ of $r/(1-r) + r^2/(1-r^2) - 1 = 0$ is
$R_2(2) = (\sqrt{13} - 1)/6$), $f(z) = (z_1, z_1^2, 0, \dots, 0)$, $v_1(z) = (z_1^2, 0, \dots, 0)$,
and $z = (2/5, 0, \dots, 0)$ (with $\|z\|_t = 2/5 < R_2(2)$) gives
$\|f(0)\|_\infty^2 + \mathcal{N}_f^1(\|z\|_t) + \|f(v_1(z)) - f(0)\|_\infty = 386/375 > 1$.
- Formal disproof ($n \ge 2$): `Papers.arxiv_2509_03532.theorem_2_2_false_of_two_le`.
- Surviving $n = 1$ theorem & sharpness: `Papers.arxiv_2509_03532.theorem_2_2_dim_one` and
  `Papers.arxiv_2509_03532.theorem_2_2_dim_one_sharp`.

### 3. Theorem 2.3 (Section 2.1, `Aha-Aha-Hos-26-08-2025.tex:581-597`) and Corollary 2.2 (Section 2.1, `Aha-Aha-Hos-26-08-2025.tex:610-615`)

The proof (`Aha-Aha-Hos-26-08-2025.tex:801`) relies on Lemma 3.1 for $N = 1$, and both Theorem 2.3
and Corollary 2.2 are false for every $n \ge 2$ and every $1 \le t \le \infty$. Taking $p = 1$,
$N = 1$, $d_1 = 8/9$ (which satisfies the coefficient condition of Theorem 2.3 at
`Aha-Aha-Hos-26-08-2025.tex:590` since $M_1 = 3/8$, $c_1 = 4$, and $8 d_1 M_1^2 = 1 \le 1$),
$b = 7/10$, $f(z) = ((b - z_1)/(1 - b z_1), (b - z_1^2)/(1 - b z_1^2), b, \dots, b)$ (satisfying
$|a_j| = \|a\|_\infty = b$ for all $j$), and $z = (1/3, 0, \dots, 0)$ (with
$\|z\|_t = 1/3 = R_3(1)$), the partial sum through degree $s = 3$ alone already gives
$\|f(0)\|_\infty + \mathcal{N}_f^1(1/3) + (8/9) S_z > 1$.
- Formal disproofs ($n \ge 2$): `Papers.arxiv_2509_03532.corollary_2_2_false_of_two_le` and
  `Papers.arxiv_2509_03532.theorem_2_3_false_of_two_le`.
- Surviving $n = 1$ theorems & sharpness: `Papers.arxiv_2509_03532.theorem_2_3_dim_one`,
  `Papers.arxiv_2509_03532.theorem_2_3_dim_one_sharp`,
  `Papers.arxiv_2509_03532.corollary_2_2_dim_one`, and
  `Papers.arxiv_2509_03532.corollary_2_2_dim_one_sharp`.

### 4. Theorem 2.4 (Section 2.1, `Aha-Aha-Hos-26-08-2025.tex:618-628`)

The proof (`Aha-Aha-Hos-26-08-2025.tex:850`) relies on Lemma 3.1, and the theorem statement is
false for every $n \ge 2$ and every $1 \le t \le \infty$. Taking $p = 2$, $m_1 = 3$, $N = 1$
(where the unique root $R^2_{3,1} \in (0, 1)$ of $2(1-r^3)/(1+r^3) - 2r/(1-r) = 0$ satisfies
$9/20 < R^2_{3,1} < 1/2$), $f(z) = (z_1, z_1^2, 0, \dots, 0)$, $v_1(z) = (z_1^3, 0, \dots, 0)$,
and $z = (9/20, 0, \dots, 0)$ gives
$\|f(v_1(z))\|_\infty^2 + \mathcal{M}_f^1(9/20) \ge 96381/88000 > 1$.
- Formal disproof ($n \ge 2$): `Papers.arxiv_2509_03532.theorem_2_4_false_of_two_le`.
- Surviving $n = 1$ theorem & sharpness: `Papers.arxiv_2509_03532.theorem_2_4_dim_one` and
  `Papers.arxiv_2509_03532.theorem_2_4_dim_one_sharp`.

### 5. Minor Typographical & Proof-Witness Discrepancies in Sound Results

- **Lemma A (Section 3, `Aha-Aha-Hos-26-08-2025.tex:639`)**: The printed right-hand side writes
  $(\|f(z)\|_Y + \|z\|_X) / (1 + \|f(z)\|_Y \|z\|_X)$ instead of
  $(\|f(0)\|_Y + \|z\|_X) / (1 + \|f(0)\|_Y \|z\|_X)$. The intended estimate with $\|f(0)\|_Y$
  (used in the proofs of Theorems 2.1 and 2.4 and matching the cited source) and its sharpness are
  proved in `Papers.arxiv_2509_03532.lemma_A` and `Papers.arxiv_2509_03532.lemma_A_sharp`.
- **Theorem 2.1 sharpness witness (Section 4, `Aha-Aha-Hos-26-08-2025.tex:728,732,745`)**: The
  proof's extremal map $F(z) = ((b + z_1)/(1 + b z_1), 0, \dots, 0)$ violates $|a_j| = \|a\|_\infty$
  for $n \ge 2$ when $b > 0$, and $v_2(z) = l_{z_0}(z)^{m_2 - 1} z$ yields denominator
  $1 + b r^{m_2}$ rather than $1 - b r^{m_2}$ in $\|F(v_2(z)) - F(0)\|_\infty$. Theorem 2.1 and
  its sharpness remain true for all $n \ge 1$ and $1 \le t \le \infty$; the Lean proof in
  `Papers.arxiv_2509_03532.theorem_2_1_sharp` uses the balanced map
  $F_j(z) = (b - z_1)/(1 - b z_1)$ for all $j \in \{1, \dots, n\}$ together with
  $v_1(z) = (-z_1^{m_1}, 0, \dots, 0)$ and $v_2(z) = (z_1^{m_2}, 0, \dots, 0)$.

## Source & Attribution

- **Title**: *The Bohr inequality for vector-valued holomorphic functions with lacunary series in complex Banach spaces*
- **Author(s)**: Sabir Ahammed, Molla Basir Ahamed, Rajesh Hossain
- **Copyright**: Copyright © 2025 Sabir Ahammed, Molla Basir Ahamed, Rajesh Hossain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.03532 (`arXiv:2509.03532v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

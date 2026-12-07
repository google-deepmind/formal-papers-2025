# Quantum Recurrences and the Arithmetic of Floquet Dynamics (`arXiv:2508.09933v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quantum recurrences and the arithmetic of Floquet dynamics*
(`arXiv:2508.09933v3`, *Quantum* 10, 2074 (2026)) inside `namespace Papers.arxiv_2508_09933`,
proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with
no `sorry`s and no additional axioms.

## Formalization Notes

The following discrepancies were identified while formalizing
`main.tex` (`arXiv:2508.09933v3`, *Quantum* 10, 2074 (2026))
in Lean 4. Every item below is accompanied by a compiling counterexample and an amended statement
under standard Lean axioms.

---

### 1. Irrational multiples of `π` and exact quasi-periodicity (`main.tex:297`)

* **Printed statement (`main.tex:297`)**:
  > *"When $\kappa$ is an irrational multiple of $\pi$, the parameter $\mu$ can be either algebraic
  > or transcendental; however, in this case exact recurrences do not occur, and the system’s
  > dynamics densely fill the accessible phase space."*
* **Note**:
  Under the paper's standing definition of exact recurrence (`IsQuasiPeriodic`: $U^n = \tau I$ for
  some $n \ge 1$ and global phase $\tau \in U(1)$), the claim holds if one restricts to
  **strict** periodicity ($\tau = 1$, where $\det(U^n) = \mu^{20n} = 1$ forces $\kappa \in \mathbb{Q}\pi$)
  or if $\mu = e^{-i\kappa/12}$ is **transcendental** over $\mathbb{Q}$. However, when $\kappa$ is
  an irrational multiple of $\pi$ for which $\mu$ is **algebraic**, exact quasi-periodic
  recurrences can occur. Setting $\kappa = 3 \arcsin\sqrt{2 - \sqrt{2}}$, we have
  $\mu^4 - \mu^{-4} = -2i\sqrt{2 - \sqrt{2}}$, whose square $-8 + 4\sqrt{2}$ has minimal
  polynomial $X^2 + 16X + 32$ over $\mathbb{Q}$ with conjugate $-8 - 4\sqrt{2}$ outside $[-4, 4]$,
  precluding $\mu^4$ from being a root of unity; yet $U(\mu)$ satisfies
  $p_U(t) p_U(-t) = t^8 + \mu^{40}$ and has exact minimal quasi-period $n = 8$.
* **Lean verification (`IrrationalDynamics.lean`)**:
  * Counterexample: `qktIrrationalKappa`, `qktIrrationalMu`,
    `qktIrrationalKappa_not_rat_mul_pi`, `isAlgebraic_qktIrrationalMu`,
    `qktUnitary_qktIrrationalMu_pow_eight`, `hasQuasiPeriod_qktUnitary_qktIrrationalMu`, and
    `quasiPeriod_qktUnitary_qktIrrationalMu`.
  * Sharp amended statements: `rat_mul_pi_of_qktUnitary_pow_eq_one` (strict periodicity forces
    $\kappa \in \mathbb{Q}\pi$) and `not_isQuasiPeriodic_of_transcendental_qktMu` (transcendental
    $\mu$ precludes quasi-periodicity).

---

### 2. Candidate period counts for `φ(n) ∣ 384` and `φ(n) ∣ 768` (`main.tex:300, 302`)

* **Printed statement (`main.tex:300, 302`)**:
  Reports `141` candidate values of $n \ge 1$ satisfying $\varphi(n) \mid 384$ (for $\kappa = 3\pi/2$)
  and `183` candidate values satisfying $\varphi(n) \mid 768$ (for $\kappa = 3\pi/4$).
* **Note**:
  Exhaustive prime-factor classification of $\{n \in \mathbb{N}_{\ge 1} \mid \varphi(n) \mid B\}$
  (using $n \le 2\varphi(n)^2$) shows that the exact cardinalities are `140` (for $B = 384$) and
  `182` (for $B = 768$), each off by $1$ from the printed counts. The reported maxima `1680` and
  `3570` are exact. (Separately, `main.tex:302` prints $\mu = e^{2\pi i / 32}$ with a positive sign
  where Eq. (11) and the definition following Eq. (19) give $e^{-i\kappa/12} = e^{-2\pi i / 32}$;
  non-periodicity holds for both.)
* **Lean verification (`CandidateSets.lean`, `SpinThreeHalfDynamics.lean`)**:
  * Disproofs: `card_totientDivisorSet_384_ne_141` and `card_totientDivisorSet_768_ne_183`.
  * Exact characterizations: `totientDivisorSet_384_eq`, `card_totientDivisorSet_384`,
    `max_totientDivisorSet_384`, `totientDivisorSet_768_eq`, `card_totientDivisorSet_768`,
    `max_totientDivisorSet_768`, and `not_isQuasiPeriodic_qktUnitary_exp_two_pi_div_32`.

---

### 3. Wigner small-`d` normalization factor and summation upper bound (`main.tex:422`)

* **Printed statement (`main.tex:422`)**:
  Prints $\eta(j, m, m') = (j+m')!(j-m')!(j+m)!(j+m)!$ (repeating $(j+m)!$ in place of $(j-m)!$)
  and $s_{\max} = \min(j+m, j-m)$ (in place of $\min(j+m, j-m')$).
* **Note**:
  Evaluating the literal printed formula `wignerSmallDErratumEntry` at spin $j = 3/2$ gives
  non-unitary / mis-scaled entries:
  * At $m' = m = 3/2, \alpha = 0$, the printed formula yields $\sqrt{6} > 1$ instead of $1$.
  * At $m' = m = 3/2, \alpha = \pi/2$, it yields $\sqrt{3}/2$ instead of $1/(2\sqrt{2})$.
  * At $m' = -1/2, m = 3/2, \alpha = \pi/2$, $s_{\min} = 2 > 0 = s_{\max}$ produces an empty sum
    $0$ instead of $\sqrt{3/2}/2$.
* **Lean verification (`Appendix.lean`, `SpinThreeHalf.lean`)**:
  * Disproofs: `wignerSmallDErratumEntry_three_zero_zero_zero`,
    `wignerSmallDErratumEntry_three_zero_zero_pi_div_two`, and
    `wignerSmallDErratumEntry_three_two_zero_pi_div_two`.
  * Amended definitions & validation: `wignerEta`, `wignerSmallDEntry`, and `qktAlpha_eq_wignerSmallD`
    (matching all 16 entries of $U_\alpha$ in Eq. (19)).

---

### 4. Rationality of `d^j_{m' m}(π/2) / √η` for half-integer spin (`main.tex:423`)

* **Printed statement (`main.tex:423`)**:
  > *"When $\alpha = \pi/2$ we have $\cos\alpha/2 = \sin\alpha/2 = \frac{1}{\sqrt{2}}$. Therefore,
  > $d^j_{m' m}$ is $[\eta(j, m, m')]^{\frac{1}{2}}$ times a rational number."*
* **Note**:
  Since the total power of $\cos(\alpha/2) = \sin(\alpha/2) = 1/\sqrt{2}$ in every summand is $2j$,
  $d^j_{m' m}(\pi/2) = \sqrt{\eta(j, m, m')} \, (1/\sqrt{2})^{2j} \, q$ with $q \in \mathbb{Q}$.
  This is a rational multiple of $\sqrt{\eta}$ when $j \in \mathbb{Z}$, whereas for half-integer
  spin $j \in \mathbb{Z} + \frac{1}{2}$ an irrational factor $1/\sqrt{2}$ persists. For
  $j = 3/2, m' = m = 3/2$, $\sqrt{\eta(3/2, 3/2, 3/2)} = 6 \in \mathbb{Q}$ while
  $d^{3/2}_{3/2, 3/2}(\pi/2) = 1/(2\sqrt{2}) \notin \mathbb{Q}$.
* **Lean verification (`Appendix.lean`, `SpinThreeHalf.lean`)**:
  * Counterexample: `wignerSmallDMatrix_three_zero_zero_not_sqrt_eta_mul_rat`.
  * Repaired factorization & integer-spin theorem: `wignerSmallDMatrix_pi_div_two_factorization`
    and `wignerSmallDMatrix_pi_div_two_even_eq_sqrt_mul_rat`.

## Source & Attribution

- **Title**: *Quantum recurrences and the arithmetic of Floquet dynamics*
- **Author(s)**: Amit Anand, Dinesh Valluri, Jack Davis, Shohini Ghose
- **Copyright**: Copyright © 2026 Amit Anand, Dinesh Valluri, Jack Davis, Shohini Ghose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09933 (`arXiv:2508.09933v3`); DOI: https://doi.org/10.22331/q-2026-04-20-2074; Quantum 10, 2074 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all definitions, lemmas, theorems, examples, and applications in
`main.tex` (`arXiv:2508.09933v3`) under standard Lean axioms:

- **Arithmetic framework (Section 2)**: Quasi-periodicity (`U ^ n = τ • 1` with `n ≥ 1` and
  `‖τ‖ = 1`), diagonalizability of periodic unitaries, Lemma 2.1 (labeled `lemma:lemma 1`; GCD
  coprimality and Bézout relations on eigenvalue phase exponents), containment of `ζₙ` and
  `τ^{1/n}` in the splitting field `L` of `U.charpoly` over the entry field `K`,
  `L = K(ζₙ, τ^{1/n})`, Theorem 2.2 (labeled `Theorem 1`; `φ(n) ∣ d! * [K : ℚ]`), and the finite
  totient bound `n ≤ 2 * φ(n) ^ 2`.
- **Quantum kicked top & many-body extension (Section 3)**: Algebraicity of general spin-`j`
  QKT unitaries at rational multiples of `π`; complete spin-`3/2` QKT analysis (`U ∈ U(4)`,
  `U_α = d^{3/2}(π / 2)`, characteristic polynomials, parameter field degrees `[K : ℚ] = 16` at
  `κ = 3π/2` and `32` at `κ = 3π/4`); three-virtual-qubit Dicke embedding and single-qubit
  von Neumann entropy / purity criterion; proof of exact minimal quasi-period `n = 12` at
  `κ = 3π/2`; proof of non-quasi-periodicity for all `n ≥ 1` at `κ = 3π/4`; and the many-body
  stepwise-drive extension (`U = U₁ * U₂`).
- **Mathematical background (Appendix A)**: Field-extension tower law, algebraic vs. finite
  extensions (including the infinite algebraic root-of-unity field `ℚ(S)`), simple extensions
  via Bézout inverses, cyclotomic polynomials and `[ℚ(ζₙ) : ℚ] = φ(n)`, and Wigner small-`d`
  and `D`-matrices.

### Formalization Boundaries

- **Recorded source discrepancies**: Four mathematical discrepancies in `arXiv:2508.09933v3`
  (`main.tex:297`, `main.tex:300,302`, `main.tex:422`, and `main.tex:423`) are documented in
  `## Formalization Notes`, together with compiling counterexamples and amended formulations.
- **Computational survey boundary**: The discussion remark (`main.tex:330`) mentioning a numerical
  scan over 500 rational values of `κ` for spin `j = 2` does not state an explicit theorem or
  parameter list and is outside the formalized scope, though the general method and Wigner-`D`
  algebraicity (`qktGeneralUnitary_isAlgebraic_of_rat_mul_pi`) apply for arbitrary spin.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2508_09933.lean](Papers/arxiv_2508_09933/) | Root import bundle for the paper |
| [Defs.lean](Papers/arxiv_2508_09933/Defs.lean) | Quasi-periodicity, subfield-entry matrices, splitting fields, `totientDivisorSet` |
| [Method.lean](Papers/arxiv_2508_09933/Method.lean) | Diagonalizability, Lemma 2.1, splitting-field containment, Theorem 2.2, Subsection 3.2 |
| [CandidateSets.lean](Papers/arxiv_2508_09933/CandidateSets.lean) | `n ≤ 2 * φ(n) ^ 2` bound, parameter-dependent upper bound, and `B = 384, 768` sets |
| [Appendix.lean](Papers/arxiv_2508_09933/Appendix.lean) | Field extensions, cyclotomic fields, Wigner small-`d` and `D`-matrices |
| [EntanglementCriterion.lean](Papers/arxiv_2508_09933/EntanglementCriterion.lean) | Dicke 3-qubit embedding, single-qubit entropy/purity obstruction, basis check |
| [SpinThreeHalf.lean](Papers/arxiv_2508_09933/SpinThreeHalf.lean) | Spin-`3/2` QKT operators, charpolys, parameter field `K`, `[K : ℚ]` degrees |
| [SpinThreeHalfDynamics.lean](Papers/arxiv_2508_09933/SpinThreeHalfDynamics.lean) | General QKT algebraicity, `n = 12` period (`3π/2`), and non-periodicity (`3π/4`) |
| [IrrationalDynamics.lean](Papers/arxiv_2508_09933/IrrationalDynamics.lean) | Irrational-multiple dichotomy and minimal period `n = 8` counterexample |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
```

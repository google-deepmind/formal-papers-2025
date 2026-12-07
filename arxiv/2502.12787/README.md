# Brualdi–Goldwasser–Michael Problem for Maximum Permanents of `(0,1)`-Matrices (`arXiv:2502.12787`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This Lean 4 formalization of Tingzeng Wu, Xiangshuai Dong, and Huazhong Lü's preprint
`arXiv:2502.12787` proves all sound main results — Lemma 2.1, Theorem 1.8, the Brégman–Minc bound
and equality characterization (Conjecture 1.2), Ryser's conjecture (Conjecture 1.1), and Case
`(I)(i)` of Theorem 1.9 — and provides a formal counterexample to the not valid as stated compiled
claims in Theorem 1.9, Table 1, and Claim 1 (see [Formalization Notes](#formalization-notes)), all under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalized Results

| Source Item (`main.tex`) | Lean Declaration | Status |
|:--- |:--- |:--- |
| Conjecture 1.1 (L83–86) | `Papers.arxiv_2502_12787.ryser_conjecture` | Proved |
| Conjecture 1.2 (L89–96) | `Papers.arxiv_2502_12787.bregman_minc_theorem`, `bregman_minc_eq_iff`, `bregman_minc_eq_directSum_iff` | Proved |
| Theorem 1.8 (L163–169) | `Papers.arxiv_2502_12787.theorem1_8`, `theorem1_8_nonvacuity` | Proved (generalized to all `n : ℕ`) |
| Theorem 1.9 Case `(I)(i)` (L175–181) | `Papers.arxiv_2502_12787.theorem1_9_I_i` | Proved |
| Theorem 1.9 opening, Case `(I)(ii)`, Case `(III)(i)` (L172–272) | `Papers.arxiv_2502_12787.refute_theorem1_9_formula`, `refute_theorem1_9_I_ii`, `refute_theorem1_9_III_i` | Refuted (`## Formalization Notes`) |
| Theorem 1.9 Cases `(II)(i)`, `(II)(ii)`, `(III)(ii)` (L220–248, L260–270) | *(omitted; depend on refuted Table 1, Claim 1, and mutual induction)* | Omitted (dependent on refuted results) |
| Lemma 2.1 (L286–289) | `Papers.arxiv_2502_12787.lemma2_1`, `lemma2_1_rpow` | Proved |
| Table 1 (L386–404) | `Papers.arxiv_2502_12787.refute_table1_row_18`, `refute_table1_row_24` | Refuted (`## Formalization Notes`) |
| Claim 1 (L599–611) | `Papers.arxiv_2502_12787.refute_claim1_i`–`refute_claim1_v`, `refute_claim1_all_k2` | Refuted (`## Formalization Notes`) |

## Module Overview

- `Papers/arxiv_2502_12787.lean`: root umbrella module re-exporting all submodules.
- `Papers/arxiv_2502_12787/Defs.lean`: `(0, 1)`-matrices, `classU n τ`, `maxPerm n τ`,
  combinatorial equivalence `CombEquiv`, block-diagonal all-ones matrices `K_{n, σ}`, and row
  Laplace expansion of `Matrix.permanent`.
- `Papers/arxiv_2502_12787/Theorem1.lean`: Lemma 2.1, Brégman–Minc inequality and equality
  characterization, Theorem 1.8 (with non-vacuity witness), Ryser's conjecture, and Theorem 1.9
  Case `(I)(i)`.
- `Papers/arxiv_2502_12787/UpperBound8x8.lean`: proof of `maxPerm 8 40 ≤ 106` via Brégman's bound
  and exhaustive degree-sequence reduction.
- `Papers/arxiv_2502_12787/Refutations.lean`: formal disproofs of Theorem 1.9 (opening formula,
  Case `(III)(i)`, Case `(I)(ii)`), Table 1 (rows $\sigma = 18, 24$), and Claim 1 parts `(i)–(v)`,
  together with standing-hypothesis non-vacuity witnesses.
- `PaperLib/Combinatorics/MatchingEnumeration/BregmanEquality.lean`: paper-independent library
  module proving strict discrete log-concavity of `Real.bregmanWeight`, balanced-degree optimality,
  equality characterization in the Brégman–Minc theorem, and block-structure uniqueness for
  rectangular `(0, 1)`-matrices.

## Scope

All theorems and disproofs in `Papers.arxiv_2502_12787` and
`PaperLib.Combinatorics.MatchingEnumeration.BregmanEquality` are proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external
megatheorems, and zero unproved conjecture hypotheses. Uncompiled text appearing after
`\end{document}` in `main.tex` (lines 937–2255) is excluded from
scope.

## Formalization Notes

Source checked: `main.tex` (`arXiv:2502.12787`, compiled lines
1–936 up to `\end{document}`). All disproofs and non-vacuity witnesses below are proved with zero
`sorry`s under standard Lean axioms in `Papers/arxiv_2502_12787/Refutations.lean` (using the
upper bound from `Papers/arxiv_2502_12787/UpperBound8x8.lean`).

### 1. Theorem 1.9 (`main.tex:172-272`) — Opening Formula, Case `(III)(i)`, and Table 1 (`main.tex:386-404`)

- **Compiled claims**:
  - Opening formula (`main.tex:172-173`): for all integers $n \ge 8$ and
    $n^2 - 3n \le \tau \le n^2 - 2n - 1$ (so $2n + 1 \le \sigma \le 3n$ where $\sigma = n^2 - \tau$),
    $\mu(n, \tau) = k \cdot 6^{\lfloor (\sigma - 2n)/3 \rfloor} \cdot 2^{\lfloor (3n - \sigma)/2 \rfloor}$
    for some $k \in \{1, \tfrac{3}{2}, 2, 3, 4\}$.
  - Case `(III)(i)` (`main.tex:250-256`): when $\sigma - 2n \equiv 2 \pmod 3$ and $3n - \sigma$ is
    even, $\mu(n, \tau) = \mathrm{per}(M_{n, \sigma}) = 3 \cdot 6^{\lfloor (\sigma - 2n)/3 \rfloor} \cdot 2^{\lfloor (3n - \sigma)/2 \rfloor}$,
    with extremal matrix $M_{n, \sigma} = (J_3 \oplus I_1) \oplus J_3 \oplus \cdots \oplus J_3 \oplus J_2 \oplus \cdots \oplus J_2$.
  - Table 1, row $\sigma = 24, \tau = 40$ (`main.tex:400`): claims $\mu(8, 40) = 108$ attained by $M_{8, 24}$.
  - Table 1, row $\sigma = 18, \tau = 46$ (`main.tex:394`): claims $\mu(8, 46) = 18$ attained by $M_{8, 18}$.
- **Note**:
  - At $(n, \tau, \sigma) = (8, 40, 24)$ — which satisfies all standing hypotheses of Theorem 1.9
    and lies in Case `(III)(i)` ($\sigma - 2n = 8 \equiv 2 \pmod 3$, $3n - \sigma = 0$ even) — the
    matrix $J_4 \oplus J_2 \oplus J_2 \in \mathscr{U}(8, 40)$ has permanent $4! \cdot 2! \cdot 2! = 96$,
    while every matrix in $\mathscr{U}(8, 40)$ has permanent at most $106$ (proved by Brégman's bound
    and row/column degree analysis in `Papers/arxiv_2502_12787/UpperBound8x8.lean`). Thus
    $96 \le \mu(8, 40) \le 106$.
  - Because $6^{\lfloor 8/3 \rfloor} \cdot 2^{\lfloor 0/2 \rfloor} = 36$, the five candidate values
    $k \cdot 36$ for $k \in \{1, \tfrac{3}{2}, 2, 3, 4\}$ are $\{36, 54, 72, 108, 144\}$, none of
    which lies in $[96, 106]$. In particular, both Case `(III)(i)` ($\mu(8, 40) = 108$) and the
    opening formula of Theorem 1.9 fail at $(8, 40, 24)$. Moreover, any matrix of the form
    $(J_3 \oplus I_1) \oplus J_3^{\oplus a} \oplus J_2^{\oplus b}$ of order $n = 4 + 3a + 2b$ has
    $10 + 9a + 4b \le 3n - 2$ ones, so no such matrix lies in $\mathscr{U}(n, n^2 - 3n)$ (and in
    particular $M_{8, 24} \notin \mathscr{U}(8, 40)$).
  - At $(n, \tau, \sigma) = (8, 46, 18)$, the matrix $J_3 \oplus I_1 \oplus J_2 \oplus J_2 \in \mathscr{U}(8, 46)$
    has permanent $6 \cdot 1 \cdot 2 \cdot 2 = 24$, giving a counterexample to Table 1 row $\sigma = 18$ ($\mu(8, 46) = 18$).
- **Formal Lean witnesses (standard Lean axioms)**:
  - Standing-hypothesis non-vacuity: `Papers.arxiv_2502_12787.theorem1_9_standing_nonvacuity`
  - Enclosure $96 \le \mu(8, 40) \le 106$: `Papers.arxiv_2502_12787.maxPerm_8_40_bounds`,
    `Papers.arxiv_2502_12787.maxPerm_8_40_le`
  - Opening formula disproof: `Papers.arxiv_2502_12787.refute_theorem1_9_formula`
  - Case `(III)(i)` disproof: `Papers.arxiv_2502_12787.refute_theorem1_9_III_i`,
    `Papers.arxiv_2502_12787.matrixM_not_mem_classU_three_mul`
  - Table 1 disproofs: `Papers.arxiv_2502_12787.refute_table1_row_24`,
    `Papers.arxiv_2502_12787.refute_table1_row_18`

### 2. Theorem 1.9 Case `(I)(ii)` (`main.tex:182-218`) — Incomplete Extremal Classification

- **Compiled claim**: Under the standing hypotheses of Theorem 1.9 with $\sigma - 2n \equiv 0 \pmod 3$
  and $3n - \sigma$ odd, $\mu(n, \tau) = 6^{\lfloor (\sigma - 2n)/3 \rfloor} \cdot 2^{\lfloor (3n - \sigma)/2 \rfloor}$
  and every matrix $A \in \mathscr{U}(n, \tau)$ attaining $\mathrm{per}(A) = \mu(n, \tau)$ is
  combinatorially equivalent to one of the six matrices $U_{n, \sigma}, V_{n, \sigma}, W_{n, \sigma}, X_{n, \sigma}, Y_{n, \sigma}, F^*_{n, \sigma}$.
- **Note**: At $(n, \tau, \sigma) = (9, 57, 24)$ ($\sigma - 2n = 6 \equiv 0 \pmod 3$,
  $3n - \sigma = 3$ odd), the claimed maximum permanent is $6^2 \cdot 2^1 = 72$. The matrix
  $(J_4 - I_4) \oplus (J_3 - E_{11}) \oplus J_2 \in \mathscr{U}(9, 57)$ attains permanent
  $9 \cdot 4 \cdot 2 = 72$ and contains no $3 \times 3$ all-ones submatrix. By contrast, every
  matrix in $\mathscr{U}(9, 57)$ matching any of the six families $U, V, W, X, Y, F^*$ contains at
  least one $J_3$ block (and therefore a $3 \times 3$ all-ones submatrix; in addition, no member of
  family $V$ lies in $\mathscr{U}(9, 57)$). Since having a $3 \times 3$ all-ones submatrix is
  invariant under combinatorial equivalence, the claimed classification omits this extremal matrix.
- **Formal Lean witnesses (standard Lean axioms)**:
  - Standing-hypothesis non-vacuity: `Papers.arxiv_2502_12787.theorem1_9_I_ii_nonvacuity`
  - Case `(I)(ii)` disproof: `Papers.arxiv_2502_12787.refute_theorem1_9_I_ii`

### 3. Claim 1 (`main.tex:599-611`) — Failure of Monotonicity in $s$

- **Compiled claim**: In all five residue/parity regimes `(i)–(v)` for $\sigma - 2(m + 1) \pmod 3$
  and the parity of $3(m + 1) - \sigma$, if $s$ is enlarged, then
  $k_2 \cdot 6^{\lfloor (\sigma - 2(m + 1) - s)/3 \rfloor} \cdot 2^{\lfloor (3(m + 1) - \sigma + s - 1)/2 \rfloor}$
  is lessened.
- **Note**: The proof (`main.tex:614-623`) bounds the expression above by a decreasing
  exponential envelope $C \cdot (\sqrt{2}/\sqrt[3]{6})^s$, which does not imply monotonicity of the
  step function itself. In every one of the five regimes `(i)–(v)` — retaining all standing
  induction hypotheses ($m > 8$, $2(m + 1) + 1 \le \sigma < 3m + 2$, $k_2 \in \{1, \tfrac{3}{2}, 2, 3, 4\}$,
  $1 \le s < s' \le m$, and $2m + 1 \le \sigma - s' - 2 \le \sigma - s - 2 \le 3m$) — there exist
  instances where incrementing $s$ to $s + 1$ keeps $\lfloor (\sigma - 2(m + 1) - s)/3 \rfloor$
  unchanged while increasing $\lfloor (3(m + 1) - \sigma + s - 1)/2 \rfloor$ by $1$, strictly
  doubling the value:
  - `(i)`: $m = 10, \sigma = 30, s = 1 \to 2$ ($72 k_2 \to 144 k_2$).
  - `(ii)`: $m = 11, \sigma = 32, s = 4 \to 5$ ($48 k_2 \to 96 k_2$).
  - `(iii)`: $m = 11, \sigma = 31, s = 3 \to 4$ ($48 k_2 \to 96 k_2$).
  - `(iv)`: $m = 10, \sigma = 29, s = 2 \to 3$ ($24 k_2 \to 48 k_2$).
  - `(v)`: $m = 10, \sigma = 28, s = 1 \to 2$ ($24 k_2 \to 48 k_2$).
- **Formal Lean witnesses (standard Lean axioms)**:
  - Standing-hypothesis non-vacuity: `Papers.arxiv_2502_12787.claim1_standing_nonvacuity`
  - Part-by-part disproofs: `Papers.arxiv_2502_12787.refute_claim1_i`,
    `Papers.arxiv_2502_12787.refute_claim1_ii`, `Papers.arxiv_2502_12787.refute_claim1_iii`,
    `Papers.arxiv_2502_12787.refute_claim1_iv`, `Papers.arxiv_2502_12787.refute_claim1_v`
  - Uniform refutation over all $k_2 \in \{1, \tfrac{3}{2}, 2, 3, 4\}$:
    `Papers.arxiv_2502_12787.refute_claim1_all_k2`

### Downstream Impact

Theorem 1.9 and Claim 1 cannot be repaired by a routine side
condition while preserving the stated formula and extremal classification. The remaining subcases
of Theorem 1.9 — Cases `(II)(i)` (`main.tex:220-227`), `(II)(ii)` (`main.tex:229-248`), and
`(III)(ii)` (`main.tex:260-270`) — are proved in Section 3 strictly via mutual induction with the
negated Cases `(I)(ii)` and `(III)(i)` using the base-case Table 1 (`main.tex:385-404`)
and the Case 1 / Case 2 / Case 3 induction proof via Claim 1 (`main.tex:408-883`), and are
therefore omitted rather than wrapped conditionally. No other compiled numbered downstream theorems
in `main.tex` depend on Theorem 1.9 or Claim 1 (Section 4, Discussion, contains prose commentary
only). The sound subcase Case `(I)(i)` of Theorem 1.9 is an immediate $k = 2$ specialization of
Theorem 1.8 and is proved unconditionally in `Papers.arxiv_2502_12787.theorem1_9_I_i`.

## Source & Attribution

- **Title**: *Brualdi-Goldwasser-Michael problem for maximum permanents of (0,1)-matrices*
- **Author(s)**: Tingzeng Wu, Xiangshuai Dong, Huazhong Lü
- **Copyright**: Copyright © 2025 Tingzeng Wu, Xiangshuai Dong, Huazhong Lü (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12787 (`arXiv:2502.12787v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

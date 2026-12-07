# `arxiv-2502.03345`: Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Mark L. Lewis and
Shannon M. Tefft, *Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$*
(`main.tex`), over `Mathlib` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below record verifiable statement, table, or diagram discrepancies
against the compiled LaTeX source `main.tex`
(`arXiv:2502.03345v1`), together with compiling Lean counterexamples satisfying
all remaining hypotheses of the paper and compiling amended statements.

---

### Note 1: Theorem 2 Part (3) — Exponent Action $D^{p-1}(\mathbf{u})$ on $K(\mathbb{Z}_{2^l p}^3)$

1. **Source location & claim**: Section 1, Theorem 2(3)
   (`main.tex`, line 88) and Section 3 (line 392).
   Line 88 states that for $m = 2^l p$ ($l \in \mathbb{Z}^+$,
   $p \equiv 5 \pmod 6$ prime) and $\mathbf{u} \in K(\mathbb{Z}_m^3)$,
   $D^{p-1}(\mathbf{u}) = \mathbf{u}$; line 392 writes
   $D^{p-1}(\mathbf{u}) = H(\mathbf{u})$ at the start of the proof.
2. **Mathematical counterexample**: The congruence computation on lines 393–405
   establishes $D^{l + p - 1}(0, 0, 1) = H^2(D^l(0, 0, 1))$, so on
   $K(\mathbb{Z}_m^3)$ we have $D^{p-1}(\mathbf{u}) = H^2(\mathbf{u})$
   rather than $\mathbf{u}$ or $H(\mathbf{u})$ (which still implies
   $\mathbb{Z}_m^3$ is $H$-closed since $\gcd(2, 3) = 1$). Specifically, for
   $l = 1$, $p = 5$, and $\mathbf{u} = (0, 1, 1) \in K(\mathbb{Z}_{10}^3)$,
   $D^4(0, 1, 1) = (1, 0, 1) = H^2(0, 1, 1)$, which equals neither $(0, 1, 1)$
   nor $H(0, 1, 1) = (1, 1, 0)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_03345/LengthThree.lean`):
   - `Papers.arxiv_2502_03345.counterexamplePart3Tuple`
   - `Papers.arxiv_2502_03345.mem_cycleSubgroup_counterexamplePart3Tuple`
   - `Papers.arxiv_2502_03345.map_iterate_four_counterexamplePart3Tuple_ne_self`
   - `Papers.arxiv_2502_03345.map_iterate_four_counterexamplePart3Tuple_ne_shift`
   - `Papers.arxiv_2502_03345.exists_counterexample_hclosedTheorem_part3`
4. **Compiling Lean amended theorems** (`Papers/arxiv_2502_03345/LengthThree.lean`):
   - `Papers.arxiv_2502_03345.map_iterate_pred_eq_shiftZPow_two_of_mem_cycleSubgroup_two_pow_mul_prime`
   - `Papers.arxiv_2502_03345.isHClosed_three_of_eq_two_pow_mul_prime`
   - `Papers.arxiv_2502_03345.hclosedTheorem`, `Papers.arxiv_2502_03345.hclosedTheorem_explicit`

---

### Note 2: Figure 2 — Vertex Labels `(12)` and `(24)` on $\mathbb{Z}_{10}^3$

1. **Source location & claim**: Section 2, Figure 2 (`main.tex`, lines 178 and 192).
   In the transition graph of the basic component of $\mathbb{Z}_{10}^3$, node
   `(12)` (line 178) is printed as `(3, 2, 3)` (repeating node `(11)`), with
   incoming edge `(11) -> (12)` and outgoing edge `(12) -> (1) = (0, 1, 1)`;
   off-cycle node `(24)` (line 192) is printed as `(0, 0, 1)` (repeating node
   `(13)`), with outgoing edge `(24) -> (12)`.
2. **Mathematical counterexample**: In $\mathbb{Z}_{10}^3$,
   $D(3, 2, 3) = (5, 5, 6)$ (neither $(3, 2, 3)$ nor $(0, 1, 1)$),
   $D(5, 5, 6) = (0, 1, 1)$, and $D(0, 0, 1) = (0, 1, 1) \ne (5, 5, 6)$
   whereas $D(8, 7, 8) = (5, 5, 6)$. Thus node `(12)` is $(5, 5, 6)$ and
   node `(24)` is $(8, 7, 8)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2502_03345/TransitionGraphs.lean`):
   - `Papers.arxiv_2502_03345.map_zmod10_323_ne_323`
   - `Papers.arxiv_2502_03345.map_zmod10_323_ne_011`
   - `Papers.arxiv_2502_03345.map_zmod10_001_ne_556`
4. **Compiling Lean repaired edges** (`Papers/arxiv_2502_03345/TransitionGraphs.lean`):
   - `Papers.arxiv_2502_03345.map_zmod10_323`, `Papers.arxiv_2502_03345.map_zmod10_556`,
     `Papers.arxiv_2502_03345.map_zmod10_878` (with all 24 edges of the basic component).

---

### Note 3: Figure 3 — Row $(n = 4, m = 21)$

1. **Source location & claim**: Section 4, Figure 3 (`main.tex`, line 431).
   Row $(n = 4, m = 21)$ appears in Figure 3 claiming $\mathbb{Z}_{21}^4$ is
   $H$-closed with $D^{12}(\mathbf{v}) = H^{-1}(\mathbf{v})$ for
   $\mathbf{v} \in K(\mathbb{Z}_{21}^4)$, conflicting with Figure 4 (line 551),
   which lists $(4, 21)$ as weakly $H$-closed with $D^{12}(\mathbf{v}) = H^2(\mathbf{v})$.
2. **Mathematical counterexample**: $\mathbb{Z}_{21}^4$ is not $H$-closed:
   $P_{21}(4) = 24$ and no iterate of $D$ on $D(0, 0, 0, 1)$ reaches
   $H(D(0, 0, 0, 1))$. Directly, $(0, 0, 1, 1) \in K(\mathbb{Z}_{21}^4)$
   satisfies $D^{12}(0, 0, 1, 1) = (1, 1, 0, 0) = H^2(0, 0, 1, 1) \ne
   (1, 0, 0, 1) = H^{-1}(0, 0, 1, 1)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2502_03345/TableHClosedOne.lean`):
   - `Papers.arxiv_2502_03345.not_isHClosed_21_4`
   - `Papers.arxiv_2502_03345.counterexampleTupleM21N4`
   - `Papers.arxiv_2502_03345.mem_cycleSubgroup_counterexampleTupleM21N4`
   - `Papers.arxiv_2502_03345.map_iterate_twelve_counterexampleTupleM21N4_ne_shiftZPow_neg_one`
   - `Papers.arxiv_2502_03345.exists_counterexample_hclosed_4_21`
   - `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_hclosed_4_21_literal`
4. **Compiling Lean amended theorem** (`Papers/arxiv_2502_03345/TableHClosedOne.lean` and `TableWeaklyHClosed.lean`):
   - `Papers.arxiv_2502_03345.weakly_hclosed_4_21` / `Papers.arxiv_2502_03345.weakly_hclosed_row_4_21`

---

### Note 4: Figure 3 — Row $(n = 5, m = 13)$ Shift Sign

1. **Source location & claim**: Section 4, Figure 3 (`main.tex`, line 441).
   The row lists $D^{84}(\mathbf{v}) = H^{-2}(\mathbf{v})$ for
   $\mathbf{v} \in K(\mathbb{Z}_{13}^5)$.
2. **Mathematical counterexample**: Since $n = 5$ and $m = 13$ are odd,
   $\mathbf{u}_0 = (0, 0, 0, 0, 1) \in K(\mathbb{Z}_{13}^5)$, and
   $D^{84}(\mathbf{u}_0) = H^2(\mathbf{u}_0) = H^{-3}(\mathbf{u}_0) \ne
   H^{-2}(\mathbf{u}_0)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_03345/TableHClosedOne.lean`):
   - `Papers.arxiv_2502_03345.mem_cycleSubgroup_basicTuple_13_5`
   - `Papers.arxiv_2502_03345.map_iterate_84_basicTuple_13_5_ne_shiftZPow_neg_two`
   - `Papers.arxiv_2502_03345.exists_counterexample_hclosed_5_13`
   - `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_hclosed_5_13_literal`
4. **Compiling Lean amended theorem** (`Papers/arxiv_2502_03345/TableHClosedOne.lean`):
   - `Papers.arxiv_2502_03345.hclosed_5_13` ($\beta = 2$) and
     `Papers.arxiv_2502_03345.hclosed_5_13_neg_three` ($\beta = -3$)

---

### Note 5: Figure 3 — Row $(n = 9, m = 53)$ Exponent

1. **Source location & claim**: Section 4, Figure 3 (`main.tex`, line 488).
   The row prints $D^{53}(\mathbf{v}) = H^{-1}(\mathbf{v})$ for
   $\mathbf{v} \in K(\mathbb{Z}_{53}^9)$.
2. **Mathematical counterexample**: For $\mathbf{u}_0 = (0, \dots, 0, 1) \in
   K(\mathbb{Z}_{53}^9)$, $D^{53}(\mathbf{u}_0) \ne H^{-1}(\mathbf{u}_0)$;
   the true minimal shift exponent is $52 = 53 - 1$, where
   $D^{52}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{53}^9)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2502_03345/TableHClosedTwo.lean`):
   - `Papers.arxiv_2502_03345.mem_cycleSubgroup_basicTuple_9_53`
   - `Papers.arxiv_2502_03345.map_iterate_53_basicTuple_9_53_ne`
   - `Papers.arxiv_2502_03345.exists_counterexample_hclosed_9_53`
   - `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_hclosed_9_53`
4. **Compiling Lean amended theorem** (`Papers/arxiv_2502_03345/TableHClosedTwo.lean`):
   - `Papers.arxiv_2502_03345.hclosed_9_53`

---

### Note 6: Figure 5 — Rows $(6, 3)$, $(6, 9)$, $(10, 5)$, and $(12, 2)$

1. **Source location & claim**: Section 4, Figure 5 (`main.tex`, lines 620, 623, 669, and 693).
   Figure 5 classifies $(6, 3)$, $(6, 9)$, $(10, 5)$, and $(12, 2)$ as neither
   $H$-closed nor weakly $H$-closed.
2. **Mathematical counterexamples**: Each of these four spaces is weakly
   $H$-closed (and not $H$-closed):
   - $\mathbb{Z}_3^6$: for every $\mathbf{v} \in K(\mathbb{Z}_3^6)$,
     $D^6(\mathbf{v}) = H^3(\mathbf{v})$ (period $6$ on the basic cycle), so
     $S(\mathbf{u}) = S(H^3(\mathbf{u}))$ for all $\mathbf{u} \in \mathbb{Z}_3^6$.
   - $\mathbb{Z}_9^6$: for every $\mathbf{v} \in K(\mathbb{Z}_9^6)$,
     $D^{18}(\mathbf{v}) = H^3(\mathbf{v})$ (period $18$ on the basic cycle), so
     $S(\mathbf{u}) = S(H^3(\mathbf{u}))$ for all $\mathbf{u} \in \mathbb{Z}_9^6$.
   - $\mathbb{Z}_5^{10}$: for every $\mathbf{v} \in K(\mathbb{Z}_5^{10})$,
     $D^{20}(\mathbf{v}) = H^5(\mathbf{v})$ (period $20$ on the basic cycle), so
     $S(\mathbf{u}) = S(H^5(\mathbf{u}))$ for all $\mathbf{u} \in \mathbb{Z}_5^{10}$.
   - $\mathbb{Z}_2^{12}$: for every $\mathbf{v} \in K(\mathbb{Z}_2^{12})$,
     $D^4(\mathbf{v}) = H^{-4}(\mathbf{v})$ (minimal weak shift exponent
     $\alpha = 4$, period $12$ on the basic cycle), so
     $S(\mathbf{u}) = S(H^{-4}(\mathbf{u}))$ for all $\mathbf{u} \in \mathbb{Z}_2^{12}$.
3. **Compiling Lean counterexamples & repairs**
   (`Papers/arxiv_2502_03345/TableNotWeaklyHClosed.lean`):
   - `Papers.arxiv_2502_03345.figure5_discrepant_rows_counterexamples`
   - `Papers.arxiv_2502_03345.isWeaklyHClosed_not_isHClosed_3_6`
   - `Papers.arxiv_2502_03345.isWeaklyHClosed_not_isHClosed_9_6`
   - `Papers.arxiv_2502_03345.isWeaklyHClosed_not_isHClosed_5_10`
   - `Papers.arxiv_2502_03345.isWeaklyHClosed_not_isHClosed_2_12`

---

### Note 7: Section 4 Speculative Formula (`main.tex`, lines 744–746) — Sign $(-1)^{l_2}$ at $(n, l_2, p, l) = (4, 2, 3, 1)$

1. **Source location & claim**: Section 4 (`main.tex`,
   lines 744–746).
   In the speculative discussion for $n = 2^k$, $m = 2^{l_2} p^l$ with prime
   $p \equiv -1 \pmod n$ and $l_2 \ge 0$, the paper writes the candidate
   formula $D^{p - 1}(\mathbf{v}) = H^{(-1)^{l_2}}(\mathbf{v})$ for
   $\mathbf{v} \in K(\mathbb{Z}_m^n)$.
2. **Mathematical counterexample**: For $n = 4 = 2^2$, $l_2 = 2$, $p = 3 \equiv -1 \pmod 4$,
   and $l = 1$ ($m = 12$), $(-1)^{l_2} = +1$, whereas Figure 3 (line 428) gives
   $D^2(\mathbf{v}) = H^{-1}(\mathbf{v})$. Directly on
   $\mathbf{v} = D^6(0, 0, 0, 1) \in K(\mathbb{Z}_{12}^4)$,
   $D^2(\mathbf{v}) = H^{-1}(\mathbf{v}) \ne H(\mathbf{v})$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2502_03345/EvenLength.lean`):
   - `Papers.arxiv_2502_03345.line744_sign_counterexample_4_12`
   - `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_line744_4_12`
   (alongside the $H$-closedness certification `Papers.arxiv_2502_03345.hclosed_4_12` in
   `TableHClosedOne.lean`).

---

### Minor Typographical & Formulation Notes (No Contradiction of Proved Statements)

- **Line 67**: Missing space before `and` (`\and`) in Definition 1.
- **Line 231 ($\mathbb{Z}_3^{12}$ biconditional)**: For $\mathbf{u} = \mathbf{0}$,
  $S(\mathbf{u}) = S(H^\beta(\mathbf{u}))$ holds for all $\beta$; the exact
  characterization $\beta \equiv 0 \pmod 3$ holds universally across
  $\mathbf{u} \in \mathbb{Z}_3^{12}$ (`forall_transitionComp_shiftZPow_zmod3_12_iff`)
  and on the basic tuple (`transitionComp_shiftZPow_basicTuple_zmod3_12_iff`).
- **Line 239**: Variable slip writing $H^\beta(D^\gamma(\mathbf{u}))$ for
  $H^\beta(D^\gamma(\mathbf{v}))$; `map_iterate_add_eq_shiftZPow_of_cycle` proves
  the identity with $\mathbf{v}$.
- **Line 259 & line 275**: Missing closing parenthesis on $D^{L+\alpha}(0,\dots,0,1)$
  and $x_n + 2x_1 + x_2$; **line 319**: lower index $\sum_{i=1}^t$ at the end of
  Lemma 5's proof where $\sum_{i=0}^t$ is proved (`coeff_eq_sum_choose_coeff`);
  **line 323**: $\sum_{i=1}^s a_{r,s} = 2^r$ where the intended sum is over
  $1 \le s \le n$ (`sum_coeff`).
- **Lines 85 & 379**: Proof-text slips writing "every $\mathbb{Z}_m^3$" in line 85
  and $D^{m-1}(\mathbf{u}) = H(\mathbf{u})$ in line 379 before proving the stated
  $H^2(\mathbf{u})$ identity on lines 387–389.
- **Line 507**: Uppercase $\mathbf{V}$ in $H^{-1}(\mathbf{V})$ for $(11, 43)$.
- **Line 735**: Exponent typo $H^{L+\beta}(0, \dots, 0, 1)$ for $H^\beta(D^L(0, \dots, 0, 1))$.

## Source & Attribution

- **Title**: *Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$*
- **Author(s)**: Mark L. Lewis and Shannon M. Tefft
- **Source**: [https://arxiv.org/abs/2502.03345](https://arxiv.org/abs/2502.03345) (`arXiv:2502.03345v1`, 2025-02-05)
- **Copyright**: Copyright © 2025 Mark L. Lewis and Shannon M. Tefft (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2502_03345.lean` and `Papers/arxiv_2502_03345/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, theorems, transition graphs, and computational tables were translated into Lean 4 declarations with machine-checked proofs (and formalization discrepancies documented in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Umbrella Target

- `Papers.arxiv_2502_03345` (`Papers/arxiv_2502_03345.lean`)

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries,
worked examples, transition graphs, and experimental table classifications in the
compiled source `main.tex` (`arXiv:2502.03345v1`):

- **Sections 1–2**: cyclic shift $H$ and $H^\beta$, Ducci map $D = I + H$,
  Ducci cycles, length $\mathrm{Len}(\mathbf{u})$, period $\mathrm{Per}(\mathbf{u})$,
  basic sequence $L_m(n), P_m(n)$, Breuer's bounds, cycle subgroup
  $K(\mathbb{Z}_m^n)$, connected components $S(\mathbf{u})$, $H$-closed and
  weakly $H$-closed sequences/spaces, Figures 1–2 ($\mathbb{Z}_6^3$ and
  $\mathbb{Z}_{10}^3$), power-of-two vanishing, $\mathbb{Z}_3^{12}$, Lemma 4,
  Ducci coefficients $a_{r,s}$, and Lemma 5.
- **Section 3**: $n = 3$ specialization (`coeffA`, `coeffB`, `coeffC`),
  row sum (Corollary 6), modulo-$6$ relations, $L_{2^l}(3) =
  L_{2^l p}(3) = l$, and Theorem 2 (with Part (3) counterexample and amended
  identity).
- **Section 4**: all 92 entries of Figure 3 (90 valid +
  2 repaired rows $(4, 21)$ and $(5, 13)$ and 1 amended exponent $(9, 53)$), all
  36 entries of Figure 4, all 69 entries of
  Figure 5 (65 valid + 4 repaired rows $(6, 3)$,
  $(6, 9)$, $(10, 5)$, $(12, 2)$), minimal-exponent divisibility, `[Paper4]`
  Theorem 2 ($L_m(n) = 1$), Theorem 3, and
  conditional implications for the Section 4 speculative hypotheses.

## Module Breakdown

| Module (`Papers.arxiv_2502_03345.*`) | Source Coverage (`main.tex`) | Key Formalized Results |
|---|---|---|
| `Defs` | Sections 1–2 (Definitions of $H, H^\beta, D$) | `shift`, `shiftPerm`, `shiftZPow`, `map`, `seq`, `map_shift`, `map_shiftZPow` |
| `Cycles` | Sections 1–2 (Def 1, Breuer Lemma 1, Defs) | `cycle`, `len`, `per`, `basicTuple`, `maxLen`, `maxPer`, `cycleSubgroup`, `transitionComp`, `IsHClosed`, `IsWeaklyHClosed` |
| `Coefficients` | Sections 2–3 (`[Paper1]` Thm 5, `[Dular]`, Lemma 5, Corollary 6) | `coeff`, `map_iterate_apply_choose`, `coeff_eq_sum_choose_coeff`, `sum_coeff`, `coeffA`/`coeffB`/`coeffC`, `coeffThree_rel_mod_six` |
| `TransitionGraphs` | Section 2 (Figs 1–2, power-of-2, $\mathbb{Z}_3^{12}$, Lemma 4) | `intMap`/`natMap`, `isHClosed_pow_two`, `castTuple` divisor projection, $\mathbb{Z}_6^3$, $\mathbb{Z}_{10}^3$, $\mathbb{Z}_3^{12}$, `isHClosed_iff_isHClosedSeq_basicTuple` |
| `LengthThree` | Sections 1 & 3 (Theorem 2) | `maxLen_two_pow_three`, `maxLen_two_pow_mul_prime_three`, `hclosedTheorem`, `hclosedTheorem_explicit`, Part (3) counterexample & repair |
| `EvenLength` | Sections 1 & 4 (Theorem 3, `[Paper4]` Thm 2, lines 740–797) | `altSum`, `maxLen_eq_one_of_even_of_coprime`, `hclosed_even`, `EvenPrimePowHClosedConj`, `FourTwoPrimeWeakConj`, line 744 sign note |
| `CirculantCert` | Section 4 (computational methodology & minimal exponents) | `fastCoeffMod`, `isPrimeBool`, `MinimalHClosedExp`, `MinimalWeakHClosedExp`, `certify_hclosed_row`, `certify_weakly_hclosed_row_base`, `certify_not_weakly_hclosed`, `certify_not_isHClosed` |
| `TableHClosedOne` | Section 4 (Figure 3, $4 \le n \le 8$) | All 45 valid rows (`hclosed_4_3`..`hclosed_8_3937`), plus counterexamples & repairs for $(4, 21)$ and $(5, 13)$ |
| `TableHClosedTwo` | Section 4 (Figure 3, $n \ge 9$) | All 45 valid rows (`hclosed_9_2`..`hclosed_32_1922`), plus counterexample & repair for $(9, 53)$ |
| `TableWeaklyHClosed` | Section 4 (Figure 4) | All 36 weakly $H$-closed rows (`weakly_hclosed_row_4_21`..`weakly_hclosed_row_32_751967`) |
| `TableNotWeaklyHClosed` | Section 4 (Figure 5) | All 65 valid rows (`not_isWeaklyHClosed_and_not_isHClosed_*_*`), plus weak-$H$-closed repairs for $(6, 3)$, $(6, 9)$, $(10, 5)$, $(12, 2)$ |

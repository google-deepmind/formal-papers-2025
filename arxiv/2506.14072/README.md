# A Generalization of Deterministic Finite Automata Related to Discharging (`arXiv:2506.14072v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Campbell, *"A generalization of Deterministic Finite Automata
related to discharging"* (`arXiv:2506.14072v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero unproved hypotheses.

## Formalization Notes

All numbered definitions, examples, equations, and theorems of John M. Campbell,
*"A generalization of Deterministic Finite Automata related to discharging"* (`arXiv:2506.14072v1`,
compiled source `DischargingDFAv193.tex`), hold as stated and are formalized under standard Lean
axioms. Two unnumbered prose remarks in Section 3 involve small mathematical discrepancies that are
recorded here alongside their formalized statements and counterexamples:

1. **Asymptotic branch behavior of `e(4n + 3)` (`DischargingDFAv193.tex`, Example 6
   `\label{exeseq}`, lines 935–938, `arXiv:2506.14072v1`)**:
   After establishing `\eqref{e4nplus1}` ($e(4n + 1) \in \{e(2n),\, 2 e(2n + 1) + 1\}$ for
   $n \in \mathbb{N}_0$) and `\eqref{e4np3}` ($e(4n + 3) \in \{e(2n),\, e(2n + 1)\}$ for
   $n \in \mathbb{N}$), lines 935–938 state that neither $e(4n + 1) = e(n)$ nor
   $e(4n + 1) = 2 e(2n + 1) + 1$ holds for all sufficiently large $n$, *"and similarly with respect
   to `\eqref{e4np3}`"*. For `\eqref{e4np3}`, the first equality $e(4n + 3) = e(2n)$ indeed fails
   for infinitely many $n$ (e.g., $n = 2^k$ with $k \ge 1$), formalized as
   `Papers.arxiv_2506_14072.not_eventually_eSeq_four_mul_add_three_eq_two_mul`. However, the
   second equality $e(4n + 3) = e(2n + 1)$ holds identically for every $n \ge 1$: for any positive
   integer $n$ with MSB-first binary expansion $w$, the binary words $w1$ of $2n + 1$ and $w11$ of
   $4n + 3$ already contain at least two `1`-digits and share the same count of `0`-digits between
   their first two `1`-digits. This exact identity (which in particular proves `\eqref{e4np3}` and
   provides a counterexample to $\neg \exists N,\, \forall n \ge N,\, e(4n + 3) = e(2n + 1)$) is
   formalized as `Papers.arxiv_2506_14072.eSeq_four_mul_add_three_eq_two_mul_add_one` in
   `Papers/arxiv_2506_14072/FredholmRueppelExample.lean`.

2. **Ring-structure remark for quasi-`k`-regular sequences (`DischargingDFAv193.tex`, Abstract lines
   46–48 and Section 3 prose lines 1022–1023, `arXiv:2506.14072v1`)**:
   Lines 1022–1023 remark without proof that *"the set of all quasi-$k$-regular sequences forms a
   ring structure generalizing that of the ring of $k$-regular sequences"* (Allouche and Shallit,
   *Theoret. Comput. Sci.* **98**(2), 1992, 163–197, where $k$-regular integer sequences form a
   ring both under pointwise multiplication and under Cauchy convolution). Under Definition 8
   (`\label{definitionquasi}`, lines 952–967), every integer sequence whose values lie in a finite
   set is quasi-$k$-regular with $E = 0$ and $m = 0$ by choosing constant affine options
   (`Papers.arxiv_2506_14072.isQuasiKRegular_of_range_subset_finset`). For every base $k \ge 2$,
   however, neither multiplication preserves quasi-$k$-regularity:
   - **Pointwise multiplication**: `Papers.arxiv_2506_14072.exists_isQuasiKRegular_mul_not_isQuasiKRegular`
     in `Papers/arxiv_2506_14072/QuasiRegular.lean` exhibits the $k$-regular sequence
     $s_1(n) = n$ and the $\{0, 1\}$-valued quasi-$k$-regular indicator
     $s_2(n) = \mathbf{1}_{\{\exists t \ge 1,\, n = k^{t^2}\}}$, whose pointwise product
     $(s_1 \cdot s_2)(n)$ vanishes on all $k^f n + b$ ($f \le E$, $b < k^f$) at
     $n = k^{t^2 - (E + 1)}$ ($t \ge E + 3$) while growing unboundedly as $k^{t^2}$ at
     $k^{E + 1} n$.
   - **Cauchy convolution**: `Papers.arxiv_2506_14072.exists_isQuasiKRegular_cauchyConv_not_isQuasiKRegular`
     in `Papers/arxiv_2506_14072/QuasiRegular.lean` exhibits the constant sequence $s_1(n) = 1$ and
     a $\{-1, 0, 1\}$-valued sequence $s_2$ (built from discrete differences of disjoint tents peak
     $t$ at $k^{t^2}$) whose Cauchy convolution `TauCeti.cauchyConv s₁ s₂` is not quasi-$k$-regular.
   Restricting to the singleton-option regime $m = 0$, $|\mathcal{I}_{e, r}| = 1$ of Theorem 2 recovers the class of $k$-regular integer sequences
   (`isPaperKRegular_of_isQuasiKRegularWith_singleton`, `isPaperKRegular_iff_isKRegular`), which is
   closed under the standard ring operations of Allouche and Shallit.

## Source & Attribution

- **Title**: *A generalization of Deterministic Finite Automata related to discharging*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2025 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14072 (`arXiv:2506.14072v1`); arXiv cs.FL (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2506_14072` and build on upstream `DFA`
(`Mathlib.Computability.DFA`), `TauCeti.DFAO` (`TauCeti.Computability.DFAO`), `TauCeti.thueMorse`
(`PaperLib.Computability.AutomaticSequence.ThueMorse`), and `TauCeti.IsKRegular`
(`PaperLib.Computability.RegularSequence.Basic`), verified under standard Lean axioms:

1. **Discharging DFAs, Discharging DFAOs, and Contemporary Charge Dynamics** (`Defs.lean`,
   `ChargeTransition.lean`):
   - Nonempty most-significant-bit-first binary expansion words `binaryExpansionWord` and the
     two-state Thue–Morse DFA (`thueMorseDFA`, `thueMorseSeq`, `thueMorseSeq_eq_digits_sum_mod_two`,
     `thueMorseSeq_eq_thueMorse`).
   - `DDFA` and `DDFAO` extending `DFA` and `TauCeti.DFAO` with nonnegative rational weights
     `nCurrent` and `nNotCurrent` satisfying the unit total-charge axiom (`total_charge`,
     `DDFA.ruleSet`).
   - Contemporary charge evolution `DDFA.contemporaryChargeStep`, `DDFA.chargeDistFrom`, and
     `DDFA.contemporaryCharge` ($c^{q, i}$), proving nonnegativity, total-charge conservation
     (`DDFA.sum_chargeDistFrom`), and `[0, 1]` bounds (`DDFA.contemporaryCharge_mem_Icc`), together
     with the charge-extended transition function `DDFA.chargeTransition` / `DDFA.chargeTransitionIcc`
     and formal (`σ →₀ ℚ`) and numerical (`ℚ`) reduced transition and output maps
     (`DDFA.reducedChargeTransition`, `DDFAO.reducedOutput`, `DDFA.reducedChargeTransitionRat`,
     `DDFAO.reducedOutputRat`).
2. **Reduction to Ordinary Automata and the OEIS `A131271` Sequence** (`MainTheorem.lean`):
   - Proof that any `DDFA` or `DDFAO` with $n^{\mathrm{current}}_{q, s} = 1$ and
     $n^{\mathrm{not\ current}}_{q, t} = 0$ ($t \neq s$) concentrates unit contemporary charge at
     the active state at every step (`DDFA.contemporaryCharge_eq_of_unitCurrent`) and satisfies
     $\overline{\delta^c}(q_0, w) = \delta(q_0, w)$ (`DDFAO.reducedChargeTransition_start_eq_eval`,
     `DDFAO.reducedChargeTransitionRat_start_eq_eval`).
   - Complete analysis of the uniform half-weight two-state Thue–Morse `DDFA` (`thueMorseDDFA`),
     its trace on `1010`, the rational final-charge sequence `aSeq` and dyadic recurrence
     `aSeq_rec`, the reduced-fraction numerator sequence `bSeq`, and the identity
     `(bSeq (2 ^ m + k - 1) + 1) / 2 = a131271Triangle m k` connecting `(b(n) + 1) / 2` to the OEIS
     `A131271` triangular array (`bSeq_add_one_div_two_eq_a131271Triangle`).
3. **Four-State Fredholm–Rueppel Discharging DFAO** (`FredholmRueppelExample.lean`):
   - Formalization of `fredholmRueppelDDFAO`, its step-by-step contemporary charges on `1010` and
     formal reduced evaluation `(7 / 8 : ℚ) • Finsupp.single 2 1`, closed-form formulas for the
     rational sequence `dSeq` and scaled integer sequence `eSeq` across `11s`, `10^ℓ`, and
     `10^ℓ 1 s`, and the dyadic relations `eSeq_two_mul`, `eSeq_four_mul_add_one`,
     `eSeq_four_mul_add_three`, and `eSeq_four_mul_add_three_eq_two_mul_add_one`.
4. **Quasi-`k`-Regular Integer Sequences** (`QuasiRegular.lean`):
   - Affine-combination integer $k$-regularity (`IsPaperKRegular`) and its equivalence with
     Allouche–Shallit $(ℤ, k)$-regularity (`isPaperKRegular_iff_isKRegular`), illustrated on the
     binary sum-of-digits function `binaryDigitSum`.
   - Quasi-$k$-regular integer sequences (`IsQuasiKRegularWith`, `IsQuasiKRegular`), proof that the
     prime-twisted recurrence `mathcalT` is quasi-$2$-regular (`isQuasiKRegular_two_mathcalT`) yet
     not $k$-regular for any $k \ge 2$ (`not_isPaperKRegular_mathcalT`), proof that `eSeq` is
     quasi-$4$-regular (`isQuasiKRegular_four_eSeq`), and proof that singleton option sets at
     $m = 0$ recover $k$-regularity (`isPaperKRegular_of_isQuasiKRegularWith_singleton`).
   - Counterexamples to closure of unrestricted quasi-$k$-regular sequences under pointwise
     multiplication and Cauchy convolution (`exists_isQuasiKRegular_mul_not_isQuasiKRegular`,
     `exists_isQuasiKRegular_cauchyConv_not_isQuasiKRegular`; see `## Formalization Notes`).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2506_14072.lean` | Root umbrella re-exporting all modules of the formalization |
| `Papers/arxiv_2506_14072/Defs.lean` | `binaryExpansionWord`, `thueMorseDFA`, `thueMorseSeq`, `DDFA`, `DDFAO`, `DDFA.ruleSet` |
| `Papers/arxiv_2506_14072/ChargeTransition.lean` | Contemporary charge $c^{q, i}$, conservation laws, $\delta^c$, formal and numerical $\overline{\delta^c}$ and $\overline{\tau}$ |
| `Papers/arxiv_2506_14072/MainTheorem.lean` | Unit-current reduction theorem, `thueMorseDDFA`, `aSeq`, `bSeq`, and OEIS `A131271` |
| `Papers/arxiv_2506_14072/FredholmRueppelExample.lean` | Four-state `fredholmRueppelDDFAO`, `dSeq`, `eSeq`, and dyadic relations |
| `Papers/arxiv_2506_14072/QuasiRegular.lean` | `IsPaperKRegular`, `IsQuasiKRegular`, `mathcalT`, `isQuasiKRegular_four_eSeq`, singleton reduction, and multiplication counterexamples |
| `## Formalization Notes` | Notes on two unnumbered Section 3 prose remarks with formalized counterexamples |

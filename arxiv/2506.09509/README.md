# Formalization of *Note on the negative base xor sequence $n\oplus_{-b}(-n)$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Note on the negative base xor sequence $n\oplus_{-b}(-n)$*
- **Author(s)**: H A Verrill
- **Copyright**: Copyright © 2025 H A Verrill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.09509 (`arXiv:2506.09509v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies all definitions, transducer constructions, intermediate lemmas, the
generalized identity, and the binary OEIS A178729 conjecture from `arXiv:2506.09509v1`
(`ms.tex`) without `sorry`, strictly under standard Lean axioms.

All general base-$b$ and base-$(-b)$ results are proved under the sharpened domain hypothesis
$2 \le b$ (for all $n \in \mathbb{N}$), since digits in $\{0, \dots, b - 1\}$ cannot represent
nonzero integers at $b = 1$; see [`## Formalization Notes`](#formalization-notes).

## Module Map

- [`Papers/arxiv_2506_09509.lean`](Papers/arxiv_2506_09509/): top-level export module.
- [`Digits.lean`](Papers/arxiv_2506_09509/Digits.lean): base-$b$ and base-$(-b)$ positional expansions (`baseDigit`,
  `paddedBaseDigits`, `negBaseDigits`, `negBaseDigit`, `paddedNegBaseDigits` built on
  `Int.negRadixDigits` and `Int.negRadixDigitsAux` from
  `PaperLib.NumberTheory.CanonicalNumberSystem.NegativeBase`), digitwise operators `baseSub`
  ($\ominus_b$), `negBaseXor` ($\oplus_{-b}$), and `digitClampOne` ($\overline{\overline{x}}$),
  representation-independence lemmas, `baseSub_two_eq_xor`, and base-$1$ impossibility checks.
- [`Transducer.lean`](Papers/arxiv_2506_09509/Transducer.lean): imports deterministic Mealy transducers
  (`Computability.MealyTransducer`) and sequential word transducers
  (`Computability.SequentialTransducer`), word transduction (`transduce`), `mapOutput`, parallel
  products (`prodMap`), serial cascade composition (`comp`), and state-quotient simulation lemmas
  from `PaperLib.Computability.Automata.MealyTransducer`, adding alphabet-restricted simulation
  lemmas (`transduce_eq_of_sim_on`).
- [`NegBaseTransducers.lean`](Papers/arxiv_2506_09509/NegBaseTransducers.lean): four-state base-$b$-to-$(-b)$ conversion
  transducers (`toNegBaseTransducer`, `negToNegBaseTransducer`), six-state synchronized product
  transducer (`negBaseXor6Transducer`), collapsed three-state transducer (`negBaseXor3Transducer`),
  and the $\{0, 1\}$-digit corollary (`baseDigit_negBaseXor_neg_eq_zero_or_one`).
- [`Main.lean`](Papers/arxiv_2506_09509/Main.lean): multiplication-by-$(b + 1)$ transducer (`mulSuccTransducer`),
  combined subtraction transducer (`mulSuccSubTransducer`), clamped three-state transducer
  (`mulSuccSub3Transducer`), main identity (`digitClampOne_baseSub_mul_succ_eq_negBaseXor`),
  OEIS A178729 binary identity (`xor_three_mul_eq_negBaseXor_two`), initial values/table checks,
  and base-$1$ guard-overlap witness.

## Source Correspondence

| Source item (`ms.tex`) | Lean declaration(s) |
| :--- | :--- |
| `\label{equ:originalconjecture}` (`n ⊕ (3n) = n ⊕_{-2} (-n)`) | `Papers.arxiv_2506_09509.xor_three_mul_eq_negBaseXor_two` |
| `\label{eqn:defoplus2}`, `\label{eqn:defoplus-2}` | `Papers.arxiv_2506_09509.baseSub_two_eq_xor`, `negBaseXor` |
| Table & first 10 terms (Section 1) | `oeis_A178729_first_ten`, `oeis_A178729_table_ten_to_fourteen`, `negBaseDigits_ten_example` |
| `\label{def:ominus}`, `\label{eqn:oplus-b}` | `baseSub`, `negBaseXor`, `digitClampOne`, `baseSub_eq_ofDigits_zipWith`, `negBaseXor_eq_ofDigits_zipWith`, `digitClampOne_eq_ofDigits_map` |
| `\label{eqn:defofmealy}` (Section 2) | `Computability.MealyTransducer`, `Computability.SequentialTransducer`, `Computability.MealyTransducer.transduce` |
| `\label{eqn:convnto-b}` | `toNegBaseTransducer`, `ofDigits_toNegBase_transduce` |
| `\label{eqn:conv-nto-b}` | `negToNegBaseTransducer`, `ofDigits_negToNegBase_transduce` |
| `\label{fig}` | `negBaseXor6Transducer`, `negBaseXor6Transducer_transduce_eq_prodMap` |
| `\label{lem:1}` | `negBaseXor3Transducer`, `ofDigits_negBaseXor3_transduce` |
| Corollary (`ms.tex:476-483`) | `baseDigit_negBaseXor_neg_eq_zero_or_one` |
| `\label{eqn:t1}`, `\label{eqn:t2}` | `mulSuccTransducer`, `mulSuccSubTransducer` |
| `\label{thm:main}`, `\label{equ:generalresultrestate}` | `digitClampOne_baseSub_mul_succ_eq_negBaseXor` |

## Formalization Notes

1. **Base domain `2 ≤ b` in `def:ominus`, `lem:1`, and `thm:main`**:
   - **Location**: `ms.tex:135-167`,
     `ms.tex:179`, `ms.tex:263`, `ms.tex:374-379`,
     and `ms.tex:486`.
   - **Source text**: States "For a positive integer $b$" (`1 ≤ b`) when defining $\ominus_b$ and
     $\oplus_{-b}$ via unique base-$b$ and base-$(-b)$ expansions with digits in
     $\{0, \dots, b - 1\}$, and states `\label{thm:main}` for all positive integers $b$ and $n$.
   - **Resolution**: At $b = 1$, the digit set $\{0, \dots, b - 1\} = \{0\}$ contains only $0$, so
     no positive integer admits a base-$1$ expansion and no nonzero integer admits a base-$(-1)$
     expansion with digits in $\{0, \dots, b - 1\}$. Moreover, in the three-state transducer
     diagram of `\label{lem:1}` (`ms.tex:374-379`), the transition guards `0 | 1` and `b - 1 | 1`
     out of state `10` coincide at $b = 1$. In Lean, all general base-$b$ and base-$(-b)$
     statements require `hb : 2 ≤ b`, and the $b = 1$ obstructions are proved under standard Lean
     axioms in `Papers.arxiv_2506_09509.not_exists_ofDigits_one_eq_of_pos`,
     `Papers.arxiv_2506_09509.not_exists_ofDigits_neg_one_eq_of_ne_zero`, and
     `Papers.arxiv_2506_09509.lem1_guards_overlap_at_one`. Conversely, the main identity holds
     for all $n \in \mathbb{N}$ (including $n = 0$), matching Section 3 and
     `\label{equ:originalconjecture}`, so `digitClampOne_baseSub_mul_succ_eq_negBaseXor` is stated
     for all `n : ℕ`.
2. **Minor typographical notes in `ms.tex`**:
   - `ms.tex:168`: writes $b_i \in \{0, \dots, b - 1\}$ in place of $a_i \in \{0, \dots, b - 1\}$
     for the digits of $\alpha = \sum_{i \ge 0} a_i b^i$.
   - `ms.tex:228`: writes $q_i = \sigma(q_{i-1}, a_i)$ instead of $q_i = \delta(q_{i-1}, a_{i-1})$
     in the indexing of Mealy-machine runs.
   - `ms.tex:522-525`: writes $c_{n_1}$ for the carry state $c$ in $\lambda_b$ and $\delta_b$ during
     the derivation of `eqn:t1`.
   - `ms.tex:578`: writes $\lfloor (a+c)/b \rfloor + a < 1 + a < 1 + b \le b$ where the sharp carry
     bound for $a < b$ and $c \le b$ is $\lfloor (a+c)/b \rfloor + a \le 1 + a \le b$ (proved in
     `Papers.arxiv_2506_09509.mulSucc_step_le`).

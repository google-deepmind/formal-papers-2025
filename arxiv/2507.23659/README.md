# Nyldon Factorization of Thue-Morse Words and Fibonacci Words (`arXiv:2507.23659`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaisei Kishi, Kazuki Kai, Yuto Nakashima, Shunsuke Inenaga, and Hideo
Bannai, *"Nyldon Factorization of Thue-Morse Words and Fibonacci Words"* (`arXiv:2507.23659`).
All definitions, lemmas, observations, and theorems in the paper—including the recalled
characterizations of Nyldon words and uniqueness of Nyldon factorizations from Charlier,
Philbert, and Stipulanti (2019)—are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Nyldon Factorization of Thue-Morse Words and Fibonacci Words*
- **Author(s)**: Kaisei Kishi, Kazuki Kai, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai
- **Copyright**: Copyright © 2025 Kaisei Kishi, Kazuki Kai, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23659 (`arXiv:2507.23659v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Carriers

All paper declarations live in `namespace Papers.arxiv_2507_23659` and reuse canonical
upstream carriers:

- Finite words are represented as `List α` equipped with Mathlib's lexicographic
  `LinearOrder (List α)` (`Mathlib.Data.List.Lex`) and prefix-order lemmas from
  `CslibFrontier.Foundations.Data.List.Lex`. The binary alphabet `{a, b}` (`a ≺ b`) is
  represented by `Bool` (`false` = `a`, `true` = `b`, with `false < true` from
  `Mathlib.Data.Bool.Basic`).
- Infinite words and infinite concatenations use `Cslib.ωSequence`
  (`Cslib.Foundations.Data.OmegaSequence.{Defs,Init,Flatten,Topology}`), supporting both
  `ωSequence.flatten` and convergence in the product topology.

### Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_23659/Nyldon.lean` | General Lyndon/Nyldon words, `nyldonFactorization`, `lnps`, existence & uniqueness of Nyldon factorizations, Lemmas 1–2 (`lNps`, `Nyldon-suffix`), master split lemma |
| `Papers/arxiv_2507_23659/Fibonacci.lean` | `fibWord` (`F_k`), `fibTail` (`H_k`), `infFibWord` (`\mathcal{F}`), Lemma 3 (`finbonaccisuffix_nyldon`), Theorem 1 (`thm:NylF_finite-Fib`) |
| `Papers/arxiv_2507_23659/ThueMorseDefs.lean` | `flipWord`, `tau`, `tau2`, `thueMorse` (`TM_k`), `infThueMorse` (`\mathcal{TM}`), `tmFactor` (`w_n`), `tmMorphicFactor` (`\tilde{w}_n`), `lem:Nyl-sequences`, `obs:property-w`, `lem:factorization-prop`, `lem:ordering-prop` |
| `Papers/arxiv_2507_23659/ThueMorseNyldon.lean` | Twelve families `tmWord1..tmWord12` (`\Pi_k`), `obs:lexicographical_order_tmk`, `k_prec_k1`, Table 1 (`table_R_k`), `lem:many-Nyldon`, `lem:Nyldon-prop`, Theorem 3 (`thm:NylF_TM`), Theorem 2 (`nyldon_fac_of_tmk`) |
| `Papers/arxiv_2507_23659.lean` | Public re-export umbrella |

## Main Formalized Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2507_23659.*`) |
| :--- | :--- |
| Uniqueness of `NF(w)` (Sec. 2, L186–187) | `exists_isNyldonFactorization`, `isNyldonFactorization_unique` |
| Lemma 1 (`\ref{lNps}`, L219–222) | `isNyldon_iff_of_isLongestNyldonProperSuffix`, `isNyldon_iff_lnps` |
| Lemma 2 (`\ref{Nyldon-suffix}`, L224–227) | `lt_of_isNyldon_of_proper_suffix` |
| Theorem 1 (`\ref{thm:NylF_finite-Fib}`, L232–234) | `nyldonFactorization_fibWord` |
| Lemma 3 (`\ref{finbonaccisuffix_nyldon}`, L241–244) | `fibTail_isNyldon`, `fibTail_lnps` |
| Theorem 2 (`\ref{nyldon_fac_of_tmk}`, L292–301) | `nyldonFactorization_thueMorse_even`, `nyldonFactorization_thueMorse_odd`, `nyldonFactorization_thueMorse` |
| Lemma (`\ref{lem:Nyl-sequences}`, L377–379) | `tmFactor_eq_tmMorphicFactor` |
| Theorem 3 (`\ref{thm:NylF_TM}`, L399–406) | `infThueMorse_nyldon_factorization` |
| Observation (`\ref{obs:property-w}`, L419–426) | `obs_property_w` |
| Equation (1) (`\eqref{eq:infTM-morphism}`, L413–415) | `tau2Omega_flatten_tmFactorSeq` |
| Lemma (`\ref{lem:factorization-prop}`, L430–432) | `flatten_tmFactorSeq_eq_infThueMorse`, `tendsto_tmFactor_prod_infThueMorse` |
| Lemma (`\ref{lem:ordering-prop}`, L452–454) | `tmFactor_lt_succ`, `tmFactor_le_succ` |
| Observation (`\ref{obs:lexicographical_order_tmk}`, L514–516) | `obs_lexicographical_order_tmk` |
| Lemma (`\ref{k_prec_k1}`, L518–520) | `tmSubword_lt_succ` |
| Lemma (`\ref{lem:many-Nyldon}`, L535–537) & Table 1 (L554–576) | `isNyldon_tmSubword`, `table_R_k_lnps` |
| Lemma (`\ref{lem:Nyldon-prop}`, L953–955) | `isNyldon_tmFactor` |

## Formalization Notes

1. **Index subscript in Theorem 2 (`\ref{nyldon_fac_of_tmk}`, `main.tex:293-301`, `arXiv:2507.23659`)**:
   In the piecewise formula for `NF(TM_n)` (`n ≥ 4`), the leading prefix of `NF(TM_{2k-1}) = x_1, ..., x_{c_k}` is typeset as `x_1, ..., x_{c_{k-1}}` rather than `x_1, ..., x_{c_k - 1}`. If `c_k` denotes `|NF(TM_{2k-1})|` for all `k ≥ 1`, then `c_k = k + 2` for `k ≥ 2` (`nyldonFactorization_thueMorse_odd_length`), so `c_{k-1} = c_k - 1` holds for all `k ≥ 3`, whereas at `k = 2` (`n = 4, 5`) one has `c_1 = |NF(TM_1)| = 2` while `c_2 - 1 = |NF(TM_3)| - 1 = 3`, omitting the factor `x_3 = ba`. The discrepancy at `k = 2` is witnessed under standard Lean axioms by `Papers.arxiv_2507_23659.nyldonFactorization_thueMorse_literal_subscript_ne_at_two`, while `nyldonFactorization_thueMorse_even`, `nyldonFactorization_thueMorse_odd`, and `nyldonFactorization_thueMorse` formalize the intended formula with prefix `x_1, ..., x_{c_k - 1}` (all factors of `NF(TM_{2k-1})` except the last) for every `k ≥ 2` (`n ≥ 4`), matching the paper's `k = 2` base case (`main.tex:307-309`).

2. **Left factors in rows 9–10 of Table 1 (`\ref{table_R_k}`, `main.tex:570-571`, and `main.tex:838-840, 867-869`, `arXiv:2507.23659`)**:
   In Table 1 and the corresponding cases of the proof of Lemma `\ref{lem:many-Nyldon}`, the prefix `t_ℓ(k) · (lnps(t_ℓ(k)))^{-1}` for `ℓ = 9` and `ℓ = 10` is printed as `t_2(k)` (`= b · TM_{2k+1}`) rather than `t_1(k)` (`= b · TM_{2k+1}'`). Because `t_2(k)` ends with an extra `b` relative to `t_1(k)`, `t_2(k) · t_6(k)` and `t_2(k) · t_7(k)` are each one symbol longer than `t_9(k)` and `t_{10}(k)`, witnessed for every `k` by `Papers.arxiv_2507_23659.tmWord9_ne_tmWord2_append_tmWord6` and `Papers.arxiv_2507_23659.tmWord10_ne_tmWord2_append_tmWord7`. Replacing `t_2(k)` by `t_1(k)` yields the exact factorizations `t_9(k) = t_1(k) · t_6(k)` (`tmWord9_eq`) and `t_{10}(k) = t_1(k) · t_7(k)` (`tmWord10_eq`), and the induction step goes through identically using `lnps(t_1(k)) = t_9(k - 1) ≺ t_6(k) ≺ t_7(k) ≺ t_1(k)` so that Lemma `\ref{lem:many-Nyldon}` and all `lnps` entries of Table 1 (`table_R_k_lnps`) hold as stated.

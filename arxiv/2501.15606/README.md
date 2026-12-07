# Weak Maps and the Tutte Polynomial (`arXiv:2501.15606`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christine Cho and James Oxley, *Weak maps and the Tutte Polynomial*.

## Source & Attribution

- **Title**: *Weak maps and the Tutte Polynomial*
- **Author(s)**: Christine Cho, James Oxley
- **Copyright**: Copyright © 2025 Christine Cho, James Oxley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15606v3 (`arXiv:2501.15606v3`); DOI: https://doi.org/10.1016/j.aam.2025.102933; Advances in Applied Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All 15 numbered compiled results in `tutte_rpwm.tex`—together with the Figure 2 rank-3 matroid witness, the hyperbola `H_1` equality remark, and the rank-5 cosimple spanning-circuit counterexample—are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized pillars, and zero open-conjecture hypotheses.

Built on canonical `Mathlib.Combinatorics.Matroid` and `PaperLib` carriers (`Matroid.IsWeakMap`, `Matroid.IsRankPreservingWeakMap`, `Matroid.HasRankPreservingWeakMap`, `Matroid.whitneySecond`, `Matroid.tuttePoly`, `Matroid.IsCyclicFlat`, `Matroid.Parallel`, `Matroid.IsClone`, `Matroid.truncation`, `Matroid.parallelConn`, `Matroid.twoSum`), with all paper-specific declarations placed inside `namespace Papers.arxiv_2501_15606`.

### Statement Notes and Refinements

- **Corollary 7 (`tutte_rpwm.tex:366-372`)**: As written, the hypothesis `¬ M.IsColoop g` is insufficient; both directions fail on `M = U_{1,1} ⊕ U_{1,2}` with coloop `f` and non-coloop `g` (`cor7_counterexample`). The sharp repair replaces `¬ M.IsColoop g` with `¬ M.IsColoop f` (`tutteEval_deleteElem_le_iff`). See [Formalization Notes](#formalization-notes).
- **Generalized edge cases**: Lemma 4 (`tutteEval_ge_pow_rank_mul_pow_nullity_iff`) omits the redundant `2 ≤ M.E.ncard` assumption because matroids with `|E| ≤ 1` are isomorphic to `U_{k,k} ⊕ U_{0,m}`; Theorem 1(iv)–(v) (`lucas_tutteEval_pos_zero`, `lucas_tutteEval_zero_pos`, `lucas_inequalities`) omit the loop/coloop exclusions because both sides vanish when `M` has a loop (at `y = 0`) or coloop (at `x = 0`); Corollary 9 (`numSpanningCircuitsContaining_ge_of_isFreer`) holds even when `f` is a coloop.
- **Explicit distinctness in Lemma 10**: `isFreer_iff_forall_restrict_numBasesContaining_ge` explicitly carries `hf : f ∈ M.E`, `hg : g ∈ M.E`, and `hne : f ≠ g`, matching the paper's standing convention (`tutte_rpwm.tex:202, 328`).

## Module Map

| Module | Contents | Source items |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2501_15606/Defs.lean) | `tutteEval`, deletion-contraction, duality, hyperbola `H_1`, `realSgn`, counting invariants | §1–§4 defs, `H_1` identity |
| [`FreedomDefs.lean`](Papers/arxiv_2501_15606/FreedomDefs.lean) | `IsFreer`, `IsFree`, cyclic-flat & clone equivalences, Duke's minor/duality/truncation lemmas, `truncIter` | §1 & §4 freedom/clone API, GOVW Prop. 4.9 |
| [`QSixWitness.lean`](Papers/arxiv_2501_15606/QSixWitness.lean) | Rank-3 7-element matroid witness `qSixMatroid` and counts | Figure 2, `W_2` & cyclic-flat counts |
| [`MainTheorem.lean`](Papers/arxiv_2501_15606/MainTheorem.lean) | Duality of RPWMs, `U_{k,k} ⊕ U_{0,m}` base lemma, main Tutte inequality, Lucas inequalities | Lemma 3, Lemma 4, Theorem 2, `H_1` remark, Theorem 1 |
| [`FreedomInequalities.lean`](Papers/arxiv_2501_15606/FreedomInequalities.lean) | `freerSwapMap`, contraction weak map, Tutte inequalities, deletion erratum counterexample & repair, counting & restriction characterizations | Lemma 5, Corollary 6, Corollary 7 erratum/repair, Corollary 8, Corollary 9, Lemma 10 |
| [`BasisClones.lean`](Papers/arxiv_2501_15606/BasisClones.lean) | Basis-equality characterization of clones | Theorem 11 |
| [`CloneCharacterizations.lean`](Papers/arxiv_2501_15606/CloneCharacterizations.lean) | Hyperplane & circuit clone characterizations, rank-5 cosimple counterexample, truncation characterizations | Proposition 12, Corollary 13, §4 counterexample, Corollary 14, Corollary 15 |
| [`arxiv-2501.15606.lean`](Papers/arxiv_2501_15606/) | Public umbrella module re-exporting all seven modules | — |

Supporting paper-independent weak-map theory (`Matroid.IsWeakMap`, `Matroid.IsRankPreservingWeakMap`, `Matroid.HasRankPreservingWeakMap`, duality, single-element minors, and Kung–Nguyen's flat-count inequality `HasRankPreservingWeakMap.whitneySecond_ge`) resides in [`PaperLib/Combinatorics/Matroid/WeakMap.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Matroid/WeakMap.lean).

## Formalization Notes

Source evaluated: `tutte_rpwm.tex` (`arXiv:2501.15606v3`, DOI `10.1016/j.aam.2025.102933`).

### Summary

One statement discrepancy was identified in the compiled manuscript and formally repaired in Lean 4: Corollary 7 (`tutte_rpwm.tex:366-372`) omits the non-coloop hypothesis on `f` (`¬ M.IsColoop f`) and instead places it on `g` (`¬ M.IsColoop g`), under which both directions of the equivalence fail.

---

### 1. Corollary 7 (`tutte_rpwm.tex:366-372`)

### Compiled source claim

> **Corollary 7** (`tutte_rpwm.tex:366-368`): Let $x>0$ and $y>0$. If $f$ is freer than $g$ in $M$ and $g$ is not a coloop of $M$, then $T(M\del f;x,y)\leq T(M\del g;x,y)$ if and only if $x+y\geq xy$ or $M\del f\cong M\del g$.

The accompanying proof (`tutte_rpwm.tex:370-372`) dualizes to $(M^*, g, f)$—where $g$ is freer than $f$ in $M^*$—and applies Corollary 6 (`tutte_rpwm.tex:362-364`) to $T(M^*/f; y, x) \le T(M^*/g; y, x)$.

### Discrepancy

Applying Corollary 6 to "$g$ is freer than $f$ in $M^*$" requires that **$f$ is not a loop of $M^*$**, i.e., **$f$ is not a coloop of $M$**, rather than "$g$ is not a coloop of $M$". (Note that if $f$ is not a coloop of $M$ and $f$ is freer than $g$, then automatically $g$ is not a coloop of $M$, whereas the converse fails whenever $f$ is a coloop and $g$ is not.)

### Counterexample under the stated hypotheses

Take $M = U_{1,1} \oplus U_{1,2}$ on `Fin 1 ⊕ Fin 2` with $f = \mathrm{inl}\ 0$ (a coloop of $M$) and $g = \mathrm{inr}\ 0$ (a non-coloop of $M$). Then:

- $f$ is a coloop, hence $f$ is vacuously freer than $g$ in $M$;
- $g$ is not a coloop of $M$;
- $M \setminus \{f\} \cong U_{1,2}$ has $T(M \setminus \{f\}; x, y) = x + y$, whereas $M \setminus \{g\} \cong U_{1,1} \oplus U_{1,1}$ has $T(M \setminus \{g\}; x, y) = x^2$, so $M \setminus \{f\} \not\cong M \setminus \{g\}$;
- At $(x, y) = (1/2, 1)$, $x + y = 3/2 \ge 1/2 = xy$, yet $T(M \setminus \{f\}; 1/2, 1) = 3/2 > 1/4 = T(M \setminus \{g\}; 1/2, 1)$ (so the "$\Leftarrow$" direction fails);
- At $(x, y) = (3, 3)$, $T(M \setminus \{f\}; 3, 3) = 6 \le 9 = T(M \setminus \{g\}; 3, 3)$, yet $x + y = 6 < 9 = xy$ and $M \setminus \{f\} \not\cong M \setminus \{g\}$ (so the "$\Rightarrow$" direction also fails).

Formal witness in Lean 4: `Papers.arxiv_2501_15606.cor7_counterexample` in [`FreedomInequalities.lean`](Papers/arxiv_2501_15606/FreedomInequalities.lean).

### Sharp repair

Replacing `¬ M.IsColoop g` with **`¬ M.IsColoop f`** yields the sharp, valid equivalence proved via duality from Corollary 6:

- `Papers.arxiv_2501_15606.tutteEval_deleteElem_le_iff` in [`FreedomInequalities.lean`](Papers/arxiv_2501_15606/FreedomInequalities.lean).

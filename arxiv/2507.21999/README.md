# Random Braids and Random Walks on Finite Groups (`arXiv:2507.21999`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Heorhii Zhylinskyi, *Random braids and random walks on finite groups* (`arXiv:2507.21999`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms. All results of Sections 2–4 are formalized (with a sign discrepancy in Proposition 4.2 resolved via counterexample and adjusted formulation), while the claimed large deviations rate function in Proposition 5.1 (Section 5) is formally refuted under standard Lean axioms (see [Formalization Notes](#formalization-notes)).

## Scope Summary

All sound definitions, background theorems, and main results of Sections 2–4 are formalized in `Papers/arxiv-2507.21999/`:

- **Section 2 (Braids and braid groups)**: Artin's braid presentation (`Theorem 2.1`).
- **Section 3 (Random walks on finite groups)**: Convergence in distribution for doubly stochastic Cayley random walks (`Theorem 3.1`), limiting expectations (`Corollary 3.1`), cyclic groups $\mathbb{Z}_m$ (`Proposition 3.1`), direct products (`Proposition 3.2`), and finite abelian products (`Corollary 3.2`).
- **Section 4 (Coxeter groups, reflection groups, and braid lifts)**: Chevalley's invariant-polynomial theorem (`Theorem 4.1`), Matsumoto's theorem (`Theorem 4.2`), length preservation of the Matsumoto lift $w \mapsto \widetilde{w}$, limiting expected braid length for finite Coxeter groups outside $A_1$ and odd $I_2(m)$ (`Proposition 4.1`) together with the exceptional $A_1$ and odd $I_2(m)$ limits, and limiting expected link component count of braid closures on $S_n$ (`Proposition 4.2`, with a sign discrepancy between the compiled statement and proof resolved via a counterexample and adjusted formulation; see `## Formalization Notes`).
- **Section 5 (Large deviations)**: The block-diagonal braid setup and i.i.d. uniform measure on even-length permutations are formalized, and the claimed large deviations formula (`Proposition 5.1`) is **formally refuted** under standard Lean axioms (see `## Formalization Notes`).

## Module Map

| File | Compiled Source Items | Key Public Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2507.21999.lean`](Papers/arxiv_2507_21999/) | Top-level export | Re-exports all five modules below |
| [`Defs.lean`](Papers/arxiv_2507_21999/Defs.lean) | §3–§4 definitions (L166–226, L378–383) | `GroupPresentation`, `GroupPresentation.wordLength`, `GroupPresentation.IsCayleyWalkMatrix`, `GroupPresentation.rwMeasure`, `GroupPresentation.simpleRandomWalkMatrix_isCayleyWalkMatrix`, `coxeterPresentation`, `braidLift`, `artinWordLength_braidLift` |
| [`RandomWalks.lean`](Papers/arxiv_2507_21999/RandomWalks.lean) | §3 Thm 3.1, Cor 3.1, Prop 3.1, Prop 3.2, Cor 3.2 (L229–325) | `thm_limit_odd_relator`, `thm_limit_even_relators_even`, `thm_limit_even_relators_odd`, `cor_main_odd_relator`, `cor_main_even_relators_even`, `cor_main_even_relators_odd`, `prp_cyclic_mod4_odd`, `prp_cyclic_mod4_two`, `prp_cyclic_mod4_zero`, `prp_prod`, `cor_abelian` |
| [`CoxeterBraids.lean`](Papers/arxiv_2507_21999/CoxeterBraids.lean) | §2 Thm 2.1; §4 Thm 4.1, Thm 4.2, Prop 4.1, exceptional $A_1, I_2(m)$ (L155–161, L339–414) | `thm_artin_braid_presentation`, `thm_chevalley_invariants`, `thm_matsumoto`, `exists_isLongest_of_finite`, `card_isReflection_eq_length_longest`, `sum_neg_one_pow_length_mul_length_eq_zero`, `prp_coxt`, `exceptional_A1`, `exceptional_I2_odd` |
| [`SymmetricClosure.lean`](Papers/arxiv_2507_21999/SymmetricClosure.lean) | §4 Prop 4.2 (L434–465) | `componentCount_symBraidClosure_eq_orbitCount`, `sum_pow_orbitCount_eq_ascPochhammer`, `prp_symmetric_closure_even`, `prp_symmetric_closure_odd`, `literal_prp_4_2_even_false`, `literal_prp_4_2_odd_false`, `literal_prp_4_2_counterexample_n3` |
| [`LargeDeviations.lean`](Papers/arxiv_2507_21999/LargeDeviations.lean) | §5 setup & Prop 5.1 refutation (L469–521) | `EvenPerm`, `blockDiagBraid`, `totalBraidLength`, `uniformEvenPermMeasure`, `claimedRateFn`, `large_deviations_standing_hypotheses_nonvacuous`, `prop_5_1_refuted_for_all_ge_three`, `claimedRateFn_three_zero_neg`, `prop_5_1_refuted_three_one`, `probTotalBraidLength_three_one_ne_formula` |

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of Heorhii Zhylinskyi, *Random braids and random walks on finite groups* (`arXiv:2507.21999`). Every counterexample and disproof cited below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Sign swap in Proposition 4.2 (repairable)

- **Location**: `main.tex:434-441` (`arXiv:2507.21999`), Proposition 4.2.
- **Compiled statement**: For the random walk $\mathbf{RW}(S_n, P)$ with doubly stochastic matrix $P$,
  $$\lim_{N \to \infty} \mathbb{E}[c(\overline{\widetilde{X}_{2N}})] = H_n - \frac{(-1)^n}{n(n-1)}, \qquad \lim_{N \to \infty} \mathbb{E}[c(\overline{\widetilde{X}_{2N+1}})] = H_n + \frac{(-1)^n}{n(n-1)}.$$
- **Note**: The signs on the $\frac{(-1)^n}{n(n-1)}$ correction terms in the statement (lines 437–438) are reversed relative to both the paper's own proof (lines 459–460) and the actual values for every $n \ge 2$. For example, when $n = 3$, $H_3 = \frac{11}{6}$ and $\frac{(-1)^3}{3 \cdot 2} = -\frac{1}{6}$; the even permutations in $S_3$ have cycle counts $3, 1, 1$ (average $\frac{5}{3} = H_3 + \frac{(-1)^3}{6}$) while the odd permutations have cycle counts $2, 2, 2$ (average $2 = H_3 - \frac{(-1)^3}{6}$), whereas the literal statement gives $2$ for even steps and $\frac{5}{3}$ for odd steps. (The hypothesis $n \ge 2$ is also needed so that $n(n - 1) \neq 0$ and $S_n$ is nontrivial.)
- **Formalized counterexamples and adjusted formulation** (`Papers/arxiv_2507_21999/SymmetricClosure.lean`):
  - General refutation of the literal even/odd formulas for all $n \ge 2$ and every doubly stochastic Cayley walk matrix $P$: `Papers.arxiv_2507_21999.literal_prp_4_2_even_false` and `Papers.arxiv_2507_21999.literal_prp_4_2_odd_false`.
  - Concrete non-vacuity counterexample on $S_3$ with the simple random walk matrix: `Papers.arxiv_2507_21999.literal_prp_4_2_counterexample_n3`.
  - Amended theorems matching the proof in lines 459–460: `Papers.arxiv_2507_21999.prp_symmetric_closure_even` ($H_n + \frac{(-1)^n}{n(n-1)}$) and `Papers.arxiv_2507_21999.prp_symmetric_closure_odd` ($H_n - \frac{(-1)^n}{n(n-1)}$).

---

### 2. Large deviations rate function in Proposition 5.1 (not valid as stated)

- **Location**: `main.tex:491-502` and proof lines `503-521` (`arXiv:2507.21999`), Proposition 5.1.
- **Compiled statement**: For i.i.d. uniform random variables $\{X_i\}_{i=1}^\infty$ on $\{\sigma \in S_n \mid \ell(\sigma) \text{ is even}\}$, $L_N := \sum_{i=1}^N \ell_{Br}(\widetilde{X}_i)$, $M := \lfloor n(n-1)/4 \rfloor$, and $x \in [0, M]$ with $Nx \in \mathbb{Z}$,
  $$\lim_{N \to \infty} \frac{\log \Pr(L_N = 2 N x)}{N} = -I(x),$$
  where
  $$I(x) = \left(1 - \frac{1}{M + 1 - x}\right)^{M + 1} + (M - x)\log(M - x) - (M + 1 - x)\log(M + 1 - x) + \log\left(\frac{n!}{2}\right).$$
- **Note**: The claimed rate function $I(x)$ fails for every $n \ge 3$ (i.e., whenever $M \ge 1$) for two independent reasons:
  1. **Omitted length multiplicities (line 519)**: The proof writes $\Pr(L_N = 2 N x) = \kappa(N x, M + 1, N)\,(2 / n!)^N$, implicitly counting only one even permutation per even length value $y_i \in \{0, 2, \dots, 2M\}$. For $n \ge 3$, distinct even permutations share the same length (e.g., for $n = 3$, there are two even permutations of length $2$, namely $(123)$ and $(132)$, so $\Pr(L_1 = 2) = \frac{2}{3} \neq \frac{1}{3}$ and $\Pr(L_N = 2N) = (2/3)^N$, giving limit $\log(2/3) \neq -\log 3 = -I(1)$).
  2. **Incorrect composition asymptotic at $x = 0$**: At $x = 0 \in [0, M]$ (where $Nx = 0 \in \mathbb{Z}$ for every $N \ge 1$), the only tuple with $L_N = 0$ is $(1, \dots, 1)$, so $\Pr(L_N = 0) = (2/n!)^N$ and the true limit is $-\log(n!/2)$. However, for every $M \ge 1$ (every $n \ge 3$), $(M+1)\log(M+1) - M\log M > 1 > \left(\frac{M}{M+1}\right)^{M+1}$, so $I(0) < \log(n!/2)$ and $-I(0) > -\log(n!/2)$. In fact, for $n = 3$ ($M = 1$), $I(0) = \frac{1}{4} - \log\frac{4}{3} < 0$, so $-I(0) > 0$, contradicting $\frac{1}{N}\log \Pr(L_N = 0) \le 0$.
  By Cramér's theorem, the true rate function is the Legendre–Fenchel transform of the log-MGF $\log \mathbb{E}[e^{\theta \ell(X_1)/2}]$ determined by the even-length part of the Mahonian Poincaré polynomial $P_{S_n}(q)$, which does not admit the elementary closed form claimed in Proposition 5.1.
- **Formalized non-vacuity and disproofs** (`Papers/arxiv_2507_21999/LargeDeviations.lean`):
  - Standing-hypothesis non-vacuity witness for all $n \ge 3$: `Papers.arxiv_2507_21999.large_deviations_standing_hypotheses_nonvacuous`.
  - General disproof for all $n \ge 3$ at $x = 0$: `Papers.arxiv_2507_21999.prop_5_1_refuted_for_all_ge_three` (via `Papers.arxiv_2507_21999.claimedRateFn_zero_lt_log_half_factorial`).
  - Concrete negative-rate-function witness ($I_3(0) < 0$): `Papers.arxiv_2507_21999.claimedRateFn_three_zero_neg`.
  - Concrete multiplicity-error refutation at $n = 3, x = 1 = M$: `Papers.arxiv_2507_21999.prop_5_1_refuted_three_one` and `Papers.arxiv_2507_21999.probTotalBraidLength_three_one_ne_formula`.
- **Downstream results affected**: None (Proposition 5.1 is the final result of the paper).

## Source & Attribution

- **Title**: *Random braids and random walks on finite groups*
- **Author(s)**: Heorhii Zhylinskyi
- **Copyright**: Copyright © 2025 Heorhii Zhylinskyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.21999v3 (`arXiv:2507.21999v3`); Theory of Stochastic processes 29(45), no.1, 2025, 129-138
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

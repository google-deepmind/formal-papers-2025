# Formalization of *Representations of Hamiltonian Lie algebras* (`arXiv:2503.00749v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Representations of Hamiltonian Lie algebras*
- **Author(s)**: Vyacheslav Futorny, Santanu Tantubay
- **Copyright**: Copyright © 2026 Vyacheslav Futorny, Santanu Tantubay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00749 (`arXiv:2503.00749v3`); DOI: https://doi.org/10.1016/j.jalgebra.2026.03.026; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all mathematical definitions, constructions, intermediate lemmas, propositions, theorems, claims, and proofs in `Type_H.tex` (`arXiv:2503.00749v3`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with three minor source discrepancies documented and formalized with counterexamples and repairs under `## Formalization Notes` below.

## Formalization Notes

Three mathematical discrepancies identified in the compiled LaTeX source (`Type_H.tex`, `arXiv:2503.00749v3`) are accompanied by formalized Lean 4 counterexamples under all standing hypotheses of the paper together with the repaired statements or proofs used in `Papers/arxiv_2503_00749/`:

1. **Section 1, Main Theorem (ii) — omission of $k = 0$ (`Type_H.tex:88-100`, `arXiv:2503.00749v3`)**:
   After introducing the fundamental modules $V(\delta_k)$ for $0 \le k \le n$ (line 88), item `(ii)` of the Introduction's Main Theorem states `dim V < ∞ and V ≇ V(δ_k) for 1 ≤ k ≤ n`. For $V = V(\delta_0) \simeq \mathbb{C}$ and $\alpha \in \mathbb{Z}^{2n}$ (e.g., $\alpha = \beta = 0$), $\dim V = 1 < \infty$ and $V \ncong V(\delta_k)$ for every $1 \le k \le n$ (since $\dim V(\delta_k) \ge 2$ for $1 \le k \le n$), so literal condition `(ii)` holds even though $F^{\alpha, \beta}(V(\delta_0))$ is reducible (as already reflected in Proposition 4.1, `Type_H.tex:285-294`, and Theorem 2.2, `Type_H.tex:140`, which excludes $k = 0, 1, \dots, n$).
   - **Formalized counterexample & refutation**: `Papers.arxiv_2503_00749.literal_main_theorem_counterexample` and `Papers.arxiv_2503_00749.not_literal_main_theorem` (`Papers/arxiv_2503_00749/MainTheorem.lean`) exhibit $n = 1$, $V_0 = L(0) = V(\delta_0)$ over $\mathfrak{sp}_2(\mathbb{C})$, and $\alpha = \beta = 0$, refuting the literal Introduction statement.
   - **Repair**: Replacing $1 \le k \le n$ by $0 \le k \le n$ (`Fin (n + 1)`) in condition `(ii)` yields the repaired classification proved in `Papers.arxiv_2503_00749.isIrreducible_shenLarsson_main_iff` and `Papers.arxiv_2503_00749.isIrreducible_shenLarsson_iff_cases`.

2. **Section 3, Proof of Theorem 2.2, Case II — Subcase 2 weight pairing and $q = 1$ omission (`Type_H.tex:247, 268`, `arXiv:2503.00749v3`)**:
   Line 247 writes a finite-dimensional irreducible $\mathfrak{sp}_{2n}(\mathbb{C})$-module $V \ncong V(\delta_l)$ ($0 \le l \le n$) as $V(\lambda)$ with $\lambda = \sum_{j=1}^q a_{i_j} \delta_{i_j}$ ($q \ge 2$), omitting single-support dominant integral weights $\lambda = a_{i_1}\delta_{i_1}$ ($q = 1$, $a_{i_1} \ge 2$). In Subcase 2 ($i_q < n$, line 268), the proof writes $\lambda(h_{i_1} - h_{i_q}) = \sum_{j=1}^q a_{i_j} \ge 2$ to deduce $X_{\epsilon_{i_q} - \epsilon_{i_1}}^2 v_\lambda \neq 0$; however, because $\delta_{i_q}(h_{i_1}) = 1 = \delta_{i_q}(h_{i_q})$, the $a_{i_q}$ term cancels, leaving $\lambda(h_{i_1} - h_{i_q}) = \sum_{j=1}^{q-1} a_{i_j}$, which equals $1$ whenever $q = 2$ and $a_{i_1} = 1$.
   - **Formalized counterexample**: For $n = 3$ and $\lambda = \delta_1 + \delta_2$ ($q = 2$, $i_1 = 1 < i_2 = 2 < 3$), `Papers.arxiv_2503_00749.subcase2_counterexample_weight_eval` and `Papers.arxiv_2503_00749.subcase2_counterexample_rootVecDiff_sq_eq_zero` (`Papers/arxiv_2503_00749/Irreducibility.lean`) prove $(\delta_1 + \delta_2)(h_1 - h_2) = 1$ and $X_{\epsilon_2 - \epsilon_1}^2 v_\lambda = 0$.
   - **Repair**: Theorem 2.2 (`Papers.arxiv_2503_00749.isIrreducible_shenLarsson`) holds unconditionally as stated. Choosing the smallest active index $i_1 = \min\{i \mid a_i \neq 0\}$ gives $\lambda(h_{i_1}) = \sum_{i=1}^n a_i \ge 2$ for both $q = 1$ ($a_{i_1} \ge 2$) and $q \ge 2$, so Subcase 1's argument at $2\epsilon_{i_1}$ and $s_{n+i_1}^4$ proves `iInf_weightSlice_ne_bot_of_ne_bot` uniformly.

3. **Section 4.2, Claim 1 — binomial inequality (`Type_H.tex:338-343`, `arXiv:2503.00749v3`)**:
   Claim 1 asserts $\dim V(\delta_k) = \binom{2n}{k} - \binom{2n}{k-2} > \binom{2n - 1}{k - 1}$ for all $2 \le k \le n$, writing $\frac{2n}{k-1}$ instead of $\frac{2n}{k}$ for $\binom{2n}{k} / \binom{2n-1}{k-1}$. The inequality fails both at $k = n \ge 6$ and for strict $k < n$ (e.g., $(13, 12)$).
   - **Formalized counterexamples and sharp criterion**: `Papers.arxiv_2503_00749.claim1_counterexample_six`, `Papers.arxiv_2503_00749.claim1_counterexample_thirteen_twelve`, and `Papers.arxiv_2503_00749.claim1_binomial_gt_iff` (`Papers/arxiv_2503_00749/FundamentalExtensions.lean`) establish the exact equivalence $\binom{2n}{k} - \binom{2n}{k-2} > \binom{2n-1}{k-1} \iff (2n-k)(2n-k+2)(2n-k+1) > 2nk(k-1)$.
   - **Repair**: Theorem 4.3 (`Papers.arxiv_2503_00749.not_isIrreducible_shenLarsson_fundWeightOrZero_pos`, `not_isIrreducible_shenLarsson_fundWeight_nat`) holds unconditionally as stated: `Papers.arxiv_2503_00749.wedgeLeftKernelSubspace_lt_top` proves the needed strict inclusion $W_r^k \cap \ker(\theta_k) < \ker(\theta_k)$ directly for all $2 \le k \le n$ by constructing an isotropic $k$-tuple avoiding a nonzero coordinate of $r + \alpha$.

## Main Formalized Results

- **Main Theorem (repaired)** (`Papers.arxiv_2503_00749.isIrreducible_shenLarsson_main_iff`, `isIrreducible_shenLarsson_iff_cases`): For `0 < n`, `α, β : Fin n ⊕ Fin n → ℂ`, and an irreducible `sp (Fin n) ℂ`-module `V`, `ShenLarsson n α β V` is irreducible as a `HamiltonianLie n`-module iff either (i) `¬ FiniteDimensional ℂ V`, (ii) `FiniteDimensional ℂ V` and `V` is not isomorphic to any fundamental representation `V(δ_k)` (`0 ≤ k ≤ n`), or (iii) `V ≃ V(δ₀)` (equivalently `IsTrivial (sp (Fin n) ℂ) V ∧ Module.finrank ℂ V = 1`) and `α ∉ Set.range intToComplex`.
- **Witt/Hamiltonian Lie algebras, Shen–Larsson functor, shift equivalence, and generalized jet modules** (`Defs.lean`, `ShenLarsson.lean`, `MainTheorem.lean`): `wittBasis`, `HamiltonianLie n`, `hamiltonianBasis`, `ShenLarsson n α β V`, `shenLarssonShiftEquiv` (Remark 2.1), `IsJetModule`, `IsGeneralizedJetModule`, `irreducible_generalizedJet_of_not_finiteDimensional`, and the infinite-rank irreducible generalized jet module family `irreducible_generalizedJet_neg_nsmul_fundWeight` (`L(-m • ω_i)`, `0 < m`).
- **Root-vector dichotomy, Vandermonde extraction, and polynomial operators** (`PolynomialOperators.lean`): `root_vector_injective_or_locallyNilpotent` and `finiteDimensional_iff_forall_root_locallyNilpotent` (Lemma 3.1), `end_coeff_mem_of_forall_int_eval_mem` (Lemma 3.2), explicit generator formulas, `g1Eval`, `g2Eval`, and all six entries of the degree-4 monomial table.
- **Irreducibility outside fundamental modules** (`Irreducibility.lean`): Claims (1) and (2) (`iInf_weightSlice_ne_bot_of_ne_bot`, `lie_mem_iInf_weightSlice`) and Theorem 2.2 (`isIrreducible_shenLarsson`).
- **Trivial fundamental module** (`FundamentalZero.lean`): Proposition 4.1 (`isIrreducible_shenLarsson_fundWeightZero_iff`) and irreducibility of the quotient `ShenLarsson n α β V(δ₀) ⧸ trivialLatticeSubmodule hα` (`isIrreducible_quotient_trivialLatticeSubmodule_fundWeightZero`).
- **Positive fundamental modules and Carter realization** (`FundamentalExtensions.lean`): Theorem 4.2 (`cart_part_one`, `cart_part_two`, `finrank_ker_symplecticContract_eq`), `k = 1` reducibility (`not_isIrreducible_shenLarsson_stdSpace`), Claim 1 counterexamples and sharp criterion (`claim1_counterexample_six`, `claim1_counterexample_thirteen_twelve`, `claim1_binomial_gt_iff`), unconditional strictness (`wedgeLeftKernelSubspace_lt_top`), Claim 2 (`wedgeLeftKernelSubspace_ne_bot`), and Theorem 4.3 (`not_isIrreducible_shenLarsson_fundWeightOrZero_pos`, `not_isIrreducible_shenLarsson_fundWeight_nat`).
- **Rank-2 (`sp₄(ℂ)`) joint non-vacuity checks** (`MainTheorem.lean`): `nonvacuity_n2_jet_irreducible` (`V(δ₁ + δ₂)`), `nonvacuity_n2_generalizedJet_irreducible` (`L(-δ₁)`), `nonvacuity_n2_fundamental_and_trivial` (`V(δ₂)` and `V(δ₀)` at `α = 0` vs. `α = 1/2`), and `nonvacuity_n2_main_iff_joint`.

## Module Map

- `Papers/arxiv_2503_00749.lean` — Top-level module re-exporting all seven submodules.
- `Papers/arxiv_2503_00749/Defs.lean` — Laurent polynomial ring, Witt/Hamiltonian Lie algebras (`wittBasis`, `hamiltonianBasis`), `spRankOne`, `ShenLarsson` carrier, and jet-module classes.
- `Papers/arxiv_2503_00749/ShenLarsson.lean` — `HamiltonianLie n`-module action, functoriality, shift equivalence, weight slices, and jet-module instances.
- `Papers/arxiv_2503_00749/PolynomialOperators.lean` — Lemma 3.1, Lemma 3.2, generator actions, `g₁(s)`, `g₂(s)`, and degree-4 coefficients.
- `Papers/arxiv_2503_00749/Irreducibility.lean` — Claims (1)–(2), Theorem 2.2, and Section 3 Subcase 2 counterexample.
- `Papers/arxiv_2503_00749/FundamentalZero.lean` — Proposition 4.1 and quotient irreducibility for `V(δ₀)`.
- `Papers/arxiv_2503_00749/FundamentalExtensions.lean` — Theorem 4.2, Claim 1 counterexamples/criterion, strict wedge inclusion, Claim 2, and Theorem 4.3.
- `Papers/arxiv_2503_00749/MainTheorem.lean` — Repaired Main Theorem, Section 2.4 generalized jet module construction, and `n = 2` domain checks.

Supporting reusable modules in `PaperLib/`:
- `PaperLib.Algebra.Lie.SymplecticCartan`
- `PaperLib.Algebra.MvPolynomial.SubspaceEval`
- `PaperLib.RepresentationTheory.Lie.LocallyNilpotentIrreducible`
- `PaperLib.RepresentationTheory.Lie.SymplecticContraction`
- `PaperLib.RepresentationTheory.Lie.SymplecticExteriorDeriv`
- `PaperLib.RepresentationTheory.Lie.SymplecticFundamental`

## Verification

All declarations in `Papers/arxiv_2503_00749/` and its supporting `PaperLib/` modules are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2503_00749
```

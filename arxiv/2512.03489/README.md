# Optimal Hypercontractivity and Log–Sobolev Inequalities on Cyclic Groups $\mathbb{Z}_{m\cdot 2^k}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gan Yao**, *Optimal Hypercontractivity and Log--Sobolev inequalities on Cyclic Groups $\mathbb{Z}_{m\cdot 2^k}$*, `arXiv:2512.03489v1`, inside `namespace Papers.arxiv_2512_03489`.

## Formalization Notes

- **Paper**: Gan Yao, *Optimal Hypercontractivity and Log--Sobolev inequalities on Cyclic Groups $\mathbb{Z}_{m\cdot 2^k}$*, `arXiv:2512.03489v1` (https://arxiv.org/abs/2512.03489).
- **Verification**: All statements and proofs are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

None.

## Source & Attribution

- **Title**: *Optimal Hypercontractivity and Log--Sobolev inequalities on Cyclic Groups $\mathbb{Z}_{m\cdot 2^k}$*
- **Author(s)**: Gan Yao
- **Copyright**: Copyright © 2025 Gan Yao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.03489 (`arXiv:2512.03489v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, remark, and proof in `arXiv:2512.03489v1` is formalized in Lean 4 inside `namespace Papers.arxiv_2512_03489` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses:

- **Optimal hypercontractivity along dyadic cyclic towers (Theorem 1.1)**: for $n \in \{3 \cdot 2^k, 2^k\}$ with $k \ge 1$ and $1 < p \le q < \infty$, the Poisson-like semigroup $(P_t)$ associated with the cyclic word length $\psi_n(j) = \min(j, n - j)$ satisfies $\|P_t f\|_q \le \|f\|_p$ for all $f$ (in both complex and real normalized $L^p(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ spaces) if and only if $t \ge \tfrac{1}{2}\log\bigl(\tfrac{q - 1}{p - 1}\bigr)$, combining Gross's logarithmic Sobolev differentiation framework with the universal second-order perturbation lower bound on $1 + \varepsilon \cos(2\pi x / n)$.
- **Sharp cyclic Log–Sobolev inequalities with optimal constant $2$ (Theorem 1.2)**: for $n \in \{3 \cdot 2^k, 2^k\}$ with $k \ge 1$ and all $f \in L^2_+(\mathbb{Z}/n\mathbb{Z}, \mu_n)$,
  $$\int_{\mathbb{Z}_n} f^2 \log f^2 \, d\mu_n - \|f\|_2^2 \log \|f\|_2^2 \le 2 \langle f, A_{\psi_n} f \rangle_{L^2(\mathbb{Z}_n, \mu_n)},$$
  together with optimality $C \ge 2$ of the Log–Sobolev constant on every cyclic group $\mathbb{Z}/n\mathbb{Z}$ with $n \ge 2$.
- **Fourier formulation and KKT reduction (Section 2)**: discrete Fourier transform matrix $F_n$, unitarity of $n^{-1/2} F_n$, equivalence between the $L^2_+(\mathbb{Z}_n, \mu_n)$ Log–Sobolev inequality and $\mathrm{H}_n[\lambda] \le 2\langle \lambda, \Gamma \lambda \rangle$ (Lemma 2.1), KKT first-order optimality under LICQ (Proposition 2.2, specialized from `PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker`), and the $\mu$-absorbing normalization on $\mathbb{S}^{n-1}_+$ (Lemma 2.3).
- **Modified-weight base cases on $\mathbb{Z}_4$ and $\mathbb{Z}_6$ (Section 3)**: modified weights $\phi_4$ and $\phi_6$, full KKT nonexistence analysis in both the opposite-equal and opposite-unequal regimes via multi-stage logarithmic-polynomial derivative cascades (Lemmas 3.3–3.6), and the resulting tighter Log–Sobolev inequalities (Theorems 3.1–3.2).
- **Cooley–Tukey Dirichlet-form comparison and dyadic lifting (Section 4)**: $n \mapsto 2n$ Cooley–Tukey DFT comparison of Dirichlet forms for both even and odd $n \ge 3$ (Proposition 4.1), general $n \mapsto 2n$ and odd-base $n_0 \cdot 2^m$ Log–Sobolev induction (Theorem 4.2), Nyquist-modified tower weights $\gamma_n$, and explicit counterexamples confirming that the unmodified word-length pairs $(\psi_4, \psi_8)$ and $(\psi_6, \psi_{12})$ fail the quadratic comparison condition (Remark 4.3).

## Module Map

| Module | Source section(s) in `arXiv:2512.03489v1` | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2512.03489/FourierKKT.lean` | Section 1 (defs) & Section 2 (Lemma 2.1, Proposition 2.2, Lemma 2.3) | `wordLength`, `zmodChar`, `dftMatrix`, `fourierMultiplier`, `dirichletMatrix`, `dirichletMatrixReal`, `vecEntropy`, `lsi_iff_vecEntropy_le`, `existsUnique_kkt_multipliers`, `HasKKTAbsorbedSol`, `vecEntropy_le_two_mul_dotProduct_of_not_exists_hasKKTAbsorbedSol` |
| `Papers/arxiv-2512.03489/BaseCaseFour.lean` | Section 3 ($\mathbb{Z}_4$ KKT analysis, Lemmas 3.5–3.6) | `phi4`, `phi4Mat`, `IsFourKKTSol`, `not_exists_isFourKKTSol_opposite_eq`, `not_exists_isFourKKTSol_opposite_ne`, `not_exists_isFourKKTSol` |
| `Papers/arxiv-2512.03489/BaseCaseSix.lean` | Section 3 ($\mathbb{Z}_6$ KKT analysis, Lemmas 3.3–3.4) | `phi6`, `phi6Mat`, `IsSixKKTSol`, `not_exists_isSixKKTSol_opposite_eq`, `not_exists_isSixKKTSol_opposite_ne`, `not_exists_isSixKKTSol` |
| `Papers/arxiv-2512.03489/BaseCaseBridge.lean` | Section 3 (Theorems 3.1–3.2 & word-length corollaries) | `dirichletMatrixReal_phi4`, `dirichletMatrixReal_phi6`, `lsi_phi4`, `lsi_phi6`, `lsi_wordLength_four`, `lsi_wordLength_six` |
| `Papers/arxiv-2512.03489/DirichletComparison.lean` | Section 4 (Proposition 4.1) | `interleaveVec`, `evenSlice`, `oddSlice`, `HasGammaPairCond`, `HasQuadComparisonIneq`, `compare_dirichletForm`, `compare_dirichletForm_hermitian` |
| `Papers/arxiv-2512.03489/DyadicInduction.lean` | Section 4 (2-LSI, Theorem 4.2, auxiliary weights, Remark 4.3) | `two_point_lsi`, `vecEntropy_two_mul_le_of_lsi`, `oddInducedGamma`, `lsi_wordLength_odd_mul_two_pow`, `evenInducedGamma`, `not_hasQuadComparisonIneq_wordLength_four_eight`, `not_hasQuadComparisonIneq_wordLength_six_twelve` |
| `Papers/arxiv-2512.03489/PoissonGross.lean` | Section 1 (Poisson-like semigroup, Gross equivalence, optimal-time lower bound) | `uniformDist`, `cyclicLpNorm`, `poissonSemigroup`, `poissonGenerator`, `isMarkovGenerator_poissonGenerator`, `poissonSemigroupReal`, `hypercontractivity_forall_iff_lsi`, `le_time_of_hypercontractivity` |
| `Papers/arxiv-2512.03489/MainTheorems.lean` | Section 1 & Section 4 (Theorems 1.1 & 1.2, optimality of $C = 2$) | `lsi_three_mul_two_pow`, `lsi_two_pow`, `lsi_dyadic_tower`, `two_le_of_lsi_wordLength`, `hypercontractivity_three_mul_two_pow_iff`, `hypercontractivity_two_pow_iff`, `hypercontractivity_dyadic_tower_iff`, `hypercontractivity_real_dyadic_tower_iff` |
| `Papers/arxiv-2512.03489.lean` | Top-level paper export | Re-exports all eight modules above |

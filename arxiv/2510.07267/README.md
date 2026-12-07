# Formalization of `arXiv:2510.07267v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On quantum to classical comparison for Davies generators*
(`arXiv:2510.07267v1`), proved entirely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with no additional axioms.

## Formalization Notes

This section records discrepancies identified between the compiled LaTeX source of
`arXiv:2510.07267v1` (*On quantum to classical comparison for Davies generators* by
Joao Basso, Shirshendu Ganguly, Alistair Sinclair, Nikhil Srivastava, Zachary Stier, and
Thuy-Duong Vuong) and the verified formalization in `Papers.arxiv_2510_07267`. All three items
are repairable discrepancies: for each item, we provide a verified counterexample under
standard Lean axioms together with the sharp amended theorem and all downstream proofs.

### 1. Power of $\rho$ in Proposition 3.2 (`general_comparison_theorem.tex:20`)

- **Compiled source statement**: In `general_comparison_theorem.tex`
  (line 20, Proposition 3.2), the statement defines
  $\tilde{\phi} := \rho^{1/2} \phi \rho^{1/2}$ instead of $\tilde{\phi} := \rho^{1/4} \phi \rho^{1/4}$.
- **Mathematical analysis**: In the proof of Proposition 3.2
  (`general_comparison_theorem.tex:36-39`) and in the subsequent application inside
  Theorem 3.1 (`general_comparison_theorem.tex:92`), the authors actually
  use $\tilde{\phi} = \rho^{1/4} \phi \rho^{1/4}$. Replacing $\rho^{1/4}$ by $\rho^{1/2}$ scales the
  right-hand side homogeneously by $\rho^{1/2}$ relative to the left-hand side.
- **Counterexample (`Papers.arxiv_2510_07267.commutator_decomposition_half_pow_counterexample`)**:
  On $n = 1$ qubit (`Fin 2`) with $H = 0$, $\beta = 0$ (so $\rho = \tfrac{1}{2} I_2$),
  $\tilde{\omega} = 0$, $S = X$, and $\phi = Z$, the left-hand side
  $\|[S(0), \phi]\|_\rho^2$ equals $4$, whereas the right-hand side evaluated at
  $\rho^{1/2} \phi \rho^{1/2} = \tfrac{1}{2} Z$ equals $2 \ne 4$.
- **Amended formalization**: `Papers.arxiv_2510_07267.prop_commutator_decomposition` proves the
  exact commutator identity with $\tilde{\phi} = \rho^{1/4} \phi \rho^{1/4}$.

### 2. Degree constraint in Proposition 5.1, Proposition 5.9, and Claim 5.10 (`absence_of_long_arithmetic_progression.tex:31-33`)

- **Compiled source statement**: `absence_of_long_arithmetic_progression.tex`
  (lines 31–33, Proposition 5.1, together with its helper Proposition 5.9 and inductive Claim 5.10)
  quantifies over arbitrary $k \in \mathbb{N}$ without constraining $k$ relative to the number of
  qubits $n$.
- **Mathematical analysis**: The inductive argument in `absence_of_long_arithmetic_progression.tex:128-140`
  explicitly assumes $k \ge 1$ and produces an element of $\binom{[n] \setminus \{i^*\}}{k}$ inside
  the odd-$k$ step (line 137), which requires $k \le n - 1$, i.e., $1 \le k < n$. Outside $1 \le k < n$,
  the statement also holds when $n < 2$ (where $|\operatorname{spec}(H)| \le 2$) or $(n, k) = (2, 2)$,
  but fails at $(n = 2, k = 0)$, $(n = 2, k = 3)$ ($k > n$), and $(n = 3, k = 3)$ ($k = n \ge 3$).
- **Counterexamples**:
  - `Papers.arxiv_2510_07267.genericHigherOrder_counterexample_k_zero` ($n = 2, k = 0$,
    $H_0 = X_0 + 2 X_1$): for every coupling $A_{\emptyset} \in \mathbb{R}$, $\operatorname{spec}(H)$
    contains the proper $3$-AP $(A_\emptyset - 3, A_\emptyset - 1, A_\emptyset + 1)$.
  - `Papers.arxiv_2510_07267.genericHigherOrder_counterexample_k_gt_n` ($n = 2, k = 3$,
    $H_0 = X_0 + 2 X_1$): the sum over $\binom{[2]}{3} = \emptyset$ is empty, so $H = H_0$ has
    proper $3$-AP $(-3, -1, 1)$ everywhere on the $0$-dimensional parameter space (`volume = 1`).
  - `Papers.arxiv_2510_07267.genericHigherOrder_counterexample_k_eq_n` ($n = 3, k = 3$,
    $H_0 = -X_0 - 2 X_1$): for every $a \in \mathbb{R}$, $H = H_0 + a X_0 X_1 X_2$ has the $8$
    eigenvalues $\{a \pm 3, a \pm 1, -a \pm 3, -a \pm 1\}$ (each of multiplicity $1$ for generic $a$),
    forming the proper $3$-AP $(a - 3, a - 1, a + 1)$ everywhere.
- **Amended formalization**: `Papers.arxiv_2510_07267.thm_generic_higher_order_term` (Proposition 5.1)
  and `Papers.arxiv_2510_07267.prop_generic_higher_order_helper` (Proposition 5.9) establish the
  sharp result under the exact condition `n < 2 ∨ (1 ≤ k ∧ k < n) ∨ (n = 2 ∧ k = 2)`, and
  `Papers.arxiv_2510_07267.claim_higher_order_prod_eq` (Claim 5.10) shares the corresponding
  repaired hypothesis `(1 ≤ k ∧ k < n) ∨ (n = 2 ∧ k = 2)`.

### 3. Odd-prime hypothesis in Proposition 5.6 (`absence_of_long_arithmetic_progression.tex:55-60`)

- **Compiled source statement**: `absence_of_long_arithmetic_progression.tex`
  (lines 55–60, Proposition 5.6) states the perturbation result for an arbitrary qubit
  count $n$ without repeating the odd-prime condition of Proposition 5.5 (`absence_of_long_arithmetic_progression.tex:52`).
- **Mathematical analysis**: The proof at `absence_of_long_arithmetic_progression.tex:205-207` reduces
  directly to Proposition 5.5, which holds for odd primes $n \ge 3$. For $n = 1$, $X_0 Y_0 = i Z_0$ makes
  the XY term skew-Hermitian (`Papers.arxiv_2510_07267.not_oneDimXYZHamiltonian_isHermitian_one`);
  for even $n = 2$ and $H_0 = 0$, particle-hole and site-swap symmetries enforce exact spectral
  degeneracies and $3$-term arithmetic progressions for all $(J, h) \in \mathbb{R}^2$.
- **Counterexample (`Papers.arxiv_2510_07267.oneDimXYZ_perturbation_even_counterexample`)**:
  For $n = 2$ and $H_0 = 0$, the Hamiltonian $H(J, h) = J(X_0 Y_1 + X_1 Y_0) + h(Z_0 + Z_1)$ has
  spectrum multiset $\{-2\sqrt{J^2 + h^2}, 0, 0, +2\sqrt{J^2 + h^2}\}$ for every $(J, h) \in \mathbb{R}^2$:
  every parameter pair has a repeated eigenvalue $0$ (violating simple spectrum) and a multiset $3$-AP,
  and every $(J, h) \ne (0, 0)$ has a proper $3$-AP, so the bad parameter set has full (infinite)
  Lebesgue measure on $\mathbb{R}^2$.
- **Amended formalization**: `Papers.arxiv_2510_07267.thm_perturbation_by_1D_XYZ` proves the
  measure-zero theorem for all odd prime $n$ (`Nat.Prime n ∧ Odd n`) and all Hermitian $H_0$.

## Source & Attribution

- **Title**: *On quantum to classical comparison for Davies generators*
- **Author(s)**: Joao Basso, Shirshendu Ganguly, Alistair Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong
- **Copyright**: Copyright © 2025 Joao Basso, Shirshendu Ganguly, Alistair Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07267 (`arXiv:2510.07267v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific declarations live in `namespace Papers.arxiv_2510_07267`,
  exported via `Papers/arxiv_2510_07267.lean`.
- **Shared library addition**: `PaperLib/Analysis/Matrix/SimultaneousHermitianDiag.lean` proves
  simultaneous unitary diagonalization of pairwise commuting families of Hermitian matrices over
  `[RCLike 𝕜]`, used in `Prelim.lean` and `ClassicalChain.lean`.
- **Formalization notes**: Three repairable discrepancies were identified in `arXiv:2510.07267v1`
  (Proposition 3.2, Proposition 5.1 / Proposition 5.9 / Claim 5.10, and Proposition 5.6).
  For each item, the formalization provides verified counterexample theorem(s) under standard Lean
  axioms together with the sharp amended statement and all downstream proofs; see
  `## Formalization Notes`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2510_07267/Defs.lean` | Core definitions: spectral projectors $\Pi_\lambda$, Bohr subspaces $V_\omega$ (Definition 1.2), Davies generators $\mathcal{L}$ (Definition 1.1), Gibbs powers $\rho^m$, KMS inner product, variance, Dirichlet form, spectral gaps, classical Markov chains (Definition 1.3), and proper/multiset arithmetic progressions (Definition 1.5). |
| `Papers/arxiv_2510_07267/Prelim.lean` | Section 2 (`prelim.tex`): eigenvalue multiplicities of $AB$ and $BA$ (Proposition 2.1), spectral projector and Gibbs-state identities (Proposition 2.7), Bohr subspace algebra (Propositions 2.2–2.4, 2.8), KMS symmetry, divergence form of $\mathcal{E}_{\mathcal{L}}$ (Proposition 2.9), orthogonal decomposition across $V_\omega$ (Propositions 2.5–2.6), reduction to Hermitian observables (Propositions 2.10–2.12), and irrelevance of the coherent term $i[H, f]$ (Proposition 2.14). |
| `Papers/arxiv_2510_07267/ComparisonBase.lean` | Section 3 part 1 (`general_comparison_theorem.tex:5-154`): commutator decomposition (Proposition 3.2, plus Note 1 counterexample), trace inequality (Proposition 3.3), Hermitianizations $g, h$, and Dirichlet form comparison (Theorem 3.1). |
| `Papers/arxiv_2510_07267/Comparison.lean` | Section 3 part 2 (`general_comparison_theorem.tex:155-361`, `intro.tex:163-176`): variance comparison (Theorem 3.4, Lemma 3.5), subspace gap comparison (Theorem 1.7), and the general spectral gap comparison theorem (Theorem 1.6). |
| `Papers/arxiv_2510_07267/ClassicalChain.lean` | Section 4 part 1 (`spectral_gap_in_V0_vs_classical_chain.tex:5-77`, `intro.tex:142-144, 188-213`): eigenbasis matrix units, identification of $\mathcal{L}|_{V_0}$ with classical reversible Markov chains (Proposition 4.1), attainment of $\lambda_{\mathcal{L},0}$ by an optimal eigenbasis (Proposition 1.8), nondegenerate case (Proposition 1.4), and quantum-to-classical gap comparison (Theorem 1.9). |
| `Papers/arxiv_2510_07267/ClassicalAndCheeger.lean` | Section 4 part 2 & Appendix (`spectral_gap_in_V0_vs_classical_chain.tex:79-130`, `appendix.tex`, `intro.tex:222-227, 242-247, 340-345`): discrete coarea lemma (Claim A.1), generalized Cheeger inequality (Proposition 4.2), commuting projection witness (Corollary 1.10), 1D-orbit / simple-Bohr extension of Temme's bound (Proposition 1.15), and generic transverse-field spectral-gap comparison (Corollary 1.12). |
| `Papers/arxiv_2510_07267/GenericAPBase.lean` | Shared multi-qubit Pauli/tensor operators, real-analyticity of 3-AP and repeated-eigenvalue discriminants on affine Hermitian families, Mityagin measure-zero criteria, and $\mathbb{Z}$-linearly independent real tuples. |
| `Papers/arxiv_2510_07267/GenericAP.lean` | Section 5 part 1 (`intro.tex:234-236`, `absence_of_long_arithmetic_progression.tex:31-44, 79-140`): generic absence of 3-APs and repeated eigenvalues for external fields (Theorem 1.11, Proposition 5.7), connected-graph quadratic interactions (Proposition 5.2, Proposition 5.8), Ising corollaries (Corollaries 5.3–5.4), and the sharp repaired $k$-local perturbation theorem (Proposition 5.1, Proposition 5.9, Claim 5.10) with Note 2 counterexamples. |
| `Papers/arxiv_2510_07267/OneDimXYSpectrumBase.lean` | 1D periodic XY+Z Hamiltonian, Jordan–Wigner Majorana operators, Fourier modes, and odd-prime cyclotomic $\mathbb{Z}$-linear independence of $\{\sin(2\pi k / p)\}_{k=1}^{(p-1)/2}$. |
| `Papers/arxiv_2510_07267/OneDimXYSpectrumModes.lean` | Bogoliubov fermionic annihilation operators, commuting Hermitian mode-parity involutions, odd-sector diagonalization, and mode-flip operators. |
| `Papers/arxiv_2510_07267/OneDimXYSpectrum.lean` | Exact eigenvalue multiset of the 1D periodic XY+Z chain for odd $n \neq 1$ (`oneDimXYZ_specMultiset_of_odd`). |
| `Papers/arxiv_2510_07267/OneDimXY.lean` | Section 5 part 2 (`absence_of_long_arithmetic_progression.tex:47-60, 169-207`): mode independence claim (Claim 5.11), pure 1D XY+Z measure-zero theorem (Proposition 5.5), repaired odd-prime perturbation theorem (Proposition 5.6), and $n = 2, H_0 = 0$ Note 3 counterexample. |

## Paper-to-Lean Statement Correspondence

| Source Reference (`arXiv:2510.07267v1`) | Lean Declaration(s) (`Papers.arxiv_2510_07267`) |
| --- | --- |
| Definition 1.1: Davies generator (`intro.tex:23-39`) | `IsDaviesSetup`, `daviesTerm`, `daviesGen` |
| Definition 1.2: $V_\omega$ subspaces (`intro.tex:83-87`) | `bohrProj`, `subspaceV` |
| Definition 1.3: Classical Markov generator (`intro.tex:113-139`) | `IsEigenbasisOf`, `classicalPi`, `classicalRate`, `classicalDirichlet`, `classicalVar`, `classicalSpectralGap` |
| Proposition 1.4 (`intro.tex:142-144`) | `prop_V0_eq_classical_of_hasSimpleSpectrum` |
| Definition 1.5: Arithmetic progression (`intro.tex:155-161`) | `HasMultisetAP`, `HasProperAP`, `HasAPWithStep` |
| Theorem 1.6 (`intro.tex:163-168`) | `thm_general_comparison_theorem`, `thm_general_comparison_theorem_multiset` |
| Theorem 1.7 (`intro.tex:170-176`) | `thm_compare_spectral_gap_Vomega_and_V0` |
| Proposition 1.8 (`intro.tex:188-197`, `spectral_gap_in_V0_vs_classical_chain.tex:5-12`) | `prop_classical_chain_V0` |
| Theorem 1.9 (`intro.tex:199-213`) | `thm_quantum_vs_classical_spectral_gap_comparison`, `thm_quantum_vs_classical_spectral_gap_comparison_of_hasSimpleSpectrum` |
| Corollary 1.10 (`intro.tex:222-227`) | `cor_cheeger`, `cor_cheeger_real` |
| Theorem 1.11 (`intro.tex:234-236`) | `thm_generic_transverse_field` |
| Corollary 1.12 (`intro.tex:242-247`) | `cor_generic_transverse_field` |
| Proposition 1.15 (`intro.tex:340-345`, `appendix.tex:6-41`) | `prop_simple_comparison_orbit_dim_one`, `prop_simple_comparison_of_hasSimpleBohrSpectrum` |
| Proposition 2.1 (`prelim.tex:15-18`) | `linearIndependent_mulVec_of_mul_eigenvectors`, `eigenvalue_multiplicities_AB_BA` |
| Proposition 2.2 (`prelim.tex:30-32`) | `mem_subspaceV_mul` |
| Proposition 2.3 (`prelim.tex:39-42`) | `trace_eq_zero_of_mem_subspaceV`, `kmsInner_eq_zero_of_mem_subspaceV` |
| Proposition 2.4 (`prelim.tex:49-51`) | `daviesGen_mem_subspaceV` |
| Proposition 2.5 (`prelim.tex:56-59`) | `spectralGap_eq_iInf_subspaceSpectralGap` |
| Proposition 2.6 (`prelim.tex:61-73`) | `sum_bohrProj_eq_self`, `dirichletForm_sum_bohrProj`, `qVar_sum_bohrProj` |
| Proposition 2.7 (`prelim.tex:99-102`) | `gibbsPow_mul_eq_smul_mul_gibbsPow` |
| Proposition 2.8 (`prelim.tex:112-114`) | `mem_subspaceV_zero_iff_commute` |
| Proposition 2.9 (`prelim.tex:126-140`) | `dirichletFormC_eq_sum_commutator_kmsNormSq`, `dirichletForm_eq_sum_commutator_kmsNormSq` |
| Proposition 2.10 (`prelim.tex:151-155`) | `subspaceSpectralGap_zero_eq_herm` |
| Proposition 2.11 (`prelim.tex:157-161`) | `dirichletForm_conjTranspose`, `qVar_conjTranspose` |
| Proposition 2.12 (`prelim.tex:201-207`) | `spectralGap_eq_hermSpectralGap` |
| Proposition 2.14 (`prelim.tex:218-230`) | `coherent_kmsInner_re_eq`, `coherent_kmsInner_eq_of_isHermitian` |
| Theorem 3.1 (`general_comparison_theorem.tex:9-16`) | `thm_comparison_of_dirichlet_forms` |
| Proposition 3.2 (`general_comparison_theorem.tex:18-24`) | `prop_commutator_decomposition` (repaired; counterexample `commutator_decomposition_half_pow_counterexample`, see `## Formalization Notes`) |
| Proposition 3.3 (`general_comparison_theorem.tex:44-49`) | `prop_crucial_trace_inequality` |
| Theorem 3.4 (`general_comparison_theorem.tex:155-159`) | `thm_comparison_of_variances` |
| Lemma 3.5 (`general_comparison_theorem.tex:323-326`) | `lem_alternative_comparison_of_variances` |
| Proposition 4.1 (`spectral_gap_in_V0_vs_classical_chain.tex:5-12`) | `subspaceHermSpectralGap_le_classicalSpectralGap`, `prop_classical_chain_V0` |
| Proposition 4.2 (`spectral_gap_in_V0_vs_classical_chain.tex:80-97`) | `prop_generalized_cheeger` |
| Claim A.1 (`appendix.tex:96-101`) | `claim_cheeger_helper` |
| Proposition 5.1 (`absence_of_long_arithmetic_progression.tex:31-33`) | `thm_generic_higher_order_term` (repaired; counterexamples `genericHigherOrder_counterexample_k_{zero,gt_n,eq_n}`, see `## Formalization Notes`) |
| Proposition 5.2 (`absence_of_long_arithmetic_progression.tex:35-37`) | `thm_generic_quadratic_term` |
| Corollaries 5.3–5.4: Ising models (`absence_of_long_arithmetic_progression.tex:39-44`) | `cor_ising_connected_graph`, `cor_ising_transverse_field` |
| Proposition 5.5 (`absence_of_long_arithmetic_progression.tex:47-53`) | `thm_1D_XYZ`, `oneDimXYZ_badSet_one_countable`, `oneDimXYZ_badSet_one_measure_zero` |
| Proposition 5.6 (`absence_of_long_arithmetic_progression.tex:55-60`) | `thm_perturbation_by_1D_XYZ` (repaired; counterexample `oneDimXYZ_perturbation_even_counterexample`, see `## Formalization Notes`) |
| Proposition 5.7 (`absence_of_long_arithmetic_progression.tex:79-81`) | `prop_generic_transverse_field_helper` |
| Proposition 5.8 (`absence_of_long_arithmetic_progression.tex:99-101`) | `prop_generic_quadratic_helper` |
| Proposition 5.9 & Claim 5.10 (`absence_of_long_arithmetic_progression.tex:120-131`) | `prop_generic_higher_order_helper`, `claim_higher_order_prod_eq` (repaired, see `## Formalization Notes`) |
| Claim 5.11 (`absence_of_long_arithmetic_progression.tex:169-171`) | `claim_one_dim_xy_z` |

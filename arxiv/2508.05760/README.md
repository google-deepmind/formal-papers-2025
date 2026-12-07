# Formalization of `arXiv:2508.05760v2` — *On the Maximum Spread of Non-Negative Matrices*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Susie Lu and John
Urschel, *On the Maximum Spread of Non-Negative Matrices* (`arXiv:2508.05760v2`,
`main.tex`). All paper-local declarations live strictly inside
`namespace Papers.arxiv_2508_05760`.

## Formalization Notes

Every mathematical inaccuracy in the compiled text of `main.tex`
(`arXiv:2508.05760v2`) is documented below with its exact source location, mathematical
counterexample, compiling Lean disproof under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and sharp amended Lean theorem.

---

### Note 1 — Omitted fractional exponent `max(θ, θ^{1/n})` in Lemma 8

1. **Source location**: `main.tex` (`arXiv:2508.05760v2`), lines 303–307 (Lemma 8, citing Golub & Van Loan [2013, Theorem 7.2.3]):
   $$\min_{\lambda \in \Lambda(A)} |\lambda - \mu| \le \|E\|_2 \sum_{k=0}^{n-1} \|N\|_2^k.$$
2. **Counterexample**: Golub & Van Loan (2013, Theorem 7.2.3) bounds the spectral distance by $\max\{\theta, \theta^{1/n}\}$ where $\theta = \|E\|_2 \sum_{k=0}^{n-1} \|N\|_2^k$ (equivalently $\min\{\delta, \delta^n\} \le \theta$), not by $\theta$ linearly. On $n = 2$, take the nilpotent Jordan block $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$ with trivial Schur unitary $U = I_2$, diagonal $D = 0$, and strictly upper-triangular $N = A$ ($\|N\|_2 = 1$), perturbed by $E = \bigl(\begin{smallmatrix} 0 & 0 \\ 1/16 & 0 \end{smallmatrix}\bigr)$ ($\|E\|_2 = 1/16$). Then $\mu = 1/4 \in \Lambda(A + E) = \{\pm 1/4\}$, so $\min_{\lambda \in \Lambda(A)} |\lambda - \mu| = 1/4 = 0.25$, whereas $\|E\|_2 \sum_{k=0}^{1} \|N\|_2^k = \frac{1}{16}(1 + 1) = \frac{1}{8} = 0.125 < 0.25$. (In the $n = 4$ case of Theorem 2 at lines 553–559, applying this unexponentiated bound with $4\gamma < 0.32 < 1$ omits the fourth root $(4\gamma)^{1/4} \approx 0.752$, which exceeds $(\sqrt{21} - (2 + \sqrt{3}))/2 \approx 0.425$; the formalization closes the $n = 4$ bound `< √21` unconditionally under standard Lean axioms via a direct rational Rayleigh estimate on the symmetric matrix $\hat{A}_{ij} = \min\{A_{ij}, A_{ji}\}$.)
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2508_05760.not_forall_schur_perturbation_linear_bound` in `Papers/arxiv_2508_05760/SmallMatricesAndPerturbation.lean` (building on `Matrix.henrici_linear_bound_fails_jordanTwo` in `PaperLib/Analysis/Matrix/HenriciPerturbation.lean`).
4. **Sharp amended theorem**: `Papers.arxiv_2508_05760.schur_perturbation_sInf_norm_sub_le` (with `max θ (θ ^ (1 / card n))`) and normal special case `Papers.arxiv_2508_05760.schur_perturbation_sInf_norm_sub_le_of_norm_eq_zero` in `Papers/arxiv_2508_05760/SmallMatricesAndPerturbation.lean` (from `Matrix.henrici_sInf_norm_sub_le` in `PaperLib/Analysis/Matrix/HenriciPerturbation.lean`).

---

### Note 2 — Missing transpose on the right permutation factor $P_\pi (\dots) P_\pi^\top$ in Theorems 1 and 2

1. **Source location**: `main.tex` (`arXiv:2508.05760v2`), line 180 (Theorem 1) and line 199 (Theorem 2):
   $$A = P_{\pi} \left(\begin{psmallmatrix} 1 & 1 & 1 \\ 1 & 1 & 1 \\ 1 & 1 & 0 \end{psmallmatrix} \otimes J_{\frac{n}{3}}\right) P_{\pi}.$$
2. **Counterexample**: Simultaneous row and column relabeling of a matrix $M$ by a permutation $\pi \in S_n$ is orthogonal conjugation $P_\pi M P_\pi^\top$, not $P_\pi M P_\pi$ (which coincides with $P_\pi M P_\pi^\top$ only when $\pi^2 = \mathrm{id}$). For $n = 3$ and the $3$-cycle $\sigma = (0\,1\,2) \in S_3$, the matrix $B = P_\sigma \bigl(\begin{smallmatrix} 1 & 1 & 1 \\ 1 & 1 & 1 \\ 1 & 1 & 0 \end{smallmatrix}\bigr) P_\sigma = \bigl(\begin{smallmatrix} 1 & 1 & 1 \\ 0 & 1 & 1 \\ 1 & 1 & 1 \end{smallmatrix}\bigr)$ is entrywise nonnegative with $\|B\|_{\max} = 1$, yet $B$ is not symmetric ($B_{01} = 1 \neq 0 = B_{10}$, violating Theorem 1's domain and Theorem 2(1)) and its eigenvalues are $0, \frac{3 - \sqrt{5}}{2}, \frac{3 + \sqrt{5}}{2}$, giving spread $\frac{3 + \sqrt{5}}{2} < 2\sqrt{3} = \frac{2 \cdot 3}{\sqrt{3}}\|B\|_{\max}$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2508_05760.erratum_missing_transpose_equality_false` in `Papers/arxiv_2508_05760/ErrataAndWitnesses.lean` (building on `Matrix.not_isSymm_and_spread_lt_permMatrix_mul_same` in `PaperLib/Combinatorics/SpectralGraph/SplitSpread.lean`).
4. **Sharp amended theorem**: `Papers.arxiv_2508_05760.maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff_of_norm_eq_one` and `Papers.arxiv_2508_05760.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_norm_eq_one` (using `σ.permMatrix ℝ * ... * (σ.permMatrix ℝ)ᵀ`) in `Papers/arxiv_2508_05760/DirectedSpreadTheorem.lean`.

---

### Note 3 — Unnormalized `A = 0` and positive scaling `‖A‖_max ≠ 1` in the equality clauses of Theorems 1 and 2

1. **Source location**: `main.tex` (`arXiv:2508.05760v2`), lines 178–180 (Theorem 1) and lines 197–199 (Theorem 2): the homogeneous upper bound $\mathrm{diam}(\Lambda(A)) \le \frac{2n}{\sqrt{3}}\|A\|_{\max}$ is stated for arbitrary non-negative $A$, while the equality characterization omits the scalar factor $\|A\|_{\max}$ and the degenerate case $A = 0$.
2. **Counterexamples**:
   - **(a) Zero matrix**: For $n = 1$ (where $3 \nmid n$), $A = 0_{1 \times 1}$ is symmetric and non-negative with $\mathrm{diam}(\Lambda(0)) = 0 = \frac{2 \cdot 1}{\sqrt{3}}\|0\|_{\max}$, yet $n \not\equiv 0 \pmod{3}$.
   - **(b) Positive scaling $\|A\|_{\max} \neq 1$**: For $n = 3$, $A = 2 \bigl(\begin{smallmatrix} 1 & 1 & 1 \\ 1 & 1 & 1 \\ 1 & 1 & 0 \end{smallmatrix}\bigr)$ is symmetric and non-negative with $\|A\|_{\max} = 2$ and $\mathrm{diam}(\Lambda(A)) = 4\sqrt{3} = \frac{2 \cdot 3}{\sqrt{3}}\|A\|_{\max}$, yet its entries lie in $\{0, 2\}$, so it cannot equal any $(0, 1)$-matrix $P_\pi (B_3 \otimes J_1) P_\pi^\top$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2508_05760.erratum_zero_matrix_equality_not_dvd_three` and `Papers.arxiv_2508_05760.erratum_scaled_matrix_equality_not_zero_one` in `Papers/arxiv_2508_05760/ErrataAndWitnesses.lean`.
4. **Sharp amended theorems**:
   - Nonzero homogeneous form (`A ≠ 0` with `‖A‖ • ...`): `Papers.arxiv_2508_05760.maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff_of_ne_zero` and `Papers.arxiv_2508_05760.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_ne_zero`;
   - Unit-norm form (`1 ≤ n`, `‖A‖ = 1`): `Papers.arxiv_2508_05760.maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff_of_norm_eq_one` and `Papers.arxiv_2508_05760.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_norm_eq_one`;
   - Unconditional disjunction (`A = 0 ∨ ...`): `Papers.arxiv_2508_05760.maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff` and `Papers.arxiv_2508_05760.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg` in `Papers/arxiv_2508_05760/DirectedSpreadTheorem.lean`.

---

### Note 4 — Omitted `n > 1` (`2 ≤ n`) condition in Theorem 1(1)

1. **Source location**: `main.tex` (`arXiv:2508.05760v2`), line 182 (Theorem 1, item 1):
   "Any matrix $A$ that maximizes $(\lambda_1(A) - \lambda_n(A))$ over all $n \times n$ symmetric non-negative matrices with $\|A\|_{\max} = 1$ is a $(0,1)$ matrix and has spread at least $2n/\sqrt{3} - 1/(2\sqrt{3}n)$."
2. **Counterexample**: At $n = 1$ (unlike item 2 on line 183, which explicitly restricts to $n > 1$), the unique $1 \times 1$ symmetric non-negative matrix with $\|A\|_{\max} = 1$ is $A = (1)$. Its spread is $\lambda_1(A) - \lambda_1(A) = 0$, whereas $\frac{2(1)}{\sqrt{3}} - \frac{1}{2\sqrt{3}(1)} = \frac{\sqrt{3}}{2} > 0$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2508_05760.erratum_symm_lower_bound_fails_fin_one` in `Papers/arxiv_2508_05760/ErrataAndWitnesses.lean` (building on `Matrix.not_lower_bound_fin_one` in `PaperLib/Combinatorics/SpectralGraph/SplitSpread.lean`).
4. **Sharp amended theorem**: `Papers.arxiv_2508_05760.symm_spread_maximizer_zero_one_and_lower_bound` in `Papers/arxiv_2508_05760/DirectedSpreadTheorem.lean` (proving `(0, 1)`-rigidity for all $n$ and the lower bound $2n/\sqrt{3} - 1/(2\sqrt{3}n)$ for all $n \ge 2$).

---

### Note 5 — Scale invariance of `diam(Λ(A)) / ‖A‖_max` in Theorem 2(2)

1. **Source location**: `main.tex` (`arXiv:2508.05760v2`), lines 201–202 (Theorem 2, item 2): unlike Theorem 1(2) (which fixes $\|A\|_{\max} = 1$), Theorem 2(2) maximizes the scale-invariant ratio $\mathrm{diam}(\Lambda(A)) / \|A\|_{\max}$ over zero-diagonal non-negative matrices while concluding that the maximizer is literally the $(0, 1)$ adjacency matrix of $K_{\lfloor 2n/3 \rfloor} \vee \overline{K}_{\lceil n/3 \rceil}$ (up to vertex relabeling).
2. **Counterexample**: Because $\mathrm{diam}(\Lambda(c A)) / \|c A\|_{\max} = \mathrm{diam}(\Lambda(A)) / \|A\|_{\max}$ for every scalar $c > 0$, multiplying any unit-norm maximizer $A_0$ ($n \ge 2$) by $c = 2$ produces $2 A_0$, which also maximizes $\mathrm{diam}(\Lambda(M)) / \|M\|_{\max}$ over zero-diagonal nonzero non-negative matrices while having $\|2 A_0\|_{\max} = 2 \neq 1$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2508_05760.erratum_zeroDiag_ratio_maximizer_scaled` in `Papers/arxiv_2508_05760/ErrataAndWitnesses.lean`.
4. **Sharp amended theorems**: Both the unit-norm characterization `Papers.arxiv_2508_05760.exists_forall_isMaxOn_zeroDiag_unit_nonneg_iff` (`‖A‖ = 1`) and the scale-homogeneous ratio characterization `Papers.arxiv_2508_05760.exists_forall_isMaxOn_zeroDiag_nonneg_ratio_iff` (`A ≠ 0` with `A = ‖A‖ • (P_σ A(K_{⌊2n/3⌋} ∨ K̄_{⌈n/3⌉}) P_σᵀ)`), together with the loopless digraph characterization `Papers.arxiv_2508_05760.exists_forall_loopless_digraphSpread_max_iff`, in `Papers/arxiv_2508_05760/DirectedSpreadTheorem.lean`.

## Source & Attribution

- **Title**: *On the Maximum Spread of Non-Negative Matrices*
- **Author(s)**: Susie Lu, John Urschel
- **Copyright**: Copyright © 2025 Susie Lu, John Urschel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.05760 (`arXiv:2508.05760v2`); arXiv math.CO (2025); published version DOI: https://doi.org/10.1016/j.laa.2025.11.012
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Shared `PaperLib` Foundations Imported
- `PaperLib.Analysis.Matrix.SpectralSpread`: complex and real matrix spectral spread
  (`Matrix.spectralSpread`, `Matrix.realSpectralSpread`), Mirsky's symmetric formula
  `λ_max - λ_min`, entrywise Lipschitz continuity on the symmetric cone, Bendixson's real-part
  enclosure via `Matrix.symmPart`, Constantine's lower bound `-(|n| / 2) * c`, and Minc's Perron
  root monotonicity and Rayleigh entry-sum bound.
- `PaperLib.Analysis.Matrix.HenriciPerturbation`: Henrici's Schur eigenvalue perturbation bounds
  in `Matrix.Norms.L2Operator`, normal-matrix linear perturbation corollary, and `2 × 2` nilpotent
  Jordan fractional-exponent sharpness witness.
- `PaperLib.Combinatorics.Digraph.ExpanderMixing`: directed graph adjacency matrix `Digraph.adjMatrix`
  and `SimpleGraph.toDigraph`.
- `PaperLib.Combinatorics.SpectralGraph.SplitSpread`: undirected graph spread
  `SimpleGraph.graphSpread`, canonical split graph `SimpleGraph.splitCliqueIndepJoin`
  ($K_{\lfloor 2n/3 \rfloor} \vee \overline{K}_{\lceil n/3 \rceil}$) with exact spread and
  $(2n - 1)/\sqrt{3}$ lower bound, looped split matrices `Matrix.loopedSplitMatrix` and Kronecker
  blowups of `Matrix.breenBlockThree`, compactness, $(0, 1)$-rigidity of general and zero-diagonal
  symmetric nonnegative spread maximizers, constructive $2n/\sqrt{3} - 1/(2\sqrt{3}n)$ lower bound
  ($n \ge 2$), and $n \le 3$ unconditional upper bounds.
- `PaperLib.Combinatorics.SpectralGraph.MaximumSpread`: canonical pillar module registering
  Breen–Riasanovsky–Tait–Urschel (2022) Theorems 1.3 and 1.1 and deriving Corollary 1.4.

### Paper Modules (`Papers/arxiv_2508_05760/`)
- `Papers/arxiv_2508_05760/NonrealEigenvalueBounds.lean`: symmetrized minimum matrix
  `minTranspose` ($\hat{A}$), slack functional `spreadSlackGamma` ($\gamma(A)$), Lemma 3
  (Eqs. (1)–(5)), Corollary 4, explicit 1-to-1 recalls of Lemma 5 and Lemma 6,
  $n = 2$ real-spectrum rigidity, and Perron-to-non-real quadratic distance bound (standard Lean
  axioms).
- `Papers/arxiv_2508_05760/SmallMatricesAndPerturbation.lean`: Lemma 7,
  Lemma 8 (compiling $2 \times 2$ Jordan counterexample to the literal
  unexponentiated bound + sharp repaired Golub–Van Loan / Henrici bound), bivariate envelope
  `directedSpreadEnvelope` (Figure 1), numerical threshold comparisons, and the
  complete $n = 4$ rational Rayleigh contradiction (standard Lean axioms).
- `Papers/arxiv_2508_05760/NonsymmetricSuboptimality.lean`: digraph spread `digraphSpread`,
  Perron-to-non-real distance bounds (Eq. (6) and the $n = 4$ case `< √21`), and
  strict suboptimality of non-symmetric nonnegative matrices in both the general and zero-diagonal
  ($n \ge 76$) regimes (standard Lean axioms).
- `Papers/arxiv_2508_05760/DirectedSpreadTheorem.lean`: Theorem 1, Theorem 2
  (Directed Spread Theorem), and affirmative resolution of the
  Breen–Riasanovsky–Tait–Urschel (2022) digraph spread open problem.
- `Papers/arxiv_2508_05760/ErrataAndWitnesses.lean`: compiling disproofs for formalization notes 2–5
  (`## Formalization Notes`), the directed $3$-cycle witness (`directedCycleThree`), the unconditional `Fin 3`
  joint-hypothesis maximizer witness (`breenBlockThreeDigraph`,
  `fin_three_spread_maximizer_witness`), and the joint `Fin 6` witness (`directedCycleSix`,
  `fin_six_kronecker_and_nonsymm_digraph_witness`) (standard Lean axioms).
- `Papers/arxiv_2508_05760.lean`: top-level umbrella module exporting all paper declarations.

## Source-to-Lean Correspondence

All paper-local symbols below live in `namespace Papers.arxiv_2508_05760`.

| Source item (`main.tex`, `arXiv:2508.05760v2`) | Lean declaration(s) |
|:--- |:--- |
| Spectrum diameter / graph & digraph spread (lines 166–173) | `Matrix.spectralSpread`, `Matrix.realSpectralSpread`, `SimpleGraph.graphSpread`, `Papers.arxiv_2508_05760.digraphSpread`, `Papers.arxiv_2508_05760.digraphSpread_toDigraph`, `Matrix.IsSymm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue` |
| Theorem 1 (lines 177–185) | `Papers.arxiv_2508_05760.maxEigenvalue_sub_minEigenvalue_le_two_mul_card_div_sqrt_three`, `Papers.arxiv_2508_05760.realSpectralSpread_le_two_mul_card_div_sqrt_three_of_isSymm`, `Papers.arxiv_2508_05760.maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff_of_ne_zero`, `Papers.arxiv_2508_05760.maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff_of_norm_eq_one`, `Papers.arxiv_2508_05760.maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff`, `Papers.arxiv_2508_05760.symm_spread_maximizer_zero_one_and_lower_bound`, `Papers.arxiv_2508_05760.exists_forall_zeroDiag_symm_maximizer_and_lower_bound` |
| Digraph spread open problem (lines 188–194) | `Papers.arxiv_2508_05760.isSymmetric_of_isMaxOn_digraphSpread`, `Papers.arxiv_2508_05760.exists_forall_loopless_digraphSpread_max_iff` |
| Theorem 2 — Directed Spread Theorem (lines 196–202) | `Papers.arxiv_2508_05760.realSpectralSpread_le_two_mul_card_div_sqrt_three_of_nonneg`, `Papers.arxiv_2508_05760.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_ne_zero`, `Papers.arxiv_2508_05760.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_norm_eq_one`, `Papers.arxiv_2508_05760.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg`, `Papers.arxiv_2508_05760.isSymm_of_isMaxOn_nonneg_ratio`, `Papers.arxiv_2508_05760.isSymm_of_isMaxOn_unit_nonneg`, `Papers.arxiv_2508_05760.exists_forall_isMaxOn_zeroDiag_unit_nonneg_iff`, `Papers.arxiv_2508_05760.exists_forall_isMaxOn_zeroDiag_nonneg_ratio_iff` |
| Lemma 3 (lines 208–265, Eqs. (1)–(5)) | `Papers.arxiv_2508_05760.minTranspose`, `Papers.arxiv_2508_05760.spreadSlackGamma`, `Papers.arxiv_2508_05760.spreadSlackGamma_nonneg`, `Papers.arxiv_2508_05760.sum_sq_entries_eq_of_spreadSlackGamma`, `Papers.arxiv_2508_05760.sum_minTranspose_le_card_mul_perronRoot`, `Papers.arxiv_2508_05760.sum_norm_sq_remRoots_le_of_mem_spectrum_of_im_ne_zero`, `Papers.arxiv_2508_05760.norm_sq_le_min_of_mem_spectrum_of_im_ne_zero`, `Papers.arxiv_2508_05760.re_sq_le_min_of_mem_spectrum_of_im_ne_zero`, `Papers.arxiv_2508_05760.nonreal_eigenvalue_norm_sq_and_re_sq_bounds` |
| Corollary 4 (lines 269–282) | `Papers.arxiv_2508_05760.norm_le_card_div_two_of_mem_spectrum_of_im_ne_zero`, `Papers.arxiv_2508_05760.abs_re_le_of_mem_spectrum_of_im_ne_zero`, `Papers.arxiv_2508_05760.nonreal_eigenvalue_norm_and_abs_re_bounds` |
| Lemma 5 — Bendixson's inequality (lines 286–289) | `Papers.arxiv_2508_05760.bendixson_re_mem_Icc`, `Papers.arxiv_2508_05760.abs_re_sub_re_le_realSpectralSpread_symmPart` |
| Lemma 6 (lines 292–297) | `Papers.arxiv_2508_05760.neg_card_div_two_le_re_of_mem_spectrum_of_norm_le_one` |
| Lemma 7 (lines 299–301) | `Papers.arxiv_2508_05760.smallSpreadMat2`–`smallSpreadMat5`, `Papers.arxiv_2508_05760.realSpectralSpread_smallSpreadMat2`–`realSpectralSpread_smallSpreadMat5`, `Papers.arxiv_2508_05760.realSpectralSpread_small_matrices` |
| Lemma 8 (lines 303–307) | `Papers.arxiv_2508_05760.schur_perturbation_sInf_norm_sub_le`, `Papers.arxiv_2508_05760.schur_perturbation_sInf_norm_sub_le_of_norm_eq_zero`, and disproof `Papers.arxiv_2508_05760.not_forall_schur_perturbation_linear_bound` (`## Formalization Notes` #1) |
| Proof of Theorem 2: Figure 1, Eq. (6), & $n = 4$ case (lines 320–560) | `Papers.arxiv_2508_05760.directedSpreadEnvelope`, `Papers.arxiv_2508_05760.directedSpreadEnvelope_zero_lt`, `Papers.arxiv_2508_05760.directedSpreadEnvelope_one_div_two_hundred_lt`, `Papers.arxiv_2508_05760.mem_Icc_of_twenty_one_div_sixteen_le_directedSpreadEnvelope_zero`, `Papers.arxiv_2508_05760.not_gamma_lt_two_div_twenty_five_of_perronRoot_mem_fin_four`, `Papers.arxiv_2508_05760.norm_perronRoot_sub_lt_of_im_ne_zero`, `Papers.arxiv_2508_05760.norm_perronRoot_sub_lt_sqrt_twenty_one_fin_four`, `Papers.arxiv_2508_05760.exists_symmUnitNonnegSet_gt_of_not_isSymm`, `Papers.arxiv_2508_05760.exists_zeroDiagSymmUnitNonnegSet_gt_of_not_isSymm` |

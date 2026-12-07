# Isotropy Groups of Orthogonal Similarity on Skew-Symmetric and Complex Orthogonal Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tadej Starčić, *Isotropy groups of the action of orthogonal similarity on
skew-symmetric and on complex orthogonal matrices* (`arXiv:2512.14871v1`, December 16, 2025).

## Scope

All compiled definitions, constructions, propositions, lemmas, examples, remarks, main theorems,
and corollaries of `arXiv:2512.14871v1` are formalized inside `namespace Papers.arxiv_2512_14871`
with zero `sorry`s, using canonical `Mathlib` and `TauCeti` carriers (`Matrix.orthogonalGroup`,
`Matrix.specialOrthogonalGroup`, `Matrix.unitaryGroup`, `GL (Fin n) ℂ`, `SemidirectProduct`,
`NormedSpace.exp`, `TauCeti.GeneralLinear.coordinateHopfAlgebra`, `TauCeti.HopfIdeal`,
`TauCeti.Orthogonal.definingHopfIdeal`, `TauCeti.centralizerHopfIdeal`, and
`TauCeti.superdiagonalShift`).

Minor local discrepancies in the source preprint (eigenvalue exclusion for $\mathcal{O}_\lambda$,
off-diagonal dimension subscripts, conjugate-pair distinctness in Corollary 2.7, alternating-form
sign/recurrence slips in Sections 2–3, and the nilpotency index / non-constant-form diagonal
condition in Lemma 3.3) are documented with compiling genuine-carrier counterexamples and sharp
repairs under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Isotropy groups of the action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices*
- **Author(s)**: Tadej Starčič
- **Copyright**: Copyright © 2025 Tadej Starčič (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14871 (`arXiv:2512.14871v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every discrepancy noted below in `OrtogSimSkewSymmr_starcic7.tex` (`arXiv:2512.14871v1`) is minor and
locally repairable; all repaired statements and all downstream results are formally proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Eigenvalue exclusion for $\mathcal{O}_\lambda = e^{\mathcal{K}_\lambda}$ in Theorem 2.5(1) (`OrtogSimSkewSymmr_starcic7.tex:601`, `arXiv:2512.14871v1`):**
   The printed statement requires $\lambda \in \mathbb{C} \setminus \{k\pi\}_{k \in \mathbb{Z}}$ for $\mathcal{O}_\lambda := e^{\mathcal{K}_\lambda}$ to have $\Sigma_{\mathcal{O}_\lambda} = \Sigma_{\mathcal{K}_\lambda}$. However, the eigenvalues of $\mathcal{K}_\lambda$ are $\pm \lambda$, so $e^{\mathcal{K}_\lambda}$ has eigenvalues $e^{\pm \lambda}$, which coincide with $\pm 1$ precisely when $\lambda \in i\pi\mathbb{Z}$ (equivalently $e^\lambda = \pm 1$; see the commented-out line `% $e^{\lambda}\neq \pm 1$.` at `OrtogSimSkewSymmr_starcic7.tex:602`), not when $\lambda \in \pi\mathbb{Z}$. For $\lambda = i\pi \notin \pi\mathbb{Z}$, $e^{K_1(i\pi)} = -I_2$ has isotropy group $O_2(\mathbb{C}) \neq SO_2(\mathbb{C}) = \Sigma_{K_1(i\pi)}$, witnessed in `Papers.arxiv_2512_14871.errata_counterexample_thm_stabw1_imag_pi` (`RealIsotropy.lean`). The sharp hypothesis $e^\lambda \neq \pm 1$ (proved equivalent to $\lambda \notin i\pi\mathbb{Z}$ in `Papers.arxiv_2512_14871.exp_ne_one_and_neg_one_iff`) is used in `thm_stabw1_orth_conj`, `thm_stabw1_isotropy_eq`, `thm_stabw1_orth_mulEquiv`, `thm_stabw1_orth_dim`, and `thm_stabw1_krullDim`.

2. **Off-diagonal block dimension subscript in Theorem 2.5(1)–(2) and Lemma 3.1 `(3.3)` (`OrtogSimSkewSymmr_starcic7.tex:610,646,915,1322,1342`, `arXiv:2512.14871v1`):**
   Under the standing ordering $\alpha_1 > \dots > \alpha_N$, the double sums print $\sum_{s=1}^{r-1} \alpha_s m_r m_s$ (and $\sum_{s=1}^{r-1} \alpha_s \widetilde{m}_r \widetilde{m}_s$). For $s < r$ under $\alpha_1 > \dots > \alpha_N$, one has $\alpha_s > \alpha_r$, so the rectangular Toeplitz block parameter count is $b_{rs} = \min(\alpha_r, \alpha_s) = \alpha_r$, not $\alpha_s$. Counterexamples are proved in `Papers.arxiv_2512_14871.errata_counterexample_toeplitz_dim_subscript` (`RealIsotropy.lean`: for $\alpha = (3, 1)$ and $\mu = (1, 1)$, $\dim_{\mathbb{C}} \mathbb{T}^{\alpha,\mu} = 6 \neq 10$) and `Papers.arxiv_2512_14871.errata_counterexample_stabw2_dim_subscript` (`MainTheoremZero.lean`: for $\alpha = (3, 2)$ and $\mu = (1, 1)$, $\dim_{\mathbb{C}} \Sigma_{\mathcal{K}_0} = 9 \neq 11$). Replacing $\alpha_s$ with $\alpha_r$ in the $s < r$ inner sums yields $\sum_{r=1}^N m_r(\alpha_r m_r + 2 \sum_{s<r} \alpha_r m_s)$ in Theorem 2.5(1) and $\sum_{r=1}^N (\frac{1}{2}\widetilde{m}_r^2 \alpha_r + \sum_{s<r} \alpha_r \widetilde{m}_r \widetilde{m}_s) - \sum_{\alpha_r\text{ odd}} \frac{1}{2} m_r$ in Theorem 2.5(2) / `(3.3)`.

3. **Conjugate-pair distinctness in Corollary 2.7 (`OrtogSimSkewSymmr_starcic7.tex:696,723`, `arXiv:2512.14871v1`):**
   The printed statement assumes only that $\sigma_1, \dots, \sigma_N \in \mathbb{R} \setminus \{0\}$ are pairwise distinct (Part 1), and that $\varphi_1, \dots, \varphi_N \in \mathbb{R} \setminus \pi\mathbb{Z}$ are pairwise distinct (Part 2). Distinct parameters with $\sigma_i = -\sigma_j$ (Part 1) or $\cos\varphi_i = \cos\varphi_j$ (Part 2) produce identical conjugate eigenvalue pairs $\{\pm i\sigma_j\}$ or $\{e^{\pm i\varphi_j}\}$, enlarging the real isotropy group to a non-commutative group not isomorphic to $\prod_j U(m_j) \times O_M(\mathbb{R})$ (resp. $\prod_j U(m_j) \times O_{M_1}(\mathbb{R}) \times O_{M_2}(\mathbb{R})$). Counterexamples are proved in `Papers.arxiv_2512_14871.errata_counterexample_cor_stabr_skew_opposite_sign` ($\sigma = (1, -1)$) and `Papers.arxiv_2512_14871.errata_counterexample_cor_stabr_orth_period` ($\varphi = (\pi/2, -\pi/2)$) in `RealIsotropy.lean`. The sharp conditions $\sigma_i \neq \pm \sigma_j$ and $\cos\varphi_i \neq \cos\varphi_j$ for $i \neq j$ are used in `cor_stabr_skew`, `cor_stabr_skew_mulEquiv`, `cor_stabr_orth`, and `cor_stabr_orth_mulEquiv`.

4. **Alternating-form symmetry parity, solver recurrences, and worked examples in Sections 2–3 (`OrtogSimSkewSymmr_starcic7.tex:488,504-505,519,537,541,549,864,874-901,1174,1277,1305,1388,1407-1413`, `arXiv:2512.14871v1`):**
   - *Condition (II), Example 2.3, and Lemma 3.1(b) parity of $Z_j^r$ (`L488,504-505,864,1305`):* Since $(B_0^r)^T = (-1)^{\alpha_r - 1} B_0^r$, the free parameter $Z_j^r$ ($1 \le j < \alpha_r$) satisfies $(Z_j^r)^T = (-1)^{\alpha_r + j} Z_j^r$, rather than the printed $(-1)^{j+1} Z_j^r$ (which only matches odd $\alpha_r$). Repaired in `BlockEquation.lean` (`lemma_eqT_iff`, `condition_II_diagRemainder_congr`) and `UnipotentGenerators.lean` (`toeplitzUnipotentAsZ_solves_altForm`).
   - *Example 2.4 unipotent generators `(2.11)`–`(2.12)` (`L519,537,541,549`):* For $p < t$ ($\alpha_t < \alpha_p$), $F$ has dimensions $m_t \times m_p$ (not $m_p \times m_t$); the $(p, t)$ superdiagonal entry is $(-1)^{k+1} B_p^{-1} F^T B_t$ (not $-B_p^{-1} F^T B_p$); and the diagonal blocks $V_j^p, V_j^t$ are supported on $j = n(2k + \alpha_p - \alpha_t)$ (the source prints $\beta$ and $\alpha_t - \beta$) with alternating sign $(-1)^{nk}$. Repaired and verified in `ToeplitzDefs.lean` (`toeplitzUnipotentH`) and `UnipotentGenerators.lean` (`toeplitzUnipotentH_solves_altForm`, `example_2_4_exXC`).
   - *Lemma 3.1 algorithm and proof identities (`L874-901,1174,1277`):* In $\xi_n^{rs}$ (`L876,880`), $B^k$ is $B^r$ and the $s > r$ boundary term is absent for $n = 0$ ($\xi_0^{rs} = 0$); in $A_j^{rr}$ (`L889`), the inhomogeneous term $+C_j^r$ from `(3.16)` (`L1291`) is present; in $A_j^{r(r+p)}$ (`L897`), the leading factor is $-A_0^{rr} (C_0^r)^{-1}$ (consistent with `L1302`); and in `(3.12)`/`(3.15)` (`L892,899,1174,1277`), $k < r$ summands carry $(-1)^{\alpha_k - \alpha_r}$. Repaired and proved bijectively in `BlockEquationAlg.lean` and `BlockEquation.lean`.
   - *Example 3.2 explicit formulas (`L1388,1407-1413`):* The $(1, 2)$ block of $(\mathcal{F}\mathcal{X}^T\mathcal{F})(\mathcal{B}\mathcal{X})$ includes $+P^T P$, yielding $M = -A_1 J^{-1} P^T A_2$, $B_1 = -\frac{1}{2} A_1 J^{-1} P^T P + A_1 J^{-1} Z_1$ ($Z_1$ skew-symmetric), $B_2 = \frac{1}{2} A_2 M^T J M + A_2 Z_2$ ($Z_2$ symmetric), $N = A_1 J^{-1}(B_1^T J M - P^T B_2 + Q^T A_2)$, and $C_1 = \frac{1}{2} A_1 J^{-1}(B_1^T J B_1 - P^T Q + Q^T P) + A_1 J^{-1} Z_3$ ($Z_3$ symmetric, printed as $Z_2$). Repaired and proved as an equivalence in `Papers.arxiv_2512_14871.example_3_2_iff` (`BlockEquation.lean`).

5. **Semidirect-product diagonal subgroup and unipotent nilpotency bound in Lemma 3.3 (`OrtogSimSkewSymmr_starcic7.tex:1425-1435`, `arXiv:2512.14871v1`):**
   - *Non-constant $\mathcal{B}$ and diagonal-closure hypothesis (`hclosed`):* For a general alternating form $\mathcal{B}$ with nonzero higher coefficients $B_j^r$ ($j \ge 1$), a block-diagonal matrix $\mathcal{Q} = \bigoplus_r \bigoplus_{j=1}^{\alpha_r} Q_r$ satisfying only $Q_r^T B_0^r Q_r = B_0^r$ need not preserve $B_j^r$ and need not lie in $\mathbb{X}$ (witnessed in `Papers.arxiv_2512_14871.errata_counterexample_lemauni_diag_nonconstant` in `UnipotentSubgroups.lean`). Moreover, even if $\mathbb{O}$ is restricted to matrices preserving all $B_j^r$, that alone does not guarantee $\mathcal{X} \in \mathbb{O} \cdot \mathbb{V}$ when the diagonal block $A_0^{rr}$ of some $\mathcal{X} \in \mathbb{X}$ satisfies $(A_0^{rr})^T B_0^r A_0^{rr} = B_0^r$ but fails to preserve $B_j^r$ ($j \ge 1$). Consequently, `altFormSemidirectProductEquiv_of_diagClosed` explicitly assumes the diagonal-closure hypothesis `hclosed` (requiring that the diagonal part $\bigoplus_r \bigoplus_{j=1}^{\alpha_r} A_0^{rr}$ of every $\mathcal{X} \in \mathbb{X}$ preserves all $B_j^r$ and thus lies in $\mathbb{O}$). For every constant alternating form $\mathcal{B} = \bigoplus_r \bigoplus_j (-1)^j B_0^r$ (as in Theorem 2.5(2)), `hclosed` holds automatically and $Q_r^T B_0^r Q_r = B_0^r$ suffices, giving $\mathbb{X} = \mathbb{O} \ltimes \mathbb{V}$ unconditionally in `altFormSemidirectProductEquiv`.
   - *Unipotent nilpotency index:* Lemma 3.3 states that $\mathbb{V}$ is unipotent of order at most $\alpha_1 - 1$, whereas off-diagonal rectangular Toeplitz blocks allow $(\mathcal{V} - I)^{\alpha_1} \neq 0$ (witnessed for $\alpha = (2, 1)$, $\mu = (2, 1)$ in `Papers.arxiv_2512_14871.errata_counterexample_lemauni_unipotent_order` in `UnipotentSubgroups.lean`). The sharp nilpotency bound $(\mathcal{V} - I)^{2\alpha_1 - 1} = 0$ is proved in `Papers.arxiv_2512_14871.pow_two_mul_alphaZero_sub_one_eq_zero_of_mem_altFormUnipotentSubgroup`.

## Result Correspondence

| Paper Item | Source Reference | Lean Declaration(s) |
| --- | --- | --- |
| Proposition 2.1(1)–(2) | Proposition 2.1 (`L372–401`) | `prop_stabs11_skew`, `prop_stabs11_orth`, `mem_isotropySubgroup_skewCanonicalPair_one_iff`, `mem_isotropySubgroup_rotBlock_iff` (`TransitionAndGeneric.lean`) |
| Proposition 2.2 | Proposition 2.2 (`L463–467`) | `toeplitzBlockGroup`, `toeplitzUnipotentSubgroup_normal`, `toeplitzSemidirectProductEquiv`, `finrank_blockUpperToeplitzSubmodule` (`SylvesterBlocks.lean`) |
| Conditions (I)–(III) | Conditions (I)–(III) (`L474–493`) | `condition_I_diagZero`, `condition_II_diagRemainder_congr`, `condition_III_upperBlocks_unique` (`BlockEquation.lean`), `thm_stabw2_conditions_I_II_III` (`MainTheoremZero.lean`) |
| Example 2.3 | Example 2.3, `(2.10)` (`L502–514`) | `toeplitzUnipotentAsZ_solves_altForm`, `eq_toeplitzUnipotentAsZ_of_blockDiag_unitriangular` (`UnipotentGenerators.lean`) |
| Example 2.4 | Example 2.4, `(2.11)–(2.13)` (`L518–578`) | `catalanUnipotentCoeff_eq_catalan`, `toeplitzUnipotentH_solves_altForm`, `example_2_4_exXC` (`UnipotentGenerators.lean`) |
| Theorem 2.5(1) | Theorem 2.5(1) (`L600–611`) | `thm_stabw1_skew_conj`, `thm_stabw1_orth_conj`, `thm_stabw1_isotropy_eq`, `thm_stabw1_skew_mulEquiv`, `thm_stabw1_orth_mulEquiv`, `thm_stabw1_skew_dim`, `thm_stabw1_orth_dim`, `thm_stabw1_krullDim` (`MainTheoremNonzero.lean`) |
| Theorem 2.5(2) | Theorem 2.5(2) (`L613–654`) | `thm_stabw2_skew_conj`, `thm_stabw2_orth_conj`, `thm_stabw2_isotropy_eq`, `thm_stabw2_conditions_I_II_III`, `thm_stabw2_skew_semidirectProductEquiv`, `thm_stabw2_orth_semidirectProductEquiv`, `thm_stabw2_diag_characterization`, `thm_stabw2_unipotent_generators`, `thm_stabw2_skew_dim`, `thm_stabw2_orth_dim`, `thm_stabw2_krullDim` (`MainTheoremZero.lean`) |
| Remark 2.6(i)–(ii) | Remark 2.6 (`L659–670`) | `remark_OpI_zero_psi` (`MainTheoremZero.lean`), `remark_OpI_orbit_codim` (`MainTheoremNonzero.lean`) |
| Corollary 2.7(1)–(2) | Corollary 2.7 (`L686–745`) | `cor_stabr_skew`, `cor_stabr_skew_mulEquiv`, `cor_stabr_orth`, `cor_stabr_orth_mulEquiv` (`RealIsotropy.lean`) |
| Lemma 3.1 & `(3.3)` | Lemma 3.1, `(3.3)` (`L821–920`) | `solveAltFormMatrix_solves`, `lemma_eqT_iff`, `solveAltFormMatrix_inj`, `finrank_altFormTangentSubmodule` (`BlockEquation.lean`) |
| Example 3.2 | Example 3.2 (`L1350–1414`) | `example_3_2_iff` (`BlockEquation.lean`) |
| Lemma 3.3 | Lemma 3.3 (`L1420–1435`) | `altFormSemidirectProductEquiv_of_diagClosed`, `altFormSemidirectProductEquiv`, `pow_two_mul_alphaZero_sub_one_eq_zero_of_mem_altFormUnipotentSubgroup` (`UnipotentSubgroups.lean`), `altFormUnipotentSubgroup_factorization_general`, `altFormUnipotentSubgroup_factorization_const` (`UnipotentDecomposition.lean`) |
| Proposition 4.1 | Proposition 4.1 (`L1466–1500`) | `sylvester_blockDiag_iff`, `sylvester_jordan_singleEigenvalue_iff` (`SylvesterBlocks.lean`) |
| Lemma 4.2 | Lemma 4.2 (`L1506–1509`) | `exp_jordanBlock_comm_iff`, `sylvester_exp_jordan_singleEigenvalue_iff` (`SylvesterBlocks.lean`) |
| Lemma 4.3 | Lemma 4.3 (`L1574–1615`) | `permOmegaDirectSum_conj_sylvester`, `sylvester_jordan_conj_iff_isBlockUpperToeplitz`, `sylvester_exp_jordan_conj_iff_isBlockUpperToeplitz` (`SylvesterBlocks.lean`) |

## Module Structure

- `Papers/arxiv_2512_14871.lean` — root umbrella exporting all modules below.
- `Papers/arxiv_2512_14871/Defs.lean` — isotropy subgroups, Lie-algebra tangent submodules, and block matrix builders.
- `Papers/arxiv_2512_14871/Blocks.lean` — Jordan blocks, skew-symmetric canonical blocks `K_m(λ)` and `L_{2m-1}`, and Sylvester transition matrices `E_α, F_α, P_α, R_α, S_α`.
- `Papers/arxiv_2512_14871/HopfDimension.lean` — algebraic isotropy Hopf ideal and equality of Krull dimension with Lie-algebra `finrank`.
- `Papers/arxiv_2512_14871/ToeplitzDefs.lean` — upper-triangular and alternating-Toeplitz builders, unipotent generators `(2.10)`–`(2.12)`, and permutation matrices.
- `Papers/arxiv_2512_14871/SylvesterBlocks.lean` — Proposition 4.1, Lemma 4.2, Lemma 4.3, and Proposition 2.2.
- `Papers/arxiv_2512_14871/TransitionAndGeneric.lean` — transition similarities, Gram identities, and Proposition 2.1.
- `Papers/arxiv_2512_14871/BlockEquationAlg.lean` — alternating-Toeplitz flip symmetry and fundamental block-row equations for Section 3.
- `Papers/arxiv_2512_14871/BlockEquation.lean` — Lemma 3.1 recursive solver, bijection, Conditions (I)–(III), tangent dimension `(3.3)`, and Example 3.2.
- `Papers/arxiv_2512_14871/UnipotentGenerators.lean` — Examples 2.3 and 2.4 (with Catalan convolution identities).
- `Papers/arxiv_2512_14871/UnipotentSubgroups.lean` — Lemma 3.3 semidirect product, sharp nilpotency bound `2α₁ - 1`, and counterexamples.
- `Papers/arxiv_2512_14871/UnipotentStep.lean` — single-cell left-elimination step preserving `𝕍`.
- `Papers/arxiv_2512_14871/UnipotentDecomposition.lean` — constructive unipotent factorization for general and constant-diagonal alternating forms.
- `Papers/arxiv_2512_14871/MainTheoremNonzero.lean` — Theorem 2.5(1) and Remark 2.6(ii).
- `Papers/arxiv_2512_14871/ZeroNormalForms.lean` — zero-eigenvalue normal forms, transition matrix `Ψ`, and Gram/orthogonality/tangent transfers.
- `Papers/arxiv_2512_14871/MainTheoremZero.lean` — Theorem 2.5(2), Remark 2.6(i), subscript counterexample, and joint non-vacuity witnesses (`nonvacuity_thm_stabw1_and_stabw2`, `nonvacuity_cor_stabr`).
- `Papers/arxiv_2512_14871/RealIsotropy.lean` — Corollary 2.7(1)–(2) and genuine-carrier counterexamples.

# Intrinsic Regularity in the Discrete Log-Sobolev Inequality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Justin Salez and Pierre Youssef, *Intrinsic regularity in the discrete log-Sobolev inequality* (`arXiv:2503.02793v1`).

## Formalization Notes

### 1. Two-State Deterministic Swap Chain Boundary Case ($d = 1$ with $|\mathbb{X}| = 2$)

- **Source Location**: `main.tex` (`arXiv:2503.02793v1`), Section 1, line 109:
  > *"Note that $d \ge 2$ unless $|\mathbb{X}| = 1$, in which case all results presented here become trivial."*
  This observation is implicitly relied upon in the $\log d$ upper bounds of Theorem 2 (Section 1), Theorem 3 (Section 1), Remark 1 (Section 1), Remark 3 (Section 1, with $\widehat{d}$), and Conjecture 1 (Section 1, eq. (12)), which require $\log d > 0$ (equivalently $d \ge 2$).
- **Mathematical Issue**: For any irreducible Markov chain on a finite state space $\mathbb{X}$ with $|\mathbb{X}| \ge 2$, every row of $T$ has at least one positive off-diagonal entry, so $d = \max_{T(x,y) > 0} 1/T(x,y) \ge 1$. However, $d = 1$ can occur when $|\mathbb{X}| = 2$: namely, for the deterministic two-state swap chain on $\mathbb{X} = \{0, 1\}$ with transition matrix
  $$T = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$$
  and uniform reversible stationary distribution $\pi = (1/2, 1/2)$. Here $|\mathbb{X}| = 2 \ne 1$, yet every positive entry of $T$ equals $1$, so $d = 1$ and $\log d = 0$. Meanwhile, the continuous-time semigroup $P_t = e^{t(T - I)}$ is non-degenerate with $\mathrm{t}_{\mathrm{rel}} = 1/2$, $\mathrm{t}_{\mathrm{MLS}} = 1/4$, $\mathrm{t}_{\mathrm{LS}} = 1$, Bakry–Émery curvature $\kappa = 2$, and Ollivier–Ricci curvature $\tilde{\kappa} = 2$. Consequently, the unguarded inequalities $\mathrm{t}_{\mathrm{LS}} \le 15\mathrm{t}_{\mathrm{MLS}}\log d$ (Theorem 2), $\mathrm{t}_{\mathrm{LS}} \le 33\log d / \kappa$ (Theorem 3), and $\mathrm{t}_{\mathrm{LS}} \le c\log d / \tilde{\kappa}$ (Conjecture 1) evaluate to $1 \le 0$ and fail on this chain. (In contrast, Theorem 1 still holds with $\log d = 0$ because every positive log-Sobolev extremizer of a two-state zero-diagonal swap chain is constant.)
- **Formal Counterexamples (`Papers/arxiv_2503_02793/Examples.lean`)**:
  - `swapMatrix2` and `uniformProb2` define $T = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $\pi = (1/2, 1/2)$ on `Fin 2`.
  - `isStochasticMatrix_swapMatrix2`, `isIrreducible_swapMatrix2`, `isProbDist_uniformProb2`, `isReversibleMeasure_swapMatrix2`, and `isTwoStateSwap_swapMatrix2` verify all standing assumptions of the paper.
  - `sparsityParam_swapMatrix2`, `relaxationTime_swapMatrix2`, `invLogSobolevConst_swapMatrix2`, `invModLogSobolevConst_swapMatrix2`, `bakryEmeryCurvature_swapMatrix2`, and `ollivierRicciCurvature_swapMatrix2` prove $d = 1$, $\mathrm{t}_{\mathrm{rel}} = 1/2$, $\mathrm{t}_{\mathrm{LS}} = 1$, $\mathrm{t}_{\mathrm{MLS}} = 1/4$, $\kappa = 2$, and $\tilde{\kappa} = 2$.
  - `not_theorem2_unconditional_on_swapMatrix2`, `not_theorem3_unconditional_on_swapMatrix2`, and `not_conjecture1_unconditional_on_swapMatrix2` formally refute the unguarded $\log d$ upper bounds of Theorems 2, 3, and Conjecture 1 on `swapMatrix2`.
- **Amended Statements (`Papers/arxiv_2503_02793/CurvatureLSI.lean`)**:
  - **Theorem 1** (`lipConst_log_le_of_lsi_extremizer`): proved unconditionally for all irreducible reversible chains, using `const_of_lsi_extremizer_of_isTwoStateSwap` to handle `IsTwoStateSwap T` (the unique irreducible case with $|\mathbb{X}| \ge 2$ and $d < 2$).
  - **Theorem 2**: proved both under the exact threshold `2 ≤ sparsityParam T` (`invLogSobolevConst_bounds`), under `3 ≤ Fintype.card X` (`invLogSobolevConst_bounds_of_three_le_card`), and unconditionally with `Real.log (max (sparsityParam T) 2)` (`invLogSobolevConst_bounds_max_two`).
  - **Theorem 3**: proved both under the exact threshold `2 ≤ sparsityParam T` (`invLogSobolevConst_le_of_hasBakryEmeryCurvature`, `invLogSobolevConst_le_of_bakryEmeryCurvature`) and unconditionally with `Real.log (max (sparsityParam T) 2)` (`invLogSobolevConst_le_of_bakryEmeryCurvature_max_two`, `invLogSobolevConst_le_of_hasBakryEmeryCurvature_max_two`).
  - **Remark 1 (Sparse chains)**: proved both under `2 ≤ sparsityParam T` and `sparsityParam T ≤ D` (`invLogSobolevConst_le_of_sparsityParam_le`, `invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_sparsityParam_le`), and unconditionally under `2 ≤ D` and `sparsityParam T ≤ D` (`invLogSobolevConst_le_of_sparsityParam_le_of_two_le`, `invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_two_le`).
  - **Remark 3 (Non-reversible chains)**: proved both under `2 ≤ sparsityParam (additiveReversibilization T π)` (`invLogSobolevConst_le_thirty_mul_of_nonreversible`) and unconditionally with `Real.log (max (sparsityParam (additiveReversibilization T π)) 2)` (`invLogSobolevConst_le_thirty_mul_of_nonreversible_max_two`).
  - **Conjecture 1** (`OllivierRicciLogSobolevConjecture`): includes the `2 ≤ sparsityParam T` boundary guard alongside `0 < ollivierRicciCurvature T`.

### 2. Non-Reversible Generator Dirichlet Form (Remark 3)

- **Mathematical Detail**: Under reversibility, the symmetrized carré du champ Dirichlet form $\mathcal{E}_T(f, g) = \mathbf{E}_\pi[\Gamma_T(f, g)]$ coincides with $-\mathbf{E}_\pi[(\mathcal{L}_T f)\,g]$, whereas for non-reversible chains $\mathbf{E}_\pi[\Gamma_{\widehat{T}}(f, g)] = \mathbf{E}_\pi[\Gamma_T(f, g)]$ identically (`dirichletForm_additiveReversibilization`) and the modified log-Sobolev inequality in Remark 3 (`main.tex`, Section 1, lines 145–150) uses the genuine generator entropy dissipation $-\mathbf{E}_\pi[(\mathcal{L}_T f)\log f]$.
- **Formalization (`Defs.lean`, `Extremizers.lean`, `CurvatureLSI.lean`, `Examples.lean`)**:
  - `genDirichletForm T π f g := -expectation π (fun x ↦ generator T f x * g x)` defines the generator Dirichlet form, proven equal to `dirichletForm` under detailed balance (`genDirichletForm_eq_dirichletForm_of_reversible`) and satisfying $\mathcal{E}^{\mathrm{gen}}_T(f, f) = \mathcal{E}_T(f)$ for all stationary chains (`genDirichletForm_self_eq_dirichletEnergy`).
  - `invModLogSobolevConst` uses `genDirichletForm T π f (fun x ↦ Real.log (f x))`, so that `genDirichletForm_le_two_mul_additiveReversibilization_log`, `invModLogSobolevConst_additiveReversibilization_le`, `invLogSobolevConst_le_thirty_mul_of_nonreversible`, and `invLogSobolevConst_le_thirty_mul_of_nonreversible_max_two` capture the non-reversible entropy-dissipation constant $-\mathbf{E}_\pi[(\mathcal{L}_T f)\log f]$.
  - On the non-reversible 3-cycle `cycleMatrix3` (`Examples.lean`), `cycle3_genDirichletForm_ne_dirichletForm` proves $\mathcal{E}^{\mathrm{gen}}_T(f, \log f) \ne \mathcal{E}_{\widehat{T}}(f, \log f)$ and `cycle3_nonreversible_remark3` verifies non-vacuity of Remark 3.

## Source & Attribution

- **Title**: *Intrinsic regularity in the discrete log-Sobolev inequality*
- **Author(s)**: Justin Salez, Pierre Youssef
- **Copyright**: Copyright © 2025 Justin Salez, Pierre Youssef (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02793v1 (`arXiv:2503.02793v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Axioms**: Every theorem, lemma, and proposition in `Papers/arxiv_2503_02793/` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- **Open Conjecture**: Conjecture 1 of `arXiv:2503.02793` (relating $\mathrm{t}_{\mathrm{LS}}(T, \pi)$ to the Ollivier–Ricci curvature $\tilde{\kappa}$) is formalized as an explicit `Prop` definition `Papers.arxiv_2503_02793.OllivierRicciLogSobolevConjecture` (together with the conditional Peres–Tetali deduction `invLogSobolevConst_le_of_peresTetaliBound`), rather than asserted as an axiom.
- **Note**: A minor boundary-case omission on line 109 of `arXiv:2503.02793` ($d \ge 2$ when $|\mathbb{X}| \ge 2$, which fails for the two-state deterministic swap chain on `Fin 2` where $d = 1$) is documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2503_02793/Defs.lean) | Stochastic matrices, irreducibility, reversibility, generator $L$, heat semigroup $P_t$, carré du champ $\Gamma$, Dirichlet forms $\mathcal{E}$ and $\mathcal{E}^{\mathrm{gen}}$, entropy $\mathrm{Ent}_\pi$, Lipschitz constant $\mathrm{Lip}_T$, cost $\phi$, sparsity $d$, two-state swap predicate, and graph distance/diameter |
| [`Extremizers.lean`](Papers/arxiv_2503_02793/Extremizers.lean) | Functional constants $\mathrm{t}_{\mathrm{LS}}$, $\mathrm{t}_{\mathrm{MLS}}$, $\mathrm{t}_{\mathrm{rel}}$, elementary comparisons $4\mathrm{t}_{\mathrm{MLS}} \le \mathrm{t}_{\mathrm{LS}}$ and $\mathrm{t}_{\mathrm{rel}} \le 2\mathrm{t}_{\mathrm{MLS}}$, and existence of non-constant log-Sobolev extremizers |
| [`HerbstAndExtremizers.lean`](Papers/arxiv_2503_02793/HerbstAndExtremizers.lean) | Dirac-mass lower bound $\log(1/\pi(x)) \le \mathrm{t}_{\mathrm{LS}}$, discrete Herbst concentration inequality, Lemma 1 (diameter bound $\mathrm{diam}_T \le \sqrt{2}\,\mathrm{t}_{\mathrm{LS}}$), and Lemma 2 (Euler–Lagrange equation and no-extremizer dichotomy) |
| [`SemigroupRegularity.lean`](Papers/arxiv_2503_02793/SemigroupRegularity.lean) | Bakry–Émery curvature $\kappa$, entropy dissipation and Poincaré bound, Ollivier–Ricci curvature $\tilde{\kappa}$, and Lemmas 3–5 (semigroup log-Lipschitz regularity, Dirichlet form Cauchy–Schwarz bound, and Pedrotti–Salez approximate chain rule) |
| [`CurvatureLSI.lean`](Papers/arxiv_2503_02793/CurvatureLSI.lean) | Two-state swap rigidity, Theorem 1 ($\mathrm{Lip}(\log f) \le 14\log d$), Theorem 2 ($4\mathrm{t}_{\mathrm{MLS}} \le \mathrm{t}_{\mathrm{LS}} \le 15\mathrm{t}_{\mathrm{MLS}}\log d$), Theorem 3 ($\mathrm{t}_{\mathrm{LS}} \le 33\log d / \kappa$), Remark 1 (sparse chains), Remark 3 (additive reversibilization for non-reversible chains), Conjecture 1, and the Peres–Tetali implication |
| [`Examples.lean`](Papers/arxiv_2503_02793/Examples.lean) | Remark 2 (rank-one sharpness family $T(x, y) = \pi(y)$), two-state swap counterexamples to unguarded $\log d$ bounds, joint non-vacuity witness on `Fin 3`, and non-reversible 3-cycle Remark 3 witness |

## Paper-to-Lean Correspondence (`main.tex`)

| Paper Item | Location | Lean Declaration (`Papers.arxiv_2503_02793.*`) |
|:--- |:--- |:--- |
| Generator, semigroup, $\Gamma$, $\mathcal{E}$, $\mathrm{Ent}_\pi$ | Sec. 1, eq. (1) | `generator`, `semigroup`, `carreDuChampBilin`, `carreDuChamp`, `dirichletForm`, `genDirichletForm`, `dirichletEnergy`, `entropy` |
| Log-Sobolev and modified LSI | Sec. 1, eqs. (2)–(3) | `invLogSobolevConst`, `invModLogSobolevConst`, `relaxationTime` |
| One-sided comparison $4\mathrm{t}_{\mathrm{MLS}} \le \mathrm{t}_{\mathrm{LS}}$ and $\mathrm{t}_{\mathrm{rel}} \le 2\mathrm{t}_{\mathrm{MLS}}$ | Sec. 1, eq. (6) | `four_mul_invModLogSobolevConst_le_invLogSobolevConst`, `relaxationTime_le_two_mul_invModLogSobolevConst` |
| Approximate chain rule $\Gamma(f, \log f) \le \phi(\mathrm{Lip}(\log f))\Gamma(\sqrt{f})$ | Sec. 1, eq. (7) | `carreDuChampBilin_log_le_phiCost`, `dirichletForm_log_le_phiCost`, `lipConst`, `phiCost` |
| Sparsity parameter $d := \max_{T(x,y)>0} 1/T(x,y)$ | Sec. 1, eq. (8) | `sparsityParam` |
| **Theorem 1** ($\mathrm{Lip}(\log f) \le 14\log d$ for extremizers) | Sec. 1, Theorem 1 | `lipConst_log_le_of_lsi_extremizer`, `const_of_lsi_extremizer_of_isTwoStateSwap` |
| **Theorem 2** ($4\mathrm{t}_{\mathrm{MLS}} \le \mathrm{t}_{\mathrm{LS}} \le 15\mathrm{t}_{\mathrm{MLS}}\log d$) | Sec. 1, Theorem 2 | `invLogSobolevConst_bounds`, `invLogSobolevConst_bounds_of_three_le_card`, `invLogSobolevConst_bounds_max_two` |
| Bakry–Émery curvature $\kappa$ & diffusion bound | Sec. 1, eqs. (9)–(10) | `HasBakryEmeryCurvature`, `bakryEmeryCurvature` |
| **Theorem 3** ($\mathrm{t}_{\mathrm{LS}} \le 33\log d / \kappa$ for $\kappa > 0$) | Sec. 1, Theorem 3 | `invLogSobolevConst_le_of_hasBakryEmeryCurvature`, `invLogSobolevConst_le_of_bakryEmeryCurvature`, `invLogSobolevConst_le_of_bakryEmeryCurvature_max_two`, `invLogSobolevConst_le_of_hasBakryEmeryCurvature_max_two` |
| **Remark 1** (Sparse chains with $d \le D$) | Sec. 1, Remark 1 | `invLogSobolevConst_le_of_sparsityParam_le`, `invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_sparsityParam_le`, `invLogSobolevConst_le_of_sparsityParam_le_of_two_le`, `invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_two_le` |
| **Remark 2** (Sharpness on rank-one chains $T(x,y) = \pi(y)$) | Sec. 1, Remark 2 | `rankOneMatrix`, `sparsityParam_rankOne`, `relaxationTime_rankOne`, `invModLogSobolevConst_rankOne_bounds`, `invLogSobolevConst_rankOne_bounds` |
| **Remark 3** (Non-reversible chains via $\widehat{T}$) | Sec. 1, Remark 3 | `additiveReversibilization`, `invLogSobolevConst_additiveReversibilization`, `genDirichletForm_le_two_mul_additiveReversibilization_log`, `invModLogSobolevConst_additiveReversibilization_le`, `invLogSobolevConst_le_thirty_mul_of_nonreversible`, `invLogSobolevConst_le_thirty_mul_of_nonreversible_max_two` |
| Ollivier–Ricci curvature $\tilde{\kappa}$, **Conjecture 1**, & Peres–Tetali implication | Sec. 1, eqs. (11)–(12), Conjecture 1 | `HasOllivierRicciCurvature`, `ollivierRicciCurvature`, `OllivierRicciLogSobolevConjecture`, `invLogSobolevConst_le_of_peresTetaliBound` |
| Graph distance $\mathrm{dist}(x, y)$ & diameter | Sec. 2.1, eq. (13) | `graphDist`, `graphDiam` |
| **Lemma 1** ($\mathrm{diam} \le \sqrt{2}\,\mathrm{t}_{\mathrm{LS}}$) | Sec. 2.1, Lemma 1 | `graphDiam_le_sqrt_two_mul_invLogSobolevConst`, `osc_le_sqrt_two_mul_invLogSobolevConst` |
| Discrete Herbst concentration & Dirac-mass bound | Sec. 2.1, proof of Lemma 1 | `expectation_exp_mul_le_of_lipConst_le_one`, `log_inv_prob_le_invLogSobolevConst` |
| **Lemma 2** (Euler–Lagrange eq. & no-extremizer dichotomy) | Sec. 2.1, Lemma 2, eq. (14) | `lsi_extremizer_euler_lagrange`, `invLogSobolevConst_eq_of_no_nonconst_extremizer` |
| **Lemma 3** ($\mathrm{Lip}(\log P_t f) \le \mathrm{Lip}(\log f) + \log d$) | Sec. 2.3, Lemma 3 | `lipConst_log_semigroup_le`, `semigroup_le_sparsityParam_mul_exp_lipConst` |
| **Lemma 4** ($\mathcal{E}(f^2, g) \le 2\sqrt{\mathcal{E}(f)\mathbf{E}_\pi[f^2\Gamma g]}$) | Sec. 2.3, Lemma 4 | `dirichletForm_sq_le`, `dirichletForm_sq_le_of_nonneg` |
| **Lemma 5** ($\mathbf{E}_\pi[f\Gamma\log f] \le (1 + \mathrm{Lip}(\log f))\mathcal{E}(f, \log f)$) | Sec. 2.3, Lemma 5 | `expectation_mul_carreDuChamp_log_le`, `expectation_mul_carreDuChamp_log_le_of_nonneg` |

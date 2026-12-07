# Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ye Feng and Jianfeng Lu, *Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces* (`arXiv:2503.18656v2`).

## Source & Attribution

- **Title**: *Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*
- **Author(s)**: Ye Feng, Jianfeng Lu
- **Copyright**: Copyright © 2025 Ye Feng, Jianfeng Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.18656v2 (`arXiv:2503.18656v2`, 2025-09-16); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

Every compiled definition, assumption, algorithm, lemma, proposition, corollary, and theorem of `main.tex` is formalized in `namespace Papers.arxiv_2503_18656` and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized theorems and zero `sorry`.

Two minor source-statement discrepancies (a degenerate boundary case in Proposition 3.9 when $\ell = 0$ and $2(\sqrt{1+\gamma}-1) = \|f\|_{\mathcal{B}^s}$, and scalar vs. vector-valued output weights $a_j \in \mathbb{R}^m$ for $u_n : \mathbb{R}^d \to \mathbb{R}^m$ in Theorem 2) are documented with a formalized counterexample and sharp repairs in [Formalization Notes](#formalization-notes). Both main theorems (Theorem 1 and Theorem 2) are proved without adding any extra hypotheses beyond Assumption A, $s \ge 2$, and positive definiteness of $R$, and a non-vacuity theorem (`thm_main_nonvacuous`) instantiates them on a concrete non-trivial system in $\mathbb{R}^2$.

## Module Architecture

| Module | Contents |
|---|---|
| `Papers/arxiv_2503_18656.lean` | Umbrella re-exporting all modules in `Papers.arxiv_2503_18656`. |
| `Papers/arxiv_2503_18656/SpectralBarron.lean` | Definition 1 (`BarronSpace`, Banach space structure, injective map into `𝓢'(ℝᵈ, ℂ)`, `eval`), Proposition 3.2 (`prop_barron_embed_linfty`, `embedCLM`). |
| `Papers/arxiv_2503_18656/SpectralBarronOps.lean` | Proposition 3.3 (`mul`, `partialDerivCLM`), Proposition 3.4 (`resolventCLM`, `resolventOneCLM`, `resolventTwoCLM`), matrix/vector Barron norms (Section 2 Notation), Lemmas 3.5–3.6 (`lmm_constant_c_R1`, `lmm_constant_c_R2`). |
| `Papers/arxiv_2503_18656/BarronCalculus.lean` | $C^k(\mathbb{R}^d)$ regularity (`contDiff_eval_nat`), Fréchet and higher partial derivatives, classical Laplacian, resolvent PDE identities (`resolventTwoCLM_pde`, `resolventOneCLM_pde`), global Lipschitz bounds, and Riemann-Lebesgue decay (`tendsto_eval_cocompact`). |
| `Papers/arxiv_2503_18656/AdditiveSDE.lean` | Pathwise Picard-Lindelöf strong solutions to additive-noise SDEs on canonical Wiener space (`MultiWienerSpace (Fin d)`), infinite-horizon Feynman-Kac / Dynkin identity via multidimensional Itô's formula (`feynmanKac_identity`), Definition 2 (`IsAdmissibleFeedbackControl`) over arbitrary complete, null-augmented, right-continuous filtered probability spaces carrying a `d`-dimensional Brownian motion, and non-vacuity of the usual filtered Brownian space hypotheses (`exists_usualFilteredBrownianSpace`). |
| `Papers/arxiv_2503_18656/EllipticCompactness.lean` | Drift-resolvent operator $\mathcal{T} = (\gamma I - \Delta)^{-1}\mu \cdot \nabla$ and Lemma A.1 (`lmm_compact`) via Kolmogorov-Riesz compactness in $L^1(\mathbb{R}^d)$. |
| `Papers/arxiv_2503_18656/EllipticRegularity.lean` | Injectivity of `BarronSpace.eval`, maximum principle for $C^2$ solutions vanishing at infinity, Lemma A.2 (`lmm_injective`), Corollary A.3 (`cor_bdd_inv`) via the Fredholm alternative, and Theorem 3 (`thm_reg`, `thm_reg_unique`, `norm_ellipticSolveCLM_sharp_le`). |
| `Papers/arxiv_2503_18656/BarronApprox.lean` | Scalar and vector-valued Sobolev $H^k(K)$ norms, two-layer cosine neural networks (`cosineNet`, `cosineNetVec`), and Proposition 3.1 (`prop_nn_apprx_spec_barron`, `prop_nn_apprx_spec_barron_vec`). |
| `Papers/arxiv_2503_18656/PolicyIteration.lean` | Assumption A (`AssumptionA`), classical HJB and linearized HJB predicates (`IsHJBSol`, `IsLinearizedHJBSol`), Algorithm 1 (`policyIterU`, `policyIterV`), Lemma 3.7 (`lmm_barron_adm`), Proposition 3.8 (`prop_ply_iter_spec_barron`), and Proposition 3.9 (`prop_bdd_iterates`, `prop_bdd_iterates_counterexample`). |
| `Papers/arxiv_2503_18656/MainResults.lean` | $C^1_{\mathrm{loc}}$ / $C^2_{\mathrm{loc}}$ convergence via Arzelà-Ascoli (`TendstoC1Loc`, `TendstoC2Loc`), Proposition 3.10 (`prop_uni_conv_opt`), Theorem 1 (`thm_main_uni_conv`, including verification optimality), Theorem 2 (`thm_main_nn_appx`), and non-vacuity (`thm_main_nonvacuous`). |

## Source-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2503_18656.*`) |
|---|---|---|
| Definition 1 | `main.tex:142-151` | `BarronSpace`, `BarronSpace.toTemperedDistribution`, `BarronSpace.eval` |
| Notation (matrix/vector Barron) | `main.tex:157-162` | `vecNorm`, `matNorm`, `vecEval`, `matEval` |
| Assumption A (`asp:coef`) | `main.tex:172-174` | `AssumptionA` |
| Theorem 1 (`thm:main_uni_conv`) | `main.tex:178-180` | `thm_main_uni_conv` |
| Theorem 2 (`thm:main_nn_appx`) | `main.tex:184-198` | `thm_main_nn_appx`, `thm_main_nn_appx_of_tendsto` |
| Proposition 3.1 (`prop:nn_apprx_spec_barron`) | `main.tex:212-222` | `prop_nn_apprx_spec_barron`, `prop_nn_apprx_spec_barron_vec` |
| Proposition 3.2 (`prop:barron_embed`) | `main.tex:226-232` | `BarronSpace.prop_barron_embed_linfty`, `BarronSpace.embedCLM`, `BarronSpace.norm_embedCLM_le` |
| Proposition 3.3 (`prop:barron_alg`) | `main.tex:236-248` | `BarronSpace.mul`, `BarronSpace.norm_mul_le`, `BarronSpace.partialDerivCLM`, `BarronSpace.norm_partialDerivCLM_le` |
| Proposition 3.4 (`prop:bdd_gamma_delta`) | `main.tex:252-259` | `BarronSpace.resolventCLM`, `BarronSpace.resolventOneCLM`, `BarronSpace.resolventTwoCLM` |
| Definition 2 (`def:adm_fd`) | `main.tex:313-319` | `IsAdmissibleFeedbackControl` |
| Algorithm 1 (`alg:HJB_2nd_ord`) | `main.tex:328-341` | `policyIterU`, `policyIterV` |
| Theorem 3 (`thm:reg`) | `main.tex:347-357` | `thm_reg`, `thm_reg_unique`, `ellipticSolveCLM` |
| Lemma 3.5 (`lmm:constant_c_R1`) | `main.tex:363-368` | `lmm_constant_c_R1`, `norm_quadFormBarron_le` |
| Lemma 3.6 (`lmm:constant_c_R2`) | `main.tex:370-379` | `lmm_constant_c_R2`, `norm_policyUpdateBarron_le` |
| Lemma 3.7 (`lmm:barron_adm`) | `main.tex:387-389` | `lmm_barron_adm`, `solveLinearizedHJB_eq_cost` |
| Proposition 3.8 (`prop:ply_iter_spec_barron`) | `main.tex:426-428` | `prop_ply_iter_spec_barron`, `antitone_policyIterV_eval` |
| Proposition 3.9 (`prop:bdd_iterates`) | `main.tex:493-515` | `prop_bdd_iterates` (repaired), `prop_bdd_iterates_counterexample` |
| Proposition 3.10 (`prop:uni_conv_opt`) | `main.tex:603-606` | `prop_uni_conv_opt` |
| Lemma A.1 (`lmm:compact`) | `main.tex:731-733` | `lmm_compact` |
| Lemma A.2 (`lmm:injective`) | `main.tex:818-820` | `lmm_injective` |
| Corollary A.3 (`cor:bdd_inv`) | `main.tex:838-840` | `cor_bdd_inv` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2503_18656
```

## Formalization Notes

Source paper: Ye Feng and Jianfeng Lu, *Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*, `arXiv:2503.18656v2` (source snapshot dated 2025-09-16 in `main.tex`).

### 1. Boundary degeneracy in Proposition 3.9 (`prop:bdd_iterates`, `main.tex:493-515`)

- **Source statement**: Under Assumption A ($\|g\|_{\mathcal{B}^s} > 0$), $\gamma > 0$, positive definite $R$, and the non-strict inequality (3.10)
  $$2(\sqrt{1 + \gamma} - 1) \ge \|f\|_{\mathcal{B}^s} + 2\|g\|_{\mathcal{B}^s}\|\ell\|_{\mathcal{B}^s}^{1/2}(C_{R,1} C_{R,2}^2 + C_{R,2})^{1/2},$$
  Proposition 3.9 defines $c := 2(\sqrt{1 + \gamma} - 1) - \|f\|_{\mathcal{B}^s}$ and $d := \|g\|_{\mathcal{B}^s}$, and claims that there exists $x_0 \in (0, c/d)$ such that $x_0 = h(x_0)$.
- **Issue**: When $\ell = 0$ (which is permitted by Assumption A) and equality holds in (3.10), we have $c = 2(\sqrt{1+\gamma}-1) - \|f\|_{\mathcal{B}^s} = 0$. Consequently $c/d = 0$, the open interval $(0, c/d)$ is empty, and no $x_0 \in (0, c/d)$ exists. (Line 518 of `main.tex` asserts $c > 0$, which requires either $\|\ell\|_{\mathcal{B}^s} > 0$ or strictness of (3.10).)
- **Formalized counterexample**: `Papers.arxiv_2503_18656.prop_bdd_iterates_counterexample` (`Papers/arxiv_2503_18656/PolicyIteration.lean`), constructed on $\mathcal{B}^1(\mathbb{R}^1)$ with $d = m = 1$, $R = I_1$, $\gamma = 3$, $\ell = 0$, $g$ a non-zero Gaussian Barron function, and $f$ a scaled Gaussian with $\|f\|_{\mathcal{B}^1} = 2 = 2(\sqrt{1+\gamma}-1)$, verified under standard Lean axioms.
- **Sharp repair**: Adding the sharp hypothesis `hc_pos : 0 < 2 * (√(1 + γ) - 1) - ‖f‖_{ℬˢ}` (i.e., $c > 0$; automatically satisfied whenever $\|\ell\|_{\mathcal{B}^s} > 0$ or (3.10) is strict) restores the full conclusion with $x_0 = (c + \sqrt{c^2 - 4a(b+d)}) / (2(b+d)) \in (0, c/d)$ — formalized in `Papers.arxiv_2503_18656.prop_bdd_iterates`. Proposition 3.10 (`prop_uni_conv_opt`) inherits `hc_pos` from Proposition 3.9 (since `main.tex` assumes "Under the same assumption as Proposition 3.9"), while downstream Theorem 1 (`thm_main_uni_conv`) and Theorem 2 (`thm_main_nn_appx`) require no extra hypotheses because choosing $\gamma \ge C(f,g,\ell,R)$ strictly above the threshold automatically ensures $c > 0$.

### 2. Output-weight codomain for vector-valued controls in Theorem 2 (`thm:main_nn_appx`, `main.tex:184-198`)

- **Source statement**: In `main.tex:186-189` (and the proof at `main.tex:669-676`), Theorem 2 writes the $n$-neuron approximating network for the optimal control $\bar{u} : \mathbb{R}^d \to \mathbb{R}^m$ as
  $$u_n(x) = \frac{1}{n} \sum_{j=1}^n a_j \cos(w_j \cdot x + b_j)$$
  with $a_j \in \mathbb{R}$.
- **Issue**: Since $\bar{u}$ maps $\mathbb{R}^d \to \mathbb{R}^m$, the output weights $a_j$ must be vector-valued ($a_j \in \mathbb{R}^m$) whenever $m > 1$ (otherwise $u_n$ is scalar-valued and cannot approximate a general $\mathbb{R}^m$-valued control).
- **Sharp repair**: Allowing vector-valued output weights $a_j \in \mathbb{R}^m$ (matching the scalar case when $m = 1$) preserves the exact $n$-neuron dimension-free approximation rate
  $$\|u_n - \bar{u}\|_{H^1(K)} \le \sqrt{|K|}\left(1 + \sup_{i \in \mathbb{N}} \|u^{(i)}\|_{\mathcal{B}^1(\mathbb{R}^d)}\right) n^{-1/2}$$
  via mixture sampling over $(q, \xi) \in \{1,\dots,m\} \times \mathbb{R}^d$ — formalized in `Papers.arxiv_2503_18656.prop_nn_apprx_spec_barron_vec` (`BarronApprox.lean`) and `Papers.arxiv_2503_18656.thm_main_nn_appx` (`MainResults.lean`).

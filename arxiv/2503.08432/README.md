# Formalization of `arXiv:2503.08432`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nam Van Tran, *"A forward-reflected-anchored-backward splitting algorithm with double inertial effects for solving non-monotone inclusion problems"* (`arXiv:2503.08432v1`).

## Formalization Notes

The notes below collegially record statements and display conventions in Nam Van Tran, *"A forward-reflected-anchored-backward splitting algorithm with double inertial effects for solving non-monotone inclusion problems"* (`arXiv:2503.08432v1`, `main.tex`) that require clarification or repair under the paper's standing assumptions, together with formal counterexamples and repairs.

### 1. Lemma 2.2 (lines 262–268 of `main.tex`)

- **Compiled statement**: Given sequences $\{s_k\}$ with $s_k \ge 0$ for all $k$, $\{\lambda_k\} \subset (0, 1)$ with $\sum_{k=1}^\infty \lambda_k = \infty$, and a real sequence $\{a_k\}$ satisfying $s_{k+1} \le (1 - \lambda_k) s_k + \lambda_k a_k$ for all $k \ge 1$, assume further that $\limsup_{i\to\infty} a_{k_i} \le 0$ for every subsequence $\{a_{k_i}\}$ of $\{a_k\}$ satisfying $\liminf_{i\to\infty}(a_{k_i+1} - a_{k_i}) \ge 0$. Then $\lim_{k\to\infty} a_k = 0$. (Note: `main.tex` does not explicitly assume that $\{a_k\}$ is bounded from above; the Lean formalization adds `ha_bdd : BddAbove (Set.range a)` so that Mathlib's real-valued `limsup` is well-defined.)
- **Why it is false as printed**: The subsequence condition and conclusion misprint $a$ for $s$ when quoting Saejung and Yotkaew (2012). Taking $s_k = 0$, $\lambda_k \in (0, 1)$ with $\sum_{k=1}^\infty \lambda_k = \infty$, and a parity-alternating sequence (such as $a_{2m} = 1$, $a_{2m+1} = 0$) satisfies every hypothesis—since $a_k \ge 0$ ensures $s_{k+1} \le (1 - \lambda_k) s_k + \lambda_k a_k$, and any subsequence $\{k_i\}$ with $\liminf_{i\to\infty}(a_{k_i+1} - a_{k_i}) \ge 0$ must eventually take odd indices where $a_{k_i} = 0$, giving $\limsup_{i\to\infty} a_{k_i} \le 0$—yet $\{a_k\}$ does not converge to $0$.
- **Formal counterexample**: `Papers.arxiv_2503_08432.saejungYotkaew_literal_counterexample` in `Papers/arxiv_2503_08432/Preliminaries.lean`.
- **Amended formalization**: `Papers.arxiv_2503_08432.tendsto_zero_of_saejungYotkaew` in `Papers/arxiv_2503_08432/Preliminaries.lean` assumes `ha_bdd : BddAbove (Set.range a)` and $\limsup_{i\to\infty} a_{k_i} \le 0$ for every subsequence satisfying $\liminf_{i\to\infty}(s_{k_i+1} - s_{k_i}) \ge 0$, and concludes $\lim_{k\to\infty} s_k = 0$, matching Saejung–Yotkaew (2012) and the actual invocation in Theorem 3.1.

### 2. Assumption 3.1(1) (line 386 of `main.tex`)

- **Compiled statement**: Assumption 3.1(1) states that $F : H \rightrightarrows H$ is "maximal $-\mu_F$ monotone" while $G : H \to H$ is $\mu_G$-monotone and $L$-Lipschitz, subject to $\mu_F + \mu_G \ge 0$ (Assumption 3.1(3)) and $1 + \gamma\mu_F > 0$ (Assumption 3.1(6)).
- **Why it is false as printed**: Throughout the subsequent proofs (lines 411, 440, 528, 708), the paper uses the $\mu_F$-monotonicity of $F$ (so that $F + G$ is $(\mu_F + \mu_G)$-monotone with $\mu_F + \mu_G \ge 0$ and $J_{\gamma F}$ is single-valued via $1 + \gamma\mu_F > 0$). Under literal $(-\mu_F)$-monotonicity of $F$, on $H = \mathbb{R}$ with $F(x) = \{-2x\}$, $G(x) = -x$, $\mu_F = 2$, $\mu_G = -1$, $L = 1$, $\gamma = 1/3$, $\theta_1 = \theta_2 = 0$, and $\lambda_k = 1/(k+3)$, every hypothesis of Assumption 3.1 literally holds, yet starting from $u_0 = u_1 = u_2 = 1$ with anchor $w^* = 0$ the iterates satisfy $u_{k+2} \ge 3^k$, failing both boundedness (Lemma 3.1) and convergence (Theorem 3.1).
- **Formal counterexample**: `Papers.arxiv_2503_08432.assumption_neg_muF_counterexample` in `Papers/arxiv_2503_08432/Convergence.lean`.
- **Amended formalization**: `Papers.arxiv_2503_08432.isBounded_range_frabIter` (Lemma 3.1) and `Papers.arxiv_2503_08432.tendsto_frabIter_nearestPointProj` (Theorem 3.1) in `Papers/arxiv_2503_08432/Convergence.lean` assume `IsMaximalGenMonotone μ_F F`.

### 3. Mixed Variational Inequality Problem, Equation (4.3) (line 758 of `main.tex`)

- **Compiled statement**: Equation (4.3) defines the mixed variational inequality problem as finding $u^* \in H$ such that $\langle T(u^*), u - u^* \rangle + f(u^*) - f(u) \ge 0$ for all $u \in H$.
- **Why it is false as printed**: Reversing the sign of $f(u) - f(u^*)$ reverses the subgradient optimality condition: on $H = \mathbb{R}$ with $T(x) = 0$ and $f(x) = x^2$, the point $u^* = 1$ satisfies $\langle T(1), 0 - 1 \rangle + f(1) - f(0) = 1 \ge 0$, whereas $1 \notin \mathrm{zer}(\partial f + T) = \{0\}$ (and for $u = 2$ the literal inequality already fails). Line 765 immediately rewrites the problem as $-T(u^*) \in \partial f(u^*)$, which corresponds to $\langle T(u^*), u - u^* \rangle + f(u) - f(u^*) \ge 0$.
- **Formal counterexample**: `Papers.arxiv_2503_08432.mvip_literal_sign_counterexample` in `Papers/arxiv_2503_08432/Applications.lean`.
- **Amended formalization**: `Papers.arxiv_2503_08432.IsMVIPSol`, `Papers.arxiv_2503_08432.IsMVIPSolReal`, and `Papers.arxiv_2503_08432.isMVIPSol_iff_mem_zeroSet` in `Papers/arxiv_2503_08432/Applications.lean`.

### 4. Algorithm Display Sign and Proof-Step Conventions

- **Inertial sign in Algorithm 1 and Section 4 displays**: Algorithm 1 (Equation (3.1), line 379 of `main.tex`) and the corresponding specializations in Section 4 (Equations (4.2), (4.4), and (4.6)) print a minus sign $-\theta_1(u_k - u_{k-1})$, whereas line 403 and the entire convergence analysis (lines 468, 474, 670) use $w_k = u_k + \theta_1(u_k - u_{k-1}) + \theta_2(u_{k-1} - u_{k-2})$ with $+\theta_1$. `frabStep`, `copFRABStep`, `mvipFRABStep`, and `vipFRABStep` use $+\theta_1$, matching the convergence proof and Chinedu et al. (2023).
- **Lyapunov descent in Theorem 3.1**: In the proof of Theorem 3.1, Equation (3.28) omits remainder terms arising from time-varying weights; `Papers/arxiv_2503_08432/Lyapunov.lean` and `Papers/arxiv_2503_08432/Convergence.lean` close the two-step Lyapunov descent cleanly via constant-weight `lyapEnergy`.
- **Minor conventions in Preliminaries**: In Lemma 2.4(1), single-valuedness of $J_{\gamma F}$ on the whole Hilbert space is formalized under maximal $\mu_F$-monotonicity (`hasSingleValuedResolvent_of_isMaximalGenMonotone`), with at-most-single-valuedness proved for general $\mu_F$-monotone operators (`isAtMostSingleValued_setResolvent_of_isGenMonotone`). In Lemma 2.7, the graph membership slip $(v, y) \in \mathrm{gr}(F)$ is formalized as $v \in F(y)$.

## Source & Attribution

- **Title**: *A forward-reflected-anchored-backward splitting algorithm with double inertial effects for solving non-monotone inclusion problems*
- **Author(s)**: Nam Van Tran
- **Copyright**: Copyright © 2025 Nam Van Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.08432 (`arXiv:2503.08432v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, lemma, proposition, theorem, and application in Sections 2–4 (Preliminaries, Algorithm and Convergence Analysis, Applications) of `main.tex` (`arXiv:2503.08432v1`) is formalized with zero `sorry`s and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 1 (Introduction) and Section 5 (Conclusion) contain expository background and summary discussion (with the VIP and COP reformulations mentioned in Section 1 formalized in `Applications.lean`).
- Mathematical misprints and display-sign conventions in the source preprint are documented with counterexamples and repairs in `## Formalization Notes`.

## Module Map

| Module | Source Section | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2503_08432.Preliminaries` | Section 2 | `inner_sub_eq_half_norm_sq`, `norm_affine_three_sq`, `norm_convex_comb_sq` (Lemma 2.1); `tendsto_zero_of_saejungYotkaew`, `saejungYotkaew_literal_counterexample` (Lemma 2.2); `bddAbove_of_mainge_rec` (Lemma 2.3); `IsGenMonotone`, `IsMaximalGenMonotone` (Defs 2.1–2.2); `isAtMostSingleValued_setResolvent_of_isGenMonotone`, `hasSingleValuedResolvent_of_isMaximalGenMonotone`, `operatorRange_setResolvent_eq_effectiveDomain` (Lemma 2.4); `isMaximalGenMonotone_add_ofFun` (Lemmas 2.5–2.6); `isMaximalGenMonotone_iff_maximally_related` (Lemma 2.7) |
| `Papers.arxiv_2503_08432.Algorithm` | Section 3 (Algorithm 1, Equation (3.1)) | `frabStep`, `frabIter` (Algorithm 1) |
| `Papers.arxiv_2503_08432.Lyapunov` | Section 3 (lines 468–655) | `lyapA1`, `lyapA2`, `lyap_param_pos`, `lyapEnergy`, `lyapEnergy_lower_bound`, `lyapEnergy_nonneg`, `norm_next_sub_sq_le_lyapEnergy`, `lyap_step_ineq_bounded`, `lyap_step_ineq`, `exists_lyap_threshold` |
| `Papers.arxiv_2503_08432.Convergence` | Section 3 (Assumption 3.1, Lemma 3.1, Theorem 3.1) | `isBounded_range_frabIter` (Lemma 3.1); `tendsto_frabIter_nearestPointProj` (Theorem 3.1); `exists_nontrivial_nonmonotone_frab_witness`; `assumption_neg_muF_counterexample` (Assumption 3.1) |
| `Papers.arxiv_2503_08432.Applications` | Section 4 (Subsections 4.1–4.3) | `copFRABStep`, `copFRABIter`, `mem_zeroSet_subdifferential_add_iff_isMinOn`, `tendsto_copFRABIter_nearestPointProj` (COP); `IsMVIPSol`, `IsMVIPSolReal`, `isMVIPSol_iff_mem_zeroSet`, `mvipFRABStep`, `mvipFRABIter`, `tendsto_mvipFRABIter_nearestPointProj`, `mvip_literal_sign_counterexample` (MVIP); `IsVIPSol`, `isVIPSol_iff_mem_zeroSet`, `vipFRABStep`, `vipFRABIter`, `tendsto_vipFRABIter_nearestPointProj` (VIP) |

# A Double Inertial Forward-Backward Splitting Algorithm With Applications to Regression and Classification Problems (`arXiv:2505.03794v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the double-inertial forward-backward splitting algorithm and weak convergence theory of İrfan Işik, Ibrahim Karahan, and Okan Erkaymaz (`arXiv:2505.03794v1`).

## Formalization Notes

All citations below refer to `manuscript_220325.tex` in `arXiv:2505.03794v1`.

### 1. Index Range and Bound Notation in Assumption B(i)

- **Source location**: `manuscript_220325.tex`, Section 3, Assumption B(i), line 310 (`arXiv:2505.03794v1`).
- **Note**: Assumption B(i) states:
  > "There exist constants $0 < \mathcal{E}_1 < \mathcal{E}_k < \mathcal{E}_2 < 1$ for each $1 \leq k \leq 2$."

  Two minor typographical issues appear in this condition:
  1. The lower and upper bound constants are denoted $\mathcal{E}_1, \mathcal{E}_2$, colliding with the first two entries of the relaxation sequence $(\mathcal{E}_k)_{k \ge 1}$.
  2. The quantifier is printed as $1 \le k \le 2$ rather than $k \ge 1$, whereas the proof of Lemma 3.2 applies the uniform lower bound at every step $k \ge 1$ (e.g., lines 466, 520, 541, and 680).

- **Counterexample under the literal `1 ≤ k ≤ 2` restriction**: Take $H = \mathbb{R}$, $A = \mathrm{id}$ ($1$-cocoercive), $B = \widehat{0}$ (maximally monotone), $(A + B)^{-1}(0) = \{0\}$, $\lambda = 1 \in (0, 2)$, $\vartheta = 0$, $\delta = 0$, $p_{-1} = p_0 = p_1 = 1$, and $\mathcal{E}_k = (1/2)^{k+1} \in (0, 1)$. For $1 \le k \le 2$, $\mathcal{E}_1 = 1/4$ and $\mathcal{E}_2 = 1/8$ satisfy $1/16 < \mathcal{E}_k < 1/2$, while for all $k \ge 0$, $p_k \ge 1/2$, so $\{p_k\}$ does not converge to $0 \in (A + B)^{-1}(0)$. Formalized in `Papers.arxiv_2505_03794.counterexample_assumptionB_first_two_only` (`Papers/arxiv_2505_03794/Convergence.lean`).
- **Formalized statement**: Denote the lower and upper bound constants by $0 < \varepsilon_{\min} < \varepsilon_{\max} < 1$ and require $\varepsilon_{\min} < \mathcal{E}_k < \varepsilon_{\max}$ for all $k \ge 1$ (`AssumptionB.eps_mem` in `Papers/arxiv_2505_03794/Defs.lean`).

### 2. Omission of Assumption B in the Statement of Theorem 3.3

- **Source location**: `manuscript_220325.tex`, Section 3, Theorem 3.3, line 711 (`arXiv:2505.03794v1`).
- **Note**: Theorem 3.3 states:
  > "Assuming that Assumption A holds, the sequence $\{p_k\}$ produced by Algorithm 1\* converges weakly to an element of $(A+B)^{-1}(0)$."

  The statement omits Assumption B, although the proof immediately invokes Lemma 3.2 (line 721), which requires both Assumption A and Assumption B, and uses the parameter bounds from Assumption B (lines 714, 767, and 801).

- **Counterexample without Assumption B**: Take $H = \mathbb{R}$, $A = \mathrm{id}$ ($1$-cocoercive), $B = \widehat{0}$ (maximally monotone), $(A + B)^{-1}(0) = \{0\}$, $\lambda = 19/10 \in (0, 2)$, $\mathcal{E}_k = 9/10 \in (0, 1)$, $\vartheta = 9/10 \in [0, 1)$, $\delta = 0$, and $p_{-1} = p_0 = p_1 = 1$. Then Assumption A and Step 1 of Algorithm 1\* hold, yet $p_{k+1} = -\frac{71}{100}\bigl(\frac{19}{10} p_k - \frac{9}{10} p_{k-1}\bigr)$ satisfies $(-1)^{m+1} p_{m+2} \ge \frac{71}{100}\bigl(\frac{5}{4}\bigr)^m$, so $\{p_k\}$ is unbounded and does not converge. Formalized in `Papers.arxiv_2505_03794.counterexample_theorem3_1_without_assumptionB` (`Papers/arxiv_2505_03794/Convergence.lean`).
- **Formalized statement**: Include both `AssumptionA` and `AssumptionB` as hypotheses in `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_alg1StarSeq` and `tendsto_toWeakSpace_alg1StarSeq` (`Papers/arxiv_2505_03794/Convergence.lean`).

## Source & Attribution

- **Title**: *A Double Inertial Forward-Backward Splitting Algorithm With Applications to Regression and Classification Problems*
- **Author(s)**: İrfan Işik, Ibrahim Karahan, Okan Erkaymaz
- **Copyright**: Copyright © 2025 İrfan Işik, Ibrahim Karahan, Okan Erkaymaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03794 (`arXiv:2505.03794v1`); arXiv cs.LG / math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers **Sections 2 and 3** of `arXiv:2505.03794v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Monotone Inclusion Problem (Section 1, Equation (1.1))**: Finding $z \in H$ such that $0 \in (A + B)(z)$ in a real Hilbert space $H$, where $A : H \to H$ is $\alpha$-cocoercive ($\alpha > 0$) and $B : H \to 2^H$ is maximally monotone (`MonotoneOperator.IsMaximalMonotone`).
- **Preliminaries (Section 2)**: Hilbert-space norm-squared identities and inequalities, equivalences between metric and inner-product characterizations of firmly nonexpansive (`IsFirmlyNonexpansive`) and $\kappa$-averaged (`IsAveraged`) operators, and the fixed-point and averagedness characterization of the forward-backward operator $\mathcal{T} = J_\lambda^B (I - \lambda A)$ (`fbOperator`) for $\lambda \in (0, 2\alpha)$.
- **Algorithm 1\* and Boundedness (Section 3, Algorithm 1\*, Lemma 3.2)**: Definition of the double-inertial extrapolated iterates $w_k$ (`alg1StarW`) and sequence $\{p_k\}$ (`alg1StarSeq`), standing parameter hypotheses `AssumptionA` and `AssumptionB`, the Lyapunov functionals $\Gamma_k$ (`lyapunovGamma`) and $\overline{\Gamma}_k$ (`modifiedLyapunovGamma`), square-summability of consecutive iterate differences $\sum_{k=0}^\infty \|p_{k+1} - p_k\|^2 < \infty$, asymptotic regularity ($\|p_{k+1} - p_k\| \to 0$, $\|w_k - p_k\| \to 0$, $\|w_k - \mathcal{T}(w_k)\| \to 0$), and boundedness of $\{p_k\}$ (`isBounded_range_alg1StarSeq`).
- **Weak and Finite-Dimensional Strong Convergence (Section 3, Theorem 3.3)**: Demiclosedness at zero of $\mathcal{T}$ showing every weak cluster point of $\{p_k\}$ belongs to $(A + B)^{-1}(0)$, uniqueness of weak cluster points, weak convergence of the full sequence $\{p_k\}$ to a unique zero $p^* \in (A + B)^{-1}(0)$ (`existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_alg1StarSeq` and `tendsto_toWeakSpace_alg1StarSeq`), strong convergence when $H$ is finite-dimensional (`existsUnique_mem_zeroSet_and_tendsto_alg1StarSeq`), non-vacuity witnesses (`exists_nondegenerate_assumptionB` and `exists_nontrivial_alg1StarSeq_weak_convergence`), and formal counterexamples for the two minor statement discrepancies documented in `## Formalization Notes`.
- **Omitted Empirical Section**: Section 4 consists solely of empirical Python numerical simulations (extreme learning machine regression on synthetic sine datasets and classification on the Iris dataset) and contains no mathematical definitions or theorems; it is omitted.

## Module Structure

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2505_03794.lean` | Imports `Defs`, `Boundedness`, `Convergence` |
| Section 2 (Preliminaries), Section 3 (Algorithm 1\*, Assumptions A & B, $\Gamma_k$, $\overline{\Gamma}_k$) | `Papers/arxiv_2505_03794/Defs.lean` | `norm_add_sq_le_add_two_inner`, `norm_affine_sq_eq`, `isFirmlyNonexpansive_iff_norm_sq_le_inner`, `isAveraged_iff_norm_sq_le`, `fbOperator`, `fixedPoints_fbOperator_eq_zeroSet`, `isAveraged_fbOperator`, `alg1StarW`, `alg1StarSeq`, `AssumptionA`, `AssumptionB`, `lyapunovGamma`, `modifiedLyapunovGamma` |
| Section 3, Lemma 3.2 | `Papers/arxiv_2505_03794/Boundedness.lean` | `coeffC1_pos`, `coeffC2_pos`, `lyapunovGamma_step_ineq_one`, `lyapunovGamma_step_ineq_succ_succ`, `lyapunovGamma_ge_mul_norm_sq`, `modifiedLyapunovGamma_two_le`, `modifiedLyapunovGamma_succ_succ_le`, `summable_norm_alg1StarSeq_succ_sub_sq`, `tendsto_norm_alg1StarW_sub_fb_zero`, `isBounded_range_alg1StarSeq` |
| Section 3, Theorem 3.3, witnesses & formalization notes counterexamples | `Papers/arxiv_2505_03794/Convergence.lean` | `mem_zeroSet_of_subseq_tendsto_toWeakSpace`, `eq_of_two_subseq_tendsto_toWeakSpace`, `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_alg1StarSeq`, `tendsto_toWeakSpace_alg1StarSeq`, `existsUnique_mem_zeroSet_and_tendsto_alg1StarSeq`, `exists_nondegenerate_assumptionB`, `exists_nontrivial_alg1StarSeq_weak_convergence`, `counterexample_assumptionB_first_two_only`, `counterexample_theorem3_1_without_assumptionB` |

# The Hartman-Stampacchia Theorem and the Maximum Displacements of Nonvanishing Continuous Vector-Valued Functions (`arXiv:2502.00746`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nguyen Nang Thieu and Nguyen Dong Yen**, *"The Hartman-Stampacchia Theorem and the Maximum Displacements of Nonvanishing Continuous Vector-Valued Functions"*, `arXiv:2502.00746v1` (2 February 2025).

## Formalization Notes

Every top-level definition, lemma, proposition, theorem, corollary, remark, and example statement in **Nguyen Nang Thieu and Nguyen Dong Yen**, *"The Hartman-Stampacchia Theorem and the Maximum Displacements of Nonvanishing Continuous Vector-Valued Functions"* (`arXiv:2502.00746`) holds mathematically as stated (or in strictly greater generality) and is formalized without adding extra hypotheses to any main theorem statement.

During formalization of `arXiv:2502.00746`, two minor internal proof-step details were noted and resolved in Lean:

### 1. One-Sided vs. Symmetric Sublevel Set in Claim 2 of Theorem 8 (`main.tex` lines 639–646)

- **Compiled source location (`arXiv:2502.00746`)**: Section 4.3, proof of Theorem 8, Claim 2 (`main.tex`, lines 639–646).
- **Observation**: Claim 2 defines the sublevel set on the finite-dimensional subspace $L_0 \subseteq E$ without absolute values as
  $$S(\rho) := \left\{ z \in L_0 \;\middle|\; \max_{i \in \{1, \dots, n\}} \varphi_i(z) \le \rho \right\}$$
  and writes $[\varphi_i(z)]^2 \le \rho^2$ on line 642 (with line 646 likewise writing the one-sided inequality $\varphi_i(\psi(x) - x) \le \|\varphi_i\|\,\|\psi(x) - x\| \le \gamma\beta$). Without absolute values, $\varphi_i(z) \le \rho$ does not imply $[\varphi_i(z)]^2 \le \rho^2$ when $\varphi_i(z) < -|\rho|$, and $S(\rho)$ need not be bounded when $\dim L_0 \ge 1$ (for instance whenever there exists $z \in L_0 \setminus \{0\}$ with $\max_i \varphi_i(z) \le 0$, such as when $n = 1$ and $\dim L_0 = 1$, or whenever $\varphi_1, \dots, \varphi_n$ are linearly independent with $n \ge 1$). Replacing $\varphi_i(z) \le \rho$ with the two-sided condition $|\varphi_i(z)| \le \rho$ (which is likewise guaranteed by $|\varphi_i(\psi(x) - x)| \le \|\varphi_i\|\,\|\psi(x) - x\|$) yields a bounded symmetric sublevel set, or equivalently one composes directly with the continuous linear projection $P : E \to L_0$ along $\bigcap_{i=1}^n \ker \varphi_i$.
- **Lean counterexample and amended lemmas (`Papers/arxiv_2502_00746/FunctionalDisplacement.lean`)**:
  - `Papers.arxiv_2502_00746.NormedSpace.not_isBounded_setOf_apply_le_lp_two` and `Papers.arxiv_2502_00746.NormedSpace.lp_two_one_sided_sublevel_counterexample`: on the infinite-dimensional Hilbert space $E = \ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) with $n = 1$, $L_0 = \mathbb{R} \cdot e_0$ ($\dim L_0 = 1$), and $\varphi_0(x) = x_0$, the evaluation map on $L_0$ is injective while $\{z \in L_0 \mid \varphi_0(z) \le \rho\}$ is unbounded for every $\rho \in \mathbb{R}$.
  - `Papers.arxiv_2502_00746.NormedSpace.isBounded_setOf_abs_apply_le`: for every $\rho \in \mathbb{R}$, the symmetric set $\{z \in L_0 \mid \forall i,\,|\varphi_i(z)| \le \rho\}$ is bounded whenever $z \mapsto (\varphi_i(z))_i$ is injective on finite-dimensional $L_0$.
  - `Papers.arxiv_2502_00746.NormedSpace.exists_forall_apply_eq_zero_of_globalMaxDisplacement_lt_top` and `Papers.arxiv_2502_00746.NormedSpace.not_exists_continuous_globalMaxDisplacement_lt_top_exists_ne_zero`: Theorem 8 proved unconditionally for all real normed spaces $E$.

### 2. Non-Closed Infinite-Dimensional Subspaces in the Proof of Theorem 11 (`main.tex` line 795)

- **Compiled source location (`arXiv:2502.00746`)**: Section 4.5, proof of Theorem 11 (`main.tex`, lines 791–808, specifically line 795).
- **Observation**: Theorem 11 states its affirmative answer to Question 6 for any infinite-dimensional Hilbert space $E$ and any linear subspace $F \subset E$ with $\dim(F) = \infty$ (without requiring $F$ to be closed in $E$). Line 795 of the proof writes $E = F \oplus F^\perp$ and lets $\pi$ be the orthogonal projection of $E$ onto $F$. When $F$ is a non-closed infinite-dimensional subspace of $E$ (for example, the dense subspace of finitely supported sequences in $\ell^2(\mathbb{N}, \mathbb{R})$), $F^\perp = \{0\}$ and $F + F^\perp = F \subsetneq E$, so $E = F \oplus F^\perp$ does not hold literally for $F$. Projecting instead onto the closed subspace $K := \overline{F}$ (`F.topologicalClosure`) gives $E = K \oplus K^\perp$, and because $F$ is dense in $K$, every nonzero vector $w \in K$ still admits $x \in F$ (in $F$ itself) with $\langle w, x \rangle \ne 0$. Thus Theorem 11 holds unconditionally for all infinite-dimensional linear subspaces $F \subset E$, closed or not.
- **Lean counterexample and unconditional theorem (`Papers/arxiv_2502_00746/BoundedDisplacement.lean`)**:
  - `Papers.arxiv_2502_00746.InnerProductSpace.lpTwoSpanSingle_orthogonal_eq_bot`, `Papers.arxiv_2502_00746.InnerProductSpace.lpTwoSpanSingle_sup_orthogonal_ne_top`, and `Papers.arxiv_2502_00746.InnerProductSpace.not_isClosed_lpTwoSpanSingle`: on $E = \ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`), the infinite-dimensional coordinate span $F = \mathrm{span}_{\mathbb{R}}\{e_k : k \in \mathbb{N}\}$ satisfies $F^\perp = \bot$ and $F \sqcup F^\perp \ne \top$.
  - `Papers.arxiv_2502_00746.InnerProductSpace.exists_continuous_and_linear_genMaxDisplacement_le_one`, `Papers.arxiv_2502_00746.InnerProductSpace.exists_continuous_and_linear_genMaxDisplacement_lt_top`, and `Papers.arxiv_2502_00746.InnerProductSpace.lpTwoSpanSingle_question6_witness`: Theorem 11 proved unconditionally for every infinite-dimensional subspace $F \subseteq E$ and instantiated directly on `(lp (fun _ : ℕ ↦ ℝ) 2, Papers.arxiv_2502_00746.InnerProductSpace.lpTwoSpanSingle)`.

## Source & Attribution

- **Title**: *The Hartman-Stampacchia Theorem and the Maximum Displacements of Nonvanishing Continuous Vector-Valued Functions*
- **Authors**: Nguyen Nang Thieu and Nguyen Dong Yen (Institute of Mathematics, Vietnam Academy of Science and Technology, Hanoi, Vietnam)
- **Source**: https://arxiv.org/abs/2502.00746 (`arXiv:2502.00746v1`, submitted 2 February 2025, `math.FA`)
- **Copyright**: Copyright © 2025 Nguyen Nang Thieu and Nguyen Dong Yen, retained under the Creative Commons Attribution 4.0 International license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/ and legal code https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files `Papers/arxiv_2502_00746.lean` and `Papers/arxiv_2502_00746/*.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from `arXiv:2502.00746`, translating and mechanically verifying its definitions, statements, proofs, remarks, and concrete examples. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in Sections 1–5 of `arXiv:2502.00746`:

- **Carriers and generality**: Finite-dimensional Euclidean results are formulated on `EuclideanSpace ℝ (Fin n)`, arbitrary norms on `ℝⁿ` are modeled via definite real `Seminorm`s, general normed-space results are formulated on `[NormedAddCommGroup E] [NormedSpace ℝ E]` with continuous dual `StrongDual ℝ E`, and Hilbert/inner-product results are formulated on `[InnerProductSpace ℝ H]` (assuming `[CompleteSpace E]` only where Riesz–Fréchet duality or orthogonal projection onto a closed infinite-dimensional subspace is used).
- **Formalization notes**: Every main statement in `arXiv:2502.00746` holds unconditionally without adding extra repair hypotheses. Two minor internal proof-step observations (in Claim 2 of Theorem 8 and the orthogonal decomposition step of Theorem 11) are documented alongside compiling sequence-space counterexamples and repaired proof lemmas in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2502.00746`) | Mathematical Topic | Lean Module |
|:--- |:--- |:--- |
| Section 1 | Maximum displacement (Definition 1), generalized maximum displacement (Definition 2), Riesz–Fréchet coincidence on Hilbert spaces | `Papers/arxiv_2502_00746/Defs.lean` |
| Section 2 | Question 1 (`d_f` vs `γ_f`), Hartman–Stampacchia theorem (Theorem 1), unit-ball bound `d_f ≥ γ_f` (Theorem 2), identity and planar rotation remarks | `Papers/arxiv_2502_00746/Defs.lean`, `Papers/arxiv_2502_00746/UnitBall.lean` |
| Section 3 | Compact convex lower estimate (Theorem 3), sharpness `α ≤ r` (Proposition 1, Proposition 2, Theorem 4), norm-equivalence constants and norm-change bounds (Theorem 5, Corollary 1, Corollary 2) | `Papers/arxiv_2502_00746/Defs.lean`, `Papers/arxiv_2502_00746/CompactConvex.lean` |
| Section 4.1 | Question 2 (approximate eigenvalues `‖f(x) - μ x‖ ≤ μ`), impossibility (Proposition 3), sharp lower bound `sup ‖f(x) - μ x‖ ≥ μ + inf ‖f(x)‖` (Theorem 6), quadratic example `x² + 1` | `Papers/arxiv_2502_00746/UnitBall.lean` |
| Section 4.2 | Question 3, finite-dimensional inner-product lemma (Lemma 1), infinite global displacement relative to a finite-dimensional subspace (Theorem 7), remarks | `Papers/arxiv_2502_00746/SubspaceDisplacement.lean`, `Papers/arxiv_2502_00746/BoundedDisplacement.lean` |
| Section 4.3 | Question 4, finite-dimensional normed-subspace lemma (Lemma 2), vanishing under finite families of continuous linear functionals (Theorem 8) | `Papers/arxiv_2502_00746/FunctionalDisplacement.lean` |
| Section 4.4 | Question 5, surjectivity of restricted linear operators onto `F*`, infinite generalized maximum displacement (Theorem 9) | `Papers/arxiv_2502_00746/SubspaceDisplacement.lean` |
| Section 4.5 | Question 6, Dugundji–Klee radial-clamping bounded-displacement construction (Theorem 10), Hilbert-space solution for infinite-dimensional subspaces (Theorem 11) | `Papers/arxiv_2502_00746/BoundedDisplacement.lean` |
| Section 5 | Concluding summary of main theorems | `Papers/arxiv_2502_00746.lean` |

## Highlights of Main Declarations

- **Variational inequality & unit-ball displacement bounds (`UnitBall.lean`)**:
  - `Papers.arxiv_2502_00746.EuclideanSpace.hartman_stampacchia` (Theorem 1)
  - `Papers.arxiv_2502_00746.EuclideanSpace.unitBallLowerEstimate_le_unitBallMaxDisplacement` and `Papers.arxiv_2502_00746.EuclideanSpace.not_exists_nonvanishing_unitBallMaxDisplacement_lt` (Theorem 2, Question 1)
  - `Papers.arxiv_2502_00746.EuclideanSpace.planarUnitBallRotation` and exact regime theorems at `±π / 3`, `[-π, π] \ [-π / 3, π / 3]`, and `(-π / 3, π / 3)`
  - `Papers.arxiv_2502_00746.EuclideanSpace.add_sInf_le_sSup_norm_sub_smul` and `Papers.arxiv_2502_00746.EuclideanSpace.not_exists_nonvanishing_norm_sub_smul_le` (Proposition 3, Theorem 6, Question 2)
- **Sharp compact-convex estimates & norm changes (`CompactConvex.lean`)**:
  - `Papers.arxiv_2502_00746.EuclideanSpace.innerBallRadius_add_sInf_le_sSup_sub` (Theorem 3)
  - `Papers.arxiv_2502_00746.EuclideanSpace.forall_nonvanishing_add_sInf_le_sSup_iff_le_innerBallRadius` (Theorem 4)
  - `Papers.arxiv_2502_00746.EuclideanSpace.div_normEquivUpper_add_le_sSup_seminorm` (Theorem 5), `Papers.arxiv_2502_00746.EuclideanSpace.exists_pos_mul_innerBallRadius_add_le_sSup_seminorm` (Corollary 1), and `Papers.arxiv_2502_00746.NormedSpace.exists_pos_forall_pos_exists_compact_convex_le_sSup_sub` (Corollary 2)
- **Infinite-dimensional unboundedness & boundedness phenomena (`SubspaceDisplacement.lean`, `FunctionalDisplacement.lean`, `BoundedDisplacement.lean`)**:
  - `Papers.arxiv_2502_00746.InnerProductSpace.globalMaxDisplacement_eq_top_of_forall_exists_mem_inner_ne_zero` (Theorem 7, Question 3)
  - `Papers.arxiv_2502_00746.NormedSpace.exists_forall_apply_eq_zero_of_globalMaxDisplacement_lt_top` (Theorem 8, Question 4)
  - `Papers.arxiv_2502_00746.NormedSpace.globalGenMaxDisplacement_eq_top_of_finiteDimensional` (Theorem 9, Question 5)
  - `Papers.arxiv_2502_00746.NormedSpace.exists_continuous_nonvanishing_norm_sub_le_one` (Theorem 10) and `Papers.arxiv_2502_00746.InnerProductSpace.exists_continuous_and_linear_genMaxDisplacement_lt_top` (Theorem 11, Question 6)

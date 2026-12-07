# Deep Learning for Subspace Regression (`arXiv:2509.23249v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled theoretical results in Vladimir Fanaskov, Vladislav Trifonov, Alexander Rudikov, Ekaterina Muravleva, and Ivan Oseledets, *"Deep Learning for Subspace Regression"* (`arXiv:2509.23249v4`, `subreg.tex`), strictly inside `namespace Papers.arxiv_2509_23249`.

All definitions, theorems, repairs, and refutations are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), reusing `TauCeti.finiteGrassmannian`, `TauCeti.finiteFullRankFrame`, `TauCeti.finiteGrassmannian.chordalDist`, `Matrix.CompactSVD`, `Matrix.exists_orthogonal_mul_isUpperTriangularRect`, and Mathlib's Picard–Lindelöf ODE theory.

**Formalization scope note:** Every sound mathematical theorem and lemma (Theorem 1, Lemma 1, Theorem 2, and Theorem 3 Parts 1, 4, 5, and 6) is proved in full after local repairs for `eq:loss_properties` (`subreg.tex:75`), the `z` dimension notation in Theorem 1(2) (`subreg.tex:128`), and the negated sign condition in Lemma 1 (`subreg.tex:432`). Theorem 3 Parts 2 and 3 (`subreg.tex:161-162`) are false as stated; both are formally disproved under standard Lean axioms (see [Formalization Notes](#formalization-notes)), with the true positive inequality `countFk ord l + 1 ≤ Module.finrank ℝ (unionSubspaceW ord l)` established alongside.

## Source & Attribution

- **Title**: *Deep Learning for Subspace Regression*
- **Author(s)**: Vladimir Fanaskov, Vladislav Trifonov, Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets
- **Copyright**: Copyright © 2025 Vladimir Fanaskov, Vladislav Trifonov, Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.23249 (`arXiv:2509.23249v4`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Coverage | Key Public Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2509_23249.Defs` | Sections 2.1, 2.2.1, 2.3 | `subspaceOfMatrix`, `IsRightGLEquiv`, `grassmannianOfMatrix`, `frobeniusSq`, `orthProjector`, `IsReducedQR`, `loss1`, `loss2`, `ModeIndex`, `IsPosCoeffs`, `eigenfun`, `eigenEnergy`, `IsValidOrderingSelector`, `canonicalEigenOrder`, `eligibleModes`, `countFk`, `countGk`, `unionSubspaceW` |
| `Papers.arxiv_2509_23249.LossFunctions` | `eq:loss_properties`, Theorem 1 (`subreg.tex:70-77, 123-134, 364-402`) | `loss1_nonneg`, `not_always_loss1_pos`, `loss1_eq_zero_iff`, `loss1_eq_sq_chordalDist`, `loss1OfQR_eq_loss1`, `theorem1_part1`, `loss2_eq_norm_sq_orth_proj`, `loss2_eq_of_isRightGLEquiv`, `integral_loss2_eq_loss1`, `theorem1_nonvacuity_witness` |
| `Papers.arxiv_2509_23249.GeodesicEmbedding` | Appendix B (`subreg.tex:429-491`) | `frobeniusSq_proj_embedding_le`, `frobeniusSq_proj_diff_le_of_matrix_diff`, `GrassmannGeodesicCurve`, `IsGrassmannGeodesicAt`, `exists_geodesic_of_horizontal` |
| `Papers.arxiv_2509_23249.GeodesicLemma` | Lemma 1 (`subreg.tex:429-473`) | `exists_orthonormal_compl_cols`, `lemma1_geodesic_embedding`, `lemma1_constant_curve_counterexample` |
| `Papers.arxiv_2509_23249.SubspaceEmbedding` | Theorem 2 & Appendix C (`subreg.tex:140-143, 475-532`) | `exists_orthogonal_horizontalization`, `theorem2_subspace_embedding`, `theorem2_nonvacuity_witness` |
| `Papers.arxiv_2509_23249.ParametricEigenproblem` | PDE (7) & Theorem 3 Part 1 (`subreg.tex:149-160, 534-594`) | `eigenfun_eq_zero_on_boundary`, `eigenfun_pde`, `integral_eigenfun_mul_eigenfun_unitCube`, `linearIndependent_eigenfun`, `prod_le_of_pos_le`, `countFk_le_divisorSum`, `finrank_unionSubspaceW_eq`, `open_nonTieLocus`, `dense_nonTieLocus`, `locallyConstant_eigenvectorAt_on_nonTieLocus`, `locallyConstant_eigenspaceUpTo_on_nonTieLocus` |
| `Papers.arxiv_2509_23249.ParametricEigenproblemBounds` | Theorem 3 Parts 4–5 (`subreg.tex:163-164, 630-716`) | `card_factorization_tuples_eq`, `divisorSum_le_mul_rpow_logb`, `theorem3_part4_upper_bound`, `IsStrictGapKSubset`, `choose_le_strictGapKSubset_ncard`, `choose_le_countGk`, `theorem3_part5_lower_bound` |
| `Papers.arxiv_2509_23249.ParametricEigenproblemAsymptotics` | Theorem 3 Part 6 (`subreg.tex:165, 718-720`) | `choose_pred_le_countGk`, `choose_pred_add_le_countGk`, `theorem3_part6_eventually`, `theorem3_part6_asymptotic`, `theorem3_nonvacuity_witness` |
| `Papers.arxiv_2509_23249.ParametricEigenproblemRefutations` | Theorem 3 Parts 2–3 (`subreg.tex:161-162`) | `dim1_countFk_eq_one`, `dim1_finrank_unionSubspaceW_eq`, `countFk_add_one_le_finrank_unionSubspaceW`, `theorem3_part2_refuted_dim1`, `theorem3_part2_refuted_dim2_scaleInvariant`, `theorem3_part2_refuted_dim2_exists`, `theorem3_part3_refuted_dim1`, `dim2_countFk_limsup_le`, `theorem3_part3_refuted_dim2`, `theorem3_refutations_nonvacuity_witness` |

## Formalization Notes

This file documents discrepancies between the compiled LaTeX source (`subreg.tex`, `arXiv:2509.23249v4`) and the formalized statements, together with formal standard-Lean-axioms counterexamples and repairs.

### Repairable Statement Discrepancies

### 1. Nonnegativity in `eq:loss_properties` (`subreg.tex:75`, `arXiv:2509.23249v4`)

- **Compiled source text**: `L(A, B) > 0 and L(A, B)=0 iff \mathcal{S}(B)\subset\mathcal{S}(A)`.
- **Discrepancy**: Because `L_1(A, B) = 0` whenever `S(B) ⊆ S(A)`, strict inequality `L(A, B) > 0` fails on included subspaces (note that the prose immediately after Theorem 1 at `subreg.tex:134` writes `L_1(A, B) \geq 0`).
- **Counterexample**: `Papers.arxiv_2509_23249.not_always_loss1_pos` (`LossFunctions.lean`), exhibiting `A = 1 ∈ ℝ^{2 × 2}` and `B = !![1; 0] ∈ ℝ^{2 × 1}` with full column ranks, `subspaceOfMatrix B ≤ subspaceOfMatrix A`, and `¬ (0 < loss1 A B)`.
- **Sharp repair**: `Papers.arxiv_2509_23249.loss1_nonneg` (`0 ≤ loss1 A B`) and `Papers.arxiv_2509_23249.loss1_eq_zero_iff` (`loss1 A B = 0 ↔ subspaceOfMatrix B ≤ subspaceOfMatrix A`), used in `Papers.arxiv_2509_23249.theorem1_part1`.

### 2. Vector Dimension Typo in Theorem 1(2) (`subreg.tex:128`, `arXiv:2509.23249v4`)

- **Compiled source text**: `Let z\in\mathbb{R}^{k} be a random variable ... \left\|A u - Q_{B} z\right\|_2^2 ... where B = Q_{B}R_{B}` (with `A ∈ ℝ^{n×k}`, `B ∈ ℝ^{n×p}`, `Q_B ∈ ℝ^{n×p}`, and `p ≤ k`).
- **Discrepancy & repair**: Forming `Q_B z` requires `z ∈ ℝ^p` rather than `ℝ^k`. All `loss2` definitions (`Defs.lean`) and Theorem 1(2)–(3) results (`LossFunctions.lean`: `loss2_eq_of_isRightGLEquiv`, `integral_loss2_eq_loss1`) type `z` over `Fin p → ℝ`.

### 3. Inverted Speed Condition in Lemma 1 (`le:geodesic_embedding`, `subreg.tex:432`, `arXiv:2509.23249v4`)

- **Compiled source text**: `... \left\|\dot{B}(t)\right\|_{F}^2 \leq \left\|\dot{A}(t)\right\|_{F}^2, where inequality is strict unless \left\|\dot{A}(t)\right\|_{F}^2 \neq 0.`
- **Discrepancy**: `"unless ‖A'(t)‖_F^2 ≠ 0"` literally asserts strict inequality `‖B'(t)‖_F^2 < ‖A'(t)‖_F^2` when `‖A'(t)‖_F^2 = 0`, which is impossible because Frobenius norm squared is nonnegative. Note that Theorem 2 at `subreg.tex:142` states the intended phrasing (`"strict for all points where ‖V'(t)‖_F^2 ≠ 0"`).
- **Counterexample**: `Papers.arxiv_2509_23249.lemma1_constant_curve_counterexample` (`GeodesicLemma.lean`), using the constant geodesic `A t = !![1; 0]` in `Gr(1, 2)` (`‖A'(0)‖_F^2 = 0`), for which every `B : ℝ → Matrix (Fin 2) (Fin 2) ℝ` satisfies `¬ (frobeniusSq (deriv B 0) < frobeniusSq (deriv A 0))`.
- **Sharp repair**: `Papers.arxiv_2509_23249.lemma1_geodesic_embedding` proves `frobeniusSq (deriv B t) ≤ frobeniusSq (deriv A t)` unconditionally and strict reduction `frobeniusSq (deriv A t) ≠ 0 → frobeniusSq (deriv B t) < frobeniusSq (deriv A t)`, together with the ambient extension for all `k₁ < k₂ ≤ n` (handling both `k₂ - k₁ ≤ rank(A'(0))` and `rank(A'(0)) < k₂ - k₁` via zero-speed orthogonal padding).

### 4. Subinterval Cross-Term and Speed Selection in Proof of Theorem 2 (`subreg.tex:479, 490`, `arXiv:2509.23249v4`)

- **Proof note**: At `subreg.tex:479`, the proof expands `‖P_V - P_W‖_F^2` via `‖P_V - P_Z‖_F^2 + ‖P_Z - P_W‖_F^2` without justifying the cross term `2 tr((P_W - P_Z)(P_Z - P_V))`; `Papers.arxiv_2509_23249.frobeniusSq_proj_embedding_le` (`GeodesicEmbedding.lean`) establishes the exact identity using the positive semidefinite remainder `tr((P_W - P_Z) P_V) = ‖(P_W - P_Z) V‖_F^2 ≥ 0`. At `subreg.tex:490`, evaluating the tangent geodesic at an arbitrary endpoint `t_i` can fail strict speed reduction near points where `‖V'(t)‖_F^2 > 0 = ‖V'(t_i)‖_F^2` (or where `V'` decreases inside `[t_i, t_{i+1}]`); `Papers.arxiv_2509_23249.theorem2_subspace_embedding` (`SubspaceEmbedding.lean`) instead centers each piece at a subinterval minimizer `s_i ∈ [t_i, t_{i+1}]` of `‖V_hor'‖_F^2`.

### Counterexamples and Negated Claims (Formalized under Standard Lean Axioms)

### 5. Theorem 3 Part 2 (`th:parametric_eigenproblem` item 2, `subreg.tex:161`, Appendix D.1 `subreg.tex:589-592`, `arXiv:2509.23249v4`)

- **Compiled source claim**: `Let W_l, l > 1 be a subspace obtained by union of V_l for distinct a_1, ..., a_D. Number of vectors in W_l is #_F(l, D) + 1.`
- **Reason it fails**: While `countFk ord l + 1 ≤ Module.finrank ℝ (unionSubspaceW ord l)` holds for all `D ≥ 1, l ≥ 2` (`Papers.arxiv_2509_23249.countFk_add_one_le_finrank_unionSubspaceW`), equality fails both in `D = 1` and in `D ≥ 2`:
  - In `D = 1`, `eigenEnergy 1 a` has no parameter-dependent reorderings (`ord a m = fun _ ↦ ⟨m + 1, ...⟩` for all positive `a`), so `#_F(l, 1) = 1` whereas `dim W_l = l`.
  - In `D = 2` at `l = 9`, the proof at `subreg.tex:589-591` assumes that every mode appearing strictly earlier than position `l` can reappear at position `l` for some `a`. However, both `(1, 3)` (position 8 at `a = (1, 2)`) and `(5, 1)` (position 8 at `a = (1, 4)`) belong to `W_9`, yet on every non-tie coefficient vector `a₁ / a₂ ≠ 1 / 3` neither `(1, 3)` nor `(5, 1)` appears at position 9 (`ord a 8`); they only cross position 9 simultaneously at the three-way tie `a₁ / a₂ = 1 / 3` alongside `(4, 2)`. Thus any scale-invariant ordering selector maps the ray `a₁ / a₂ = 1 / 3` to at most one mode, omitting at least one non-fundamental mode from `S_{F_9}` and forcing `#_F(9, 2) + 2 ≤ dim W_9`.
- **Formal disproofs (`ParametricEigenproblemRefutations.lean`)**:
  - `Papers.arxiv_2509_23249.theorem3_part2_refuted_dim1`: for all `l ≥ 3` and every `IsValidOrderingSelector 1 ord`, `Module.finrank ℝ (unionSubspaceW ord l) ≠ countFk ord l + 1`.
  - `Papers.arxiv_2509_23249.theorem3_part2_refuted_dim2_scaleInvariant` and `Papers.arxiv_2509_23249.theorem3_part2_refuted_dim2_exists`: for `D = 2, l = 9`, refutes `Module.finrank ℝ (unionSubspaceW ord 9) = countFk ord 9 + 1` for every scale-invariant valid selector `ord` (and exhibits an explicit witness `scaledEigenOrder 2`).
  - `Papers.arxiv_2509_23249.theorem3_refutations_nonvacuity_witness`: verifies all standing hypotheses hold jointly on concrete parameters.

### 6. Theorem 3 Part 3 (`th:parametric_eigenproblem` item 3, `subreg.tex:162`, Appendix D.2 `subreg.tex:595-628`, `arXiv:2509.23249v4`)

- **Compiled source claim**: `#_F(k, D) ~ (1 / (D - 1)!) k (log k)^{D - 1}` for fixed `D` and large `k`.
- **Reason it fails**:
  - In `D = 1`, `#_F(k, 1) = 1` for every `k ≥ 1`, so `#_F(k, 1) / k → 0 ≠ 1`.
  - In `D ≥ 2`, the approximation at `subreg.tex:598` replaces the quarter-ellipsoid volume threshold `(V_e / V_s) < k` by the minimal-ellipsoid hyperbola `∏_{j=1}^D i_j ≤ k`. For an ellipse `a₁ z₁² + a₂ z₂² = E` passing through `(i₁, i₂)` in `D = 2`, the normalized quarter-ellipse area is `(π / 4) X Y ≥ (π / 2) i₁ i₂` rather than `i₁ i₂`, omitting the factor `(π / 2)` (and similarly `π^{D/2} / (2^D Γ(D/2 + 1)) * D^{D/2}` in higher `D`). Consequently, for `D = 2`, `#_F(k, 2)` is asymptotically bounded by `(2 / π) k log k` (with elementary lattice rectangles already proving `≤ (128 / 151) k log k + O(k)`), strictly below `k log k`.
- **Formal disproofs (`ParametricEigenproblemRefutations.lean`)**:
  - `Papers.arxiv_2509_23249.theorem3_part3_refuted_dim1_tendsto_zero` and `Papers.arxiv_2509_23249.theorem3_part3_refuted_dim1`: for every `IsValidOrderingSelector 1 ord`, `countFk ord k / k → 0`, hence does not converge to `1`.
  - `Papers.arxiv_2509_23249.dim2_countFk_le_bound`, `Papers.arxiv_2509_23249.dim2_countFk_limsup_le`, and `Papers.arxiv_2509_23249.theorem3_part3_refuted_dim2`: for every `IsValidOrderingSelector 2 ord`, `Filter.limsup (fun k ↦ (countFk ord k : ℝ) / ((k : ℝ) * Real.log k)) Filter.atTop ≤ 128 / 151`, refuting `Filter.Tendsto (...) Filter.atTop (nhds 1)`.
  - Note also two minor index typos in the informal proofs of Lemma 1 and Theorem 3 Part 4: `subreg.tex:434` writes `tr(Σ)` instead of `tr(Σ²)`, and `subreg.tex:643` sums `p = 1 .. D` instead of `p = 1 .. k` (all proved statements use the correct forms).

**Downstream results not formalized (depend on Theorem 3 Parts 2–3)**: None (Sections 3–5 and Appendices E–J describe empirical numerical experiments, datasets, neural network hyperparameters, plots, and tables, with zero additional formal theorems, propositions, lemmas, or corollaries).

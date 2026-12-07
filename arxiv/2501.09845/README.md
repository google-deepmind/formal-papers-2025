# Formalization of `arXiv:2501.09845v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system, standard Lean axioms only) formalization of E. Morotti, D. Evangelista, A. Sebastiani, and E. Loli Piccolomini, *"Adaptive Weighted Total Variation boosted by learning techniques in few-view tomographic imaging"* (`arXiv:2501.09845v1`), exported by [`Papers.arxiv_2501_09845`](Papers/arxiv_2501_09845/) inside namespace `Papers.arxiv_2501_09845`.

## Formalization Notes

Every mathematical discrepancy between the source paper and our Lean 4 formalization is recorded here, followed by non-trivial appendix proof repairs (proved without weakening conclusions or adding source hypotheses) and mathematical generalizations.

---

### A. Statement Repairs (With Compiling Lean Counterexamples)

#### 1. Subdifferential of Isotropic TV (Lemma 3 and Appendix A.2)
1. **Source location**: Section 3 (`4_well-posedness.tex:87-101`), Equation (3.6) (lines 90-96), and Appendix A.2 (`7_appendix_proof.tex:40-70`).
2. **Counterexample & explanation**: At flat pixels `i ∈ Ī(x)` (where `|D x|ᵢ = 0`), the source constrains the dual vector `g ∈ ℝ^{2n}` to have equal components `(c, c)` with `c ∈ [-1, 1]`. This fails both directions of `∂ TV(x)`:
   - *Failure of necessity*: Taking standard `2 × 2` forward differences at `x = 0`, `D† (1, 0, 0, 0; 0, 0, 0, 0) ∈ ∂ TV(0)` is outside `{ D† g | ∀ i ∈ Ī(0), g_i = g_{n+i} = c }` because pairing with `(0, 1, 0, 0)` gives `1` vs `0`.
   - *Failure of sufficiency*: Choosing `c = 1 ∈ [-1, 1]` yields `|(1, 1)|₂ = √2 > 1`; at `x = 0` with `z = (0, 1, 1, 1)`, `⟪D† g, z - 0⟫ = 2 > √2 = TV(z)`, so `D† g ∉ ∂ TV(0)`.
   - (Minor indexing typos also appear at `4_well-posedness.tex:92-94` and `7_appendix_proof.tex:67`, which write `j = n + 1` instead of `j = n + i`.)
3. **Lean 4 counterexample**:
   - `Papers.arxiv_2501_09845.counterexample_tv_gradient_not_necessity` (`Papers/arxiv_2501_09845/ErrataWitnesses.lean`)
   - `Papers.arxiv_2501_09845.counterexample_tv_gradient_not_sufficiency` (`Papers/arxiv_2501_09845/ErrataWitnesses.lean`)
4. **Repaired Lean theorem**:
   - `Papers.arxiv_2501_09845.mem_subdifferential_tvFunctional_iff` (`Papers/arxiv_2501_09845/Optimality.lean`), proving `v ∈ ∂ TV(x) ↔ ∃ g, v = (gradOp D_h D_v)† g` where on `gradMag D_h D_v x i = 0` the components satisfy the Euclidean unit-disk condition `g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2 ≤ 1`.

---

#### 2. Misplaced Hadamard Weights in `∂ R_{Ψ,δ}(x)` (Equation (3.8))
1. **Source location**: Section 3 (`4_well-posedness.tex:111-114`, Equation (3.8); also in commented draft `7_appendix_proof.tex:99-104`).
2. **Counterexample & explanation**: The source asserts `∂ R_{Ψ,δ}(x) = { w(Ψ(y^δ)) ⊙ v | v ∈ ∂ TV(x) } = { w(Ψ(y^δ)) ⊙ D^T g | ... }`, applying the diagonal weights *after* `D^T` rather than *before* `D^T`. By the convex composition subdifferential rule (`D† ∘ diagWeightOp w`), weights sit inside `D†`: `∂ R_{Ψ,δ}(x) = { D† (W g) | ... }`. On `1 × 2` forward differences `D_h x = (x₁ - x₀, 0)` with non-constant weights `w = (w₀, 1)` (`w₀ < 1`), every element `r ∈ ∂ R_{Ψ,δ}(x)` satisfies `r₀ + r₁ = 0` (shift invariance by `(1, 1)`), whereas every `v ∈ ∂ TV((0, 1))` satisfies `v₀ = -1, v₁ = 1`, giving `(w ⊙ v)₀ + (w ⊙ v)₁ = 1 - w₀ ≠ 0`. Hence the two sets are strictly disjoint.
3. **Lean 4 counterexample**:
   - `Papers.arxiv_2501_09845.counterexample_regularizer_subdiff_hadamard` (`Papers/arxiv_2501_09845/ErrataWitnesses.lean`)
4. **Repaired Lean theorem**:
   - `Papers.arxiv_2501_09845.mem_subdifferential_weightedTVReg_iff` (`Papers/arxiv_2501_09845/Optimality.lean`), proving `v ∈ ∂ R_{Ψ,δ}(x) ↔ ∃ g, v = (gradOp D_h D_v)† (diagWeightOp (adaptiveWeights ...) g) ∧ ...`.

---

#### 3. First-Order Optimality Conditions (Lemma 4)
1. **Source location**: Section 3, Lemma 4 (`4_well-posedness.tex:119-128`, Equation (3.9), and lines `75-83` writing `0 ∈ ∂ J_{Ψ,δ}(x*)` without the indicator `ι_X`).
2. **Counterexample & explanation**: Problem (2.7) minimizes over the non-negative orthant `X = {x ∈ ℝⁿ | ∀ i, xᵢ ≥ 0}`, not unconstrained `ℝⁿ`.
   - *Boundary failure*: For `K(x₀, x₁) = x₀ + x₁`, `y = -1`, `λ = 1`, and `1 × 2` forward differences, `x* = (0, 0)` is the constrained minimizer over `X`, yet `-(2/λ) K^T(K x* - y) = (-2, -2)` has nonzero inner product `-4` with `(1, 1)`, whereas `D^T g` is always orthogonal to `(1, 1)`. Thus both `w ⊙ D^T g = -(2/λ) K^T(K x* - y)` and `D^T (W g) = -(2/λ) K^T(K x* - y)` fail without a normal-cone multiplier `ν ∈ N_X(x*)`.
   - *Interior Hadamard failure*: Even when `∀ i, 0 < x*ᵢ` (so `ν = 0`) and Assumption (A.1) holds with `m ≤ n`, the misplaced-weight formula `w ⊙ D^T ḡ = -(2/λ) K^T (K x* - y)` still fails (`ct2x3`, `fwdDiff1D3`, `x* = (1, 2, 2)`, `w₀ < 1`).
3. **Lean 4 counterexample**:
   - `Papers.arxiv_2501_09845.counterexample_optimality_boundary` (`Papers/arxiv_2501_09845/ErrataWitnesses.lean`)
   - `Papers.arxiv_2501_09845.counterexample_optimality_interior_hadamard` (`Papers/arxiv_2501_09845/ErrataWitnesses.lean`)
4. **Repaired Lean theorems**:
   - `Papers.arxiv_2501_09845.mem_minimizerSet_iff_exists_gradDual_normalCone` (`Papers/arxiv_2501_09845/Optimality.lean`) — exact KKT equivalence with `ν ∈ innerFrechetNormalCone (nonnegCone n) xStar` and `diagWeightOp` inside `gradOp` adjoint.
   - `Papers.arxiv_2501_09845.exists_gradDual_normalCone_of_mem_minimizerSet` (`Papers/arxiv_2501_09845/Optimality.lean`) — scaled form `D† (W g) + ν = -(2/λ) K† (K x* - y)`.
   - `Papers.arxiv_2501_09845.exists_gradDual_eq_of_mem_minimizerSet_of_pos` (`Papers/arxiv_2501_09845/Optimality.lean`) — interior specialization (`ν = 0` when `∀ i, 0 < x*ᵢ`).

---

#### 4. Uniqueness Certificate Condition `c ∈ (-1, 1)` (Theorem 2)
1. **Source location**: Section 3, Theorem 2 (`4_well-posedness.tex:156-230`, condition 2 at line `160` and proof at line `225`).
2. **Counterexample & explanation**: The source bounds the Euclidean magnitude of `(c, c)` on flat pixels by `|c| < 1` instead of `√(c² + c²) = √2 |c| < 1` (requiring `c ∈ (-1/√2, 1/√2)` for diagonal pairs, or strictly `g_h i ^ 2 + g_v i ^ 2 < 1` in general). For `c = 1/√2 ∈ (-1, 1)`, `|(c, c)|₂ = 1` does not strictly contract nonzero gradients on `x' ∉ S(x*)`. Using `K(x) = (x₀ + x₂, x₁)`, `D_h = D_v = fwdDiff1D3`, `x* = (3, 3, 1)`, `x' = (2, 3, 2)`, and `y = (4 - √2/2, 3 + √2)`, all source hypotheses hold — including `m ≤ n`, Assumption (A.1), `ker K ∩ S(x*) = {0}`, and `c = 1/√2 ∈ (-1, 1)` satisfying both `w ⊙ D^T ḡ = -(2/λ) K^T(K x* - y)` and `D^T (W ḡ) = -(2/λ) K^T(K x* - y)` — yet `x* ≠ x'` are both strictly positive minimizers. (Additionally, Theorem 2 omits `ν ∈ N_X(x*)` for boundary minimizers and includes unused `Ψ ∈ Rec_{m,n}`.)
3. **Lean 4 counterexample**:
   - `Papers.arxiv_2501_09845.counterexample_unicity_source_c_lt_one_false` (`Papers/arxiv_2501_09845/StabilityErrata.lean`)
4. **Repaired Lean theorems**:
   - `Papers.arxiv_2501_09845.eq_of_mem_minimizerSet` and `Papers.arxiv_2501_09845.minimizerSet_eq_singleton` (`Papers/arxiv_2501_09845/Optimality.lean`), requiring the strict Euclidean disk condition `g (inl i) ^ 2 + g (inr i) ^ 2 < 1` when `gradMag D_h D_v xStar i = 0`, together with the full constrained KKT equation including `ν ∈ innerFrechetNormalCone (nonnegCone n) xStar` (and omitting unused `Ψ ∈ Rec_{m,n}`).

---

#### 5. Reconstructor Stability Missing `y^δ ∈ Y^δ` (Theorem 4 and Corollary 1)
1. **Source location**: Section 3, Theorem 4 (`4_well-posedness.tex:316-318`) and Corollary 1 (`4_well-posedness.tex:344-346`).
2. **Counterexample & explanation**: Both results assume uniform convergence `Ψ_k → Ψ*` (resp. `|D Ψ_k| → |D Ψ*|`) **only over `Y^δ = {z ∈ ℝᵐ | inf_{x ∈ X} ‖K x - z‖₂ ≤ δ}`**, yet state stability for arbitrary data `y^δ` without assuming `y^δ ∈ Y^δ`. Taking `K = I₂`, `δ = 1`, `Ψ_k(z) = (0, max(-z₀ - 1, 0))`, and `Ψ*(z) = 0`, we have `Ψ_k = Ψ* = 0` identically on `Y^δ` (since `z₀ ≥ -1` whenever `z ∈ Y^δ`), so both uniform image and gradient convergence assumptions hold with zero discrepancy for all `k`. However, at `y = (-2, 2) ∉ Y^δ`, `Ψ_k(y) = (0, 1) ≠ 0 = Ψ*(y)`, giving constant unique minimizers `x_k = (0, 2 - w₀/2)` whose limit does not minimize `J_{Ψ*, δ}` (where `w₀ = 1` gives `(0, 3/2)`). (Note that Corollary 2 does not suffer from this defect because it posits convergence directly at the fixed observation vector `y^δ`.)
3. **Lean 4 counterexample**:
   - `Papers.arxiv_2501_09845.counterexample_reconstructor_stability_outside_Y_delta` (`Papers/arxiv_2501_09845/StabilityErrata.lean`)
4. **Repaired Lean theorems**:
   - `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_mem_minimizerSet_reconstructor` / `tendsto_of_mem_minimizerSet_reconstructor_of_eq_singleton` (`Papers/arxiv_2501_09845/Stability.lean`)
   - `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_mem_minimizerSet_reconstructor_grad` / `tendsto_of_mem_minimizerSet_reconstructor_grad_of_eq_singleton` (`Papers/arxiv_2501_09845/Stability.lean`)
   all adding `hy : y ∈ consistentDataSet K δ` (and replacing `sup` on the unbounded domain with `∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ z ∈ consistentDataSet K δ, ... ≤ ε` to avoid `Real.sSup` junk values), alongside the non-uniqueness repair in §A.7 below.

---

#### 6. Extraneous `1 / 2` Fidelity Factor in Equation (2.9) (and Commented `6_appendix_CP.tex`)
1. **Source location**: Section 2, Equation (2.9) (`2_model.tex:106`; also commented-out draft `6_appendix_CP.tex:11,43,47,62,67,89,110`, which is excluded via `% \input{6_appendix_CP}` at `main.tex:139`).
2. **Counterexample & explanation**: Whereas the model definitions in Equations (1.3), (2.1), and (2.7) (`1_introduction.tex`, `2_model.tex:6,92`) and all optimality, uniqueness, and stability calculations in Section 3 (`4_well-posedness.tex`) use fidelity term `‖K x - y^δ‖₂²` (coefficient `1`), Equation (2.9) equates `J_{Ψ,δ}(x)` to `(1/2) ‖K x - y^δ‖₂² + λ ‖w ⊙ |D x|‖₁`. On `K = D_h = I₁`, `D_v = 0`, `Ψ = 0`, `λ = 1`, `y = 2`, the canonical objective `weightedTVObj` achieves its unique minimum at `x₁ = 3/2`, whereas the `1/2`-scaled objective attains its minimum at `x₂ = 1`. (Additionally, commented-out `6_appendix_CP.tex` contains draft author comments noting constant discrepancies `3/2` vs `1/2` and `1 + 3σ` vs `1 + σ` in the proximal updates.)
3. **Lean 4 counterexample**:
   - `Papers.arxiv_2501_09845.counterexample_2_model_cp_half_factor` (`Papers/arxiv_2501_09845/ErrataWitnesses.lean`)
4. **Canonical definition**:
   - `Papers.arxiv_2501_09845.weightedTVObj` (`Papers/arxiv_2501_09845/Model.lean`), matching Equations (1.3), (2.1), (2.7), and all of Section 3 with fidelity coefficient `1`.

---

#### 7. Uniqueness and Full-Sequence Convergence in Stability Theorems (Theorems 3–4 and Corollaries 1–2)
1. **Source location**: Section 3 (`4_well-posedness.tex:8-10`, outline statements `x^*_{Ψ, δ} → x^*_{Ψ, 0}` and `x^*_{Ψ, δ} → x^*_{Ψ*, δ}`), Theorem 3 (`4_well-posedness.tex:256-261,289`), Theorem 4 (`4_well-posedness.tex:316-322,339`), Corollary 1 (`4_well-posedness.tex:344-348`), and Corollary 2 (`4_well-posedness.tex:357-366`). (Likewise Lemma 8 at `4_well-posedness.tex:248-250` and Lemma 10 at `4_well-posedness.tex:308-310` speak of "the unique minimizer", though boundedness itself holds without uniqueness.)
2. **Counterexample & explanation**: All four stability results assert that, without invoking any uniqueness certificate from Theorem 2, every perturbed functional admits a unique minimizer `x_k` and `{x_k}` converges (or has a subsequence converging) to "the unique minimizer" of the limiting functional `J_{Ψ,0}` (resp. `J_{Ψ*,δ}` or `J_{GT,δ}`). In reality, Assumption (A.1) alone (`ker K ∩ ker D = {0}`) does not force uniqueness when `ker K ≠ {0}`, even when all remaining hypotheses of the source statements hold (`m ≤ n`, `0 < η`, `0 < p < 1`, `0 < λ`, `0 < δ`, `Ψ_k, Ψ* ∈ Rec_{m,n}`, `y₀ ∈ Y^δ`, `Ψ_k → Ψ*` uniformly on all `ℝᵐ` in both image and gradient-magnitude norms, `imageLoss, gradLoss → 0`, and every perturbed iterate `x_k` is the unique minimizer at step `k`):
   - *Noise stability (Theorem 3)*: On `ct2x3` (`2 × 3` matrix with `ker K ≠ {0}`) and `fwdDiff1D3` with Lipschitz `Ψ(z) = (max(-(z₀ - y₀,₀), 0), 0, max(z₀ - y₀,₀, 0)) ∈ Rec_{2,3}`, `η = 1`, `p = 1/2`, `λ = 1`, `y₀ = (4 - √2/2, 3 + √2) = K(0, 3 + √2, 4 - √2/2)`, the noiseless problem admits two distinct minimizers `x_A = (3, 3, 1)` and `x_B = (1, 3, 3)` (`J_{Ψ,0}` has non-unique solutions), while `y_k = y₀ + ((-1)^k r_k, 0)` with `r_k = 1 / (4(k + 1))` and `δ_k = r_k → 0` induces a unique minimizer `x_k` at every step `k` whose even subsequence converges to `x_A` and odd subsequence converges to `x_B`, so `(x_k)` does not converge.
   - *Reconstructor and ground-truth stability (Theorem 4, Corollary 1, Corollary 2)*: With the same `ct2x3`, `fwdDiff1D3`, `y₀ ∈ consistentDataSet ct2x3 1` (`δ = 1`), `x^{GT} = 0`, limiting constant reconstructor `Ψ* = 0`, and alternating constant reconstructors `Ψ_k ≡ (0, 0, r_k)` (even `k`) and `Ψ_k ≡ (r_k, 0, 0)` (odd `k`), both `sup_{z ∈ Y^δ} ‖Ψ_k(z) - Ψ*(z)‖₁ = r_k → 0` and `sup_{z ∈ Y^δ} ‖|D Ψ_k(z)| - |D Ψ*(z)|‖₁ = r_k √2 → 0` (and `imageLoss, gradLoss → 0` against `x^{GT} = 0` at `y₀`), each perturbed problem admits a unique minimizer `x_k`, yet the limiting problem admits both `x_A ≠ x_B` as minimizers with `x_{2j} → x_A` and `x_{2j+1} → x_B`, so full convergence fails.
3. **Lean 4 counterexample**:
   - `Papers.arxiv_2501_09845.counterexample_noise_stability_nonuniqueness` (`Papers/arxiv_2501_09845/StabilityErrata.lean`)
   - `Papers.arxiv_2501_09845.counterexample_reconstructor_stability_nonuniqueness` (`Papers/arxiv_2501_09845/StabilityErrata.lean`)
4. **Repaired Lean theorems**:
   - Unconditional subsequence convergence into `minimizerSet` (without extra uniqueness hypotheses):
     - `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_mem_minimizerSet_noise` & `exists_tendsto_subseq_of_mem_minimizerSet_noise_reconstructor` (`Papers/arxiv_2501_09845/Stability.lean`)
     - `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_mem_minimizerSet_reconstructor` (`Papers/arxiv_2501_09845/Stability.lean`)
     - `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_mem_minimizerSet_reconstructor_grad` (`Papers/arxiv_2501_09845/Stability.lean`)
     - `Papers.arxiv_2501_09845.exists_tendsto_subseq_of_tendsto_gt` & `exists_tendsto_subseq_of_tendsto_loss` (`Papers/arxiv_2501_09845/Stability.lean`)
   - Full-sequence convergence under the explicit singleton-limit hypothesis `minimizerSet ... = {xStar}`:
     - `Papers.arxiv_2501_09845.tendsto_of_mem_minimizerSet_noise_of_eq_singleton` (`Papers/arxiv_2501_09845/Stability.lean`)
     - `Papers.arxiv_2501_09845.tendsto_of_mem_minimizerSet_reconstructor_of_eq_singleton` (`Papers/arxiv_2501_09845/Stability.lean`)
     - `Papers.arxiv_2501_09845.tendsto_of_mem_minimizerSet_reconstructor_grad_of_eq_singleton` (`Papers/arxiv_2501_09845/Stability.lean`)
     - `Papers.arxiv_2501_09845.tendsto_of_tendsto_gt_of_eq_singleton` & `tendsto_of_tendsto_loss_of_eq_singleton` (`Papers/arxiv_2501_09845/Stability.lean`)

---

### B. Proof Gaps in Valid Source Statements (Repaired Without Adding Source Hypotheses)

1. **Lemma 2 / Appendix A.1 (`7_appendix_proof.tex:14-26`)**: The appendix proof splits `‖x_k‖ → ∞` into `x_k ∉ ker K` or `x_k ∉ ker(W D)` and asserts coercivity of `‖K x - y^δ‖²` on `ker(K)^c` and `R_{Ψ,δ}` on `ker(D)^c` separately (false along sequences approaching `ker K`). Repaired cleanly via unit-sphere compactness (`exists_pos_mul_norm_le_norm_add_tvFunctional`, `Existence.lean`) yielding `c * ‖x‖ ≤ ‖K x‖ + TV(x)` under Assumption (A.1).
2. **Lemma 8 / Appendix A.5 and Lemma 10 / Appendix A.7 (`7_appendix_proof.tex:239-252,278-289`)**: Both appendix proofs pass from boundedness failure directly to `‖x_k‖ → ∞` without subsequence extraction and invoke coercivity of each individual functional `J_k` to conclude `J_k(x_k) → ∞`, overlooking the dependence of `J_k` on varying `y^{δ_k}` and weights `w(Ψ_k(y))` (`inf_i w(Ψ_k(y))_i` is not proved uniformly positive in the source), as well as the implicit global-Lipschitzness assumption `L_w` and `M := 4 J_{Ψ*,δ}(x̄) + 1` in `4_well-posedness.tex:279,324-331`. Repaired rigorously without any new assumptions via a uniform ray-recession contradiction (`isBounded_range_of_mem_minimizerSet`, `Stability.lean`).
3. **Ray-sum verification of Assumption (A.1) (`4_well-posedness.tex:26-31`)**: The prose justifies Assumption (A.1) using `x_j ≥ 0` on `ker(D)` (constant images), whereas on `ker(D)` it actually holds on all of `ℝⁿ` without `x_j ≥ 0` provided at least one ray trajectory `L_{i₀}` is nonempty (`ker_inter_gradOp_eq_bot_of_ray_sum`, `ErrataWitnesses.lean`).

---

### C. Mathematical Generalizations Over the Source

* Proposition 1: `adaptiveWeights_mem_Ioc_and_eq_one_iff` (`Model.lean`) drops `0 < p` and holds for all `p < 1`; the gradient/image Lipschitz bounds (`sum_abs_adaptiveWeights_sub_le*`) hold for all `p ≤ 1`.
* Lemma 1, Lemma 2, and Theorem 1: `ker_diagWeightOp_comp_gradOp` (`Model.lean`), `weightedTVObj_coercive` (`Existence.lean`), and `exists_mem_minimizerSet` (`Existence.lean`) hold for all `p : ℝ` and arbitrary `Ψ` (dropping `p ∈ (0, 1)` and unused `Ψ ∈ Rec_{m,n}`).
* Lemma 5 and Lemma 6: `sub_mem_ker_of_mem_minimizerSet` (`Existence.lean`) and `weightedTVReg_eq_of_mem_minimizerSet` (`Existence.lean`) drop Assumption (A.1), `Ψ ∈ Rec_{m,n}`, and `p ∈ (0, 1)` (requiring `0 < η` to match Equation (2.6) and guard against `0 / 0`, plus `0 ≤ lam` / `0 < lam`); `constGradSubspace` (`Model.lean`) is a `Submodule` for every `x : EuclideanSpace ℝ (Fin n)`.
* Lemma 7 and Lemma 9: `weightedTVObj_le_weightedTVObj_noise` and `weightedTVObj_le_weightedTVObj_reconstructor` (`Stability.lean`) hold for all `x : EuclideanSpace ℝ (Fin n)`, `0 < η`, `0 ≤ lam`, and `p : ℝ`.
* Lemma 8 and Lemma 10: `isBounded_range_of_mem_minimizerSet_noise` and `isBounded_range_of_mem_minimizerSet_reconstructor` (`Stability.lean`) are proved for arbitrary `(Ψ_k)` and bounded `(y_k)` without uniqueness or convergence hypotheses, for all `p : ℝ`.
* Theorem 3, Theorem 4, Corollary 1, and Corollary 2: generalized (together with the §A.7 non-uniqueness/non-convergence repair) to all `p : ℝ`, signed perturbations `‖y_k - y_0‖ ≤ δ_k → 0`, pointwise `ContinuousAt Ψ y₀` in noise stability, unconditional subsequence convergence into `minimizerSet`, and full convergence under singleton limit `minimizerSet = {x*}`, plus explicit supervised `imageLoss` / `gradLoss` convergence theorems (`exists_tendsto_subseq_of_tendsto_loss`, `tendsto_of_tendsto_loss_of_eq_singleton`, `Stability.lean`).

## Source & Attribution

- **Title**: *Adaptive Weighted Total Variation boosted by learning techniques in few-view tomographic imaging*
- **Author(s)**: Elena Morotti, Davide Evangelista, Andrea Sebastiani, Elena Loli Piccolomini
- **Copyright**: Copyright © 2025 Elena Morotti, Davide Evangelista, Andrea Sebastiani, Elena Loli Piccolomini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09845v1 (`arXiv:2501.09845v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Dependencies

- `Mathlib.Analysis.InnerProductSpace.Adjoint`, `Mathlib.Analysis.Calculus.Deriv.Pow`, `Mathlib.Analysis.SpecialFunctions.Pow.Deriv`
- `TauCeti.Analysis.Convex.EffectiveDomain` (convex subdifferential definitions and characterization)
- `PaperLib.Analysis.Convex.{CompositionSubdiff,FenchelRockafellar}` (convex sum and composition subdifferential calculus)
- `PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus` (`innerFrechetNormalCone` and convex normal cone characterizations)

## Architecture

| Module | Role |
|:--- |:--- |
| [`Model.lean`](Papers/arxiv_2501_09845/Model.lean) | Non-negative orthant `nonnegCone`, discrete 2D gradient `gradOp`, isotropic `tvFunctional`, `adaptiveWeights` (Proposition 1), Lipschitz `reconstructorSet`, `diagWeightOp` & kernel invariance `ker_diagWeightOp_comp_gradOp` (Lemma 1), `weightedTVReg`, `weightedTVObj`, `minimizerSet`, `constGradSubspace` (Lemma 6), `consistentDataSet`, `imageLoss`, `gradLoss` |
| [`Existence.lean`](Papers/arxiv_2501_09845/Existence.lean) | Positive norm bound from Assumption (A.1), coercivity (Lemma 2), sublevel compactness, existence (Theorem 1), and solution-set invariance (Lemma 5) |
| [`Optimality.lean`](Papers/arxiv_2501_09845/Optimality.lean) | Exact subdifferentials `∂ TV(x)` and `∂ R_{Ψ,δ}(x)` (Lemma 3, Appendix A.2, Equation (3.8)), KKT optimality conditions over `nonnegCone` (Lemma 4), and uniqueness under strict dual certificates (Theorem 2) |
| [`Stability.lean`](Papers/arxiv_2501_09845/Stability.lean) | Data & reconstructor perturbation inequalities (Lemma 7, Lemma 9), ray-recession boundedness (Lemma 8, Lemma 10), noise stability (Theorem 3), reconstructor stability (Theorem 4, Corollary 1, Corollary 2), and `imageLoss`/`gradLoss` convergence bridges |
| [`ErrataWitnesses.lean`](Papers/arxiv_2501_09845/ErrataWitnesses.lean) | Nonnegative ray-sum CT verification of Assumption (A.1) and compiling Lean counterexamples for the subdifferential, KKT optimality, and fidelity-factor discrepancies |
| [`StabilityErrata.lean`](Papers/arxiv_2501_09845/StabilityErrata.lean) | Compiling Lean counterexamples for the Theorem 2 `c ∈ (-1, 1)` condition, outside-`Y^δ` reconstructor stability failure, and noise/reconstructor stability non-uniqueness and non-convergence |
| [`NonVacuity.lean`](Papers/arxiv_2501_09845/NonVacuity.lean) | Joint intended-domain sparse-view 2D tomography witness `joint_nonvacuity_sparse_tomography_witness` and Corollary 1–2 instantiation `nonvacuity_corollaries_sparse_tomography` |

## Source Correspondence

| Source statement / equation | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Section 1, Equation (1.2) | `tvFunctional` | Faithful |
| Section 1, Equation (1.3) | `weightedTVObj` + `weightedTVReg_one_eq_tvFunctional` | Faithful |
| Section 2, Equations (2.1)–(2.4), (2.6), (2.7) | `nonnegCone`, `gradOp`, `gradMag`, `adaptiveWeights`, `reconstructorSet`, `weightedTVReg`, `weightedTVObj`, `minimizerSet` | Faithful (`1/2` typo in Equation (2.9) documented in `## Formalization Notes`) |
| Section 2, Proposition 1 | `adaptiveWeights_mem_Ioc_and_eq_one_iff` | Generalizes (`p < 1` instead of `p ∈ (0, 1)`) |
| Section 2.2, Equations (2.12)–(2.13), neural-network + FBP composition | `imageLoss`, `gradLoss`, `comp_mem_reconstructorSet` | Faithful |
| Section 3, Assumption (A.1) & Equation (3.1) | `LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥`, `ker_inter_gradOp_eq_bot_of_nonneg_weights`, `ker_inter_gradOp_eq_bot_of_ray_sum` | Generalizes (ray-sum proof holds on all `ℝⁿ`, not just `X`) |
| Section 3, Lemma 1 | `weight_mul_gradMag_eq_vecGradMag`, `ker_diagWeightOp_comp_gradOp` | Generalizes (`p : ℝ`) |
| Section 3, Lemma 2 (Appendix A.1) | `exists_pos_mul_norm_le_norm_add_tvFunctional`, `weightedTVObj_coercive` | Generalizes (`p : ℝ`; fixes Appendix A.1 proof) |
| Section 3, Theorem 1 | `exists_mem_minimizerSet` | Generalizes (drops unused `Ψ ∈ Rec`, `p ∈ (0, 1)`) |
| Section 3, Lemma 3 & Appendix A.2 | `mem_subdifferential_tvFunctional_iff` | Repaired (counterexamples in `ErrataWitnesses.lean`) |
| Section 3, Equation (3.8) (`∂ R_{Ψ,δ}`) | `mem_subdifferential_weightedTVReg_iff` | Repaired (counterexample in `ErrataWitnesses.lean`) |
| Section 3, Equation (3.5) (`∂ J_{Ψ,δ}`) | `subdifferential_fidelity_eq`, `subdifferential_weightedTVObj_eq` | Faithful |
| Section 3, Lemma 4 | `mem_minimizerSet_iff_exists_gradDual_normalCone`, `exists_gradDual_normalCone_of_mem_minimizerSet`, `exists_gradDual_eq_of_mem_minimizerSet_of_pos` | Repaired (counterexamples in `ErrataWitnesses.lean`) |
| Section 3, Lemma 5 (Appendix A.3) | `sub_mem_ker_of_mem_minimizerSet`, `weightedTVReg_eq_of_mem_minimizerSet` | Generalizes |
| Section 3, Lemma 6 | `constGradSubspace`, `self_mem_constGradSubspace` | Generalizes (holds for all `x ∈ ℝⁿ`) |
| Section 3, Theorem 2 | `eq_of_mem_minimizerSet`, `minimizerSet_eq_singleton` | Repaired (counterexample in `StabilityErrata.lean`) |
| Section 3, Lemma 7 (Appendix A.4) | `weightedTVObj_le_weightedTVObj_noise` | Generalizes |
| Section 3, Lemma 8 (Appendix A.5) | `isBounded_range_of_mem_minimizerSet_noise` | Generalizes (fixes Appendix A.5 proof gap; holds without uniqueness) |
| Section 3, Theorem 3 | `exists_tendsto_subseq_of_mem_minimizerSet_noise`, `exists_tendsto_subseq_of_mem_minimizerSet_noise_reconstructor`, `tendsto_of_mem_minimizerSet_noise_of_eq_singleton` | Repaired (non-uniqueness counterexample in `StabilityErrata.lean`) |
| Section 3, Lemma 9 (Appendix A.6) | `weightedTVObj_le_weightedTVObj_reconstructor` | Generalizes |
| Section 3, Lemma 10 (Appendix A.7) | `isBounded_range_of_mem_minimizerSet_reconstructor` | Generalizes (fixes Appendix A.7 proof gap; holds without uniqueness) |
| Section 3, Theorem 4 | `exists_tendsto_subseq_of_mem_minimizerSet_reconstructor`, `tendsto_of_mem_minimizerSet_reconstructor_of_eq_singleton` | Repaired (`y ∈ Y^δ` & non-uniqueness counterexamples in `StabilityErrata.lean`) |
| Section 3, Corollary 1 | `exists_tendsto_subseq_of_mem_minimizerSet_reconstructor_grad`, `tendsto_of_mem_minimizerSet_reconstructor_grad_of_eq_singleton` | Repaired (`y ∈ Y^δ` & non-uniqueness counterexamples in `StabilityErrata.lean`) |
| Section 3, Corollary 2 | `exists_tendsto_subseq_of_tendsto_gt`, `tendsto_of_tendsto_gt_of_eq_singleton`, `exists_tendsto_subseq_of_tendsto_loss`, `tendsto_of_tendsto_loss_of_eq_singleton` | Repaired (non-uniqueness counterexample in `StabilityErrata.lean`) |

Section 4 (`5_numerical-results.tex`), empirical tables/experiments in Section 2.1 (`2_model.tex:136-224`), and the commented-out draft `6_appendix_CP.tex` (`main.tex:139`) report numerical benchmarks or excluded draft notes rather than formal mathematical theorems.

## Joint Non-Vacuity Summary

- Each of the seven mathematical discrepancies documented in `## Formalization Notes` is accompanied by a compiling Lean counterexample in [`ErrataWitnesses.lean`](Papers/arxiv_2501_09845/ErrataWitnesses.lean) or [`StabilityErrata.lean`](Papers/arxiv_2501_09845/StabilityErrata.lean).
- [`joint_nonvacuity_sparse_tomography_witness`](Papers/arxiv_2501_09845/NonVacuity.lean) constructs a genuinely underdetermined `3 × 4` sparse-view 2D tomography problem (`ker K ≠ ⊥`, standard `2 × 2` forward differences, ray-sum Assumption (A.1), non-constant Lipschitz reconstructor `Ψ ∈ Rec_{3,4}`, strictly positive `y ∈ consistentDataSet K 1`, heterogeneous adaptive weights in `(0, 1]`, strictly positive non-flat image `x*` with non-empty flat set and non-zero TV, strict dual certificate with `ν = 0`, and unique minimizer `minimizerSet = {x*}`), and [`nonvacuity_corollaries_sparse_tomography`](Papers/arxiv_2501_09845/NonVacuity.lean) directly instantiates Corollary 1 and Corollary 2 on a varying sequence of reconstructors converging to `Ψ`.

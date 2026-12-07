# The Algebra and the Geometry Aspect of Deep Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, propositions, lemmas, corollaries,
and proofs in Tsemo Aristide, *The algebra and the geometry aspect of Deep learning*
(`arXiv:2510.18862v1`, submitted 2025-10-21).

## Scope

- **Formalized mathematical scope**: All mathematical theorems, propositions, lemmas, corollaries,
  and associated definitions and proofs in Sections 1–8 of `neural.tex`
  are formalized inside `namespace Papers.arxiv_2510_18862` on canonical upstream carriers
  (`EuclideanSpace ℝ (Fin n)`, `Matrix.frobeniusInnerProductSpace`, `HasGradientAt`, `Real.sigmoid`,
  `Real.relu`, `Finset.softmax`, `Distribution`, `MeasureTheory.signedRieszMarkovEquiv`,
  `MeasureTheory.Measure.ext_of_charFun`, `MvPolynomial`, `WalkingParallelPair`, and
  `CategoryTheory.MonoidalCategory`). `IsGoodDecisionBoundary` formalizes Definition 5.4 in the
  binary polynomial hypersurface setting introduced in Section 1.
- **Non-theorem prose boundaries**: Narrative historical background, theorem-free optimizer update
  recipes (Section 1.1.2–1.1.4: Momentum, RMSProp, ADAM), theorem-free `L^p`-regularization and
  dropout remarks (Section 5), Python/PyTorch software library remarks, empirical malaria/pneumonia
  X-ray benchmarks (Section 6), informal NLP/LLM training commentary (Section 7), and informal
  remarks referencing external homotopical model structures on graphs (Section 8) are non-theorem
  prose and are not turned into synthetic statements. Five compiled mathematical discrepancies found
  during formalization are documented with compiling counterexamples and proved repairs in
  `## Formalization Notes`.

## Module Map

| Module | Source section(s) | Key formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_18862.lean` | Umbrella | Re-exports all six modules of `Papers.arxiv_2510_18862`. |
| `Papers/arxiv_2510_18862/MatrixCalculus.lean` | Sections 1 & 3 | Local strict decrease of gradient descent (`gradient_descent_strict_decrease`), adjoint chain rule (`hasGradientAt_comp`), Frobenius trace duality (`matrixTraceDualEquiv`, `matrixTraceStrongDualEquiv`, `hasGradientAt_matrix_of_trace_fderiv`), binary logistic regression loss and gradients (`hasGradientAt_logisticLoss_weight`, `hasDerivAt_logisticLoss_bias`). |
| `Papers/arxiv_2510_18862/Perceptron.lean` | Section 2 | Linear and affine separability, Novikoff's convergence theorem and mistake bound `R² / d²` (`perceptron_linear_terminates_with_bound`, Theorem 2.1), homogeneous lift for affinely separable data (`perceptron_affine_terminates`, Corollary 2.2), strict-inequality counterexample (`strictPerceptronPass_erratum_counterexample`), Min–Max and Standard feature scalers (Remark). |
| `Papers/arxiv_2510_18862/DeepBackprop.lean` | Section 4 | Layered network architectures (`DeepNetworkArchitecture`, Definition 4.1), recursive forward pass and cross-entropy loss, Softmax Jacobian (`hasFDerivAt_vecSoftmax`, Lemma 4.1), distributional derivative of ReLU (`relu_distributional_deriv`, Proposition 5.2), exact backpropagation gradients (`backprop_hidden_grad`, `backprop_preAct_grad`, `backprop_weight_grad`, `backprop_bias_grad`, `hasGradientAt_networkCrossEntropyLoss_weight`), `1 / N` scaling counterexample (`backprop_lastLayer_invN_erratum_counterexample`), zero-initialization symmetry collapse (`zero_init_symmetry_collapse`, Remark). |
| `Papers/arxiv_2510_18862/UniversalApprox.lean` | Section 5 | Cybenko's universal approximation theorem (`cybenko_discriminatory`, `cybenko_universal_approximation`, Theorem 5.1) with proof-step counterexamples (`sigmoid_rescaled_not_tendsto_openHalfSpace`, `openHalfSpaces_not_isPiSystem_fin2`, `openHalfSpaces_inter_closedBall_not_isPiSystem_fin2`), ReLU density (`dense_reluNetSubspace`, Corollary 5.2), exact finite-dataset argmax classification (`exists_neuralNetwork_exact_argmax`, `exists_reluNetwork_exact_argmax`, Corollary 5.3), minimal-degree binary algebraic decision boundaries (`IsGoodDecisionBoundary`, `exists_goodDecisionBoundary_of_feasible`, Definition 5.4). |
| `Papers/arxiv_2510_18862/ConvolutionalAndRecurrent.lean` | Sections 6 & 7 | 2D multi-channel convolution (`conv2d`, `conv2dLinearMap`, Definition 6.1) and parameter economy, zero padding, max/average pooling, batch normalization, flatten equivalence, simple RNN BPTT Jacobian product (`hasFDerivAt_rnnEvolvedHidden`, `rnn_jacobianProd_norm_bound`), LSTM and GRU gate bounds, scaled dot-product attention (`scaledDotProductAttention_row_eq_convex_comb`), and single-head transformer block (`transformerBlock`). |
| `Papers/arxiv_2510_18862/GraphNetworks.lean` | Section 8 | Directed graphs and presheaf equivalence (`directedGraphEquivPresheaf`, Definition 8.1), cycle graphs and acyclicity (`cycleGraph`, `IsAcyclic`, `isAcyclic_layeredDnnGraph`, `not_isAcyclic_simpleRnnGraph`, Definition 8.2), layered GNNs unifying DNNs and RNNs (`GraphNeuralNetwork`, `dnnToGNN`, `rnnToGNN`, Definition 8.3), naive union counterexample (`naiveNetUnion_not_boundary_preserving`), and repaired monoidal open-graph cobordism category (`NetCat`, `instCategoryNetCat`, `instMonoidalCategoryNetCat`). |

## Formalization Notes

Source inspected: Tsemo Aristide, *The algebra and the geometry aspect of Deep learning*,
`arXiv:2510.18862v1` (`neural.tex`, submitted 2025-10-21).

The five items below record mathematical discrepancies in the compiled source text where a stated
algorithmic condition, formula, proof step, or categorical construction fails under the paper's
standing assumptions. Each entry links to a compiling counterexample and the repaired formalization.

### 1. Perceptron Misclassification Check (`Section 2, Perceptron Algorithm`, `neural.tex:502`)

- **Source statement**: The algorithm initializes `w ← 0`, `b ← 0` (`neural.tex:494`) and triggers
  an update only under the strict inequality `(⟨w, x⟩ + b) f(x) < 0` (`neural.tex:502`).
- **Note**: On the first pass from `(w, b) = (0, 0)`, every point satisfies
  `(⟨0, x⟩ + 0) f(x) = 0`, which is not strictly negative. Hence `m = 0` after the first pass and the
  algorithm halts immediately at `(0, 0)` without separating any nonempty linearly separable
  dataset. (The proof of Theorem 2.1 at `neural.tex:562` uses the non-strict condition
  `f(x_i) ⟨w_{i-1}, x_i⟩ ≤ 0`.)
- **Counterexample**: `Papers.arxiv_2510_18862.strictPerceptronPass_erratum_counterexample`
  (`Papers/arxiv_2510_18862/Perceptron.lean`) constructs the nonempty, binary-labeled, linearly
  separable singleton `S = {(1)} ⊂ ℝ¹` with `f ≡ 1`, showing `strictPerceptronPass f [x₀] 0 0 = (0, 0, 0)`
  while `(⟨0, x₀⟩ + 0) f(x₀) = 0` fails strict separation.
- **Formalization**: Using the non-strict misclassification test `(⟨w, x⟩ + b) f(x) ≤ 0`
  (`perceptronStep`, `linearPerceptronStep`), Novikoff's convergence bound and finite termination
  hold in `perceptron_linear_terminates_with_bound` (Theorem 2.1) and `perceptron_affine_terminates`
  (Corollary 2.2).

### 2. Omitted `1 / N` Factor in Final-Layer Backpropagation (`Section 4`, `neural.tex:1086–1102`)

- **Source statement**: After deriving `dL / dZ_d = (1 / N) (Ŷ - Y)ᵀ` at `neural.tex:1074` for the
  batch-averaged cross-entropy loss `L = -(1 / N) ∑_i ∑_j y_{ij} log(ŷ_{ij})` (`neural.tex:979`),
  the subsequent displays at `neural.tex:1086–1102` omit `1 / N`, writing
  `dL / dW_d(U) = tr((Ŷ - Y)ᵀ H_{d-1} U)`, `∇L(W_d) = H_{d-1}ᵀ (Ŷ - Y)`, and
  `∇L_{b_d} = ∑_{i=1}^N (Ŷ - Y)`.
- **Note**: For any batch size `N ≥ 2` with nonzero residual `Ŷ - Y`, the unnormalized
  formula disagrees with the true Fréchet derivative and gradient of the averaged cross-entropy loss
  by a factor of `N`.
- **Counterexample**: `Papers.arxiv_2510_18862.backprop_lastLayer_invN_erratum_counterexample`
  (`Papers/arxiv_2510_18862/DeepBackprop.lean`) evaluates `N = 2`, `n_{d-1} = 1`, `n_d = 2` with
  one-hot labels `Y = !![1, 0; 1, 0]`, `H_{d-1} = !![1; 1]`, `W_d = 0`, `b_d = 0`, and direction
  `U = !![1, 0]`, proving `fderiv = -1 / 2` whereas `tr((Ŷ - Y)ᵀ H_{d-1} U) = -1`.
- **Formalization**: Retaining the `1 / N` factor in the base layer (`hasFDerivAt_lastLayer_weight`,
  `hasFDerivAt_lastLayer_bias`, `backpropGradZ_last`) yields exact Fréchet derivatives and
  Frobenius gradients across all layers (`hasGradientAt_networkCrossEntropyLoss_weight`,
  `fderiv_networkCrossEntropyLoss_bias`).

### 3. Pointwise Limit of `σ(u (aᵀ x + b))` on the Boundary Hyperplane (`Section 5, Theorem 5.1`, `neural.tex:1321`)

- **Source statement**: In the proof of Theorem 5.1 (Cybenko), for the open half-space
  `H = {x ∈ ℝⁿ : aᵀ x + b > 0}` and `σ_u(t) = σ(u t)`, `neural.tex:1321` claims
  `σ_u(aᵀ x + b) → 1_H(x)` pointwise as `u → +∞`, and concludes `μ(H ∩ K) = 0` at `neural.tex:1329`.
- **Note**: For any point `x` on the hyperplane `aᵀ x + b = 0`, `σ_u(aᵀ x + b) = σ(0)` is
  constant in `u`, so it fails to converge to `1_H(x) = 0` whenever `σ(0) ≠ 0` (for example, the
  logistic sigmoid satisfies `σ(0) = 1 / 2`). Consequently, the bounded convergence limit is
  `μ(H ∩ K) + σ(0) μ({aᵀ x + b = 0} ∩ K) = 0` rather than `μ(H ∩ K) = 0`.
- **Counterexample**: `Papers.arxiv_2510_18862.sigmoid_rescaled_not_tendsto_openHalfSpace`
  (`Papers/arxiv_2510_18862/UniversalApprox.lean`) proves that for `σ = Real.sigmoid`,
  `a = e_0 ∈ ℝ¹`, `b = 0`, and `x = 0`, `σ(u (⟨a, x⟩ + b)) = 1 / 2` for all `u : ℝ` and does not
  converge to `1_H(0) = 0`.
- **Formalization**: Following Cybenko (1989), `cybenko_discriminatory` takes limits of
  `σ(k (⟨a, x⟩ + b) + θ)` for arbitrary `θ ∈ ℝ`, obtaining the balance identity
  `ν⁺(H) + σ(θ) ν⁺(Z) = ν⁻(H) + σ(θ) ν⁻(Z)` for all `θ` (where `H = {⟨a, x⟩ + b > 0}` and
  `Z = {⟨a, x⟩ + b = 0}`), chooses two offsets `θ₁, θ₂ ∈ ℝ` with `σ(θ₁) < 1 / 2 < σ(θ₂)` (using
  `σ → 0` at `-∞` and `σ → 1` at `+∞`), and subtracts the two equations to isolate
  `ν⁺(Z) = ν⁻(Z)` and hence `ν⁺(H) = ν⁻(H)`.

### 4. Open Half-Spaces Do Not Form a `π`-System in `ℝⁿ` for `n ≥ 2` (`Section 5, Theorem 5.1`, `neural.tex:1338–1340`)

- **Source statement**: In the proof of Theorem 5.1, `neural.tex:1338–1340` asserts that
  `ℋ = {H ∩ K : H is a half-space in ℝⁿ}` is a `π`-system generating the Borel `σ`-algebra on `K`.
- **Note**: For `n ≥ 2`, the intersection of two non-parallel open half-spaces (for example,
  the open first quadrant `{x_0 > 0} ∩ {x_1 > 0}` in `ℝ²`, or its intersection with a closed ball
  `K = B(0, 2)`) is not itself a single half-space (nor the intersection of `K` with a single
  half-space), so `ℋ` is not closed under finite intersections.
- **Counterexamples**: `Papers.arxiv_2510_18862.openHalfSpaces_not_isPiSystem_fin2` and
  `Papers.arxiv_2510_18862.openHalfSpaces_inter_closedBall_not_isPiSystem_fin2`
  (`Papers/arxiv_2510_18862/UniversalApprox.lean`) prove `¬ IsPiSystem` both for open half-spaces
  in `ℝ²` and for their intersections with `Metric.closedBall 0 2`.
- **Formalization**: In `cybenko_discriminatory`, vanishing on all open half-spaces and hyperplanes
  implies that for every `a ∈ ℝⁿ`, the 1D pushforwards of the positive and negative parts of `μ`
  along `x ↦ ⟨a, x⟩` agree on the generating `π`-system of open rays `{(t, ∞) : t ∈ ℝ}` in `ℝ`, so
  all 1D pushforwards coincide; hence their characteristic functions coincide on `ℝⁿ`, and
  `MeasureTheory.Measure.ext_of_charFun` yields `μ = 0`.

### 5. Naive Set-Union Composition in the Category `Net` (`Section 8`, `neural.tex:2266–2269`)

- **Source statement**: `neural.tex:2266–2269` defines morphisms `A → B` in `Net` as directed
  graphs `F` with `F_in = A` and `F_out = B`, and defines the composite `g ∘ f : A → C` of
  `F : A → B` and `G : B → C` as the set-theoretic union with node set `F_0 ∪ G_0` and arc set
  `F_1 ∪ G_1`.
- **Note**: Without requiring interior vertices of `F` and `G` to be disjoint from one
  another and from the external boundaries (or taking a boundary-glued pushout modulo isomorphism),
  accidental collisions between vertex labels violate the category axioms: overlapping an interior
  node `3` creates a spurious directed `2`-cycle `3 → 1 → 3` from two acyclic graphs, and
  overlapping an interior node of `G'` with an initial node `0 ∈ A` of `F` destroys the source
  boundary so that `(F ∪ G')_in = ∅ ≠ A`, making the composite fail to be a morphism `A → C`.
- **Counterexample**: `Papers.arxiv_2510_18862.naiveNetUnion_not_boundary_preserving`
  (`Papers/arxiv_2510_18862/GraphNetworks.lean`) exhibits acyclic graphs `F` (`0 → 3 → 1`), `G`
  (`1 → 3 → 2`), and `G'` (`1 → 0 → 2`) over `ℕ` with `F_in = {0}`, `F_out = {1} = G_in = G'_in`,
  and `G_out = G'_out = {2}`, proving `¬ IsAcyclic (F ∪ G)`, `1 ∉ (F ∪ G)_in`, and
  `(F ∪ G')_in = ∅`.
- **Formalization**: `NetCat` (`Papers/arxiv_2510_18862/GraphNetworks.lean`) defines morphisms `m ⟶ n` as
  finite open directed graphs equipped with boundary bijections `Fin m ≃ initialNodes F` and
  `Fin n ≃ finalNodes F` modulo boundary-preserving isomorphism, with composition formed by
  disjoint-sum gluing along the shared intermediate boundary `Fin k` (`OpenGraph.comp`), yielding
  verified `CategoryTheory.Category NetCat` and `CategoryTheory.MonoidalCategory NetCat` instances.

#### Classical Fréchet Differentiability of ReLU Layers (`Section 4`, `DeepBackprop.lean`)

- While `relu_distributional_deriv` and `lineDerivCLM_ofFun_relu_eq_ofFun_reluDeriv` establish the
  distributional derivative `reluDeriv` everywhere on `ℝ`, `Real.relu` is not classically
  differentiable at `0` (`not_differentiableAt_relu_zero`). Consequently, the classical Fréchet
  derivative `hasFDerivAt_reluMatrix` and the end-to-end backpropagation theorems
  (`hasGradientAt_suffixCrossEntropy_backpropGradZ`, `hasGradientAt_networkCrossEntropyLoss_weight`,
  and `fderiv_networkCrossEntropyLoss_bias`) include the generic non-vanishing hidden
  pre-activation hypothesis `hZ_ne` (`forwardPreAct d n params X k hk1 hk.le l j ≠ 0` for all
  hidden layers `1 ≤ k < d`).

## Source & Attribution

- **Title**: *The algebra and the geometry aspect of Deep learning*
- **Author(s)**: Tsemo Aristide
- **Copyright**: Copyright © 2025 Tsemo Aristide (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18862 (`arXiv:2510.18862v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

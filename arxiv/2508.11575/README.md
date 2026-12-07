# Activate Me!: Designing Efficient Activation Functions for Privacy-Preserving Machine Learning with Fully Homomorphic Encryption (`arXiv:2508.11575`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, activation-function analyses,
Chebyshev polynomial approximation guarantees, and homomorphic evaluation algorithms in Nges Brian
Njungle and Michel A. Kinsy, *Activate Me!: Designing Efficient Activation Functions for
Privacy-Preserving Machine Learning with Fully Homomorphic Encryption* (`arXiv:2508.11575`).

All results are formally proved with zero `sorry` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Empirical OpenFHE/PyTorch runtime and accuracy benchmarks on
LeNet-5 (MNIST) and ResNet-20 (CIFAR-10) in Section 5 (`main.tex:332-458`, Tables 1–3) are
experimental measurements rather than mathematical theorems and are outside the scope of formal
proof.

## Source & Attribution

- **Title**: *Activate Me!: Designing Efficient Activation Functions for Privacy-Preserving Machine Learning with Fully Homomorphic Encryption*
- **Author(s)**: Nges Brian Njungle, Michel A. Kinsy
- **Copyright**: Copyright © 2025 Nges Brian Njungle, Michel A. Kinsy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11575 (`arXiv:2508.11575v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2508_11575/Defs.lean`: Core definitions and interfaces, reusing `Cslib.Crypto.LWE`,
  `Cslib.Crypto.ModuleLWE`, `TauCeti.Neuromanifold.powerActivation`,
  `TauCeti.Neuromanifold.reluActivation`, and `Polynomial.Chebyshev.T`.
- `Papers/arxiv_2508_11575/Activations.lean`: Analytic and algebraic properties of the square
  activation (Section 4.1) and ReLU activation (Section 4.2).
- `Papers/arxiv_2508_11575/ChebyshevReLU.lean`: Chebyshev polynomial recurrence and orthogonality
  (Equations (4)–(6)), formalization repairs for Equation (7) and Algorithm 2 line 4, and an
  explicit uniform `O(1 / D)` Chebyshev approximation error bound for ReLU on `[-β, β]` using
  `TauCeti.hasSum_chebyshevT_expansion`.
- `Papers/arxiv_2508_11575/HomomorphicEval.lean`: Homomorphic evaluation, multiplicative-depth
  bounds, and approximate CKKS / CKKS–TFHE error theorems for Algorithms 1, 2, and 3, plus
  concrete non-degenerate 4-slot noisy and exact intended-domain witnesses.
- `Papers/arxiv_2508_11575.lean`: Top-level re-export module for `Papers.arxiv_2508_11575`.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2508_11575` | Summary |
| :--- | :--- | :--- |
| §3.2 Eq. (1) (`main.tex:173-178`) | `LWERelation`, `lweRelation_iff_publicMatrix_eq`, `RLWERelation`, `rlweRelation_implies_lweRelation` | LWE equation `As + e = b (mod q)` and Ring-LWE (`d = 1` Module-LWE) via `Cslib.Crypto` |
| §4.1 Eq. (2) & prose (`main.tex:205, 226-228`) | `squareAct`, `squareLayer`, `contDiff_squareAct`, `hasDerivAt_squareAct`, `isLinearMap_deriv_squareAct`, `squareAct_nonneg`, `squareAct_neg`, `not_injective_squareAct`, `tendsto_abs_deriv_squareAct_atTop`, `not_bddAbove_range_abs_deriv_squareAct` | Smoothness, linear derivative `2x`, non-negativity, sign loss, and unbounded derivative |
| §4.1 Algorithm 1 (`main.tex:212-224, 423`) | `ckksSquare`, `depth_ckksSquare`, `depth_ckksSquare_fresh`, `decrypt_ckksSquare_approx`, `decrypt_ckksSquare_exact` | Single multiplication depth (`1`), exact and approximate CKKS square evaluation |
| §4.2 Eq. (3) & prose (`main.tex:194, 236-243`) | `relu`, `reluLayer`, `relu_eq_zero_of_nonpos`, `relu_eq_self_of_nonneg`, `relu_mul_of_nonneg`, `lipschitzWith_relu`, `hasDerivAt_relu_of_pos`, `hasDerivAt_relu_of_neg`, `not_differentiableAt_relu_zero`, `not_exists_polynomial_eval_eq_relu` | Thresholding, positive homogeneity, 1-Lipschitzness, piecewise derivative, non-smoothness, and non-polynomiality |
| §4.2.1 Eqs. (4)–(6) (`main.tex:248-253`) | `chebyshevT_zero_eval`, `chebyshevT_one_eval`, `chebyshevT_recurrence_eval`, `chebyshevT_orthogonal` | Chebyshev recurrence and `L²(measureT)` orthogonality on `[-1, 1]` |
| §4.2.1 Eq. (7) (`main.tex:255-258`) | `chebyshev_eq7_not_root`, `chebyshev_eq7_isExtrOn`, `chebyshev_eq7_counterexample`, `eval_chebyshevT_root`, `chebyshevRoot_mem_Ioo`, `chebyshevRoot_strictAntiOn`, `roots_chebyshevT_eq_image`, `card_roots_chebyshevT`, `mem_Icc_of_isRoot_chebyshevT` | Disproof of literal `cos(k π / n)` roots formula (extrema `±1`) and sharp repair `cos((2k + 1) π / (2n))` |
| §4.2.1 Eq. (8) & Alg. 2 (`main.tex:262-295`) | `scaleInput_mem_Icc`, `scaledReluTarget_scaleInput`, `algo2LiteralExact_ne_relu`, `algo2Literal_counterexample`, `algo2RepairedExact_eq_relu`, `natDegree_chebyshevReluPoly_le`, `abs_eval_chebyshevReluPoly_sub_relu_le`, `abs_eval_scaledChebyshevReluPoly_sub_relu_le`, `chebyshevRelu_uniform_approx`, `abs_eval_scaledChebyshevReluPoly_50_le`, `depth_evalChebyshevT_le`, `depth_ckksChebyshevReLU_le`, `depth_ckksChebyshevReLU_50_fresh`, `decrypt_ckksChebyshevReLU_exact_bound` | Disproof of literal `v ← β * x` scaling, Equation (8) repair, explicit uniform `β / (π (2⌊D/2⌋ + 1))` error bound, logarithmic Chebyshev doubling depth (`≤ 8` at `D = 50`), and homomorphic accuracy |
| §4.3 Algorithm 3 (`main.tex:297-329`) | `schemeSwitchReLU`, `one_sub_ltIndicator_mul_eq_relu`, `one_sub_leIndicator_mul_eq_relu`, `depth_schemeSwitchReLU`, `depth_schemeSwitchReLU_fresh`, `decrypt_schemeSwitchReLU_exact`, `decrypt_schemeSwitchReLU_threshold_exact`, `decrypt_schemeSwitchReLU_approx`, `decrypt_schemeSwitchReLU_fresh_approx` | Depth-`1` CKKS–TFHE scheme-switching ReLU under both `<` and `≤` comparisons, general threshold semantics, and uniform noisy error bound across all real inputs |
| Non-vacuity witnesses | `noisyAffineCKKS_approxCorrect`, `quantizedSchemeSwitchEnv_compareApproxCorrect`, `nonvacuity_noisy_ckks_tfhe_witness`, `nonvacuity_exact_ckks_tfhe_witness` | Concrete 4-slot secret-key noisy CKKS + discrete `ℤ`-quantized TFHE witnesses |

## Formalization Notes

1. **Chebyshev polynomial roots formula (Section 4.2.1, Equation (7), `main.tex:255-258`, `arXiv:2508.11575`)**:
   Equation (7) states that the `n` roots of the degree-`n` Chebyshev polynomial `T_n` of the first
   kind are given by `x_k = cos(k π / n)` for `0 ≤ k < n`. Under the recurrence of Equations
   (4)–(6), evaluating `T_n` at `cos(k π / n)` yields `(-1)^k ≠ 0` for every `n ≥ 1` and every `k`
   (`Papers.arxiv_2508_11575.chebyshev_eq7_not_root`, concretely witnessed at `n = 1, k = 0` in
   `Papers.arxiv_2508_11575.chebyshev_eq7_counterexample`); those points are instead the extrema
   of `T_n` on `[-1, 1]` (`Papers.arxiv_2508_11575.chebyshev_eq7_isExtrOn`). The repaired root
   formula `chebyshevRoot n k = cos((2k + 1) π / (2n))` (`0 ≤ k < n`) gives all `n` distinct simple
   real roots of `T_n`, all lying strictly inside `(-1, 1) ⊆ [-1, 1]`
   (`Papers.arxiv_2508_11575.eval_chebyshevT_root`,
   `Papers.arxiv_2508_11575.roots_chebyshevT_eq_image`,
   `Papers.arxiv_2508_11575.card_roots_chebyshevT`).

2. **Scaling direction in Algorithm 2 line 4 (Section 4.2.1, Equation (8) and Algorithm 2, `main.tex:262-291`, `arXiv:2508.11575`)**:
   Equation (8) (`main.tex:265`) and the accompanying text (`main.tex:262-268`) specify scaling the
   input by `1 / β` to map `[-β, β]` into `[-1, 1]` before applying the Chebyshev approximation of
   `f(z) = β · ReLU(z)`. In the pseudocode of Algorithm 2 line 4 (`main.tex:282`), the branch
   `if β > 1` writes `v ← CKKSMultiply(x, β)` instead of multiplying by `1 / β`. In exact
   arithmetic, multiplying by `β` produces `f(β x) = β^2 · ReLU(x) ≠ ReLU(x)` whenever `β > 1` and
   `x > 0`, and pushes inputs with `1 / β < |x| ≤ β` outside `[-1, 1]`
   (`Papers.arxiv_2508_11575.algo2LiteralExact_ne_relu`, witnessed at `β = 2, x = 1` in
   `Papers.arxiv_2508_11575.algo2Literal_counterexample`). Applying the Equation (8) scaling
   `v = (1 / β) * x` restores domain normalization `v ∈ [-1, 1]` and exact target recovery
   `f(v) = ReLU(x)` for all `β ≥ 1` (`Papers.arxiv_2508_11575.algo2RepairedExact_eq_relu`,
   `Papers.arxiv_2508_11575.scaledReluTarget_scaleInput`,
   `Papers.arxiv_2508_11575.algo2Repaired_arg_mem_Icc`).

3. **Zero-threshold ciphertext in Algorithm 3 (Section 4.3, Algorithm 3, `main.tex:313-329`, `arXiv:2508.11575`)**:
   Algorithm 3 refers to `c_sec` only as "second ciphertext". In the formalization we prove both the
   general threshold semantics when `c_sec` encrypts an arbitrary vector `t`
   (`Papers.arxiv_2508_11575.decrypt_schemeSwitchReLU_threshold_exact`) and the ReLU recovery
   theorems when `c_sec` encrypts the zero vector `0`
   (`Papers.arxiv_2508_11575.decrypt_schemeSwitchReLU_exact` and
   `Papers.arxiv_2508_11575.decrypt_schemeSwitchReLU_approx`).

## Verification

All declarations build and pass Lean 4 module-system, axiom, and linter checks:

```bash
lake build
lake exe module-system Papers.arxiv_2508_11575
lake exe axioms --module Papers.arxiv_2508_11575
lake exe runLinter --no-build
```

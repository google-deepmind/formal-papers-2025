module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_18092.ErrataBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Counterexamples to Convergence Rate and Kernel Lower-Bound Errata

Provides explicit counterexamples on genuine `IsBetaSmooth`, `HasFullRowRank`, overparameterized
($d > b$) instances for the Section 4.2 convergence-rate and Appendix A.5 kernel lower-bound
errata in Qingyu Song, Wei Lin, and Hong Xu, *"Learning Provably Improves the Convergence of
Gradient Descent"* (`arXiv:2501.18092v6`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2501_18092.erratum_coro_over_para_lower_bound`: genuine $2 \times 3$
  counterexample showing `coro:over_para_lower_bound` (`sec/appendix.tex`, lines 2026–2054) vanishes
  when $\nabla F(X_0) \odot \nabla F(X_1) = 0$.
* `Papers.arxiv_2501_18092.erratum_theorem_linear_convergence_rate`: genuine $1 \times 2$
  counterexample satisfying every hypothesis of `theorem:linear_convergence` while exceeding both
  reported contraction bounds (`sec/4_method_rate.tex`, line 159; `sec/appendix.tex`, line 2458).
* `Papers.arxiv_2501_18092.erratum_dropped_square_target1`: counterexample to the dropped square
  in `sec/appendix.tex`, line 2389.
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Disproofs of `coro:over_para_lower_bound`, `theorem:linear_convergence` Rate,
and Dropped Square -/

/-- Counterexample $2 \times 3$ matrix
$\mathbf{M} = \begin{bmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \end{bmatrix}$ ($d = 3 > b = 2$). -/
@[expose] def errataM4a : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 0]]

/-- Counterexample target $Y = [2, 2]^\top \in \mathbb{R}^2$. -/
@[expose] noncomputable def errataY4a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]

/-- Counterexample initial state $X_0 = [1, 1, -1]^\top \in \mathbb{R}^3$. -/
@[expose] noncomputable def errataX₀4a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, -1]

/-- Counterexample weights ($L = 2$) yielding nonsingular $G_{1,1}$ alongside orthogonal
gradients $\nabla F(X_0) \odot \nabla F(X_1) = 0$. -/
@[expose] noncomputable def errataW4a : MathL2OWeights (fun _ ↦ 3) 2 where
  hidden
    | 0 => Matrix.of (fun i j ↦
        if i.val = 0 ∧ j.val = 0 then (1 : ℝ)
        else if i.val = 1 ∧ j.val = 1 then (-1 : ℝ)
        else if i.val = 2 ∧ j.val = 0 then (-1 : ℝ)
        else 0)
    | _ + 1 => 0
  output := Matrix.of (fun _ j ↦ if j.val = 1 then Real.log 3 else 0)

private theorem errataM4a_isBetaSmooth : IsBetaSmooth errataM4a 3 := by
  refine ⟨by norm_num, (spectralNorm_le_frobeniusNorm _).trans ?_⟩
  rw [frobeniusNorm_def]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ((errataM4a.transpose * errataM4a) i j) ^ 2) = 7 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, errataM4a, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  rw [hsum, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_le_sqrt (by norm_num)

private theorem errataM4a_hasFullRowRank : HasFullRowRank errataM4a (1 / 3) := by
  refine ⟨by norm_num, fun u ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [errataM4a, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (5 * u.ofLp 0 + 3 * u.ofLp 1), sq_nonneg (u.ofLp 1)]

private theorem layerWidth_three_pred : layerWidth (fun _ ↦ 3) (2 - 1) = 3 := by
  change layerWidth (fun _ ↦ 3) (0 + 1) = 3
  rw [layerWidth_succ]

private theorem minSingularValue_pos_of_three {m : ℕ} (hm : m = 3)
    (A : Matrix (Fin m) (Fin 3) ℝ)
    (hA : ∀ r j : Fin 3, A ⟨r.val, by omega⟩ j =
      (Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℝ) r j) :
    0 < A.minSingularValue := by
  subst hm
  have hG0 : A = Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] := by
    ext r j; exact hA r j
  rw [hG0, Matrix.minSingularValue_pos_iff]
  refine ⟨⟨0⟩, fun u v huv ↦ ?_⟩
  have h2 : u.ofLp 2 = v.ofLp 2 := by
    have := congrArg (fun x ↦ x.ofLp 2) huv
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h1 : u.ofLp 1 = v.ofLp 1 := by
    have := congrArg (fun x ↦ x.ofLp 1) huv
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h0 : u.ofLp 0 + u.ofLp 1 = v.ofLp 0 + v.ofLp 1 := by
    have := congrArg (fun x ↦ x.ofLp 0) huv
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h0' : u.ofLp 0 = v.ofLp 0 := by linarith
  ext i
  fin_cases i
  · exact h0'
  · exact h1
  · exact h2

/-- Genuine $2 \times 3$ overparameterized counterexample to `coro:over_para_lower_bound`
(`sec/appendix.tex`, lines 2026–2054): all standing hypotheses ($d > b$, `IsBetaSmooth`,
`HasFullRowRank`, $F(W) > 0$, $\lambda_{\min}(G_{L-1,T}^\top G_{L-1,T}) > 0$) hold, yet the
RHS of `eq:bounding_target2_splited2_eq1_tT` equals $0$ (not $< 0$) for every $\eta$ and MVT
vector $d_b$. -/
theorem erratum_coro_over_para_lower_bound :
    IsBetaSmooth errataM4a 3 ∧
    HasFullRowRank errataM4a (1 / 3) ∧
    0 < mathL2OTrainingLoss errataM4a errataY4a 3 1 errataX₀4a errataW4a ∧
    0 < (mathL2OInnerOutput errataM4a errataY4a 3 errataW4a errataX₀4a (2 - 1) 1).minSingularValue ∧
    ∀ (η : ℝ) (d_b : EuclideanSpace ℝ (Fin 3)),
      let X₁ := mathL2OIterate errataM4a errataY4a 3 errataW4a errataX₀4a 1;
      let r₁ := Matrix.toEuclideanLin errataM4a X₁ - errataY4a;
      let g₀ := leastSquaresGrad errataM4a errataY4a errataX₀4a;
      let P₁ := mathL2OStepSize errataM4a errataY4a 3 errataW4a errataX₀4a 1;
      let G := mathL2OInnerOutput errataM4a errataY4a 3 errataW4a errataX₀4a (2 - 1) 1;
      -(η / 3 ^ 2) * inner ℝ
        (Matrix.toEuclideanLin G
          (hadamard (sigmoidDerivVec P₁)
            (hadamard g₀ (Matrix.toEuclideanLin errataM4a.transpose r₁))))
        (Matrix.toEuclideanLin G
          (hadamard d_b (hadamard g₀ (Matrix.toEuclideanLin errataM4a.transpose r₁)))) = 0 := by
  have hr0 : Matrix.toEuclideanLin errataM4a errataX₀4a - errataY4a = WithLp.toLp 2 ![0, -1] := by
    ext i; fin_cases i <;>
      simp [errataM4a, errataY4a, errataX₀4a, Matrix.toLpLin_apply] <;> norm_num
  have hg0 : leastSquaresGrad errataM4a errataY4a errataX₀4a = WithLp.toLp 2 ![0, -1, 0] := by
    rw [leastSquaresGrad_def, hr0]
    ext i; fin_cases i <;>
      simp [errataM4a, Matrix.toLpLin_apply]
  have hG_entry : ∀ r j : Fin 3,
      mathL2OInnerOutput errataM4a errataY4a 3 errataW4a errataX₀4a (2 - 1) 1
        ⟨r.val, by rw [layerWidth_three_pred]; exact r.isLt⟩ j =
      (Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℝ) r j := by
    intro r j
    change (mathL2OInnerOutput errataM4a errataY4a 3 errataW4a errataX₀4a (0 + 1) (0 + 1))
      ⟨r.val, by rw [layerWidth_succ]; exact r.isLt⟩ j = _
    rw [mathL2OInnerOutput_succ, hiddenLayerOutput_succ, hiddenLayerOutput_zero,
      mathL2OIterate_zero, hg0]
    let Wh : Matrix (Fin 3) (Fin 2) ℝ := errataW4a.hidden 0
    have hWh : ∀ i k, Wh i k =
        if i.val = 0 ∧ k.val = 0 then (1 : ℝ)
        else if i.val = 1 ∧ k.val = 1 then (-1 : ℝ)
        else if i.val = 2 ∧ k.val = 0 then (-1 : ℝ)
        else 0 := fun _ _ ↦ rfl
    change NeuralNetwork.relu
      ((Wh * featureMatrix errataX₀4a (WithLp.toLp 2 ![0, -1, 0])) r j) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hWh, hWh]
    fin_cases r <;> fin_cases j <;>
      simp [errataX₀4a, featureMatrix_apply, NeuralNetwork.relu_def]
  have hWG : (errataW4a.output * mathL2OInnerOutput errataM4a errataY4a 3 errataW4a errataX₀4a
      (2 - 1) 1) 0 = fun j : Fin 3 ↦ if j.val = 1 then Real.log 3 else 0 := by
    funext j
    rw [Matrix.mul_apply]
    let e : Fin (layerWidth (fun _ ↦ 3) (2 - 1)) ≃ Fin 3 := finCongr layerWidth_three_pred
    rw [Fintype.sum_equiv e _ (fun k : Fin 3 ↦ errataW4a.output 0 (e.symm k) *
      mathL2OInnerOutput errataM4a errataY4a 3 errataW4a errataX₀4a (2 - 1) 1 (e.symm k) j)
      (fun _ ↦ by simp)]
    have he_symm : ∀ k : Fin 3, e.symm k =
        ⟨k.val, by rw [layerWidth_three_pred]; exact k.isLt⟩ := fun k ↦ Fin.ext rfl
    simp_rw [he_symm, hG_entry]
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp [errataW4a]
  have hsig_log : twoSigmoid (Real.log 3) = 3 / 2 := by
    rw [twoSigmoid_def, Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hP1 : mathL2OStepSize errataM4a errataY4a 3 errataW4a errataX₀4a 1 =
      WithLp.toLp 2 ![1, 3 / 2, 1] := by
    change mathL2OStepSize errataM4a errataY4a 3 errataW4a errataX₀4a (0 + 1) = _
    rw [mathL2OStepSize_succ, mathL2OIterate_zero]
    ext i
    rw [nnStepSizeVec_ofLp_apply, ← mathL2OIterate_zero errataM4a errataY4a 3 errataW4a errataX₀4a,
      ← mathL2OInnerOutput_succ]
    change twoSigmoid ((errataW4a.output *
      mathL2OInnerOutput errataM4a errataY4a 3 errataW4a errataX₀4a (2 - 1) 1) 0 i) = _
    rw [hWG]
    fin_cases i
    · simp [twoSigmoid_zero]
    · simpa using hsig_log
    · simp [twoSigmoid_zero]
  have hX1 : mathL2OIterate errataM4a errataY4a 3 errataW4a errataX₀4a 1 =
      WithLp.toLp 2 ![1, 3 / 2, -1] := by
    change mathL2OIterate errataM4a errataY4a 3 errataW4a errataX₀4a (0 + 1) = _
    rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def]
    have hPeq :
        nnStepSizeVec errataW4a errataX₀4a (leastSquaresGrad errataM4a errataY4a errataX₀4a) =
        WithLp.toLp 2 ![1, 3 / 2, 1] := by
      rw [← mathL2OIterate_zero errataM4a errataY4a 3 errataW4a errataX₀4a, ← mathL2OStepSize_succ]
      exact hP1
    rw [hPeq, hg0]
    ext i; fin_cases i <;> simp [errataX₀4a]; norm_num
  have hr1 : Matrix.toEuclideanLin errataM4a
      (mathL2OIterate errataM4a errataY4a 3 errataW4a errataX₀4a 1) - errataY4a =
      WithLp.toLp 2 ![1 / 2, -(1 / 2)] := by
    rw [hX1]
    ext i; fin_cases i <;>
      simp [errataM4a, errataY4a, Matrix.toLpLin_apply] <;> norm_num
  have hloss_pos : 0 < mathL2OTrainingLoss errataM4a errataY4a 3 1 errataX₀4a errataW4a := by
    rw [mathL2OTrainingLoss_def, leastSquaresObj_def, hr1, ← Real.sqrt_sq (norm_nonneg _),
      Real.sq_sqrt (sq_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hsv_pos : 0 < (mathL2OInnerOutput errataM4a errataY4a 3 errataW4a errataX₀4a
      (2 - 1) 1).minSingularValue :=
    minSingularValue_pos_of_three layerWidth_three_pred _ hG_entry
  refine ⟨errataM4a_isBetaSmooth, errataM4a_hasFullRowRank, hloss_pos, hsv_pos, fun η d_b ↦ ?_⟩
  dsimp only
  have hMr1 : Matrix.toEuclideanLin errataM4a.transpose
      (Matrix.toEuclideanLin errataM4a
        (mathL2OIterate errataM4a errataY4a 3 errataW4a errataX₀4a 1) - errataY4a) =
      WithLp.toLp 2 ![1 / 2, 0, 0] := by
    rw [hr1]
    ext i; fin_cases i <;>
      simp [errataM4a, Matrix.toLpLin_apply]
  have hhad0 : hadamard (leastSquaresGrad errataM4a errataY4a errataX₀4a)
      (Matrix.toEuclideanLin errataM4a.transpose
        (Matrix.toEuclideanLin errataM4a
          (mathL2OIterate errataM4a errataY4a 3 errataW4a errataX₀4a 1) - errataY4a)) = 0 := by
    rw [hg0, hMr1]
    ext i; fin_cases i <;> simp
  rw [hhad0, hadamard_def]
  have hzero_vec : (WithLp.toLp 2 (fun i : Fin 3 ↦
      (sigmoidDerivVec (mathL2OStepSize errataM4a errataY4a 3 errataW4a errataX₀4a 1)).ofLp i *
        (0 : EuclideanSpace ℝ (Fin 3)).ofLp i)) = 0 := by
    ext i; simp
  rw [hzero_vec, map_zero, inner_zero_left, mul_zero]

/-- Counterexample target $Y = [10^{-5}] \in \mathbb{R}^1$ for `theorem:linear_convergence`. -/
@[expose] noncomputable def errataY4b : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(10 : ℝ)⁻¹ ^ 5]

/-- Counterexample initial point $X_0 = [10^{-5}, -10^{-5}]^\top \in \mathbb{R}^2$ for
`theorem:linear_convergence`. -/
@[expose] noncomputable def errataX₀4b : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(10 : ℝ)⁻¹ ^ 5, -((10 : ℝ)⁻¹ ^ 5)]

/-- Counterexample weights ($L = 2$) with
$W_1 = 100 \begin{bmatrix} 1 & -1 \\ -1 & -1 \end{bmatrix}$ and $W_2 = 0$ for
`theorem:linear_convergence`. -/
@[expose] noncomputable def errataW4b : MathL2OWeights (fun _ ↦ 2) 2 where
  hidden
    | 0 => (100 : ℝ) • Matrix.of (fun i j ↦ if i.val = 0 ∧ j.val = 0 then (1 : ℝ) else (-1 : ℝ))
    | _ + 1 => 0
  output := 0

/-- Counterexample perturbation allowances $C_1 = 50, C_2 = 1$ for `theorem:linear_convergence`. -/
@[expose] def errataC4b : ℕ → ℝ
  | 1 => 50
  | _ => 1

/-- Counterexample $\bar{\lambda}_\ell = \|W_\ell^0\|_2 + C_\ell$ matching `eq:quantities`. -/
@[expose] noncomputable def errataLambdaBar4b (ℓ : ℕ) : ℝ :=
  if ℓ < 2 then spectralNorm (errataW4b.hidden (ℓ - 1)) + errataC4b ℓ
  else spectralNorm errataW4b.output + errataC4b 2

private theorem errataM1_isBetaSmooth3 : IsBetaSmooth errataM1 3 := by
  exact ⟨by norm_num, errataM1_isBetaSmooth.2.trans (by norm_num)⟩

private theorem errataW4b_output_eq_zero : errataW4b.output = 0 := rfl

private theorem errataW4b_hidden_norm_le : spectralNorm (errataW4b.hidden 0) ≤ 200 := by
  let Wh : Matrix (Fin 2) (Fin 2) ℝ := errataW4b.hidden 0
  change spectralNorm Wh ≤ 200
  refine (spectralNorm_le_frobeniusNorm _).trans ?_
  rw [frobeniusNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have hWh : ∀ i j : Fin 2, Wh i j = (100 : ℝ) * (if i.val = 0 ∧ j.val = 0 then 1 else -1) :=
    fun _ _ ↦ rfl
  simp only [hWh]
  norm_num
  rw [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem layerWidth_two_pred' : layerWidth (fun _ ↦ 2) (2 - 1) = 2 := by
  change layerWidth (fun _ ↦ 2) (0 + 1) = 2
  rw [layerWidth_succ]

private theorem sum_layerWidth_two' (f : Fin (layerWidth (fun _ ↦ 2) (2 - 1)) → ℝ) :
    (∑ k, f k) =
      f ⟨0, by rw [layerWidth_two_pred']; norm_num⟩ +
      f ⟨1, by rw [layerWidth_two_pred']; norm_num⟩ := by
  let e : Fin (layerWidth (fun _ ↦ 2) (2 - 1)) ≃ Fin 2 := finCongr layerWidth_two_pred'
  rw [Fintype.sum_equiv e _ (fun k : Fin 2 ↦ f (e.symm k)) (fun _ ↦ by simp)]
  rw [Fin.sum_univ_two]
  have h0 : e.symm 0 = ⟨0, by rw [layerWidth_two_pred']; norm_num⟩ := Fin.ext (by simp [e])
  have h1 : e.symm 1 = ⟨1, by rw [layerWidth_two_pred']; norm_num⟩ := Fin.ext (by simp [e])
  rw [h0, h1]

private theorem minSingularValue_scaled_eye_two {m : ℕ} (hm : m = 2)
    (A : Matrix (Fin m) (Fin 2) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ r j : Fin 2, A ⟨r.val, by omega⟩ j = if r = j then c else 0) :
    A.minSingularValue = c := by
  subst hm
  have hG1 : A = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r j
    rw [hA r j]
    fin_cases r <;> fin_cases j <;> simp
  rw [hG1]
  exact minSingularValue_smul_one_fin2 hc

private theorem errata4b_g0 :
    leastSquaresGrad errataM1 errataY4b errataX₀4b =
      WithLp.toLp 2 ![-((10 : ℝ)⁻¹ ^ 5), -((10 : ℝ)⁻¹ ^ 5)] := by
  have hr : Matrix.toEuclideanLin errataM1 errataX₀4b - errataY4b =
      WithLp.toLp 2 ![-((10 : ℝ)⁻¹ ^ 5)] := by
    ext i; fin_cases i
    rw [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply]
    change dotProduct (errataM1 0) errataX₀4b.ofLp - errataY4b.ofLp 0 = _
    rw [dotProduct, Fin.sum_univ_two]
    simp [errataM1_apply, errataX₀4b, errataY4b]
  rw [leastSquaresGrad_def, hr]
  ext i; fin_cases i <;>
    simp [errataM1_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem errata4b_G1_entry (r j : Fin 2) :
    mathL2OInnerOutput errataM1 errataY4b 3 errataW4b errataX₀4b (2 - 1) 1
      ⟨r.val, by rw [layerWidth_two_pred']; exact r.isLt⟩ j =
    if r = j then 200 * ((10 : ℝ)⁻¹ ^ 5) else 0 := by
  change (mathL2OInnerOutput errataM1 errataY4b 3 errataW4b errataX₀4b (0 + 1) (0 + 1))
    ⟨r.val, by rw [layerWidth_succ]; exact r.isLt⟩ j = _
  rw [mathL2OInnerOutput_succ, mathL2OIterate_zero, hiddenLayerOutput_succ,
    hiddenLayerOutput_zero, errata4b_g0]
  let Wh : Matrix (Fin 2) (Fin 2) ℝ := errataW4b.hidden 0
  have hWh : ∀ i k : Fin 2, Wh i k =
      (100 : ℝ) * (if i.val = 0 ∧ k.val = 0 then (1 : ℝ) else (-1 : ℝ)) := fun _ _ ↦ rfl
  change NeuralNetwork.relu
    ((Wh * featureMatrix errataX₀4b (WithLp.toLp 2 ![-((10 : ℝ)⁻¹ ^ 5), -((10 : ℝ)⁻¹ ^ 5)])) r j) =
    _
  rw [Matrix.mul_apply, Fin.sum_univ_two, hWh, hWh]
  fin_cases r <;> fin_cases j <;>
    simp [errataX₀4b, featureMatrix_apply, NeuralNetwork.relu_def] <;> norm_num

private theorem errata4b_lambdaBar_facts :
    50 ≤ errataLambdaBar4b 1 ∧
    errataLambdaBar4b 1 ≤ 250 ∧
    errataLambdaBar4b 2 = 1 ∧
    thetaProd errataLambdaBar4b 1 = errataLambdaBar4b 1 ∧
    thetaProd errataLambdaBar4b 2 = errataLambdaBar4b 1 ∧
    1 ≤ sumInvLambdaSq errataLambdaBar4b 2 ∧
    sumInvLambdaSq errataLambdaBar4b 2 ≤ 2 := by
  have hlam1_ge : 50 ≤ errataLambdaBar4b 1 := by
    simp only [errataLambdaBar4b, show (1 : ℕ) < 2 by decide, ↓reduceIte, errataC4b]
    linarith [spectralNorm_nonneg (errataW4b.hidden 0)]
  have hlam1_le : errataLambdaBar4b 1 ≤ 250 := by
    simp only [errataLambdaBar4b, show (1 : ℕ) < 2 by decide, ↓reduceIte, errataC4b]
    linarith [errataW4b_hidden_norm_le]
  have hlam2_eq : errataLambdaBar4b 2 = 1 := by
    simp only [errataLambdaBar4b, show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte, errataC4b]
    rw [errataW4b_output_eq_zero, spectralNorm_zero, zero_add]
  have hΘ₁_eq : thetaProd errataLambdaBar4b 1 = errataLambdaBar4b 1 := by
    simp [thetaProd_def]
  have hΘ₂_eq : thetaProd errataLambdaBar4b 2 = errataLambdaBar4b 1 := by
    rw [thetaProd_def, Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self,
      Finset.prod_singleton, hlam2_eq, mul_one]
  have hSlam_ge : 1 ≤ sumInvLambdaSq errataLambdaBar4b 2 := by
    rw [sumInvLambdaSq_def, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton, hlam2_eq]
    linarith [sq_nonneg (errataLambdaBar4b 1)⁻¹]
  have hSlam_le : sumInvLambdaSq errataLambdaBar4b 2 ≤ 2 := by
    rw [sumInvLambdaSq_def, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton, hlam2_eq]
    have hi : (errataLambdaBar4b 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsq : (errataLambdaBar4b 1)⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (by linarith)) hi
    linarith
  exact ⟨hlam1_ge, hlam1_le, hlam2_eq, hΘ₁_eq, hΘ₂_eq, hSlam_ge, hSlam_le⟩

private theorem errata4b_delta4_inv_sq_le :
    ‖errataX₀4b‖ ≤ 2 * ((10 : ℝ)⁻¹ ^ 5) ∧
    ‖errataY4b‖ = (10 : ℝ)⁻¹ ^ 5 ∧
    8 * ((10 : ℝ)⁻¹ ^ 5) ^ 2 ≤ lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ∧
    lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤ 20 * ((10 : ℝ)⁻¹ ^ 5) ^ 2 ∧
    (delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1)⁻¹ ^ 2 ≤ 81 := by
  set s : ℝ := (10 : ℝ)⁻¹ ^ 5
  have hs_pos : 0 < s := by norm_num [s]
  have hX₀_sq : ‖errataX₀4b‖ ^ 2 = 2 * s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [errataX₀4b, s]; ring
  have hMY_sq : ‖Matrix.toEuclideanLin errataM1.transpose errataY4b‖ ^ 2 = 2 * s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [errataM1_apply, errataY4b, s, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    ring
  have hY_sq : ‖errataY4b‖ ^ 2 = s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [errataY4b, s]
  have hY_norm : ‖errataY4b‖ = s := by
    rw [← Real.sqrt_sq (norm_nonneg _), hY_sq, Real.sqrt_sq hs_pos.le]
  have hX₀_le : ‖errataX₀4b‖ ≤ 2 * s := by
    rw [← Real.sqrt_sq (norm_nonneg _), hX₀_sq, Real.sqrt_le_iff]
    refine ⟨by positivity, by nlinarith [sq_nonneg s]⟩
  have hMY_le : ‖Matrix.toEuclideanLin errataM1.transpose errataY4b‖ ≤ 2 * s := by
    rw [← Real.sqrt_sq (norm_nonneg _), hMY_sq, Real.sqrt_le_iff]
    refine ⟨by positivity, by nlinarith [sq_nonneg s]⟩
  have hX₀_ge : s ≤ ‖errataX₀4b‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hX₀_sq, Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg s]
  have hMY_ge : s ≤ ‖Matrix.toEuclideanLin errataM1.transpose errataY4b‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hMY_sq, Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg s]
  have hΛ₁_le : lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤ 20 * s ^ 2 := by
    rw [lambdaStep_def, hX₀_sq, hMY_sq]
    have hm : ‖errataX₀4b‖ * ‖Matrix.toEuclideanLin errataM1.transpose errataY4b‖ ≤ 4 * s ^ 2 := by
      have hraw := mul_le_mul hX₀_le hMY_le (norm_nonneg _) (by positivity)
      linarith
    have hmul : (7 / 3 : ℝ) * ‖errataX₀4b‖ *
        ‖Matrix.toEuclideanLin errataM1.transpose errataY4b‖ ≤ (28 / 3 : ℝ) * s ^ 2 := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans_eq (by ring)
    push_cast; norm_num
    linarith
  have hΛ₁_ge : 8 * s ^ 2 ≤ lambdaStep errataM1 errataY4b 3 errataX₀4b 1 := by
    rw [lambdaStep_def, hX₀_sq, hMY_sq]
    have hm := mul_le_mul hX₀_ge hMY_ge (by positivity) (norm_nonneg _)
    push_cast; nlinarith
  have hδ₃_le : delta3 errataM1 errataY4b 3 errataX₀4b 1 ≤ 10 * s := by
    have hsub : delta3 errataM1 errataY4b 3 errataX₀4b 1 =
        4 * ‖errataX₀4b‖ + 1 * ‖Matrix.toEuclideanLin errataM1.transpose errataY4b‖ := by
      rw [delta3_def]; push_cast; ring
    rw [hsub]
    linarith [hX₀_le, hMY_le]
  have hδ₃_nn : 0 ≤ delta3 errataM1 errataY4b 3 errataX₀4b 1 := by
    rw [delta3_def]; push_cast; norm_num; positivity
  obtain ⟨hlam1_ge, hlam1_le, _, _, hΘ₂_eq, _, _⟩ := errata4b_lambdaBar_facts
  have hδ₄_ge : (1 / 9 : ℝ) ≤ delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1 := by
    rw [delta4_def, hΘ₂_eq]
    have hprod : delta3 errataM1 errataY4b 3 errataX₀4b 1 * errataLambdaBar4b 1 ≤ 1 / 2 := by
      have hm := mul_le_mul hδ₃_le hlam1_le (by linarith) (by positivity)
      exact hm.trans (by norm_num [s])
    have h0 : 0 ≤ delta3 errataM1 errataY4b 3 errataX₀4b 1 * errataLambdaBar4b 1 :=
      mul_nonneg hδ₃_nn (by linarith)
    have he1 : 1 ≤ Real.exp (delta3 errataM1 errataY4b 3 errataX₀4b 1 * errataLambdaBar4b 1) :=
      Real.one_le_exp h0
    have hexp_sq : (Real.exp (delta3 errataM1 errataY4b 3 errataX₀4b 1 *
        errataLambdaBar4b 1)) ^ 2 ≤ 3 := by
      rw [sq, ← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by linarith)).trans Real.exp_one_lt_three.le
    have hlt2 : Real.exp (delta3 errataM1 errataY4b 3 errataX₀4b 1 * errataLambdaBar4b 1) ≤ 2 := by
      nlinarith
    have heq : Real.sigmoid (delta3 errataM1 errataY4b 3 errataX₀4b 1 * errataLambdaBar4b 1) *
        (1 - Real.sigmoid (delta3 errataM1 errataY4b 3 errataX₀4b 1 * errataLambdaBar4b 1)) =
        Real.exp (delta3 errataM1 errataY4b 3 errataX₀4b 1 * errataLambdaBar4b 1) /
          (1 + Real.exp (delta3 errataM1 errataY4b 3 errataX₀4b 1 * errataLambdaBar4b 1)) ^ 2 := by
      rw [Real.sigmoid_def, Real.exp_neg]; field_simp; ring
    rw [heq, le_div_iff₀ (by positivity)]
    nlinarith
  have hδ₄_inv_le : (delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1)⁻¹ ^ 2 ≤ 81 := by
    have h := inv_anti₀ (by norm_num) hδ₄_ge
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (delta4_pos _ _ _ _ _ _ _).le) h 2
    linarith
  exact ⟨hX₀_le, hY_norm, hΛ₁_ge, hΛ₁_le, hδ₄_inv_le⟩

private theorem errata4b_loss0_and_loss1 :
    let s : ℝ := (10 : ℝ)⁻¹ ^ 5
    let z : ℝ := (20000 / 9 : ℝ) * s ^ 4
    mathL2OTrainingLoss errataM1 errataY4b 3 1 errataX₀4b errataW4b = s ^ 2 / 18 ∧
    (1 - 2 * z) * (s ^ 2 / 18) ≤
      mathL2OTrainingLoss errataM1 errataY4b 3 1 errataX₀4b
        (mathL2OTrainSeq errataM1 errataY4b 3 1 errataX₀4b 1 errataW4b 1) := by
  dsimp only
  set s : ℝ := (10 : ℝ)⁻¹ ^ 5
  set z : ℝ := (20000 / 9 : ℝ) * s ^ 4
  have hW₀_out : errataW4b.output = 0 := errataW4b_output_eq_zero
  have hg0 := errata4b_g0
  have hX₁ : mathL2OIterate errataM1 errataY4b 3 errataW4b errataX₀4b 1 =
      WithLp.toLp 2 ![s + s / 3, -s + s / 3] := by
    change mathL2OIterate errataM1 errataY4b 3 errataW4b errataX₀4b (0 + 1) = _
    rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def, hg0]
    ext i; fin_cases i <;> simp [errataX₀4b, nnStepSizeVec_ofLp_apply, hW₀_out, s] <;> ring
  have hr₀ : Matrix.toEuclideanLin errataM1
      (mathL2OIterate errataM1 errataY4b 3 errataW4b errataX₀4b 1) - errataY4b =
      WithLp.toLp 2 ![-(s / 3)] := by
    rw [hX₁]
    ext i; fin_cases i
    rw [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply]
    change dotProduct (errataM1 0) _ - errataY4b.ofLp 0 = _
    rw [dotProduct, Fin.sum_univ_two]
    simp [errataM1_apply, errataY4b, s]
    ring
  have hloss0 : mathL2OTrainingLoss errataM1 errataY4b 3 1 errataX₀4b errataW4b = s ^ 2 / 18 := by
    rw [mathL2OTrainingLoss_def, leastSquaresObj_def, hr₀, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp [Real.norm_eq_abs]; ring
  set W₁ := mathL2OTrainSeq errataM1 errataY4b 3 1 errataX₀4b 1 errataW4b 1
  have hW₁_hid : ∀ m : ℕ, W₁.hidden m = errataW4b.hidden m := fun m ↦ by
    change (mathL2OTrainSeq errataM1 errataY4b 3 1 errataX₀4b 1 errataW4b (0 + 1)).hidden m = _
    rw [mathL2OTrainSeq_succ, mathL2OTrainSeq_zero, mathL2OTrainStep_hidden,
      innerLayerGrad_eq_zero_of_output_zero _ _ _ _ _ hW₀_out, smul_zero, sub_zero]
  have hP₁ : mathL2OStepSize errataM1 errataY4b 3 errataW4b errataX₀4b 1 =
      WithLp.toLp 2 ![1, 1] := by
    change mathL2OStepSize errataM1 errataY4b 3 errataW4b errataX₀4b (0 + 1) = _
    rw [mathL2OStepSize_succ, mathL2OIterate_zero]
    ext i; fin_cases i <;> simp [nnStepSizeVec_ofLp_apply, hW₀_out]
  have hg₁ : leastSquaresGrad errataM1 errataY4b
      (mathL2OIterate errataM1 errataY4b 3 errataW4b errataX₀4b 1) =
      WithLp.toLp 2 ![-(s / 3), -(s / 3)] := by
    rw [leastSquaresGrad_def, hr₀]
    ext i; fin_cases i <;>
      simp [errataM1_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hlastG : ∀ j : Fin 2, lastLayerGrad errataM1 errataY4b 3 1 errataX₀4b errataW4b 0
      ⟨j.val, by rw [layerWidth_two_pred']; exact j.isLt⟩ = -((100 / 9 : ℝ) * s ^ 3) := by
    intro j
    rw [lastLayerGrad_def, Finset.Icc_self, Finset.sum_singleton, stepTransitionProd_self,
      Matrix.mul_one, Nat.sub_self, mathL2OIterate_zero, hP₁, hg₁, hg0]
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hj0 := errata4b_G1_entry j 0
    have hj1 := errata4b_G1_entry j 1
    fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, rowMatrix_apply, diagMatrix_def,
        Matrix.diagonal_apply, sigmoidDerivVec_ofLp_apply, Matrix.transpose_apply,
        hj0, hj1]
      norm_num [s]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, rowMatrix_apply, diagMatrix_def,
        Matrix.diagonal_apply, sigmoidDerivVec_ofLp_apply, Matrix.transpose_apply,
        hj0, hj1]
      norm_num [s]
  have hW₁_out : ∀ j : Fin 2,
      W₁.output 0 ⟨j.val, by rw [layerWidth_two_pred']; exact j.isLt⟩ = (100 / 9 : ℝ) * s ^ 3 := by
    intro j
    change (mathL2OTrainSeq errataM1 errataY4b 3 1 errataX₀4b 1 errataW4b (0 + 1)).output 0
      ⟨j.val, by rw [layerWidth_two_pred']; exact j.isLt⟩ = _
    rw [mathL2OTrainSeq_succ, mathL2OTrainSeq_zero, mathL2OTrainStep_output, Matrix.sub_apply,
      hW₀_out, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, one_mul, hlastG j]
    ring
  have hG₁'_entry : ∀ r j : Fin 2,
      mathL2OInnerOutput errataM1 errataY4b 3 W₁ errataX₀4b (2 - 1) 1
        ⟨r.val, by rw [layerWidth_two_pred']; exact r.isLt⟩ j =
      if r = j then 200 * s else 0 := by
    intro r j
    change (mathL2OInnerOutput errataM1 errataY4b 3 W₁ errataX₀4b (0 + 1) (0 + 1))
      ⟨r.val, by rw [layerWidth_succ]; exact r.isLt⟩ j = _
    rw [mathL2OInnerOutput_succ, mathL2OIterate_zero, hiddenLayerOutput_succ,
      hiddenLayerOutput_zero, hW₁_hid]
    exact errata4b_G1_entry r j
  have hW₁G₁ : (W₁.output * mathL2OInnerOutput errataM1 errataY4b 3 W₁ errataX₀4b
      (2 - 1) 1) 0 = fun _ ↦ z := by
    funext j
    rw [Matrix.mul_apply, sum_layerWidth_two']
    have hw0 := hW₁_out 0
    have hw1 := hW₁_out 1
    have hg0' := hG₁'_entry 0 j
    have hg1' := hG₁'_entry 1 j
    simp only [Fin.val_zero, Fin.val_one] at hw0 hw1 hg0' hg1'
    rw [hw0, hw1, hg0', hg1']
    fin_cases j <;> simp [z] <;> ring
  have hP₁' : mathL2OStepSize errataM1 errataY4b 3 W₁ errataX₀4b 1 =
      WithLp.toLp 2 (fun _ ↦ twoSigmoid z) := by
    change mathL2OStepSize errataM1 errataY4b 3 W₁ errataX₀4b (0 + 1) = _
    rw [mathL2OStepSize_succ, mathL2OIterate_zero]
    ext i
    rw [nnStepSizeVec_ofLp_apply]
    have hinner : hiddenLayerOutput W₁.hidden
        (featureMatrix errataX₀4b (leastSquaresGrad errataM1 errataY4b errataX₀4b)) (2 - 1) =
        mathL2OInnerOutput errataM1 errataY4b 3 W₁ errataX₀4b (2 - 1) 1 := by
      change hiddenLayerOutput W₁.hidden
          (featureMatrix errataX₀4b (leastSquaresGrad errataM1 errataY4b errataX₀4b)) (0 + 1) =
        mathL2OInnerOutput errataM1 errataY4b 3 W₁ errataX₀4b (0 + 1) (0 + 1)
      rw [mathL2OInnerOutput_succ, mathL2OIterate_zero]
    change twoSigmoid ((W₁.output * hiddenLayerOutput W₁.hidden
      (featureMatrix errataX₀4b (leastSquaresGrad errataM1 errataY4b errataX₀4b)) (2 - 1)) 0 i) = _
    rw [hinner, hW₁G₁]
  have hz_abs : |twoSigmoid z - 1| ≤ z / 2 := by
    have hz_nn : 0 ≤ z := by positivity
    rw [← twoSigmoid_zero]
    exact (abs_twoSigmoid_sub_le z 0).trans_eq (by
      rw [sub_zero, abs_of_nonneg hz_nn]; ring)
  have hts_le : twoSigmoid z - 1 ≤ z / 2 := (abs_le.mp hz_abs).2
  have hr₁ : Matrix.toEuclideanLin errataM1
      (mathL2OIterate errataM1 errataY4b 3 W₁ errataX₀4b 1) - errataY4b =
      WithLp.toLp 2 ![-(s / 3) + (2 * s / 3) * (twoSigmoid z - 1)] := by
    change Matrix.toEuclideanLin errataM1
      (mathL2OIterate errataM1 errataY4b 3 W₁ errataX₀4b (0 + 1)) - errataY4b = _
    rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def]
    have hPeq : nnStepSizeVec W₁ errataX₀4b (leastSquaresGrad errataM1 errataY4b errataX₀4b) =
        WithLp.toLp 2 (fun _ ↦ twoSigmoid z) := by
      have hsub := hP₁'
      rw [mathL2OStepSize_def, Nat.sub_self, mathL2OIterate_zero] at hsub
      exact hsub
    rw [hPeq, hg0]
    ext i; fin_cases i
    rw [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply]
    change dotProduct (errataM1 0) _ - errataY4b.ofLp 0 = _
    rw [dotProduct, Fin.sum_univ_two]
    simp [errataM1_apply, errataY4b, errataX₀4b, s]
    ring
  have hloss1 : (1 - 2 * z) * (s ^ 2 / 18) ≤
      mathL2OTrainingLoss errataM1 errataY4b 3 1 errataX₀4b W₁ := by
    rw [mathL2OTrainingLoss_def, leastSquaresObj_def, hr₁, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Fin.isValue, Real.norm_eq_abs, sq_abs]
    have hval_nonpos : -(s / 3) + (2 * s / 3) * (twoSigmoid z - 1) ≤ 0 := by
      have h1 : (2 * s / 3) * (twoSigmoid z - 1) ≤ (2 * s / 3) * (z / 2) :=
        mul_le_mul_of_nonneg_left hts_le (by positivity)
      have hz_lt : z < 1 := by norm_num [z, s]
      nlinarith
    have hmag : (s / 3) * (1 - z) ≤ |-(s / 3) + (2 * s / 3) * (twoSigmoid z - 1)| := by
      rw [abs_of_nonpos hval_nonpos]
      have h1 : (2 * s / 3) * (twoSigmoid z - 1) ≤ (2 * s / 3) * (z / 2) :=
        mul_le_mul_of_nonneg_left hts_le (by positivity)
      linarith
    have h1mz_nn : 0 ≤ (s / 3) * (1 - z) := by norm_num [z, s]
    have hsq := pow_le_pow_left₀ h1mz_nn hmag 2
    nlinarith [sq_nonneg z]
  exact ⟨hloss0, hloss1⟩

/-- Genuine $1 \times 2$ counterexample satisfying every hypothesis of `theorem:linear_convergence`
(`eq:lb4_singular_value`–`eq:lb2_singular_value`, `eq:learning_rate_upper_bound1`–`2`, and
$F(W^0) > 0$) yet violating both the Section 4.2 contraction bound (`sec/4_method_rate.tex`, line
159) and the Appendix formula (`sec/appendix.tex`, line 2458). -/
theorem erratum_theorem_linear_convergence_rate :
    let β : ℝ := 3
    let β₀ : ℝ := 2
    let η : ℝ := 1
    let α₀ :=
      (mathL2OInnerOutput errataM1 errataY4b β errataW4b errataX₀4b (2 - 1) 1).minSingularValue
    let Θ₁ := thetaProd errataLambdaBar4b 1
    let Θ₂ := thetaProd errataLambdaBar4b 2
    let S_lam := sumInvLambdaSq errataLambdaBar4b 2
    let Λ₁ := lambdaStep errataM1 errataY4b β errataX₀4b 1
    let S_Lam0 := sumLambda errataM1 errataY4b β errataX₀4b 0
    let S_Lam1 := sumLambda errataM1 errataY4b β errataX₀4b 1
    let δ₂ := delta2 errataM1 errataY4b β errataX₀4b errataLambdaBar4b 2 1
    let δ₄ := delta4 errataM1 errataY4b β errataX₀4b errataLambdaBar4b 2 1
    let ζ₁ := zeta1 errataY4b β errataX₀4b 1
    let ζ₂ := zeta2 errataM1 errataY4b β errataX₀4b 1
    IsBetaSmooth errataM1 β ∧
    HasFullRowRank errataM1 β₀ ∧
    0 < α₀ ∧
    8 * (1 + β) * ζ₂ ≤ α₀ ∧
    (β ^ 3 / (4 * β₀ ^ 2)) * δ₄⁻¹ ^ 2 *
        (-(1 / 2 : ℝ) * Θ₁ ^ 2 * Λ₁ * S_Lam0 + Θ₂ ^ 2 * (Λ₁ + δ₂) * S_lam * S_Lam1) ≤ α₀ ^ 2 ∧
    (∀ ℓ ∈ Finset.Icc 1 2, (Θ₂ / (errataC4b ℓ * errataLambdaBar4b ℓ)) *
        (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) * δ₄⁻¹ ^ 2 * ζ₁ * S_Lam1 ≤ α₀ ^ 2) ∧
    ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * δ₄⁻¹ ^ 2 *
        Θ₂ * Θ₁ * ζ₁ * ζ₂ * S_lam * S_Lam1 ≤ α₀ ^ 3 ∧
    η < (8 / β) * (δ₂ + Λ₁) * (δ₂ + Θ₂ * S_Lam1 * S_lam)⁻¹ * S_Lam1⁻¹ ^ 2 ∧
    η < (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * δ₄⁻¹ ^ 2 * α₀⁻¹ ^ 2 ∧
    0 < mathL2OTrainingLoss errataM1 errataY4b β 1 errataX₀4b errataW4b ∧
    (1 - 4 * η * (β₀ ^ 2 / β ^ 2) * δ₄ * α₀ ^ 2) ^ 1 *
        mathL2OTrainingLoss errataM1 errataY4b β 1 errataX₀4b errataW4b <
      mathL2OTrainingLoss errataM1 errataY4b β 1 errataX₀4b
        (mathL2OTrainSeq errataM1 errataY4b β 1 errataX₀4b η errataW4b 1) ∧
    (1 - 4 * η ^ 2 * (β₀ ^ 2 / β ^ 2) * δ₄) ^ 1 *
        mathL2OTrainingLoss errataM1 errataY4b β 1 errataX₀4b errataW4b <
      mathL2OTrainingLoss errataM1 errataY4b β 1 errataX₀4b
        (mathL2OTrainSeq errataM1 errataY4b β 1 errataX₀4b η errataW4b 1) := by
  dsimp only
  set s : ℝ := (10 : ℝ)⁻¹ ^ 5
  set z : ℝ := (20000 / 9 : ℝ) * s ^ 4
  have hs_pos : 0 < s := by norm_num [s]
  have hs_eq : s = (10 : ℝ)⁻¹ ^ 5 := rfl
  have hα₀ :
      (mathL2OInnerOutput errataM1 errataY4b 3 errataW4b errataX₀4b (2 - 1) 1).minSingularValue =
      200 * s :=
    minSingularValue_scaled_eye_two layerWidth_two_pred' _ (200 * s) (by positivity)
      errata4b_G1_entry
  have hα₀_val : (mathL2OInnerOutput errataM1 errataY4b 3 errataW4b errataX₀4b
      (2 - 1) 1).minSingularValue = 2 * (10 : ℝ)⁻¹ ^ 3 := by
    rw [hα₀, hs_eq]; norm_num
  obtain ⟨hlam1_ge, hlam1_le, hlam2_eq, hΘ₁_eq, hΘ₂_eq, _, hSlam_le⟩ := errata4b_lambdaBar_facts
  obtain ⟨hX₀_le, hY_norm, hΛ₁_ge, hΛ₁_le, hδ₄_inv_le⟩ := errata4b_delta4_inv_sq_le
  change ‖errataX₀4b‖ ≤ 2 * s at hX₀_le
  change ‖errataY4b‖ = s at hY_norm
  change 8 * s ^ 2 ≤ lambdaStep errataM1 errataY4b 3 errataX₀4b 1 at hΛ₁_ge
  change lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤ 20 * s ^ 2 at hΛ₁_le
  obtain ⟨hloss0, hloss1⟩ := errata4b_loss0_and_loss1
  change mathL2OTrainingLoss errataM1 errataY4b 3 1 errataX₀4b errataW4b = s ^ 2 / 18 at hloss0
  change (1 - 2 * z) * (s ^ 2 / 18) ≤
    mathL2OTrainingLoss errataM1 errataY4b 3 1 errataX₀4b
      (mathL2OTrainSeq errataM1 errataY4b 3 1 errataX₀4b 1 errataW4b 1) at hloss1
  have hSLam1_eq : sumLambda errataM1 errataY4b 3 errataX₀4b 1 =
      lambdaStep errataM1 errataY4b 3 errataX₀4b 1 := by
    simp [sumLambda_def]
  have hSLam0_eq : sumLambda errataM1 errataY4b 3 errataX₀4b 0 = 0 := by
    simp [sumLambda_def]
  have hδ₂_eq : delta2 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1 = 0 := by
    simp [delta2_def]
  have hζ₂_le : zeta2 errataM1 errataY4b 3 errataX₀4b 1 ≤ 2 * s := by
    rw [zeta2_def]; push_cast; linarith [hX₀_le]
  have hζ₁_le : zeta1 errataY4b 3 errataX₀4b 1 ≤ 7 * s := by
    rw [zeta1_def, hY_norm]
    have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hmul := mul_le_mul hsq3 hX₀_le (norm_nonneg _) zero_le_two
    push_cast; linarith
  have hδ₄_ge : (1 / 9 : ℝ) ≤ delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1 := by
    have hd_pos := delta4_pos errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1
    have hsq : (delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1)⁻¹ ≤ 9 := by
      have := Real.sqrt_le_sqrt hδ₄_inv_le
      rw [Real.sqrt_sq (inv_nonneg.mpr hd_pos.le), show (81 : ℝ) = 9 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] at this
      exact this
    have h := inv_anti₀ (inv_pos.mpr hd_pos) hsq
    rw [inv_inv] at h
    simpa [one_div] using h
  refine ⟨errataM1_isBetaSmooth3, errataM1_hasFullRowRank, by rw [hα₀_val]; norm_num, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hα₀_val]; linarith
  · rw [hSLam0_eq, hδ₂_eq, hSLam1_eq, hΘ₂_eq, hα₀_val]
    have hsimpl : -(1 / 2 : ℝ) * (thetaProd errataLambdaBar4b 1) ^ 2 *
        lambdaStep errataM1 errataY4b 3 errataX₀4b 1 * 0 +
        (errataLambdaBar4b 1) ^ 2 * (lambdaStep errataM1 errataY4b 3 errataX₀4b 1 + 0) *
          sumInvLambdaSq errataLambdaBar4b 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 =
        (errataLambdaBar4b 1) ^ 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
          sumInvLambdaSq errataLambdaBar4b 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 := by
      ring
    rw [hsimpl]
    have hΛ_nn : 0 ≤ lambdaStep errataM1 errataY4b 3 errataX₀4b 1 := by linarith [sq_nonneg s]
    have hΘ_sq : (errataLambdaBar4b 1) ^ 2 ≤ 250 ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlam1_le 2
    have hP1 : (errataLambdaBar4b 1) ^ 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤
        250 ^ 2 * (20 * s ^ 2) :=
      mul_le_mul hΘ_sq hΛ₁_le hΛ_nn (by norm_num)
    have hP2 : (errataLambdaBar4b 1) ^ 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
        sumInvLambdaSq errataLambdaBar4b 2 ≤ 250 ^ 2 * (20 * s ^ 2) * 2 :=
      mul_le_mul hP1 hSlam_le (by linarith) (by positivity)
    have hP3 := mul_le_mul hP2 hΛ₁_le hΛ_nn (by positivity)
    change (errataLambdaBar4b 1) ^ 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
        sumInvLambdaSq errataLambdaBar4b 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤
        250 ^ 2 * (20 * s ^ 2) * 2 * (20 * s ^ 2) at hP3
    have hP4 := mul_le_mul hδ₄_inv_le hP3 (by positivity) (by norm_num)
    have h1 : (3 ^ 3 / (4 * 2 ^ 2) : ℝ) *
        (delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1)⁻¹ ^ 2 *
        ((errataLambdaBar4b 1) ^ 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
          sumInvLambdaSq errataLambdaBar4b 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1) ≤
        (27 / 16 : ℝ) * 81 * (250 ^ 2 * (20 * s ^ 2) * 2 * (20 * s ^ 2)) := by
      nlinarith
    exact h1.trans (by norm_num [s])
  · intro ℓ hℓ
    rw [hΘ₂_eq, hSLam1_eq, hα₀_val]
    have hcoeff_le : errataLambdaBar4b 1 / (errataC4b ℓ * errataLambdaBar4b ℓ) ≤ 250 := by
      have hmem := Finset.mem_Icc.mp hℓ
      rcases (by omega : ℓ = 1 ∨ ℓ = 2) with rfl | rfl
      · have hc1 : errataC4b 1 = 50 := rfl
        have hpos : 0 < errataLambdaBar4b 1 := by linarith
        rw [hc1]
        calc errataLambdaBar4b 1 / (50 * errataLambdaBar4b 1) = 1 / 50 := by field_simp
          _ ≤ 250 := by norm_num
      · have hc2 : errataC4b 2 = 1 := rfl
        rw [hc2, hlam2_eq, one_mul, div_one]; exact hlam1_le
    have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hζ₁_nn : 0 ≤ zeta1 errataY4b 3 errataX₀4b 1 := by
      rw [zeta1_def]; positivity
    have hΛ_nn : 0 ≤ lambdaStep errataM1 errataY4b 3 errataX₀4b 1 := by linarith [sq_nonneg s]
    have h1 : (errataLambdaBar4b 1 / (errataC4b ℓ * errataLambdaBar4b ℓ)) *
        (3 ^ 2 * Real.sqrt 3 / (8 * 2 ^ 2)) *
        (delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1)⁻¹ ^ 2 *
        zeta1 errataY4b 3 errataX₀4b 1 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤
        250 * (9 * 2 / 32) * 81 * (7 * s) * (20 * s ^ 2) := by
      have ha : (errataLambdaBar4b 1 / (errataC4b ℓ * errataLambdaBar4b ℓ)) *
          (3 ^ 2 * Real.sqrt 3 / (8 * 2 ^ 2)) ≤ 250 * (9 * 2 / 32) :=
        mul_le_mul hcoeff_le (by linarith) (by positivity) (by norm_num)
      have hb := mul_le_mul ha hδ₄_inv_le (sq_nonneg _) (by positivity)
      have hc := mul_le_mul hb hζ₁_le hζ₁_nn (by positivity)
      exact mul_le_mul hc hΛ₁_le hΛ_nn (by positivity)
    exact h1.trans (by norm_num [s])
  · rw [hΘ₁_eq, hΘ₂_eq, hSLam1_eq, hα₀_val]
    have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hζ₁_nn : 0 ≤ zeta1 errataY4b 3 errataX₀4b 1 := by rw [zeta1_def]; positivity
    have hζ₂_nn : 0 ≤ zeta2 errataM1 errataY4b 3 errataX₀4b 1 := by
      rw [zeta2_def]; push_cast; norm_num
    have hΛ_nn : 0 ≤ lambdaStep errataM1 errataY4b 3 errataX₀4b 1 := by linarith [sq_nonneg s]
    have h1 : ((1 + 3) * 3 ^ 2 * Real.sqrt 3 / (2 * 2 ^ 2)) *
        (delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1)⁻¹ ^ 2 *
        errataLambdaBar4b 1 * errataLambdaBar4b 1 *
        zeta1 errataY4b 3 errataX₀4b 1 * zeta2 errataM1 errataY4b 3 errataX₀4b 1 *
        sumInvLambdaSq errataLambdaBar4b 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤
        (9 * 2) * 81 * 250 * 250 * (7 * s) * (2 * s) * 2 * (20 * s ^ 2) := by
      have ha : ((1 + 3 : ℝ) * 3 ^ 2 * Real.sqrt 3 / (2 * 2 ^ 2)) ≤ 9 * 2 := by linarith
      have hb := mul_le_mul ha hδ₄_inv_le (sq_nonneg _) (by positivity)
      have hc := mul_le_mul hb hlam1_le (by linarith) (by positivity)
      have hd := mul_le_mul hc hlam1_le (by linarith) (by positivity)
      have he := mul_le_mul hd hζ₁_le hζ₁_nn (by positivity)
      have hf := mul_le_mul he hζ₂_le hζ₂_nn (by positivity)
      have hg := mul_le_mul hf hSlam_le (by linarith) (by positivity)
      exact mul_le_mul hg hΛ₁_le hΛ_nn (by positivity)
    exact h1.trans (by norm_num [s])
  · rw [hδ₂_eq, hSLam1_eq, hΘ₂_eq, zero_add, zero_add]
    have hΛ_pos : 0 < lambdaStep errataM1 errataY4b 3 errataX₀4b 1 := by
      nlinarith [sq_pos_iff.mpr hs_pos.ne']
    have hden_pos : 0 < errataLambdaBar4b 1 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
        sumInvLambdaSq errataLambdaBar4b 2 := by
      positivity
    have hden_le : errataLambdaBar4b 1 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
        sumInvLambdaSq errataLambdaBar4b 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤ 1 := by
      have h1 : errataLambdaBar4b 1 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤
          250 * (20 * s ^ 2) :=
        mul_le_mul hlam1_le hΛ₁_le hΛ_pos.le (by norm_num)
      have h2 : errataLambdaBar4b 1 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
          sumInvLambdaSq errataLambdaBar4b 2 ≤ 250 * (20 * s ^ 2) * 2 :=
        mul_le_mul h1 hSlam_le (by linarith) (by positivity)
      have h3 := mul_le_mul h2 hΛ₁_le hΛ_pos.le (by positivity)
      change errataLambdaBar4b 1 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
          sumInvLambdaSq errataLambdaBar4b 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≤
          250 * (20 * s ^ 2) * 2 * (20 * s ^ 2) at h3
      exact h3.trans (by norm_num [s])
    have heq : (8 / 3 : ℝ) * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
        (errataLambdaBar4b 1 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
          sumInvLambdaSq errataLambdaBar4b 2)⁻¹ *
        (lambdaStep errataM1 errataY4b 3 errataX₀4b 1)⁻¹ ^ 2 =
        (8 / 3 : ℝ) / (errataLambdaBar4b 1 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
          sumInvLambdaSq errataLambdaBar4b 2 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1) := by
      have hΛ_ne : lambdaStep errataM1 errataY4b 3 errataX₀4b 1 ≠ 0 := hΛ_pos.ne'
      have hden_ne : errataLambdaBar4b 1 * lambdaStep errataM1 errataY4b 3 errataX₀4b 1 *
          sumInvLambdaSq errataLambdaBar4b 2 ≠ 0 := hden_pos.ne'
      field_simp
    rw [heq, lt_div_iff₀ (mul_pos hden_pos hΛ_pos)]
    linarith
  · rw [hα₀_val]
    have hd4_le : delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1 ≤ 1 / 4 :=
      delta4_le_quarter _ _ _ _ _ _ _
    have hd4_pos := delta4_pos errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1
    have hinv_ge : 16 ≤ (delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1)⁻¹ ^ 2 := by
      have h1 : 4 ≤ (delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hd4_pos]
        linarith
      nlinarith
    have ha_inv : ((2 * (10 : ℝ)⁻¹ ^ 3)⁻¹ ^ 2) = 250000 := by norm_num
    rw [ha_inv]
    nlinarith
  · rw [hloss0]; positivity
  · rw [pow_one, hα₀_val, hloss0]
    have hleft : (1 - 4 * 1 * (2 ^ 2 / 3 ^ 2) *
        delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1 *
        (2 * (10 : ℝ)⁻¹ ^ 3) ^ 2) * (s ^ 2 / 18) ≤
        (1 - 4 * 1 * (4 / 9) * (1 / 9) * (4 * (10 : ℝ)⁻¹ ^ 6)) * (s ^ 2 / 18) := by
      nlinarith [sq_pos_iff.mpr hs_pos.ne']
    have hgap : (1 - 4 * 1 * (4 / 9 : ℝ) * (1 / 9) * (4 * (10 : ℝ)⁻¹ ^ 6)) * (s ^ 2 / 18) <
        (1 - 2 * z) * (s ^ 2 / 18) := by
      norm_num [z, s]
    exact hleft.trans_lt (hgap.trans_le hloss1)
  · rw [pow_one, hloss0]
    have hleft : (1 - 4 * 1 ^ 2 * (2 ^ 2 / 3 ^ 2) *
        delta4 errataM1 errataY4b 3 errataX₀4b errataLambdaBar4b 2 1) * (s ^ 2 / 18) ≤
        (1 - 4 * 1 ^ 2 * (4 / 9) * (1 / 9)) * (s ^ 2 / 18) := by
      nlinarith [sq_pos_iff.mpr hs_pos.ne']
    have hgap : (1 - 4 * 1 ^ 2 * (4 / 9 : ℝ) * (1 / 9)) * (s ^ 2 / 18) <
        (1 - 2 * z) * (s ^ 2 / 18) := by
      norm_num [z, s]
    exact hleft.trans_lt (hgap.trans_le hloss1)

/-- Disproof of the dropped exponent in `sec/appendix.tex`, line 2389 (from lines 1546, 1590,
2373), on the genuine $1 \times 2$ overparameterized smooth full-row-rank witness where
$0 < \|\mathbf{M} X_1 - Y\|_2 < 1$ and $F(W) > 0$. -/
theorem erratum_dropped_square_target1 :
    IsBetaSmooth errataM1 3 ∧
    HasFullRowRank errataM1 2 ∧
    0 < mathL2OTrainingLoss errataM1 (WithLp.toLp 2 ![1]) 3 1 errataX₀4b errataW4b ∧
    (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin errataM1
        (mathL2OIterate errataM1 (WithLp.toLp 2 ![1]) 3 errataW4b errataX₀4b 1) -
        WithLp.toLp 2 ![1]‖ ≠
      mathL2OTrainingLoss errataM1 (WithLp.toLp 2 ![1]) 3 1 errataX₀4b errataW4b := by
  set Y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hW₀ : errataW4b.output = 0 := errataW4b_output_eq_zero
  have hg0 : leastSquaresGrad errataM1 Y₁ errataX₀4b = WithLp.toLp 2 ![-1, -1] := by
    have hr : Matrix.toEuclideanLin errataM1 errataX₀4b - Y₁ = WithLp.toLp 2 ![-1] := by
      ext i; fin_cases i
      rw [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply]
      change dotProduct (errataM1 0) errataX₀4b.ofLp - Y₁.ofLp 0 = _
      rw [dotProduct, Fin.sum_univ_two]
      simp [errataM1_apply, errataX₀4b, Y₁]
    rw [leastSquaresGrad_def, hr]
    ext i; fin_cases i
    · rw [Matrix.toLpLin_apply]
      change dotProduct (errataM1.transpose 0) ![-(1 : ℝ)] = _
      rw [dotProduct, Fin.sum_univ_one]
      simp [errataM1_apply]
    · rw [Matrix.toLpLin_apply]
      change dotProduct (errataM1.transpose 1) ![-(1 : ℝ)] = _
      rw [dotProduct, Fin.sum_univ_one]
      simp [errataM1_apply]
  have hX1 : mathL2OIterate errataM1 Y₁ 3 errataW4b errataX₀4b 1 =
      WithLp.toLp 2 ![(10 : ℝ)⁻¹ ^ 5 + 1 / 3, -((10 : ℝ)⁻¹ ^ 5) + 1 / 3] := by
    change mathL2OIterate errataM1 Y₁ 3 errataW4b errataX₀4b (0 + 1) = _
    rw [mathL2OIterate_succ, mathL2OIterate_zero, mathL2OStep_def, hg0]
    ext i; fin_cases i <;> simp [errataX₀4b, nnStepSizeVec_ofLp_apply, hW₀]
  have hres : ‖Matrix.toEuclideanLin errataM1
      (mathL2OIterate errataM1 Y₁ 3 errataW4b errataX₀4b 1) - Y₁‖ = 1 / 3 := by
    rw [hX1, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    have h0 : (Matrix.toEuclideanLin errataM1
        (WithLp.toLp 2 ![(10 : ℝ)⁻¹ ^ 5 + 1 / 3, -((10 : ℝ)⁻¹ ^ 5) + 1 / 3]) - Y₁).ofLp 0 =
        -(1 / 3 : ℝ) := by
      rw [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply]
      change dotProduct (errataM1 0) _ - Y₁.ofLp 0 = _
      rw [dotProduct, Fin.sum_univ_two]
      simp [errataM1_apply, Y₁]; ring
    rw [Real.norm_eq_abs, h0, abs_neg, abs_of_nonneg (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨errataM1_isBetaSmooth3, errataM1_hasFullRowRank, ?_, ?_⟩
  · rw [mathL2OTrainingLoss_def, leastSquaresObj_def, hres]; norm_num
  · rw [mathL2OTrainingLoss_def, leastSquaresObj_def, hres]; norm_num

end Papers.arxiv_2501_18092

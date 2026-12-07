module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2508_17822.Defs
import Papers.arxiv_2508_17822.SensitivityBounds

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# ReLU GCN and Linear SGC Sensitivity Bound Specializations

This module formalizes the ReLU GCN and linear SGC specializations (`main.tex:611`) of the MPNN
local and node-averaged sensitivity bounds from Rubin, Loomba, and Jones
(`arXiv:2508.17822v1`), proved entirely under standard Lean axioms:

1. **ReLU Euclidean operator bounds**:
   - `norm_reluVec_sub_le`, `hasFDerivAt_reluVec`, `norm_fderiv_reluVec_le_one`,
     `norm_toEuclideanLin_clm_transpose`, and `norm_toEuclideanCLM_transpose`.
2. **ReLU GCN specializations (`main.tex:611`)**:
   - `reluGcnMPNN_fderiv_bounds`, `reluGcnMPNN_differentiableAt`, and local/averaged sensitivity
     bounds `abs_*_reluGcnMPNN_le*` for layer-biased ReLU GCNs away from ReLU kinks at `X = 0`.
   - `reluGcnMPNN_pos_bias_hnz`: automatic non-kink satisfaction under nonnegative shift/weights
     and strictly positive layer biases.
   - `reluGcnMPNN_zero_bias_not_differentiableAt_zero`: concrete 1-node kink witness showing why
     bias-free ReLU GCNs fail Fréchet differentiability at `X = 0`.
3. **Linear SGC specializations**:
   - `linearGcnMPNN`, `mpnnEval_linearGcnMPNN_eq_sgcEval`, `linearGcnMPNN_fderiv_bounds`,
     `sgcEval_pow_differentiableAt`, and kink-free sensitivity bounds `abs_*_sgcEval_pow_le*`.

## Source correspondence

`main.tex` (`L611`, `eq:sgc`,
`eq:individual_signal_sensitivity_mpnn`, `eq:avg_sensitivity_bound`).

## Formalization notes

See `README.md` (`## Formalization Notes`); entrywise nonnegativity `0 ≤ Ahat` applies here.
-/

public section

open Filter Matrix
open scoped BigOperators

namespace Papers.arxiv_2508_17822

/-! ### 1. ReLU Fréchet Derivative and Transpose Operator Norm -/

/-- `reluVec` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_reluVec_sub_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖reluVec x - reluVec y‖ ≤ ‖x - y‖ := by
  have hsq : ‖reluVec x - reluVec y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [PiLp.sub_apply, reluVec_apply, Real.norm_eq_abs, sq_abs]
    exact sq_le_sq.mpr (by
      simpa [max_comm, abs_abs] using abs_max_sub_max_le_abs (x p) (y p) 0)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Fréchet derivative of `reluVec` at any vector `v` with all coordinates nonzero. -/
theorem hasFDerivAt_reluVec {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ p : Fin d, v p ≠ 0) :
    HasFDerivAt reluVec
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun p : Fin d ↦ if 0 < v p then 1 else 0))
      v := by
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.diagonal fun p : Fin d ↦ if 0 < v p then 1 else 0)
  have hcoord : ∀ p : Fin d, ∀ᶠ u : EuclideanSpace ℝ (Fin d) in nhds v, reluVec u p = D u p :=
    fun p ↦ by
      have hcont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u p) v :=
        (EuclideanSpace.proj (𝕜 := ℝ) p).continuous.continuousAt
      have hD : ∀ u : EuclideanSpace ℝ (Fin d),
          D u p = (if 0 < v p then (1 : ℝ) else 0) * u p := fun u ↦ by
        simp [D, Matrix.mulVec_diagonal]
      rcases lt_or_gt_of_ne (hv p) with hneg | hpos
      · filter_upwards [hcont.eventually_lt continuousAt_const hneg] with u hu
        rw [reluVec_apply, hD, max_eq_left hu.le,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le), zero_mul]
      · filter_upwards [continuousAt_const.eventually_lt hcont hpos] with u hu
        rw [reluVec_apply, hD, max_eq_right hu.le,
          ite_eq_left_iff.mpr fun h ↦ absurd hpos h, one_mul]
  exact D.hasFDerivAt.congr_of_eventuallyEq
    ((Filter.eventually_all.mpr hcoord).mono fun _ hu ↦ PiLp.ext hu)

/-- Operator norm bound `‖fderiv ℝ reluVec v‖ ≤ 1` away from ReLU kinks. -/
theorem norm_fderiv_reluVec_le_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ p : Fin d, v p ≠ 0) : ‖fderiv ℝ reluVec v‖ ≤ 1 := by
  rw [(hasFDerivAt_reluVec hv).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun p : Fin d ↦ if 0 < v p then 1 else 0) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp [sq_nonneg]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

section
open scoped Matrix.Norms.L2Operator

/-- Real transpose preserves the Euclidean operator norm of
`(Matrix.toEuclideanLin W).toContinuousLinearMap`. -/
theorem norm_toEuclideanLin_clm_transpose {dIn dOut : ℕ} (W : Matrix (Fin dIn) (Fin dOut) ℝ) :
    ‖(Matrix.toEuclideanLin (𝕜 := ℝ) Wᵀ).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) W).toContinuousLinearMap‖ := by
  have hct : Wᵀ = Wᴴ := by ext i j; simp
  change ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin dOut) (n := Fin dIn)).trans
        LinearMap.toContinuousLinearMap) Wᵀ‖ =
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin dIn) (n := Fin dOut)).trans
        LinearMap.toContinuousLinearMap) W‖
  rw [← Matrix.l2_opNorm_def (𝕜 := ℝ) Wᵀ, ← Matrix.l2_opNorm_def (𝕜 := ℝ) W,
    hct, Matrix.l2_opNorm_conjTranspose]

end

/-- Real transpose preserves the Euclidean operator norm of `Matrix.toEuclideanCLM`. -/
theorem norm_toEuclideanCLM_transpose {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Wᵀ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ := by
  rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) Wᵀ =
      (Matrix.toEuclideanLin (𝕜 := ℝ) Wᵀ).toContinuousLinearMap from by
        ext x; simp [Matrix.toEuclideanCLM_apply],
    show Matrix.toEuclideanCLM (𝕜 := ℝ) W =
      (Matrix.toEuclideanLin (𝕜 := ℝ) W).toContinuousLinearMap from by
        ext x; simp [Matrix.toEuclideanCLM_apply]]
  exact norm_toEuclideanLin_clm_transpose W

/-! ### 2. ReLU GCN Specialization (`main.tex:611`) -/

section ReLUGcn

private theorem reluGcnMPNN_updateFun_eq {V : Type*} {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (r : ℕ)
    (h : EuclideanSpace ℝ (Fin (dims r))) :
    (fun m ↦ (reluGcnMPNN Ahat W b).updateFun (r + 1) h m) =
      fun m ↦ reluVec
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))ᵀ).toContinuousLinearMap m + b (r + 1)) := by
  ext m p
  rw [reluGcnMPNN_updateFun, reluVec_apply, reluVec_apply, PiLp.add_apply]
  simp [Matrix.mulVec, dotProduct, mul_comm]

private theorem reluGcnMPNN_updateFun_eq_comp {V : Type*} {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (r : ℕ) :
    Function.uncurry ((reluGcnMPNN Ahat W b).updateFun (r + 1)) =
      (fun m ↦ reluVec
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))ᵀ).toContinuousLinearMap m + b (r + 1))) ∘
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (dims r)))
          (EuclideanSpace ℝ (Fin (dims r))) := by
  ext ⟨h, m⟩ p
  simp [reluGcnMPNN_updateFun, Matrix.mulVec, dotProduct, mul_comm]

private theorem reluGcnMPNN_agg_mul_eq {V : Type*} [Fintype V] {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (r : ℕ) (i : V)
    (p : Fin (dims (r + 1))) :
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))ᵀ).toContinuousLinearMap
        (∑ m : V, Ahat i m • mpnnEval (reluGcnMPNN Ahat W b) r 0 m) + b (r + 1)) p =
      (∑ l : V, Ahat i l * ∑ q : Fin (dims r),
        mpnnEval (reluGcnMPNN Ahat W b) r 0 l q * W (r + 1) q p) + b (r + 1) p := by
  rw [PiLp.add_apply]
  congr 1
  rw [show (Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))ᵀ).toContinuousLinearMap
      (∑ m : V, Ahat i m • mpnnEval (reluGcnMPNN Ahat W b) r 0 m) p =
      EuclideanSpace.proj p
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))ᵀ).toContinuousLinearMap
          (∑ m : V, Ahat i m • mpnnEval (reluGcnMPNN Ahat W b) r 0 m)) from rfl,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change (Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))ᵀ).toContinuousLinearMap
    (Ahat i l • mpnnEval (reluGcnMPNN Ahat W b) r 0 l) p = _
  rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Layer differentiability and Jacobian bounds (`α₁ = 0`, `α₂ ≤ β`, `β₁ = 0`, `β₂ ≤ 1`) for
`reluGcnMPNN` with arbitrary layer widths `dims` away from ReLU kinks at `X = 0`. -/
theorem reluGcnMPNN_fderiv_bounds {V : Type*} [Fintype V] {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (ℓ : ℕ) (β : ℝ)
    (hW : ∀ r < ℓ, ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))).toContinuousLinearMap‖ ≤ β)
    (hnz : ∀ r < ℓ, ∀ i : V, ∀ p : Fin (dims (r + 1)), (∑ l : V, Ahat i l *
      ∑ q : Fin (dims r), mpnnEval (reluGcnMPNN Ahat W b) r 0 l q * W (r + 1) q p) +
        b (r + 1) p ≠ 0) :
    (∀ r < ℓ, ∀ i : V,
      DifferentiableAt ℝ (Function.uncurry ((reluGcnMPNN Ahat W b).updateFun (r + 1)))
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 i, ∑ m : V, (reluGcnMPNN Ahat W b).shift i m •
          (reluGcnMPNN Ahat W b).msgFun (r + 1) (mpnnEval (reluGcnMPNN Ahat W b) r 0 i)
            (mpnnEval (reluGcnMPNN Ahat W b) r 0 m))) ∧
    (∀ r < ℓ, ∀ i l : V,
      DifferentiableAt ℝ (Function.uncurry ((reluGcnMPNN Ahat W b).msgFun (r + 1)))
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 i, mpnnEval (reluGcnMPNN Ahat W b) r 0 l)) ∧
    (∀ r < ℓ, ∀ i : V,
      ‖(fderiv ℝ (Function.uncurry ((reluGcnMPNN Ahat W b).updateFun (r + 1)))
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 i, ∑ m : V, (reluGcnMPNN Ahat W b).shift i m •
          (reluGcnMPNN Ahat W b).msgFun (r + 1) (mpnnEval (reluGcnMPNN Ahat W b) r 0 i)
            (mpnnEval (reluGcnMPNN Ahat W b) r 0 m))).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
          (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ 0) ∧
    (∀ r < ℓ, ∀ i : V,
      ‖(fderiv ℝ (Function.uncurry ((reluGcnMPNN Ahat W b).updateFun (r + 1)))
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 i, ∑ m : V, (reluGcnMPNN Ahat W b).shift i m •
          (reluGcnMPNN Ahat W b).msgFun (r + 1) (mpnnEval (reluGcnMPNN Ahat W b) r 0 i)
            (mpnnEval (reluGcnMPNN Ahat W b) r 0 m))).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (dims r)))
          (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ β) ∧
    (∀ r < ℓ, ∀ i l : V,
      ‖(fderiv ℝ (Function.uncurry ((reluGcnMPNN Ahat W b).msgFun (r + 1)))
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 i, mpnnEval (reluGcnMPNN Ahat W b) r 0 l)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
          (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ 0) ∧
    (∀ r < ℓ, ∀ i l : V,
      ‖(fderiv ℝ (Function.uncurry ((reluGcnMPNN Ahat W b).msgFun (r + 1)))
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 i, mpnnEval (reluGcnMPNN Ahat W b) r 0 l)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (dims r)))
          (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ 1) := by
  have hU_diff : ∀ r < ℓ, ∀ i : V,
      DifferentiableAt ℝ (Function.uncurry ((reluGcnMPNN Ahat W b).updateFun (r + 1)))
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 i, ∑ m : V, (reluGcnMPNN Ahat W b).shift i m •
          (reluGcnMPNN Ahat W b).msgFun (r + 1) (mpnnEval (reluGcnMPNN Ahat W b) r 0 i)
            (mpnnEval (reluGcnMPNN Ahat W b) r 0 m)) := fun r hr i ↦ by
    simp only [reluGcnMPNN_shift, reluGcnMPNN_msgFun]
    let E := EuclideanSpace ℝ (Fin (dims r))
    let L := (Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))ᵀ).toContinuousLinearMap
    rw [reluGcnMPNN_updateFun_eq_comp]
    have hv : ∀ p : Fin (dims (r + 1)),
        (L (∑ m : V, Ahat i m • mpnnEval (reluGcnMPNN Ahat W b) r 0 m) + b (r + 1)) p ≠ 0 :=
      fun p ↦ by simpa only [L, reluGcnMPNN_agg_mul_eq] using hnz r hr i p
    have h1 : DifferentiableAt ℝ (fun m ↦ reluVec (L m + b (r + 1)))
        (∑ m : V, Ahat i m • mpnnEval (reluGcnMPNN Ahat W b) r 0 m) :=
      (hasFDerivAt_reluVec hv).differentiableAt.comp
        (∑ m : V, Ahat i m • mpnnEval (reluGcnMPNN Ahat W b) r 0 m)
        (L.differentiableAt.add_const (b (r + 1)))
    exact h1.comp (_, ∑ m : V, Ahat i m • mpnnEval (reluGcnMPNN Ahat W b) r 0 m)
      (ContinuousLinearMap.snd ℝ E E).differentiableAt
  have hM_diff : ∀ r < ℓ, ∀ i l : V,
      DifferentiableAt ℝ (Function.uncurry ((reluGcnMPNN Ahat W b).msgFun (r + 1)))
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 i, mpnnEval (reluGcnMPNN Ahat W b) r 0 l) :=
    fun r _ _ _ ↦ differentiableAt_uncurry_snd (fun _ _ ↦ reluGcnMPNN_msgFun _ _ _ (r + 1) _ _)
      differentiableAt_id
  refine ⟨hU_diff, hM_diff, fun r hr i ↦ ?_, fun r hr i ↦ ?_, fun r hr i l ↦ ?_, fun r hr i l ↦ ?_⟩
  · rw [fderiv_uncurry_comp_inl_eq_zero_of_const_fst
        (E := EuclideanSpace ℝ (Fin (dims r))) (F := EuclideanSpace ℝ (Fin (dims r)))
        (hU_diff r hr i) (fun _ _ _ ↦ by simp [reluGcnMPNN_updateFun]), norm_zero]
  · rw [fderiv_uncurry_comp_inr
        (E := EuclideanSpace ℝ (Fin (dims r))) (F := EuclideanSpace ℝ (Fin (dims r)))
        (hU_diff r hr i),
      show (fun y : EuclideanSpace ℝ (Fin (dims r)) ↦
          (reluGcnMPNN Ahat W b).updateFun (r + 1) (mpnnEval (reluGcnMPNN Ahat W b) r 0 i) y) =
        fun m ↦ reluVec
          ((Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))ᵀ).toContinuousLinearMap m + b (r + 1)) from
        reluGcnMPNN_updateFun_eq Ahat W b r _]
    let m₀ : EuclideanSpace ℝ (Fin (dims r)) := ∑ m : V, (reluGcnMPNN Ahat W b).shift i m •
      (reluGcnMPNN Ahat W b).msgFun (r + 1) (mpnnEval (reluGcnMPNN Ahat W b) r 0 i)
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 m)
    let L := (Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))ᵀ).toContinuousLinearMap
    have hv : ∀ p : Fin (dims (r + 1)), (L m₀ + b (r + 1)) p ≠ 0 := fun p ↦ by
      simpa only [L, m₀, reluGcnMPNN_shift, reluGcnMPNN_msgFun, reluGcnMPNN_agg_mul_eq] using
        hnz r hr i p
    have haff : HasFDerivAt (fun m ↦ L m + b (r + 1)) L m₀ :=
      L.hasFDerivAt.add_const (b (r + 1))
    rw [show (fun m ↦ reluVec (L m + b (r + 1))) = reluVec ∘ fun m ↦ L m + b (r + 1) from rfl,
      ((hasFDerivAt_reluVec hv).differentiableAt.hasFDerivAt.comp m₀ haff).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      ‖fderiv ℝ reluVec (L m₀ + b (r + 1))‖ * ‖L‖ ≤ 1 * ‖L‖ :=
        mul_le_mul_of_nonneg_right (norm_fderiv_reluVec_le_one hv) (norm_nonneg _)
      _ = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))).toContinuousLinearMap‖ := by
        rw [one_mul]; exact norm_toEuclideanLin_clm_transpose (W (r + 1))
      _ ≤ β := hW r hr
  · rw [fderiv_uncurry_comp_inl_eq_zero_of_const_fst
        (E := EuclideanSpace ℝ (Fin (dims r))) (F := EuclideanSpace ℝ (Fin (dims r)))
        (hM_diff r hr i l) (fun _ _ _ ↦ by simp [reluGcnMPNN_msgFun]), norm_zero]
  · rw [fderiv_uncurry_comp_inr
        (E := EuclideanSpace ℝ (Fin (dims r))) (F := EuclideanSpace ℝ (Fin (dims r)))
        (hM_diff r hr i l)]
    rw [show (fun y : EuclideanSpace ℝ (Fin (dims r)) ↦ (reluGcnMPNN Ahat W b).msgFun (r + 1)
        (mpnnEval (reluGcnMPNN Ahat W b) r 0 i) y) = ContinuousLinearMap.id ℝ _ from by
      ext y p; simp [reluGcnMPNN_msgFun], ContinuousLinearMap.fderiv]
    exact ContinuousLinearMap.norm_id_le

/-- Differentiability at `X = 0` of `reluGcnMPNN` away from ReLU kinks. -/
theorem reluGcnMPNN_differentiableAt {V : Type*} [Fintype V] {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (ℓ : ℕ)
    (hnz : ∀ r < ℓ, ∀ i : V, ∀ p : Fin (dims (r + 1)), (∑ l : V, Ahat i l *
      ∑ q : Fin (dims r), mpnnEval (reluGcnMPNN Ahat W b) r 0 l q * W (r + 1) q p) +
        b (r + 1) p ≠ 0)
    {r : ℕ} (hr : r ≤ ℓ) (i : V) :
    DifferentiableAt ℝ (fun X ↦ mpnnEval (reluGcnMPNN Ahat W b) r X i) 0 := by
  let β : ℝ := ∑ r' ∈ Finset.range ℓ,
    ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (W (r' + 1))).toContinuousLinearMap‖
  have hW : ∀ r' < ℓ,
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (W (r' + 1))).toContinuousLinearMap‖ ≤ β := fun r' hr' ↦
    Finset.single_le_sum
      (f := fun k ↦ ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (W (k + 1))).toContinuousLinearMap‖)
      (fun k _ ↦ norm_nonneg _) (Finset.mem_range.mpr hr')
  have ⟨hU, hM, _⟩ := reluGcnMPNN_fderiv_bounds Ahat W b ℓ β hW hnz
  exact differentiableAt_mpnnEval (reluGcnMPNN Ahat W b) ℓ hU hM hr i

/-- Nonnegative shift/weights together with strictly positive layer biases automatically guarantee
nonzero ReLU pre-activations at `X = 0` for every layer `r < ℓ`, vertex `i`, and feature `p`. -/
theorem reluGcnMPNN_pos_bias_hnz {V : Type*} [Fintype V] {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (ℓ : ℕ)
    (hAhat : ∀ i l : V, 0 ≤ Ahat i l)
    (hW_nonneg : ∀ r < ℓ, ∀ q : Fin (dims r), ∀ p : Fin (dims (r + 1)), 0 ≤ W (r + 1) q p)
    (hb_pos : ∀ r < ℓ, ∀ p : Fin (dims (r + 1)), 0 < b (r + 1) p) :
    ∀ r < ℓ, ∀ i : V, ∀ p : Fin (dims (r + 1)),
      (∑ l : V, Ahat i l *
        ∑ q : Fin (dims r), mpnnEval (reluGcnMPNN Ahat W b) r 0 l q * W (r + 1) q p) +
          b (r + 1) p ≠ 0 := by
  have heval_nonneg : ∀ r : ℕ, ∀ l : V, ∀ q : Fin (dims r),
      0 ≤ mpnnEval (reluGcnMPNN Ahat W b) r 0 l q := fun r l q ↦ by
    cases r with
    | zero => simp [mpnnEval_zero]
    | succ r =>
      rw [mpnnEval_succ, mpnnStep_reluGcnMPNN, reluGcnStep_apply]
      exact le_max_left 0 _
  intro r hr i p
  have hsum_nonneg :
      0 ≤ ∑ l : V, Ahat i l *
        ∑ q : Fin (dims r), mpnnEval (reluGcnMPNN Ahat W b) r 0 l q * W (r + 1) q p := by
    refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (hAhat i l) ?_
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (heval_nonneg r l q) (hW_nonneg r hr q p)
  exact (add_pos_of_nonneg_of_pos hsum_nonneg (hb_pos r hr p)).ne'

/-- Concrete kink witness showing why bias-free ReLU GCNs fail Fréchet differentiability at
`X = 0`: for `V = Fin 1`, `dims = fun _ ↦ 1`, `Ahat = 1`, `W = fun _ ↦ 1`, and `b = fun _ ↦ 0`,
the 1-layer output restricts along `t ↦ t • e₀` to `t ↦ max 0 t`, which is not differentiable at
`0`. -/
theorem reluGcnMPNN_zero_bias_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ
      (fun X : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        mpnnEval (reluGcnMPNN (dims := fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))) 1 X 0)
      0 := by
  intro hdiff
  let e₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let γ : ℝ →L[ℝ] (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp :
      DifferentiableAt ℝ
        (fun t : ℝ ↦
          proj (mpnnEval (reluGcnMPNN (dims := fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))) 1 (γ t) 0))
        0 := by
    have hγ0 : γ 0 = 0 := map_zero γ
    have hdiff0 :
        DifferentiableAt ℝ
          (fun X : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
            mpnnEval (reluGcnMPNN (dims := fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))) 1 X 0)
          (γ 0) := by
      simpa only [hγ0] using hdiff
    exact proj.differentiableAt.comp (0 : ℝ) (hdiff0.comp (0 : ℝ) γ.differentiableAt)
  have hfun :
      (fun t : ℝ ↦
        proj (mpnnEval (reluGcnMPNN (dims := fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))) 1 (γ t) 0)) =
      fun t : ℝ ↦ max 0 t := by
    ext t
    change mpnnEval (reluGcnMPNN (dims := fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))) 1 (γ t) 0 0 = max 0 t
    rw [mpnnEval_succ, mpnnEval_zero, mpnnStep_reluGcnMPNN, reluGcnStep_apply]
    simp [γ, e₀]
  rw [hfun] at hcomp
  rcases hcomp.hasDerivAt with hd
  have hright : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (deriv (fun t : ℝ ↦ max 0 t) 0)) := by
    refine hd.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [max_eq_right ht.le, inv_mul_cancel₀ ht.ne']
  have hleft : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (nhdsWithin 0 (Set.Iio 0))
      (nhds (deriv (fun t : ℝ ↦ max 0 t) 0)) := by
    refine hd.tendsto_slope_zero_left.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp [max_eq_left ht.le]
  have h1 : deriv (fun t : ℝ ↦ max 0 t) 0 = 1 :=
    tendsto_nhds_unique hright tendsto_const_nhds
  have h0 : deriv (fun t : ℝ ↦ max 0 t) 0 = 0 :=
    tendsto_nhds_unique hleft tendsto_const_nhds
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {dims : ℕ → ℕ}
  (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
  (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (ℓ : ℕ) (β : ℝ)
  (hβ : 0 ≤ β)
  (hW : ∀ r < ℓ, ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (W (r + 1))).toContinuousLinearMap‖ ≤ β)
  (hAhat : ∀ i l : V, 0 ≤ Ahat i l)
  (hnz : ∀ r < ℓ, ∀ i : V, ∀ p : Fin (dims (r + 1)),
    (∑ l : V, Ahat i l *
      ∑ q : Fin (dims r), mpnnEval (reluGcnMPNN Ahat W b) r 0 l q * W (r + 1) q p) +
      b (r + 1) p ≠ 0)

include hβ hW hAhat hnz

/-- ReLU GCN local signal sensitivity bound (`main.tex:611`) away from ReLU kinks at `X = 0`. -/
theorem abs_signalSensitivity_reluGcnMPNN_le {κ : Type*} [DecidableEq κ]
    (y : V → κ) (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |signalSensitivity (mpnnEval (reluGcnMPNN Ahat W b) ℓ) y i p q r| ≤
      β ^ (2 * ℓ) * classBottleneckScore Ahat ℓ ℓ y i := by
  rcases reluGcnMPNN_fderiv_bounds Ahat W b ℓ β hW hnz with ⟨hU_d, hM_d, hU₁, hU₂, hM₁, hM₂⟩
  simpa [mul_one, reluGcnMPNN_shift] using
    abs_signalSensitivity_mpnnEval_isotropic_zero_self_le (reluGcnMPNN Ahat W b) ℓ β 1 hβ
      zero_le_one (fun a c ↦ by simpa [reluGcnMPNN_shift] using hAhat a c)
      hU_d hM_d hU₂ hU₁ hM₁ hM₂ y i p q r

/-- ReLU GCN local global-sensitivity bound (`main.tex:611`) away from ReLU kinks at `X = 0`. -/
theorem abs_globalSensitivity_reluGcnMPNN_le
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |globalSensitivity (mpnnEval (reluGcnMPNN Ahat W b) ℓ) i p q r| ≤
      β ^ (2 * ℓ) * totalBottleneckScore Ahat ℓ ℓ i := by
  rcases reluGcnMPNN_fderiv_bounds Ahat W b ℓ β hW hnz with ⟨hU_d, hM_d, hU₁, hU₂, hM₁, hM₂⟩
  simpa [mul_one, reluGcnMPNN_shift] using
    abs_globalSensitivity_mpnnEval_isotropic_zero_self_le (reluGcnMPNN Ahat W b) ℓ β 1 hβ
      zero_le_one (fun a c ↦ by simpa [reluGcnMPNN_shift] using hAhat a c)
      hU_d hM_d hU₂ hU₁ hM₁ hM₂ i p q r

/-- ReLU GCN local noise sensitivity bound (`main.tex:611`) away from ReLU kinks at `X = 0`. -/
theorem abs_noiseSensitivity_reluGcnMPNN_le
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |noiseSensitivity (mpnnEval (reluGcnMPNN Ahat W b) ℓ) i p q r| ≤
      β ^ (2 * ℓ) * selfBottleneckScore Ahat ℓ ℓ i := by
  rcases reluGcnMPNN_fderiv_bounds Ahat W b ℓ β hW hnz with ⟨hU_d, hM_d, hU₁, hU₂, hM₁, hM₂⟩
  simpa [mul_one, reluGcnMPNN_shift] using
    abs_noiseSensitivity_mpnnEval_isotropic_zero_self_le (reluGcnMPNN Ahat W b) ℓ β 1 hβ
      zero_le_one (fun a c ↦ by simpa [reluGcnMPNN_shift] using hAhat a c)
      hU_d hM_d hU₂ hU₁ hM₁ hM₂ i p q r

/-- Symmetric-shift ReLU GCN average signal sensitivity bound away from ReLU kinks at `X = 0`. -/
theorem abs_avgSignalSensitivity_reluGcnMPNN_le_of_isSymm {κ : Type*} [DecidableEq κ]
    (hSymm : Ahat.IsSymm) (y : V → κ) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgSignalSensitivity (mpnnEval (reluGcnMPNN Ahat W b) ℓ) y p q r| ≤
      β ^ (2 * ℓ) * higherOrderHomophily Ahat (2 * ℓ) y := by
  rcases reluGcnMPNN_fderiv_bounds Ahat W b ℓ β hW hnz with ⟨hU_d, hM_d, hU₁, hU₂, hM₁, hM₂⟩
  simpa [mul_one, reluGcnMPNN_shift] using
    abs_avgSignalSensitivity_mpnnEval_isotropic_zero_self_le_of_isSymm (reluGcnMPNN Ahat W b) ℓ β 1
      hβ zero_le_one (fun a c ↦ by simpa [reluGcnMPNN_shift] using hAhat a c)
      hU_d hM_d hU₂ hU₁ hM₁ hM₂ (by simpa [reluGcnMPNN_shift] using hSymm) y p q r

/-- Symmetric-shift ReLU GCN average global sensitivity bound away from ReLU kinks at `X = 0`. -/
theorem abs_avgGlobalSensitivity_reluGcnMPNN_le_of_isSymm
    (hSymm : Ahat.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgGlobalSensitivity (mpnnEval (reluGcnMPNN Ahat W b) ℓ) p q r| ≤
      β ^ (2 * ℓ) * higherOrderTotalConn Ahat (2 * ℓ) := by
  rcases reluGcnMPNN_fderiv_bounds Ahat W b ℓ β hW hnz with ⟨hU_d, hM_d, hU₁, hU₂, hM₁, hM₂⟩
  simpa [mul_one, reluGcnMPNN_shift] using
    abs_avgGlobalSensitivity_mpnnEval_isotropic_zero_self_le_of_isSymm (reluGcnMPNN Ahat W b) ℓ β 1
      hβ zero_le_one (fun a c ↦ by simpa [reluGcnMPNN_shift] using hAhat a c)
      hU_d hM_d hU₂ hU₁ hM₁ hM₂ (by simpa [reluGcnMPNN_shift] using hSymm) p q r

/-- Symmetric-shift ReLU GCN average noise sensitivity bound away from ReLU kinks at `X = 0`. -/
theorem abs_avgNoiseSensitivity_reluGcnMPNN_le_of_isSymm
    (hSymm : Ahat.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgNoiseSensitivity (mpnnEval (reluGcnMPNN Ahat W b) ℓ) p q r| ≤
      β ^ (2 * ℓ) * higherOrderSelfConn Ahat (2 * ℓ) := by
  rcases reluGcnMPNN_fderiv_bounds Ahat W b ℓ β hW hnz with ⟨hU_d, hM_d, hU₁, hU₂, hM₁, hM₂⟩
  simpa [mul_one, reluGcnMPNN_shift] using
    abs_avgNoiseSensitivity_mpnnEval_isotropic_zero_self_le_of_isSymm (reluGcnMPNN Ahat W b) ℓ β 1
      hβ zero_le_one (fun a c ↦ by simpa [reluGcnMPNN_shift] using hAhat a c)
      hU_d hM_d hU₂ hU₁ hM₁ hM₂ (by simpa [reluGcnMPNN_shift] using hSymm) p q r

end ReLUGcn

/-! ### 3. Linear SGC Specialization -/

/-- Linear SGC viewed as an `MPNNModel` with `U_r(h, m) = m` and `M_r(h, h') = h' W`. -/
def linearGcnMPNN {V : Type*} {d : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    MPNNModel V (fun _ ↦ d) (fun _ ↦ d) where
  shift := Ahat
  updateFun _ _ m := m
  msgFun _ _ h' := WithLp.toLp 2 fun p ↦ ∑ q : Fin d, h' q * W q p

@[simp]
theorem linearGcnMPNN_shift {V : Type*} {d : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    (linearGcnMPNN Ahat W).shift = Ahat := by unfold linearGcnMPNN; rfl

@[simp]
theorem linearGcnMPNN_updateFun {V : Type*} {d : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ)
    (h m : EuclideanSpace ℝ (Fin d)) : (linearGcnMPNN Ahat W).updateFun r h m = m := by
  unfold linearGcnMPNN; rfl

@[simp]
theorem linearGcnMPNN_msgFun {V : Type*} {d : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ)
    (h h' : EuclideanSpace ℝ (Fin d)) :
    (linearGcnMPNN Ahat W).msgFun r h h' = WithLp.toLp 2 fun p ↦ ∑ q : Fin d, h' q * W q p := by
  unfold linearGcnMPNN; rfl

/-- Iterating `linearGcnMPNN Ahat W` for `ℓ` layers coincides with `sgcEval Ahat (W ^ ℓ) ℓ`. -/
theorem mpnnEval_linearGcnMPNN_eq_sgcEval {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (ℓ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) :
    mpnnEval (linearGcnMPNN Ahat W) ℓ X = sgcEval Ahat (W ^ ℓ) ℓ X := by
  induction ℓ with
  | zero => ext i p; simp [mpnnEval_zero, sgcEval_apply, Matrix.one_apply]
  | succ ℓ ih =>
    ext i p
    rw [mpnnEval_succ, ih, mpnnStep_apply, linearGcnMPNN_updateFun, linearGcnMPNN_shift]
    simp_rw [linearGcnMPNN_msgFun]
    have hsum : (∑ m : V, Ahat i m • WithLp.toLp 2 (fun p ↦ ∑ q : Fin d,
          sgcEval Ahat (W ^ ℓ) ℓ X m q * W q p)) p =
        ∑ m : V, Ahat i m * ∑ q : Fin d, sgcEval Ahat (W ^ ℓ) ℓ X m q * W q p := by
      rw [show (∑ m : V, Ahat i m • WithLp.toLp 2 (fun p ↦ ∑ q : Fin d,
            sgcEval Ahat (W ^ ℓ) ℓ X m q * W q p)) p =
          EuclideanSpace.proj p (∑ m : V, Ahat i m • WithLp.toLp 2 (fun p ↦ ∑ q : Fin d,
            sgcEval Ahat (W ^ ℓ) ℓ X m q * W q p)) from rfl, map_sum]
      simp
    rw [hsum]
    conv_rhs => rw [sgcEval_apply, pow_succ', pow_succ]
    simp_rw [sgcEval_apply, Matrix.mul_apply]
    have hL : (∑ m : V, Ahat i m * ∑ q : Fin d,
          (∑ j : V, (Ahat ^ ℓ) m j * ∑ r : Fin d, X j r * (W ^ ℓ) r q) * W q p) =
        ∑ m : V, ∑ j : V, ∑ q : Fin d, ∑ r : Fin d,
          Ahat i m * (Ahat ^ ℓ) m j * (X j r * ((W ^ ℓ) r q * W q p)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      calc
        ∑ q : Fin d, Ahat i m * ((∑ j : V, (Ahat ^ ℓ) m j *
              ∑ r : Fin d, X j r * (W ^ ℓ) r q) * W q p)
            = ∑ q : Fin d, ∑ j : V,
                Ahat i m * (((Ahat ^ ℓ) m j * ∑ r : Fin d, X j r * (W ^ ℓ) r q) * W q p) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ j : V, ∑ q : Fin d,
                Ahat i m * (((Ahat ^ ℓ) m j * ∑ r : Fin d, X j r * (W ^ ℓ) r q) * W q p) :=
              Finset.sum_comm
        _ = ∑ j : V, ∑ q : Fin d, ∑ r : Fin d,
                Ahat i m * (Ahat ^ ℓ) m j * (X j r * ((W ^ ℓ) r q * W q p)) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hR : (∑ j : V, (∑ m : V, Ahat i m * (Ahat ^ ℓ) m j) *
          ∑ r : Fin d, X j r * ∑ q : Fin d, (W ^ ℓ) r q * W q p) =
        ∑ m : V, ∑ j : V, ∑ q : Fin d, ∑ r : Fin d,
          Ahat i m * (Ahat ^ ℓ) m j * (X j r * ((W ^ ℓ) r q * W q p)) := by
      calc
        (∑ j : V, (∑ m : V, Ahat i m * (Ahat ^ ℓ) m j) *
              ∑ r : Fin d, X j r * ∑ q : Fin d, (W ^ ℓ) r q * W q p)
            = ∑ j : V, ∑ m : V, Ahat i m * (Ahat ^ ℓ) m j *
                ∑ r : Fin d, X j r * ∑ q : Fin d, (W ^ ℓ) r q * W q p := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
        _ = ∑ m : V, ∑ j : V, Ahat i m * (Ahat ^ ℓ) m j *
                ∑ r : Fin d, X j r * ∑ q : Fin d, (W ^ ℓ) r q * W q p :=
              Finset.sum_comm
        _ = ∑ m : V, ∑ j : V, ∑ q : Fin d, ∑ r : Fin d,
                Ahat i m * (Ahat ^ ℓ) m j * (X j r * ((W ^ ℓ) r q * W q p)) := by
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              calc
                (∑ r : Fin d, Ahat i m * (Ahat ^ ℓ) m j *
                      (X j r * ∑ q : Fin d, (W ^ ℓ) r q * W q p))
                    = ∑ r : Fin d, ∑ q : Fin d,
                        Ahat i m * (Ahat ^ ℓ) m j * (X j r * ((W ^ ℓ) r q * W q p)) := by
                      refine Finset.sum_congr rfl fun r _ ↦ ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                _ = ∑ q : Fin d, ∑ r : Fin d,
                        Ahat i m * (Ahat ^ ℓ) m j * (X j r * ((W ^ ℓ) r q * W q p)) :=
                      Finset.sum_comm
    rw [hL, hR]

section LinearSGC

private theorem linearGcnMPNN_msgFun_eq {V : Type*} {d : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ)
    (h h' : EuclideanSpace ℝ (Fin d)) :
    (linearGcnMPNN Ahat W).msgFun r h h' = Matrix.toEuclideanCLM (𝕜 := ℝ) Wᵀ h' := by
  ext p
  rw [linearGcnMPNN_msgFun, Matrix.toEuclideanCLM_apply_apply]
  simp [mul_comm]

/-- Layer differentiability and derivative bounds (`α₁ = 0`, `α₂ = 1`, `β₁ = 0`,
`β₂ = ‖Matrix.toEuclideanCLM W‖`) everywhere for `linearGcnMPNN`. -/
theorem linearGcnMPNN_fderiv_bounds {V : Type*} {d : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ)
    (a b : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (Function.uncurry ((linearGcnMPNN Ahat W).updateFun r)) (a, b) ∧
    DifferentiableAt ℝ (Function.uncurry ((linearGcnMPNN Ahat W).msgFun r)) (a, b) ∧
    ‖(fderiv ℝ (Function.uncurry ((linearGcnMPNN Ahat W).updateFun r)) (a, b)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))‖ ≤ 0 ∧
    ‖(fderiv ℝ (Function.uncurry ((linearGcnMPNN Ahat W).updateFun r)) (a, b)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))‖ ≤ 1 ∧
    ‖(fderiv ℝ (Function.uncurry ((linearGcnMPNN Ahat W).msgFun r)) (a, b)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))‖ ≤ 0 ∧
    ‖(fderiv ℝ (Function.uncurry ((linearGcnMPNN Ahat W).msgFun r)) (a, b)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ := by
  have hU : DifferentiableAt ℝ (Function.uncurry ((linearGcnMPNN Ahat W).updateFun r)) (a, b) :=
    differentiableAt_uncurry_snd (a := a) (b := b)
      (fun x y ↦ linearGcnMPNN_updateFun Ahat W r x y)
      (differentiableAt_id : DifferentiableAt ℝ id b)
  have hM : DifferentiableAt ℝ (Function.uncurry ((linearGcnMPNN Ahat W).msgFun r)) (a, b) :=
    differentiableAt_uncurry_snd (a := a) (b := b)
      (linearGcnMPNN_msgFun_eq Ahat W r) (Matrix.toEuclideanCLM (𝕜 := ℝ) Wᵀ).differentiableAt
  refine ⟨hU, hM, ?_, ?_, ?_, ?_⟩
  · rw [fderiv_uncurry_comp_inl_eq_zero_of_const_fst hU
      (fun _ _ _ ↦ by simp [linearGcnMPNN_updateFun]), norm_zero]
  · rw [fderiv_uncurry_comp_inr hU,
      show (fun y : EuclideanSpace ℝ (Fin d) ↦ (linearGcnMPNN Ahat W).updateFun r a y) =
        ContinuousLinearMap.id ℝ _ from by ext y p; simp [linearGcnMPNN_updateFun],
      ContinuousLinearMap.fderiv]
    exact ContinuousLinearMap.norm_id_le
  · rw [fderiv_uncurry_comp_inl_eq_zero_of_const_fst hM
      (fun _ _ _ ↦ by simp [linearGcnMPNN_msgFun]), norm_zero]
  · rw [fderiv_uncurry_comp_inr hM,
      show (fun y ↦ (linearGcnMPNN Ahat W).msgFun r a y) = Matrix.toEuclideanCLM (𝕜 := ℝ) Wᵀ from
        funext (linearGcnMPNN_msgFun_eq Ahat W r a),
      ContinuousLinearMap.fderiv, norm_toEuclideanCLM_transpose]

/-- `sgcEval Ahat (W ^ ℓ) ℓ` is differentiable everywhere at `X = 0` without kink restriction. -/
theorem sgcEval_pow_differentiableAt {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (ℓ : ℕ) (i : V) :
    DifferentiableAt ℝ (fun X ↦ sgcEval Ahat (W ^ ℓ) ℓ X i) 0 := by
  rw [show (fun X ↦ sgcEval Ahat (W ^ ℓ) ℓ X i) =
      fun X ↦ mpnnEval (linearGcnMPNN Ahat W) ℓ X i from by
    ext X p; rw [mpnnEval_linearGcnMPNN_eq_sgcEval]]
  exact differentiableAt_mpnnEval (linearGcnMPNN Ahat W) ℓ
    (fun r _ _ ↦ (linearGcnMPNN_fderiv_bounds Ahat W (r + 1) _ _).1)
    (fun r _ _ _ ↦ (linearGcnMPNN_fderiv_bounds Ahat W (r + 1) _ _).2.1) le_rfl i

section LinearSGCSensitivity

variable {V : Type*} [Fintype V] {d : ℕ}
  (Ahat : Matrix V V ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (ℓ : ℕ)
  (hAhat : ∀ i l : V, 0 ≤ Ahat i l)

private theorem linearGcnMPNN_fderiv_tuple :
    (∀ r < ℓ, ∀ i : V,
      DifferentiableAt ℝ (Function.uncurry ((linearGcnMPNN Ahat W).updateFun (r + 1)))
        (mpnnEval (linearGcnMPNN Ahat W) r 0 i, ∑ m : V, (linearGcnMPNN Ahat W).shift i m •
          (linearGcnMPNN Ahat W).msgFun (r + 1) (mpnnEval (linearGcnMPNN Ahat W) r 0 i)
            (mpnnEval (linearGcnMPNN Ahat W) r 0 m))) ∧
    (∀ r < ℓ, ∀ i l : V,
      DifferentiableAt ℝ (Function.uncurry ((linearGcnMPNN Ahat W).msgFun (r + 1)))
        (mpnnEval (linearGcnMPNN Ahat W) r 0 i, mpnnEval (linearGcnMPNN Ahat W) r 0 l)) ∧
    (∀ r < ℓ, ∀ i : V,
      ‖(fderiv ℝ (Function.uncurry ((linearGcnMPNN Ahat W).updateFun (r + 1)))
        (mpnnEval (linearGcnMPNN Ahat W) r 0 i, ∑ m : V, (linearGcnMPNN Ahat W).shift i m •
          (linearGcnMPNN Ahat W).msgFun (r + 1) (mpnnEval (linearGcnMPNN Ahat W) r 0 i)
            (mpnnEval (linearGcnMPNN Ahat W) r 0 m))).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))‖ ≤ 0) ∧
    (∀ r < ℓ, ∀ i : V,
      ‖(fderiv ℝ (Function.uncurry ((linearGcnMPNN Ahat W).updateFun (r + 1)))
        (mpnnEval (linearGcnMPNN Ahat W) r 0 i, ∑ m : V, (linearGcnMPNN Ahat W).shift i m •
          (linearGcnMPNN Ahat W).msgFun (r + 1) (mpnnEval (linearGcnMPNN Ahat W) r 0 i)
            (mpnnEval (linearGcnMPNN Ahat W) r 0 m))).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))‖ ≤ 1) ∧
    (∀ r < ℓ, ∀ i l : V,
      ‖(fderiv ℝ (Function.uncurry ((linearGcnMPNN Ahat W).msgFun (r + 1)))
        (mpnnEval (linearGcnMPNN Ahat W) r 0 i, mpnnEval (linearGcnMPNN Ahat W) r 0 l)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))‖ ≤ 0) ∧
    (∀ r < ℓ, ∀ i l : V,
      ‖(fderiv ℝ (Function.uncurry ((linearGcnMPNN Ahat W).msgFun (r + 1)))
        (mpnnEval (linearGcnMPNN Ahat W) r 0 i, mpnnEval (linearGcnMPNN Ahat W) r 0 l)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖) :=
  ⟨fun r _ _ ↦ (linearGcnMPNN_fderiv_bounds Ahat W (r + 1) _ _).1,
   fun r _ _ _ ↦ (linearGcnMPNN_fderiv_bounds Ahat W (r + 1) _ _).2.1,
   fun r _ _ ↦ (linearGcnMPNN_fderiv_bounds Ahat W (r + 1) _ _).2.2.1,
   fun r _ _ ↦ (linearGcnMPNN_fderiv_bounds Ahat W (r + 1) _ _).2.2.2.1,
   fun r _ _ _ ↦ (linearGcnMPNN_fderiv_bounds Ahat W (r + 1) _ _).2.2.2.2.1,
   fun r _ _ _ ↦ (linearGcnMPNN_fderiv_bounds Ahat W (r + 1) _ _).2.2.2.2.2⟩

include hAhat

private theorem abs_signalSensitivity_linearGcnMPNN_le [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (y : V → κ) (i : V) (p q r : Fin d) :
    |signalSensitivity (mpnnEval (linearGcnMPNN Ahat W) ℓ) y i p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * classBottleneckScore Ahat ℓ ℓ y i := by
  rcases linearGcnMPNN_fderiv_tuple Ahat W ℓ with ⟨h1, h2, h3, h4, h5, h6⟩
  simpa [one_mul, linearGcnMPNN_shift] using
    abs_signalSensitivity_mpnnEval_isotropic_zero_self_le (linearGcnMPNN Ahat W) ℓ 1
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ zero_le_one (norm_nonneg _)
      (fun a b ↦ by simpa [linearGcnMPNN_shift] using hAhat a b) h1 h2 h4 h3 h5 h6 y i p q r

private theorem abs_noiseSensitivity_linearGcnMPNN_le [DecidableEq V] (i : V) (p q r : Fin d) :
    |noiseSensitivity (mpnnEval (linearGcnMPNN Ahat W) ℓ) i p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * selfBottleneckScore Ahat ℓ ℓ i := by
  rcases linearGcnMPNN_fderiv_tuple Ahat W ℓ with ⟨h1, h2, h3, h4, h5, h6⟩
  simpa [one_mul, linearGcnMPNN_shift] using
    abs_noiseSensitivity_mpnnEval_isotropic_zero_self_le (linearGcnMPNN Ahat W) ℓ 1
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ zero_le_one (norm_nonneg _)
      (fun a b ↦ by simpa [linearGcnMPNN_shift] using hAhat a b) h1 h2 h4 h3 h5 h6 i p q r

private theorem abs_avgSignalSensitivity_linearGcnMPNN_le_of_isSymm [DecidableEq V] {κ : Type*}
    [DecidableEq κ] (hSymm : Ahat.IsSymm) (y : V → κ) (p q r : Fin d) :
    |avgSignalSensitivity (mpnnEval (linearGcnMPNN Ahat W) ℓ) y p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * higherOrderHomophily Ahat (2 * ℓ) y := by
  rcases linearGcnMPNN_fderiv_tuple Ahat W ℓ with ⟨h1, h2, h3, h4, h5, h6⟩
  simpa [one_mul, linearGcnMPNN_shift] using
    abs_avgSignalSensitivity_mpnnEval_isotropic_zero_self_le_of_isSymm (linearGcnMPNN Ahat W) ℓ 1
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ zero_le_one (norm_nonneg _)
      (fun a b ↦ by simpa [linearGcnMPNN_shift] using hAhat a b) h1 h2 h4 h3 h5 h6
      (by simpa [linearGcnMPNN_shift] using hSymm) y p q r

private theorem abs_avgNoiseSensitivity_linearGcnMPNN_le_of_isSymm [DecidableEq V]
    (hSymm : Ahat.IsSymm) (p q r : Fin d) :
    |avgNoiseSensitivity (mpnnEval (linearGcnMPNN Ahat W) ℓ) p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * higherOrderSelfConn Ahat (2 * ℓ) := by
  rcases linearGcnMPNN_fderiv_tuple Ahat W ℓ with ⟨h1, h2, h3, h4, h5, h6⟩
  simpa [one_mul, linearGcnMPNN_shift] using
    abs_avgNoiseSensitivity_mpnnEval_isotropic_zero_self_le_of_isSymm (linearGcnMPNN Ahat W) ℓ 1
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ zero_le_one (norm_nonneg _)
      (fun a b ↦ by simpa [linearGcnMPNN_shift] using hAhat a b) h1 h2 h4 h3 h5 h6
      (by simpa [linearGcnMPNN_shift] using hSymm) p q r

/-- Linear SGC local signal sensitivity bound without kink restriction. -/
theorem abs_signalSensitivity_sgcEval_pow_le [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (y : V → κ) (i : V) (p q r : Fin d) :
    |signalSensitivity (sgcEval Ahat (W ^ ℓ) ℓ) y i p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * classBottleneckScore Ahat ℓ ℓ y i := by
  rw [show sgcEval Ahat (W ^ ℓ) ℓ = mpnnEval (linearGcnMPNN Ahat W) ℓ from
    (funext (mpnnEval_linearGcnMPNN_eq_sgcEval Ahat W ℓ)).symm]
  exact abs_signalSensitivity_linearGcnMPNN_le Ahat W ℓ hAhat y i p q r

/-- Linear SGC local global-sensitivity bound without kink restriction. -/
theorem abs_globalSensitivity_sgcEval_pow_le [DecidableEq V] (i : V) (p q r : Fin d) :
    |globalSensitivity (sgcEval Ahat (W ^ ℓ) ℓ) i p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * totalBottleneckScore Ahat ℓ ℓ i := by
  simpa [signalSensitivity_def, globalSensitivity_def, classBottleneckScore_def,
    totalBottleneckScore_def] using
    abs_signalSensitivity_sgcEval_pow_le Ahat W ℓ hAhat (fun _ : V ↦ ()) i p q r

/-- Linear SGC local noise sensitivity bound without kink restriction. -/
theorem abs_noiseSensitivity_sgcEval_pow_le [DecidableEq V] (i : V) (p q r : Fin d) :
    |noiseSensitivity (sgcEval Ahat (W ^ ℓ) ℓ) i p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * selfBottleneckScore Ahat ℓ ℓ i := by
  rw [show sgcEval Ahat (W ^ ℓ) ℓ = mpnnEval (linearGcnMPNN Ahat W) ℓ from
    (funext (mpnnEval_linearGcnMPNN_eq_sgcEval Ahat W ℓ)).symm]
  exact abs_noiseSensitivity_linearGcnMPNN_le Ahat W ℓ hAhat i p q r

/-- Symmetric-shift linear SGC average signal sensitivity bound without kink restriction. -/
theorem abs_avgSignalSensitivity_sgcEval_pow_le_of_isSymm [DecidableEq V] {κ : Type*}
    [DecidableEq κ] (hSymm : Ahat.IsSymm) (y : V → κ) (p q r : Fin d) :
    |avgSignalSensitivity (sgcEval Ahat (W ^ ℓ) ℓ) y p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * higherOrderHomophily Ahat (2 * ℓ) y := by
  rw [show sgcEval Ahat (W ^ ℓ) ℓ = mpnnEval (linearGcnMPNN Ahat W) ℓ from
    (funext (mpnnEval_linearGcnMPNN_eq_sgcEval Ahat W ℓ)).symm]
  exact abs_avgSignalSensitivity_linearGcnMPNN_le_of_isSymm Ahat W ℓ hAhat hSymm y p q r

/-- Symmetric-shift linear SGC average global sensitivity bound without kink restriction. -/
theorem abs_avgGlobalSensitivity_sgcEval_pow_le_of_isSymm [DecidableEq V]
    (hSymm : Ahat.IsSymm) (p q r : Fin d) :
    |avgGlobalSensitivity (sgcEval Ahat (W ^ ℓ) ℓ) p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * higherOrderTotalConn Ahat (2 * ℓ) := by
  simpa [avgSignalSensitivity_def, avgGlobalSensitivity_def, signalSensitivity_def,
    globalSensitivity_def, higherOrderHomophily_def, higherOrderTotalConn_def,
    weightedHomophily_def, totalConnectivity_def] using
    abs_avgSignalSensitivity_sgcEval_pow_le_of_isSymm Ahat W ℓ hAhat hSymm (fun _ : V ↦ ()) p q r

/-- Symmetric-shift linear SGC average noise sensitivity bound without kink restriction. -/
theorem abs_avgNoiseSensitivity_sgcEval_pow_le_of_isSymm [DecidableEq V]
    (hSymm : Ahat.IsSymm) (p q r : Fin d) :
    |avgNoiseSensitivity (sgcEval Ahat (W ^ ℓ) ℓ) p q r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ (2 * ℓ) * higherOrderSelfConn Ahat (2 * ℓ) := by
  rw [show sgcEval Ahat (W ^ ℓ) ℓ = mpnnEval (linearGcnMPNN Ahat W) ℓ from
    (funext (mpnnEval_linearGcnMPNN_eq_sgcEval Ahat W ℓ)).symm]
  exact abs_avgNoiseSensitivity_linearGcnMPNN_le_of_isSymm Ahat W ℓ hAhat hSymm p q r

end LinearSGCSensitivity

end LinearSGC

end Papers.arxiv_2508_17822

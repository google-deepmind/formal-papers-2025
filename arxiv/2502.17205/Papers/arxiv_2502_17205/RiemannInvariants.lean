module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17205.HyperbolicSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Riemann Invariants and Diagonalization of the Two-Layer Anti-Surfactant System

This module formalizes Section 4.1 (`eq: Rinvariants`–`Rtransformed`, Lemma 4.1)
of Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
perfectly soluble anti-surfactant* (`arXiv:2502.17205`, DOI `10.1137/25m1736992`).

## Main declarations

* `riemannInvK11`–`riemannInvK43`, `riemannInvK`: all twelve $k$-Riemann invariants
  $\Gamma^k_1, \Gamma^k_2, \Gamma^k_3$ ($k = 1, \dots, 4$) (`eq: Rinvariants`) and orthogonality
  $\nabla_{\mathbf{U}} \Gamma^k_j(\mathbf{U}) \cdot \mathbf{r}_k(\mathbf{U}) = 0$ on
  $\mathcal{U}$ (`gradRiemannInvK_dot_rightEigenvector`).
* `riemannInv1`–`riemannInv4`, `riemannInvMap`: selected Riemann invariants
  $\mathbf{W}(\mathbf{U}) = (\xi, u, \tau, \eta)^\top =
  (b/f, fb, q/g, (fb + gq)/(gq)^{1/4})^\top$ (`eq: selectedinvariants`).
* `gradRiemannInv1`–`gradRiemannInv4`, `hasFDerivAt_riemannInv1`–`hasFDerivAt_riemannInv4`,
  `riemannInv_biorthogonal`: exact gradients on $\mathcal{U}$ and biorthogonality /
  left-eigenvector relations (`eq: Rinvariantsconditions`).
* `InRiemannSpace`, `invRiemannInvMap`, `riemannInvMap_mem_inRiemannSpace`,
  `invRiemannInvMap_mem_inStateSpace`, `invRiemannInvMap_riemannInvMap`,
  `riemannInvMap_invRiemannInvMap`, `riemannInvJacobian_det`: global diffeomorphism
  $\mathcal{U} \simeq \mathcal{W}$ with nonvanishing Jacobian determinant.
* `lemma_diagonal_form`, `diagonal_system_smooth`, `rtransformed_iff`: equivalence between
  $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$ and the diagonal system
  $w_{k,t} + \lambda_k(\mathbf{U}(\mathbf{W})) w_{k,x} = 0$ (`diagonal_form`, `Rtransformed`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

/-! ### Full family of twelve $k$-Riemann invariants (`eq: Rinvariants`) -/

/-- First 1-Riemann invariant $\Gamma^1_1(\mathbf{U}) = g$. -/
def riemannInvK11 (U : State) : ℝ := U 2

/-- Second 1-Riemann invariant $\Gamma^1_2(\mathbf{U}) = q$. -/
def riemannInvK12 (U : State) : ℝ := U 3

/-- Third 1-Riemann invariant $\Gamma^1_3(\mathbf{U}) = f b$. -/
def riemannInvK13 (U : State) : ℝ := U 0 * U 1

/-- First 2-Riemann invariant $\Gamma^2_1(\mathbf{U}) = b / f$. -/
def riemannInvK21 (U : State) : ℝ := U 1 / U 0

/-- Second 2-Riemann invariant $\Gamma^2_2(\mathbf{U}) = q / g$. -/
def riemannInvK22 (U : State) : ℝ := U 3 / U 2

/-- Third 2-Riemann invariant $\Gamma^2_3(\mathbf{U}) = (f b + g q) / (g q)^{1/4}$. -/
def riemannInvK23 (U : State) : ℝ :=
  (U 0 * U 1 + U 2 * U 3) / (U 2 * U 3) ^ (1 / 4 : ℝ)

/-- First 3-Riemann invariant $\Gamma^3_1(\mathbf{U}) = f$. -/
def riemannInvK31 (U : State) : ℝ := U 0

/-- Second 3-Riemann invariant $\Gamma^3_2(\mathbf{U}) = b$. -/
def riemannInvK32 (U : State) : ℝ := U 1

/-- Third 3-Riemann invariant $\Gamma^3_3(\mathbf{U}) = g q$. -/
def riemannInvK33 (U : State) : ℝ := U 2 * U 3

/-- First 4-Riemann invariant $\Gamma^4_1(\mathbf{U}) = f$. -/
def riemannInvK41 (U : State) : ℝ := U 0

/-- Second 4-Riemann invariant $\Gamma^4_2(\mathbf{U}) = b$. -/
def riemannInvK42 (U : State) : ℝ := U 1

/-- Third 4-Riemann invariant $\Gamma^4_3(\mathbf{U}) = q / g$. -/
def riemannInvK43 (U : State) : ℝ := U 3 / U 2

/-- Indexed family $\Gamma^k_j(\mathbf{U})$ ($k \in \{0, 1, 2, 3\}$, $j \in \{0, 1, 2\}$)
of all twelve $k$-Riemann invariants (`eq: Rinvariants`). -/
def riemannInvK (k : Fin 4) (j : Fin 3) (U : State) : ℝ :=
  match k, j with
  | 0, 0 => riemannInvK11 U
  | 0, 1 => riemannInvK12 U
  | 0, 2 => riemannInvK13 U
  | 1, 0 => riemannInvK21 U
  | 1, 1 => riemannInvK22 U
  | 1, 2 => riemannInvK23 U
  | 2, 0 => riemannInvK31 U
  | 2, 1 => riemannInvK32 U
  | 2, 2 => riemannInvK33 U
  | 3, 0 => riemannInvK41 U
  | 3, 1 => riemannInvK42 U
  | 3, 2 => riemannInvK43 U

@[simp] lemma riemannInvK11_apply (U : State) : riemannInvK11 U = U 2 := by
  unfold riemannInvK11; rfl
@[simp] lemma riemannInvK12_apply (U : State) : riemannInvK12 U = U 3 := by
  unfold riemannInvK12; rfl
@[simp] lemma riemannInvK13_apply (U : State) : riemannInvK13 U = U 0 * U 1 := by
  unfold riemannInvK13; rfl
@[simp] lemma riemannInvK21_apply (U : State) : riemannInvK21 U = U 1 / U 0 := by
  unfold riemannInvK21; rfl
@[simp] lemma riemannInvK22_apply (U : State) : riemannInvK22 U = U 3 / U 2 := by
  unfold riemannInvK22; rfl
@[simp] lemma riemannInvK23_apply (U : State) :
    riemannInvK23 U = (U 0 * U 1 + U 2 * U 3) / (U 2 * U 3) ^ (1 / 4 : ℝ) := by
  unfold riemannInvK23; rfl
@[simp] lemma riemannInvK31_apply (U : State) : riemannInvK31 U = U 0 := by
  unfold riemannInvK31; rfl
@[simp] lemma riemannInvK32_apply (U : State) : riemannInvK32 U = U 1 := by
  unfold riemannInvK32; rfl
@[simp] lemma riemannInvK33_apply (U : State) : riemannInvK33 U = U 2 * U 3 := by
  unfold riemannInvK33; rfl
@[simp] lemma riemannInvK41_apply (U : State) : riemannInvK41 U = U 0 := by
  unfold riemannInvK41; rfl
@[simp] lemma riemannInvK42_apply (U : State) : riemannInvK42 U = U 1 := by
  unfold riemannInvK42; rfl
@[simp] lemma riemannInvK43_apply (U : State) : riemannInvK43 U = U 3 / U 2 := by
  unfold riemannInvK43; rfl

/-! ### Selected Riemann invariants and gradients (`eq: selectedinvariants`) -/

/-- First selected Riemann invariant $\xi = w_1(\mathbf{U}) = b / f$. -/
def riemannInv1 (U : State) : ℝ := U 1 / U 0

/-- Second selected Riemann invariant $u = w_2(\mathbf{U}) = f b$. -/
def riemannInv2 (U : State) : ℝ := U 0 * U 1

/-- Third selected Riemann invariant $\tau = w_3(\mathbf{U}) = q / g$. -/
def riemannInv3 (U : State) : ℝ := U 3 / U 2

/-- Fourth selected Riemann invariant $\eta = w_4(\mathbf{U}) = (f b + g q) / (g q)^{1/4}$. -/
def riemannInv4 (U : State) : ℝ :=
  (U 0 * U 1 + U 2 * U 3) / (U 2 * U 3) ^ (1 / 4 : ℝ)

@[simp] lemma riemannInv1_apply (U : State) : riemannInv1 U = U 1 / U 0 := by
  unfold riemannInv1; rfl
@[simp] lemma riemannInv2_apply (U : State) : riemannInv2 U = U 0 * U 1 := by
  unfold riemannInv2; rfl
@[simp] lemma riemannInv3_apply (U : State) : riemannInv3 U = U 3 / U 2 := by
  unfold riemannInv3; rfl
@[simp] lemma riemannInv4_apply (U : State) :
    riemannInv4 U = (U 0 * U 1 + U 2 * U 3) / (U 2 * U 3) ^ (1 / 4 : ℝ) := by
  unfold riemannInv4; rfl

/-- Coordinate map $\mathbf{W}(\mathbf{U}) = (w_1, w_2, w_3, w_4)^\top$
(`eq: selectedinvariants`). -/
def riemannInvMap (U : State) : State :=
  mkState (riemannInv1 U) (riemannInv2 U) (riemannInv3 U) (riemannInv4 U)

@[simp] lemma riemannInvMap_zero (U : State) : riemannInvMap U 0 = riemannInv1 U := by
  simp [riemannInvMap]
@[simp] lemma riemannInvMap_one (U : State) : riemannInvMap U 1 = riemannInv2 U := by
  simp [riemannInvMap]
@[simp] lemma riemannInvMap_two (U : State) : riemannInvMap U 2 = riemannInv3 U := by
  simp [riemannInvMap]
@[simp] lemma riemannInvMap_three (U : State) : riemannInvMap U 3 = riemannInv4 U := by
  simp [riemannInvMap]

/-- Gradient $\nabla_{\mathbf{U}} w_1(\mathbf{U}) = (-b/f^2, 1/f, 0, 0)^\top$. -/
def gradRiemannInv1 (U : State) : State :=
  mkState (-(U 1 / U 0 ^ 2)) (1 / U 0) 0 0

/-- Gradient $\nabla_{\mathbf{U}} w_2(\mathbf{U}) = (b, f, 0, 0)^\top$. -/
def gradRiemannInv2 (U : State) : State :=
  mkState (U 1) (U 0) 0 0

/-- Gradient $\nabla_{\mathbf{U}} w_3(\mathbf{U}) = (0, 0, -q/g^2, 1/g)^\top$. -/
def gradRiemannInv3 (U : State) : State :=
  mkState 0 0 (-(U 3 / U 2 ^ 2)) (1 / U 2)

/-- Exact gradient $\nabla_{\mathbf{U}} w_4(\mathbf{U}) =
\left(\frac{b}{(gq)^{1/4}}, \frac{f}{(gq)^{1/4}}, \frac{-q(fb-3gq)}{4(gq)^{5/4}},
\frac{-g(fb-3gq)}{4(gq)^{5/4}}\right)^\top$. -/
def gradRiemannInv4 (U : State) : State :=
  mkState
    (U 1 / (U 2 * U 3) ^ (1 / 4 : ℝ))
    (U 0 / (U 2 * U 3) ^ (1 / 4 : ℝ))
    (-U 3 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * (U 2 * U 3) ^ (5 / 4 : ℝ)))
    (-U 2 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * (U 2 * U 3) ^ (5 / 4 : ℝ)))

@[simp] lemma gradRiemannInv1_apply (U : State) :
    gradRiemannInv1 U = mkState (-(U 1 / U 0 ^ 2)) (1 / U 0) 0 0 := by
  unfold gradRiemannInv1; rfl
@[simp] lemma gradRiemannInv2_apply (U : State) :
    gradRiemannInv2 U = mkState (U 1) (U 0) 0 0 := by
  unfold gradRiemannInv2; rfl
@[simp] lemma gradRiemannInv3_apply (U : State) :
    gradRiemannInv3 U = mkState 0 0 (-(U 3 / U 2 ^ 2)) (1 / U 2) := by
  unfold gradRiemannInv3; rfl
@[simp] lemma gradRiemannInv4_apply (U : State) :
    gradRiemannInv4 U = mkState
      (U 1 / (U 2 * U 3) ^ (1 / 4 : ℝ))
      (U 0 / (U 2 * U 3) ^ (1 / 4 : ℝ))
      (-U 3 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * (U 2 * U 3) ^ (5 / 4 : ℝ)))
      (-U 2 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * (U 2 * U 3) ^ (5 / 4 : ℝ))) := by
  unfold gradRiemannInv4; rfl

private lemma hasFDerivAt_coord (i : Fin 4) (U : State) :
    HasFDerivAt (fun V : State ↦ V i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) U :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt

private lemma rpow_five_four_eq {x : ℝ} (hx : 0 < x) :
    x ^ (5 / 4 : ℝ) = x * x ^ (1 / 4 : ℝ) := by
  have h : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
  rw [h, Real.rpow_add hx, Real.rpow_one]

private lemma rpow_neg_five_four_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(5 / 4 : ℝ)) = (x * x ^ (1 / 4 : ℝ))⁻¹ := by
  rw [Real.rpow_neg hx.le, rpow_five_four_eq hx]

private lemma rpow_neg_one_four_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 4 : ℝ)) = (x ^ (1 / 4 : ℝ))⁻¹ :=
  Real.rpow_neg hx.le (1 / 4 : ℝ)

private lemma riemannInv4_eq_sum {V : State} (hV : 0 < V 2 * V 3) :
    riemannInv4 V =
      (V 0 * V 1) * (V 2 * V 3) ^ (-(1 / 4 : ℝ)) + (V 2 * V 3) ^ (3 / 4 : ℝ) := by
  simp only [riemannInv4_apply]
  have h1 : (V 2 * V 3) ^ (3 / 4 : ℝ) = (V 2 * V 3) * (V 2 * V 3) ^ (-(1 / 4 : ℝ)) := by
    have heq : (3 / 4 : ℝ) = 1 + -(1 / 4 : ℝ) := by norm_num
    rw [heq, Real.rpow_add hV, Real.rpow_one]
  rw [h1, Real.rpow_neg hV.le, div_eq_mul_inv]
  ring

theorem hasFDerivAt_riemannInv1 {U : State} (hU : InStateSpace U) :
    HasFDerivAt riemannInv1 (dotCLM (gradRiemannInv1 U)) U := by
  rw [inStateSpace_iff] at hU
  have hf0 : U 0 ≠ 0 := hU.1.ne'
  have hc0 := hasFDerivAt_coord 0 U
  have hc1 := hasFDerivAt_coord 1 U
  have hinv := (hasDerivAt_inv hf0).comp_hasFDerivAt U hc0
  have hmul := (hc1.mul hinv).congr_of_eventuallyEq (f₁ := riemannInv1)
    (Filter.Eventually.of_forall fun V ↦ by simp only [riemannInv1_apply, Pi.mul_apply,
      Function.comp_apply, div_eq_mul_inv])
  refine hmul.congr_fderiv ?_
  ext v
  simp only [gradRiemannInv1, add_apply, smul_apply, Function.comp_apply,
    ContinuousLinearMap.proj_apply, dotCLM_apply, dotProduct, Fin.sum_univ_four,
    mkState_zero, mkState_one, mkState_two, mkState_three, smul_eq_mul]
  field_simp
  ring

theorem hasFDerivAt_riemannInv2 (U : State) :
    HasFDerivAt riemannInv2 (dotCLM (gradRiemannInv2 U)) U := by
  have hc0 := hasFDerivAt_coord 0 U
  have hc1 := hasFDerivAt_coord 1 U
  refine (hc0.mul hc1).congr_fderiv ?_
  ext v
  simp only [gradRiemannInv2, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    dotCLM_apply, dotProduct, Fin.sum_univ_four, mkState_zero, mkState_one, mkState_two,
    mkState_three, smul_eq_mul]
  ring

theorem hasFDerivAt_riemannInv3 {U : State} (hU : InStateSpace U) :
    HasFDerivAt riemannInv3 (dotCLM (gradRiemannInv3 U)) U := by
  rw [inStateSpace_iff] at hU
  have hg0 : U 2 ≠ 0 := hU.2.2.1.ne'
  have hc2 := hasFDerivAt_coord 2 U
  have hc3 := hasFDerivAt_coord 3 U
  have hinv := (hasDerivAt_inv hg0).comp_hasFDerivAt U hc2
  have hmul := (hc3.mul hinv).congr_of_eventuallyEq (f₁ := riemannInv3)
    (Filter.Eventually.of_forall fun V ↦ by simp only [riemannInv3_apply, Pi.mul_apply,
      Function.comp_apply, div_eq_mul_inv])
  refine hmul.congr_fderiv ?_
  ext v
  simp only [gradRiemannInv3, add_apply, smul_apply, Function.comp_apply,
    ContinuousLinearMap.proj_apply, dotCLM_apply, dotProduct, Fin.sum_univ_four,
    mkState_zero, mkState_one, mkState_two, mkState_three, smul_eq_mul]
  field_simp
  ring

theorem hasFDerivAt_riemannInv4 {U : State} (hU : InStateSpace U) :
    HasFDerivAt riemannInv4 (dotCLM (gradRiemannInv4 U)) U := by
  rw [inStateSpace_iff] at hU
  rcases hU with ⟨_, _, hg, hq, _⟩
  have hv_pos : 0 < U 2 * U 3 := mul_pos hg hq
  have hv_ne : U 2 * U 3 ≠ 0 := hv_pos.ne'
  have hr_pos : 0 < (U 2 * U 3) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hv_pos _
  have hr_ne : (U 2 * U 3) ^ (1 / 4 : ℝ) ≠ 0 := hr_pos.ne'
  have hc0 := hasFDerivAt_coord 0 U
  have hc1 := hasFDerivAt_coord 1 U
  have hc2 := hasFDerivAt_coord 2 U
  have hc3 := hasFDerivAt_coord 3 U
  have huv : HasFDerivAt (fun V : State ↦ V 0 * V 1) _ U := hc0.mul hc1
  have hvv : HasFDerivAt (fun V : State ↦ V 2 * V 3) _ U := hc2.mul hc3
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ)))
      (-(1 / 4 : ℝ) * (U 2 * U 3) ^ (-(1 / 4 : ℝ) - 1)) (U 2 * U 3) :=
    Real.hasDerivAt_rpow_const (Or.inl hv_ne)
  have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (3 / 4 : ℝ))
      ((3 / 4 : ℝ) * (U 2 * U 3) ^ ((3 / 4 : ℝ) - 1)) (U 2 * U 3) :=
    Real.hasDerivAt_rpow_const (Or.inl hv_ne)
  have hcomp1 := hd1.comp_hasFDerivAt U hvv
  have hcomp2 := hd2.comp_hasFDerivAt U hvv
  have hsum := (huv.mul hcomp1).add hcomp2
  have hev : riemannInv4 =ᶠ[nhds U] fun V : State ↦
      (V 0 * V 1) * (V 2 * V 3) ^ (-(1 / 4 : ℝ)) + (V 2 * V 3) ^ (3 / 4 : ℝ) := by
    have hopen : IsOpen {V : State | (0 : ℝ) < V 2 * V 3} :=
      isOpen_lt continuous_const ((continuous_apply 2).mul (continuous_apply 3))
    filter_upwards [hopen.mem_nhds hv_pos] with V hV
    exact riemannInv4_eq_sum hV
  refine (hsum.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext w
  have hexp1 : (-(1 / 4 : ℝ) - 1 : ℝ) = -(5 / 4 : ℝ) := by norm_num
  have hexp2 : ((3 / 4 : ℝ) - 1 : ℝ) = -(1 / 4 : ℝ) := by norm_num
  simp only [add_apply, smul_apply, Function.comp_apply, dotCLM_apply, gradRiemannInv4,
    dotProduct, Fin.sum_univ_four, mkState_zero, mkState_one, mkState_two, mkState_three,
    smul_eq_mul, ContinuousLinearMap.proj_apply]
  rw [hexp1, hexp2, rpow_neg_one_four_eq hv_pos, rpow_neg_five_four_eq hv_pos,
    rpow_five_four_eq hv_pos]
  field_simp
  ring

private lemma state_pos_data {U : State} (hU : InStateSpace U) :
    0 < U 0 ∧ 0 < U 1 ∧ 0 < U 2 ∧ 0 < U 3 ∧ U 0 * U 1 < U 2 * U 3 ∧
      U 0 ≠ 0 ∧ U 1 ≠ 0 ∧ U 2 ≠ 0 ∧ U 3 ≠ 0 ∧ 0 < U 2 * U 3 ∧
      (U 2 * U 3) ^ (1 / 4 : ℝ) ≠ 0 := by
  rw [inStateSpace_iff] at hU
  rcases hU with ⟨hf, hb, hg, hq, hfg⟩
  have hv_pos : 0 < U 2 * U 3 := mul_pos hg hq
  exact ⟨hf, hb, hg, hq, hfg, hf.ne', hb.ne', hg.ne', hq.ne', hv_pos,
    (Real.rpow_pos_of_pos hv_pos _).ne'⟩

/-! ### Orthogonality of all twelve $k$-Riemann invariants and biorthogonality -/

/-- Gradients $\nabla_{\mathbf{U}} \Gamma^k_j(\mathbf{U})$ ($j = 1, 2, 3$) of all twelve
$k$-Riemann invariants (`eq: Rinvariants`). -/
def gradRiemannInvK (k : Fin 4) (j : Fin 3) (U : State) : State :=
  match k, j with
  | 0, 0 => mkState 0 0 1 0
  | 0, 1 => mkState 0 0 0 1
  | 0, 2 => gradRiemannInv2 U
  | 1, 0 => gradRiemannInv1 U
  | 1, 1 => gradRiemannInv3 U
  | 1, 2 => gradRiemannInv4 U
  | 2, 0 => mkState 1 0 0 0
  | 2, 1 => mkState 0 1 0 0
  | 2, 2 => mkState 0 0 (U 3) (U 2)
  | 3, 0 => mkState 1 0 0 0
  | 3, 1 => mkState 0 1 0 0
  | 3, 2 => gradRiemannInv3 U

/-- Every $k$-Riemann invariant $\Gamma^k_j$ from `eq: Rinvariants` satisfies
$\nabla_{\mathbf{U}} \Gamma^k_j(\mathbf{U}) \cdot \mathbf{r}_k(\mathbf{U}) = 0$ on
$\mathcal{U}$. -/
theorem gradRiemannInvK_dot_rightEigenvector {U : State} (hU : InStateSpace U)
    (k : Fin 4) (j : Fin 3) :
    let rk :=
      match k with
      | 0 => rightEigenvector1 U
      | 1 => rightEigenvector2 U
      | 2 => rightEigenvector3 U
      | 3 => rightEigenvector4 U
    dotProduct (gradRiemannInvK k j U) rk = 0 := by
  obtain ⟨_, _, _, _, _, hf0, hb0, hg0, hq0, hv_pos, hr_ne⟩ := state_pos_data hU
  fin_cases k <;> fin_cases j <;>
    simp only [gradRiemannInvK, gradRiemannInv1, gradRiemannInv2, gradRiemannInv3,
      gradRiemannInv4, rightEigenvector1_apply, rightEigenvector2_apply, rightEigenvector3_apply,
      rightEigenvector4_apply, dotProduct, Fin.sum_univ_four, mkState_zero, mkState_one,
      mkState_two, mkState_three]
  all_goals
    try rw [rpow_five_four_eq hv_pos]
    field_simp
    ring

/-- Biorthogonality and nonvanishing diagonal entries (`eq: Rinvariantsconditions`) of the
selected Riemann invariants $(w_1, w_2, w_3, w_4)$ against the right eigenvectors
$(\mathbf{r}_1, \mathbf{r}_2, \mathbf{r}_3, \mathbf{r}_4)$ on $\mathcal{U}$. -/
theorem riemannInv_biorthogonal {U : State} (hU : InStateSpace U) :
    (dotProduct (gradRiemannInv1 U) (rightEigenvector1 U) = 2 / U 0 ∧
      0 < dotProduct (gradRiemannInv1 U) (rightEigenvector1 U) ∧
      dotProduct (gradRiemannInv1 U) (rightEigenvector2 U) = 0 ∧
      dotProduct (gradRiemannInv1 U) (rightEigenvector3 U) = 0 ∧
      dotProduct (gradRiemannInv1 U) (rightEigenvector4 U) = 0) ∧
    (dotProduct (gradRiemannInv2 U) (rightEigenvector1 U) = 0 ∧
      dotProduct (gradRiemannInv2 U) (rightEigenvector2 U) =
        (U 0 * U 1 - 3 * U 2 * U 3) / (2 * U 3) ∧
      dotProduct (gradRiemannInv2 U) (rightEigenvector2 U) < 0 ∧
      dotProduct (gradRiemannInv2 U) (rightEigenvector3 U) = 0 ∧
      dotProduct (gradRiemannInv2 U) (rightEigenvector4 U) = 0) ∧
    (dotProduct (gradRiemannInv3 U) (rightEigenvector1 U) = 0 ∧
      dotProduct (gradRiemannInv3 U) (rightEigenvector2 U) = 0 ∧
      dotProduct (gradRiemannInv3 U) (rightEigenvector3 U) = 2 / U 2 ∧
      0 < dotProduct (gradRiemannInv3 U) (rightEigenvector3 U) ∧
      dotProduct (gradRiemannInv3 U) (rightEigenvector4 U) = 0) ∧
    (dotProduct (gradRiemannInv4 U) (rightEigenvector1 U) = 0 ∧
      dotProduct (gradRiemannInv4 U) (rightEigenvector2 U) = 0 ∧
      dotProduct (gradRiemannInv4 U) (rightEigenvector3 U) = 0 ∧
      dotProduct (gradRiemannInv4 U) (rightEigenvector4 U) =
        (-U 2 * (U 0 * U 1 - 3 * U 2 * U 3)) / (2 * (U 2 * U 3) ^ (5 / 4 : ℝ)) ∧
      0 < dotProduct (gradRiemannInv4 U) (rightEigenvector4 U)) := by
  obtain ⟨hf, hb, hg, hq, hfg, hf0, hb0, hg0, hq0, hv_pos, hr_ne⟩ := state_pos_data hU
  have hfb : 0 < U 0 * U 1 := mul_pos hf hb
  have hr5_pos : 0 < (U 2 * U 3) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hv_pos _
  have hd1 : dotProduct (gradRiemannInv1 U) (rightEigenvector1 U) = 2 / U 0 := by
    simp only [gradRiemannInv1, rightEigenvector1_apply, dotProduct, Fin.sum_univ_four,
      mkState_zero, mkState_one, mkState_two, mkState_three]
    field_simp; ring
  have hd2 : dotProduct (gradRiemannInv2 U) (rightEigenvector2 U) =
      (U 0 * U 1 - 3 * U 2 * U 3) / (2 * U 3) := by
    simp only [gradRiemannInv2, rightEigenvector2_apply, dotProduct, Fin.sum_univ_four,
      mkState_zero, mkState_one, mkState_two, mkState_three]
    field_simp; ring
  have hd3 : dotProduct (gradRiemannInv3 U) (rightEigenvector3 U) = 2 / U 2 := by
    simp only [gradRiemannInv3, rightEigenvector3_apply, dotProduct, Fin.sum_univ_four,
      mkState_zero, mkState_one, mkState_two, mkState_three]
    field_simp; ring
  have hd4 : dotProduct (gradRiemannInv4 U) (rightEigenvector4 U) =
      (-U 2 * (U 0 * U 1 - 3 * U 2 * U 3)) / (2 * (U 2 * U 3) ^ (5 / 4 : ℝ)) := by
    simp only [gradRiemannInv4, rightEigenvector4_apply, dotProduct, Fin.sum_univ_four,
      mkState_zero, mkState_one, mkState_two, mkState_three]
    rw [rpow_five_four_eq hv_pos]
    field_simp; ring
  refine ⟨⟨hd1, by rw [hd1]; positivity, ?_, ?_, ?_⟩,
    ⟨?_, hd2, by rw [hd2]; exact div_neg_of_neg_of_pos (by linarith) (by positivity), ?_, ?_⟩,
    ⟨?_, ?_, hd3, by rw [hd3]; positivity, ?_⟩,
    ⟨?_, ?_, ?_, hd4, ?_⟩⟩
  all_goals
    try {
      simp only [gradRiemannInv1, gradRiemannInv2, gradRiemannInv3, gradRiemannInv4,
        rightEigenvector1_apply, rightEigenvector2_apply, rightEigenvector3_apply,
        rightEigenvector4_apply, dotProduct, Fin.sum_univ_four, mkState_zero, mkState_one,
        mkState_two, mkState_three]
      try rw [rpow_five_four_eq hv_pos]
      field_simp; ring
    }
  rw [hd4]
  have hnum : 0 < -U 2 * (U 0 * U 1 - 3 * U 2 * U 3) := by nlinarith
  exact div_pos hnum (by positivity)

private lemma fluxJacobian_mulVec_or_vecMul (U g : State) (j : Fin 4) :
    Matrix.vecMul g (fluxJacobian U) j =
      g 0 * fluxJacobian U 0 j + g 1 * fluxJacobian U 1 j +
      g 2 * fluxJacobian U 2 j + g 3 * fluxJacobian U 3 j := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private lemma fluxJacobian_entries (U : State) :
    (fluxJacobian U 0 0 = U 0 * U 1 ∧ fluxJacobian U 0 1 = (1 / 2 : ℝ) * (U 0) ^ 2 ∧
      fluxJacobian U 0 2 = 0 ∧ fluxJacobian U 0 3 = 0) ∧
    (fluxJacobian U 1 0 = (1 / 2 : ℝ) * (U 1) ^ 2 ∧ fluxJacobian U 1 1 = U 0 * U 1 ∧
      fluxJacobian U 1 2 = 0 ∧ fluxJacobian U 1 3 = 0) ∧
    (fluxJacobian U 2 0 = U 2 * U 1 ∧ fluxJacobian U 2 1 = U 0 * U 2 ∧
      fluxJacobian U 2 2 = U 0 * U 1 + U 2 * U 3 ∧ fluxJacobian U 2 3 = (1 / 2 : ℝ) * (U 2) ^ 2) ∧
    (fluxJacobian U 3 0 = U 1 * U 3 ∧ fluxJacobian U 3 1 = U 0 * U 3 ∧
      fluxJacobian U 3 2 = (1 / 2 : ℝ) * (U 3) ^ 2 ∧
      fluxJacobian U 3 3 = U 0 * U 1 + U 3 * U 2) := by
  simp [fluxJacobian_apply]

/-- Left-eigenvector identities $\nabla_{\mathbf{U}} w_k(\mathbf{U})^\top \mathbf{DF}(\mathbf{U}) =
\lambda_k(\mathbf{U}) \nabla_{\mathbf{U}} w_k(\mathbf{U})^\top$ on $\mathcal{U}$. -/
theorem gradRiemannInv_vecMul_fluxJacobian {U : State} (hU : InStateSpace U) :
    Matrix.vecMul (gradRiemannInv1 U) (fluxJacobian U) = eigenval1 U • gradRiemannInv1 U ∧
    Matrix.vecMul (gradRiemannInv2 U) (fluxJacobian U) = eigenval2 U • gradRiemannInv2 U ∧
    Matrix.vecMul (gradRiemannInv3 U) (fluxJacobian U) = eigenval3 U • gradRiemannInv3 U ∧
    Matrix.vecMul (gradRiemannInv4 U) (fluxJacobian U) = eigenval4 U • gradRiemannInv4 U := by
  obtain ⟨_, _, _, _, _, hf0, _, hg0, _, hv_pos, hr_ne⟩ := state_pos_data hU
  obtain ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩,
    ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩ := fluxJacobian_entries U
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j
    rw [fluxJacobian_mulVec_or_vecMul]
    fin_cases j
    · change gradRiemannInv1 U 0 * fluxJacobian U 0 0 + gradRiemannInv1 U 1 * fluxJacobian U 1 0 +
          gradRiemannInv1 U 2 * fluxJacobian U 2 0 + gradRiemannInv1 U 3 * fluxJacobian U 3 0 =
        (eigenval1 U • gradRiemannInv1 U) 0
      rw [h00, h10, h20, h30]
      simp only [gradRiemannInv1, eigenval1_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; field_simp; ring
    · change gradRiemannInv1 U 0 * fluxJacobian U 0 1 + gradRiemannInv1 U 1 * fluxJacobian U 1 1 +
          gradRiemannInv1 U 2 * fluxJacobian U 2 1 + gradRiemannInv1 U 3 * fluxJacobian U 3 1 =
        (eigenval1 U • gradRiemannInv1 U) 1
      rw [h01, h11, h21, h31]
      simp only [gradRiemannInv1, eigenval1_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; field_simp; ring
    · change gradRiemannInv1 U 0 * fluxJacobian U 0 2 + gradRiemannInv1 U 1 * fluxJacobian U 1 2 +
          gradRiemannInv1 U 2 * fluxJacobian U 2 2 + gradRiemannInv1 U 3 * fluxJacobian U 3 2 =
        (eigenval1 U • gradRiemannInv1 U) 2
      rw [h02, h12, h22, h32]
      simp only [gradRiemannInv1, eigenval1_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; ring
    · change gradRiemannInv1 U 0 * fluxJacobian U 0 3 + gradRiemannInv1 U 1 * fluxJacobian U 1 3 +
          gradRiemannInv1 U 2 * fluxJacobian U 2 3 + gradRiemannInv1 U 3 * fluxJacobian U 3 3 =
        (eigenval1 U • gradRiemannInv1 U) 3
      rw [h03, h13, h23, h33]
      simp only [gradRiemannInv1, eigenval1_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; ring
  · ext j
    rw [fluxJacobian_mulVec_or_vecMul]
    fin_cases j
    · change gradRiemannInv2 U 0 * fluxJacobian U 0 0 + gradRiemannInv2 U 1 * fluxJacobian U 1 0 +
          gradRiemannInv2 U 2 * fluxJacobian U 2 0 + gradRiemannInv2 U 3 * fluxJacobian U 3 0 =
        (eigenval2 U • gradRiemannInv2 U) 0
      rw [h00, h10, h20, h30]
      simp only [gradRiemannInv2, eigenval2_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; ring
    · change gradRiemannInv2 U 0 * fluxJacobian U 0 1 + gradRiemannInv2 U 1 * fluxJacobian U 1 1 +
          gradRiemannInv2 U 2 * fluxJacobian U 2 1 + gradRiemannInv2 U 3 * fluxJacobian U 3 1 =
        (eigenval2 U • gradRiemannInv2 U) 1
      rw [h01, h11, h21, h31]
      simp only [gradRiemannInv2, eigenval2_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; ring
    · change gradRiemannInv2 U 0 * fluxJacobian U 0 2 + gradRiemannInv2 U 1 * fluxJacobian U 1 2 +
          gradRiemannInv2 U 2 * fluxJacobian U 2 2 + gradRiemannInv2 U 3 * fluxJacobian U 3 2 =
        (eigenval2 U • gradRiemannInv2 U) 2
      rw [h02, h12, h22, h32]
      simp only [gradRiemannInv2, eigenval2_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; ring
    · change gradRiemannInv2 U 0 * fluxJacobian U 0 3 + gradRiemannInv2 U 1 * fluxJacobian U 1 3 +
          gradRiemannInv2 U 2 * fluxJacobian U 2 3 + gradRiemannInv2 U 3 * fluxJacobian U 3 3 =
        (eigenval2 U • gradRiemannInv2 U) 3
      rw [h03, h13, h23, h33]
      simp only [gradRiemannInv2, eigenval2_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; ring
  · ext j
    rw [fluxJacobian_mulVec_or_vecMul]
    fin_cases j
    · change gradRiemannInv3 U 0 * fluxJacobian U 0 0 + gradRiemannInv3 U 1 * fluxJacobian U 1 0 +
          gradRiemannInv3 U 2 * fluxJacobian U 2 0 + gradRiemannInv3 U 3 * fluxJacobian U 3 0 =
        (eigenval3 U • gradRiemannInv3 U) 0
      rw [h00, h10, h20, h30]
      simp only [gradRiemannInv3, eigenval3_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; field_simp; ring
    · change gradRiemannInv3 U 0 * fluxJacobian U 0 1 + gradRiemannInv3 U 1 * fluxJacobian U 1 1 +
          gradRiemannInv3 U 2 * fluxJacobian U 2 1 + gradRiemannInv3 U 3 * fluxJacobian U 3 1 =
        (eigenval3 U • gradRiemannInv3 U) 1
      rw [h01, h11, h21, h31]
      simp only [gradRiemannInv3, eigenval3_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; field_simp; ring
    · change gradRiemannInv3 U 0 * fluxJacobian U 0 2 + gradRiemannInv3 U 1 * fluxJacobian U 1 2 +
          gradRiemannInv3 U 2 * fluxJacobian U 2 2 + gradRiemannInv3 U 3 * fluxJacobian U 3 2 =
        (eigenval3 U • gradRiemannInv3 U) 2
      rw [h02, h12, h22, h32]
      simp only [gradRiemannInv3, eigenval3_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; field_simp; ring
    · change gradRiemannInv3 U 0 * fluxJacobian U 0 3 + gradRiemannInv3 U 1 * fluxJacobian U 1 3 +
          gradRiemannInv3 U 2 * fluxJacobian U 2 3 + gradRiemannInv3 U 3 * fluxJacobian U 3 3 =
        (eigenval3 U • gradRiemannInv3 U) 3
      rw [h03, h13, h23, h33]
      simp only [gradRiemannInv3, eigenval3_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]; field_simp; ring
  · ext j
    rw [fluxJacobian_mulVec_or_vecMul]
    fin_cases j
    · change gradRiemannInv4 U 0 * fluxJacobian U 0 0 + gradRiemannInv4 U 1 * fluxJacobian U 1 0 +
          gradRiemannInv4 U 2 * fluxJacobian U 2 0 + gradRiemannInv4 U 3 * fluxJacobian U 3 0 =
        (eigenval4 U • gradRiemannInv4 U) 0
      rw [h00, h10, h20, h30]
      simp only [gradRiemannInv4, eigenval4_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]
      rw [rpow_five_four_eq hv_pos]; field_simp; ring
    · change gradRiemannInv4 U 0 * fluxJacobian U 0 1 + gradRiemannInv4 U 1 * fluxJacobian U 1 1 +
          gradRiemannInv4 U 2 * fluxJacobian U 2 1 + gradRiemannInv4 U 3 * fluxJacobian U 3 1 =
        (eigenval4 U • gradRiemannInv4 U) 1
      rw [h01, h11, h21, h31]
      simp only [gradRiemannInv4, eigenval4_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]
      rw [rpow_five_four_eq hv_pos]; field_simp; ring
    · change gradRiemannInv4 U 0 * fluxJacobian U 0 2 + gradRiemannInv4 U 1 * fluxJacobian U 1 2 +
          gradRiemannInv4 U 2 * fluxJacobian U 2 2 + gradRiemannInv4 U 3 * fluxJacobian U 3 2 =
        (eigenval4 U • gradRiemannInv4 U) 2
      rw [h02, h12, h22, h32]
      simp only [gradRiemannInv4, eigenval4_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]
      rw [rpow_five_four_eq hv_pos]; field_simp; ring
    · change gradRiemannInv4 U 0 * fluxJacobian U 0 3 + gradRiemannInv4 U 1 * fluxJacobian U 1 3 +
          gradRiemannInv4 U 2 * fluxJacobian U 2 3 + gradRiemannInv4 U 3 * fluxJacobian U 3 3 =
        (eigenval4 U • gradRiemannInv4 U) 3
      rw [h03, h13, h23, h33]
      simp only [gradRiemannInv4, eigenval4_apply, Pi.smul_apply, smul_eq_mul, mkState_zero,
        mkState_one, mkState_two, mkState_three]
      rw [rpow_five_four_eq hv_pos]; field_simp; ring

end Papers.arxiv_2502_17205

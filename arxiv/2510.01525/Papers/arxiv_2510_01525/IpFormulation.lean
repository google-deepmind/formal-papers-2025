module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Kim, James R. Luedtke, "On Integer
   Programming for the Binarized Neural Network Verification Problem", arXiv:2510.01525 (v1),
   https://arxiv.org/abs/2510.01525v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01525.Network
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IP Formulations for Binarized Neural Network Verification

Formalization of the integer programming formulations for the binarized neural network (BNN)
verification problem from `section2.tex` (Sections 2.1–2.2) and
`appendix.tex` (Appendices A.1, A.2, and A.4), in Lean with standard
axioms.

## Main declarations

- **Linearized layer propagation**: `IsInputPropLinear`, `IsHiddenPropLinear`,
  `input_prop_iff_isInputPropLinear`, `hidden_prop_iff_isHiddenPropLinear`,
  `BinarizedNetwork.input_prop_iff_isInputPropLinear`,
  `BinarizedNetwork.hidden_prop_iff_isHiddenPropLinear`.
- **Input perturbation constraints and $\ell_2$ epigraph**: `IsInputIpFeasible`,
  `mem_perturbedInputs_iff_exists_isInputIpFeasible`, `IsL2EpigraphFeasible`,
  `lpNorm_two_le_iff_exists_isL2EpigraphFeasible`.
- **Nonlinear IP and Many-IP formulations**: `IsOrigIpFeasible`,
  `isOrigIpFeasible_iff_evalLayer`, `origIpObj`, `isEpsVerified_iff_forall_isOrigIpFeasible`,
  `IsManyIpFeasible`, `exists_isManyIpFeasible_iff_isOrigIpFeasible`, `manyIpObjSet`, `manyIpObj`,
  `isEpsVerified_iff_forall_isManyIpFeasible`, `isEpsVerified_iff_forall_manyIpObj_nonpos`.
- **Single-IP formulation (repaired)**: `IsSingleIpFeasible`, `singleIpObj`, `origIp_to_singleIp`,
  `singleIp_to_origIp`, `singleIpObjSet`, `singleIpObjSet_eq_verifObjSet`,
  `BinarizedNetwork.singleIpObj`, `BinarizedNetwork.singleIpObj_eq_verifObj`,
  `isEpsVerified_iff_singleIpObj_nonpos`, `isEpsVerified_iff_forall_singleIpObj_nonpos`.
- **Literal index discrepancy witness**: `literalObjNet`, `literalSingleIpObj`,
  `oneIp_literal_W_L_counterexample`.

## Source correspondence

Corresponds to `section2.tex` (Sections 2.1–2.2) and
`appendix.tex` (Appendices A.1, A.2, and A.4) of
`arXiv:2510.01525v1`.

## Formalization Notes

In `arXiv:2510.01525v1`, the objective of the single-IP formulation in `section2.tex` and
`appendix.tex` writes the hidden-layer parameters $W^L, b^L$ in place of the output-layer
parameters $W^{L + 1}, b^{L + 1}$ (and uses $z_i$ in place of $z_t$ in two lines of Appendix A.2).
`IsSingleIpFeasible` and `singleIpObj` formalize the repaired formulation using the true output
layer, and `oneIp_literal_W_L_counterexample` demonstrates the strict discrepancy of the literal
$W^L, b^L$ expression on a concrete 1-hidden-layer BNN.
-/

public section

namespace Papers.arxiv_2510_01525

open Matrix
open scoped ENNReal

/-! ### Linearized layer propagation constraints -/

section LayerPropLinear

/-- Linearized propagation inequalities for an input-layer neuron with `q`-quantized inputs
`x₀` and binary output `x₁`. -/
@[expose]
def IsInputPropLinear {n : ℕ} (q : ℕ) (w : Fin n → SignType) (b : ℤ) (x₀ : Fin n → ℝ)
    (x₁ : ℝ) : Prop :=
  (refThresholdInput q w b - (weightLB w : ℝ) + 1 / (q : ℝ)) * x₁ + (weightLB w : ℝ) ≤
      2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j ∧
    2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j ≤
      ((weightUB w : ℝ) - refThresholdInput q w b + 1 / (q : ℝ)) * x₁ +
        (refThresholdInput q w b - 1 / (q : ℝ))

lemma isInputPropLinear_def {n : ℕ} (q : ℕ) (w : Fin n → SignType) (b : ℤ) (x₀ : Fin n → ℝ)
    (x₁ : ℝ) :
    IsInputPropLinear q w b x₀ x₁ =
      ((refThresholdInput q w b - (weightLB w : ℝ) + 1 / (q : ℝ)) * x₁ + (weightLB w : ℝ) ≤
          2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j ∧
        2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j ≤
          ((weightUB w : ℝ) - refThresholdInput q w b + 1 / (q : ℝ)) * x₁ +
            (refThresholdInput q w b - 1 / (q : ℝ))) :=
  rfl

@[simp, grind =]
lemma isInputPropLinear_iff {n : ℕ} (q : ℕ) (w : Fin n → SignType) (b : ℤ) (x₀ : Fin n → ℝ)
    (x₁ : ℝ) :
    IsInputPropLinear q w b x₀ x₁ ↔
      (refThresholdInput q w b - (weightLB w : ℝ) + 1 / (q : ℝ)) * x₁ + (weightLB w : ℝ) ≤
          2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j ∧
        2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j ≤
          ((weightUB w : ℝ) - refThresholdInput q w b + 1 / (q : ℝ)) * x₁ +
            (refThresholdInput q w b - 1 / (q : ℝ)) :=
  Iff.rfl

/-- Linearized propagation inequalities for a hidden-layer neuron with binary inputs `xPrev`
and binary output `xCur`. -/
@[expose]
def IsHiddenPropLinear {n : ℕ} (w : Fin n → SignType) (b : ℤ) (xPrev : Fin n → ℝ)
    (xCur : ℝ) : Prop :=
  ((refThresholdHidden w b : ℝ) - (weightLB w : ℝ) + 1) * xCur + (weightLB w : ℝ) ≤
      2 * ∑ j, ((w j : ℤ) : ℝ) * xPrev j ∧
    2 * ∑ j, ((w j : ℤ) : ℝ) * xPrev j ≤
      ((weightUB w : ℝ) - (refThresholdHidden w b : ℝ) + 1) * xCur +
        ((refThresholdHidden w b : ℝ) - 1)

lemma isHiddenPropLinear_def {n : ℕ} (w : Fin n → SignType) (b : ℤ) (xPrev : Fin n → ℝ)
    (xCur : ℝ) :
    IsHiddenPropLinear w b xPrev xCur =
      (((refThresholdHidden w b : ℝ) - (weightLB w : ℝ) + 1) * xCur + (weightLB w : ℝ) ≤
          2 * ∑ j, ((w j : ℤ) : ℝ) * xPrev j ∧
        2 * ∑ j, ((w j : ℤ) : ℝ) * xPrev j ≤
          ((weightUB w : ℝ) - (refThresholdHidden w b : ℝ) + 1) * xCur +
            ((refThresholdHidden w b : ℝ) - 1)) :=
  rfl

@[simp, grind =]
lemma isHiddenPropLinear_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ) (xPrev : Fin n → ℝ)
    (xCur : ℝ) :
    IsHiddenPropLinear w b xPrev xCur ↔
      ((refThresholdHidden w b : ℝ) - (weightLB w : ℝ) + 1) * xCur + (weightLB w : ℝ) ≤
          2 * ∑ j, ((w j : ℤ) : ℝ) * xPrev j ∧
        2 * ∑ j, ((w j : ℤ) : ℝ) * xPrev j ≤
          ((weightUB w : ℝ) - (refThresholdHidden w b : ℝ) + 1) * xCur +
            ((refThresholdHidden w b : ℝ) - 1) :=
  Iff.rfl

private lemma isHiddenPropLinear_iff_isInputPropLinear_one {n : ℕ} (w : Fin n → SignType) (b : ℤ)
    (xPrev : Fin n → ℝ) (xCur : ℝ) :
    IsHiddenPropLinear w b xPrev xCur ↔ IsInputPropLinear 1 w b xPrev xCur := by
  simp only [isHiddenPropLinear_iff, isInputPropLinear_iff, refThresholdHidden_coe_real,
    Nat.cast_one, div_one]

private lemma refThresholdInput_add_inv_le_iff {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType)
    (b : ℤ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ quantizedBox n q) :
    refThresholdInput q w b + 1 / (q : ℝ) ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j ↔
      refThresholdInput q w b ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j := by
  obtain ⟨_, hmul⟩ := (mem_quantizedBox_iff).mp hx₀
  choose y hy using hmul
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  let Y : ℤ := ∑ j, (w j : ℤ) * (y j : ℤ)
  have hY : (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j) = ((2 * Y : ℤ) : ℝ) := by
    have hsum :
        (q : ℝ) * ∑ j, ((w j : ℤ) : ℝ) * x₀ j = ∑ j, ((w j : ℤ) : ℝ) * (y j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, hy j]
    calc (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x₀ j)
      _ = 2 * ((q : ℝ) * ∑ j, ((w j : ℤ) : ℝ) * x₀ j) := by ring
      _ = 2 * ∑ j, ((w j : ℤ) : ℝ) * (y j : ℝ) := by rw [hsum]
      _ = ((2 * Y : ℤ) : ℝ) := by simp [Y]
  let m : ℤ := Int.ceil (((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2)
  have hR : (q : ℝ) * refThresholdInput q w b = ((2 * m - 1 : ℤ) : ℝ) :=
    refThresholdInput_mul_q_int hq w b
  have hRp : (q : ℝ) * (refThresholdInput q w b + 1 / (q : ℝ)) = ((2 * m : ℤ) : ℝ) := by
    rw [mul_add, hR, mul_one_div_cancel hqne]
    push_cast
    ring
  rw [← mul_le_mul_iff_right₀ hqpos, hRp]
  nth_rw 2 [← mul_le_mul_iff_right₀ hqpos]
  rw [hR, hY, Int.cast_le, Int.cast_le]
  omega

/-- Neuron-level linearization equivalence for the first hidden layer on `q`-quantized inputs
(`0 < q`). -/
theorem input_prop_iff_isInputPropLinear {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) (b : ℤ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ quantizedBox n q) {x₁ : ℝ} (hx₁ : Optimization.IsBinary x₁) :
    x₁ = binaryStep (∑ j, ((w j : ℤ) : ℝ) * (2 * x₀ j - 1) + (b : ℝ)) ↔
      IsInputPropLinear q w b x₀ x₁ := by
  obtain ⟨hbox, hmul⟩ := (mem_quantizedBox_iff).mp hx₀
  have hxZ : ∀ j, ∃ k : ℤ, (k : ℝ) = (q : ℝ) * x₀ j := fun j ↦
    let ⟨k, hk⟩ := hmul j; ⟨(k : ℤ), by exact_mod_cast hk⟩
  obtain ⟨hLB, hUB⟩ := two_mul_sum_sign_bounds w hbox
  rcases (Optimization.isBinary_iff x₁).mp hx₁ with rfl | rfl
  · rw [eq_comm, binaryStep_eq_zero_iff, ← two_mul_dot_le_refThresholdInput_sub_iff hq w b hxZ,
      isInputPropLinear_iff]
    constructor
    · intro hle
      refine ⟨?_, ?_⟩
      · linarith
      · linarith
    · intro ⟨_, hle⟩
      linarith
  · rw [eq_comm, binaryStep_eq_one_iff, ← two_mul_dot_ge_refThresholdInput_iff hq w b hxZ,
      ← refThresholdInput_add_inv_le_iff hq w b hx₀, isInputPropLinear_iff]
    constructor
    · intro hge
      refine ⟨?_, ?_⟩
      · linarith
      · linarith
    · intro ⟨hge, _⟩
      linarith

/-- Neuron-level linearization equivalence for deeper hidden layers on binary inputs. -/
theorem hidden_prop_iff_isHiddenPropLinear {n : ℕ} (w : Fin n → SignType) (b : ℤ)
    {xPrev : Fin n → ℝ} (hxPrev : ∀ j, Optimization.IsBinary (xPrev j)) {xCur : ℝ}
    (hxCur : Optimization.IsBinary xCur) :
    xCur = binaryStep (∑ j, ((w j : ℤ) : ℝ) * (2 * xPrev j - 1) + (b : ℝ)) ↔
      IsHiddenPropLinear w b xPrev xCur := by
  rw [isHiddenPropLinear_iff_isInputPropLinear_one]
  exact input_prop_iff_isInputPropLinear Nat.one_pos w b
    (binary_mem_quantizedBox Nat.one_pos hxPrev) hxCur

/-- Network-level linearization equivalence for the first hidden layer (`ℓ = 0`) of a BNN. -/
theorem BinarizedNetwork.input_prop_iff_isInputPropLinear {L : ℕ}
    (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    {x₀ : Fin (net.width (0 : Fin (L + 2)).castSucc) → ℝ}
    (hx₀ : x₀ ∈ quantizedBox (net.width 0) q)
    {x₁ : Fin (net.width (0 : Fin (L + 2)).succ) → ℝ}
    (hx₁ : ∀ i, Optimization.IsBinary (x₁ i)) :
    (x₁ = fun i ↦ binaryStep (net.layerAffine 0 x₀ i)) ↔
      ∀ i, IsInputPropLinear q (net.weight 0 i) (net.bias 0 i) x₀ (x₁ i) := by
  constructor
  · intro h i
    have hi := congrFun h i
    rw [BinarizedNetwork.layerAffine_apply] at hi
    exact (Papers.arxiv_2510_01525.input_prop_iff_isInputPropLinear hq (net.weight 0 i)
      (net.bias 0 i) hx₀ (hx₁ i)).mp hi
  · intro h
    funext i
    rw [BinarizedNetwork.layerAffine_apply]
    exact (Papers.arxiv_2510_01525.input_prop_iff_isInputPropLinear hq (net.weight 0 i)
      (net.bias 0 i) hx₀ (hx₁ i)).mpr (h i)

/-- Network-level linearization equivalence for any layer transition `ℓ : Fin (L + 1)` with
binary inputs `xPrev` and binary outputs `xCur`. -/
theorem BinarizedNetwork.hidden_prop_iff_isHiddenPropLinear {L : ℕ}
    (net : BinarizedNetwork L) (ℓ : Fin (L + 1))
    {xPrev : Fin (net.width ℓ.castSucc) → ℝ}
    (hxPrev : ∀ j, Optimization.IsBinary (xPrev j))
    {xCur : Fin (net.width ℓ.succ) → ℝ}
    (hxCur : ∀ i, Optimization.IsBinary (xCur i)) :
    (xCur = fun i ↦ binaryStep (net.layerAffine ℓ xPrev i)) ↔
      ∀ i, IsHiddenPropLinear (net.weight ℓ i) (net.bias ℓ i) xPrev (xCur i) := by
  constructor
  · intro h i
    have hi := congrFun h i
    rw [BinarizedNetwork.layerAffine_apply] at hi
    exact (Papers.arxiv_2510_01525.hidden_prop_iff_isHiddenPropLinear
      (net.weight ℓ i) (net.bias ℓ i) hxPrev (hxCur i)).mp hi
  · intro h
    funext i
    rw [BinarizedNetwork.layerAffine_apply]
    exact (Papers.arxiv_2510_01525.hidden_prop_iff_isHiddenPropLinear
      (net.weight ℓ i) (net.bias ℓ i) hxPrev (hxCur i)).mpr (h i)

end LayerPropLinear

/-! ### Input perturbation constraints and $\ell_2$ epigraph reformulation -/

section InputPerturbation

/-- Linear integer-programming constraints for quantized input perturbations:
`x₀ ≥ 0`, `y ≥ 0`, `y = q * x₀`, `y ≤ q`, and `lpNorm p (x₀ - xbar) ≤ ε`. -/
@[expose]
def IsInputIpFeasible {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (x₀ : Fin (net.width 0) → ℝ)
    (y : Fin (net.width 0) → ℤ) : Prop :=
  (∀ j, 0 ≤ x₀ j) ∧ (∀ j, 0 ≤ y j) ∧ (∀ j, (y j : ℝ) = (q : ℝ) * x₀ j) ∧
    (∀ j, y j ≤ (q : ℤ)) ∧ lpNorm p (x₀ - xbar) ≤ ε

lemma isInputIpFeasible_def {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (x₀ : Fin (net.width 0) → ℝ)
    (y : Fin (net.width 0) → ℤ) :
    IsInputIpFeasible net q p xbar ε x₀ y =
      ((∀ j, 0 ≤ x₀ j) ∧ (∀ j, 0 ≤ y j) ∧ (∀ j, (y j : ℝ) = (q : ℝ) * x₀ j) ∧
        (∀ j, y j ≤ (q : ℤ)) ∧ lpNorm p (x₀ - xbar) ≤ ε) :=
  rfl

@[simp, grind =]
lemma isInputIpFeasible_iff {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (x₀ : Fin (net.width 0) → ℝ)
    (y : Fin (net.width 0) → ℤ) :
    IsInputIpFeasible net q p xbar ε x₀ y ↔
      (∀ j, 0 ≤ x₀ j) ∧ (∀ j, 0 ≤ y j) ∧ (∀ j, (y j : ℝ) = (q : ℝ) * x₀ j) ∧
        (∀ j, y j ≤ (q : ℤ)) ∧ lpNorm p (x₀ - xbar) ≤ ε :=
  by rfl

/-- Equivalence between membership in `net.perturbedInputs` and existence of an integer
quantization vector `y` satisfying `IsInputIpFeasible` when `0 < q`. -/
theorem mem_perturbedInputs_iff_exists_isInputIpFeasible {L : ℕ} (net : BinarizedNetwork L)
    {q : ℕ} (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (x₀ : Fin (net.width 0) → ℝ) :
    x₀ ∈ net.perturbedInputs q p xbar ε ↔
      ∃ y : Fin (net.width 0) → ℤ, IsInputIpFeasible net q p xbar ε x₀ y := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  constructor
  · rintro ⟨hxbox, hnorm⟩
    have hex := (mem_quantizedBox_iff_div hq).mp hxbox
    choose k hk using hex
    refine ⟨fun j ↦ (k j : ℤ), fun j ↦ (hxbox.1 j).1, fun j ↦ Int.natCast_nonneg _,
      fun j ↦ ?_, fun j ↦ Int.ofNat_le.mpr (hk j).1, hnorm⟩
    rw [Int.cast_natCast, (hk j).2, mul_div_cancel₀ _ hqne]
  · rintro ⟨y, hx0, hy0, hyq, hyub, hnorm⟩
    refine ⟨⟨fun j ↦ ⟨hx0 j, ?_⟩, fun j ↦ ?_⟩, hnorm⟩
    · have hmul : (q : ℝ) * x₀ j ≤ (q : ℝ) * 1 := by
        calc (q : ℝ) * x₀ j = (y j : ℝ) := (hyq j).symm
          _ ≤ ((q : ℤ) : ℝ) := Int.cast_le.mpr (hyub j)
          _ = (q : ℝ) * 1 := by simp
      exact (mul_le_mul_iff_right₀ hqpos).mp hmul
    · refine ⟨(y j).toNat, ?_⟩
      have hcast : (((y j).toNat : ℤ) : ℝ) = (y j : ℝ) := by
        rw [Int.toNat_of_nonneg (hy0 j)]
      rw [← Int.cast_natCast, hcast, hyq j]

/-- Epigraph formulation for the $\ell_2$ norm perturbation bound `lpNorm 2 (x₀ - xbar) ≤ ε`
using nonnegative auxiliary variables `u` representing `|x₀ j - xbar j|`. -/
@[expose]
def IsL2EpigraphFeasible {n : ℕ} (x₀ xbar u : Fin n → ℝ) (ε : ℝ) : Prop :=
  (∀ j, 0 ≤ u j) ∧ (∀ j, x₀ j - xbar j ≤ u j) ∧ (∀ j, -(x₀ j - xbar j) ≤ u j) ∧
    ∑ j, u j ^ 2 ≤ ε ^ 2

lemma isL2EpigraphFeasible_def {n : ℕ} (x₀ xbar u : Fin n → ℝ) (ε : ℝ) :
    IsL2EpigraphFeasible x₀ xbar u ε =
      ((∀ j, 0 ≤ u j) ∧ (∀ j, x₀ j - xbar j ≤ u j) ∧ (∀ j, -(x₀ j - xbar j) ≤ u j) ∧
        ∑ j, u j ^ 2 ≤ ε ^ 2) :=
  rfl

@[simp, grind =]
lemma isL2EpigraphFeasible_iff {n : ℕ} (x₀ xbar u : Fin n → ℝ) (ε : ℝ) :
    IsL2EpigraphFeasible x₀ xbar u ε ↔
      (∀ j, 0 ≤ u j) ∧ (∀ j, x₀ j - xbar j ≤ u j) ∧ (∀ j, -(x₀ j - xbar j) ≤ u j) ∧
        ∑ j, u j ^ 2 ≤ ε ^ 2 :=
  Iff.rfl

/-- For `0 ≤ ε`, `lpNorm 2 (x₀ - xbar) ≤ ε` holds if and only if there exists `u` satisfying
`IsL2EpigraphFeasible x₀ xbar u ε`. -/
theorem lpNorm_two_le_iff_exists_isL2EpigraphFeasible {n : ℕ} (x₀ xbar : Fin n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    lpNorm 2 (x₀ - xbar) ≤ ε ↔ ∃ u : Fin n → ℝ, IsL2EpigraphFeasible x₀ xbar u ε := by
  rw [lpNorm_two_eq, Real.sqrt_le_iff]
  simp only [Pi.sub_apply]
  constructor
  · rintro ⟨_, hsum⟩
    refine ⟨fun j ↦ |x₀ j - xbar j|, fun j ↦ abs_nonneg _, fun j ↦ le_abs_self _,
      fun j ↦ neg_le_abs _, ?_⟩
    simpa only [sq_abs] using hsum
  · rintro ⟨u, hu0, hup, hun, hsum⟩
    refine ⟨hε, ?_⟩
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hsum
    have habs : |x₀ j - xbar j| ≤ u j := abs_le.mpr ⟨by linarith [hun j], hup j⟩
    rw [← sq_abs (x₀ j - xbar j)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2

end InputPerturbation

/-! ### Nonlinear IP, Many-IP, and repaired Single-IP formulations -/

section ManyAndSingleIp

/-- Feasibility constraints for the nonlinear integer-programming formulation of the BNN
verification problem. -/
@[expose]
def IsOrigIpFeasible {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (x : (ℓ : Fin (L + 1)) → Fin (net.width ℓ.castSucc) → ℝ) : Prop :=
  x 0 ∈ net.perturbedInputs q p xbar ε ∧
    (∀ ℓ : Fin L, ∀ i, Optimization.IsBinary (x ℓ.succ i)) ∧
    ∀ ℓ : Fin L, x ℓ.succ = fun i ↦ binaryStep (net.layerAffine ℓ.castSucc (x ℓ.castSucc) i)

lemma isOrigIpFeasible_def {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (x : (ℓ : Fin (L + 1)) → Fin (net.width ℓ.castSucc) → ℝ) :
    IsOrigIpFeasible net q p xbar ε x =
      (x 0 ∈ net.perturbedInputs q p xbar ε ∧
        (∀ ℓ : Fin L, ∀ i, Optimization.IsBinary (x ℓ.succ i)) ∧
        ∀ ℓ : Fin L,
          x ℓ.succ = fun i ↦ binaryStep (net.layerAffine ℓ.castSucc (x ℓ.castSucc) i)) :=
  rfl

@[simp, grind =]
lemma isOrigIpFeasible_iff {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (x : (ℓ : Fin (L + 1)) → Fin (net.width ℓ.castSucc) → ℝ) :
    IsOrigIpFeasible net q p xbar ε x ↔
      x 0 ∈ net.perturbedInputs q p xbar ε ∧
        (∀ ℓ : Fin L, ∀ i, Optimization.IsBinary (x ℓ.succ i)) ∧
        ∀ ℓ : Fin L,
          x ℓ.succ = fun i ↦ binaryStep (net.layerAffine ℓ.castSucc (x ℓ.castSucc) i) :=
  by rfl

private lemma isOrigIpFeasible_evalLayer {L : ℕ} (net : BinarizedNetwork L) {q : ℕ}
    {p : ENNReal} {xbar : Fin (net.width 0) → ℝ} {ε : ℝ} {x₀ : Fin (net.width 0) → ℝ}
    (hx₀ : x₀ ∈ net.perturbedInputs q p xbar ε) :
    IsOrigIpFeasible net q p xbar ε (net.evalLayer x₀) := by
  refine ⟨?_, fun ℓ i ↦ net.evalLayer_isBinary_succ x₀ ℓ i, fun ℓ ↦ net.evalLayer_succ x₀ ℓ⟩
  change net.evalLayer x₀ 0 ∈ net.perturbedInputs q p xbar ε
  rwa [net.evalLayer_zero]

/-- Characterization of `IsOrigIpFeasible` via `net.evalLayer`. -/
theorem isOrigIpFeasible_iff_evalLayer {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (x : (ℓ : Fin (L + 1)) → Fin (net.width ℓ.castSucc) → ℝ) :
    IsOrigIpFeasible net q p xbar ε x ↔
      x 0 ∈ net.perturbedInputs q p xbar ε ∧ x = net.evalLayer (x 0) := by
  constructor
  · rintro ⟨hx0, _, hprop⟩
    refine ⟨hx0, funext fun ℓ ↦ ?_⟩
    induction ℓ using Fin.induction with
    | zero => exact (net.evalLayer_zero (x 0)).symm
    | succ ℓ ih =>
      rw [net.evalLayer_succ (x 0) ℓ, hprop ℓ, ih]
  · rintro ⟨hx0, hxe⟩
    rw [hxe]
    exact isOrigIpFeasible_evalLayer net hx0

/-- Objective difference `a_t^{L + 1}(x^L) - a_{tbar}^{L + 1}(x^L)` for the nonlinear IP and
Many-IP formulations. -/
@[expose]
noncomputable def origIpObj {L : ℕ} (net : BinarizedNetwork L)
    (xL : Fin (net.width (Fin.last L).castSucc) → ℝ)
    (t tbar : Fin (net.width (Fin.last (L + 1)))) : ℝ :=
  net.layerAffine (Fin.last L) xL t - net.layerAffine (Fin.last L) xL tbar

lemma origIpObj_def {L : ℕ} (net : BinarizedNetwork L)
    (xL : Fin (net.width (Fin.last L).castSucc) → ℝ)
    (t tbar : Fin (net.width (Fin.last (L + 1)))) :
    origIpObj net xL t tbar =
      net.layerAffine (Fin.last L) xL t - net.layerAffine (Fin.last L) xL tbar :=
  rfl

/-- `xbar` is `ε`-verified for class `tbar` if and only if `origIpObj` is nonpositive on every
feasible point of `IsOrigIpFeasible` and every alternative class `t ≠ tbar`. -/
theorem isEpsVerified_iff_forall_isOrigIpFeasible {L : ℕ} (net : BinarizedNetwork L) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 1)))) (ε : ℝ) :
    net.IsEpsVerified q p xbar tbar ε ↔
      ∀ x, IsOrigIpFeasible net q p xbar ε x →
        ∀ t, t ≠ tbar → origIpObj net (x (Fin.last L)) t tbar ≤ 0 := by
  constructor
  · intro h x hx t ht
    obtain ⟨hx0, hxe⟩ := (isOrigIpFeasible_iff_evalLayer net q p xbar ε x).mp hx
    rw [origIpObj_def, hxe]
    exact sub_nonpos.mpr (h (x 0) hx0 t ht)
  · intro h x₀ hx₀ t ht
    exact sub_nonpos.mp (h (net.evalLayer x₀) (isOrigIpFeasible_evalLayer net hx₀) t ht)

/-- Linear integer-programming feasibility constraints for the Many-IP formulation on a BNN with
at least one hidden layer (`L + 1` hidden layers). -/
@[expose]
def IsManyIpFeasible {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ) : Prop :=
  IsInputIpFeasible net q p xbar ε (x 0) y ∧
    (∀ ℓ : Fin (L + 1), ∀ i, Optimization.IsBinary (x ℓ.succ i)) ∧
    (∀ i, IsInputPropLinear q (net.weight 0 i) (net.bias 0 i) (x 0)
      (x (0 : Fin (L + 1)).succ i)) ∧
    ∀ ℓ : Fin L, ∀ i, IsHiddenPropLinear (net.weight ℓ.succ.castSucc i)
      (net.bias ℓ.succ.castSucc i) (x ℓ.succ.castSucc) (x ℓ.succ.succ i)

lemma isManyIpFeasible_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ) :
    IsManyIpFeasible net q p xbar ε x y =
      (IsInputIpFeasible net q p xbar ε (x 0) y ∧
        (∀ ℓ : Fin (L + 1), ∀ i, Optimization.IsBinary (x ℓ.succ i)) ∧
        (∀ i, IsInputPropLinear q (net.weight 0 i) (net.bias 0 i) (x 0)
          (x (0 : Fin (L + 1)).succ i)) ∧
        ∀ ℓ : Fin L, ∀ i, IsHiddenPropLinear (net.weight ℓ.succ.castSucc i)
          (net.bias ℓ.succ.castSucc i) (x ℓ.succ.castSucc) (x ℓ.succ.succ i)) :=
  rfl

@[simp, grind =]
lemma isManyIpFeasible_iff {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ) :
    IsManyIpFeasible net q p xbar ε x y ↔
      IsInputIpFeasible net q p xbar ε (x 0) y ∧
        (∀ ℓ : Fin (L + 1), ∀ i, Optimization.IsBinary (x ℓ.succ i)) ∧
        (∀ i, IsInputPropLinear q (net.weight 0 i) (net.bias 0 i) (x 0)
          (x (0 : Fin (L + 1)).succ i)) ∧
        ∀ ℓ : Fin L, ∀ i, IsHiddenPropLinear (net.weight ℓ.succ.castSucc i)
          (net.bias ℓ.succ.castSucc i) (x ℓ.succ.castSucc) (x ℓ.succ.succ i) :=
  by rfl

/-- Equivalence between existence of an integer quantization vector `y` making `(x, y)` feasible
for Many-IP and feasibility of `x` in the nonlinear IP formulation when `0 < q`. -/
theorem exists_isManyIpFeasible_iff_isOrigIpFeasible {L : ℕ} (net : BinarizedNetwork (L + 1))
    {q : ℕ} (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ) :
    (∃ y : Fin (net.width 0) → ℤ, IsManyIpFeasible net q p xbar ε x y) ↔
      IsOrigIpFeasible net q p xbar ε x := by
  have hy_iff := mem_perturbedInputs_iff_exists_isInputIpFeasible net hq p xbar ε (x 0)
  constructor
  · rintro ⟨y, hy, hxbin, hlin0, hlinHid⟩
    have hx0 : x 0 ∈ net.perturbedInputs q p xbar ε := hy_iff.mpr ⟨y, hy⟩
    refine ⟨hx0, hxbin, fun ℓ ↦ ?_⟩
    cases ℓ using Fin.cases with
    | zero => exact (net.input_prop_iff_isInputPropLinear hq hx0.1 (hxbin 0)).mpr hlin0
    | succ ℓ' =>
      exact (net.hidden_prop_iff_isHiddenPropLinear ℓ'.succ.castSucc
        (hxbin ℓ'.castSucc) (hxbin ℓ'.succ)).mpr (hlinHid ℓ')
  · rintro ⟨hx0, hxbin, hprop⟩
    obtain ⟨y, hy⟩ := hy_iff.mp hx0
    refine ⟨y, hy, hxbin, ?_, fun ℓ' ↦ ?_⟩
    · exact (net.input_prop_iff_isInputPropLinear hq hx0.1 (hxbin 0)).mp (hprop 0)
    · exact (net.hidden_prop_iff_isHiddenPropLinear ℓ'.succ.castSucc
        (hxbin ℓ'.castSucc) (hxbin ℓ'.succ)).mp (hprop ℓ'.succ)

/-- Feasible objective-value set for the Many-IP subproblem at alternative class `t`. -/
@[expose]
noncomputable def manyIpObjSet {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (t tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ x y, IsManyIpFeasible net q p xbar ε x y ∧
    r = origIpObj net (x (Fin.last (L + 1))) t tbar}

lemma manyIpObjSet_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (t tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) :
    manyIpObjSet net q p xbar t tbar ε =
      {r : ℝ | ∃ x y, IsManyIpFeasible net q p xbar ε x y ∧
        r = origIpObj net (x (Fin.last (L + 1))) t tbar} :=
  rfl

@[simp, grind =]
lemma mem_manyIpObjSet_iff {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (t tbar : Fin (net.width (Fin.last (L + 2))))
    (ε r : ℝ) :
    r ∈ manyIpObjSet net q p xbar t tbar ε ↔
      ∃ x y, IsManyIpFeasible net q p xbar ε x y ∧
        r = origIpObj net (x (Fin.last (L + 1))) t tbar :=
  by rfl

/-- Optimal objective value `z_ε^*(xbar, t)` of the Many-IP subproblem for alternative class `t`. -/
@[expose]
noncomputable def manyIpObj {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (t tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) : ℝ :=
  sSup (manyIpObjSet net q p xbar t tbar ε)

lemma manyIpObj_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (t tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) :
    manyIpObj net q p xbar t tbar ε = sSup (manyIpObjSet net q p xbar t tbar ε) :=
  rfl

/-- For `0 < q`, `xbar` is `ε`-verified if and only if `origIpObj` is nonpositive on every
feasible point `(x, y)` of Many-IP and every alternative class `t ≠ tbar`. -/
theorem isEpsVerified_iff_forall_isManyIpFeasible {L : ℕ} (net : BinarizedNetwork (L + 1))
    {q : ℕ} (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ) :
    net.IsEpsVerified q p xbar tbar ε ↔
      ∀ x y, IsManyIpFeasible net q p xbar ε x y →
        ∀ t, t ≠ tbar → origIpObj net (x (Fin.last (L + 1))) t tbar ≤ 0 := by
  rw [isEpsVerified_iff_forall_isOrigIpFeasible]
  constructor
  · intro h x y hxy t ht
    exact h x ((exists_isManyIpFeasible_iff_isOrigIpFeasible net hq p xbar ε x).mp ⟨y, hxy⟩) t ht
  · intro h x hx t ht
    obtain ⟨y, hxy⟩ := (exists_isManyIpFeasible_iff_isOrigIpFeasible net hq p xbar ε x).mpr hx
    exact h x y hxy t ht

/-- When `0 < q`, `manyIpObjSet` is finite. -/
theorem manyIpObjSet_finite {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (t tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ) :
    (manyIpObjSet net q p xbar t tbar ε).Finite := by
  have hsub :
      manyIpObjSet net q p xbar t tbar ε ⊆
        (fun x₀ ↦ net.eval x₀ t - net.eval x₀ tbar) '' net.perturbedInputs q p xbar ε := by
    rintro r ⟨x, y, hxy, rfl⟩
    have horig := (exists_isManyIpFeasible_iff_isOrigIpFeasible net hq p xbar ε x).mp ⟨y, hxy⟩
    obtain ⟨hx0, hxe⟩ := (isOrigIpFeasible_iff_evalLayer net q p xbar ε x).mp horig
    refine ⟨x 0, hx0, ?_⟩
    rw [origIpObj_def, hxe]
    rfl
  exact ((net.perturbedInputs_finite hq p xbar ε).image _).subset hsub

/-- When `0 < q`, `xbar ∈ quantizedBox`, and `0 ≤ ε`, `manyIpObjSet` is nonempty. -/
theorem manyIpObjSet_nonempty {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (p : ENNReal) {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    (t tbar : Fin (net.width (Fin.last (L + 2)))) {ε : ℝ} (hε : 0 ≤ ε) :
    (manyIpObjSet net q p xbar t tbar ε).Nonempty := by
  have horig : IsOrigIpFeasible net q p xbar ε (net.evalLayer xbar) :=
    isOrigIpFeasible_evalLayer net (net.mem_perturbedInputs_self p hxbar hε)
  obtain ⟨y, hy⟩ :=
    (exists_isManyIpFeasible_iff_isOrigIpFeasible net hq p xbar ε (net.evalLayer xbar)).mpr horig
  exact ⟨_, _, y, hy, rfl⟩

/-- When `0 < q`, `xbar ∈ quantizedBox`, and `0 ≤ ε`, `xbar` is `ε`-verified if and only if
`manyIpObj net q p xbar t tbar ε ≤ 0` for every alternative class `t ≠ tbar`. -/
theorem isEpsVerified_iff_forall_manyIpObj_nonpos {L : ℕ} (net : BinarizedNetwork (L + 1))
    {q : ℕ} (hq : 0 < q) (p : ENNReal) {xbar : Fin (net.width 0) → ℝ}
    (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    (tbar : Fin (net.width (Fin.last (L + 2)))) {ε : ℝ} (hε : 0 ≤ ε) :
    net.IsEpsVerified q p xbar tbar ε ↔
      ∀ t, t ≠ tbar → manyIpObj net q p xbar t tbar ε ≤ 0 := by
  rw [isEpsVerified_iff_forall_isManyIpFeasible net hq]
  constructor
  · intro h t ht
    rw [manyIpObj_def, csSup_le_iff (manyIpObjSet_finite net hq p xbar t tbar ε).bddAbove
      (manyIpObjSet_nonempty net hq p hxbar t tbar hε)]
    rintro r ⟨x, y, hxy, rfl⟩
    exact h x y hxy t ht
  · intro h x y hxy t ht
    have hle := h t ht
    rw [manyIpObj_def, csSup_le_iff (manyIpObjSet_finite net hq p xbar t tbar ε).bddAbove
      (manyIpObjSet_nonempty net hq p hxbar t tbar hε)] at hle
    exact hle _ ⟨x, y, hxy, rfl⟩

/-- Feasibility constraints for the single-IP formulation incorporating the alternative class
selection variable `z` and linearization product variables `v`. -/
@[expose]
def IsSingleIpFeasible {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ)
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ)
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) : Prop :=
  IsManyIpFeasible net q p xbar ε x y ∧
    (∑ t, z t = 1) ∧
    (∀ i, ∑ t, v t i = x (Fin.last (L + 1)) i) ∧
    (∀ t i, v t i ≤ z t) ∧
    (∀ t, Optimization.IsBinary (z t)) ∧
    (∀ t i, Optimization.IsBinary (v t i))

lemma isSingleIpFeasible_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ)
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ)
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) :
    IsSingleIpFeasible net q p xbar tbar ε x y z v =
      (IsManyIpFeasible net q p xbar ε x y ∧
        (∑ t, z t = 1) ∧
        (∀ i, ∑ t, v t i = x (Fin.last (L + 1)) i) ∧
        (∀ t i, v t i ≤ z t) ∧
        (∀ t, Optimization.IsBinary (z t)) ∧
        (∀ t i, Optimization.IsBinary (v t i))) :=
  rfl

@[simp, grind =]
lemma isSingleIpFeasible_iff {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ)
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ)
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) :
    IsSingleIpFeasible net q p xbar tbar ε x y z v ↔
      IsManyIpFeasible net q p xbar ε x y ∧
        (∑ t, z t = 1) ∧
        (∀ i, ∑ t, v t i = x (Fin.last (L + 1)) i) ∧
        (∀ t i, v t i ≤ z t) ∧
        (∀ t, Optimization.IsBinary (z t)) ∧
        (∀ t i, Optimization.IsBinary (v t i)) :=
  by rfl

/-- Repaired linear objective for the single-IP formulation, using the true output-layer
parameters `net.weight (Fin.last (L + 1))` and `net.bias (Fin.last (L + 1))`. -/
@[expose]
noncomputable def singleIpObj {L : ℕ} (net : BinarizedNetwork (L + 1))
    (tbar : Fin (net.width (Fin.last (L + 2))))
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) : ℝ :=
  (∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
    ∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
      2 * (((net.weight (Fin.last (L + 1)) t.1 i : ℤ) : ℝ) -
        ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ)) * v t i) +
  ∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
    (-(∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
        (((net.weight (Fin.last (L + 1)) t.1 i : ℤ) : ℝ) -
          ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ))) +
      ((net.bias (Fin.last (L + 1)) t.1 : ℝ) -
        (net.bias (Fin.last (L + 1)) tbar : ℝ))) * z t

lemma singleIpObj_def {L : ℕ} (net : BinarizedNetwork (L + 1))
    (tbar : Fin (net.width (Fin.last (L + 2))))
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) :
    singleIpObj net tbar z v =
      (∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
        ∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
          2 * (((net.weight (Fin.last (L + 1)) t.1 i : ℤ) : ℝ) -
            ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ)) * v t i) +
      ∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
        (-(∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
            (((net.weight (Fin.last (L + 1)) t.1 i : ℤ) : ℝ) -
              ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ))) +
          ((net.bias (Fin.last (L + 1)) t.1 : ℝ) -
            (net.bias (Fin.last (L + 1)) tbar : ℝ))) * z t :=
  rfl

private lemma singleIpObj_eq_origIpObj_of_one_hot {L : ℕ} (net : BinarizedNetwork (L + 1))
    (tbar : Fin (net.width (Fin.last (L + 2))))
    (xL : Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ)
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ)
    (tStar : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar})
    (hz1 : z tStar = 1) (hz0 : ∀ t, t ≠ tStar → z t = 0) (hv : ∀ t i, v t i = z t * xL i) :
    singleIpObj net tbar z v = origIpObj net xL tStar.1 tbar := by
  have hsum1 :
      (∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
        ∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
          2 * (((net.weight (Fin.last (L + 1)) t.1 i : ℤ) : ℝ) -
            ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ)) * v t i) =
      ∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
        2 * (((net.weight (Fin.last (L + 1)) tStar.1 i : ℤ) : ℝ) -
          ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ)) * xL i := by
    rw [Finset.sum_eq_single tStar]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hv tStar i, hz1, one_mul]
    · intro t _ ht
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hv t i, hz0 t ht, zero_mul, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ tStar))
  have hsum2 :
      (∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
        (-(∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
            (((net.weight (Fin.last (L + 1)) t.1 i : ℤ) : ℝ) -
              ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ))) +
          ((net.bias (Fin.last (L + 1)) t.1 : ℝ) -
            (net.bias (Fin.last (L + 1)) tbar : ℝ))) * z t) =
      -(∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
          (((net.weight (Fin.last (L + 1)) tStar.1 i : ℤ) : ℝ) -
            ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ))) +
        ((net.bias (Fin.last (L + 1)) tStar.1 : ℝ) -
          (net.bias (Fin.last (L + 1)) tbar : ℝ)) := by
    rw [Finset.sum_eq_single tStar]
    · rw [hz1, mul_one]
    · intro t _ ht
      rw [hz0 t ht, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ tStar))
  rw [singleIpObj_def, hsum1, hsum2, origIpObj_def,
    BinarizedNetwork.layerAffine_apply, BinarizedNetwork.layerAffine_apply]
  have hcomb :
      (∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
        2 * (((net.weight (Fin.last (L + 1)) tStar.1 i : ℤ) : ℝ) -
          ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ)) * xL i) -
        ∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
          (((net.weight (Fin.last (L + 1)) tStar.1 i : ℤ) : ℝ) -
            ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ)) =
      (∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
          ((net.weight (Fin.last (L + 1)) tStar.1 i : ℤ) : ℝ) * (2 * xL i - 1)) -
        ∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
          ((net.weight (Fin.last (L + 1)) tbar i : ℤ) : ℝ) * (2 * xL i - 1) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- Forward translation from a feasible nonlinear-IP solution `(x, t)` with `t ≠ tbar` to a
feasible Single-IP solution `(x, y, z, v)` having identical objective value when `0 < q`. -/
theorem origIp_to_singleIp {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ)
    {x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ}
    (hx : IsOrigIpFeasible net q p xbar ε x)
    {tStar : Fin (net.width (Fin.last (L + 2)))} (htStar : tStar ≠ tbar) :
    ∃ y z v, IsSingleIpFeasible net q p xbar tbar ε x y z v ∧
      singleIpObj net tbar z v = origIpObj net (x (Fin.last (L + 1))) tStar tbar := by
  obtain ⟨y, hy⟩ := (exists_isManyIpFeasible_iff_isOrigIpFeasible net hq p xbar ε x).mpr hx
  let tSub : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} := ⟨tStar, htStar⟩
  let z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ :=
    fun t ↦ if t = tSub then 1 else 0
  let v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ :=
    fun t i ↦ z t * x (Fin.last (L + 1)) i
  have hz1 : z tSub = 1 := by simp [z]
  have hz0 : ∀ t, t ≠ tSub → z t = 0 := fun t ht ↦ by simp [z, ht]
  have hxLbin : ∀ i, Optimization.IsBinary (x (Fin.last (L + 1)) i) := fun i ↦
    hx.2.1 (Fin.last L) i
  refine ⟨y, z, v, ⟨hy, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.sum_eq_single tSub]
    · exact hz1
    · intro t _ ht; exact hz0 t ht
    · intro hmem; exact False.elim (hmem (Finset.mem_univ tSub))
  · intro i
    rw [Finset.sum_eq_single tSub]
    · change z tSub * x (Fin.last (L + 1)) i = x (Fin.last (L + 1)) i
      rw [hz1, one_mul]
    · intro t _ ht
      change z t * x (Fin.last (L + 1)) i = 0
      rw [hz0 t ht, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ tSub))
  · intro t i
    change z t * x (Fin.last (L + 1)) i ≤ z t
    by_cases ht : t = tSub
    · rw [ht, hz1, one_mul]
      exact (hxLbin i).le_one
    · rw [hz0 t ht, zero_mul]
  · intro t
    exact Optimization.isBinary_ite (t = tSub)
  · intro t i
    exact (Optimization.isBinary_ite (t = tSub)).mul (hxLbin i)
  · exact singleIpObj_eq_origIpObj_of_one_hot net tbar (x (Fin.last (L + 1))) z v tSub
      hz1 hz0 (fun _ _ ↦ rfl)

/-- Backward translation from a feasible Single-IP solution `(x, y, z, v)` to a feasible
nonlinear-IP solution `x` and an alternative class `t ≠ tbar` having identical objective value
when `0 < q`. -/
theorem singleIp_to_origIp {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ)
    {x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ}
    {y : Fin (net.width 0) → ℤ}
    {z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ}
    {v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ}
    (hfeas : IsSingleIpFeasible net q p xbar tbar ε x y z v) :
    IsOrigIpFeasible net q p xbar ε x ∧
      ∃ t : Fin (net.width (Fin.last (L + 2))), t ≠ tbar ∧
        singleIpObj net tbar z v = origIpObj net (x (Fin.last (L + 1))) t tbar := by
  obtain ⟨hmany, hzsum, hvsum, hvle, hzbin, hvbin⟩ := hfeas
  have horig := (exists_isManyIpFeasible_iff_isOrigIpFeasible net hq p xbar ε x).mp ⟨y, hmany⟩
  have hex : ∃ tStar, z tStar ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ t, z t = 0 := Finset.sum_eq_zero fun t _ ↦ hnone t
    linarith
  obtain ⟨tStar, htStarNe⟩ := hex
  have hz1 : z tStar = 1 := (hzbin tStar).eq_one_of_ne_zero htStarNe
  have hz0 : ∀ t, t ≠ tStar → z t = 0 := by
    intro t ht
    refine (hzbin t).eq_zero_of_ne_one fun htz ↦ ?_
    have hle : z tStar + z t ≤ ∑ s, z s := by
      have hsub : ({tStar, t} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun s _ _ ↦ (hzbin s).nonneg
      rwa [Finset.sum_pair ht.symm] at hsum_pair
    linarith
  have hv0 : ∀ t, t ≠ tStar → ∀ i, v t i = 0 := by
    intro t ht i
    have hnonneg : 0 ≤ v t i := (hvbin t i).nonneg
    have hle : v t i ≤ 0 := (hvle t i).trans (le_of_eq (hz0 t ht))
    linarith
  have hv1 : ∀ i, v tStar i = x (Fin.last (L + 1)) i := by
    intro i
    rw [← hvsum i, Finset.sum_eq_single tStar]
    · intro t _ ht; exact hv0 t ht i
    · intro hmem; exact False.elim (hmem (Finset.mem_univ tStar))
  have hv : ∀ t i, v t i = z t * x (Fin.last (L + 1)) i := by
    intro t i
    by_cases ht : t = tStar
    · rw [ht, hz1, one_mul, hv1 i]
    · rw [hz0 t ht, zero_mul, hv0 t ht i]
  refine ⟨horig, tStar.1, tStar.2, ?_⟩
  exact singleIpObj_eq_origIpObj_of_one_hot net tbar (x (Fin.last (L + 1))) z v tStar hz1 hz0 hv

/-- Feasible objective-value set for the repaired Single-IP formulation. -/
@[expose]
noncomputable def singleIpObjSet {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ x y z v, IsSingleIpFeasible net q p xbar tbar ε x y z v ∧
    r = singleIpObj net tbar z v}

lemma singleIpObjSet_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) :
    singleIpObjSet net q p xbar tbar ε =
      {r : ℝ | ∃ x y z v, IsSingleIpFeasible net q p xbar tbar ε x y z v ∧
        r = singleIpObj net tbar z v} :=
  rfl

@[simp, grind =]
lemma mem_singleIpObjSet_iff {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2))))
    (ε r : ℝ) :
    r ∈ singleIpObjSet net q p xbar tbar ε ↔
      ∃ x y z v, IsSingleIpFeasible net q p xbar tbar ε x y z v ∧
        r = singleIpObj net tbar z v :=
  by rfl

/-- For `0 < q`, the Single-IP feasible objective set coincides with `net.verifObjSet`. -/
theorem singleIpObjSet_eq_verifObjSet {L : ℕ} (net : BinarizedNetwork (L + 1))
    {q : ℕ} (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ) :
    singleIpObjSet net q p xbar tbar ε = net.verifObjSet q p xbar tbar ε := by
  ext r
  constructor
  · rintro ⟨x, y, z, v, hfeas, rfl⟩
    obtain ⟨horig, t, ht, hobj⟩ := singleIp_to_origIp net hq p xbar tbar ε hfeas
    obtain ⟨hx0, hxe⟩ := (isOrigIpFeasible_iff_evalLayer net q p xbar ε x).mp horig
    refine ⟨x 0, hx0, t, ht, ?_⟩
    rw [hobj, origIpObj_def, hxe]
    rfl
  · rintro ⟨x₀, hx₀, t, ht, rfl⟩
    have horig : IsOrigIpFeasible net q p xbar ε (net.evalLayer x₀) :=
      isOrigIpFeasible_evalLayer net hx₀
    obtain ⟨y, z, v, hfeas, hobj⟩ := origIp_to_singleIp net hq p xbar tbar ε horig ht
    exact ⟨net.evalLayer x₀, y, z, v, hfeas, hobj.symm⟩

/-- Optimal objective value `sSup (singleIpObjSet ...)` of the repaired Single-IP formulation. -/
@[expose]
noncomputable def BinarizedNetwork.singleIpObj {L : ℕ} (net : BinarizedNetwork (L + 1))
    (q : ℕ) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ) : ℝ :=
  sSup (singleIpObjSet net q p xbar tbar ε)

lemma BinarizedNetwork.singleIpObj_def {L : ℕ} (net : BinarizedNetwork (L + 1))
    (q : ℕ) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ) :
    net.singleIpObj q p xbar tbar ε = sSup (singleIpObjSet net q p xbar tbar ε) :=
  rfl

/-- For `0 < q`, the Single-IP optimal objective equals `net.verifObj`. -/
theorem BinarizedNetwork.singleIpObj_eq_verifObj {L : ℕ} (net : BinarizedNetwork (L + 1))
    {q : ℕ} (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ) :
    net.singleIpObj q p xbar tbar ε = net.verifObj q p xbar tbar ε := by
  rw [BinarizedNetwork.singleIpObj_def, BinarizedNetwork.verifObj_def,
    singleIpObjSet_eq_verifObjSet net hq p xbar tbar ε]

/-- Under `0 < q`, quantized `xbar`, at least two output classes, and `0 ≤ ε`, `xbar` is
`ε`-verified if and only if the Single-IP optimal objective is nonpositive. -/
theorem isEpsVerified_iff_singleIpObj_nonpos {L : ℕ} (net : BinarizedNetwork (L + 1))
    {q : ℕ} (hq : 0 < q) (p : ENNReal) {xbar : Fin (net.width 0) → ℝ}
    (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {tbar : Fin (net.width (Fin.last (L + 2)))} (ht : ∃ t, t ≠ tbar) {ε : ℝ} (hε : 0 ≤ ε) :
    net.IsEpsVerified q p xbar tbar ε ↔ net.singleIpObj q p xbar tbar ε ≤ 0 := by
  rw [net.singleIpObj_eq_verifObj hq p xbar tbar ε]
  exact net.isEpsVerified_iff_verifObj_nonpos hq p hxbar ht hε

/-- Unconditional universal equivalence for `0 < q`: `xbar` is `ε`-verified if and only if
`singleIpObj` is nonpositive on every feasible point of `IsSingleIpFeasible`. -/
theorem isEpsVerified_iff_forall_singleIpObj_nonpos {L : ℕ} (net : BinarizedNetwork (L + 1))
    {q : ℕ} (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ) :
    net.IsEpsVerified q p xbar tbar ε ↔
      ∀ x y z v, IsSingleIpFeasible net q p xbar tbar ε x y z v →
        singleIpObj net tbar z v ≤ 0 := by
  have heq := singleIpObjSet_eq_verifObjSet net hq p xbar tbar ε
  constructor
  · intro h x y z v hfeas
    have hmem : singleIpObj net tbar z v ∈ net.verifObjSet q p xbar tbar ε := by
      rw [← heq]
      exact ⟨x, y, z, v, hfeas, rfl⟩
    obtain ⟨x₀, hx₀, t, ht, hval⟩ := hmem
    rw [hval]
    exact sub_nonpos.mpr (h x₀ hx₀ t ht)
  · intro h x₀ hx₀ t ht
    have hmem : net.eval x₀ t - net.eval x₀ tbar ∈ singleIpObjSet net q p xbar tbar ε := by
      rw [heq]
      exact ⟨x₀, hx₀, t, ht, rfl⟩
    obtain ⟨x, y, z, v, hfeas, hval⟩ := hmem
    exact sub_nonpos.mp (hval ▸ h x y z v hfeas)

end ManyAndSingleIp

/-! ### Literal index discrepancy witness -/

section LiteralDiscrepancy

/-- Literal objective expression using the last hidden layer weights and biases `(W^L, b^L)`
instead of the output layer `(W^{L + 1}, b^{L + 1})`, under equal layer widths so the indexing
typechecks. -/
@[expose]
noncomputable def literalSingleIpObj {L : ℕ} (net : BinarizedNetwork (L + 1))
    (hrow : net.width (Fin.last (L + 2)) = net.width (Fin.last L).castSucc.succ)
    (hcol : net.width (Fin.last (L + 1)).castSucc = net.width (Fin.last L).castSucc.castSucc)
    (tbar : Fin (net.width (Fin.last (L + 2))))
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) : ℝ :=
  (∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
    ∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
      2 * (((net.weight (Fin.last L).castSucc
          (Fin.cast hrow t.1) (Fin.cast hcol i) : ℤ) : ℝ) -
        ((net.weight (Fin.last L).castSucc
          (Fin.cast hrow tbar) (Fin.cast hcol i) : ℤ) : ℝ)) * v t i) +
  ∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
    (-(∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
        (((net.weight (Fin.last L).castSucc
            (Fin.cast hrow t.1) (Fin.cast hcol i) : ℤ) : ℝ) -
          ((net.weight (Fin.last L).castSucc
            (Fin.cast hrow tbar) (Fin.cast hcol i) : ℤ) : ℝ))) +
      ((net.bias (Fin.last L).castSucc (Fin.cast hrow t.1) : ℝ) -
        (net.bias (Fin.last L).castSucc (Fin.cast hrow tbar) : ℝ))) * z t

lemma literalSingleIpObj_def {L : ℕ} (net : BinarizedNetwork (L + 1))
    (hrow : net.width (Fin.last (L + 2)) = net.width (Fin.last L).castSucc.succ)
    (hcol : net.width (Fin.last (L + 1)).castSucc = net.width (Fin.last L).castSucc.castSucc)
    (tbar : Fin (net.width (Fin.last (L + 2))))
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) :
    literalSingleIpObj net hrow hcol tbar z v =
      (∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
        ∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
          2 * (((net.weight (Fin.last L).castSucc
              (Fin.cast hrow t.1) (Fin.cast hcol i) : ℤ) : ℝ) -
            ((net.weight (Fin.last L).castSucc
              (Fin.cast hrow tbar) (Fin.cast hcol i) : ℤ) : ℝ)) * v t i) +
      ∑ t : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar},
        (-(∑ i : Fin (net.width (Fin.last (L + 1)).castSucc),
            (((net.weight (Fin.last L).castSucc
                (Fin.cast hrow t.1) (Fin.cast hcol i) : ℤ) : ℝ) -
              ((net.weight (Fin.last L).castSucc
                (Fin.cast hrow tbar) (Fin.cast hcol i) : ℤ) : ℝ))) +
          ((net.bias (Fin.last L).castSucc (Fin.cast hrow t.1) : ℝ) -
            (net.bias (Fin.last L).castSucc (Fin.cast hrow tbar) : ℝ))) * z t :=
  rfl

/-- Concrete 1-hidden-layer BNN (`width = 2` throughout) with ternary weights `{-1, 0, 1}` and
nonzero integer biases separating the output layer from the hidden layer. -/
@[expose]
def literalObjNet : BinarizedNetwork 1 where
  width _ := 2
  weight
    | ⟨0, _⟩ => ![![-1, 1], ![1, 0]]
    | ⟨1, _⟩ => ![![-1, 1], ![1, -1]]
  bias
    | ⟨0, _⟩ => ![-1, 3]
    | ⟨1, _⟩ => ![2, -1]

/-- Non-binary `4`-quantized input vector `![3 / 4, 1 / 4]` for `literalObjNet`. -/
@[expose]
noncomputable def literalInput : Fin (literalObjNet.width 0) → ℝ :=
  ![3 / 4, 1 / 4]

private def litIn0 : Fin (literalObjNet.width 0) :=
  ⟨0, show 0 < literalObjNet.width 0 by simp [literalObjNet]⟩

private def litIn1 : Fin (literalObjNet.width 0) :=
  ⟨1, show 1 < literalObjNet.width 0 by simp [literalObjNet]⟩

private def litHid0 : Fin (literalObjNet.width (0 : Fin 2).succ) :=
  ⟨0, show 0 < literalObjNet.width (0 : Fin 2).succ by simp [literalObjNet]⟩

private def litHid1 : Fin (literalObjNet.width (0 : Fin 2).succ) :=
  ⟨1, show 1 < literalObjNet.width (0 : Fin 2).succ by simp [literalObjNet]⟩

private def litOut0 : Fin (literalObjNet.width (Fin.last 2)) :=
  ⟨0, show 0 < literalObjNet.width (Fin.last 2) by simp [literalObjNet]⟩

private def litOut1 : Fin (literalObjNet.width (Fin.last 2)) :=
  ⟨1, show 1 < literalObjNet.width (Fin.last 2) by simp [literalObjNet]⟩

private lemma literalObjNet_sum_width0 (g : Fin (literalObjNet.width 0) → ℝ) :
    ∑ j, g j = g litIn0 + g litIn1 := by
  let e : Fin (literalObjNet.width 0) ≃ Fin 2 := finCongr (by simp [literalObjNet])
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_two]
  rfl

private lemma literalObjNet_sum_width0_cast
    (g : Fin (literalObjNet.width (0 : Fin 2).castSucc) → ℝ) :
    ∑ j, g j = g litIn0 + g litIn1 :=
  literalObjNet_sum_width0 g

private lemma literalObjNet_sum_width1
    (g : Fin (literalObjNet.width (Fin.last 1).castSucc) → ℝ) :
    ∑ i, g i = g litHid0 + g litHid1 := by
  let e : Fin (literalObjNet.width (Fin.last 1).castSucc) ≃ Fin 2 :=
    finCongr (by simp [literalObjNet])
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_two]
  rfl

private lemma literalInput_mem_quantizedBox :
    literalInput ∈ quantizedBox (literalObjNet.width 0) 4 := by
  refine (mem_quantizedBox_iff_div (by norm_num)).mpr fun j ↦ ?_
  fin_cases j
  · refine ⟨3, by decide, ?_⟩
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0 = ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)
    norm_num
  · refine ⟨1, by decide, ?_⟩
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 1 = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)
    norm_num

private lemma literalObjNet_hidden_of_perturbed {x₀ : Fin (literalObjNet.width 0) → ℝ}
    (hx₀ : x₀ ∈ literalObjNet.perturbedInputs 4 1 literalInput (1 / 4)) :
    literalObjNet.evalLayer x₀ (Fin.last 1) litHid0 = 0 ∧
      literalObjNet.evalLayer x₀ (Fin.last 1) litHid1 = 1 := by
  have hxbar0 : literalInput litIn0 = 3 / 4 := by
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0 = 3 / 4; norm_num
  have hxbar1 : literalInput litIn1 = 1 / 4 := by
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 4; norm_num
  have hnorm : |x₀ litIn0 - 3 / 4| + |x₀ litIn1 - 1 / 4| ≤ 1 / 4 := by
    have h1 := hx₀.2
    rw [lpNorm_one_eq, literalObjNet_sum_width0] at h1
    simpa [Pi.sub_apply, hxbar0, hxbar1] using h1
  have habs0 : -(1 / 4 : ℝ) ≤ x₀ litIn0 - 3 / 4 :=
    (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg (x₀ litIn1 - 1 / 4))) hnorm)).1
  have habs1 : x₀ litIn1 - 1 / 4 ≤ 1 / 4 :=
    (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg (x₀ litIn0 - 3 / 4))) hnorm)).2
  have hl0 : literalObjNet.layerAffine 0 x₀ litHid0 = 2 * (x₀ litIn1 - x₀ litIn0) - 1 := by
    rw [BinarizedNetwork.layerAffine_apply, literalObjNet_sum_width0_cast]
    dsimp [literalObjNet, litIn0, litIn1, litHid0]
    norm_num
    ring
  have hl1 : literalObjNet.layerAffine 0 x₀ litHid1 = 2 * x₀ litIn0 + 2 := by
    rw [BinarizedNetwork.layerAffine_apply, literalObjNet_sum_width0_cast]
    dsimp [literalObjNet, litIn0, litIn1, litHid1]
    norm_num
    ring
  refine ⟨?_, ?_⟩
  · change literalObjNet.evalLayer x₀ (Fin.succ 0) litHid0 = 0
    rw [BinarizedNetwork.evalLayer_succ]
    change binaryStep (literalObjNet.layerAffine 0 x₀ litHid0) = 0
    rw [hl0]
    exact binaryStep_neg (by linarith)
  · change literalObjNet.evalLayer x₀ (Fin.succ 0) litHid1 = 1
    rw [BinarizedNetwork.evalLayer_succ]
    change binaryStep (literalObjNet.layerAffine 0 x₀ litHid1) = 1
    rw [hl1]
    exact binaryStep_nonneg (by linarith)

private lemma literalObjNet_eval_of_perturbed {x₀ : Fin (literalObjNet.width 0) → ℝ}
    (hx₀ : x₀ ∈ literalObjNet.perturbedInputs 4 1 literalInput (1 / 4)) :
    literalObjNet.eval x₀ litOut0 = 4 ∧ literalObjNet.eval x₀ litOut1 = -3 := by
  obtain ⟨h0, h1⟩ := literalObjNet_hidden_of_perturbed hx₀
  refine ⟨?_, ?_⟩
  · rw [BinarizedNetwork.eval_apply, BinarizedNetwork.layerAffine_apply,
      literalObjNet_sum_width1, h0, h1]
    dsimp [literalObjNet, litHid0, litHid1, litOut0]
    norm_num
  · rw [BinarizedNetwork.eval_apply, BinarizedNetwork.layerAffine_apply,
      literalObjNet_sum_width1, h0, h1]
    dsimp [literalObjNet, litHid0, litHid1, litOut1]
    norm_num

/-- Counterexample showing the literal `(W^L, b^L)` objective expression disagrees in sign with the
true verification objective on `literalObjNet` at `literalInput`: class `0` is predicted and
`(1 / 4)`-verified (`singleIpObj ≤ 0` agrees with `verifObj`), yet every feasible Single-IP
solution yields `singleIpObj = -7` while `literalSingleIpObj = 1 > 0`. -/
theorem oneIp_literal_W_L_counterexample :
    let tbar : Fin (literalObjNet.width (Fin.last 2)) := ⟨0, by simp [literalObjNet]⟩
    literalInput ∈ quantizedBox (literalObjNet.width 0) 4 ∧
      literalObjNet.IsPredictedClass literalInput tbar ∧
      literalObjNet.IsEpsVerified 4 1 literalInput tbar (1 / 4) ∧
      literalObjNet.singleIpObj 4 1 literalInput tbar (1 / 4) ≤ 0 ∧
      (∃ x y z v, IsSingleIpFeasible literalObjNet 4 1 literalInput tbar (1 / 4) x y z v) ∧
      ∀ x y z v, IsSingleIpFeasible literalObjNet 4 1 literalInput tbar (1 / 4) x y z v →
        singleIpObj literalObjNet tbar z v = -7 ∧
          literalSingleIpObj literalObjNet rfl rfl tbar z v = 1 := by
  intro tbar
  have hxbar_pert :
      literalInput ∈ literalObjNet.perturbedInputs 4 1 literalInput (1 / 4) :=
    literalObjNet.mem_perturbedInputs_self 1 literalInput_mem_quantizedBox (by norm_num)
  obtain ⟨ex0, ex1⟩ := literalObjNet_eval_of_perturbed hxbar_pert
  have hpred : literalObjNet.IsPredictedClass literalInput tbar := by
    intro t
    fin_cases t
    · exact le_rfl
    · change literalObjNet.eval literalInput litOut1 ≤ literalObjNet.eval literalInput litOut0
      linarith
  have hver : literalObjNet.IsEpsVerified 4 1 literalInput tbar (1 / 4) := by
    intro x hx t _
    obtain ⟨hx0, hx1⟩ := literalObjNet_eval_of_perturbed hx
    fin_cases t
    · exact le_rfl
    · change literalObjNet.eval x litOut1 ≤ literalObjNet.eval x litOut0
      linarith
  have hsingle_nonpos : literalObjNet.singleIpObj 4 1 literalInput tbar (1 / 4) ≤ 0 :=
    (isEpsVerified_iff_singleIpObj_nonpos literalObjNet (by norm_num) 1
      literalInput_mem_quantizedBox ⟨litOut1, by decide⟩ (by norm_num)).mp hver
  have hex : ∃ x y z v,
      IsSingleIpFeasible literalObjNet 4 1 literalInput tbar (1 / 4) x y z v := by
    obtain ⟨y, z, v, hfeas, _⟩ := origIp_to_singleIp literalObjNet (by norm_num) 1
      literalInput tbar (1 / 4) (isOrigIpFeasible_evalLayer literalObjNet hxbar_pert)
      (by decide : litOut1 ≠ tbar)
    exact ⟨literalObjNet.evalLayer literalInput, y, z, v, hfeas⟩
  refine ⟨literalInput_mem_quantizedBox, hpred, hver, hsingle_nonpos, hex, ?_⟩
  intro x y z v hfeas
  obtain ⟨hmany, hzsum, hvsum, _, _, _⟩ := hfeas
  have horig :=
    (exists_isManyIpFeasible_iff_isOrigIpFeasible literalObjNet (by norm_num) 1
      literalInput (1 / 4) x).mp ⟨y, hmany⟩
  obtain ⟨hx0, hxe⟩ := (isOrigIpFeasible_iff_evalLayer literalObjNet 4 1
    literalInput (1 / 4) x).mp horig
  obtain ⟨hL0, hL1⟩ := literalObjNet_hidden_of_perturbed hx0
  have hxL0 : x (Fin.last 1) litHid0 = 0 := by
    rw [hxe]; exact hL0
  have hxL1 : x (Fin.last 1) litHid1 = 1 := by
    rw [hxe]; exact hL1
  let t1 : {t : Fin (literalObjNet.width (Fin.last 2)) // t ≠ tbar} :=
    ⟨litOut1, by decide⟩
  have huniq : ∀ t : {t : Fin (literalObjNet.width (Fin.last 2)) // t ≠ tbar}, t = t1 := by
    rintro ⟨t, ht⟩
    ext
    fin_cases t
    · exact False.elim (ht rfl)
    · rfl
  have hz1 : z t1 = 1 := by
    have hsum : ∑ t, z t = z t1 := Finset.sum_eq_single t1
      (fun t _ ht ↦ False.elim (ht (huniq t))) (fun h ↦ False.elim (h (Finset.mem_univ t1)))
    linarith
  have hv0 : v t1 litHid0 = 0 := by
    have hsum : ∑ t, v t litHid0 = v t1 litHid0 := Finset.sum_eq_single t1
      (fun t _ ht ↦ False.elim (ht (huniq t))) (fun h ↦ False.elim (h (Finset.mem_univ t1)))
    linarith [hvsum litHid0]
  have hv1 : v t1 litHid1 = 1 := by
    have hsum : ∑ t, v t litHid1 = v t1 litHid1 := Finset.sum_eq_single t1
      (fun t _ ht ↦ False.elim (ht (huniq t))) (fun h ↦ False.elim (h (Finset.mem_univ t1)))
    linarith [hvsum litHid1]
  have hsingle_val : singleIpObj literalObjNet tbar z v = -7 := by
    rw [singleIpObj_def,
      Finset.sum_eq_single t1 (fun t _ ht ↦ False.elim (ht (huniq t)))
        (fun h ↦ False.elim (h (Finset.mem_univ t1))),
      Finset.sum_eq_single t1 (fun t _ ht ↦ False.elim (ht (huniq t)))
        (fun h ↦ False.elim (h (Finset.mem_univ t1))),
      literalObjNet_sum_width1, literalObjNet_sum_width1, hz1, hv0, hv1]
    dsimp [literalObjNet, litHid0, litHid1, litOut1, t1, tbar]
    norm_num
  have hlit_val : literalSingleIpObj literalObjNet rfl rfl tbar z v = 1 := by
    rw [literalSingleIpObj_def literalObjNet rfl rfl tbar z v,
      Finset.sum_eq_single t1 (fun t _ ht ↦ False.elim (ht (huniq t)))
        (fun h ↦ False.elim (h (Finset.mem_univ t1))),
      Finset.sum_eq_single t1 (fun t _ ht ↦ False.elim (ht (huniq t)))
        (fun h ↦ False.elim (h (Finset.mem_univ t1))),
      literalObjNet_sum_width1, literalObjNet_sum_width1, hz1, hv0, hv1]
    dsimp [literalObjNet, litHid0, litHid1, litOut1, t1, tbar]
    norm_num
  exact ⟨hsingle_val, hlit_val⟩

end LiteralDiscrepancy

end Papers.arxiv_2510_01525

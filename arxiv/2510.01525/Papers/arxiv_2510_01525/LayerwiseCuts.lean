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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layerwise Derived Valid Inequalities for BNN Verification

Formalization of layerwise derived valid inequalities for the binarized neural network (BNN)
verification problem from `section3.tex` (Sections 3.1–3.2), in
standard Lean axioms.

## Main declarations

- **Valid-inequality predicates**: `IsVarFixed`, `IsTwoVarIneq`, `isTwoVarIneq_comm`,
  `isTwoVarIneq_of_isVarFixed_left`, `isTwoVarIneq_of_isVarFixed_right`.
- **Propagation-threshold equivalence**: `input_propEqui`, `hidden_propEqui`,
  `input_propEqui_gt`, `hidden_propEqui_gt`, `BinarizedNetwork.layerRefThreshold`,
  `BinarizedNetwork.input_propEqui`, `BinarizedNetwork.hidden_propEqui`,
  `BinarizedNetwork.propEqui_binary`.
- **Variable fixing**: `varFixObjSet`, `varFixOpt`, `bddAbove_varFixObjSet_of_box`,
  `BinarizedNetwork.varFix_input_of_forall_le`, `BinarizedNetwork.varFix_input_of_sSup_le`,
  `BinarizedNetwork.varFix_input_binary_of_forall_le`,
  `BinarizedNetwork.varFix_input_binary_of_sSup_le`,
  `BinarizedNetwork.varFix_hidden_of_forall_le`, `BinarizedNetwork.varFix_hidden_of_sSup_le`.
- **Two-variable valid inequalities**: `twoVarIneqFeasSet`, `twoVarIneqOpt`,
  `BinarizedNetwork.twoVarIneq_input_of_forall_le`, `BinarizedNetwork.twoVarIneq_input_of_empty`,
  `BinarizedNetwork.twoVarIneq_input_of_sSup_le`,
  `BinarizedNetwork.twoVarIneq_input_binary_of_forall_le`,
  `BinarizedNetwork.twoVarIneq_input_binary_of_empty`,
  `BinarizedNetwork.twoVarIneq_input_binary_of_sSup_le`,
  `BinarizedNetwork.twoVarIneq_hidden_of_forall_le`, `BinarizedNetwork.twoVarIneq_hidden_of_empty`,
  `BinarizedNetwork.twoVarIneq_hidden_of_sSup_le`.
- **Hidden-layer fixing subproblem**: `fixedBinaryBox`, `hiddenFixingMaximizer`,
  `hiddenFixingMaximizer_mem_fixedBinaryBox`, `hiddenFixingMaximizer_maximizes`,
  `hiddenFixingMaximizer_obj_eq`, `varFixOpt_fixedBinaryBox_eq`,
  `BinarizedNetwork.varFix_hidden_of_fixedBinaryBox`.
- **Non-degenerate witness**: variable fixings and two-variable inequalities derived on
  `witnessNet` at `ε = 1 / 4` and at unfixed `ε = 2`.

## Source correspondence

Corresponds to `section3.tex` (Sections 3.1–3.2, Lemma 5, Theorems 4 and 6, and the closed-form
hidden-layer subproblem solution) for `arXiv:2510.01525v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_01525

open Matrix
open scoped ENNReal

/-! ### Valid-inequality predicates and binary sign identities -/

section ValidInequalities

/-- Variable-fixing equality $x_i = (1 - c) / 2$ for $c \in \{-1, 1\}$ (fixing $x_i = 1$ when
`c = -1` and $x_i = 0$ when `c = 1`). -/
@[expose]
def IsVarFixed {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (c : ℝ) : Prop :=
  x i = (1 - c) / 2

lemma isVarFixed_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (c : ℝ) :
    IsVarFixed x i c = (x i = (1 - c) / 2) :=
  rfl

@[simp, grind =]
lemma isVarFixed_iff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (c : ℝ) :
    IsVarFixed x i c ↔ x i = (1 - c) / 2 :=
  Iff.rfl

/-- Fixing with `c = -1` sets coordinate `i` to `1`. -/
theorem isVarFixed_neg_one_iff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    IsVarFixed x i (-1) ↔ x i = 1 := by
  rw [isVarFixed_iff]
  norm_num

/-- Fixing with `c = 1` sets coordinate `i` to `0`. -/
theorem isVarFixed_one_iff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    IsVarFixed x i 1 ↔ x i = 0 := by
  rw [isVarFixed_iff]
  norm_num

/-- For `c ∈ {-1, 1}`, `IsVarFixed x i c` is equivalent to `c * x i = (c - 1) / 2`. -/
theorem isVarFixed_iff_mul_eq {n : ℕ} (x : Fin n → ℝ) (i : Fin n) {c : ℝ}
    (hc : c = -1 ∨ c = 1) :
    IsVarFixed x i c ↔ c * x i = (c - 1) / 2 := by
  rw [isVarFixed_iff]
  rcases hc with rfl | rfl <;> constructor <;> intro h <;> linarith

/-- Two-variable valid inequality $c_i x_i + c_k x_k \le (c_i + c_k) / 2$. -/
@[expose]
def IsTwoVarIneq {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) (ci ck : ℝ) : Prop :=
  ci * x i + ck * x k ≤ (ci + ck) / 2

lemma isTwoVarIneq_def {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) (ci ck : ℝ) :
    IsTwoVarIneq x i k ci ck = (ci * x i + ck * x k ≤ (ci + ck) / 2) :=
  rfl

@[simp, grind =]
lemma isTwoVarIneq_iff {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) (ci ck : ℝ) :
    IsTwoVarIneq x i k ci ck ↔ ci * x i + ck * x k ≤ (ci + ck) / 2 :=
  Iff.rfl

/-- Symmetry of `IsTwoVarIneq` under swapping `(i, ci)` and `(k, ck)`. -/
theorem isTwoVarIneq_comm {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) (ci ck : ℝ) :
    IsTwoVarIneq x i k ci ck ↔ IsTwoVarIneq x k i ck ci := by
  simp only [isTwoVarIneq_iff]
  constructor <;> intro h <;> linarith

/-- Explicit sign-pair interpretations of `IsTwoVarIneq`. -/
theorem isTwoVarIneq_one_one_iff {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) :
    IsTwoVarIneq x i k 1 1 ↔ x i + x k ≤ 1 := by
  rw [isTwoVarIneq_iff]
  constructor <;> intro h <;> linarith

/-- Explicit sign-pair interpretation for `ci = -1, ck = -1`: `1 ≤ x i + x k`. -/
theorem isTwoVarIneq_neg_one_neg_one_iff {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) :
    IsTwoVarIneq x i k (-1) (-1) ↔ 1 ≤ x i + x k := by
  rw [isTwoVarIneq_iff]
  constructor <;> intro h <;> linarith

/-- Explicit sign-pair interpretation for `ci = 1, ck = -1`: `x i ≤ x k`. -/
theorem isTwoVarIneq_one_neg_one_iff {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) :
    IsTwoVarIneq x i k 1 (-1) ↔ x i ≤ x k := by
  rw [isTwoVarIneq_iff]
  constructor <;> intro h <;> linarith

/-- Explicit sign-pair interpretation for `ci = -1, ck = 1`: `x k ≤ x i`. -/
theorem isTwoVarIneq_neg_one_one_iff {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) :
    IsTwoVarIneq x i k (-1) 1 ↔ x k ≤ x i := by
  rw [isTwoVarIneq_iff]
  constructor <;> intro h <;> linarith

private lemma mul_le_add_one_div_two_of_isBinary {u c : ℝ} (hu : Optimization.IsBinary u)
    (hc : c = -1 ∨ c = 1) :
    c * u ≤ (c + 1) / 2 := by
  rcases hu with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

private lemma eq_add_one_div_two_of_isBinary_ne {u c : ℝ} (hu : Optimization.IsBinary u)
    (hc : c = -1 ∨ c = 1) (hne : u ≠ (1 - c) / 2) :
    u = (1 + c) / 2 := by
  rcases hu with rfl | rfl <;> rcases hc with rfl | rfl
  · norm_num
  · exact False.elim (hne (by norm_num))
  · exact False.elim (hne (by norm_num))
  · norm_num

/-- If `x k` is fixed by `ck` and `x i` is binary, then `IsTwoVarIneq x i k ci ck` holds. -/
theorem isTwoVarIneq_of_isVarFixed_right {n : ℕ} {x : Fin n → ℝ} {i k : Fin n} {ci ck : ℝ}
    (hxi : Optimization.IsBinary (x i)) (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    (hfix : IsVarFixed x k ck) :
    IsTwoVarIneq x i k ci ck := by
  rw [isTwoVarIneq_iff]
  have hi := mul_le_add_one_div_two_of_isBinary hxi hci
  have hk := (isVarFixed_iff_mul_eq x k hck).mp hfix
  linarith

/-- If `x i` is fixed by `ci` and `x k` is binary, then `IsTwoVarIneq x i k ci ck` holds. -/
theorem isTwoVarIneq_of_isVarFixed_left {n : ℕ} {x : Fin n → ℝ} {i k : Fin n} {ci ck : ℝ}
    (hxk : Optimization.IsBinary (x k)) (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    (hfix : IsVarFixed x i ci) :
    IsTwoVarIneq x i k ci ck :=
  (isTwoVarIneq_comm x i k ci ck).mpr (isTwoVarIneq_of_isVarFixed_right hxk hck hci hfix)

end ValidInequalities

/-! ### Propagation-threshold equivalence -/

section PropEqui

/-- Equivalence between the threshold inequality $c \sum_j w_j x_j \le c R / 2$ and the neuron
activation equality $\mathbf{1}_{\mathbb{R}_+}(\sum_j w_j (2 x_j - 1) + b) = (1 - c) / 2$ on
`q`-quantized inputs (`0 < q` and `q * x_j ∈ ℤ`). -/
theorem input_propEqui {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) (b : ℤ) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {x : Fin n → ℝ} (hx : ∀ j, ∃ k : ℤ, (k : ℝ) = (q : ℝ) * x j) :
    c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * refThresholdInput q w b / 2 ↔
      binaryStep (∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ)) = (1 - c) / 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rcases hc with rfl | rfl
  · have hstep :
        (-1 : ℝ) * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ (-1 : ℝ) * refThresholdInput q w b / 2 ↔
          refThresholdInput q w b ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x j := by
      constructor <;> intro h <;> linarith
    have hrhs : (1 - (-1 : ℝ)) / 2 = 1 := by norm_num
    rw [hstep, hrhs, two_mul_dot_ge_refThresholdInput_iff hq w b hx, binaryStep_eq_one_iff]
  · have hstep :
        (1 : ℝ) * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ (1 : ℝ) * refThresholdInput q w b / 2 ↔
          2 * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ refThresholdInput q w b := by
      constructor <;> intro h <;> linarith
    have hrhs : (1 - (1 : ℝ)) / 2 = 0 := by norm_num
    rw [hstep, hrhs, binaryStep_eq_zero_iff]
    constructor
    · intro hle
      by_contra hnot
      have hge : 0 ≤ ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) := not_lt.mp hnot
      have hgeR : refThresholdInput q w b ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x j :=
        (two_mul_dot_ge_refThresholdInput_iff hq w b hx).mpr hge
      have heq : 2 * ∑ j, ((w j : ℤ) : ℝ) * x j = refThresholdInput q w b := le_antisymm hle hgeR
      choose y hy using hx
      let Y : ℤ := ∑ j, (w j : ℤ) * y j
      have hY : (Y : ℝ) = (q : ℝ) * ∑ j, ((w j : ℤ) : ℝ) * x j := by
        simp only [Y, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hy j]
        ring
      have hqeq : (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x j) =
          (q : ℝ) * refThresholdInput q w b := congrArg (fun t ↦ (q : ℝ) * t) heq
      rw [refThresholdInput_mul_q_int hq w b] at hqeq
      have h2Y : (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x j) = ((2 * Y : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_ofNat, hY]
        ring
      rw [h2Y] at hqeq
      have hint :
          2 * Y = 2 * Int.ceil (((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2) - 1 :=
        Int.cast_injective hqeq
      omega
    · intro hlt
      have hsub := (two_mul_dot_le_refThresholdInput_sub_iff hq w b hx).mpr hlt
      have hinv : 0 < 1 / (q : ℝ) := one_div_pos.mpr hqpos
      linarith

/-- Binary hidden-layer counterpart of `input_propEqui` using `refThresholdHidden`. -/
theorem hidden_propEqui {n : ℕ} (w : Fin n → SignType) (b : ℤ) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {x : Fin n → ℝ} (hx : ∀ j, Optimization.IsBinary (x j)) :
    c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * (refThresholdHidden w b : ℝ) / 2 ↔
      binaryStep (∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ)) = (1 - c) / 2 := by
  rw [refThresholdHidden_coe_real]
  refine input_propEqui Nat.one_pos w b hc fun j ↦ ?_
  rcases hx j with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h1]⟩

/-- Strict-inequality counterpart of `input_propEqui` for `q`-quantized inputs. -/
theorem input_propEqui_gt {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) (b : ℤ) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {x : Fin n → ℝ} (hx : ∀ j, ∃ k : ℤ, (k : ℝ) = (q : ℝ) * x j) :
    c * refThresholdInput q w b / 2 < c * ∑ j, ((w j : ℤ) : ℝ) * x j ↔
      binaryStep (∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ)) = (1 + c) / 2 := by
  rw [lt_iff_not_ge, input_propEqui hq w b hc hx]
  rcases binaryStep_isBinary (∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ)) with h | h <;>
    rcases hc with rfl | rfl <;>
    rw [h] <;>
    norm_num

/-- Strict-inequality counterpart of `hidden_propEqui` for binary inputs. -/
theorem hidden_propEqui_gt {n : ℕ} (w : Fin n → SignType) (b : ℤ) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {x : Fin n → ℝ} (hx : ∀ j, Optimization.IsBinary (x j)) :
    c * (refThresholdHidden w b : ℝ) / 2 < c * ∑ j, ((w j : ℤ) : ℝ) * x j ↔
      binaryStep (∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ)) = (1 + c) / 2 := by
  rw [lt_iff_not_ge, hidden_propEqui w b hc hx]
  rcases binaryStep_isBinary (∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ)) with h | h <;>
    rcases hc with rfl | rfl <;>
    rw [h] <;>
    norm_num

namespace BinarizedNetwork

variable {L : ℕ}

/-- Layer-dependent reference threshold $R_i^\ell$: `refThresholdInput q` at the first hidden
layer (`ℓ = 0`) and `refThresholdHidden` at deeper hidden layers (`0 < ℓ.val`). -/
@[expose]
noncomputable def layerRefThreshold (net : BinarizedNetwork L) (q : ℕ) (ℓ : Fin (L + 1))
    (i : Fin (net.width ℓ.succ)) : ℝ :=
  if ℓ.val = 0 then refThresholdInput q (net.weight ℓ i) (net.bias ℓ i)
  else (refThresholdHidden (net.weight ℓ i) (net.bias ℓ i) : ℝ)

lemma layerRefThreshold_def (net : BinarizedNetwork L) (q : ℕ) (ℓ : Fin (L + 1))
    (i : Fin (net.width ℓ.succ)) :
    net.layerRefThreshold q ℓ i =
      if ℓ.val = 0 then refThresholdInput q (net.weight ℓ i) (net.bias ℓ i)
      else (refThresholdHidden (net.weight ℓ i) (net.bias ℓ i) : ℝ) :=
  rfl

@[simp]
lemma layerRefThreshold_zero (net : BinarizedNetwork L) (q : ℕ)
    (i : Fin (net.width (0 : Fin (L + 1)).succ)) :
    net.layerRefThreshold q 0 i = refThresholdInput q (net.weight 0 i) (net.bias 0 i) := by
  rw [BinarizedNetwork.layerRefThreshold_def net]
  split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp]
lemma layerRefThreshold_succ (net : BinarizedNetwork (L + 1)) (q : ℕ) (ℓ : Fin (L + 1))
    (i : Fin (net.width ℓ.succ.succ)) :
    net.layerRefThreshold q ℓ.succ i =
      (refThresholdHidden (net.weight ℓ.succ i) (net.bias ℓ.succ i) : ℝ) := by
  rw [BinarizedNetwork.layerRefThreshold_def net]
  split_ifs with h
  · simp at h
  · rfl

@[simp]
lemma layerRefThreshold_one_eq (net : BinarizedNetwork L) (ℓ : Fin (L + 1))
    (i : Fin (net.width ℓ.succ)) :
    net.layerRefThreshold 1 ℓ i =
      (refThresholdHidden (net.weight ℓ i) (net.bias ℓ i) : ℝ) := by
  rw [layerRefThreshold_def]
  split_ifs
  · exact (refThresholdHidden_coe_real (net.weight ℓ i) (net.bias ℓ i)).symm
  · rfl

/-- Network-level `input_propEqui` for a first-hidden-layer neuron on `quantizedBox`. -/
theorem input_propEqui (net : BinarizedNetwork L) {q : ℕ} (hq : 0 < q)
    (i : Fin (net.width (0 : Fin (L + 1)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {x₀ : Fin (net.width 0) → ℝ} (hx₀ : x₀ ∈ quantizedBox (net.width 0) q) :
    c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x₀ j ≤
        c * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2 ↔
      binaryStep (net.layerAffine 0 x₀ i) = (1 - c) / 2 := by
  have haff := net.layerAffine_apply 0 x₀ i
  have heq : binaryStep (net.layerAffine 0 x₀ i) =
      binaryStep (∑ j, ((net.weight 0 i j : ℤ) : ℝ) * (2 * x₀ j - 1) + (net.bias 0 i : ℝ)) :=
    congrArg binaryStep haff
  rw [heq]
  refine Papers.arxiv_2510_01525.input_propEqui hq (net.weight 0 i) (net.bias 0 i) hc fun j ↦ ?_
  obtain ⟨k, hk⟩ := hx₀.2 j
  exact ⟨(k : ℤ), by exact_mod_cast hk⟩

/-- Strict-inequality network-level `input_propEqui_gt` on `quantizedBox`. -/
theorem input_propEqui_gt (net : BinarizedNetwork L) {q : ℕ} (hq : 0 < q)
    (i : Fin (net.width (0 : Fin (L + 1)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {x₀ : Fin (net.width 0) → ℝ} (hx₀ : x₀ ∈ quantizedBox (net.width 0) q) :
    c * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2 <
        c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x₀ j ↔
      binaryStep (net.layerAffine 0 x₀ i) = (1 + c) / 2 := by
  have haff := net.layerAffine_apply 0 x₀ i
  have heq : binaryStep (net.layerAffine 0 x₀ i) =
      binaryStep (∑ j, ((net.weight 0 i j : ℤ) : ℝ) * (2 * x₀ j - 1) + (net.bias 0 i : ℝ)) :=
    congrArg binaryStep haff
  rw [heq]
  refine Papers.arxiv_2510_01525.input_propEqui_gt hq (net.weight 0 i) (net.bias 0 i) hc
    fun j ↦ ?_
  obtain ⟨k, hk⟩ := hx₀.2 j
  exact ⟨(k : ℤ), by exact_mod_cast hk⟩

/-- Network-level `hidden_propEqui` for any hidden-layer transition on binary inputs. -/
theorem hidden_propEqui (net : BinarizedNetwork L) (ℓ : Fin (L + 1))
    (i : Fin (net.width ℓ.succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {x : Fin (net.width ℓ.castSucc) → ℝ} (hx : ∀ j, Optimization.IsBinary (x j)) :
    c * ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) * x j ≤
        c * (refThresholdHidden (net.weight ℓ i) (net.bias ℓ i) : ℝ) / 2 ↔
      binaryStep (net.layerAffine ℓ x i) = (1 - c) / 2 := by
  rw [layerAffine_apply]
  exact Papers.arxiv_2510_01525.hidden_propEqui (net.weight ℓ i) (net.bias ℓ i) hc hx

/-- Strict-inequality network-level `hidden_propEqui_gt` on binary inputs. -/
theorem hidden_propEqui_gt (net : BinarizedNetwork L) (ℓ : Fin (L + 1))
    (i : Fin (net.width ℓ.succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {x : Fin (net.width ℓ.castSucc) → ℝ} (hx : ∀ j, Optimization.IsBinary (x j)) :
    c * (refThresholdHidden (net.weight ℓ i) (net.bias ℓ i) : ℝ) / 2 <
        c * ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) * x j ↔
      binaryStep (net.layerAffine ℓ x i) = (1 + c) / 2 := by
  rw [layerAffine_apply]
  exact Papers.arxiv_2510_01525.hidden_propEqui_gt (net.weight ℓ i) (net.bias ℓ i) hc hx

/-- Unified binary-input threshold equivalence across all layers `ℓ : Fin (L + 1)` using
`layerRefThreshold`. -/
theorem propEqui_binary (net : BinarizedNetwork L) {q : ℕ} (hq : 0 < q) (ℓ : Fin (L + 1))
    (i : Fin (net.width ℓ.succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {x : Fin (net.width ℓ.castSucc) → ℝ} (hx : ∀ j, Optimization.IsBinary (x j)) :
    c * ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) * x j ≤ c * net.layerRefThreshold q ℓ i / 2 ↔
      binaryStep (net.layerAffine ℓ x i) = (1 - c) / 2 := by
  cases ℓ using Fin.cases with
  | zero =>
    rw [layerRefThreshold_zero]
    exact net.input_propEqui hq i hc (binary_mem_quantizedBox hq hx)
  | succ ℓ' =>
    dsimp only [layerRefThreshold]
    split_ifs with h
    · simp at h
    · exact net.hidden_propEqui ℓ'.succ i hc hx

/-- Strict-inequality unified binary-input threshold equivalence across all layers
`ℓ : Fin (L + 1)`. -/
theorem propEqui_binary_gt (net : BinarizedNetwork L) {q : ℕ} (hq : 0 < q) (ℓ : Fin (L + 1))
    (i : Fin (net.width ℓ.succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {x : Fin (net.width ℓ.castSucc) → ℝ} (hx : ∀ j, Optimization.IsBinary (x j)) :
    c * net.layerRefThreshold q ℓ i / 2 < c * ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) * x j ↔
      binaryStep (net.layerAffine ℓ x i) = (1 + c) / 2 := by
  cases ℓ using Fin.cases with
  | zero =>
    rw [layerRefThreshold_zero]
    exact net.input_propEqui_gt hq i hc (binary_mem_quantizedBox hq hx)
  | succ ℓ' =>
    dsimp only [layerRefThreshold]
    split_ifs with h
    · simp at h
    · exact net.hidden_propEqui_gt ℓ'.succ i hc hx

end BinarizedNetwork

end PropEqui

/-! ### Layerwise variable fixing -/

section VariableFixing

/-- Objective image $\{c \sum_j w_j x_j : x \in X_{\mathrm{out}}\}$ for the variable-fixing
subproblem. -/
@[expose]
def varFixObjSet {n : ℕ} (w : Fin n → SignType) (c : ℝ) (Xout : Set (Fin n → ℝ)) : Set ℝ :=
  (fun x ↦ c * ∑ j, ((w j : ℤ) : ℝ) * x j) '' Xout

lemma varFixObjSet_def {n : ℕ} (w : Fin n → SignType) (c : ℝ) (Xout : Set (Fin n → ℝ)) :
    varFixObjSet w c Xout = (fun x ↦ c * ∑ j, ((w j : ℤ) : ℝ) * x j) '' Xout :=
  rfl

@[simp, grind =]
lemma mem_varFixObjSet_iff {n : ℕ} (w : Fin n → SignType) (c : ℝ) (Xout : Set (Fin n → ℝ))
    (r : ℝ) :
    r ∈ varFixObjSet w c Xout ↔ ∃ x ∈ Xout, c * ∑ j, ((w j : ℤ) : ℝ) * x j = r :=
  Iff.rfl

/-- Optimal objective value $z^* = \sup \{c \sum_j w_j x_j : x \in X_{\mathrm{out}}\}$ for the
variable-fixing subproblem (totalized to `0` on empty `Xout` via `sSup`). -/
@[expose]
noncomputable def varFixOpt {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    (Xout : Set (Fin n → ℝ)) : ℝ :=
  sSup (varFixObjSet w c Xout)

lemma varFixOpt_def {n : ℕ} (w : Fin n → SignType) (c : ℝ) (Xout : Set (Fin n → ℝ)) :
    varFixOpt w c Xout = sSup (varFixObjSet w c Xout) :=
  rfl

@[simp]
lemma varFixObjSet_nonempty_iff {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    (Xout : Set (Fin n → ℝ)) :
    (varFixObjSet w c Xout).Nonempty ↔ Xout.Nonempty :=
  Set.image_nonempty

/-- Every outer approximation contained in `[0, 1]^n` yields a bounded-above `varFixObjSet`. -/
theorem bddAbove_varFixObjSet_of_box {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    {Xout : Set (Fin n → ℝ)} (hbox : ∀ x ∈ Xout, ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    BddAbove (varFixObjSet w c Xout) := by
  refine ⟨|c| * (n : ℝ), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have hsum_abs : ∑ j, |((w j : ℤ) : ℝ) * x j| ≤ (n : ℝ) := by
    calc ∑ j, |((w j : ℤ) : ℝ) * x j|
        ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hbox x hx j).1]
          cases w j
          · simp
          · simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one, Int.cast_neg, Int.cast_one,
              abs_neg, abs_one, one_mul]
            exact (hbox x hx j).2
          · simp only [SignType.pos_eq_one, SignType.coe_one, Int.cast_one, abs_one, one_mul]
            exact (hbox x hx j).2
      _ = (n : ℝ) := by simp
  calc c * ∑ j, ((w j : ℤ) : ℝ) * x j
      ≤ |c * ∑ j, ((w j : ℤ) : ℝ) * x j| := le_abs_self _
    _ = |c| * |∑ j, ((w j : ℤ) : ℝ) * x j| := abs_mul _ _
    _ ≤ |c| * ∑ j, |((w j : ℤ) : ℝ) * x j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg c)
    _ ≤ |c| * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg c)

/-- Every subset of `quantizedBox n q` yields a bounded-above `varFixObjSet`. -/
theorem bddAbove_varFixObjSet_of_quantizedBox {n q : ℕ} (w : Fin n → SignType) (c : ℝ)
    {Xout : Set (Fin n → ℝ)} (hX : Xout ⊆ quantizedBox n q) :
    BddAbove (varFixObjSet w c Xout) :=
  bddAbove_varFixObjSet_of_box w c fun _ hx ↦ (hX hx).1

/-- Every subset of `{0, 1}^n` yields a bounded-above `varFixObjSet`. -/
theorem bddAbove_varFixObjSet_of_binary {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    {Xout : Set (Fin n → ℝ)} (hX : Xout ⊆ {x | ∀ j, Optimization.IsBinary (x j)}) :
    BddAbove (varFixObjSet w c Xout) :=
  bddAbove_varFixObjSet_of_box w c fun _ hx j ↦ (hX hx j).mem_Icc

/-- Every element of `Xout` evaluates below `varFixOpt` when `varFixObjSet` is bounded above. -/
theorem le_varFixOpt_of_mem {n : ℕ} (w : Fin n → SignType) (c : ℝ) {Xout : Set (Fin n → ℝ)}
    (hbdd : BddAbove (varFixObjSet w c Xout)) {x : Fin n → ℝ} (hx : x ∈ Xout) :
    c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ varFixOpt w c Xout :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- On nonempty bounded-above `Xout`, `varFixOpt w c Xout ≤ M` iff every `x ∈ Xout` satisfies
`c * ∑ w_j x_j ≤ M`. -/
theorem varFixOpt_le_iff {n : ℕ} (w : Fin n → SignType) (c : ℝ) {Xout : Set (Fin n → ℝ)}
    (hne : Xout.Nonempty) (hbdd : BddAbove (varFixObjSet w c Xout)) (M : ℝ) :
    varFixOpt w c Xout ≤ M ↔ ∀ x ∈ Xout, c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ M := by
  rw [varFixOpt_def, csSup_le_iff hbdd ((varFixObjSet_nonempty_iff w c Xout).mpr hne)]
  constructor
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩
  · rintro h r ⟨x, hx, rfl⟩
    exact h x hx

namespace BinarizedNetwork

/-- First-hidden-layer variable fixing from universal bound on a `quantizedBox` outer
approximation `Xout ⊇ X^0`. -/
theorem varFix_input_of_forall_le {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i : Fin (net.width (0 : Fin (L + 2)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)} (hXbox : Xout ⊆ quantizedBox (net.width 0) q)
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hopt : ∀ x₀ ∈ Xout, c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x₀ j ≤
      c * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsVarFixed x₁ i c := by
  intro x₁ hx₁
  rw [reachableLayer_succ] at hx₁
  obtain ⟨x₀, hx₀, rfl⟩ := hx₁
  have hx₀_Xout : x₀ ∈ Xout := hXsup hx₀
  have hx₀_q : x₀ ∈ quantizedBox (net.width 0) q := hXbox hx₀_Xout
  exact (net.input_propEqui hq i hc hx₀_q).mp (hopt x₀ hx₀_Xout)

/-- First-hidden-layer variable fixing when the outer approximation `Xout` is empty. -/
theorem varFix_input_of_empty {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i : Fin (net.width (0 : Fin (L + 2)).succ)) (c : ℝ)
    {Xout : Set (Fin (net.width 0) → ℝ)} (hXempty : Xout = ∅)
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsVarFixed x₁ i c := by
  intro x₁ hx₁
  rw [reachableLayer_succ] at hx₁
  obtain ⟨x₀, hx₀, _⟩ := hx₁
  have hx₀_empty : x₀ ∈ (∅ : Set (Fin (net.width 0) → ℝ)) := hXempty ▸ hXsup hx₀
  exact False.elim hx₀_empty

/-- First-hidden-layer variable fixing from `varFixOpt` over a nonempty `quantizedBox` outer
approximation `Xout ⊇ X^0`. -/
theorem varFix_input_of_sSup_le {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i : Fin (net.width (0 : Fin (L + 2)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)} (hXne : Xout.Nonempty)
    (hXbox : Xout ⊆ quantizedBox (net.width 0) q)
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hopt : varFixOpt (net.weight 0 i) c Xout ≤
      c * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsVarFixed x₁ i c := by
  refine net.varFix_input_of_forall_le hq p xbar ε i hc hXbox hXsup ?_
  exact (varFixOpt_le_iff (net.weight 0 i) c hXne
    (bddAbove_varFixObjSet_of_quantizedBox (net.weight 0 i) c hXbox) _).mp hopt

/-- Literal `{0, 1}` outer-approximation specialization of `varFix_input_of_forall_le`. -/
theorem varFix_input_binary_of_forall_le {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i : Fin (net.width (0 : Fin (L + 2)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)}
    (hXbin : Xout ⊆ {x | ∀ j, Optimization.IsBinary (x j)})
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hopt : ∀ x₀ ∈ Xout, c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x₀ j ≤
      c * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsVarFixed x₁ i c :=
  net.varFix_input_of_forall_le hq p xbar ε i hc
    (fun _ hx ↦ binary_mem_quantizedBox hq (hXbin hx)) hXsup hopt

/-- Literal `{0, 1}` outer-approximation specialization of `varFix_input_of_sSup_le`. -/
theorem varFix_input_binary_of_sSup_le {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i : Fin (net.width (0 : Fin (L + 2)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)} (hXne : Xout.Nonempty)
    (hXbin : Xout ⊆ {x | ∀ j, Optimization.IsBinary (x j)})
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hopt : varFixOpt (net.weight 0 i) c Xout ≤
      c * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsVarFixed x₁ i c :=
  net.varFix_input_of_sSup_le hq p xbar ε i hc hXne
    (fun _ hx ↦ binary_mem_quantizedBox hq (hXbin hx)) hXsup hopt

/-- Hidden-layer variable fixing (`0 < ℓ.val`) from a universal bound on an outer
approximation `Xout` containing `reachableLayer ... ℓ.castSucc`. -/
theorem varFix_hidden_of_forall_le {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) {ℓ : Fin L} (hℓ : 0 < ℓ.val)
    (i : Fin (net.width ℓ.castSucc.succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {Xout : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hXsup : net.reachableLayer q p xbar ε ℓ.castSucc ⊆ Xout)
    (hopt : ∀ x ∈ Xout, c * ∑ j, ((net.weight ℓ.castSucc i j : ℤ) : ℝ) * x j ≤
      c * (refThresholdHidden (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) : ℝ) / 2) :
    ∀ xCur ∈ net.reachableLayer q p xbar ε ℓ.succ, IsVarFixed xCur i c := by
  intro xCur hxCur
  rw [reachableLayer_succ] at hxCur
  obtain ⟨xPrev, hxPrev, rfl⟩ := hxCur
  have hxPrev_bin : ∀ j, Optimization.IsBinary (xPrev j) := by
    obtain ⟨x₀, _, rfl⟩ :=
      (net.mem_reachableLayer_iff_exists_input q p xbar ε ℓ.castSucc xPrev).mp hxPrev
    exact net.evalLayer_isBinary x₀ (ℓ := ℓ.castSucc) (Nat.succ_le_of_lt hℓ)
  exact (net.hidden_propEqui ℓ.castSucc i hc hxPrev_bin).mp (hopt xPrev (hXsup hxPrev))

/-- Hidden-layer variable fixing when the outer approximation `Xout` is empty. -/
theorem varFix_hidden_of_empty {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (ℓ : Fin L)
    (i : Fin (net.width ℓ.castSucc.succ)) (c : ℝ)
    {Xout : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)} (hXempty : Xout = ∅)
    (hXsup : net.reachableLayer q p xbar ε ℓ.castSucc ⊆ Xout) :
    ∀ xCur ∈ net.reachableLayer q p xbar ε ℓ.succ, IsVarFixed xCur i c := by
  intro xCur hxCur
  rw [reachableLayer_succ] at hxCur
  obtain ⟨xPrev, hxPrev, _⟩ := hxCur
  have hxPrev_empty : xPrev ∈ (∅ : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)) :=
    hXempty ▸ hXsup hxPrev
  exact False.elim hxPrev_empty

/-- Hidden-layer variable fixing (`0 < ℓ.val`) from `varFixOpt` over a nonempty binary outer
approximation `Xout ⊆ {0, 1}^n` containing `reachableLayer ... ℓ.castSucc`. -/
theorem varFix_hidden_of_sSup_le {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) {ℓ : Fin L} (hℓ : 0 < ℓ.val)
    (i : Fin (net.width ℓ.castSucc.succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {Xout : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)} (hXne : Xout.Nonempty)
    (hXbin : Xout ⊆ {x | ∀ j, Optimization.IsBinary (x j)})
    (hXsup : net.reachableLayer q p xbar ε ℓ.castSucc ⊆ Xout)
    (hopt : varFixOpt (net.weight ℓ.castSucc i) c Xout ≤
      c * (refThresholdHidden (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) : ℝ) / 2) :
    ∀ xCur ∈ net.reachableLayer q p xbar ε ℓ.succ, IsVarFixed xCur i c := by
  refine net.varFix_hidden_of_forall_le q p xbar ε hℓ i hc hXsup ?_
  exact (varFixOpt_le_iff (net.weight ℓ.castSucc i) c hXne
    (bddAbove_varFixObjSet_of_binary (net.weight ℓ.castSucc i) c hXbin) _).mp hopt

end BinarizedNetwork

end VariableFixing

/-! ### Layerwise two-variable valid inequalities -/

section TwoVariableIneq

/-- Feasible set $\{x \in X_{\mathrm{out}} : c_k R_k / 2 \le c_k \sum_j w_{kj} x_j\}$ for the
two-variable inequality subproblem. -/
@[expose]
def twoVarIneqFeasSet {n : ℕ} (wk : Fin n → SignType) (Rk ck : ℝ)
    (Xout : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ Xout | ck * Rk / 2 ≤ ck * ∑ j, ((wk j : ℤ) : ℝ) * x j}

lemma twoVarIneqFeasSet_def {n : ℕ} (wk : Fin n → SignType) (Rk ck : ℝ)
    (Xout : Set (Fin n → ℝ)) :
    twoVarIneqFeasSet wk Rk ck Xout =
      {x ∈ Xout | ck * Rk / 2 ≤ ck * ∑ j, ((wk j : ℤ) : ℝ) * x j} :=
  rfl

@[simp, grind =]
lemma mem_twoVarIneqFeasSet_iff {n : ℕ} (wk : Fin n → SignType) (Rk ck : ℝ)
    (Xout : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ twoVarIneqFeasSet wk Rk ck Xout ↔
      x ∈ Xout ∧ ck * Rk / 2 ≤ ck * ∑ j, ((wk j : ℤ) : ℝ) * x j :=
  Iff.rfl

lemma twoVarIneqFeasSet_subset {n : ℕ} (wk : Fin n → SignType) (Rk ck : ℝ)
    (Xout : Set (Fin n → ℝ)) :
    twoVarIneqFeasSet wk Rk ck Xout ⊆ Xout :=
  fun _ hx ↦ hx.1

/-- Optimal objective value $z^* = \sup \{c_i \sum_j w_{ij} x_j : x \in X_{\mathrm{out}},\
c_k \sum_j w_{kj} x_j \ge c_k R_k / 2\}$ (totalized to `0` on an empty feasible set via
`sSup`). -/
@[expose]
noncomputable def twoVarIneqOpt {n : ℕ} (wi wk : Fin n → SignType) (Rk ci ck : ℝ)
    (Xout : Set (Fin n → ℝ)) : ℝ :=
  sSup (varFixObjSet wi ci (twoVarIneqFeasSet wk Rk ck Xout))

lemma twoVarIneqOpt_def {n : ℕ} (wi wk : Fin n → SignType) (Rk ci ck : ℝ)
    (Xout : Set (Fin n → ℝ)) :
    twoVarIneqOpt wi wk Rk ci ck Xout =
      sSup (varFixObjSet wi ci (twoVarIneqFeasSet wk Rk ck Xout)) :=
  rfl

/-- Every outer approximation contained in `[0, 1]^n` yields a bounded-above two-variable
objective image. -/
theorem bddAbove_twoVarIneqObjSet_of_box {n : ℕ} (wi wk : Fin n → SignType) (Rk ci ck : ℝ)
    {Xout : Set (Fin n → ℝ)} (hbox : ∀ x ∈ Xout, ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    BddAbove (varFixObjSet wi ci (twoVarIneqFeasSet wk Rk ck Xout)) :=
  bddAbove_varFixObjSet_of_box wi ci fun x hx ↦ hbox x hx.1

namespace BinarizedNetwork

/-- First-hidden-layer two-variable valid inequality from a universal bound on
`twoVarIneqFeasSet` over a `quantizedBox` outer approximation `Xout ⊇ X^0`. -/
theorem twoVarIneq_input_of_forall_le {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i k : Fin (net.width (0 : Fin (L + 2)).succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)} (hXbox : Xout ⊆ quantizedBox (net.width 0) q)
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hopt : ∀ x₀ ∈ twoVarIneqFeasSet (net.weight 0 k)
        (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ck Xout,
      ci * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x₀ j ≤
        ci * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsTwoVarIneq x₁ i k ci ck := by
  intro x₁ hx₁
  rw [reachableLayer_succ] at hx₁
  obtain ⟨x₀, hx₀, rfl⟩ := hx₁
  by_cases hfix_k : binaryStep (net.layerAffine 0 x₀ k) = (1 - ck) / 2
  · exact isTwoVarIneq_of_isVarFixed_right (binaryStep_isBinary _) hci hck hfix_k
  · have hx₀_Xout : x₀ ∈ Xout := hXsup hx₀
    have hx₀_q : x₀ ∈ quantizedBox (net.width 0) q := hXbox hx₀_Xout
    have hact_k : binaryStep (net.layerAffine 0 x₀ k) = (1 + ck) / 2 :=
      eq_add_one_div_two_of_isBinary_ne (binaryStep_isBinary _) hck hfix_k
    have hgt_k : ck * refThresholdInput q (net.weight 0 k) (net.bias 0 k) / 2 <
        ck * ∑ j, ((net.weight 0 k j : ℤ) : ℝ) * x₀ j :=
      (net.input_propEqui_gt hq k hck hx₀_q).mpr hact_k
    have hx₀_feas : x₀ ∈ twoVarIneqFeasSet (net.weight 0 k)
        (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ck Xout :=
      ⟨hx₀_Xout, hgt_k.le⟩
    have hfix_i : IsVarFixed (fun t ↦ binaryStep (net.layerAffine 0 x₀ t)) i ci :=
      (net.input_propEqui hq i hci hx₀_q).mp (hopt x₀ hx₀_feas)
    exact isTwoVarIneq_of_isVarFixed_left (binaryStep_isBinary _) hci hck hfix_i

/-- First-hidden-layer two-variable valid inequality when `twoVarIneqFeasSet` is empty. -/
theorem twoVarIneq_input_of_empty {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i k : Fin (net.width (0 : Fin (L + 2)).succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)} (hXbox : Xout ⊆ quantizedBox (net.width 0) q)
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hFempty : twoVarIneqFeasSet (net.weight 0 k)
      (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ck Xout = ∅) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsTwoVarIneq x₁ i k ci ck := by
  refine net.twoVarIneq_input_of_forall_le hq p xbar ε i k hci hck hXbox hXsup ?_
  intro x₀ hx₀
  rw [hFempty] at hx₀
  exact False.elim hx₀

/-- First-hidden-layer two-variable valid inequality from `twoVarIneqOpt` over a nonempty
`twoVarIneqFeasSet`. -/
theorem twoVarIneq_input_of_sSup_le {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i k : Fin (net.width (0 : Fin (L + 2)).succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)} (hXbox : Xout ⊆ quantizedBox (net.width 0) q)
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hFne : (twoVarIneqFeasSet (net.weight 0 k)
      (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ck Xout).Nonempty)
    (hopt : twoVarIneqOpt (net.weight 0 i) (net.weight 0 k)
        (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ci ck Xout ≤
      ci * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsTwoVarIneq x₁ i k ci ck := by
  refine net.twoVarIneq_input_of_forall_le hq p xbar ε i k hci hck hXbox hXsup ?_
  exact (varFixOpt_le_iff (net.weight 0 i) ci hFne
    (bddAbove_twoVarIneqObjSet_of_box (net.weight 0 i) (net.weight 0 k)
      (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ci ck
      fun _ hx ↦ (hXbox hx).1) _).mp hopt

/-- Combined empty-or-`sSup` guard for `twoVarIneq_input`. -/
theorem twoVarIneq_input_of_empty_or_sSup_le {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i k : Fin (net.width (0 : Fin (L + 2)).succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)} (hXbox : Xout ⊆ quantizedBox (net.width 0) q)
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hopt : twoVarIneqFeasSet (net.weight 0 k)
        (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ck Xout = ∅ ∨
      twoVarIneqOpt (net.weight 0 i) (net.weight 0 k)
          (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ci ck Xout ≤
        ci * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsTwoVarIneq x₁ i k ci ck := by
  rcases hopt with hFempty | hsSup
  · exact net.twoVarIneq_input_of_empty hq p xbar ε i k hci hck hXbox hXsup hFempty
  · by_cases hFempty :
        twoVarIneqFeasSet (net.weight 0 k)
          (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ck Xout = ∅
    · exact net.twoVarIneq_input_of_empty hq p xbar ε i k hci hck hXbox hXsup hFempty
    · exact net.twoVarIneq_input_of_sSup_le hq p xbar ε i k hci hck hXbox hXsup
        (Set.nonempty_iff_ne_empty.mpr hFempty) hsSup

/-- Literal `{0, 1}` outer-approximation specialization of `twoVarIneq_input_of_forall_le`. -/
theorem twoVarIneq_input_binary_of_forall_le {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i k : Fin (net.width (0 : Fin (L + 2)).succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)}
    (hXbin : Xout ⊆ {x | ∀ j, Optimization.IsBinary (x j)})
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hopt : ∀ x₀ ∈ twoVarIneqFeasSet (net.weight 0 k)
        (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ck Xout,
      ci * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x₀ j ≤
        ci * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsTwoVarIneq x₁ i k ci ck :=
  net.twoVarIneq_input_of_forall_le hq p xbar ε i k hci hck
    (fun _ hx ↦ binary_mem_quantizedBox hq (hXbin hx)) hXsup hopt

/-- Literal `{0, 1}` outer-approximation specialization of `twoVarIneq_input_of_empty`. -/
theorem twoVarIneq_input_binary_of_empty {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i k : Fin (net.width (0 : Fin (L + 2)).succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)}
    (hXbin : Xout ⊆ {x | ∀ j, Optimization.IsBinary (x j)})
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hFempty : twoVarIneqFeasSet (net.weight 0 k)
      (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ck Xout = ∅) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsTwoVarIneq x₁ i k ci ck :=
  net.twoVarIneq_input_of_empty hq p xbar ε i k hci hck
    (fun _ hx ↦ binary_mem_quantizedBox hq (hXbin hx)) hXsup hFempty

/-- Literal `{0, 1}` outer-approximation specialization of `twoVarIneq_input_of_sSup_le`. -/
theorem twoVarIneq_input_binary_of_sSup_le {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (i k : Fin (net.width (0 : Fin (L + 2)).succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width 0) → ℝ)}
    (hXbin : Xout ⊆ {x | ∀ j, Optimization.IsBinary (x j)})
    (hXsup : net.reachableLayer q p xbar ε 0 ⊆ Xout)
    (hFne : (twoVarIneqFeasSet (net.weight 0 k)
      (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ck Xout).Nonempty)
    (hopt : twoVarIneqOpt (net.weight 0 i) (net.weight 0 k)
        (refThresholdInput q (net.weight 0 k) (net.bias 0 k)) ci ck Xout ≤
      ci * refThresholdInput q (net.weight 0 i) (net.bias 0 i) / 2) :
    ∀ x₁ ∈ net.reachableLayer q p xbar ε (0 : Fin (L + 1)).succ, IsTwoVarIneq x₁ i k ci ck :=
  net.twoVarIneq_input_of_sSup_le hq p xbar ε i k hci hck
    (fun _ hx ↦ binary_mem_quantizedBox hq (hXbin hx)) hXsup hFne hopt

/-- Hidden-layer two-variable valid inequality (`0 < ℓ.val`) from a universal bound on
`twoVarIneqFeasSet` over an outer approximation `Xout`. -/
theorem twoVarIneq_hidden_of_forall_le {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) {ℓ : Fin L} (hℓ : 0 < ℓ.val)
    (i k : Fin (net.width ℓ.castSucc.succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hXsup : net.reachableLayer q p xbar ε ℓ.castSucc ⊆ Xout)
    (hopt : ∀ x ∈ twoVarIneqFeasSet (net.weight ℓ.castSucc k)
        (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) ck Xout,
      ci * ∑ j, ((net.weight ℓ.castSucc i j : ℤ) : ℝ) * x j ≤
        ci * (refThresholdHidden (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) : ℝ) / 2) :
    ∀ xCur ∈ net.reachableLayer q p xbar ε ℓ.succ, IsTwoVarIneq xCur i k ci ck := by
  intro xCur hxCur
  rw [reachableLayer_succ] at hxCur
  obtain ⟨xPrev, hxPrev, rfl⟩ := hxCur
  have hxPrev_bin : ∀ j, Optimization.IsBinary (xPrev j) := by
    obtain ⟨x₀, _, rfl⟩ :=
      (net.mem_reachableLayer_iff_exists_input q p xbar ε ℓ.castSucc xPrev).mp hxPrev
    exact net.evalLayer_isBinary x₀ (ℓ := ℓ.castSucc) (Nat.succ_le_of_lt hℓ)
  by_cases hfix_k : binaryStep (net.layerAffine ℓ.castSucc xPrev k) = (1 - ck) / 2
  · exact isTwoVarIneq_of_isVarFixed_right (binaryStep_isBinary _) hci hck hfix_k
  · have hact_k : binaryStep (net.layerAffine ℓ.castSucc xPrev k) = (1 + ck) / 2 :=
      eq_add_one_div_two_of_isBinary_ne (binaryStep_isBinary _) hck hfix_k
    have hgt_k :
        ck * (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) / 2 <
          ck * ∑ j, ((net.weight ℓ.castSucc k j : ℤ) : ℝ) * xPrev j :=
      (net.hidden_propEqui_gt ℓ.castSucc k hck hxPrev_bin).mpr hact_k
    have hxPrev_feas :
        xPrev ∈ twoVarIneqFeasSet (net.weight ℓ.castSucc k)
          (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) ck Xout :=
      ⟨hXsup hxPrev, hgt_k.le⟩
    have hfix_i : IsVarFixed (fun t ↦ binaryStep (net.layerAffine ℓ.castSucc xPrev t)) i ci :=
      (net.hidden_propEqui ℓ.castSucc i hci hxPrev_bin).mp (hopt xPrev hxPrev_feas)
    exact isTwoVarIneq_of_isVarFixed_left (binaryStep_isBinary _) hci hck hfix_i

/-- Hidden-layer two-variable valid inequality when `twoVarIneqFeasSet` is empty. -/
theorem twoVarIneq_hidden_of_empty {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) {ℓ : Fin L} (hℓ : 0 < ℓ.val)
    (i k : Fin (net.width ℓ.castSucc.succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hXsup : net.reachableLayer q p xbar ε ℓ.castSucc ⊆ Xout)
    (hFempty : twoVarIneqFeasSet (net.weight ℓ.castSucc k)
      (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) ck Xout = ∅) :
    ∀ xCur ∈ net.reachableLayer q p xbar ε ℓ.succ, IsTwoVarIneq xCur i k ci ck := by
  refine net.twoVarIneq_hidden_of_forall_le q p xbar ε hℓ i k hci hck hXsup ?_
  intro x hx
  rw [hFempty] at hx
  exact False.elim hx

/-- Hidden-layer two-variable valid inequality (`0 < ℓ.val`) from `twoVarIneqOpt` over a
nonempty `twoVarIneqFeasSet`. -/
theorem twoVarIneq_hidden_of_sSup_le {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) {ℓ : Fin L} (hℓ : 0 < ℓ.val)
    (i k : Fin (net.width ℓ.castSucc.succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hXbin : Xout ⊆ {x | ∀ j, Optimization.IsBinary (x j)})
    (hXsup : net.reachableLayer q p xbar ε ℓ.castSucc ⊆ Xout)
    (hFne : (twoVarIneqFeasSet (net.weight ℓ.castSucc k)
      (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) ck
      Xout).Nonempty)
    (hopt : twoVarIneqOpt (net.weight ℓ.castSucc i) (net.weight ℓ.castSucc k)
        (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) ci ck Xout ≤
      ci * (refThresholdHidden (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) : ℝ) / 2) :
    ∀ xCur ∈ net.reachableLayer q p xbar ε ℓ.succ, IsTwoVarIneq xCur i k ci ck := by
  refine net.twoVarIneq_hidden_of_forall_le q p xbar ε hℓ i k hci hck hXsup ?_
  exact (varFixOpt_le_iff (net.weight ℓ.castSucc i) ci hFne
    (bddAbove_twoVarIneqObjSet_of_box (net.weight ℓ.castSucc i) (net.weight ℓ.castSucc k)
      (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) ci ck
      fun _ hx j ↦ (hXbin hx j).mem_Icc) _).mp hopt

/-- Combined empty-or-`sSup` guard for `twoVarIneq_hidden`. -/
theorem twoVarIneq_hidden_of_empty_or_sSup_le {L : ℕ} (net : BinarizedNetwork L) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) {ℓ : Fin L} (hℓ : 0 < ℓ.val)
    (i k : Fin (net.width ℓ.castSucc.succ)) {ci ck : ℝ}
    (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    {Xout : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hXbin : Xout ⊆ {x | ∀ j, Optimization.IsBinary (x j)})
    (hXsup : net.reachableLayer q p xbar ε ℓ.castSucc ⊆ Xout)
    (hopt : twoVarIneqFeasSet (net.weight ℓ.castSucc k)
        (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) ck
        Xout = ∅ ∨
      twoVarIneqOpt (net.weight ℓ.castSucc i) (net.weight ℓ.castSucc k)
          (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) ci ck Xout ≤
        ci * (refThresholdHidden (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) : ℝ) / 2) :
    ∀ xCur ∈ net.reachableLayer q p xbar ε ℓ.succ, IsTwoVarIneq xCur i k ci ck := by
  rcases hopt with hFempty | hsSup
  · exact net.twoVarIneq_hidden_of_empty q p xbar ε hℓ i k hci hck hXsup hFempty
  · by_cases hFempty :
        twoVarIneqFeasSet (net.weight ℓ.castSucc k)
          (refThresholdHidden (net.weight ℓ.castSucc k) (net.bias ℓ.castSucc k) : ℝ) ck
          Xout = ∅
    · exact net.twoVarIneq_hidden_of_empty q p xbar ε hℓ i k hci hck hXsup hFempty
    · exact net.twoVarIneq_hidden_of_sSup_le q p xbar ε hℓ i k hci hck hXbin hXsup
        (Set.nonempty_iff_ne_empty.mpr hFempty) hsSup

end BinarizedNetwork

end TwoVariableIneq

/-! ### Closed-form solution of hidden-layer variable-fixing subproblems -/

section HiddenFixingSubproblem

/-- Binary box $\{x \in \{0, 1\}^n : \forall j \in \mathrm{fixed},\ x_j = \mathrm{val}_j\}$
defined solely by variable fixings. -/
@[expose]
def fixedBinaryBox {n : ℕ} (fixed : Finset (Fin n)) (val : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {x | (∀ j, Optimization.IsBinary (x j)) ∧ ∀ j ∈ fixed, x j = val j}

lemma fixedBinaryBox_def {n : ℕ} (fixed : Finset (Fin n)) (val : Fin n → ℝ) :
    fixedBinaryBox fixed val =
      {x | (∀ j, Optimization.IsBinary (x j)) ∧ ∀ j ∈ fixed, x j = val j} :=
  rfl

@[simp, grind =]
lemma mem_fixedBinaryBox_iff {n : ℕ} (fixed : Finset (Fin n)) (val : Fin n → ℝ)
    (x : Fin n → ℝ) :
    x ∈ fixedBinaryBox fixed val ↔
      (∀ j, Optimization.IsBinary (x j)) ∧ ∀ j ∈ fixed, x j = val j :=
  Iff.rfl

lemma fixedBinaryBox_subset_binary {n : ℕ} (fixed : Finset (Fin n)) (val : Fin n → ℝ) :
    fixedBinaryBox fixed val ⊆ {x | ∀ j, Optimization.IsBinary (x j)} :=
  fun _ hx ↦ hx.1

/-- Closed-form maximizer over `fixedBinaryBox`: retains `val j` on `fixed`, sets unfixed
coordinates with `c * w j = 1` to `1`, and sets all remaining unfixed coordinates to `0`. -/
@[expose]
noncomputable def hiddenFixingMaximizer {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    (fixed : Finset (Fin n)) (val : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ if j ∈ fixed then val j else if c * ((w j : ℤ) : ℝ) = 1 then 1 else 0

lemma hiddenFixingMaximizer_def {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    (fixed : Finset (Fin n)) (val : Fin n → ℝ) :
    hiddenFixingMaximizer w c fixed val =
      fun j ↦ if j ∈ fixed then val j else if c * ((w j : ℤ) : ℝ) = 1 then 1 else 0 :=
  rfl

@[simp, grind =]
lemma hiddenFixingMaximizer_apply {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    (fixed : Finset (Fin n)) (val : Fin n → ℝ) (j : Fin n) :
    hiddenFixingMaximizer w c fixed val j =
      if j ∈ fixed then val j else if c * ((w j : ℤ) : ℝ) = 1 then 1 else 0 :=
  rfl

/-- `hiddenFixingMaximizer` lies in `fixedBinaryBox` whenever fixed coordinates take binary
values. -/
theorem hiddenFixingMaximizer_mem_fixedBinaryBox {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    (fixed : Finset (Fin n)) {val : Fin n → ℝ}
    (hval : ∀ j ∈ fixed, Optimization.IsBinary (val j)) :
    hiddenFixingMaximizer w c fixed val ∈ fixedBinaryBox fixed val := by
  refine ⟨fun j ↦ ?_, fun j hj ↦ by simp [hiddenFixingMaximizer_apply, hj]⟩
  rw [hiddenFixingMaximizer_apply]
  by_cases hj : j ∈ fixed
  · simp only [hj, ↓reduceIte]; exact hval j hj
  · simp only [hj, ↓reduceIte]; exact Optimization.isBinary_ite _

/-- `fixedBinaryBox fixed val` is nonempty iff every fixed value `val j` (`j ∈ fixed`) is
binary. -/
theorem fixedBinaryBox_nonempty_iff {n : ℕ} (fixed : Finset (Fin n)) (val : Fin n → ℝ) :
    (fixedBinaryBox fixed val).Nonempty ↔ ∀ j ∈ fixed, Optimization.IsBinary (val j) := by
  constructor
  · rintro ⟨x, hx⟩ j hj
    rw [← hx.2 j hj]; exact hx.1 j
  · exact fun hval ↦ ⟨hiddenFixingMaximizer (fun _ ↦ 0) 1 fixed val,
      hiddenFixingMaximizer_mem_fixedBinaryBox _ _ _ hval⟩

/-- `hiddenFixingMaximizer` achieves an upper bound on `c * ∑ w_j x_j` over all
`x ∈ fixedBinaryBox fixed val` when `c ∈ {-1, 1}`. -/
theorem hiddenFixingMaximizer_maximizes {n : ℕ} (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) (fixed : Finset (Fin n)) (val : Fin n → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ fixedBinaryBox fixed val) :
    c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤
      c * ∑ j, ((w j : ℤ) : ℝ) * hiddenFixingMaximizer w c fixed val j := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hiddenFixingMaximizer_apply]
  by_cases hj : j ∈ fixed
  · simp [hj, hx.2 j hj]
  · simp only [hj, ↓reduceIte]
    have hx0 : 0 ≤ x j := (hx.1 j).nonneg
    have hx1 : x j ≤ 1 := (hx.1 j).le_one
    rcases hc with rfl | rfl <;> cases hw : w j <;> simp only [SignType.zero_eq_zero,
      SignType.coe_zero, SignType.neg_eq_neg_one, SignType.coe_neg_one, SignType.pos_eq_one,
      SignType.coe_one, Int.cast_zero, Int.cast_neg, Int.cast_one] <;> norm_num <;> linarith

/-- Closed-form objective value of `hiddenFixingMaximizer` as the sum of fixed-coordinate
contributions and `max (c * w_j) 0` over unfixed coordinates when `c ∈ {-1, 1}`. -/
theorem hiddenFixingMaximizer_obj_eq {n : ℕ} (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) (fixed : Finset (Fin n)) (val : Fin n → ℝ) :
    c * ∑ j, ((w j : ℤ) : ℝ) * hiddenFixingMaximizer w c fixed val j =
      ∑ j ∈ fixed, c * ((w j : ℤ) : ℝ) * val j +
        ∑ j ∈ fixedᶜ, max (c * ((w j : ℤ) : ℝ)) 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_sum_compl fixed]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [hiddenFixingMaximizer_apply, hj, mul_assoc]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_not : j ∉ fixed := Finset.mem_compl.mp hj
    rw [hiddenFixingMaximizer_apply]; simp only [hj_not, ↓reduceIte]
    rcases hc with rfl | rfl <;> cases hw : w j <;> simp only [SignType.zero_eq_zero,
      SignType.coe_zero, SignType.neg_eq_neg_one, SignType.coe_neg_one, SignType.pos_eq_one,
      SignType.coe_one, Int.cast_zero, Int.cast_neg, Int.cast_one] <;> norm_num

/-- Cardinality expression for the objective of `hiddenFixingMaximizer` for any `c : ℝ`. -/
theorem hiddenFixingMaximizer_obj_eq_card {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    (fixed : Finset (Fin n)) (val : Fin n → ℝ) :
    c * ∑ j, ((w j : ℤ) : ℝ) * hiddenFixingMaximizer w c fixed val j =
      ∑ j ∈ fixed, c * ((w j : ℤ) : ℝ) * val j +
        (((fixedᶜ.filter fun j ↦ c * ((w j : ℤ) : ℝ) = 1).card : ℕ) : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_add_sum_compl fixed]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [hiddenFixingMaximizer_apply, hj, mul_assoc]
  · have hsum_filter :
        ∑ j ∈ fixedᶜ, c * (((w j : ℤ) : ℝ) *
            if j ∈ fixed then val j else if c * ((w j : ℤ) : ℝ) = 1 then 1 else 0) =
          ∑ _j ∈ fixedᶜ.filter (fun j ↦ c * ((w j : ℤ) : ℝ) = 1), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_compl.mp hj, ↓reduceIte]
      split_ifs with h
      · calc c * (((w j : ℤ) : ℝ) * 1) = c * ((w j : ℤ) : ℝ) := by ring
          _ = 1 := h
      · ring
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_filter

/-- Exact closed-form optimal objective `varFixOpt w c (fixedBinaryBox fixed val)` whenever
`c ∈ {-1, 1}` and fixed coordinates are binary. -/
theorem varFixOpt_fixedBinaryBox_eq {n : ℕ} (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) (fixed : Finset (Fin n)) {val : Fin n → ℝ}
    (hval : ∀ j ∈ fixed, Optimization.IsBinary (val j)) :
    varFixOpt w c (fixedBinaryBox fixed val) =
      ∑ j ∈ fixed, c * ((w j : ℤ) : ℝ) * val j +
        ∑ j ∈ fixedᶜ, max (c * ((w j : ℤ) : ℝ)) 0 := by
  have hmem : hiddenFixingMaximizer w c fixed val ∈ fixedBinaryBox fixed val :=
    hiddenFixingMaximizer_mem_fixedBinaryBox w c fixed hval
  have hbdd : BddAbove (varFixObjSet w c (fixedBinaryBox fixed val)) :=
    bddAbove_varFixObjSet_of_binary w c (fixedBinaryBox_subset_binary fixed val)
  have hne : (fixedBinaryBox fixed val).Nonempty := ⟨_, hmem⟩
  rw [← hiddenFixingMaximizer_obj_eq w hc fixed val]
  refine le_antisymm ?_ (le_varFixOpt_of_mem w c hbdd hmem)
  exact (varFixOpt_le_iff w c hne hbdd _).mpr fun x hx ↦
    hiddenFixingMaximizer_maximizes w hc fixed val hx

/-- Cardinality closed-form optimal objective `varFixOpt w c (fixedBinaryBox fixed val)`. -/
theorem varFixOpt_fixedBinaryBox_eq_card {n : ℕ} (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) (fixed : Finset (Fin n)) {val : Fin n → ℝ}
    (hval : ∀ j ∈ fixed, Optimization.IsBinary (val j)) :
    varFixOpt w c (fixedBinaryBox fixed val) =
      ∑ j ∈ fixed, c * ((w j : ℤ) : ℝ) * val j +
        (((fixedᶜ.filter fun j ↦ c * ((w j : ℤ) : ℝ) = 1).card : ℕ) : ℝ) := by
  rw [varFixOpt_fixedBinaryBox_eq w hc fixed hval, ← hiddenFixingMaximizer_obj_eq w hc fixed val,
    hiddenFixingMaximizer_obj_eq_card]

namespace BinarizedNetwork

/-- Hidden-layer variable fixing derived directly from the closed-form `fixedBinaryBox`
subproblem bound. -/
theorem varFix_hidden_of_fixedBinaryBox {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) {ℓ : Fin L} (hℓ : 0 < ℓ.val)
    (i : Fin (net.width ℓ.castSucc.succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    (fixed : Finset (Fin (net.width ℓ.castSucc.castSucc)))
    {val : Fin (net.width ℓ.castSucc.castSucc) → ℝ}
    (hval : ∀ j ∈ fixed, Optimization.IsBinary (val j))
    (hXsup : net.reachableLayer q p xbar ε ℓ.castSucc ⊆ fixedBinaryBox fixed val)
    (hle : ∑ j ∈ fixed, c * ((net.weight ℓ.castSucc i j : ℤ) : ℝ) * val j +
        ∑ j ∈ fixedᶜ, max (c * ((net.weight ℓ.castSucc i j : ℤ) : ℝ)) 0 ≤
      c * (refThresholdHidden (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) : ℝ) / 2) :
    ∀ xCur ∈ net.reachableLayer q p xbar ε ℓ.succ, IsVarFixed xCur i c := by
  have hne : (fixedBinaryBox fixed val).Nonempty :=
    (fixedBinaryBox_nonempty_iff fixed val).mpr hval
  refine net.varFix_hidden_of_sSup_le q p xbar ε hℓ i hc hne
    (fixedBinaryBox_subset_binary fixed val) hXsup ?_
  rwa [varFixOpt_fixedBinaryBox_eq (net.weight ℓ.castSucc i) hc fixed hval]

end BinarizedNetwork

end HiddenFixingSubproblem

/-! ### Non-degenerate witness on `witnessNet` -/

section Witness

private def lcWi0 : Fin (witnessNet.width 0) := ⟨0, by rw [witnessNet_width_zero]; decide⟩
private def lcWi1 : Fin (witnessNet.width 0) := ⟨1, by rw [witnessNet_width_zero]; decide⟩
private def lcWl1_0 : Fin (witnessNet.width (0 : Fin 3).succ) :=
  ⟨0, by rw [witnessNet_width_one]; decide⟩
private def lcWl1_1 : Fin (witnessNet.width (0 : Fin 3).succ) :=
  ⟨1, by rw [witnessNet_width_one]; decide⟩
private def lcW1_0 : Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc) :=
  ⟨0, by rw [witnessNet_width_val]; decide⟩
private def lcW1_1 : Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc) :=
  ⟨1, by rw [witnessNet_width_val]; decide⟩
private def lcWl2_0 : Fin (witnessNet.width (1 : Fin 2).castSucc.succ) :=
  ⟨0, by rw [witnessNet_width_val]; decide⟩
private def lcWl2_1 : Fin (witnessNet.width (1 : Fin 2).castSucc.succ) :=
  ⟨1, by rw [witnessNet_width_val]; decide⟩

private def lcVal10 : Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc) → ℝ :=
  fun j ↦ if j.val = 0 then 1 else 0

private lemma lcVal10_coords : lcVal10 lcW1_0 = 1 ∧ lcVal10 lcW1_1 = 0 := by
  constructor <;> simp [lcVal10, lcW1_0, lcW1_1]

private lemma lc_w0_entries :
    witnessNet.weight 0 lcWl1_0 lcWi0 = 1 ∧ witnessNet.weight 0 lcWl1_0 lcWi1 = -1 ∧
      witnessNet.bias 0 lcWl1_0 = 1 ∧
      witnessNet.weight 0 lcWl1_1 lcWi0 = 0 ∧ witnessNet.weight 0 lcWl1_1 lcWi1 = 1 ∧
      witnessNet.bias 0 lcWl1_1 = -1 := by
  simp only [witnessNet_weight_0, witnessNet_bias_0]
  decide

private lemma lc_w1_entries :
    witnessNet.weight (1 : Fin 2).castSucc lcWl2_0 lcW1_0 = 1 ∧
      witnessNet.weight (1 : Fin 2).castSucc lcWl2_0 lcW1_1 = -1 ∧
      witnessNet.bias (1 : Fin 2).castSucc lcWl2_0 = 1 ∧
      witnessNet.weight (1 : Fin 2).castSucc lcWl2_1 lcW1_0 = -1 ∧
      witnessNet.weight (1 : Fin 2).castSucc lcWl2_1 lcW1_1 = 1 ∧
      witnessNet.bias (1 : Fin 2).castSucc lcWl2_1 = 1 := by
  change witnessNet.weight 1 lcWl2_0 lcW1_0 = 1 ∧
    witnessNet.weight 1 lcWl2_0 lcW1_1 = -1 ∧
    witnessNet.bias 1 lcWl2_0 = 1 ∧
    witnessNet.weight 1 lcWl2_1 lcW1_0 = -1 ∧
    witnessNet.weight 1 lcWl2_1 lcW1_1 = 1 ∧
    witnessNet.bias 1 lcWl2_1 = 1
  simp only [witnessNet_weight_1, witnessNet_bias_1]
  decide

private lemma lc_sum_w0 (g : Fin (witnessNet.width (0 : Fin 3).castSucc) → ℝ) :
    ∑ j, g j = g lcWi0 + g lcWi1 := by
  let e : Fin (witnessNet.width (0 : Fin 3).castSucc) ≃ Fin 2 := finCongr witnessNet_width_zero
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_two]; rfl

private lemma lc_sum_width0 (g : Fin (witnessNet.width 0) → ℝ) :
    ∑ j, g j = g lcWi0 + g lcWi1 :=
  lc_sum_w0 g

private lemma lc_sum_width1 (g : Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc) → ℝ) :
    ∑ j, g j = g lcW1_0 + g lcW1_1 := by
  let e : Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc) ≃ Fin 2 :=
    finCongr witnessNet_width_one
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_two]; rfl

private lemma lc_witnessInput_coords :
    witnessInput lcWi0 = 3 / 4 ∧ witnessInput lcWi1 = 1 / 4 := by
  simp only [witnessInput_apply]
  constructor
  · change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0 = 3 / 4; norm_num
  · change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 4; norm_num

private lemma lc_perturbed_quarter_bounds {x : Fin (witnessNet.width 0) → ℝ}
    (hx : x ∈ witnessNet.perturbedInputs 4 1 witnessInput (1 / 4)) :
    x lcWi1 ≤ 1 / 2 ∧ x lcWi1 - x lcWi0 ≤ -(1 / 4 : ℝ) := by
  obtain ⟨hx0, hx1⟩ := lc_witnessInput_coords
  have h1 : |x lcWi0 - 3 / 4| + |x lcWi1 - 1 / 4| ≤ 1 / 4 := by
    have hnorm := hx.2
    rw [lpNorm_one_eq, lc_sum_width0] at hnorm
    simpa [Pi.sub_apply, hx0, hx1] using hnorm
  have h1_hi : x lcWi1 - 1 / 4 ≤ 1 / 4 :=
    (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg (x lcWi0 - 3 / 4))) h1)).2
  have ha := neg_le_abs (x lcWi0 - 3 / 4)
  have hb := le_abs_self (x lcWi1 - 1 / 4)
  exact ⟨by linarith, by linarith⟩

private lemma lc_refThresholdInput_wl1_0 :
    refThresholdInput 4 (witnessNet.weight 0 lcWl1_0) (witnessNet.bias 0 lcWl1_0) = -(5 / 4) := by
  rw [refThresholdInput_def, lc_sum_w0, lc_w0_entries.1, lc_w0_entries.2.1, lc_w0_entries.2.2.1]
  norm_num

private lemma lc_refThresholdInput_wl1_1 :
    refThresholdInput 4 (witnessNet.weight 0 lcWl1_1) (witnessNet.bias 0 lcWl1_1) = 7 / 4 := by
  rw [refThresholdInput_def, lc_sum_w0, lc_w0_entries.2.2.2.1, lc_w0_entries.2.2.2.2.1,
    lc_w0_entries.2.2.2.2.2]
  norm_num

private lemma lc_refThresholdHidden_wl2 (k : Fin (witnessNet.width (1 : Fin 2).castSucc.succ))
    (hk0 : ((witnessNet.weight (1 : Fin 2).castSucc k lcW1_0 : ℤ) : ℚ) +
        ((witnessNet.weight (1 : Fin 2).castSucc k lcW1_1 : ℤ) : ℚ) -
        (witnessNet.bias (1 : Fin 2).castSucc k : ℚ) = -1) :
    refThresholdHidden (witnessNet.weight (1 : Fin 2).castSucc k)
      (witnessNet.bias (1 : Fin 2).castSucc k) = -1 := by
  rw [refThresholdHidden_def]
  have hsum :
      (∑ j, ((witnessNet.weight (1 : Fin 2).castSucc k j : ℤ) : ℚ)) -
        (witnessNet.bias (1 : Fin 2).castSucc k : ℚ) = -1 := by
    let e : Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc) ≃ Fin 2 := finCongr rfl
    rw [← Equiv.sum_comp e.symm _, Fin.sum_univ_two]; exact hk0
  rw [hsum, Int.ceil_eq_iff.mpr (⟨by norm_num, by norm_num⟩ : ((0 : ℤ) : ℚ) - 1 < (-1 : ℚ) / 2 ∧ _)]
  norm_num

private lemma lc_refThresholdHidden_wl2_0 :
    refThresholdHidden (witnessNet.weight (1 : Fin 2).castSucc lcWl2_0)
      (witnessNet.bias (1 : Fin 2).castSucc lcWl2_0) = -1 :=
  lc_refThresholdHidden_wl2 lcWl2_0 (by
    rw [lc_w1_entries.1, lc_w1_entries.2.1, lc_w1_entries.2.2.1]; norm_num)

private lemma lc_refThresholdHidden_wl2_1 :
    refThresholdHidden (witnessNet.weight (1 : Fin 2).castSucc lcWl2_1)
      (witnessNet.bias (1 : Fin 2).castSucc lcWl2_1) = -1 :=
  lc_refThresholdHidden_wl2 lcWl2_1 (by
    rw [lc_w1_entries.2.2.2.1, lc_w1_entries.2.2.2.2.1, lc_w1_entries.2.2.2.2.2]; norm_num)

private lemma lc_dot_wl1_0 (x : Fin (witnessNet.width 0) → ℝ) :
    ∑ j : Fin (witnessNet.width (0 : Fin 3).castSucc),
      ((witnessNet.weight 0 lcWl1_0 j : ℤ) : ℝ) * x j = x lcWi0 - x lcWi1 := by
  rw [lc_sum_w0, lc_w0_entries.1, lc_w0_entries.2.1]; norm_num; ring

private lemma lc_dot_wl1_1 (x : Fin (witnessNet.width 0) → ℝ) :
    ∑ j : Fin (witnessNet.width (0 : Fin 3).castSucc),
      ((witnessNet.weight 0 lcWl1_1 j : ℤ) : ℝ) * x j = x lcWi1 := by
  rw [lc_sum_w0, lc_w0_entries.2.2.2.1, lc_w0_entries.2.2.2.2.1]; norm_num

private lemma lc_dot_wl2_0 (x : Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc) → ℝ) :
    ∑ j, ((witnessNet.weight (1 : Fin 2).castSucc lcWl2_0 j : ℤ) : ℝ) * x j =
      x lcW1_0 - x lcW1_1 := by
  rw [lc_sum_width1, lc_w1_entries.1, lc_w1_entries.2.1]; norm_num; ring

private lemma lc_dot_wl2_1 (x : Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc) → ℝ) :
    ∑ j, ((witnessNet.weight (1 : Fin 2).castSucc lcWl2_1 j : ℤ) : ℝ) * x j =
      -x lcW1_0 + x lcW1_1 := by
  rw [lc_sum_width1, lc_w1_entries.2.2.2.1, lc_w1_entries.2.2.2.2.1]; norm_num

private lemma lc_witnessInput_mem_quarter :
    witnessInput ∈ witnessNet.perturbedInputs 4 1 witnessInput (1 / 4) :=
  witnessNet.mem_perturbedInputs_self 1 witnessInput_mem_quantizedBox (by norm_num)

private lemma lc_pair_compl_empty :
    ({lcW1_0, lcW1_1} : Finset (Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc)))ᶜ = ∅ := by
  ext j
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_not]
  fin_cases j <;> simp [lcW1_0, lcW1_1]

/-- First-hidden-layer variable fixing on `witnessNet` at `ε = 1 / 4`: neuron `0` is fixed to `1`
(`c = -1`) via `varFix_input_of_sSup_le`. -/
theorem witnessNet_varFix_layer1_0 :
    ∀ x₁ ∈ witnessNet.reachableLayer 4 1 witnessInput (1 / 4) (0 : Fin 2).succ,
      IsVarFixed x₁ ⟨0, show 0 < witnessNet.width (0 : Fin 3).succ by decide⟩ (-1) := by
  refine witnessNet.varFix_input_of_sSup_le (by norm_num) 1 witnessInput (1 / 4) lcWl1_0
    (Or.inl rfl) ⟨witnessInput, lc_witnessInput_mem_quarter⟩
    (fun _ hx ↦ hx.1) (by rw [BinarizedNetwork.reachableLayer_zero]) ?_
  rw [lc_refThresholdInput_wl1_0]
  have hle : varFixOpt (witnessNet.weight 0 lcWl1_0) (-1)
      (witnessNet.perturbedInputs 4 1 witnessInput (1 / 4)) ≤ -(1 / 4 : ℝ) :=
    (varFixOpt_le_iff _ (-1) ⟨witnessInput, lc_witnessInput_mem_quarter⟩
      (bddAbove_varFixObjSet_of_quantizedBox _ _ fun _ hx ↦ hx.1) _).mpr fun x hx ↦
      le_trans (le_of_eq (congrArg ((-1 : ℝ) * ·) (lc_dot_wl1_0 x)))
        (by linarith [(lc_perturbed_quarter_bounds hx).2])
  linarith

/-- First-hidden-layer variable fixing on `witnessNet` at `ε = 1 / 4`: neuron `1` is fixed to `0`
(`c = 1`) via `varFix_input_of_sSup_le`. -/
theorem witnessNet_varFix_layer1_1 :
    ∀ x₁ ∈ witnessNet.reachableLayer 4 1 witnessInput (1 / 4) (0 : Fin 2).succ,
      IsVarFixed x₁ ⟨1, show 1 < witnessNet.width (0 : Fin 3).succ by decide⟩ 1 := by
  refine witnessNet.varFix_input_of_sSup_le (by norm_num) 1 witnessInput (1 / 4) lcWl1_1
    (Or.inr rfl) ⟨witnessInput, lc_witnessInput_mem_quarter⟩
    (fun _ hx ↦ hx.1) (by rw [BinarizedNetwork.reachableLayer_zero]) ?_
  rw [lc_refThresholdInput_wl1_1]
  have hle : varFixOpt (witnessNet.weight 0 lcWl1_1) 1
      (witnessNet.perturbedInputs 4 1 witnessInput (1 / 4)) ≤ 1 / 2 :=
    (varFixOpt_le_iff _ 1 ⟨witnessInput, lc_witnessInput_mem_quarter⟩
      (bddAbove_varFixObjSet_of_quantizedBox _ _ fun _ hx ↦ hx.1) _).mpr fun x hx ↦
      le_trans (le_of_eq (congrArg ((1 : ℝ) * ·) (lc_dot_wl1_1 x)))
        (by linarith [(lc_perturbed_quarter_bounds hx).1])
  linarith

private lemma lc_layer1_subset_fixedBinaryBox :
    witnessNet.reachableLayer 4 1 witnessInput (1 / 4) (1 : Fin 2).castSucc ⊆
      fixedBinaryBox ({lcW1_0, lcW1_1} :
        Finset (Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc))) lcVal10 := by
  intro x₁ hx₁
  refine ⟨fun j ↦ witnessNet.reachableLayer_subset_binary 4 1 witnessInput (1 / 4) 0 hx₁ j, ?_⟩
  intro j hj
  have hfix0 := (isVarFixed_neg_one_iff x₁ _).mp (witnessNet_varFix_layer1_0 x₁ hx₁)
  have hfix1 := (isVarFixed_one_iff x₁ _).mp (witnessNet_varFix_layer1_1 x₁ hx₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [lcVal10_coords.1]; exact hfix0
  · rw [lcVal10_coords.2]; exact hfix1

/-- Second-hidden-layer variable fixing on `witnessNet` at `ε = 1 / 4`: neuron `0` is fixed to `1`
(`c = -1`) via `varFix_hidden_of_fixedBinaryBox` using Layer-1 variable fixings. -/
theorem witnessNet_varFix_layer2_0 :
    ∀ x₂ ∈ witnessNet.reachableLayer 4 1 witnessInput (1 / 4) (1 : Fin 2).succ,
      IsVarFixed x₂ ⟨0, show 0 < witnessNet.width (1 : Fin 2).castSucc.succ by decide⟩ (-1) := by
  refine witnessNet.varFix_hidden_of_fixedBinaryBox 4 1 witnessInput (1 / 4) (ℓ := (1 : Fin 2))
    (by decide) lcWl2_0 (Or.inl rfl) {lcW1_0, lcW1_1}
    (fun j _ ↦ by dsimp only [lcVal10]; exact Optimization.isBinary_ite _)
    lc_layer1_subset_fixedBinaryBox ?_
  have hne : lcW1_0 ≠ lcW1_1 := by decide
  rw [lc_refThresholdHidden_wl2_0, lc_pair_compl_empty, Finset.sum_empty, add_zero,
    Finset.sum_pair hne, lcVal10_coords.1, lcVal10_coords.2, lc_w1_entries.1, lc_w1_entries.2.1]
  norm_num

/-- Second-hidden-layer variable fixing on `witnessNet` at `ε = 1 / 4`: neuron `1` is fixed to `0`
(`c = 1`) via `varFix_hidden_of_fixedBinaryBox` using Layer-1 variable fixings. -/
theorem witnessNet_varFix_layer2_1 :
    ∀ x₂ ∈ witnessNet.reachableLayer 4 1 witnessInput (1 / 4) (1 : Fin 2).succ,
      IsVarFixed x₂ ⟨1, show 1 < witnessNet.width (1 : Fin 2).castSucc.succ by decide⟩ 1 := by
  refine witnessNet.varFix_hidden_of_fixedBinaryBox 4 1 witnessInput (1 / 4) (ℓ := (1 : Fin 2))
    (by decide) lcWl2_1 (Or.inr rfl) {lcW1_0, lcW1_1}
    (fun j _ ↦ by dsimp only [lcVal10]; exact Optimization.isBinary_ite _)
    lc_layer1_subset_fixedBinaryBox ?_
  have hne : lcW1_0 ≠ lcW1_1 := by decide
  rw [lc_refThresholdHidden_wl2_1, lc_pair_compl_empty, Finset.sum_empty, add_zero,
    Finset.sum_pair hne, lcVal10_coords.1, lcVal10_coords.2, lc_w1_entries.2.2.2.1,
    lc_w1_entries.2.2.2.2.1]
  norm_num

/-- Layer-1 two-variable inequality on `witnessNet` at `ε = 1 / 4` via
`twoVarIneq_input_of_sSup_le`. -/
theorem witnessNet_twoVarIneq_layer1 :
    ∀ x₁ ∈ witnessNet.reachableLayer 4 1 witnessInput (1 / 4) (0 : Fin 2).succ,
      IsTwoVarIneq x₁
        ⟨0, show 0 < witnessNet.width (0 : Fin 3).succ by decide⟩
        ⟨1, show 1 < witnessNet.width (0 : Fin 3).succ by decide⟩ (-1) (-1) := by
  have hFne : (twoVarIneqFeasSet (witnessNet.weight 0 lcWl1_1)
      (refThresholdInput 4 (witnessNet.weight 0 lcWl1_1) (witnessNet.bias 0 lcWl1_1)) (-1)
      (witnessNet.perturbedInputs 4 1 witnessInput (1 / 4))).Nonempty := by
    refine ⟨witnessInput, lc_witnessInput_mem_quarter, ?_⟩
    refine le_trans ?_ (le_of_eq (congrArg ((-1 : ℝ) * ·) (lc_dot_wl1_1 witnessInput).symm))
    rw [lc_refThresholdInput_wl1_1, lc_witnessInput_coords.2]; norm_num
  refine witnessNet.twoVarIneq_input_of_sSup_le (by norm_num) 1 witnessInput (1 / 4)
    lcWl1_0 lcWl1_1 (Or.inl rfl) (Or.inl rfl)
    (Xout := witnessNet.perturbedInputs 4 1 witnessInput (1 / 4))
    (fun _ hx ↦ hx.1) (by rw [BinarizedNetwork.reachableLayer_zero]) hFne ?_
  rw [lc_refThresholdInput_wl1_0]
  have hle : twoVarIneqOpt (witnessNet.weight 0 lcWl1_0) (witnessNet.weight 0 lcWl1_1)
      (refThresholdInput 4 (witnessNet.weight 0 lcWl1_1) (witnessNet.bias 0 lcWl1_1)) (-1) (-1)
      (witnessNet.perturbedInputs 4 1 witnessInput (1 / 4)) ≤ -(1 / 4 : ℝ) :=
    (varFixOpt_le_iff _ (-1) hFne
      (bddAbove_twoVarIneqObjSet_of_box _ _ _ (-1) (-1) fun _ hx ↦ hx.1.1) _).mpr fun x hx ↦
      le_trans (le_of_eq (congrArg ((-1 : ℝ) * ·) (lc_dot_wl1_0 x)))
        (by linarith [(lc_perturbed_quarter_bounds hx.1).2])
  linarith

/-- Empty-feasible-set witness on `witnessNet` at `ε = 1 / 4` via `twoVarIneq_input_of_empty`. -/
theorem witnessNet_twoVarIneq_layer1_empty :
    ∀ x₁ ∈ witnessNet.reachableLayer 4 1 witnessInput (1 / 4) (0 : Fin 2).succ,
      IsTwoVarIneq x₁
        ⟨0, show 0 < witnessNet.width (0 : Fin 3).succ by decide⟩
        ⟨1, show 1 < witnessNet.width (0 : Fin 3).succ by decide⟩ (-1) 1 := by
  refine witnessNet.twoVarIneq_input_of_empty (by norm_num) 1 witnessInput (1 / 4)
    lcWl1_0 lcWl1_1 (Or.inl rfl) (Or.inr rfl)
    (Xout := witnessNet.perturbedInputs 4 1 witnessInput (1 / 4))
    (fun _ hx ↦ hx.1) (by rw [BinarizedNetwork.reachableLayer_zero]) ?_
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_twoVarIneqFeasSet_iff, lc_refThresholdInput_wl1_1] at hx
  have hle := hx.2.trans (le_of_eq (congrArg ((1 : ℝ) * ·) (lc_dot_wl1_1 x)))
  linarith [(lc_perturbed_quarter_bounds hx.1).1]

private lemma lc_evalLayer1_coords (x : Fin (witnessNet.width 0) → ℝ) :
    witnessNet.evalLayer x (1 : Fin 2).castSucc lcW1_0 =
        binaryStep (2 * (x lcWi0 - x lcWi1) + 1) ∧
      witnessNet.evalLayer x (1 : Fin 2).castSucc lcW1_1 =
        binaryStep (2 * x lcWi1 - 2) := by
  have eval_w0 (i : Fin (witnessNet.width (0 : Fin 3).succ)) :
      witnessNet.evalLayer x (0 : Fin 2).succ i =
        binaryStep (((witnessNet.weight 0 i lcWi0 : ℤ) : ℝ) * (2 * x lcWi0 - 1) +
          ((witnessNet.weight 0 i lcWi1 : ℤ) : ℝ) * (2 * x lcWi1 - 1) +
          (witnessNet.bias 0 i : ℝ)) := by
    rw [BinarizedNetwork.evalLayer_succ]; dsimp only
    change binaryStep (witnessNet.layerAffine 0 x i) = _
    rw [BinarizedNetwork.layerAffine_apply, lc_sum_w0]
  constructor
  · change witnessNet.evalLayer x (0 : Fin 2).succ lcWl1_0 = _
    rw [eval_w0 lcWl1_0, lc_w0_entries.1, lc_w0_entries.2.1, lc_w0_entries.2.2.1]
    norm_num; ring_nf
  · change witnessNet.evalLayer x (0 : Fin 2).succ lcWl1_1 = _
    rw [eval_w0 lcWl1_1, lc_w0_entries.2.2.2.1, lc_w0_entries.2.2.2.2.1, lc_w0_entries.2.2.2.2.2]
    norm_num; ring_nf

private lemma lc_evalLayer2_of_layer1 (x : Fin (witnessNet.width 0) → ℝ) (v0 v1 : ℝ)
    (h0 : witnessNet.evalLayer x (1 : Fin 2).castSucc lcW1_0 = v0)
    (h1 : witnessNet.evalLayer x (1 : Fin 2).castSucc lcW1_1 = v1) :
    witnessNet.evalLayer x (1 : Fin 2).succ lcWl2_0 = binaryStep (2 * v0 - 2 * v1 + 1) ∧
      witnessNet.evalLayer x (1 : Fin 2).succ lcWl2_1 = binaryStep (-2 * v0 + 2 * v1 + 1) := by
  constructor <;>
    (rw [BinarizedNetwork.evalLayer_succ]; dsimp only
     rw [BinarizedNetwork.layerAffine_apply, lc_sum_width1, h0, h1]; congr 1)
  · rw [lc_w1_entries.1, lc_w1_entries.2.1, lc_w1_entries.2.2.1]; norm_num
  · rw [lc_w1_entries.2.2.2.1, lc_w1_entries.2.2.2.2.1, lc_w1_entries.2.2.2.2.2]; norm_num; ring

/-- At `ε = 2`, neither Layer-2 neuron of `witnessNet` is fixed: both `(1, 0)` and `(0, 1)` are
reachable at Layer 2. -/
theorem witnessNet_layer2_not_fixed_at_two :
    (∃ x₂ ∈ witnessNet.reachableLayer 4 1 witnessInput 2 (1 : Fin 2).succ,
        x₂ ⟨0, show 0 < witnessNet.width (1 : Fin 2).castSucc.succ by decide⟩ = 1 ∧
        x₂ ⟨1, show 1 < witnessNet.width (1 : Fin 2).castSucc.succ by decide⟩ = 0) ∧
      (∃ x₂ ∈ witnessNet.reachableLayer 4 1 witnessInput 2 (1 : Fin 2).succ,
        x₂ ⟨0, show 0 < witnessNet.width (1 : Fin 2).castSucc.succ by decide⟩ = 0 ∧
        x₂ ⟨1, show 1 < witnessNet.width (1 : Fin 2).castSucc.succ by decide⟩ = 1) := by
  let xadv : Fin (witnessNet.width 0) → ℝ := fun j ↦ if j = lcWi0 then 0 else 1
  have hxadv_coords : xadv lcWi0 = 0 ∧ xadv lcWi1 = 1 := by
    have hne : lcWi1 ≠ lcWi0 := by decide
    simp [xadv, hne]
  have hxadv_mem : xadv ∈ witnessNet.perturbedInputs 4 1 witnessInput 2 := by
    refine ⟨binary_mem_quantizedBox (by norm_num) fun j ↦ ?_, ?_⟩
    · dsimp only [xadv]; rw [Optimization.isBinary_iff]; split_ifs <;> simp
    · rw [lpNorm_one_eq, lc_sum_width0]
      simp only [Pi.sub_apply, hxadv_coords.1, hxadv_coords.2, lc_witnessInput_coords.1,
        lc_witnessInput_coords.2]; norm_num
  have hmem_two : witnessInput ∈ witnessNet.perturbedInputs 4 1 witnessInput 2 :=
    witnessNet.mem_perturbedInputs_self 1 witnessInput_mem_quantizedBox (by norm_num)
  constructor
  · refine ⟨witnessNet.evalLayer witnessInput (1 : Fin 2).succ,
      witnessNet.evalLayer_mem_reachableLayer 4 1 witnessInput 2 hmem_two (1 : Fin 2).succ, ?_⟩
    obtain ⟨hl1_0, hl1_1⟩ := lc_evalLayer1_coords witnessInput
    rw [lc_witnessInput_coords.1, lc_witnessInput_coords.2] at hl1_0
    rw [lc_witnessInput_coords.2] at hl1_1
    obtain ⟨h2_0, h2_1⟩ := lc_evalLayer2_of_layer1 witnessInput 1 0
      (by rw [hl1_0]; norm_num) (by rw [hl1_1]; norm_num)
    change witnessNet.evalLayer witnessInput (1 : Fin 2).succ lcWl2_0 = 1 ∧
      witnessNet.evalLayer witnessInput (1 : Fin 2).succ lcWl2_1 = 0
    exact ⟨by rw [h2_0]; norm_num, by rw [h2_1]; norm_num⟩
  · refine ⟨witnessNet.evalLayer xadv (1 : Fin 2).succ,
      witnessNet.evalLayer_mem_reachableLayer 4 1 witnessInput 2 hxadv_mem (1 : Fin 2).succ, ?_⟩
    obtain ⟨hl1_0, hl1_1⟩ := lc_evalLayer1_coords xadv
    rw [hxadv_coords.1, hxadv_coords.2] at hl1_0
    rw [hxadv_coords.2] at hl1_1
    obtain ⟨h2_0, h2_1⟩ := lc_evalLayer2_of_layer1 xadv 0 1
      (by rw [hl1_0]; norm_num) (by rw [hl1_1]; norm_num)
    change witnessNet.evalLayer xadv (1 : Fin 2).succ lcWl2_0 = 0 ∧
      witnessNet.evalLayer xadv (1 : Fin 2).succ lcWl2_1 = 1
    exact ⟨by rw [h2_0]; norm_num, by rw [h2_1]; norm_num⟩

/-- Non-trivial two-variable valid inequality on Layer 2 of `witnessNet` at `ε = 2` (where
neither Layer-2 neuron is fixed): `1 ≤ x₂ 0 + x₂ 1`, proved via `twoVarIneq_hidden_of_sSup_le`
over `{0, 1}^2`. -/
theorem witnessNet_twoVarIneq_layer2_at_two :
    ∀ x₂ ∈ witnessNet.reachableLayer 4 1 witnessInput 2 (1 : Fin 2).succ,
      IsTwoVarIneq x₂
        ⟨0, show 0 < witnessNet.width (1 : Fin 2).castSucc.succ by decide⟩
        ⟨1, show 1 < witnessNet.width (1 : Fin 2).castSucc.succ by decide⟩ (-1) (-1) := by
  let Xbin : Set (Fin (witnessNet.width (1 : Fin 2).castSucc.castSucc) → ℝ) :=
    {x | ∀ j, Optimization.IsBinary (x j)}
  have hFne : (twoVarIneqFeasSet (witnessNet.weight (1 : Fin 2).castSucc lcWl2_1)
      (refThresholdHidden (witnessNet.weight (1 : Fin 2).castSucc lcWl2_1)
        (witnessNet.bias (1 : Fin 2).castSucc lcWl2_1) : ℝ) (-1) Xbin).Nonempty := by
    refine ⟨lcVal10, fun _ ↦ by dsimp only [lcVal10]; exact Optimization.isBinary_ite _, ?_⟩
    rw [lc_refThresholdHidden_wl2_1, lc_dot_wl2_1, lcVal10_coords.1, lcVal10_coords.2]; norm_num
  refine witnessNet.twoVarIneq_hidden_of_sSup_le 4 1 witnessInput 2 (ℓ := (1 : Fin 2))
    (by decide) lcWl2_0 lcWl2_1 (Or.inl rfl) (Or.inl rfl) Set.Subset.rfl
    (fun _ hx ↦ witnessNet.reachableLayer_subset_binary 4 1 witnessInput 2 0 hx) hFne ?_
  rw [lc_refThresholdHidden_wl2_0]
  have hle : twoVarIneqOpt (witnessNet.weight (1 : Fin 2).castSucc lcWl2_0)
      (witnessNet.weight (1 : Fin 2).castSucc lcWl2_1)
      (refThresholdHidden (witnessNet.weight (1 : Fin 2).castSucc lcWl2_1)
        (witnessNet.bias (1 : Fin 2).castSucc lcWl2_1) : ℝ) (-1) (-1) Xbin ≤ -1 := by
    refine (varFixOpt_le_iff _ (-1) hFne
      (bddAbove_twoVarIneqObjSet_of_box _ _ _ (-1) (-1) fun _ hx j ↦ (hx j).mem_Icc) _).mpr ?_
    rintro x ⟨hxbin, hfeas⟩
    rw [lc_refThresholdHidden_wl2_1, lc_dot_wl2_1] at hfeas
    rw [lc_dot_wl2_0]
    rcases hxbin lcW1_0 with h0 | h0 <;> rcases hxbin lcW1_1 with h1 | h1 <;>
      rw [h0, h1] at hfeas ⊢ <;> linarith
  linarith

end Witness

end Papers.arxiv_2510_01525

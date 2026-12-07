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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binarized Neural Networks and the Verification Problem

Formalization of the binarized neural network (BNN) architecture, forward propagation, threshold
constants, quantized perturbation domains, reachable hidden layers, and the $\varepsilon$-robustness
verification problem from `section1.tex`,
`section2.tex` (Section 2.1), and
`section3.tex` (reachable-set setup).

## Main declarations

- **Binary step activation**: `binaryStep`, `binaryStep_isBinary`, `binaryStep_eq_one_iff`,
  `binaryStep_eq_zero_iff`.
- **BNN model & `MLPSpec` bridge**: `BinarizedNetwork`, `BinarizedNetwork.layerAffine`,
  `BinarizedNetwork.evalLayer`, `BinarizedNetwork.eval`, `BinarizedNetwork.toMLPSpec`,
  `BinarizedNetwork.toParameters`, `BinarizedNetwork.evalLayer_eq_mlpSpec_evalPrefix`,
  `BinarizedNetwork.eval_eq_mlpSpec_realize`.
- **Linearization threshold constants**: `weightLB`, `weightUB`, `refThresholdInput`,
  `refThresholdHidden`, `two_mul_sum_sign_bounds`, `two_mul_dot_ge_refThresholdInput_iff`,
  `two_mul_dot_ge_refThresholdHidden_iff`.
- **Quantized input domain, norms & verification**: `quantizedBox`, `lpNorm`,
  `BinarizedNetwork.perturbedInputs`, `BinarizedNetwork.IsPredictedClass`,
  `BinarizedNetwork.IsEpsVerified`, `BinarizedNetwork.reachableLayer`,
  `BinarizedNetwork.verifObjSet`, `BinarizedNetwork.verifObj`,
  `BinarizedNetwork.isEpsVerified_iff_verifObj_nonpos`.
- **Non-degenerate witness**: `witnessNet`, `witnessInput`, `witnessNet_isPredictedClass`,
  `witnessNet_isEpsVerified_quarter`, `witnessNet_not_isEpsVerified_two`.

## Source correspondence

Corresponds to `section1.tex`,
`section2.tex`, and
`section3.tex` (`arXiv:2510.01525v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_01525

open Matrix
open scoped ENNReal

/-! ### Binary step activation -/

section BinaryStep

/-- Binary step activation $\mathbf{1}_{\mathbb{R}_+}(r)$, returning `1` if `0 ≤ r` and `0`
otherwise. -/
@[expose]
noncomputable def binaryStep (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else 0

lemma binaryStep_def (r : ℝ) : binaryStep r = if 0 ≤ r then 1 else 0 :=
  rfl

@[simp]
lemma binaryStep_nonneg {r : ℝ} (hr : 0 ≤ r) : binaryStep r = 1 := by
  simp [binaryStep_def, hr]

@[simp]
lemma binaryStep_neg {r : ℝ} (hr : r < 0) : binaryStep r = 0 := by
  simp [binaryStep_def, hr.not_ge]

/-- The output of `binaryStep` is always binary (`0` or `1`). -/
theorem binaryStep_isBinary (r : ℝ) : Optimization.IsBinary (binaryStep r) := by
  rw [binaryStep_def]
  exact Optimization.isBinary_ite (0 ≤ r)

lemma binaryStep_nonneg_val (r : ℝ) : 0 ≤ binaryStep r :=
  (binaryStep_isBinary r).nonneg

lemma binaryStep_le_one (r : ℝ) : binaryStep r ≤ 1 :=
  (binaryStep_isBinary r).le_one

@[simp, grind =]
theorem binaryStep_eq_one_iff (r : ℝ) : binaryStep r = 1 ↔ 0 ≤ r := by
  rw [binaryStep_def]
  split_ifs with hr <;> simp [hr]

@[simp, grind =]
theorem binaryStep_eq_zero_iff (r : ℝ) : binaryStep r = 0 ↔ r < 0 := by
  rw [binaryStep_def]
  split_ifs with hr
  · exact ⟨fun h ↦ by norm_num at h, fun hlt ↦ False.elim (not_le_of_gt hlt hr)⟩
  · exact ⟨fun _ ↦ lt_of_not_ge hr, fun _ ↦ rfl⟩

end BinaryStep

/-! ### Binarized neural network model and `MLPSpec` bridge -/

section NetworkModel

/-- A binarized neural network with `L` hidden layers (`0` is the input layer, `1, ..., L` are
hidden layers, and `L + 1` is the output layer), ternary weights `W^ℓ ∈ {-1, 0, 1}` represented
via `SignType`, and integer biases `b^ℓ ∈ ℤ`. -/
@[ext]
structure BinarizedNetwork (L : ℕ) where
  /-- Number of neurons `n^ℓ` in each layer `ℓ ∈ {0, ..., L + 1}`. -/
  width : Fin (L + 2) → ℕ
  /-- Weight matrix `W^{ℓ + 1} ∈ {-1, 0, 1}^{n^{ℓ + 1} × n^ℓ}` for `0 ≤ ℓ ≤ L`. -/
  weight : (ℓ : Fin (L + 1)) → Matrix (Fin (width ℓ.succ)) (Fin (width ℓ.castSucc)) SignType
  /-- Integer bias vector `b^{ℓ + 1} ∈ ℤ^{n^{ℓ + 1}}` for `0 ≤ ℓ ≤ L`. -/
  bias : (ℓ : Fin (L + 1)) → Fin (width ℓ.succ) → ℤ

namespace BinarizedNetwork

variable {L : ℕ}

/-- Layer pre-activation affine map `a^{ℓ + 1}(x) = W^{ℓ + 1}(2 x - 1) + b^{ℓ + 1}`. -/
@[expose]
noncomputable def layerAffine (net : BinarizedNetwork L) (ℓ : Fin (L + 1))
    (x : Fin (net.width ℓ.castSucc) → ℝ) : Fin (net.width ℓ.succ) → ℝ :=
  fun i ↦ ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) * (2 * x j - 1) + (net.bias ℓ i : ℝ)

lemma layerAffine_def (net : BinarizedNetwork L) (ℓ : Fin (L + 1))
    (x : Fin (net.width ℓ.castSucc) → ℝ) :
    net.layerAffine ℓ x =
      fun i ↦ ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) * (2 * x j - 1) + (net.bias ℓ i : ℝ) :=
  rfl

@[simp, grind =]
lemma layerAffine_apply (net : BinarizedNetwork L) (ℓ : Fin (L + 1))
    (x : Fin (net.width ℓ.castSucc) → ℝ) (i : Fin (net.width ℓ.succ)) :
    net.layerAffine ℓ x i =
      ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) * (2 * x j - 1) + (net.bias ℓ i : ℝ) :=
  rfl

/-- Recursive forward evaluation through input and hidden layers `0 ≤ ℓ ≤ L`. -/
@[expose]
noncomputable def evalLayer (net : BinarizedNetwork L) (x₀ : Fin (net.width 0) → ℝ) :
    (ℓ : Fin (L + 1)) → Fin (net.width ℓ.castSucc) → ℝ :=
  Fin.induction x₀ fun ℓ h i ↦ binaryStep (net.layerAffine ℓ.castSucc h i)

@[simp]
lemma evalLayer_zero (net : BinarizedNetwork L) (x₀ : Fin (net.width 0) → ℝ) :
    net.evalLayer x₀ 0 = x₀ :=
  show net.evalLayer x₀ 0 = x₀ from Fin.induction_zero ..

@[simp]
lemma evalLayer_succ (net : BinarizedNetwork L) (x₀ : Fin (net.width 0) → ℝ) (ℓ : Fin L) :
    net.evalLayer x₀ ℓ.succ =
      fun i ↦ binaryStep (net.layerAffine ℓ.castSucc (net.evalLayer x₀ ℓ.castSucc) i) :=
  show net.evalLayer x₀ ℓ.succ =
      fun i ↦ binaryStep (net.layerAffine ℓ.castSucc (net.evalLayer x₀ ℓ.castSucc) i) from
    Fin.induction_succ ..

/-- Every coordinate produced at a hidden layer `ℓ.succ` is binary (`0` or `1`). -/
theorem evalLayer_isBinary_succ (net : BinarizedNetwork L) (x₀ : Fin (net.width 0) → ℝ)
    (ℓ : Fin L) (i : Fin (net.width ℓ.succ.castSucc)) :
    Optimization.IsBinary (net.evalLayer x₀ ℓ.succ i) := by
  rw [BinarizedNetwork.evalLayer_succ net x₀ ℓ]
  exact binaryStep_isBinary _

/-- Every coordinate produced at any hidden layer `ℓ` with `1 ≤ ℓ.val` is binary (`0` or `1`). -/
theorem evalLayer_isBinary (net : BinarizedNetwork L) (x₀ : Fin (net.width 0) → ℝ)
    {ℓ : Fin (L + 1)} (hℓ : 1 ≤ ℓ.val) (i : Fin (net.width ℓ.castSucc)) :
    Optimization.IsBinary (net.evalLayer x₀ ℓ i) := by
  cases ℓ using Fin.cases with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hℓ)
  | succ ℓ' => exact net.evalLayer_isBinary_succ x₀ ℓ' i

/-- Output realization `f(x₀) = a^{L + 1}(x^L)` of the binarized neural network. -/
@[expose]
noncomputable def eval (net : BinarizedNetwork L) (x₀ : Fin (net.width 0) → ℝ) :
    Fin (net.width (Fin.last (L + 1))) → ℝ :=
  net.layerAffine (Fin.last L) (net.evalLayer x₀ (Fin.last L))

lemma eval_def (net : BinarizedNetwork L) (x₀ : Fin (net.width 0) → ℝ) :
    net.eval x₀ = net.layerAffine (Fin.last L) (net.evalLayer x₀ (Fin.last L)) :=
  rfl

@[simp, grind =]
lemma eval_apply (net : BinarizedNetwork L) (x₀ : Fin (net.width 0) → ℝ)
    (t : Fin (net.width (Fin.last (L + 1)))) :
    net.eval x₀ t = net.layerAffine (Fin.last L) (net.evalLayer x₀ (Fin.last L)) t :=
  rfl

/-- Canonical `TauCeti.Neuromanifold.MLPSpec` underlying a binarized neural network. -/
@[expose]
noncomputable def toMLPSpec (net : BinarizedNetwork L) :
    TauCeti.Neuromanifold.MLPSpec ℝ (L + 1) where
  width := net.width
  activation _ := binaryStep

/-- Affine `MLPSpec` parameters corresponding to `net` under the `2x - 1` encoding. -/
@[expose]
noncomputable def toParameters (net : BinarizedNetwork L) : net.toMLPSpec.Parameters :=
  fun ℓ ↦ (2 • (net.weight ℓ).map (fun s ↦ ((s : ℤ) : ℝ)),
    fun i ↦ (net.bias ℓ i : ℝ) - ∑ j, ((net.weight ℓ i j : ℤ) : ℝ))

private lemma toParameters_affine_eq (net : BinarizedNetwork L) (ℓ : Fin (L + 1))
    (x : Fin (net.width ℓ.castSucc) → ℝ) (i : Fin (net.width ℓ.succ)) :
    ((net.toParameters ℓ).1 *ᵥ x) i + (net.toParameters ℓ).2 i = net.layerAffine ℓ x i := by
  have hdot :
      ((net.toParameters ℓ).1 *ᵥ x) i = ∑ j, 2 * ((net.weight ℓ i j : ℤ) : ℝ) * x j := by
    dsimp only [toParameters, toMLPSpec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [nsmul_eq_mul]
  have hbias :
      (net.toParameters ℓ).2 i = (net.bias ℓ i : ℝ) - ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) :=
    rfl
  rw [hdot, hbias, layerAffine_apply]
  have hsum :
      ∑ j, 2 * ((net.weight ℓ i j : ℤ) : ℝ) * x j - ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) =
        ∑ j, ((net.weight ℓ i j : ℤ) : ℝ) * (2 * x j - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Forward evaluation of hidden layers agrees with `MLPSpec.evalPrefix` on `toMLPSpec`. -/
theorem evalLayer_eq_mlpSpec_evalPrefix (net : BinarizedNetwork L)
    (x₀ : Fin (net.width 0) → ℝ) (ℓ : Fin (L + 1)) :
    net.evalLayer x₀ ℓ = net.toMLPSpec.evalPrefix net.toParameters x₀ ℓ.castSucc := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [evalLayer_zero]
    exact (net.toMLPSpec.evalPrefix_zero net.toParameters x₀).symm
  | succ ℓ ih =>
    rw [evalLayer_succ]
    refine Eq.trans ?_
      (TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ net.toMLPSpec net.toParameters x₀
        ℓ.castSucc).symm
    funext i
    rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc]
    change binaryStep (net.layerAffine ℓ.castSucc (net.evalLayer x₀ ℓ.castSucc) i) =
      binaryStep (((net.toParameters ℓ.castSucc).1 *ᵥ
        net.toMLPSpec.evalPrefix net.toParameters x₀ ℓ.castSucc.castSucc) i +
        (net.toParameters ℓ.castSucc).2 i)
    rw [← ih, toParameters_affine_eq]

/-- Network output `eval` agrees with `MLPSpec.realize` on `toMLPSpec`. -/
theorem eval_eq_mlpSpec_realize (net : BinarizedNetwork L) (x₀ : Fin (net.width 0) → ℝ) :
    net.eval x₀ = net.toMLPSpec.realize net.toParameters x₀ := by
  rw [eval_def]
  refine Eq.trans ?_
    (TauCeti.Neuromanifold.MLPSpec.realize_succ net.toMLPSpec net.toParameters x₀).symm
  funext i
  change net.layerAffine (Fin.last L) (net.evalLayer x₀ (Fin.last L)) i =
    ((net.toParameters (Fin.last L)).1 *ᵥ
      net.toMLPSpec.evalPrefix net.toParameters x₀ (Fin.last L).castSucc) i +
      (net.toParameters (Fin.last L)).2 i
  rw [← net.evalLayer_eq_mlpSpec_evalPrefix x₀ (Fin.last L), toParameters_affine_eq]

end BinarizedNetwork

end NetworkModel

/-! ### Linearization threshold constants -/

section Constants

/-- Lower bound $\mathrm{LB}_i^\ell = \sum_j (w_j - |w_j|)$ on $2 \sum_j w_j x_j$ over
`x ∈ [0, 1]^n`. -/
@[expose]
def weightLB {n : ℕ} (w : Fin n → SignType) : ℤ :=
  ∑ j, ((w j : ℤ) - |(w j : ℤ)|)

/-- Upper bound $\mathrm{UB}_i^\ell = \sum_j (w_j + |w_j|)$ on $2 \sum_j w_j x_j$ over
`x ∈ [0, 1]^n`. -/
@[expose]
def weightUB {n : ℕ} (w : Fin n → SignType) : ℤ :=
  ∑ j, ((w j : ℤ) + |(w j : ℤ)|)

/-- Reference threshold $R_i^1$ for an input-layer neuron with quantization denominator `q`. -/
@[expose]
noncomputable def refThresholdInput {n : ℕ} (q : ℕ) (w : Fin n → SignType) (b : ℤ) : ℝ :=
  (2 / (q : ℝ)) * (Int.ceil (((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2) : ℝ) -
    1 / (q : ℝ)

/-- Integer reference threshold $R_i^\ell$ for a hidden-layer neuron (`ℓ ≥ 2`). -/
@[expose]
def refThresholdHidden {n : ℕ} (w : Fin n → SignType) (b : ℤ) : ℤ :=
  2 * Int.ceil (((∑ j, ((w j : ℤ) : ℚ)) - (b : ℚ)) / 2) - 1

lemma weightLB_def {n : ℕ} (w : Fin n → SignType) :
    weightLB w = ∑ j, ((w j : ℤ) - |(w j : ℤ)|) :=
  rfl

lemma weightUB_def {n : ℕ} (w : Fin n → SignType) :
    weightUB w = ∑ j, ((w j : ℤ) + |(w j : ℤ)|) :=
  rfl

lemma refThresholdInput_def {n : ℕ} (q : ℕ) (w : Fin n → SignType) (b : ℤ) :
    refThresholdInput q w b =
      (2 / (q : ℝ)) *
          (Int.ceil (((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2) : ℝ) -
        1 / (q : ℝ) :=
  rfl

lemma refThresholdHidden_def {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    refThresholdHidden w b = 2 * Int.ceil (((∑ j, ((w j : ℤ) : ℚ)) - (b : ℚ)) / 2) - 1 :=
  rfl

/-- `weightLB w` is always an even integer. -/
theorem even_weightLB {n : ℕ} (w : Fin n → SignType) : Even (weightLB w) := by
  rw [weightLB_def]
  refine Finset.sum_induction _ (fun z ↦ Even z) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩ ?_
  intro j _
  cases w j with
  | zero => simp
  | neg => exact ⟨-1, by norm_num⟩
  | pos => simp

/-- `weightUB w` is always an even integer. -/
theorem even_weightUB {n : ℕ} (w : Fin n → SignType) : Even (weightUB w) := by
  rw [weightUB_def]
  refine Finset.sum_induction _ (fun z ↦ Even z) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩ ?_
  intro j _
  cases w j with
  | zero => simp
  | neg => simp
  | pos => exact ⟨1, by norm_num⟩

/-- `refThresholdHidden w b` is always an odd integer. -/
theorem odd_refThresholdHidden {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    Odd (refThresholdHidden w b) := by
  rw [refThresholdHidden_def]
  exact ⟨Int.ceil (((∑ j, ((w j : ℤ) : ℚ)) - (b : ℚ)) / 2) - 1, by ring⟩

lemma weightLB_nonpos {n : ℕ} (w : Fin n → SignType) : weightLB w ≤ 0 :=
  Finset.sum_nonpos fun _ _ ↦ sub_nonpos.mpr (le_abs_self _)

lemma weightUB_nonneg {n : ℕ} (w : Fin n → SignType) : 0 ≤ weightUB w :=
  Finset.sum_nonneg fun j _ ↦ by linarith [neg_abs_le ((w j : ℤ))]

lemma weightLB_le_weightUB {n : ℕ} (w : Fin n → SignType) : weightLB w ≤ weightUB w :=
  (weightLB_nonpos w).trans (weightUB_nonneg w)

/-- Box bounds on $2 \sum_j w_j x_j$ for `x ∈ [0, 1]^n`. -/
theorem two_mul_sum_sign_bounds {n : ℕ} (w : Fin n → SignType) {x : Fin n → ℝ}
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    (weightLB w : ℝ) ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x j ∧
      2 * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ (weightUB w : ℝ) := by
  rw [weightLB_def, weightUB_def, Finset.mul_sum]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun j _ ↦ ?_
  · obtain ⟨hx0, hx1⟩ := hx j
    cases w j with
    | zero => simp
    | neg => simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one, abs_neg, abs_one]; linarith
    | pos => simp only [SignType.pos_eq_one, SignType.coe_one, abs_one]; linarith
  · obtain ⟨hx0, hx1⟩ := hx j
    cases w j with
    | zero => simp
    | neg => simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one, abs_neg, abs_one]; linarith
    | pos => simp only [SignType.pos_eq_one, SignType.coe_one, abs_one]; linarith

/-- Real cast of `refThresholdHidden` equals `refThresholdInput 1 w b`. -/
theorem refThresholdHidden_coe_real {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    (refThresholdHidden w b : ℝ) = refThresholdInput 1 w b := by
  let rQ : ℚ := ((∑ j, ((w j : ℤ) : ℚ)) - (b : ℚ)) / 2
  let rR : ℝ := ((1 : ℕ) : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ)) / 2
  have hrQR : (rQ : ℝ) = rR := by
    simp only [rQ, rR, Rat.cast_div, Rat.cast_sub, Rat.cast_sum, Rat.cast_intCast, Rat.cast_ofNat,
      Nat.cast_one, one_mul]
  have hceil :
      Int.ceil rQ = Int.ceil rR := by
    refine Eq.symm (Int.ceil_eq_iff.mpr ⟨?_, ?_⟩)
    · rw [← hrQR]
      exact_mod_cast (by linarith [Int.ceil_lt_add_one rQ] : (Int.ceil rQ : ℚ) - 1 < rQ)
    · rw [← hrQR]
      exact_mod_cast Int.le_ceil rQ
  rw [refThresholdHidden_def, refThresholdInput_def]
  change ((2 * Int.ceil rQ - 1 : ℤ) : ℝ) =
    (2 / ((1 : ℕ) : ℝ)) * (Int.ceil rR : ℝ) - 1 / ((1 : ℕ) : ℝ)
  rw [hceil]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Nat.cast_one]
  ring

/-- When `0 < q`, multiplying `refThresholdInput q w b` by `q` yields an odd integer. -/
theorem refThresholdInput_mul_q_int {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) (b : ℤ) :
    (q : ℝ) * refThresholdInput q w b =
      ((2 * Int.ceil (((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2) - 1 : ℤ) : ℝ) := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [refThresholdInput_def]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  field_simp

private lemma two_mul_dot_ge_iff_aux {n : ℕ} (w : Fin n → SignType) (b : ℤ) (x : Fin n → ℝ) :
    (∑ j, ((w j : ℤ) : ℝ)) - (b : ℝ) ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x j ↔
      0 ≤ ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) := by
  have hsum :
      ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) =
        2 * ∑ j, ((w j : ℤ) : ℝ) * x j - ∑ j, ((w j : ℤ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Equivalence between `refThresholdInput q w b ≤ 2 * ∑ w_j x_j` and nonnegativity of the input
neuron's pre-activation on `q`-quantized inputs (`0 < q` and `q * x_j ∈ ℤ`). -/
theorem two_mul_dot_ge_refThresholdInput_iff {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType)
    (b : ℤ) {x : Fin n → ℝ} (hx : ∀ j, ∃ k : ℤ, (k : ℝ) = (q : ℝ) * x j) :
    refThresholdInput q w b ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x j ↔
      0 ≤ ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) := by
  choose y hy using hx
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let Y : ℤ := ∑ j, (w j : ℤ) * y j
  have hY : (Y : ℝ) = (q : ℝ) * ∑ j, ((w j : ℤ) : ℝ) * x j := by
    simp only [Y, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hy j]
    ring
  let m : ℤ := Int.ceil (((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2)
  have hLHS : (q : ℝ) * refThresholdInput q w b = ((2 * m - 1 : ℤ) : ℝ) :=
    refThresholdInput_mul_q_int hq w b
  have h1 :
      refThresholdInput q w b ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x j ↔
        ((2 * m - 1 : ℤ) : ℝ) ≤ ((2 * Y : ℤ) : ℝ) := by
    rw [← mul_le_mul_iff_right₀ hqpos, hLHS]
    have hRHS : (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x j) = ((2 * Y : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_ofNat, hY]
      ring
    rw [hRHS]
  have h2 : ((2 * m - 1 : ℤ) : ℝ) ≤ ((2 * Y : ℤ) : ℝ) ↔ m ≤ Y := by
    rw [Int.cast_le]
    omega
  have h3 : m ≤ Y ↔ ((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2 ≤ (Y : ℝ) :=
    Int.ceil_le
  have h4 :
      ((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2 ≤ (Y : ℝ) ↔
        (∑ j, ((w j : ℤ) : ℝ)) - (b : ℝ) ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x j := by
    rw [hY]
    constructor
    · intro h
      have hmul : (q : ℝ) * ((∑ j, ((w j : ℤ) : ℝ)) - (b : ℝ)) ≤
          (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x j) := by linarith
      exact (mul_le_mul_iff_right₀ hqpos).mp hmul
    · intro h
      have hmul : (q : ℝ) * ((∑ j, ((w j : ℤ) : ℝ)) - (b : ℝ)) ≤
          (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x j) :=
        (mul_le_mul_iff_right₀ hqpos).mpr h
      linarith
  exact h1.trans (h2.trans (h3.trans (h4.trans (two_mul_dot_ge_iff_aux w b x))))

/-- Strict-failure counterpart of `two_mul_dot_ge_refThresholdInput_iff` for `q`-quantized inputs:
`2 * ∑ w_j x_j ≤ refThresholdInput q w b - 1 / q ↔ ∑ w_j (2 x_j - 1) + b < 0`. -/
theorem two_mul_dot_le_refThresholdInput_sub_iff {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType)
    (b : ℤ) {x : Fin n → ℝ} (hx : ∀ j, ∃ k : ℤ, (k : ℝ) = (q : ℝ) * x j) :
    2 * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ refThresholdInput q w b - 1 / (q : ℝ) ↔
      ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) < 0 := by
  choose y hy using hx
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let Y : ℤ := ∑ j, (w j : ℤ) * y j
  have hY : (Y : ℝ) = (q : ℝ) * ∑ j, ((w j : ℤ) : ℝ) * x j := by
    simp only [Y, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hy j]
    ring
  let m : ℤ := Int.ceil (((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2)
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hRHS : (q : ℝ) * (refThresholdInput q w b - 1 / (q : ℝ)) = ((2 * m - 2 : ℤ) : ℝ) := by
    rw [mul_sub, refThresholdInput_mul_q_int hq w b, mul_one_div_cancel hqne]
    change ((2 * m - 1 : ℤ) : ℝ) - 1 = ((2 * m - 2 : ℤ) : ℝ)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    ring
  have h1 :
      2 * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ refThresholdInput q w b - 1 / (q : ℝ) ↔
        ((2 * Y : ℤ) : ℝ) ≤ ((2 * m - 2 : ℤ) : ℝ) := by
    rw [← mul_le_mul_iff_right₀ hqpos, hRHS]
    have hLHS : (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x j) = ((2 * Y : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_ofNat, hY]
      ring
    rw [hLHS]
  have h2 : ((2 * Y : ℤ) : ℝ) ≤ ((2 * m - 2 : ℤ) : ℝ) ↔ Y < m := by
    rw [Int.cast_le]
    omega
  have h3 : Y < m ↔ (Y : ℝ) < ((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2 :=
    Int.lt_ceil
  have h4 :
      (Y : ℝ) < ((q : ℝ) * (∑ j, ((w j : ℤ) : ℝ) - (b : ℝ))) / 2 ↔
        2 * ∑ j, ((w j : ℤ) : ℝ) * x j < (∑ j, ((w j : ℤ) : ℝ)) - (b : ℝ) := by
    rw [hY]
    constructor
    · intro h
      have hmul : (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x j) <
          (q : ℝ) * ((∑ j, ((w j : ℤ) : ℝ)) - (b : ℝ)) := by linarith
      exact (mul_lt_mul_iff_right₀ hqpos).mp hmul
    · intro h
      have hmul : (q : ℝ) * (2 * ∑ j, ((w j : ℤ) : ℝ) * x j) <
          (q : ℝ) * ((∑ j, ((w j : ℤ) : ℝ)) - (b : ℝ)) :=
        (mul_lt_mul_iff_right₀ hqpos).mpr h
      linarith
  have h5 :
      2 * ∑ j, ((w j : ℤ) : ℝ) * x j < (∑ j, ((w j : ℤ) : ℝ)) - (b : ℝ) ↔
        ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) < 0 := by
    rw [← not_le, ← not_le, two_mul_dot_ge_iff_aux w b x]
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Equivalence between `refThresholdHidden w b ≤ 2 * ∑ w_j x_j` and nonnegativity of a hidden
neuron's pre-activation on binary inputs `x_j ∈ {0, 1}`. -/
theorem two_mul_dot_ge_refThresholdHidden_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ)
    {x : Fin n → ℝ} (hx : ∀ j, Optimization.IsBinary (x j)) :
    (refThresholdHidden w b : ℝ) ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x j ↔
      0 ≤ ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) := by
  rw [refThresholdHidden_coe_real]
  refine two_mul_dot_ge_refThresholdInput_iff Nat.one_pos w b fun j ↦ ?_
  rcases hx j with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h1]⟩

/-- Strict-failure counterpart of `two_mul_dot_ge_refThresholdHidden_iff` on binary inputs
`x_j ∈ {0, 1}`. -/
theorem two_mul_dot_le_refThresholdHidden_sub_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ)
    {x : Fin n → ℝ} (hx : ∀ j, Optimization.IsBinary (x j)) :
    2 * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ (refThresholdHidden w b : ℝ) - 1 ↔
      ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) < 0 := by
  have h := two_mul_dot_le_refThresholdInput_sub_iff Nat.one_pos w b (x := x) fun j ↦ ?_
  · norm_num only [Nat.cast_one, div_one] at h
    rwa [refThresholdHidden_coe_real]
  · rcases hx j with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩

end Constants

/-! ### Quantized input domain, `PiLp` norms, perturbation ball, and verification -/

section Verification

/-- Quantized input domain $\frac{1}{q}\mathbb{Z}_+^n \cap [0, 1]^n$. -/
@[expose]
def quantizedBox (n q : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∀ j, ∃ k : ℕ, (k : ℝ) = (q : ℝ) * x j}

lemma quantizedBox_def (n q : ℕ) :
    quantizedBox n q =
      {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∀ j, ∃ k : ℕ, (k : ℝ) = (q : ℝ) * x j} :=
  rfl

@[simp, grind =]
lemma mem_quantizedBox_iff {n q : ℕ} {x : Fin n → ℝ} :
    x ∈ quantizedBox n q ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∀ j, ∃ k : ℕ, (k : ℝ) = (q : ℝ) * x j :=
  Iff.rfl

/-- Explicit fraction representation of `quantizedBox n q` when `0 < q`. -/
theorem mem_quantizedBox_iff_div {n q : ℕ} (hq : 0 < q) {x : Fin n → ℝ} :
    x ∈ quantizedBox n q ↔ ∀ j, ∃ k : ℕ, k ≤ q ∧ x j = (k : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  constructor
  · rintro ⟨hb, hqmul⟩ j
    obtain ⟨k, hk⟩ := hqmul j
    refine ⟨k, ?_, ?_⟩
    · have hk_le : (k : ℝ) ≤ (q : ℝ) := by
        calc (k : ℝ) = (q : ℝ) * x j := hk
          _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left (hb j).2 hqpos.le
          _ = (q : ℝ) := mul_one _
      exact Nat.cast_le.mp hk_le
    · rw [hk, mul_comm, mul_div_cancel_right₀ _ hqne]
  · intro hex
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨k, hkq, hxk⟩ := hex j
      rw [hxk]
      exact ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hkq) hqpos.le⟩
    · obtain ⟨k, _, hxk⟩ := hex j
      exact ⟨k, by rw [hxk, mul_div_cancel₀ _ hqne]⟩

/-- For `0 < q`, `quantizedBox n q` is finite. -/
theorem quantizedBox_finite (n : ℕ) {q : ℕ} (hq : 0 < q) : (quantizedBox n q).Finite := by
  have hsub :
      quantizedBox n q ⊆
        Set.range (fun f : Fin n → Fin (q + 1) ↦ fun j ↦ ((f j : ℕ) : ℝ) / (q : ℝ)) := by
    intro x hx
    have hex := (mem_quantizedBox_iff_div hq).mp hx
    choose k hk using hex
    refine ⟨fun j ↦ ⟨k j, Nat.lt_succ_of_le (hk j).1⟩, ?_⟩
    funext j
    exact (hk j).2.symm
  exact (Set.finite_range _).subset hsub

/-- Every binary vector `{0, 1}^n` belongs to `quantizedBox n q` when `0 < q`. -/
theorem binary_mem_quantizedBox {n q : ℕ} (hq : 0 < q) {x : Fin n → ℝ}
    (hx : ∀ j, Optimization.IsBinary (x j)) : x ∈ quantizedBox n q := by
  refine (mem_quantizedBox_iff_div hq).mpr fun j ↦ ?_
  rcases hx j with h0 | h1
  · exact ⟨0, Nat.zero_le q, by simp [h0]⟩
  · exact ⟨q, le_rfl, by simp [h1, Nat.cast_ne_zero.mpr hq.ne']⟩

/-- The zero vector belongs to `quantizedBox n q` for all `n, q`. -/
lemma zero_mem_quantizedBox (n q : ℕ) : (0 : Fin n → ℝ) ∈ quantizedBox n q :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨0, by simp⟩⟩

lemma quantizedBox_nonempty (n q : ℕ) : (quantizedBox n q).Nonempty :=
  ⟨0, zero_mem_quantizedBox n q⟩

/-- Standard $\ell_p$ norm on `Fin n → ℝ`, backed by Mathlib's `PiLp`. -/
@[expose]
noncomputable def lpNorm {n : ℕ} (p : ENNReal) (x : Fin n → ℝ) : ℝ :=
  ‖(WithLp.equiv p (Fin n → ℝ)).symm x‖

lemma lpNorm_def {n : ℕ} (p : ENNReal) (x : Fin n → ℝ) :
    lpNorm p x = ‖(WithLp.equiv p (Fin n → ℝ)).symm x‖ :=
  rfl

/-- `lpNorm p x` is nonnegative for every `p : ℝ≥0∞` and `x : Fin n → ℝ`. -/
theorem lpNorm_nonneg {n : ℕ} (p : ENNReal) (x : Fin n → ℝ) : 0 ≤ lpNorm p x := by
  rw [lpNorm_def, WithLp.equiv_symm_apply]
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]
    exact Nat.cast_nonneg _
  · rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [PiLp.norm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- `lpNorm p 0 = 0` for every `p : ℝ≥0∞`. -/
@[simp]
theorem lpNorm_zero {n : ℕ} (p : ENNReal) : lpNorm p (0 : Fin n → ℝ) = 0 := by
  rw [lpNorm_def, WithLp.equiv_symm_apply]
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]
    simp
  · rw [PiLp.norm_eq_ciSup]
    simp
  · rw [PiLp.norm_eq_sum hp]
    have hinv : p.toReal⁻¹ ≠ 0 := inv_ne_zero hp.ne'
    simp [Real.zero_rpow hp.ne', Real.zero_rpow hinv]

/-- $\ell_1$ norm formula `lpNorm 1 x = ∑ j, |x j|`. -/
theorem lpNorm_one_eq {n : ℕ} (x : Fin n → ℝ) : lpNorm 1 x = ∑ j, |x j| := by
  rw [lpNorm_def, WithLp.equiv_symm_apply, PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs]

/-- $\ell_2$ norm formula `lpNorm 2 x = √(∑ j, (x j) ^ 2)`. -/
theorem lpNorm_two_eq {n : ℕ} (x : Fin n → ℝ) : lpNorm 2 x = √(∑ j, x j ^ 2) := by
  rw [lpNorm_def, WithLp.equiv_symm_apply, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

/-- $\ell_\infty$ norm formula `lpNorm ⊤ x = ⨆ j, |x j|`. -/
theorem lpNorm_top_eq {n : ℕ} (x : Fin n → ℝ) : lpNorm ⊤ x = ⨆ j, |x j| := by
  rw [lpNorm_def, WithLp.equiv_symm_apply, PiLp.norm_eq_ciSup]
  refine congrArg iSup (funext fun j ↦ ?_)
  rw [PiLp.toLp_apply, Real.norm_eq_abs]

namespace BinarizedNetwork

variable {L : ℕ}

/-- Perturbed input set $X^0 = \{x^0 \in \frac{1}{q}\mathbb{Z}_+^{n^0} \cap [0,1]^{n^0} :
\|x^0 - \bar{x}\|_p \le \varepsilon\}$. -/
@[expose]
noncomputable def perturbedInputs (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) : Set (Fin (net.width 0) → ℝ) :=
  {x ∈ quantizedBox (net.width 0) q | lpNorm p (x - xbar) ≤ ε}

lemma perturbedInputs_def (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    net.perturbedInputs q p xbar ε =
      {x ∈ quantizedBox (net.width 0) q | lpNorm p (x - xbar) ≤ ε} :=
  rfl

@[simp, grind =]
lemma mem_perturbedInputs_iff (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (x : Fin (net.width 0) → ℝ) :
    x ∈ net.perturbedInputs q p xbar ε ↔
      x ∈ quantizedBox (net.width 0) q ∧ lpNorm p (x - xbar) ≤ ε :=
  by rfl

/-- `perturbedInputs` is finite when `0 < q`. -/
theorem perturbedInputs_finite (net : BinarizedNetwork L) {q : ℕ} (hq : 0 < q) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    (net.perturbedInputs q p xbar ε).Finite :=
  (quantizedBox_finite (net.width 0) hq).subset fun _ hx ↦ hx.1

/-- The nominal input `xbar` belongs to `perturbedInputs` whenever it is quantized and `0 ≤ ε`. -/
theorem mem_perturbedInputs_self (net : BinarizedNetwork L) {q : ℕ} (p : ENNReal)
    {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q) {ε : ℝ}
    (hε : 0 ≤ ε) :
    xbar ∈ net.perturbedInputs q p xbar ε :=
  ⟨hxbar, by simpa only [sub_self, lpNorm_zero] using hε⟩

/-- `perturbedInputs` is monotone in the perturbation radius `ε`. -/
theorem perturbedInputs_mono (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    net.perturbedInputs q p xbar ε₁ ⊆ net.perturbedInputs q p xbar ε₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans hε⟩

/-- Class `tbar` is a predicted class for `xbar`, i.e., `f_t(xbar) ≤ f_{tbar}(xbar)` for all
classes `t`. -/
@[expose]
def IsPredictedClass (net : BinarizedNetwork L) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 1)))) : Prop :=
  ∀ t, net.eval xbar t ≤ net.eval xbar tbar

lemma isPredictedClass_def (net : BinarizedNetwork L) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 1)))) :
    net.IsPredictedClass xbar tbar = (∀ t, net.eval xbar t ≤ net.eval xbar tbar) :=
  rfl

@[simp, grind =]
lemma isPredictedClass_iff (net : BinarizedNetwork L) (xbar : Fin (net.width 0) → ℝ)
    (tbar : Fin (net.width (Fin.last (L + 1)))) :
    net.IsPredictedClass xbar tbar ↔ ∀ t, net.eval xbar t ≤ net.eval xbar tbar :=
  by rfl

/-- `xbar` is `ε`-verified for class `tbar` under $\ell_p$ perturbations of radius `ε` over
`q`-quantized inputs. -/
@[expose]
def IsEpsVerified (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1)))) (ε : ℝ) : Prop :=
  ∀ x ∈ net.perturbedInputs q p xbar ε, ∀ t, t ≠ tbar → net.eval x t ≤ net.eval x tbar

lemma isEpsVerified_def (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1)))) (ε : ℝ) :
    net.IsEpsVerified q p xbar tbar ε =
      (∀ x ∈ net.perturbedInputs q p xbar ε, ∀ t, t ≠ tbar → net.eval x t ≤ net.eval x tbar) :=
  rfl

@[simp, grind =]
lemma isEpsVerified_iff (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1)))) (ε : ℝ) :
    net.IsEpsVerified q p xbar tbar ε ↔
      ∀ x ∈ net.perturbedInputs q p xbar ε, ∀ t, t ≠ tbar → net.eval x t ≤ net.eval x tbar :=
  by rfl

/-- `IsEpsVerified` is antitone in the perturbation radius `ε`. -/
theorem isEpsVerified_mono (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1))))
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (h : net.IsEpsVerified q p xbar tbar ε₂) :
    net.IsEpsVerified q p xbar tbar ε₁ :=
  fun x hx t ht ↦ h x (net.perturbedInputs_mono q p xbar hε hx) t ht

/-- Recursive reachable vector sets $X^\ell$ for `0 ≤ ℓ ≤ L`. -/
@[expose]
noncomputable def reachableLayer (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.castSucc) → ℝ) :=
  Fin.induction (net.perturbedInputs q p xbar ε) fun ℓ S ↦
    (fun x i ↦ binaryStep (net.layerAffine ℓ.castSucc x i)) '' S

@[simp]
lemma reachableLayer_zero (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    net.reachableLayer q p xbar ε 0 = net.perturbedInputs q p xbar ε :=
  show net.reachableLayer q p xbar ε 0 = net.perturbedInputs q p xbar ε from
    Fin.induction_zero ..

@[simp]
lemma reachableLayer_succ (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (ℓ : Fin L) :
    net.reachableLayer q p xbar ε ℓ.succ =
      (fun x i ↦ binaryStep (net.layerAffine ℓ.castSucc x i)) ''
        net.reachableLayer q p xbar ε ℓ.castSucc :=
  show net.reachableLayer q p xbar ε ℓ.succ =
      (fun x i ↦ binaryStep (net.layerAffine ℓ.castSucc x i)) ''
        net.reachableLayer q p xbar ε ℓ.castSucc from
    Fin.induction_succ ..

/-- Characterization of `reachableLayer` as the image of `perturbedInputs` under `evalLayer`. -/
theorem mem_reachableLayer_iff_exists_input (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (ℓ : Fin (L + 1))
    (y : Fin (net.width ℓ.castSucc) → ℝ) :
    y ∈ net.reachableLayer q p xbar ε ℓ ↔
      ∃ x₀ ∈ net.perturbedInputs q p xbar ε, net.evalLayer x₀ ℓ = y := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [reachableLayer_zero]
    constructor
    · intro hy
      exact ⟨y, hy, evalLayer_zero net y⟩
    · rintro ⟨x₀, hx₀, rfl⟩
      rwa [evalLayer_zero]
  | succ ℓ ih =>
    rw [reachableLayer_succ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x₀, hx₀, rfl⟩ := (ih x).mp hx
      exact ⟨x₀, hx₀, (net.evalLayer_succ x₀ ℓ).symm⟩
    · rintro ⟨x₀, hx₀, rfl⟩
      refine ⟨net.evalLayer x₀ ℓ.castSucc, (ih _).mpr ⟨x₀, hx₀, rfl⟩, ?_⟩
      exact (net.evalLayer_succ x₀ ℓ).symm

/-- Every perturbed input yields a reachable vector at every layer `ℓ`. -/
theorem evalLayer_mem_reachableLayer (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) {x₀ : Fin (net.width 0) → ℝ}
    (hx₀ : x₀ ∈ net.perturbedInputs q p xbar ε) (ℓ : Fin (L + 1)) :
    net.evalLayer x₀ ℓ ∈ net.reachableLayer q p xbar ε ℓ :=
  (net.mem_reachableLayer_iff_exists_input q p xbar ε ℓ _).mpr ⟨x₀, hx₀, rfl⟩

/-- Every hidden-layer reachable set `reachableLayer ... ℓ.succ` consists of binary vectors. -/
theorem reachableLayer_subset_binary (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (ℓ : Fin L) :
    net.reachableLayer q p xbar ε ℓ.succ ⊆ {x | ∀ i, Optimization.IsBinary (x i)} := by
  intro y hy i
  obtain ⟨x₀, _, rfl⟩ := (net.mem_reachableLayer_iff_exists_input q p xbar ε ℓ.succ y).mp hy
  exact net.evalLayer_isBinary_succ x₀ ℓ i

/-- Every `reachableLayer` is finite when `0 < q`. -/
theorem reachableLayer_finite (net : BinarizedNetwork L) {q : ℕ} (hq : 0 < q) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (ℓ : Fin (L + 1)) :
    (net.reachableLayer q p xbar ε ℓ).Finite := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [reachableLayer_zero]
    exact net.perturbedInputs_finite hq p xbar ε
  | succ ℓ ih =>
    rw [reachableLayer_succ]
    exact ih.image _

/-- Every `reachableLayer` is nonempty whenever `xbar ∈ quantizedBox` and `0 ≤ ε`. -/
theorem reachableLayer_nonempty (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q) {ε : ℝ}
    (hε : 0 ≤ ε) (ℓ : Fin (L + 1)) :
    (net.reachableLayer q p xbar ε ℓ).Nonempty := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [reachableLayer_zero]
    exact ⟨xbar, net.mem_perturbedInputs_self p hxbar hε⟩
  | succ ℓ ih =>
    rw [reachableLayer_succ]
    exact ih.image _

/-- Characterization of `IsEpsVerified` via the final hidden reachable set `X^L`. -/
theorem isEpsVerified_iff_forall_mem_reachableLayer_last (net : BinarizedNetwork L) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1))))
    (ε : ℝ) :
    net.IsEpsVerified q p xbar tbar ε ↔
      ∀ xL ∈ net.reachableLayer q p xbar ε (Fin.last L), ∀ t, t ≠ tbar →
        net.layerAffine (Fin.last L) xL t ≤ net.layerAffine (Fin.last L) xL tbar := by
  constructor
  · intro h xL hxL t ht
    obtain ⟨x₀, hx₀, rfl⟩ :=
      (net.mem_reachableLayer_iff_exists_input q p xbar ε (Fin.last L) xL).mp hxL
    exact h x₀ hx₀ t ht
  · intro h x₀ hx₀ t ht
    exact h _ (net.evalLayer_mem_reachableLayer q p xbar ε hx₀ (Fin.last L)) t ht

/-- Objective-value set $\{f_t(x^0) - f_{\bar{t}}(x^0) : x^0 \in X^0,\ t \ne \bar{t}\}$ for the
BNN verification problem. -/
@[expose]
noncomputable def verifObjSet (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1))))
    (ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ x ∈ net.perturbedInputs q p xbar ε,
    ∃ t : Fin (net.width (Fin.last (L + 1))), t ≠ tbar ∧ r = net.eval x t - net.eval x tbar}

lemma verifObjSet_def (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1)))) (ε : ℝ) :
    net.verifObjSet q p xbar tbar ε =
      {r : ℝ | ∃ x ∈ net.perturbedInputs q p xbar ε,
        ∃ t : Fin (net.width (Fin.last (L + 1))), t ≠ tbar ∧ r = net.eval x t - net.eval x tbar} :=
  rfl

@[simp, grind =]
lemma mem_verifObjSet_iff (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1)))) (ε r : ℝ) :
    r ∈ net.verifObjSet q p xbar tbar ε ↔
      ∃ x ∈ net.perturbedInputs q p xbar ε,
        ∃ t : Fin (net.width (Fin.last (L + 1))), t ≠ tbar ∧ r = net.eval x t - net.eval x tbar :=
  by rfl

/-- `verifObjSet` is finite when `0 < q`. -/
theorem verifObjSet_finite (net : BinarizedNetwork L) {q : ℕ} (hq : 0 < q) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1)))) (ε : ℝ) :
    (net.verifObjSet q p xbar tbar ε).Finite := by
  have hunion :
      (⋃ x ∈ net.perturbedInputs q p xbar ε,
        Set.range (fun t ↦ net.eval x t - net.eval x tbar)).Finite :=
    (net.perturbedInputs_finite hq p xbar ε).biUnion fun _ _ ↦ Set.finite_range _
  refine hunion.subset fun r hr ↦ ?_
  obtain ⟨x, hx, t, _, rfl⟩ := hr
  exact Set.mem_biUnion hx ⟨t, rfl⟩

/-- `verifObjSet` is nonempty when `xbar ∈ quantizedBox`, `0 ≤ ε`, and at least two classes
exist. -/
theorem verifObjSet_nonempty (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {tbar : Fin (net.width (Fin.last (L + 1)))} (ht : ∃ t, t ≠ tbar) {ε : ℝ} (hε : 0 ≤ ε) :
    (net.verifObjSet q p xbar tbar ε).Nonempty := by
  obtain ⟨t, hne⟩ := ht
  exact ⟨net.eval xbar t - net.eval xbar tbar, xbar, net.mem_perturbedInputs_self p hxbar hε,
    t, hne, rfl⟩

/-- Optimal verification objective $z_\varepsilon^*(\bar{x}) = \sup \mathrm{verifObjSet}$. -/
@[expose]
noncomputable def verifObj (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1)))) (ε : ℝ) : ℝ :=
  sSup (net.verifObjSet q p xbar tbar ε)

lemma verifObj_def (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1)))) (ε : ℝ) :
    net.verifObj q p xbar tbar ε = sSup (net.verifObjSet q p xbar tbar ε) :=
  rfl

/-- `xbar` is `ε`-verified if and only if the optimal verification objective is non-positive,
under positive `q`, quantized `xbar`, nonnegative `ε`, and at least two classes. -/
theorem isEpsVerified_iff_verifObj_nonpos (net : BinarizedNetwork L) {q : ℕ} (hq : 0 < q)
    (p : ENNReal) {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {tbar : Fin (net.width (Fin.last (L + 1)))} (ht : ∃ t, t ≠ tbar) {ε : ℝ} (hε : 0 ≤ ε) :
    net.IsEpsVerified q p xbar tbar ε ↔ net.verifObj q p xbar tbar ε ≤ 0 := by
  rw [verifObj_def, csSup_le_iff (net.verifObjSet_finite hq p xbar tbar ε).bddAbove
    (net.verifObjSet_nonempty q p hxbar ht hε)]
  constructor
  · rintro h r ⟨x, hx, t, hne, rfl⟩
    exact sub_nonpos.mpr (h x hx t hne)
  · intro h x hx t hne
    exact sub_nonpos.mp (h _ ⟨x, hx, t, hne, rfl⟩)

end BinarizedNetwork

end Verification

/-! ### Non-degenerate intended-domain witness -/

section Witness

/-- Concrete 2-hidden-layer BNN (`L = 2`, widths `![2, 2, 2, 3]`) with ternary `SignType` weights
(using `-1`, `0`, and `1`) and nonzero integer biases. -/
@[expose]
def witnessNet : BinarizedNetwork 2 where
  width := ![2, 2, 2, 3]
  weight
    | ⟨0, _⟩ => ![![1, -1], ![0, 1]]
    | ⟨1, _⟩ => ![![1, -1], ![-1, 1]]
    | ⟨2, _⟩ => ![![1, -1], ![-1, 1], ![1, 1]]
  bias
    | ⟨0, _⟩ => ![1, -1]
    | ⟨1, _⟩ => ![1, 1]
    | ⟨2, _⟩ => ![2, 1, -1]

/-- Non-binary `4`-quantized input vector `![3 / 4, 1 / 4]`. -/
@[expose]
noncomputable def witnessInput : Fin (witnessNet.width 0) → ℝ :=
  ![3 / 4, 1 / 4]

lemma witnessNet_width_val : witnessNet.width = ![2, 2, 2, 3] := rfl

lemma witnessNet_width_zero : witnessNet.width 0 = 2 := rfl

lemma witnessNet_width_one : witnessNet.width (0 : Fin 3).succ = 2 := rfl

lemma witnessNet_width_two : witnessNet.width (1 : Fin 3).succ = 2 := rfl

lemma witnessNet_width_three : witnessNet.width (2 : Fin 3).succ = 3 := rfl

lemma witnessNet_weight_0 (i : Fin (witnessNet.width (0 : Fin 3).succ))
    (j : Fin (witnessNet.width (0 : Fin 3).castSucc)) :
    witnessNet.weight 0 i j = (![![1, -1], ![0, 1]] : Fin 2 → Fin 2 → SignType)
      (i.cast witnessNet_width_one) (j.cast witnessNet_width_zero) := rfl

lemma witnessNet_weight_1 (i : Fin (witnessNet.width (1 : Fin 3).succ))
    (j : Fin (witnessNet.width (1 : Fin 3).castSucc)) :
    witnessNet.weight 1 i j = (![![1, -1], ![-1, 1]] : Fin 2 → Fin 2 → SignType)
      (i.cast witnessNet_width_two) (j.cast witnessNet_width_one) := rfl

lemma witnessNet_weight_2 (i : Fin (witnessNet.width (2 : Fin 3).succ))
    (j : Fin (witnessNet.width (2 : Fin 3).castSucc)) :
    witnessNet.weight 2 i j = (![![1, -1], ![-1, 1], ![1, 1]] : Fin 3 → Fin 2 → SignType)
      (i.cast witnessNet_width_three) (j.cast witnessNet_width_two) := rfl

lemma witnessNet_bias_0 (i : Fin (witnessNet.width (0 : Fin 3).succ)) :
    witnessNet.bias 0 i = (![1, -1] : Fin 2 → ℤ) (i.cast witnessNet_width_one) := rfl

lemma witnessNet_bias_1 (i : Fin (witnessNet.width (1 : Fin 3).succ)) :
    witnessNet.bias 1 i = (![1, 1] : Fin 2 → ℤ) (i.cast witnessNet_width_two) := rfl

lemma witnessNet_bias_2 (i : Fin (witnessNet.width (2 : Fin 3).succ)) :
    witnessNet.bias 2 i = (![2, 1, -1] : Fin 3 → ℤ) (i.cast witnessNet_width_three) := rfl

lemma witnessInput_apply (j : Fin (witnessNet.width 0)) :
    witnessInput j = (![3 / 4, 1 / 4] : Fin 2 → ℝ) (j.cast witnessNet_width_zero) := rfl

private def wi0 : Fin (witnessNet.width 0) :=
  ⟨0, show 0 < witnessNet.width 0 by simp [witnessNet]⟩

private def wi1 : Fin (witnessNet.width 0) :=
  ⟨1, show 1 < witnessNet.width 0 by simp [witnessNet]⟩

private def wl1_0 : Fin (witnessNet.width (0 : Fin 3).succ) :=
  ⟨0, show 0 < witnessNet.width (0 : Fin 3).succ by simp [witnessNet]⟩

private def wl1_1 : Fin (witnessNet.width (0 : Fin 3).succ) :=
  ⟨1, show 1 < witnessNet.width (0 : Fin 3).succ by simp [witnessNet]⟩

private def wl2_0 : Fin (witnessNet.width (1 : Fin 3).succ) :=
  ⟨0, show 0 < witnessNet.width (1 : Fin 3).succ by simp [witnessNet]⟩

private def wl2_1 : Fin (witnessNet.width (1 : Fin 3).succ) :=
  ⟨1, show 1 < witnessNet.width (1 : Fin 3).succ by simp [witnessNet]⟩

private def wc0 : Fin (witnessNet.width (Fin.last (2 + 1))) :=
  ⟨0, show 0 < witnessNet.width (Fin.last (2 + 1)) by simp [witnessNet]⟩

private def wc1 : Fin (witnessNet.width (Fin.last (2 + 1))) :=
  ⟨1, show 1 < witnessNet.width (Fin.last (2 + 1)) by simp [witnessNet]⟩

private def wc2 : Fin (witnessNet.width (Fin.last (2 + 1))) :=
  ⟨2, show 2 < witnessNet.width (Fin.last (2 + 1)) by simp [witnessNet]⟩

/-- `witnessInput` lies in `quantizedBox 2 4`. -/
theorem witnessInput_mem_quantizedBox : witnessInput ∈ quantizedBox (witnessNet.width 0) 4 := by
  refine (mem_quantizedBox_iff_div (by norm_num)).mpr fun j ↦ ?_
  fin_cases j
  · refine ⟨3, by decide, ?_⟩
    dsimp only
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0 = ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)
    norm_num
  · refine ⟨1, by decide, ?_⟩
    dsimp only
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 1 = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)
    norm_num

private lemma witnessNet_sum_width0 (g : Fin (witnessNet.width 0) → ℝ) :
    ∑ j, g j = g wi0 + g wi1 := by
  let e : Fin (witnessNet.width 0) ≃ Fin 2 := finCongr (by simp [witnessNet])
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_two]
  rfl

private lemma witnessNet_sum_width1
    (g : Fin (witnessNet.width (1 : Fin 3).castSucc) → ℝ) :
    ∑ j, g j = g wl1_0 + g wl1_1 := by
  let e : Fin (witnessNet.width (1 : Fin 3).castSucc) ≃ Fin 2 :=
    finCongr (by simp [witnessNet])
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_two]
  rfl

private lemma witnessNet_sum_width2
    (g : Fin (witnessNet.width (Fin.last 2).castSucc) → ℝ) :
    ∑ j, g j = g wl2_0 + g wl2_1 := by
  let e : Fin (witnessNet.width (Fin.last 2).castSucc) ≃ Fin 2 :=
    finCongr (by simp [witnessNet])
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_two]
  rfl

private lemma witnessNet_layer0_affine0 (x : Fin (witnessNet.width 0) → ℝ) :
    witnessNet.layerAffine 0 x wl1_0 = 2 * (x wi0 - x wi1) + 1 := by
  rw [BinarizedNetwork.layerAffine_apply]
  let e : Fin (witnessNet.width (0 : Fin 3).castSucc) ≃ Fin 2 :=
    finCongr (by simp [witnessNet])
  rw [← Equiv.sum_comp e.symm _, Fin.sum_univ_two]
  have he0 : e.symm 0 = wi0 := rfl
  have he1 : e.symm 1 = wi1 := rfl
  rw [he0, he1]
  dsimp [witnessNet, wi0, wi1, wl1_0]
  norm_num
  ring

private lemma witnessNet_layer0_affine1 (x : Fin (witnessNet.width 0) → ℝ) :
    witnessNet.layerAffine 0 x wl1_1 = 2 * x wi1 - 2 := by
  rw [BinarizedNetwork.layerAffine_apply]
  let e : Fin (witnessNet.width (0 : Fin 3).castSucc) ≃ Fin 2 :=
    finCongr (by simp [witnessNet])
  rw [← Equiv.sum_comp e.symm _, Fin.sum_univ_two]
  have he0 : e.symm 0 = wi0 := rfl
  have he1 : e.symm 1 = wi1 := rfl
  rw [he0, he1]
  dsimp [witnessNet, wi0, wi1, wl1_1]
  norm_num
  ring

private lemma witnessNet_layer1_eval_coords (x : Fin (witnessNet.width 0) → ℝ)
    (h0 : witnessNet.evalLayer x (Fin.succ 0) wl1_0 = 1)
    (h1 : witnessNet.evalLayer x (Fin.succ 0) wl1_1 = 0) :
    witnessNet.eval x wc0 = 4 ∧ witnessNet.eval x wc1 = -1 ∧ witnessNet.eval x wc2 = -1 := by
  have h0' : witnessNet.evalLayer x (1 : Fin 2).castSucc wl1_0 = 1 := h0
  have h1' : witnessNet.evalLayer x (1 : Fin 2).castSucc wl1_1 = 0 := h1
  have hl2_0 : witnessNet.evalLayer x (Fin.succ 1) wl2_0 = 1 := by
    rw [BinarizedNetwork.evalLayer_succ]
    dsimp only
    rw [BinarizedNetwork.layerAffine_apply]
    change binaryStep ((∑ j, ((witnessNet.weight 1 wl2_0 j : ℤ) : ℝ) *
      (2 * witnessNet.evalLayer x (1 : Fin 2).castSucc j - 1)) +
      (witnessNet.bias 1 wl2_0 : ℝ)) = 1
    rw [witnessNet_sum_width1, h0', h1']
    dsimp [witnessNet, wl1_0, wl1_1, wl2_0]
    norm_num
  have hl2_1 : witnessNet.evalLayer x (Fin.succ 1) wl2_1 = 0 := by
    rw [BinarizedNetwork.evalLayer_succ]
    dsimp only
    rw [BinarizedNetwork.layerAffine_apply]
    change binaryStep ((∑ j, ((witnessNet.weight 1 wl2_1 j : ℤ) : ℝ) *
      (2 * witnessNet.evalLayer x (1 : Fin 2).castSucc j - 1)) +
      (witnessNet.bias 1 wl2_1 : ℝ)) = 0
    rw [witnessNet_sum_width1, h0', h1']
    dsimp [witnessNet, wl1_0, wl1_1, wl2_1]
    norm_num
  have hl2_0' : witnessNet.evalLayer x (Fin.last 2) wl2_0 = 1 := hl2_0
  have hl2_1' : witnessNet.evalLayer x (Fin.last 2) wl2_1 = 0 := hl2_1
  refine ⟨?_, ?_, ?_⟩
  · rw [BinarizedNetwork.eval_apply, BinarizedNetwork.layerAffine_apply, witnessNet_sum_width2,
      hl2_0', hl2_1']
    dsimp [witnessNet, wl2_0, wl2_1, wc0]
    norm_num
  · rw [BinarizedNetwork.eval_apply, BinarizedNetwork.layerAffine_apply, witnessNet_sum_width2,
      hl2_0', hl2_1']
    dsimp [witnessNet, wl2_0, wl2_1, wc1]
    norm_num
  · rw [BinarizedNetwork.eval_apply, BinarizedNetwork.layerAffine_apply, witnessNet_sum_width2,
      hl2_0', hl2_1']
    dsimp [witnessNet, wl2_0, wl2_1, wc2]
    norm_num

private lemma witnessNet_eval_of_layer0_bounds {x : Fin (witnessNet.width 0) → ℝ}
    (h0 : 0 ≤ 2 * (x wi0 - x wi1) + 1) (h1 : 2 * x wi1 - 2 < 0) :
    witnessNet.eval x wc0 = 4 ∧ witnessNet.eval x wc1 = -1 ∧ witnessNet.eval x wc2 = -1 := by
  refine witnessNet_layer1_eval_coords x ?_ ?_
  · rw [BinarizedNetwork.evalLayer_succ]
    change binaryStep (witnessNet.layerAffine 0 x wl1_0) = 1
    rw [witnessNet_layer0_affine0]
    exact binaryStep_nonneg h0
  · rw [BinarizedNetwork.evalLayer_succ]
    change binaryStep (witnessNet.layerAffine 0 x wl1_1) = 0
    rw [witnessNet_layer0_affine1]
    exact binaryStep_neg h1

/-- Output of `witnessNet` at `witnessInput` is `![4, -1, -1]`. -/
theorem witnessNet_eval_witnessInput : witnessNet.eval witnessInput = ![4, -1, -1] := by
  have hx0 : witnessInput wi0 = 3 / 4 := by
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0 = 3 / 4
    norm_num
  have hx1 : witnessInput wi1 = 1 / 4 := by
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 4
    norm_num
  obtain ⟨e0, e1, e2⟩ := witnessNet_eval_of_layer0_bounds (x := witnessInput)
    (by rw [hx0, hx1]; norm_num) (by rw [hx1]; norm_num)
  funext t
  fin_cases t
  · change witnessNet.eval witnessInput wc0 = (![4, -1, -1] : Fin 3 → ℝ) 0
    rw [e0]; norm_num
  · change witnessNet.eval witnessInput wc1 = (![4, -1, -1] : Fin 3 → ℝ) 1
    rw [e1]; norm_num
  · change witnessNet.eval witnessInput wc2 = (![4, -1, -1] : Fin 3 → ℝ) 2
    rw [e2]; norm_num

/-- Verification of the `TauCeti.Neuromanifold.MLPSpec` bridge on `witnessNet` at `witnessInput`. -/
theorem witnessNet_toMLPSpec_bridge :
    witnessNet.eval witnessInput =
      witnessNet.toMLPSpec.realize witnessNet.toParameters witnessInput :=
  witnessNet.eval_eq_mlpSpec_realize witnessInput

/-- Class `0` is the unique predicted class of `witnessNet` at `witnessInput`. -/
theorem witnessNet_isPredictedClass :
    witnessNet.IsPredictedClass witnessInput ⟨0, show 0 < witnessNet.width (Fin.last (2 + 1)) by
      simp [witnessNet]⟩ := by
  intro t
  rw [witnessNet_eval_witnessInput]
  fin_cases t
  · exact le_rfl
  · change (![4, -1, -1] : Fin 3 → ℝ) 1 ≤ (![4, -1, -1] : Fin 3 → ℝ) 0; norm_num
  · change (![4, -1, -1] : Fin 3 → ℝ) 2 ≤ (![4, -1, -1] : Fin 3 → ℝ) 0; norm_num

/-- `witnessNet` is `(1 / 4)`-verified at `witnessInput` for class `0` under the $\ell_1$ norm. -/
theorem witnessNet_isEpsVerified_quarter :
    witnessNet.IsEpsVerified 4 1 witnessInput ⟨0, show 0 < witnessNet.width (Fin.last (2 + 1)) by
      simp [witnessNet]⟩ (1 / 4) := by
  intro x hx t _
  have hx0 : witnessInput wi0 = 3 / 4 := by
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0 = 3 / 4; norm_num
  have hx1 : witnessInput wi1 = 1 / 4 := by
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 4; norm_num
  have hnorm : |x wi0 - 3 / 4| + |x wi1 - 1 / 4| ≤ 1 / 4 := by
    have h1 := hx.2
    rw [lpNorm_one_eq, witnessNet_sum_width0] at h1
    simpa [Pi.sub_apply, hx0, hx1] using h1
  have habs0 : -(1 / 4 : ℝ) ≤ x wi0 - 3 / 4 :=
    (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg (x wi1 - 1 / 4))) hnorm)).1
  have habs1 : x wi1 - 1 / 4 ≤ 1 / 4 :=
    (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg (x wi0 - 3 / 4))) hnorm)).2
  obtain ⟨e0, e1, e2⟩ := witnessNet_eval_of_layer0_bounds (x := x) (by linarith) (by linarith)
  fin_cases t
  · exact le_rfl
  · change witnessNet.eval x wc1 ≤ witnessNet.eval x wc0; linarith
  · change witnessNet.eval x wc2 ≤ witnessNet.eval x wc0; linarith

/-- `witnessNet` is NOT `2`-verified at `witnessInput` for class `0` under the $\ell_1$ norm,
witnessed by the adversarial quantized input `![0, 1]` whose predicted class switches to `1`. -/
theorem witnessNet_not_isEpsVerified_two :
    ¬ witnessNet.IsEpsVerified 4 1 witnessInput ⟨0, show 0 < witnessNet.width (Fin.last (2 + 1)) by
      simp [witnessNet]⟩ 2 := by
  intro hver
  let xadv : Fin (witnessNet.width 0) → ℝ := ![0, 1]
  have hxadv0 : xadv wi0 = 0 := by change (![0, 1] : Fin 2 → ℝ) 0 = 0; simp
  have hxadv1 : xadv wi1 = 1 := by change (![0, 1] : Fin 2 → ℝ) 1 = 1; simp
  have hx0 : witnessInput wi0 = 3 / 4 := by
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0 = 3 / 4; norm_num
  have hx1 : witnessInput wi1 = 1 / 4 := by
    change (![3 / 4, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 4; norm_num
  have hxadv_mem : xadv ∈ witnessNet.perturbedInputs 4 1 witnessInput 2 := by
    refine ⟨binary_mem_quantizedBox (by norm_num) fun j ↦ ?_, ?_⟩
    · fin_cases j
      · change Optimization.IsBinary ((![0, 1] : Fin 2 → ℝ) 0)
        simp [Optimization.isBinary_iff]
      · change Optimization.IsBinary ((![0, 1] : Fin 2 → ℝ) 1)
        simp [Optimization.isBinary_iff]
    · rw [lpNorm_one_eq, witnessNet_sum_width0]
      simp only [Pi.sub_apply, hxadv0, hxadv1, hx0, hx1]
      norm_num
  have hl1_0 : witnessNet.evalLayer xadv (Fin.succ 0) wl1_0 = 0 := by
    rw [BinarizedNetwork.evalLayer_succ]
    change binaryStep (witnessNet.layerAffine 0 xadv wl1_0) = 0
    rw [witnessNet_layer0_affine0, hxadv0, hxadv1]
    exact binaryStep_neg (by norm_num)
  have hl1_1 : witnessNet.evalLayer xadv (Fin.succ 0) wl1_1 = 1 := by
    rw [BinarizedNetwork.evalLayer_succ]
    change binaryStep (witnessNet.layerAffine 0 xadv wl1_1) = 1
    rw [witnessNet_layer0_affine1, hxadv1]
    exact binaryStep_nonneg (by norm_num)
  have h0' : witnessNet.evalLayer xadv (1 : Fin 2).castSucc wl1_0 = 0 := hl1_0
  have h1' : witnessNet.evalLayer xadv (1 : Fin 2).castSucc wl1_1 = 1 := hl1_1
  have hl2_0 : witnessNet.evalLayer xadv (Fin.succ 1) wl2_0 = 0 := by
    rw [BinarizedNetwork.evalLayer_succ]
    dsimp only
    rw [BinarizedNetwork.layerAffine_apply]
    change binaryStep ((∑ j, ((witnessNet.weight 1 wl2_0 j : ℤ) : ℝ) *
      (2 * witnessNet.evalLayer xadv (1 : Fin 2).castSucc j - 1)) +
      (witnessNet.bias 1 wl2_0 : ℝ)) = 0
    rw [witnessNet_sum_width1, h0', h1']
    dsimp [witnessNet, wl1_0, wl1_1, wl2_0]
    norm_num
  have hl2_1 : witnessNet.evalLayer xadv (Fin.succ 1) wl2_1 = 1 := by
    rw [BinarizedNetwork.evalLayer_succ]
    dsimp only
    rw [BinarizedNetwork.layerAffine_apply]
    change binaryStep ((∑ j, ((witnessNet.weight 1 wl2_1 j : ℤ) : ℝ) *
      (2 * witnessNet.evalLayer xadv (1 : Fin 2).castSucc j - 1)) +
      (witnessNet.bias 1 wl2_1 : ℝ)) = 1
    rw [witnessNet_sum_width1, h0', h1']
    dsimp [witnessNet, wl1_0, wl1_1, wl2_1]
    norm_num
  have hl2_0' : witnessNet.evalLayer xadv (Fin.last 2) wl2_0 = 0 := hl2_0
  have hl2_1' : witnessNet.evalLayer xadv (Fin.last 2) wl2_1 = 1 := hl2_1
  have heval0 : witnessNet.eval xadv wc0 = 0 := by
    rw [BinarizedNetwork.eval_apply, BinarizedNetwork.layerAffine_apply, witnessNet_sum_width2,
      hl2_0', hl2_1']
    dsimp [witnessNet, wl2_0, wl2_1, wc0]
    norm_num
  have heval1 : witnessNet.eval xadv wc1 = 3 := by
    rw [BinarizedNetwork.eval_apply, BinarizedNetwork.layerAffine_apply, witnessNet_sum_width2,
      hl2_0', hl2_1']
    dsimp [witnessNet, wl2_0, wl2_1, wc1]
    norm_num
  have hle := hver xadv hxadv_mem wc1 (by decide)
  change witnessNet.eval xadv wc1 ≤ witnessNet.eval xadv wc0 at hle
  linarith

end Witness

end Papers.arxiv_2510_01525

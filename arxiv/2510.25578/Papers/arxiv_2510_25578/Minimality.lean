module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.CodeDu
public import PaperLib.InformationTheory.Coding.AshikhminBarg

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement

/-!
# Ashikhmin–Barg Minimality Conditions (Lemma 1 and Remark 2)

Formalizes Lemma 1 (`main.tex:138–140`) and all three parts of Remark 2
(`main.tex:947–953`) of `main.tex`:

1. **Lemma 1 (`isMinimalCode_of_min_div_max_gt_real`)**: bridges the real-valued Ashikhmin–Barg
   ratio `(q - 1) / q < w_min / w_max` to `TauCeti.LinearCode.isMinimalCode_one_of_rat_div_gt`.
2. **Remark 2 (`main.tex:947–953`)**: exact `hammingMinDist` and
   `hammingMaxWeight` formulas (in `ℕ` and `ℝ`) together with the Ashikhmin–Barg minimality
   criterion for $\mathcal{C}_{D_u}$ in Cases `(4)`, `(5)` ($k > 1$), and `(6)` of Theorem `Th1`.
3. **Unconditional `GaloisField` non-vacuity (`nonvacuity_remark2_minimality`)**: simultaneously
   exhibits minimal codes over $\mathbb{F}_{5^6}$ (Cases `(4)` and `(6)`) and
   $\mathbb{F}_{3^{20}}$ (Case `(5)`).

## Source correspondence

* `main.tex`:
  * Lines 138–140 (Lemma 1): `isMinimalCode_of_min_div_max_gt_real`.
  * Lines 947–948 (Remark 2, Case `(4)`): `remark2_case4_min_max_weights`,
    `remark2_case4_minimal`.
  * Line 950 (Remark 2, Case `(5)`): `remark2_case5_min_max_weights`,
    `remark2_case5_minimal`.
  * Line 952 (Remark 2, Case `(6)`): `remark2_case6_min_max_weights`,
    `remark2_case6_minimal`.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Lemma 1: Real-Valued Ashikhmin–Barg Condition -/

/-- Lemma 1 (`main.tex:138–140`, Ashikhmin–Barg): a nontrivial linear code over a finite field
with `((|F| : ℝ) - 1) / |F| < w_min / w_max` is `1`-minimal. -/
theorem isMinimalCode_of_min_div_max_gt_real {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥)
    (hratio : ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) <
      ((C : Set (ι → F)).hammingMinDist : ℝ) / ((C : Set (ι → F)).hammingMaxWeight : ℝ)) :
    C.IsMinimalCode 1 := by
  refine TauCeti.LinearCode.isMinimalCode_one_of_rat_div_gt hC ?_
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  exact hratio

/-! ### 2. Shared 4-Weight Bounds and Remark 2 Arithmetic Helpers -/

section Helpers

private lemma hammingMinDist_and_hammingMaxWeight_of_four {F ι : Type*} [Field F] [Finite F]
    [DecidableEq F] [Fintype ι] (C : TauCeti.LinearCode F ι)
    {w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ : ℕ}
    (hw : ∀ w : ℕ, (C : Set (ι → F)).weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0) +
        (if w = w₃ then f₃ else 0) + (if w = w₄ then f₄ else 0))
    (hw₂ : 0 < w₂) (h24 : w₂ ≤ w₄) (h43 : w₄ ≤ w₃) (h31 : w₃ ≤ w₁) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    (C : Set (ι → F)).hammingMinDist = w₂ ∧ (C : Set (ι → F)).hammingMaxWeight = w₁ := by
  have hw1_pos : 0 < w₁ := by omega
  have hmem₂ : w₂ ∈ {w | 0 < w ∧ (C.toAddSubgroup : Set (ι → F)).weightDistribution w ≠ 0} := by
    refine ⟨hw₂, ?_⟩
    change (C : Set (ι → F)).weightDistribution w₂ ≠ 0
    rw [hw w₂]; simp only [ite_true, hw₂.ne', ite_false]; omega
  have hmin : (C : Set (ι → F)).hammingMinDist = w₂ := by
    change (C.toAddSubgroup : Set (ι → F)).hammingMinDist = w₂
    rw [Set.hammingMinDist_eq_sInf_weightDistribution (Set.toFinite _)]
    refine le_antisymm (Nat.sInf_le hmem₂) (le_csInf ⟨_, hmem₂⟩ fun w ⟨hw0, hwne⟩ ↦ ?_)
    change (C : Set (ι → F)).weightDistribution w ≠ 0 at hwne
    rw [hw w, ite_eq_right_iff.mpr (fun h ↦ absurd h hw0.ne'), zero_add] at hwne
    split_ifs at hwne <;> omega
  have hw1_ne : (C : Set (ι → F)).weightDistribution w₁ ≠ 0 := by
    rw [hw w₁]; simp only [ite_true, hw1_pos.ne', ite_false]; omega
  obtain ⟨x₁, hx₁, hx₁_norm⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hw1_ne
  have hx₁_ne : x₁ ≠ 0 := hammingNorm_pos_iff.mp (hx₁_norm.symm ▸ hw1_pos)
  have hmax : (C : Set (ι → F)).hammingMaxWeight = w₁ := by
    refine le_antisymm (Set.hammingMaxWeight_le_iff.mpr fun x hx hx0 ↦ ?_)
      (hx₁_norm ▸ Set.hammingNorm_le_hammingMaxWeight hx₁ hx₁_ne)
    have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hx0
    have hne : (C : Set (ι → F)).weightDistribution (hammingNorm x) ≠ 0 :=
      (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨x, hx, rfl⟩
    rw [hw (hammingNorm x), ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'), zero_add] at hne
    split_ifs at hne <;> omega
  exact ⟨hmin, hmax⟩

private lemma expN_pos_of_ord {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) : 0 < expN p ℓ k := by
  have hmul := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  have hlt : 1 < p ^ eTot ℓ k := one_lt_pow₀ hp.one_lt (eTot_pos hℓ hk).ne'
  by_contra! h0
  have h0' : expN p ℓ k = 0 := by omega
  rw [h0', mul_zero] at hmul; omega

private lemma sub_mul_expN_pos {p ℓ k c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hcℓ : c ≤ ℓ) :
    0 < p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) := by
  have h1 := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  have hN := expN_pos_of_ord hp hp2 hℓ hℓ2 hpℓ hk hord
  have hℓk : ℓ ≤ ℓ ^ k := (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  have h2 : c * expN p ℓ k ≤ ℓ * expN p ℓ k := Nat.mul_le_mul_right _ hcℓ
  have h3 : ℓ * expN p ℓ k < 2 * ℓ ^ k * expN p ℓ k :=
    calc ℓ * expN p ℓ k ≤ ℓ ^ k * expN p ℓ k := Nat.mul_le_mul_right _ hℓk
      _ < 2 * (ℓ ^ k * expN p ℓ k) :=
        lt_two_mul_self (Nat.mul_pos (Nat.pow_pos hℓ.pos) hN)
      _ = 2 * ℓ ^ k * expN p ℓ k := (mul_assoc _ _ _).symm
  have h4 : 1 ≤ p ^ eTot ℓ k := Nat.one_le_pow _ _ hp.pos
  rw [pow_two_eTot_sub_one_eq_mul_pow hℓ hℓ2 hk]
  exact Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hp.pos))

private lemma expN_real_eq {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (expN p ℓ k : ℝ) = ((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ k) := by
  have hne : (2 : ℝ) * (ℓ : ℝ) ^ k ≠ 0 := by positivity [hℓ.pos]
  have hcast : (2 : ℝ) * (ℓ : ℝ) ^ k * expN p ℓ k = (p : ℝ) ^ eTot ℓ k - 1 := by
    exact_mod_cast (by
      rw [two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord,
        Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one] :
      ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℝ) = (p : ℝ) ^ eTot ℓ k - 1)
  rw [eq_div_iff hne]; linear_combination hcast

private lemma sParam_real_eq {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (sParam p ℓ k : ℝ) = (Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k) := by
  rw [show (p : ℝ) ^ eTot ℓ k = ((p : ℝ) ^ eHalf ℓ k) ^ 2 by
      rw [← pow_mul, mul_comm, two_mul_eHalf hℓ hℓ2 hk], Real.sqrt_sq (by positivity)]
  have hne : (2 : ℝ) * (ℓ : ℝ) ^ k ≠ 0 := by positivity [hℓ.pos]
  have hcast : (2 : ℝ) * (ℓ : ℝ) ^ k * sParam p ℓ k = (p : ℝ) ^ eHalf ℓ k + 1 := by
    exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  rw [eq_div_iff hne]; linear_combination hcast

private lemma remark2_weights_order_aux {p ℓ k c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hc1 : 1 ≤ c) (hcℓ : c ≤ ℓ)
    (hpe : (c : ℝ) * ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) /
        (2 * (ℓ : ℝ) ^ k) ≤ (p : ℝ) ^ (eTot ℓ k - 1)) :
    0 < p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
        p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) ∧
      p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
          p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) ≤
        p ^ (2 * eTot ℓ k - 2) * (p - 1) ∧
      p ^ (2 * eTot ℓ k - 2) * (p - 1) ≤
        p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) ∧
      p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) ≤
        p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have he2 : 2 ≤ eTot ℓ k := two_le_eTot hℓ hℓ2 hk
  have hpe1 : 0 < p ^ (eTot ℓ k - 1) := Nat.pow_pos hp.pos
  have hpr : p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k ≤ p ^ (2 * eTot ℓ k - 2) :=
    pow_eTot_sub_one_mul_pow_eHalf_le hp hℓ hℓ2 hk
  have hpe2 : 0 < p ^ (2 * eTot ℓ k - 2) := Nat.pow_pos hp.pos
  have hpr_lt : p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k < p ^ (2 * eTot ℓ k - 2) * (p - 1) := by
    have hlt : p ^ (2 * eTot ℓ k - 2) < p ^ (2 * eTot ℓ k - 2) * (p - 1) :=
      lt_mul_of_one_lt_right hpe2 (by omega)
    omega
  have hℓs_lt : ℓ * sParam p ℓ k < p ^ eHalf ℓ k := by
    have h := two_mul_ell_sParam_le hp hp2 hℓ hℓ2 hpℓ hk hord
    have h3 : 3 ≤ p ^ eHalf ℓ k :=
      hp3.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos (eHalf_pos hℓ hℓ2 hk)))
    rw [mul_assoc] at h; omega
  have hcs_lt : c * sParam p ℓ k < p ^ eHalf ℓ k :=
    (Nat.mul_le_mul_right _ hcℓ).trans_lt hℓs_lt
  have hcs_pos : 0 < p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) :=
    Nat.mul_pos hpe1 (Nat.mul_pos hc1 (sParam_pos hp hp2 hℓ hℓ2 hpℓ hk hord))
  have hcs_mul : p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) < p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k :=
    Nat.mul_lt_mul_of_pos_left hcs_lt hpe1
  have hsum_real : ((c * (expN p ℓ k + sParam p ℓ k) : ℕ) : ℝ) ≤
      ((p ^ (eTot ℓ k - 1) : ℕ) : ℝ) := by
    have hne : (2 : ℝ) * (ℓ : ℝ) ^ k ≠ 0 := by positivity [hℓ.pos]
    rw [Nat.cast_mul, Nat.cast_add, expN_real_eq hp hp2 hℓ hℓ2 hpℓ hk hord,
      sParam_real_eq hp hp2 hℓ hℓ2 hpℓ hk hord]
    have hsum : (c : ℝ) * (((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ k) +
          (Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)) =
        (c : ℝ) * ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) /
          (2 * (ℓ : ℝ) ^ k) := by field_simp [hne]; ring
    rw [hsum]; simpa using hpe
  have hsum_nat : c * (expN p ℓ k + sParam p ℓ k) ≤ p ^ (eTot ℓ k - 1) := Nat.cast_le.mp hsum_real
  have hpow_sq : p ^ (eTot ℓ k - 1) * p ^ (eTot ℓ k - 1) = p ^ (2 * eTot ℓ k - 2) := by
    rw [← pow_add]; congr 1; omega
  have hcN_add : p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) +
      p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) ≤ p ^ (2 * eTot ℓ k - 2) := by
    calc p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) + p ^ (eTot ℓ k - 1) * (c * expN p ℓ k)
        = p ^ (eTot ℓ k - 1) * (c * (expN p ℓ k + sParam p ℓ k)) := by ring
      _ ≤ p ^ (eTot ℓ k - 1) * p ^ (eTot ℓ k - 1) := Nat.mul_le_mul_left _ hsum_nat
      _ = p ^ (2 * eTot ℓ k - 2) := hpow_sq
  have hA := pow_two_sub_pow_pred hp hℓ hℓ2 hk
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma remark2_minimal_of_weights {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod p) ι} {c : ℝ}
    (hwmax_pos : 0 < (C : Set (ι → ZMod p)).hammingMaxWeight)
    (hwmin_real : ((C : Set (ι → ZMod p)).hammingMinDist : ℝ) =
      (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
        (p : ℝ) ^ (eTot ℓ k - 1) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) +
        (p : ℝ) ^ (eTot ℓ k - 1) * c * ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)))
    (hwmax_real : ((C : Set (ι → ZMod p)).hammingMaxWeight : ℝ) =
      (p : ℝ) ^ (2 * eTot ℓ k - 1) -
        (p : ℝ) ^ (eTot ℓ k - 1) * c * (((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ k)))
    (hlt : (p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) * (2 * (ℓ : ℝ) ^ k - c) <
      c * (((p : ℝ) - 1) * (p : ℝ) ^ eTot ℓ k + 1)) :
    ((p : ℝ) - 1) / (p : ℝ) <
        ((C : Set (ι → ZMod p)).hammingMinDist : ℝ) /
          ((C : Set (ι → ZMod p)).hammingMaxWeight : ℝ) ∧ C.IsMinimalCode 1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hwmax_pos_real : (0 : ℝ) < ((C : Set (ι → ZMod p)).hammingMaxWeight : ℝ) :=
    Nat.cast_pos.mpr hwmax_pos
  have hC_ne : C ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Set.hammingMaxWeight_pos_iff.mp hwmax_pos
    exact fun hbot ↦ hx0 (SetLike.mem_coe.mp (hbot ▸ hx))
  have hL_pos : (0 : ℝ) < 2 * (ℓ : ℝ) ^ k := by positivity [hℓ.pos]
  have hL_ne : 2 * (ℓ : ℝ) ^ k ≠ 0 := hL_pos.ne'
  have he2 : 2 ≤ eTot ℓ k := two_le_eTot hℓ hℓ2 hk
  have hpow1 : (p : ℝ) ^ (2 * eTot ℓ k - 1) = (p : ℝ) ^ (eTot ℓ k - 1) * (p : ℝ) ^ eTot ℓ k := by
    exact_mod_cast pow_two_eTot_sub_one_eq_mul_pow hℓ hℓ2 hk
  have hpow2 : (p : ℝ) * (p : ℝ) ^ (2 * eTot ℓ k - 2) =
      (p : ℝ) ^ (eTot ℓ k - 1) * (p : ℝ) ^ eTot ℓ k := by
    have hp2_eq : (p : ℝ) * (p : ℝ) ^ (2 * eTot ℓ k - 2) = (p : ℝ) ^ (2 * eTot ℓ k - 1) := by
      rw [← pow_succ']; congr 1; omega
    exact hp2_eq.trans hpow1
  have hmul_min : (2 * (ℓ : ℝ) ^ k) * ((C : Set (ι → ZMod p)).hammingMinDist : ℝ) =
      (2 * (ℓ : ℝ) ^ k) * ((p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
        (p : ℝ) ^ (eTot ℓ k - 1) * Real.sqrt ((p : ℝ) ^ eTot ℓ k)) +
      (p : ℝ) ^ (eTot ℓ k - 1) * c * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) := by
    rw [hwmin_real, mul_add]; congr 1; rw [mul_left_comm, mul_div_cancel₀ _ hL_ne]
  have hmul_max : (2 * (ℓ : ℝ) ^ k) * ((C : Set (ι → ZMod p)).hammingMaxWeight : ℝ) =
      (2 * (ℓ : ℝ) ^ k) * (p : ℝ) ^ (2 * eTot ℓ k - 1) -
      (p : ℝ) ^ (eTot ℓ k - 1) * c * ((p : ℝ) ^ eTot ℓ k - 1) := by
    rw [hwmax_real, mul_sub]; congr 1; rw [mul_left_comm, mul_div_cancel₀ _ hL_ne]
  have hid : (2 * (ℓ : ℝ) ^ k) *
      ((p : ℝ) * ((C : Set (ι → ZMod p)).hammingMinDist : ℝ) -
        ((p : ℝ) - 1) * ((C : Set (ι → ZMod p)).hammingMaxWeight : ℝ)) =
      (p : ℝ) ^ (eTot ℓ k - 1) *
        (c * (((p : ℝ) - 1) * (p : ℝ) ^ eTot ℓ k + 1) -
          (p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) * (2 * (ℓ : ℝ) ^ k - c)) := by
    linear_combination (p : ℝ) * hmul_min - ((p : ℝ) - 1) * hmul_max +
      ((p : ℝ) - 1) * (2 * (ℓ : ℝ) ^ k) * (hpow2 - hpow1)
  have hmul_pos : 0 < (2 * (ℓ : ℝ) ^ k) *
      ((p : ℝ) * ((C : Set (ι → ZMod p)).hammingMinDist : ℝ) -
        ((p : ℝ) - 1) * ((C : Set (ι → ZMod p)).hammingMaxWeight : ℝ)) := by
    rw [hid]; exact mul_pos (by positivity) (sub_pos.mpr hlt)
  have hpos : 0 < (p : ℝ) * ((C : Set (ι → ZMod p)).hammingMinDist : ℝ) -
      ((p : ℝ) - 1) * ((C : Set (ι → ZMod p)).hammingMaxWeight : ℝ) :=
    pos_of_mul_pos_right hmul_pos hL_pos.le
  have hratio : ((p : ℝ) - 1) / (p : ℝ) <
      ((C : Set (ι → ZMod p)).hammingMinDist : ℝ) /
        ((C : Set (ι → ZMod p)).hammingMaxWeight : ℝ) := by
    rw [div_lt_div_iff₀ hp_pos hwmax_pos_real]; linarith
  refine ⟨hratio, isMinimalCode_of_min_div_max_gt_real hC_ne ?_⟩
  simpa only [ZMod.card] using hratio

end Helpers

/-! ### 3. Remark 2 (`main.tex:947–953`) -/

section Remark2

/-! #### Part 1: Case `(4)` (`main.tex:947–948`) -/

/-- Remark 2, Part 1 (`main.tex:947–948`): exact minimum and maximum nonzero Hamming weights of
$\mathcal{C}_{D_u}$ in Case `(4)` when $p^{e-1} \ge (q + \sqrt{q})/(2\ell^k)$. -/
theorem remark2_case4_min_max_weights {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2)
    (hpe : ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) / (2 * (ℓ : ℝ) ^ k) ≤
      (p : ℝ) ^ (eTot ℓ k - 1)) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist =
        p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
          p ^ (eTot ℓ k - 1) * sParam p ℓ k ∧
      ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) +
          (p : ℝ) ^ (eTot ℓ k - 1) * ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight =
        p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * expN p ℓ k ∧
      ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * (((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ k)) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hNpos : 0 < expN p ℓ k := expN_pos_of_ord hp hp2 hℓ hℓ2 hpℓ hk hord
  obtain ⟨hw2_pos, h24, h43, h31⟩ := remark2_weights_order_aux hp hp2 hℓ hℓ2 hpℓ hk hord
    le_rfl hℓ.one_lt.le (by simpa only [Nat.cast_one, one_mul] using hpe)
  simp only [one_mul] at hw2_pos h24 h43 h31
  obtain ⟨hmin, hmax⟩ := hammingMinDist_and_hammingMaxWeight_of_four
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u))
    (weightDistribution_tracePairCode_definingSetD1_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2)
    hw2_pos h24 h43 h31 (by omega) (Nat.mul_pos (by omega) hNpos)
  obtain ⟨hr1, hr2, _, _⟩ := table11_weights_real hp hp2 hℓ hℓ2 hpℓ hk hord
  exact ⟨hmin, by rw [hmin, hr2], hmax, by rw [hmax, hr1]⟩

/-- Remark 2, Part 1 (`main.tex:947–948`): under the Ashikhmin–Barg condition
$p\sqrt{q}(2\ell^k - 1) < (p - 1)q + 1$, the code $\mathcal{C}_{D_u}$ in Case `(4)` is
$1$-minimal. -/
theorem remark2_case4_minimal {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2)
    (hpe : ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) / (2 * (ℓ : ℝ) ^ k) ≤
      (p : ℝ) ^ (eTot ℓ k - 1))
    (hmin : (p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) * (2 * (ℓ : ℝ) ^ k - 1) <
      ((p : ℝ) - 1) * (p : ℝ) ^ eTot ℓ k + 1) :
    ((p : ℝ) - 1) / (p : ℝ) <
        ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
            Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist : ℝ) /
          ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
            Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight : ℝ) ∧
      (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u)).IsMinimalCode 1 := by
  obtain ⟨_, hwmin_real, hwmax_nat, hwmax_real⟩ :=
    remark2_case4_min_max_weights hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2 hpe
  have hwmax_pos : 0 < (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
      Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight := by
    rw [hwmax_nat]
    simpa only [one_mul] using sub_mul_expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord hℓ.one_lt.le
  exact remark2_minimal_of_weights hℓ hℓ2 hk (c := 1) hwmax_pos
    (by simpa only [mul_one] using hwmin_real)
    (by simpa only [mul_one] using hwmax_real) (by simpa only [one_mul] using hmin)

/-! #### Part 2: Case `(5)` (`main.tex:950`) -/

/-- Remark 2, Part 2 (`main.tex:950`): exact minimum and maximum nonzero Hamming weights of
$\mathcal{C}_{D_u}$ in Case `(5)` when $k > 1$ and $p^{e-1} \ge (q + \sqrt{q})/(2\ell^{k-1})$. -/
theorem remark2_case5_min_max_weights {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 1 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0)
    (hu5 : (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
      (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)))
    (hpe : ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) / (2 * (ℓ : ℝ) ^ (k - 1)) ≤
      (p : ℝ) ^ (eTot ℓ k - 1)) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist =
        p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
          p ^ (eTot ℓ k - 1) * (ℓ * sParam p ℓ k) ∧
      ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) +
          (p : ℝ) ^ (eTot ℓ k - 1) *
            ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ (k - 1))) ∧
      (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight =
        p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (ℓ * expN p ℓ k) ∧
      ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * (((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ (k - 1))) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hk : 0 < k := by omega
  have hNpos : 0 < expN p ℓ k := expN_pos_of_ord hp hp2 hℓ hℓ2 hpℓ hk hord
  have hpow : (ℓ : ℝ) ^ k = (ℓ : ℝ) * (ℓ : ℝ) ^ (k - 1) := by
    exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel hk] : ℓ ^ k = ℓ * ℓ ^ (k - 1))
  have hne : (ℓ : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hneℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hpe' : (ℓ : ℝ) * ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) /
      (2 * (ℓ : ℝ) ^ k) ≤ (p : ℝ) ^ (eTot ℓ k - 1) := by
    rwa [hpow, show (ℓ : ℝ) * ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) /
        (2 * ((ℓ : ℝ) * (ℓ : ℝ) ^ (k - 1))) =
      ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) / (2 * (ℓ : ℝ) ^ (k - 1)) by
      field_simp [hne, hneℓ]]
  obtain ⟨hw2_pos, h24, h43, h31⟩ := remark2_weights_order_aux hp hp2 hℓ hℓ2 hpℓ hk hord
    hℓ.one_lt.le le_rfl hpe'
  obtain ⟨hmin, hmax⟩ := hammingMinDist_and_hammingMaxWeight_of_four
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u))
    (weightDistribution_tracePairCode_definingSetD1_case5 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu5)
    hw2_pos h24 h43 h31 (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos hℓ.pos hNpos))
  obtain ⟨hr1, hr2, _, _⟩ := table12_weights_real hp hp2 hℓ hℓ2 hpℓ hk hord
  exact ⟨hmin, by rw [hmin, hr2], hmax, by rw [hmax, hr1]⟩

/-- Remark 2, Part 2 (`main.tex:950`): under $k > 1$ and the Ashikhmin–Barg condition
$p\sqrt{q}(2\ell^{k-1} - 1) < (p - 1)q + 1$, the code $\mathcal{C}_{D_u}$ in Case `(5)` is
$1$-minimal. -/
theorem remark2_case5_minimal {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 1 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0)
    (hu5 : (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
      (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)))
    (hpe : ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) / (2 * (ℓ : ℝ) ^ (k - 1)) ≤
      (p : ℝ) ^ (eTot ℓ k - 1))
    (hmin : (p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) * (2 * (ℓ : ℝ) ^ (k - 1) - 1) <
      ((p : ℝ) - 1) * (p : ℝ) ^ eTot ℓ k + 1) :
    ((p : ℝ) - 1) / (p : ℝ) <
        ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
            Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist : ℝ) /
          ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
            Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight : ℝ) ∧
      (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u)).IsMinimalCode 1 := by
  have hk : 0 < k := by omega
  obtain ⟨_, hwmin_real, hwmax_nat, hwmax_real⟩ :=
    remark2_case5_min_max_weights hp2 hℓ hℓ2 hpℓ hk2 hord hcard hu hu5 hpe
  have hwmax_pos : 0 < (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
      Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight := by
    rw [hwmax_nat]; exact sub_mul_expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord le_rfl
  have hpow : (ℓ : ℝ) ^ k = (ℓ : ℝ) * (ℓ : ℝ) ^ (k - 1) := by
    exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel hk] : ℓ ^ k = ℓ * ℓ ^ (k - 1))
  have hne : (ℓ : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hneℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hmin' : (p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) * (2 * (ℓ : ℝ) ^ k - (ℓ : ℝ)) <
      (ℓ : ℝ) * (((p : ℝ) - 1) * (p : ℝ) ^ eTot ℓ k + 1) := by
    have hmul := mul_lt_mul_of_pos_left hmin (Nat.cast_pos.mpr hℓ.pos)
    rwa [show (ℓ : ℝ) * ((p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) * (2 * (ℓ : ℝ) ^ (k - 1) - 1)) =
        (p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) * (2 * (ℓ : ℝ) ^ k - (ℓ : ℝ)) by
      rw [hpow]; ring] at hmul
  exact remark2_minimal_of_weights hℓ hℓ2 hk hwmax_pos
    (by rw [hwmin_real, hpow]; field_simp [hne, hneℓ])
    (by rw [hwmax_real, hpow]; field_simp [hne, hneℓ]) hmin'

/-! #### Part 3: Case `(6)` (`main.tex:952`) -/

/-- Remark 2, Part 3 (`main.tex:952`): exact minimum and maximum nonzero Hamming weights of
$\mathcal{C}_{D_u}$ in Case `(6)` when $p^{e-1} \ge (\ell - 1)(q + \sqrt{q})/(2\ell^k)$. -/
theorem remark2_case6_min_max_weights {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2)
    (hpe : ((ℓ : ℝ) - 1) * ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) /
        (2 * (ℓ : ℝ) ^ k) ≤ (p : ℝ) ^ (eTot ℓ k - 1)) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist =
        p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
          p ^ (eTot ℓ k - 1) * ((ℓ - 1) * sParam p ℓ k) ∧
      ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) +
          (p : ℝ) ^ (eTot ℓ k - 1) * ((ℓ : ℝ) - 1) *
            ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight =
        p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * ((ℓ - 1) * expN p ℓ k) ∧
      ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * ((ℓ : ℝ) - 1) *
            (((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ k)) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hNpos : 0 < expN p ℓ k := expN_pos_of_ord hp hp2 hℓ hℓ2 hpℓ hk hord
  have hcℓ : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
  obtain ⟨hw2_pos, h24, h43, h31⟩ := remark2_weights_order_aux hp hp2 hℓ hℓ2 hpℓ hk hord
    (by omega) (Nat.sub_le ℓ 1) (by rwa [hcℓ])
  obtain ⟨hmin, hmax⟩ := hammingMinDist_and_hammingMaxWeight_of_four
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u))
    (weightDistribution_tracePairCode_definingSetD1_case6 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2)
    hw2_pos h24 h43 h31 (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hNpos))
  obtain ⟨hr1, hr2, _, _⟩ := table13_weights_real hp hp2 hℓ hℓ2 hpℓ hk hord
  exact ⟨hmin, by rw [hmin, hr2], hmax, by rw [hmax, hr1]⟩

/-- Remark 2, Part 3 (`main.tex:952`): under the Ashikhmin–Barg condition
$p\sqrt{q}\frac{2\ell^k - \ell + 1}{\ell - 1} < (p - 1)q + 1$, the code $\mathcal{C}_{D_u}$ in
Case `(6)` is $1$-minimal. -/
theorem remark2_case6_minimal {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2)
    (hpe : ((ℓ : ℝ) - 1) * ((p : ℝ) ^ eTot ℓ k + Real.sqrt ((p : ℝ) ^ eTot ℓ k)) /
        (2 * (ℓ : ℝ) ^ k) ≤ (p : ℝ) ^ (eTot ℓ k - 1))
    (hmin : (p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) *
        ((2 * (ℓ : ℝ) ^ k - (ℓ : ℝ) + 1) / ((ℓ : ℝ) - 1)) <
      ((p : ℝ) - 1) * (p : ℝ) ^ eTot ℓ k + 1) :
    ((p : ℝ) - 1) / (p : ℝ) <
        ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
            Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist : ℝ) /
          ((tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
            Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight : ℝ) ∧
      (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u)).IsMinimalCode 1 := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  obtain ⟨_, hwmin_real, hwmax_nat, hwmax_real⟩ :=
    remark2_case6_min_max_weights hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2 hpe
  have hwmax_pos : 0 < (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
      Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMaxWeight := by
    rw [hwmax_nat]; exact sub_mul_expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord (Nat.sub_le ℓ 1)
  have hℓ_sub_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
    linarith
  have hmin' : (p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) *
      (2 * (ℓ : ℝ) ^ k - ((ℓ : ℝ) - 1)) <
      ((ℓ : ℝ) - 1) * (((p : ℝ) - 1) * (p : ℝ) ^ eTot ℓ k + 1) := by
    have hmul := mul_lt_mul_of_pos_left hmin hℓ_sub_pos
    rwa [show ((ℓ : ℝ) - 1) * ((p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) *
          ((2 * (ℓ : ℝ) ^ k - (ℓ : ℝ) + 1) / ((ℓ : ℝ) - 1))) =
        (p : ℝ) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) * (2 * (ℓ : ℝ) ^ k - ((ℓ : ℝ) - 1)) by
      field_simp [hℓ_sub_pos.ne']; ring] at hmul
  exact remark2_minimal_of_weights hℓ hℓ2 hk hwmax_pos hwmin_real hwmax_real hmin'

end Remark2

/-! ### 4. Unconditional `GaloisField` Non-Vacuity Witnesses -/

section NonVacuity

private lemma eTot_3_2_eq : eTot 3 2 = 6 := by rw [eTot_eq (by decide) (by decide)]; decide

private lemma eTot_5_2_eq : eTot 5 2 = 20 := by rw [eTot_eq (by decide) (by decide)]; decide

private lemma orderOf_5_zmod_18 : orderOf (5 : ZMod (2 * 3 ^ 2)) = eTot 3 2 := by
  rw [eTot_3_2_eq]
  exact orderOf_eq_of_pow_and_pow_div_prime (n := 6) (by decide) fun q hq hdvd ↦ by
    rcases hq.dvd_mul.mp (show q ∣ 2 * 3 from hdvd) with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h]; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h]; decide

private lemma orderOf_3_zmod_50 : orderOf (3 : ZMod (2 * 5 ^ 2)) = eTot 5 2 := by
  rw [eTot_5_2_eq]
  exact orderOf_eq_of_pow_and_pow_div_prime (n := 20) (by decide) fun q hq hdvd ↦ by
    rcases hq.dvd_mul.mp (show q ∣ 2 ^ 2 * 5 from hdvd) with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)]; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h]; decide

/-- Unconditional `GaloisField` non-vacuity witness inhabiting all three parts of Remark 2
(`main.tex:947–953`): Case `(4)` at $(5, 3, 2, 1)$ over $\mathbb{F}_{5^6}$, Case `(5)` at
$(3, 5, 2, 2)$ over $\mathbb{F}_{3^{20}}$, and Case `(6)` at $(5, 3, 2, 2)$ over
$\mathbb{F}_{5^6}$. -/
theorem nonvacuity_remark2_minimality :
    (∃ (_ : Fact (Nat.Prime 5)) (_ : Fintype (GaloisField 5 6))
        (_ : DecidableEq (GaloisField 5 6)),
      Fintype.card (GaloisField 5 6) = 5 ^ eTot 3 2 ∧
        (tracePairCode 5 (definingSetD1 5 3 2 (Fq := GaloisField 5 6) 1)).IsMinimalCode 1) ∧
    (∃ (_ : Fact (Nat.Prime 3)) (_ : Fintype (GaloisField 3 20))
        (_ : DecidableEq (GaloisField 3 20)),
      Fintype.card (GaloisField 3 20) = 3 ^ eTot 5 2 ∧
        (tracePairCode 3 (definingSetD1 3 5 2 (Fq := GaloisField 3 20) 2)).IsMinimalCode 1) ∧
    (∃ (_ : Fact (Nat.Prime 5)) (_ : Fintype (GaloisField 5 6))
        (_ : DecidableEq (GaloisField 5 6)),
      Fintype.card (GaloisField 5 6) = 5 ^ eTot 3 2 ∧
        (tracePairCode 5 (definingSetD1 5 3 2 (Fq := GaloisField 5 6) 2)).IsMinimalCode 1) := by
  have hu1_0 : (1 : ZMod 5) ≠ 0 := by decide
  have hu1_1 : (1 : ZMod 5) ^ 2 = (eTot 3 2 : ZMod 5) ^ 2 := by rw [eTot_3_2_eq]; decide
  have hu1_2 : (1 : ZMod 5) ^ 2 ≠ ((3 ^ (2 - 1) : ℕ) : ZMod 5) ^ 2 := by decide
  have hu2_0 : (2 : ZMod 3) ≠ 0 := by decide
  have hu2_5 : (2 : ZMod 3) = (eTot 5 2 : ZMod 3) ∧
      (eTot 5 2 : ZMod 3) = ((5 ^ (2 - 1) : ℕ) : ZMod 3) :=
    ⟨by rw [eTot_5_2_eq]; decide, by rw [eTot_5_2_eq]; decide⟩
  have hu3_0 : (2 : ZMod 5) ≠ 0 := by decide
  have hu3_1 : (2 : ZMod 5) ^ 2 ≠ (eTot 3 2 : ZMod 5) ^ 2 := by rw [eTot_3_2_eq]; decide
  have hu3_2 : (2 : ZMod 5) ^ 2 = ((3 ^ (2 - 1) : ℕ) : ZMod 5) ^ 2 := by decide
  have hsqrt5 : Real.sqrt (((5 : ℕ) : ℝ) ^ eTot 3 2) = 125 := by
    rw [eTot_3_2_eq]; norm_num
    rw [show (15625 : ℝ) = 125 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt3 : Real.sqrt (((3 : ℕ) : ℝ) ^ eTot 5 2) = 59049 := by
    rw [eTot_5_2_eq]; norm_num
    rw [show (3486784401 : ℝ) = 59049 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpe4 : (((5 : ℕ) : ℝ) ^ eTot 3 2 + Real.sqrt (((5 : ℕ) : ℝ) ^ eTot 3 2)) /
      (2 * ((3 : ℕ) : ℝ) ^ 2) ≤ ((5 : ℕ) : ℝ) ^ (eTot 3 2 - 1) := by
    rw [hsqrt5, eTot_3_2_eq]; norm_num
  have hmin4 : ((5 : ℕ) : ℝ) * Real.sqrt (((5 : ℕ) : ℝ) ^ eTot 3 2) *
      (2 * ((3 : ℕ) : ℝ) ^ 2 - 1) < (((5 : ℕ) : ℝ) - 1) * ((5 : ℕ) : ℝ) ^ eTot 3 2 + 1 := by
    rw [hsqrt5, eTot_3_2_eq]; norm_num
  have hpe5 : (((3 : ℕ) : ℝ) ^ eTot 5 2 + Real.sqrt (((3 : ℕ) : ℝ) ^ eTot 5 2)) /
      (2 * ((5 : ℕ) : ℝ) ^ (2 - 1)) ≤ ((3 : ℕ) : ℝ) ^ (eTot 5 2 - 1) := by
    rw [hsqrt3, eTot_5_2_eq]; norm_num
  have hmin5 : ((3 : ℕ) : ℝ) * Real.sqrt (((3 : ℕ) : ℝ) ^ eTot 5 2) *
      (2 * ((5 : ℕ) : ℝ) ^ (2 - 1) - 1) <
      (((3 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ) ^ eTot 5 2 + 1 := by
    rw [hsqrt3, eTot_5_2_eq]; norm_num
  have hpe6 : (((3 : ℕ) : ℝ) - 1) *
      (((5 : ℕ) : ℝ) ^ eTot 3 2 + Real.sqrt (((5 : ℕ) : ℝ) ^ eTot 3 2)) /
      (2 * ((3 : ℕ) : ℝ) ^ 2) ≤ ((5 : ℕ) : ℝ) ^ (eTot 3 2 - 1) := by
    rw [hsqrt5, eTot_3_2_eq]; norm_num
  have hmin6 : ((5 : ℕ) : ℝ) * Real.sqrt (((5 : ℕ) : ℝ) ^ eTot 3 2) *
      ((2 * ((3 : ℕ) : ℝ) ^ 2 - ((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) - 1)) <
      (((5 : ℕ) : ℝ) - 1) * ((5 : ℕ) : ℝ) ^ eTot 3 2 + 1 := by
    rw [hsqrt5, eTot_3_2_eq]; norm_num
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 5 6) := Fintype.ofFinite (GaloisField 5 6)
  let _ : Fintype (GaloisField 3 20) := Fintype.ofFinite (GaloisField 3 20)
  let _ : DecidableEq (GaloisField 5 6) := Classical.decEq (GaloisField 5 6)
  let _ : DecidableEq (GaloisField 3 20) := Classical.decEq (GaloisField 3 20)
  have hcard5 : Fintype.card (GaloisField 5 6) = 5 ^ eTot 3 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 6 (by decide), eTot_3_2_eq]
  have hcard3 : Fintype.card (GaloisField 3 20) = 3 ^ eTot 5 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 20 (by decide), eTot_5_2_eq]
  refine ⟨⟨hp5, inferInstance, inferInstance, hcard5, ?_⟩,
      ⟨hp3, inferInstance, inferInstance, hcard3, ?_⟩,
      ⟨hp5, inferInstance, inferInstance, hcard5, ?_⟩⟩
  · exact (remark2_case4_minimal (p := 5) (ℓ := 3) (k := 2) (Fq := GaloisField 5 6) (by decide)
      (by decide) (by decide) (by decide) (by decide) orderOf_5_zmod_18 hcard5 (u := 1)
      hu1_0 hu1_1 hu1_2 hpe4 hmin4).2
  · exact (remark2_case5_minimal (p := 3) (ℓ := 5) (k := 2) (Fq := GaloisField 3 20) (by decide)
      (by decide) (by decide) (by decide) (by decide) orderOf_3_zmod_50 hcard3 (u := 2)
      hu2_0 (Or.inl hu2_5) hpe5 hmin5).2
  · exact (remark2_case6_minimal (p := 5) (ℓ := 3) (k := 2) (Fq := GaloisField 5 6) (by decide)
      (by decide) (by decide) (by decide) (by decide) orderOf_5_zmod_18 hcard5 (u := 2)
      hu3_0 hu3_1 hu3_2 hpe6 hmin6).2

end NonVacuity

end Papers.arxiv_2510_25578

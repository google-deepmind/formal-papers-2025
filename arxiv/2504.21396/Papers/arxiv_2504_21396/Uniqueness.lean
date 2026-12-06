module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Jochen Glück, Pavel
   Petrov, Stefan Tappe, "Square Root Operators and the Well-Posedness of Pseudodifferential
   Parabolic Models of Wave Phenomena", arXiv:2504.21396 (v1), https://arxiv.org/abs/2504.21396v1,
   DOI: https://doi.org/10.1016/j.aml.2025.109644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2504_21396.AccretiveRoot

import PaperLib.Analysis.Spectral.HolomorphicCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Uniqueness of Square Roots and Unbounded Counterexample (`arxiv-2504.21396`)

Analysis of Proposition 3.1 (`arXiv_preprint-2.tex:216-262`, `arXiv:2504.21396v1`) under standard
Lean axioms:

1. **Counterexample to the literal unbounded statement
   (`exists_squareRoot_nonunique_counterexample`)**: on the infinite-dimensional complex Hilbert
   space `lp (fun _ : ℤ ↦ ℂ) 2`, the injective quasi-nilpotent bilateral weighted shift
   `(W f)_n = 2^{-|n - 1|} f_{n - 1}` has unbounded closed densely defined inverse `C = W⁻¹` with
   empty spectrum `C.spectrum = ∅`. Consequently `B₁ = C` and `B₂ = -C` are distinct densely
   defined closed operator square roots (`IsOperatorSquareRoot A Bᵢ`) of the closed densely
   defined operator `A = C.pow 2`, even though `A.resolventSet = Set.univ` contains `(-∞, 0]`.
2. **Everywhere-defined / bounded uniqueness (`operatorSquareRoot_unique_of_domain_eq_top`)**:
   when `A.domain = ⊤` on a complex Banach space `X` and `(-∞, 0] ⊆ A.resolventSet`, `0` cannot
   lie in the spectrum of `B⁻¹ = -B.resolvent 0`, so the paper's Dunford–Taylor holomorphic
   functional calculus argument (`ContinuousLinearMap.holoCalc` with `z ↦ z ^ 2` on
   `openRightHalfPlane` and `z ↦ z ^ (2⁻¹ : ℂ)` on `Complex.slitPlane`) holds verbatim and proves
   `B₁ = B₂`.
3. **Unbounded sectorial and numerical-range uniqueness
   (`operatorSquareRoot_unique_of_isAccretive`,
   `operatorSquareRoot_unique_of_numericalRange_subset_firstQuadrant`,
   `operatorSquareRoot_unique_of_upperStrip`)**: for general unbounded operators on a complex
   Hilbert space `H`, uniqueness holds among accretive square roots when `A` is accretive with
   `0 ∈ A.resolventSet` (Kato, *Perturbation Theory for Linear Operators*, Theorem V.3.35), and
   hence among square roots with numerical range in `firstQuadrant` when `(-i) • A` is accretive
   with `0 ∈ A.resolventSet` (in particular under the hypotheses of Proposition 3.3).

## Main declarations

- `Papers.arxiv_2504_21396.exists_squareRoot_nonunique_counterexample`: concrete densely defined
  counterexample on `lp (fun _ : ℤ ↦ ℂ) 2` disproving the literal unbounded statement of
  Proposition 3.1.
- `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_domain_eq_top`: everywhere-defined
  uniqueness via the Dunford–Taylor holomorphic functional calculus.
- `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_isAccretive`: unbounded uniqueness among
  accretive operator square roots.
- `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_numericalRange_subset_firstQuadrant`,
  `Papers.arxiv_2504_21396.operatorSquareRoot_unique_of_upperStrip`: unbounded uniqueness among
  square roots with numerical range in `firstQuadrant`.

## Source correspondence

- `arXiv_preprint-2.tex` (`arXiv:2504.21396v1`):
  - Section 3, Proposition 3.1 (`arXiv_preprint-2.tex:216-262`) and discussion citing Kato
    Theorem V.3.35 (line 334).

## Formalization Notes

- In Proposition 3.1 (`arXiv_preprint-2.tex:216-262` of `arXiv:2504.21396v1`),
  line 239 claims that for an unbounded closed operator `B` with `σ(B) ⊆ {z : ℂ | 0 < z.re}`, the
  bounded inverse `B⁻¹` also satisfies `σ(B⁻¹) ⊆ {z : ℂ | 0 < z.re}`. Whenever `B` is not
  everywhere-defined (`B.domain ≠ ⊤`), `B⁻¹` is not boundedly invertible, so `0 ∈ σ(B⁻¹)`, which
  lies on the branch point of `z ↦ z^{1/2}` outside `Complex.slitPlane`. Indeed, any injective
  quasi-nilpotent bounded operator `W` with dense proper range yields `C = W⁻¹` with `σ(C) = ∅`
  and `(±C)² = A` (`exists_squareRoot_nonunique_counterexample`). Uniqueness holds either when
  `A.domain = ⊤` (`operatorSquareRoot_unique_of_domain_eq_top`) or when a numerical-range sector
  condition is imposed (`operatorSquareRoot_unique_of_isAccretive`,
  `operatorSquareRoot_unique_of_numericalRange_subset_firstQuadrant`,
  `operatorSquareRoot_unique_of_upperStrip`).
-/

public section

namespace Papers.arxiv_2504_21396

open Complex Filter Metric Set Topology
open PaperLib.LinearPMap (numericalRange)
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap

/-! ### Counterexample to unbounded spectral-only square-root uniqueness -/

section Counterexample

private noncomputable abbrev l2Z := lp (fun _ : ℤ ↦ ℂ) 2

private noncomputable def shiftWeight (k : ℤ) : ℂ :=
  (((2 : ℝ) ^ k.natAbs)⁻¹ : ℝ)

private lemma shiftWeight_ne_zero (k : ℤ) : shiftWeight k ≠ 0 := by
  dsimp only [shiftWeight]
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))

private lemma norm_shiftWeight (k : ℤ) :
    ‖shiftWeight k‖ = ((2 : ℝ) ^ k.natAbs)⁻¹ := by
  dsimp only [shiftWeight]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_shiftWeight_le_one (k : ℤ) : ‖shiftWeight k‖ ≤ 1 := by
  rw [norm_shiftWeight]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

private noncomputable def shiftZAux (d : ℤ) (f : l2Z) : l2Z :=
  ⟨fun n ↦ f (n - d), by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    exact memℓp_gen ((Equiv.subRight d).summable_iff.mpr ((lp.memℓp f).summable hp))⟩

@[simp]
private lemma shiftZAux_apply (d : ℤ) (f : l2Z) (n : ℤ) :
    shiftZAux d f n = f (n - d) := rfl

private lemma norm_shiftZAux_le (d : ℤ) (f : l2Z) : ‖shiftZAux d f‖ ≤ ‖f‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hp (norm_nonneg f) ?_
  have htsum : (∑' n : ℤ, ‖f ((Equiv.subRight d) n)‖ ^ (2 : ℝ≥0∞).toReal) =
      ∑' n : ℤ, ‖f n‖ ^ (2 : ℝ≥0∞).toReal :=
    (Equiv.subRight d).tsum_eq (fun n : ℤ ↦ ‖f n‖ ^ (2 : ℝ≥0∞).toReal)
  change (∑' n : ℤ, ‖f ((Equiv.subRight d) n)‖ ^ (2 : ℝ≥0∞).toReal) ≤ _
  rw [htsum, ← lp.norm_rpow_eq_tsum hp f]

private noncomputable def weightedShiftAux (f : l2Z) : l2Z :=
  ⟨fun n ↦ shiftWeight (n - 1) * f (n - 1),
    (lp.memℓp (shiftZAux 1 f)).mono' fun n ↦ by
      rw [norm_mul, shiftZAux_apply]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_shiftWeight_le_one (n - 1))⟩

private lemma norm_weightedShiftAux_le (f : l2Z) : ‖weightedShiftAux f‖ ≤ ‖f‖ := by
  refine (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (y := shiftZAux 1 f) fun n ↦ ?_).trans
    (norm_shiftZAux_le 1 f)
  change ‖shiftWeight (n - 1) * f (n - 1)‖ ≤ ‖f (n - 1)‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_shiftWeight_le_one (n - 1))

private noncomputable def weightedShift : l2Z →L[ℂ] l2Z :=
  LinearMap.mkContinuous
    { toFun := weightedShiftAux
      map_add' := fun f g ↦ by
        ext n
        change shiftWeight (n - 1) * (f (n - 1) + g (n - 1)) =
          shiftWeight (n - 1) * f (n - 1) + shiftWeight (n - 1) * g (n - 1)
        ring
      map_smul' := fun c f ↦ by
        ext n
        change shiftWeight (n - 1) * (c * f (n - 1)) = c * (shiftWeight (n - 1) * f (n - 1))
        ring }
    1
    (fun f ↦ by rw [one_mul]; exact norm_weightedShiftAux_le f)

@[simp]
private lemma weightedShift_apply (f : l2Z) (n : ℤ) :
    weightedShift f n = shiftWeight (n - 1) * f (n - 1) := rfl

private lemma weightedShift_injective : Function.Injective weightedShift := by
  intro f g hfg
  ext m
  have hm : weightedShift f (m + 1) = weightedShift g (m + 1) :=
    congrArg (fun u : l2Z ↦ u (m + 1)) hfg
  simp only [weightedShift_apply, add_sub_cancel_right] at hm
  exact mul_left_cancel₀ (shiftWeight_ne_zero m) hm

private lemma weightedShift_pow_apply (k : ℕ) (f : l2Z) (n : ℤ) :
    (weightedShift ^ k) f n =
      (∏ j ∈ Finset.range k, shiftWeight (n - 1 - (j : ℤ))) * f (n - (k : ℤ)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ']
      change weightedShift ((weightedShift ^ k) f) n = _
      rw [weightedShift_apply, ih (n - 1), Finset.prod_range_succ']
      have hprod : (∏ j ∈ Finset.range k, shiftWeight (n - 1 - 1 - (j : ℤ))) =
          ∏ j ∈ Finset.range k, shiftWeight (n - 1 - ((j + 1 : ℕ) : ℤ)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1
        push_cast
        ring
      have hidx : n - 1 - (k : ℤ) = n - ((k + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hprod, hidx]
      simp only [Nat.cast_zero, sub_zero]
      ring

private lemma sum_natAbs_four_mul_ge (m : ℕ) (a : ℤ) :
    m * m ≤ ∑ j ∈ Finset.range (4 * m), (a - (j : ℤ)).natAbs := by
  by_cases ha : 2 * (m : ℤ) ≤ a
  · have hsub : Finset.range m ⊆ Finset.range (4 * m) := Finset.range_mono (by omega)
    calc m * m
        = ∑ _ ∈ Finset.range m, m := by simp
      _ ≤ ∑ j ∈ Finset.range m, (a - (j : ℤ)).natAbs :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [Finset.mem_range] at hj
            omega
      _ ≤ ∑ j ∈ Finset.range (4 * m), (a - (j : ℤ)).natAbs :=
          Finset.sum_le_sum_of_subset hsub
  · have hsub : Finset.Ico (3 * m) (4 * m) ⊆ Finset.range (4 * m) :=
      fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    calc m * m
        = (4 * m - 3 * m) * m := by congr 1; omega
      _ = ∑ _ ∈ Finset.Ico (3 * m) (4 * m), m := by simp
      _ ≤ ∑ j ∈ Finset.Ico (3 * m) (4 * m), (a - (j : ℤ)).natAbs :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [Finset.mem_Ico] at hj
            omega
      _ ≤ ∑ j ∈ Finset.range (4 * m), (a - (j : ℤ)).natAbs :=
          Finset.sum_le_sum_of_subset hsub

private lemma norm_prod_shiftWeight_four_mul_le (m : ℕ) (a : ℤ) :
    ‖∏ j ∈ Finset.range (4 * m), shiftWeight (a - (j : ℤ))‖ ≤ ((2 : ℝ) ^ (m * m))⁻¹ := by
  rw [norm_prod]
  simp_rw [norm_shiftWeight]
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (sum_natAbs_four_mul_ge m a))

private lemma norm_weightedShift_pow_four_mul_le (m : ℕ) :
    ‖weightedShift ^ (4 * m)‖ ≤ ((2 : ℝ) ^ (m * m))⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  let c : ℂ := (((2 : ℝ) ^ (m * m))⁻¹ : ℝ)
  have hc_norm : ‖c‖ = ((2 : ℝ) ^ (m * m))⁻¹ := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hmono : ‖(weightedShift ^ (4 * m)) f‖ ≤ ‖c • shiftZAux (4 * (m : ℤ)) f‖ := by
    refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ ?_
    rw [weightedShift_pow_apply, norm_mul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      hc_norm, shiftZAux_apply, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (norm_prod_shiftWeight_four_mul_le m (n - 1)) (norm_nonneg _)
  calc ‖(weightedShift ^ (4 * m)) f‖
      ≤ ‖c • shiftZAux (4 * (m : ℤ)) f‖ := hmono
    _ ≤ ‖c‖ * ‖shiftZAux (4 * (m : ℤ)) f‖ :=
        lp.norm_const_smul_le (by norm_num : (2 : ℝ≥0∞) ≠ 0) c _
    _ ≤ ((2 : ℝ) ^ (m * m))⁻¹ * ‖f‖ := by
        rw [hc_norm]
        exact mul_le_mul_of_nonneg_left (norm_shiftZAux_le _ f) (by positivity)

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (T : R) (k : ℕ) :
    (1 - T) * (∑ j ∈ Finset.range k, T ^ j) = 1 - T ^ k ∧
      (∑ j ∈ Finset.range k, T ^ j) * (1 - T) = 1 - T ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨ihL, ihR⟩
      rw [Finset.sum_range_succ, mul_add, ihL, add_mul, ihR, sub_mul, one_mul, mul_sub, mul_one,
        ← pow_succ', ← pow_succ]
      constructor <;> abel

private lemma smul_pow_clm (z : ℂ) (S : l2Z →L[ℂ] l2Z) (k : ℕ) :
    (z • S) ^ k = (z ^ k) • (S ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ih, pow_succ', pow_succ']
      refine ContinuousLinearMap.ext fun f ↦ ?_
      change z • S (z ^ k • (S ^ k) f) = (z * z ^ k) • S ((S ^ k) f)
      rw [map_smul, smul_smul]

private lemma isUnit_one_sub_smul_weightedShift (z : ℂ) :
    IsUnit ((1 : l2Z →L[ℂ] l2Z) - z • weightedShift) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ ^ 4)
  let m : ℕ := N + 1
  have hm_ne : m ≠ 0 := Nat.succ_ne_zero N
  have hz4_lt : ‖z‖ ^ 4 < (2 : ℝ) ^ m := by
    have h1 : (N : ℝ) < ((2 ^ N : ℕ) : ℝ) := Nat.cast_lt.mpr Nat.lt_two_pow_self
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1
    have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
    exact hN.trans (h1.trans_le h2)
  have hpow_lt : (‖z‖ ^ 4) ^ m < (2 : ℝ) ^ (m * m) := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ hz4_lt (by positivity) hm_ne
  let T : l2Z →L[ℂ] l2Z := z • weightedShift
  have hnorm_Tk : ‖T ^ (4 * m)‖ < 1 := by
    have hT_pow : T ^ (4 * m) = (z ^ (4 * m)) • (weightedShift ^ (4 * m)) :=
      smul_pow_clm z weightedShift (4 * m)
    rw [hT_pow, norm_smul, norm_pow, pow_mul]
    calc (‖z‖ ^ 4) ^ m * ‖weightedShift ^ (4 * m)‖
        ≤ (‖z‖ ^ 4) ^ m * ((2 : ℝ) ^ (m * m))⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_weightedShift_pow_four_mul_le m) (by positivity)
      _ < (2 : ℝ) ^ (m * m) * ((2 : ℝ) ^ (m * m))⁻¹ :=
          mul_lt_mul_of_pos_right hpow_lt (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hnorm_Tk
  let S : l2Z →L[ℂ] l2Z := ∑ j ∈ Finset.range (4 * m), T ^ j
  obtain ⟨hL, hR⟩ := one_sub_mul_geom_sum T (4 * m)
  rw [← hu] at hL hR
  let r : l2Z →L[ℂ] l2Z := S * ↑u⁻¹
  let l : l2Z →L[ℂ] l2Z := ↑u⁻¹ * S
  have hr : (1 - T) * r = 1 := by
    dsimp only [r]
    rw [← mul_assoc, hL, Units.mul_inv]
  have hl : l * (1 - T) = 1 := by
    dsimp only [l]
    rw [mul_assoc, hR, Units.inv_mul]
  have hlr : l = r := by
    calc l = l * 1 := (mul_one l).symm
      _ = l * ((1 - T) * r) := by rw [hr]
      _ = (l * (1 - T)) * r := (mul_assoc l (1 - T) r).symm
      _ = r := by rw [hl, one_mul]
  exact ⟨⟨1 - T, r, hr, hlr ▸ hl⟩, rfl⟩

private noncomputable def invWeightedShift : l2Z →ₗ.[ℂ] l2Z where
  domain := LinearMap.range weightedShift.toLinearMap
  toFun :=
    (LinearEquiv.ofInjective weightedShift.toLinearMap weightedShift_injective).symm.toLinearMap

private lemma weightedShift_invWeightedShift (x : invWeightedShift.domain) :
    weightedShift (invWeightedShift x) = (x : l2Z) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective weightedShift.toLinearMap
    weightedShift_injective).apply_symm_apply x)

private lemma invWeightedShift_weightedShift (y : l2Z) :
    invWeightedShift ⟨weightedShift y, ⟨y, rfl⟩⟩ = y :=
  (LinearEquiv.ofInjective weightedShift.toLinearMap weightedShift_injective).symm_apply_apply y

private lemma mem_resolventSet_invWeightedShift (z : ℂ) :
    z ∈ invWeightedShift.resolventSet := by
  obtain ⟨v, hv⟩ := isUnit_one_sub_smul_weightedShift z
  let U : l2Z →L[ℂ] l2Z := ↑v⁻¹
  have hvU : ((1 : l2Z →L[ℂ] l2Z) - z • weightedShift) * U = 1 := by
    rw [← hv, Units.mul_inv]
  have hUv : U * ((1 : l2Z →L[ℂ] l2Z) - z • weightedShift) = 1 := by
    rw [← hv, Units.inv_mul]
  let R : l2Z →L[ℂ] l2Z := -(weightedShift ∘L U)
  have hres : LinearPMap.IsResolventAt invWeightedShift z R := by
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · exact ⟨-(U y), by simp [R]⟩
    · have hdom : (⟨R y, ⟨-(U y), by simp [R]⟩⟩ : invWeightedShift.domain) =
          ⟨weightedShift (-(U y)), ⟨-(U y), rfl⟩⟩ := by
        ext; simp [R]
      rw [hdom, invWeightedShift_weightedShift]
      have happ := congrArg (fun S : l2Z →L[ℂ] l2Z ↦ S y) hvU
      change U y - z • weightedShift (U y) = y at happ
      change z • (-(weightedShift (U y))) - -(U y) = y
      calc z • (-(weightedShift (U y))) - -(U y)
          = U y - z • weightedShift (U y) := by module
        _ = y := happ
    · have hx : (x : l2Z) = weightedShift (invWeightedShift x) :=
        (weightedShift_invWeightedShift x).symm
      have harg : z • (x : l2Z) - invWeightedShift x =
          -(((1 : l2Z →L[ℂ] l2Z) - z • weightedShift) (invWeightedShift x)) := by
        rw [hx]
        change z • weightedShift (invWeightedShift x) - invWeightedShift x =
          -(invWeightedShift x - z • weightedShift (invWeightedShift x))
        module
      have happ := congrArg (fun S : l2Z →L[ℂ] l2Z ↦ S (invWeightedShift x)) hUv
      change U (((1 : l2Z →L[ℂ] l2Z) - z • weightedShift) (invWeightedShift x)) =
        invWeightedShift x at happ
      rw [harg]
      change -(weightedShift (U (-(((1 : l2Z →L[ℂ] l2Z) - z • weightedShift)
        (invWeightedShift x))))) = (x : l2Z)
      rw [map_neg, map_neg, neg_neg, happ, ← hx]
  exact hres.mem_resolventSet

private lemma weightedShift_single_preimage (n : ℤ) (c : ℂ) :
    weightedShift (lp.single 2 (n - 1) (((2 : ℝ) ^ (n - 1).natAbs : ℝ) * c)) =
      lp.single 2 n c := by
  ext k
  rw [weightedShift_apply, lp.single_apply, lp.single_apply]
  by_cases hkn : k = n
  · subst hkn
    simp only [Pi.single_eq_same, shiftWeight]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one,
      one_mul]
  · have hsub : k - 1 ≠ n - 1 := fun h ↦ hkn (by omega)
    rw [Pi.single_eq_of_ne hsub, Pi.single_eq_of_ne hkn, mul_zero]

private lemma single_mem_pow_two_invWeightedShift (n : ℤ) (c : ℂ) :
    lp.single 2 n c ∈ (invWeightedShift.pow 2).domain := by
  let d₁ : ℂ := ((2 : ℝ) ^ (n - 1).natAbs : ℝ) * c
  let d₂ : ℂ := ((2 : ℝ) ^ (n - 1 - 1).natAbs : ℝ) * d₁
  let u₂ : l2Z := lp.single 2 (n - 1 - 1) d₂
  have hu₂ : weightedShift u₂ = lp.single 2 (n - 1) d₁ :=
    weightedShift_single_preimage (n - 1) d₁
  have hu₁ : weightedShift (weightedShift u₂) = lp.single 2 n c := by
    rw [hu₂]
    exact weightedShift_single_preimage n c
  rw [← hu₁, mem_domain_pow_two_iff]
  refine ⟨⟨weightedShift u₂, rfl⟩, ?_⟩
  rw [invWeightedShift_weightedShift]
  exact ⟨u₂, rfl⟩

/-- There exists a closed densely defined linear operator `A` on the separable complex Hilbert
space `lp (fun _ : ℤ ↦ ℂ) 2` whose resolvent set contains `(-∞, 0]` (in fact equals `Set.univ`),
together with two distinct densely defined operator square roots `B₁` and `B₂` of `A` satisfying
`IsOperatorSquareRoot A B₁` and `IsOperatorSquareRoot A B₂`. -/
theorem exists_squareRoot_nonunique_counterexample :
    ∃ (A B₁ B₂ : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2),
      A.IsClosed ∧
      Dense (A.domain : Set (lp (fun _ : ℤ ↦ ℂ) 2)) ∧
      (∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ A.resolventSet) ∧
      Dense (B₁.domain : Set (lp (fun _ : ℤ ↦ ℂ) 2)) ∧
      Dense (B₂.domain : Set (lp (fun _ : ℤ ↦ ℂ) 2)) ∧
      IsOperatorSquareRoot A B₁ ∧
      IsOperatorSquareRoot A B₂ ∧
      B₁ ≠ B₂ := by
  let B₁ : l2Z →ₗ.[ℂ] l2Z := invWeightedShift
  let B₂ : l2Z →ₗ.[ℂ] l2Z := -invWeightedShift
  let A : l2Z →ₗ.[ℂ] l2Z := invWeightedShift.pow 2
  have hB₁_res : ∀ z : ℂ, z ∈ B₁.resolventSet := mem_resolventSet_invWeightedShift
  have hB₂_res : ∀ z : ℂ, z ∈ B₂.resolventSet := fun z ↦ by
    dsimp only [B₂]
    rw [← neg_neg z, LinearPMap.mem_resolventSet_neg_iff]
    exact mem_resolventSet_invWeightedShift (-z)
  have hB₁_cl : B₁.IsClosed :=
    (LinearPMap.mem_resolventSet_iff_isClosed_and_bijective.mp (hB₁_res 0)).1
  have hB₂_cl : B₂.IsClosed :=
    (LinearPMap.mem_resolventSet_iff_isClosed_and_bijective.mp (hB₂_res 0)).1
  have hB₁_spec : B₁.spectrum ⊆ rightHalfPlane := fun z hz ↦
    False.elim (((B₁.mem_spectrum_iff z).mp hz) (hB₁_res z))
  have hB₂_spec : B₂.spectrum ⊆ rightHalfPlane := fun z hz ↦
    False.elim (((B₂.mem_spectrum_iff z).mp hz) (hB₂_res z))
  have hA_neg : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ A.resolventSet := fun t ht ↦ by
    let z : ℂ := Complex.I * (Real.sqrt (-t) : ℂ)
    have hz_sq : z ^ 2 = (t : ℂ) := by
      dsimp only [z]
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      push_cast
      ring
    rw [← hz_sq]
    exact (mem_resolventSet_pow_two (hB₁_res z) (hB₁_res (-z))).1
  have hA_cl : A.IsClosed :=
    (LinearPMap.mem_resolventSet_iff_isClosed_and_bijective.mp (hA_neg 0 le_rfl)).1
  have hA_dense : Dense (A.domain : Set l2Z) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro g hg
    ext n
    have h0 : ⟪lp.single 2 n (1 : ℂ), g⟫_ℂ = 0 :=
      hg (lp.single 2 n (1 : ℂ)) (single_mem_pow_two_invWeightedShift n 1)
    rw [lp.inner_single_left] at h0
    simpa using h0
  have hB₁_dense : Dense (B₁.domain : Set l2Z) :=
    hA_dense.mono fun _ hx ↦ mem_domain_of_mem_pow_two hx
  have hB₂_dense : Dense (B₂.domain : Set l2Z) := by
    dsimp only [B₂]
    rwa [LinearPMap.neg_domain]
  have hB₁_sqrt : IsOperatorSquareRoot A B₁ :=
    (isOperatorSquareRoot_iff A B₁).mpr ⟨hB₁_cl, rfl, hB₁_spec⟩
  have hB₂_sqrt : IsOperatorSquareRoot A B₂ :=
    (isOperatorSquareRoot_iff A B₂).mpr ⟨hB₂_cl, neg_pow_two invWeightedShift, hB₂_spec⟩
  have hne : B₁ ≠ B₂ := by
    intro heq
    let y : l2Z := lp.single 2 (0 : ℤ) (1 : ℂ)
    have hmem : weightedShift y ∈ B₁.domain := ⟨y, rfl⟩
    have h_ext := (LinearPMap.ext_iff.mp heq).2
    have happ : B₁ ⟨weightedShift y, hmem⟩ = B₂ ⟨weightedShift y, hmem⟩ :=
      @h_ext (weightedShift y) hmem hmem
    change invWeightedShift ⟨weightedShift y, hmem⟩ =
      -invWeightedShift ⟨weightedShift y, hmem⟩ at happ
    rw [invWeightedShift_weightedShift] at happ
    have hy0 : y 0 = (-y) 0 := congrArg (fun u : l2Z ↦ u 0) happ
    simp only [y, lp.coeFn_neg, Pi.neg_apply, lp.single_apply, Pi.single_eq_same] at hy0
    norm_num at hy0
  exact ⟨A, B₁, B₂, hA_cl, hA_dense, hA_neg, hB₁_dense, hB₂_dense, hB₁_sqrt, hB₂_sqrt, hne⟩

end Counterexample

/-! ### Everywhere-defined uniqueness via the Dunford–Taylor holomorphic calculus -/

section BoundedHolomorphicUniqueness

/-- If `A : X →ₗ.[ℂ] X` is an everywhere-defined linear operator (`A.domain = ⊤`) on a complex
Banach space `X` whose resolvent set contains `(-∞, 0]`, then `A` admits at most one operator
square root: any `B₁, B₂` satisfying `IsOperatorSquareRoot A B₁` and `IsOperatorSquareRoot A B₂`
satisfy `B₁ = B₂`. -/
theorem operatorSquareRoot_unique_of_domain_eq_top {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A B₁ B₂ : X →ₗ.[ℂ] X}
    (hdom : A.domain = ⊤) (hneg : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ A.resolventSet)
    (hB₁ : IsOperatorSquareRoot A B₁) (hB₂ : IsOperatorSquareRoot A B₂) :
    B₁ = B₂ := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have hdom_eq : B₁.domain = B₂.domain := by
      ext x
      simp [Subsingleton.elim x 0]
    exact LinearPMap.ext hdom_eq fun _ _ _ ↦ Subsingleton.elim _ _
  have hA0 : (0 : ℂ) ∈ A.resolventSet := hneg 0 le_rfl
  let R_A : X →L[ℂ] X := -A.resolvent 0
  let f : ℂ → ℂ := fun z ↦ z ^ 2
  let g : ℂ → ℂ := fun z ↦ z ^ (2⁻¹ : ℂ)
  have hf_diff : DifferentiableOn ℂ f openRightHalfPlane :=
    (differentiable_id.pow 2).differentiableOn
  have hg_diff : DifferentiableOn ℂ g Complex.slitPlane :=
    differentiableOn_id.cpow_const fun _ hz ↦ hz
  have hUV : Set.MapsTo f openRightHalfPlane Complex.slitPlane :=
    fun _ hz ↦ sq_mem_slitPlane_of_mem_openRightHalfPlane hz
  have h_inv_eq : ∀ {B : X →ₗ.[ℂ] X}, IsOperatorSquareRoot A B →
      ∃ hB0 : (0 : ℂ) ∈ B.resolventSet,
        -B.resolvent 0 = ContinuousLinearMap.holoCalc Complex.slitPlane g R_A := by
    intro B hB
    obtain ⟨hBcl, hBsq, _⟩ := (isOperatorSquareRoot_iff A B).mp hB
    have hB_open : B.spectrum ⊆ openRightHalfPlane :=
      spectrum_pow_two_subset_openRightHalfPlane hneg hB
    have hB0 : (0 : ℂ) ∈ B.resolventSet :=
      zero_mem_resolventSet_of_isOperatorSquareRoot hneg hB
    refine ⟨hB0, ?_⟩
    have hB_dom : B.domain = ⊤ :=
      top_unique fun x _ ↦ mem_domain_of_mem_pow_two (hBsq.symm ▸ hdom.symm ▸ Submodule.mem_top)
    let B_lin : X →ₗ[ℂ] X :=
      { toFun := fun x ↦ B ⟨x, hB_dom ▸ Submodule.mem_top⟩
        map_add' := fun x y ↦ by
          have hxy : (⟨x + y, hB_dom ▸ Submodule.mem_top⟩ : B.domain) =
              ⟨x, hB_dom ▸ Submodule.mem_top⟩ + ⟨y, hB_dom ▸ Submodule.mem_top⟩ := rfl
          rw [hxy, LinearPMap.map_add]
        map_smul' := fun c x ↦ by
          have hcx : (⟨c • x, hB_dom ▸ Submodule.mem_top⟩ : B.domain) =
              c • ⟨x, hB_dom ▸ Submodule.mem_top⟩ := rfl
          rw [hcx, LinearPMap.map_smul, RingHom.id_apply] }
    have hB_lin_closed : IsClosed (B_lin.graph : Set (X × X)) := by
      have hgraph : (B_lin.graph : Set (X × X)) = (B.graph : Set (X × X)) := by
        ext ⟨x, y⟩
        simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff, B_lin,
          LinearMap.coe_mk, AddHom.coe_mk]
        exact ⟨fun hy ↦ ⟨⟨x, hB_dom ▸ Submodule.mem_top⟩, rfl, hy.symm⟩,
          fun ⟨⟨x', hx'⟩, hx_eq, hy⟩ ↦ by subst hx_eq; exact hy.symm⟩
      rw [hgraph]
      exact hBcl
    let B_clm : X →L[ℂ] X := ContinuousLinearMap.ofIsClosedGraph hB_lin_closed
    have hB_clm_apply : ∀ x : X, B_clm x = B ⟨x, hB_dom ▸ Submodule.mem_top⟩ := fun x ↦
      congrFun (ContinuousLinearMap.coeFn_ofIsClosedGraph hB_lin_closed) x
    have hB_eq_top : B = B_clm.toLinearMap.toPMap ⊤ :=
      LinearPMap.ext hB_dom fun x hx _ ↦ (hB_clm_apply x).symm
    let R_B : X →L[ℂ] X := -B.resolvent 0
    have hB_mul_RB : B_clm * R_B = 1 := by
      ext y
      change B_clm (-(B.resolvent 0 y)) = y
      rw [map_neg, hB_clm_apply]
      have hsub := LinearPMap.smul_sub_apply_resolvent hB0 y
      simp only [zero_smul, zero_sub] at hsub
      exact hsub
    have hRB_mul_B : R_B * B_clm = 1 := by
      ext x
      change -(B.resolvent 0 (B_clm x)) = x
      rw [hB_clm_apply]
      have hsub := LinearPMap.resolvent_smul_sub_apply hB0 ⟨x, hB_dom ▸ Submodule.mem_top⟩
      simpa using hsub
    have hRB_unit : IsUnit R_B := ⟨⟨R_B, B_clm, hRB_mul_B, hB_mul_RB⟩, rfl⟩
    have hRB_sq : R_B ^ 2 = R_A := by
      obtain ⟨_, hpow⟩ := mem_resolventSet_pow_two hB0 (by simpa using hB0)
      simp only [sq, mul_zero, neg_zero, hBsq] at hpow
      dsimp only [R_B, R_A]
      change (-B.resolvent 0) ∘L (-B.resolvent 0) = -A.resolvent 0
      rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg, hpow, neg_neg]
    have hspec_RB : _root_.spectrum ℂ R_B ⊆ openRightHalfPlane := by
      intro μ hμ
      have hμ_ne : μ ≠ 0 := by
        intro h0
        subst h0
        apply _root_.spectrum.mem_iff.mp hμ
        rw [map_zero, zero_sub]
        exact hRB_unit.neg
      have hinv_spec : μ⁻¹ ∈ B.spectrum := by
        rw [LinearPMap.mem_spectrum_iff]
        intro hinv_res
        rw [hB_eq_top, B_clm.mem_resolventSet_toPMap_top_iff] at hinv_res
        have hunit_inv : IsUnit (algebraMap ℂ (X →L[ℂ] X) μ⁻¹ - B_clm) := hinv_res
        have hfac : ((-μ) • R_B) * (algebraMap ℂ (X →L[ℂ] X) μ⁻¹ - B_clm) =
            algebraMap ℂ (X →L[ℂ] X) μ - R_B := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_sub,
            smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, neg_mul, mul_inv_cancel₀ hμ_ne,
            neg_one_smul, smul_mul_assoc, hRB_mul_B, neg_smul, sub_neg_eq_add, add_comm,
            sub_eq_add_neg]
        have hunit_left : IsUnit ((-μ) • R_B) := by
          rw [Algebra.smul_def]
          exact ((neg_ne_zero.mpr hμ_ne).isUnit.map (algebraMap ℂ (X →L[ℂ] X))).mul hRB_unit
        exact _root_.spectrum.mem_iff.mp hμ (hfac ▸ hunit_left.mul hunit_inv)
      have hre_inv : 0 < (μ⁻¹).re := mem_openRightHalfPlane_iff.mp (hB_open hinv_spec)
      rw [Complex.inv_re] at hre_inv
      rw [mem_openRightHalfPlane_iff]
      exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hμ_ne)).mp hre_inv
    have hcomp := (ContinuousLinearMap.holoCalc_comp isOpen_openRightHalfPlane
      Complex.isOpen_slitPlane hspec_RB hf_diff hUV hg_diff (T := R_B)).2
    have hf_calc : ContinuousLinearMap.holoCalc openRightHalfPlane f R_B = R_A := by
      dsimp only [f]
      rw [ContinuousLinearMap.holoCalc_pow isOpen_openRightHalfPlane hspec_RB 2, hRB_sq]
    have hgf_calc : ContinuousLinearMap.holoCalc openRightHalfPlane (g ∘ f) R_B = R_B := by
      calc ContinuousLinearMap.holoCalc openRightHalfPlane (g ∘ f) R_B
          = ContinuousLinearMap.holoCalc openRightHalfPlane id R_B :=
            ContinuousLinearMap.holoCalc_congr isOpen_openRightHalfPlane hspec_RB fun z hz ↦
              Complex.sq_cpow_two_inv (mem_openRightHalfPlane_iff.mp hz)
        _ = R_B := ContinuousLinearMap.holoCalc_id isOpen_openRightHalfPlane hspec_RB
    rw [hf_calc, hgf_calc] at hcomp
    exact hcomp
  obtain ⟨hB₁_0, hB₁_eq⟩ := h_inv_eq hB₁
  obtain ⟨hB₂_0, hB₂_eq⟩ := h_inv_eq hB₂
  exact eq_of_resolvent_eq hB₁_0 hB₂_0 (neg_inj.mp (hB₁_eq.trans hB₂_eq.symm))

end BoundedHolomorphicUniqueness

/-! ### Unbounded sectorial and numerical-range uniqueness -/

section SectorialUniqueness

/-- If `A : H →ₗ.[ℂ] H` is an accretive operator on a complex Hilbert space `H` with
`0 ∈ A.resolventSet`, then `A` admits at most one accretive operator square root. -/
theorem operatorSquareRoot_unique_of_isAccretive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B₁ B₂ : H →ₗ.[ℂ] H}
    (hA_acc : A.IsAccretive) (hA_zero : (0 : ℂ) ∈ A.resolventSet)
    (hB₁ : IsOperatorSquareRoot A B₁) (hB₁_acc : B₁.IsAccretive)
    (hB₂ : IsOperatorSquareRoot A B₂) (hB₂_acc : B₂.IsAccretive) :
    B₁ = B₂ := by
  obtain ⟨hB₁_cl, hB₁_sq, _⟩ := (isOperatorSquareRoot_iff A B₁).mp hB₁
  obtain ⟨hB₂_cl, hB₂_sq, _⟩ := (isOperatorSquareRoot_iff A B₂).mp hB₂
  exact accretiveSqrt_unique hA_acc hA_zero hB₁_cl hB₁_acc hB₁_sq hB₂_cl hB₂_acc hB₂_sq

/-- If `A : H →ₗ.[ℂ] H` on a complex Hilbert space `H` satisfies `((-Complex.I) • A).IsAccretive`
and `0 ∈ A.resolventSet`, then any two closed operators `B₁, B₂` with `B₁.pow 2 = A`,
`B₂.pow 2 = A`, `numericalRange B₁ ⊆ firstQuadrant`, and `numericalRange B₂ ⊆ firstQuadrant`
coincide. -/
theorem operatorSquareRoot_unique_of_numericalRange_subset_firstQuadrant {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A B₁ B₂ : H →ₗ.[ℂ] H}
    (hA_acc : ((-Complex.I) • A).IsAccretive) (hA_zero : (0 : ℂ) ∈ A.resolventSet)
    (hB₁_cl : B₁.IsClosed) (hB₁_sq : B₁.pow 2 = A)
    (hB₁_num : numericalRange B₁ ⊆ firstQuadrant)
    (hB₂_cl : B₂.IsClosed) (hB₂_sq : B₂.pow 2 = A)
    (hB₂_num : numericalRange B₂ ⊆ firstQuadrant) :
    B₁ = B₂ := by
  let ω : ℂ := Complex.exp (Complex.I * (Real.pi / 4))
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_inv_ne : ω⁻¹ ≠ 0 := inv_ne_zero hω_ne
  have hω_inv_unit : IsUnit ω⁻¹ := hω_inv_ne.isUnit
  have hnegI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hT_zero : (0 : ℂ) ∈ ((-Complex.I) • A).resolventSet := by
    rw [mem_resolventSet_smul_iff hnegI_ne, mul_zero]
    exact hA_zero
  have hrot_acc : ∀ {B : H →ₗ.[ℂ] H}, numericalRange B ⊆ firstQuadrant →
      (ω⁻¹ • B).IsAccretive := by
    intro B hB_num
    rw [isAccretive_iff_numericalRange_subset_rightHalfPlane, numericalRange_smul]
    rintro _ ⟨w, hw, rfl⟩
    have hq : ω⁻¹ * w ∈ quarterSector := by
      apply exp_I_pi_div_four_mul_mem_firstQuadrant_iff.mp
      change ω * (ω⁻¹ * w) ∈ firstQuadrant
      rw [mul_inv_cancel_left₀ hω_ne]
      exact hB_num hw
    exact quarterSector_subset_rightHalfPlane hq
  have hrot_sq : ∀ {B : H →ₗ.[ℂ] H}, B.pow 2 = A →
      (ω⁻¹ • B).pow 2 = (-Complex.I) • A := by
    intro B hB_sq
    rw [smul_pow_two ω⁻¹ hω_inv_unit B, hB_sq, inv_pow]
    dsimp only [ω]
    rw [exp_I_pi_div_four_sq, Complex.inv_I]
  have heq : ω⁻¹ • B₁ = ω⁻¹ • B₂ :=
    accretiveSqrt_unique hA_acc hT_zero
      (isClosed_smul hB₁_cl hω_inv_ne) (hrot_acc hB₁_num) (hrot_sq hB₁_sq)
      (isClosed_smul hB₂_cl hω_inv_ne) (hrot_acc hB₂_num) (hrot_sq hB₂_sq)
  calc B₁ = (ω * ω⁻¹) • B₁ := by rw [mul_inv_cancel₀ hω_ne, one_smul]
    _ = ω • (ω⁻¹ • B₁) := mul_smul ω ω⁻¹ B₁
    _ = ω • (ω⁻¹ • B₂) := by rw [heq]
    _ = (ω * ω⁻¹) • B₂ := (mul_smul ω ω⁻¹ B₂).symm
    _ = B₂ := by rw [mul_inv_cancel₀ hω_ne, one_smul]

/-- If `A : H →ₗ.[ℂ] H` on a complex Hilbert space `H` satisfies
`A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ` for some `δ > 0`, then any two
operator square roots `B₁, B₂` of `A` whose numerical ranges lie in `firstQuadrant` are equal. -/
theorem operatorSquareRoot_unique_of_upperStrip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B₁ B₂ : H →ₗ.[ℂ] H}
    {δ : ℝ} (hδ : 0 < δ)
    (hA_strip : A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ)
    (hB₁ : IsOperatorSquareRoot A B₁) (hB₁_num : numericalRange B₁ ⊆ firstQuadrant)
    (hB₂ : IsOperatorSquareRoot A B₂) (hB₂_num : numericalRange B₂ ⊆ firstQuadrant) :
    B₁ = B₂ := by
  have hspec_strip : A.spectrum ⊆ upperStrip δ := subset_union_left.trans hA_strip
  have hnum_strip : numericalRange A ⊆ upperStrip δ :=
    subset_closure.trans (subset_union_right.trans hA_strip)
  have hA_acc : ((-Complex.I) • A).IsAccretive := by
    rw [isAccretive_iff_numericalRange_subset_rightHalfPlane, numericalRange_smul]
    rintro _ ⟨w, hw, rfl⟩
    rw [neg_I_mul_mem_rightHalfPlane_iff]
    exact hδ.le.trans (mem_upperStrip_iff.mp (hnum_strip hw))
  have hA_zero : (0 : ℂ) ∈ A.resolventSet := by
    by_contra h0_not
    have h0_im : δ ≤ (0 : ℂ).im :=
      mem_upperStrip_iff.mp (hspec_strip ((LinearPMap.mem_spectrum_iff A 0).mpr h0_not))
    simp only [Complex.zero_im] at h0_im
    linarith
  obtain ⟨hB₁_cl, hB₁_sq, _⟩ := (isOperatorSquareRoot_iff A B₁).mp hB₁
  obtain ⟨hB₂_cl, hB₂_sq, _⟩ := (isOperatorSquareRoot_iff A B₂).mp hB₂
  exact operatorSquareRoot_unique_of_numericalRange_subset_firstQuadrant hA_acc hA_zero
    hB₁_cl hB₁_sq hB₁_num hB₂_cl hB₂_sq hB₂_num

end SectorialUniqueness

end Papers.arxiv_2504_21396

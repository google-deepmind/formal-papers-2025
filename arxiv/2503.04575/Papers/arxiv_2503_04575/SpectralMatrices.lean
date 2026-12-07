module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04575.FractionalKernel

import PaperLib.Analysis.RadonTransform.AbelFunkInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Matrices, Main Expansion Formula, and Scaling Laws

Formalization under standard Lean axioms of the spectral matrices `A^α` (`mulPowerMatrix`),
`P^{-β}` (`rlFracMatrix`), `P^{-1}` (`rlIntegralOneMatrix`), and `K^H` (`fbmKernelMatrix`),
their column expansions, symmetry/skew-symmetry properties, safe recurrence forms, the explicit
main theorem for `K_{ij}^H`, the Brownian motion reduction `H = 1 / 2`, and the `T^{H + 1 / 2}`
self-similarity scaling law from Konstantin A. Rybakov, *On Approximate Representation of
Fractional Brownian Motion* (`arXiv:2503.04575v3`,
`Rybakov_arXiv_v3.tex`).

## Main declarations

- **Power-weight multiplication matrix `A^α`**: `mulPowerMatrix`, `mulPowerMatrix_symm`,
  `mulPowerMatrix_zero`, `mulPowerMatrix_eq_sum`, `mulPowerRecTerm`, `mulPowerMatrix_eq_prod`,
  `mulPowerMatrix_eq_safe_prod`, `mulPowerMatrix_eq_safe_rec`.
- **Riemann–Liouville fractional matrix `P^{-β}` & `P^{-1}`**: `rlFracMatrix`,
  `rlFracMatrix_eq_integral_rlFracIntegral`, `rlFracMatrix_zero`, `rlFracMatrix_eq_sum`,
  `rlFracMatrix_skew_symm`, `rlFracRecTerm`, `rlFracMatrix_eq_prod`,
  `rlFracMatrix_eq_safe_prod`, `rlFracMatrix_eq_safe_rec`, `rlIntegralOneMatrix`,
  `rlFracMatrix_one_eq_rlIntegralOneMatrix`, `integral_Icc_hatLegendrePoly_mul_integral_Ioo`.
- **Kernel expansion matrix `K^H` & Theorem 1**: `fbmKernelMatrix`,
  `fbmKernelMatrix_eq_integral_prod`, `fbmKernelMatrix_eq_sum`, `fbmKernelRecTerm`,
  `fbmKernelMatrix_eq_expanded`.
- **Brownian motion case & self-similarity scaling**: `fbmKernelMatrix_half_eq`,
  `fbmKernelMatrix_mul_scale`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 2 (Eq. (5), line 138); Section 3 (Eqs. (14)–(19), lines 214–279); Section 4 (Theorem 1,
Eqs. (21)–(22), lines 292–382; Remark 1 and
self-similarity scaling, lines 384–391).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Filter Finset MeasureTheory Polynomial Set
open scoped BigOperators ENNReal Nat NNReal Topology

/-! ### 1. Combinatorial and Integrability Helpers -/

private lemma risingFactorial_eq_prod_Icc (α : ℝ) (k : ℕ) :
    risingFactorial α k = ∏ m ∈ Finset.Icc 1 k, (α + (m : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [risingFactorial_succ, Finset.prod_Icc_succ_top (Nat.succ_pos k), ih]
    push_cast; ring

private lemma factorial_eq_prod_Icc (k : ℕ) :
    (k ! : ℝ) = ∏ m ∈ Finset.Icc 1 k, (m : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, mul_comm]

private lemma gamma_add_nat_eq_mul_risingFactorial {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Real.Gamma (α + (k : ℝ)) = Real.Gamma α * risingFactorial α k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add_one, ← add_assoc,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k]), ih, risingFactorial_succ]
    ring

private lemma integrableOn_hatLegendrePoly_mul_rpow {α T : ℝ} (hα : -1 < α) (hT : 0 < T)
    (i : ℕ) :
    IntegrableOn (fun t : ℝ ↦ hatLegendrePoly T i t * t ^ α) (Set.Ioc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_hatLegendrePoly T i).continuousOn
  have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ α) (Set.Ioc 0 T) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)).const_mul C
  refine hdom.mono' (((continuous_hatLegendrePoly T i).measurable.mul
    (measurable_id.pow_const α)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  have hle : |hatLegendrePoly T i t| ≤ C := by
    simpa [Real.norm_eq_abs] using hC t ⟨ht.1.le, ht.2⟩
  have hrpow : 0 ≤ t ^ α := Real.rpow_nonneg ht.1.le α
  rw [abs_of_nonneg hrpow]
  exact mul_le_mul_of_nonneg_right hle hrpow

private lemma integral_Ioc_hatLegendrePoly_mul_rpow {α T : ℝ} (i : ℕ) :
    ∫ t in Set.Ioc 0 T, hatLegendrePoly T i t * t ^ α = powerLegendreCoeff α T i := by
  rw [powerLegendreCoeff_def, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _

private lemma integrableOn_Icc_hatLegendrePoly_mul {T : ℝ} (i k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ hatLegendrePoly T i t * hatLegendrePoly T k t) (Set.Icc 0 T) :=
  ((continuous_hatLegendrePoly T i).mul
    (continuous_hatLegendrePoly T k)).continuousOn.integrableOn_Icc

private lemma integral_Ioc_sum_const_mul_hatLegendrePoly_mul_rpow {γ T : ℝ} (hγ : -1 < γ)
    (hT : 0 < T) (i j : ℕ) (c : ℕ → ℝ) :
    (∫ t in Set.Ioc 0 T, ∑ k ∈ Finset.range (j + 1),
        c k * (hatLegendrePoly T i t * t ^ (γ + (k : ℝ)))) =
      ∑ k ∈ Finset.range (j + 1), c k * powerLegendreCoeff (γ + (k : ℝ)) T i := by
  have hint : ∀ k ∈ Finset.range (j + 1),
      IntegrableOn (fun t : ℝ ↦ c k * (hatLegendrePoly T i t * t ^ (γ + (k : ℝ))))
        (Set.Ioc 0 T) := fun k _ ↦
    (integrableOn_hatLegendrePoly_mul_rpow
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) hT i).const_mul _
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_Ioc_hatLegendrePoly_mul_rpow]

/-! ### 2. Multiplication Matrix `A^α` (`mulPowerMatrix`) -/

section MulPowerMatrix

/-- Spectral matrix `A_{ij}^α = ∫_0^T P̂(i, t) t^α P̂(j, t) dt` of the multiplication operator
`𝒜_{f_α}`. -/
def mulPowerMatrix (α T : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * (t ^ α * hatLegendrePoly T j t)

/-- Definitional formula for `mulPowerMatrix`. -/
theorem mulPowerMatrix_def (α T : ℝ) (i j : ℕ) :
    mulPowerMatrix α T i j =
      ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * (t ^ α * hatLegendrePoly T j t) := by rfl

/-- Symmetry of the multiplication matrix: `A_{ij}^α = A_{ji}^α`. -/
theorem mulPowerMatrix_symm (α T : ℝ) (i j : ℕ) :
    mulPowerMatrix α T i j = mulPowerMatrix α T j i := by
  simp only [mulPowerMatrix_def]
  congr 1; ext t; ring

/-- At `α = 0`, `mulPowerMatrix 0 T i j` reduces to the Kronecker delta for `0 < T`. -/
theorem mulPowerMatrix_zero {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    mulPowerMatrix 0 T i j = if i = j then 1 else 0 := by
  simp only [mulPowerMatrix_def, Real.rpow_zero, one_mul]
  exact integral_Icc_hatLegendrePoly_mul hT i j

/-- Column expansion (Eq. (14)) of `mulPowerMatrix` for `-1 < α` and `0 < T`. -/
theorem mulPowerMatrix_eq_sum {α T : ℝ} (hα : -1 < α) (hT : 0 < T) (i j : ℕ) :
    mulPowerMatrix α T i j = Real.sqrt ((2 * (j : ℝ) + 1) / T) *
      ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k / T ^ k) * powerLegendreCoeff (α + (k : ℝ)) T i := by
  rw [mulPowerMatrix_def, integral_Icc_eq_integral_Ioc]
  have hcongr : ∫ t in Set.Ioc 0 T, hatLegendrePoly T i t * (t ^ α * hatLegendrePoly T j t) =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∫ t in Set.Ioc 0 T,
        ∑ k ∈ Finset.range (j + 1),
          (hatLegendreCoeff j k / T ^ k) * (hatLegendrePoly T i t * t ^ (α + (k : ℝ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hatLegendrePoly_def T j t]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_natCast t k, Real.rpow_add ht.1]
    ring
  rw [hcongr, integral_Ioc_sum_const_mul_hatLegendrePoly_mul_rpow hα hT i j]

/-- Multiplicative recurrence factor `Π_k^{(ij)}` for the safe computation of `A_{ij}^α`. -/
def mulPowerRecTerm (α : ℝ) (i j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    ((α + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ 2 *
      (((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (α - (i : ℝ) + ((k + 1 : ℕ) : ℝ))) *
      (((j : ℝ) + ((k + 1 : ℕ) : ℝ)) / (α + (i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) *
      mulPowerRecTerm α i j k

@[simp, grind =] theorem mulPowerRecTerm_zero (α : ℝ) (i j : ℕ) :
    mulPowerRecTerm α i j 0 = 1 := by rw [mulPowerRecTerm]

@[simp, grind =] theorem mulPowerRecTerm_succ (α : ℝ) (i j k : ℕ) :
    mulPowerRecTerm α i j (k + 1) =
      ((α + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ 2 *
        (((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (α - (i : ℝ) + ((k + 1 : ℕ) : ℝ))) *
        (((j : ℝ) + ((k + 1 : ℕ) : ℝ)) / (α + (i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) *
        mulPowerRecTerm α i j k := by rw [mulPowerRecTerm]

private lemma mulPowerRecTerm_eq_prod (α : ℝ) (i j k : ℕ) :
    mulPowerRecTerm α i j k = ∏ m ∈ Finset.Icc 1 k,
      (((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
        (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
        (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mulPowerRecTerm_succ, Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, mul_comm]

/-- Expanded product formula for `mulPowerMatrix α T i j` when `-1 < α`, `0 < T`, and `α ∉ ℕ`. -/
theorem mulPowerMatrix_eq_prod {α T : ℝ} (hα : -1 < α) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) (i j : ℕ) :
    mulPowerMatrix α T i j = Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerLegendreCoeff α T i *
      ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - k) * ∏ m ∈ Finset.Icc 1 k,
        (((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
          (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
          (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1))) := by
  rw [mulPowerMatrix_eq_sum hα hT i j, mul_assoc]
  conv_rhs => rw [Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hatLegendreCoeff_eq_prod hkj, powerLegendreCoeff_add_nat hα hT hnotNat i k]
  have hris1 : risingFactorial (α + 1) k = ∏ m ∈ Finset.Icc 1 k, (α + (m : ℝ)) := by
    rw [risingFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  have hris2 : risingFactorial (α - (i : ℝ) + 1) k =
      ∏ m ∈ Finset.Icc 1 k, (α - (i : ℝ) + (m : ℝ)) := by
    rw [risingFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  have hris3 : risingFactorial (α + (i : ℝ) + 2) k =
      ∏ m ∈ Finset.Icc 1 k, (α + (i : ℝ) + (m : ℝ) + 1) := by
    rw [risingFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  have hprod : (∏ m ∈ Finset.Icc 1 k, (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) /
        ((m : ℝ) ^ 2))) *
      ((∏ m ∈ Finset.Icc 1 k, (α + (m : ℝ))) ^ 2 /
        ((∏ m ∈ Finset.Icc 1 k, (α - (i : ℝ) + (m : ℝ))) *
          ∏ m ∈ Finset.Icc 1 k, (α + (i : ℝ) + (m : ℝ) + 1))) =
      ∏ m ∈ Finset.Icc 1 k, (((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
        (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
        (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1))) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp only [div_eq_mul_inv, mul_inv, pow_two]; ring
  have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
  rw [hris1, hris2, hris3]
  calc (((-1 : ℝ) ^ (j - k) * ∏ m ∈ Finset.Icc 1 k,
          (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) / T ^ k) *
        (T ^ k * (∏ m ∈ Finset.Icc 1 k, (α + (m : ℝ))) ^ 2 /
          ((∏ m ∈ Finset.Icc 1 k, (α - (i : ℝ) + (m : ℝ))) *
            ∏ m ∈ Finset.Icc 1 k, (α + (i : ℝ) + (m : ℝ) + 1)) *
          powerLegendreCoeff α T i)
      = powerLegendreCoeff α T i * ((-1 : ℝ) ^ (j - k) *
          ((∏ m ∈ Finset.Icc 1 k,
            (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) *
          ((∏ m ∈ Finset.Icc 1 k, (α + (m : ℝ))) ^ 2 /
            ((∏ m ∈ Finset.Icc 1 k, (α - (i : ℝ) + (m : ℝ))) *
              ∏ m ∈ Finset.Icc 1 k, (α + (i : ℝ) + (m : ℝ) + 1))))) := by
        field_simp [hTk]
    _ = _ := by rw [hprod]

/-- Safe symmetric product form (Eq. (15)) of `mulPowerMatrix`. -/
theorem mulPowerMatrix_eq_safe_prod {α T : ℝ} (hα : -1 < α) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) (i j : ℕ) :
    mulPowerMatrix α T i j =
      if j ≤ i then
        Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerLegendreCoeff α T i *
          ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - k) * ∏ m ∈ Finset.Icc 1 k,
            (((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
              (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
              (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1)))
      else mulPowerMatrix α T j i := by
  split_ifs with hji
  · exact mulPowerMatrix_eq_prod hα hT hnotNat i j
  · exact mulPowerMatrix_symm α T i j

/-- Safe symmetric recurrence form (Eq. (16)) of `mulPowerMatrix`. -/
theorem mulPowerMatrix_eq_safe_rec {α T : ℝ} (hα : -1 < α) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, α ≠ (n : ℝ)) (i j : ℕ) :
    mulPowerMatrix α T i j =
      if j ≤ i then
        Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerLegendreCoeff α T i *
          ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - k) * mulPowerRecTerm α i j k
      else mulPowerMatrix α T j i := by
  rw [mulPowerMatrix_eq_safe_prod hα hT hnotNat i j]
  simp_rw [mulPowerRecTerm_eq_prod]

end MulPowerMatrix

/-! ### 3. Fractional Integration Matrix `P^{-β}` and `P^{-1}` (`rlFracMatrix`,
`rlIntegralOneMatrix`) -/

section RLFracMatrix

/-- Spectral matrix `P_{ij}^{-β} = ∫_0^T P̂(i, t) (𝒥_{0+}^β P̂(j, ·))(t) dt` of the extended
Riemann–Liouville operator `rlFracOp β`. -/
def rlFracMatrix (β T : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * rlFracOp β (hatLegendrePoly T j) t

/-- Definitional formula for `rlFracMatrix`. -/
theorem rlFracMatrix_def (β T : ℝ) (i j : ℕ) :
    rlFracMatrix β T i j =
      ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * rlFracOp β (hatLegendrePoly T j) t := by rfl

/-- For `0 < β`, `rlFracMatrix β T i j` is given directly via `rlFracIntegral β`. -/
theorem rlFracMatrix_eq_integral_rlFracIntegral {β : ℝ} (hβ : 0 < β) (T : ℝ) (i j : ℕ) :
    rlFracMatrix β T i j =
      ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * rlFracIntegral β (hatLegendrePoly T j) t := by
  simp only [rlFracMatrix_def, rlFracOp_of_pos hβ]

/-- At `β = 0`, `rlFracMatrix 0 T i j` is the Kronecker delta for `0 < T`. -/
theorem rlFracMatrix_zero {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    rlFracMatrix 0 T i j = if i = j then 1 else 0 := by
  simp only [rlFracMatrix_def, rlFracOp_zero]
  exact integral_Icc_hatLegendrePoly_mul hT i j

private lemma rlFracIntegral_hatLegendrePoly {β T t : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (j : ℕ) :
    rlFracIntegral β (hatLegendrePoly T j) t =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * Real.Gamma (β + (k : ℝ) + 1))) *
          t ^ (β + (k : ℝ)) := by
  rw [rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
  have hcongr : (∫ τ in Set.Ioo 0 t, ((t - τ) ^ (β - 1) / Real.Gamma β) • hatLegendrePoly T j τ) =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∫ τ in Set.Ioo 0 t,
        ∑ k ∈ Finset.range (j + 1), (hatLegendreCoeff j k / T ^ k) *
          (((t - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ k)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [hatLegendrePoly_def]
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ k ∈ Finset.range (j + 1), IntegrableOn (fun τ : ℝ ↦ (hatLegendreCoeff j k / T ^ k) *
      (((t - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ k))) (Set.Ioo 0 t) := fun k _ ↦ by
    have hcont : ContinuousOn (fun τ : ℝ ↦ τ ^ k) (Set.Icc 0 t) := (continuous_pow k).continuousOn
    exact (hcont.riemannLiouvilleIntegrable hβ).const_mul _
  rw [hcongr, integral_finsetSum _ hint]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  have hrpow : (∫ τ in Set.Ioo 0 t, ((t - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ k)) =
      ((k ! : ℝ) / Real.Gamma (β + (k : ℝ) + 1)) * t ^ (β + (k : ℝ)) := by
    have hfun : (fun τ : ℝ ↦ ((t - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ k)) =
        fun τ : ℝ ↦ ((t - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ (k : ℝ)) := by
      ext τ; rw [Real.rpow_natCast]
    rw [hfun, ← MeasureTheory.riemannLiouvilleIntegral_def, ← rlFracIntegral_def]
    rw [rlFracIntegral_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hβ ht,
      show (k : ℝ) + 1 = 1 + (k : ℝ) by ring,
      gamma_add_nat_eq_mul_risingFactorial zero_lt_one k, Real.Gamma_one, one_mul,
      show risingFactorial 1 k = (k ! : ℝ) by
        rw [risingFactorial_eq_prod_Icc, factorial_eq_prod_Icc]
        refine Finset.prod_congr rfl fun m _ ↦ by ring,
      show (k : ℝ) + β + 1 = β + (k : ℝ) + 1 by ring,
      show (k : ℝ) + β = β + (k : ℝ) by ring]
  rw [hrpow]; ring

private lemma rlFracOp_hatLegendrePoly {β T t : ℝ} (hβ : -1 < β) (hT : 0 < T) (ht : 0 < t)
    (j : ℕ) :
    rlFracOp β (hatLegendrePoly T j) t =
      (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (j + 1),
          (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * risingFactorial (β + 1) k)) *
            t ^ (β + (k : ℝ)) := by
  have hden (k : ℕ) : Real.Gamma (β + (k : ℝ) + 1) =
      Real.Gamma (β + 1) * risingFactorial (β + 1) k := by
    simpa [add_assoc, add_left_comm, add_comm] using
      gamma_add_nat_eq_mul_risingFactorial (by linarith : 0 < β + 1) k
  rcases lt_trichotomy β 0 with hneg | rfl | hpos
  · rw [rlFracOp_of_neg hneg, rlFracDeriv_def]
    have hfl : Nat.floor (-β) = 0 := Nat.floor_eq_zero.mpr (by linarith)
    simp only [hfl, zero_add, Nat.cast_one, sub_neg_eq_add, iteratedDeriv_one]
    have h1β : 0 < 1 + β := by linarith
    let G : ℝ → ℝ := fun s ↦ Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∑ k ∈ Finset.range (j + 1),
      (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * Real.Gamma ((1 + β) + (k : ℝ) + 1))) *
        s ^ ((1 + β) + (k : ℝ))
    have hev : MeasureTheory.riemannLiouvilleIntegral (1 + β) 0 (hatLegendrePoly T j) =ᶠ[𝓝 t]
        G := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      rw [← rlFracIntegral_def]
      exact rlFracIntegral_hatLegendrePoly h1β hs j
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hd_sum : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * Real.Gamma ((1 + β) + (k : ℝ) + 1))) *
          s ^ ((1 + β) + (k : ℝ)))
        (∑ k ∈ Finset.range (j + 1),
          (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * Real.Gamma ((1 + β) + (k : ℝ) + 1))) *
            (((1 + β) + (k : ℝ)) * t ^ (β + (k : ℝ)))) t := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hr := (Real.hasDerivAt_rpow_const (p := (1 + β) + (k : ℝ)) (Or.inl ht.ne')).const_mul
        (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * Real.Gamma ((1 + β) + (k : ℝ) + 1)))
      simpa [show (1 + β) + (k : ℝ) - 1 = β + (k : ℝ) by ring] using hr
    rw [(hd_sum.const_mul (Real.sqrt ((2 * (j : ℝ) + 1) / T))).deriv]
    rw [Finset.mul_sum, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hG1 : Real.Gamma ((1 + β) + (k : ℝ) + 1) =
        ((1 + β) + (k : ℝ)) * Real.Gamma (β + (k : ℝ) + 1) := by
      rw [show (1 + β) + (k : ℝ) + 1 = ((1 + β) + (k : ℝ)) + 1 by ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      congr 2; ring
    have hne1 : (1 + β) + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hne2 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hne3 : risingFactorial (β + 1) k ≠ 0 := risingFactorial_ne_zero_of_pos (by linarith) k
    have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
    rw [hG1, hden k]
    field_simp [hne1, hne2, hne3, hTk]
  · simp only [rlFracOp_zero, zero_add, Real.Gamma_one, div_one, one_mul, hatLegendrePoly_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hris1 : risingFactorial 1 k = (k ! : ℝ) := by
      rw [risingFactorial_eq_prod_Icc, factorial_eq_prod_Icc]
      exact Finset.prod_congr rfl fun m _ ↦ by ring
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hris1, Real.rpow_natCast]; field_simp [hfac, pow_ne_zero k hT.ne']
  · rw [rlFracOp_of_pos hpos, rlFracIntegral_hatLegendrePoly hpos ht j, mul_assoc,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hden k]; ring

/-- Column expansion (Eq. (14)) of `rlFracMatrix` for `-1 < β` and `0 < T`. -/
theorem rlFracMatrix_eq_sum {β T : ℝ} (hβ : -1 < β) (hT : 0 < T) (i j : ℕ) :
    rlFracMatrix β T i j = (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
      ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * risingFactorial (β + 1) k)) *
          powerLegendreCoeff (β + (k : ℝ)) T i := by
  rw [rlFracMatrix_def, integral_Icc_eq_integral_Ioc]
  have hcongr : ∫ t in Set.Ioc 0 T, hatLegendrePoly T i t * rlFracOp β (hatLegendrePoly T j) t =
      (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∫ t in Set.Ioc 0 T,
        ∑ k ∈ Finset.range (j + 1),
          (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * risingFactorial (β + 1) k)) *
            (hatLegendrePoly T i t * t ^ (β + (k : ℝ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [rlFracOp_hatLegendrePoly hβ hT ht.1 j, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, integral_Ioc_sum_const_mul_hatLegendrePoly_mul_rpow hβ hT i j]

private lemma integral_Ioo_comp_sub_left (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ) :
    ∫ x in Set.Ioo 0 T, f (T - x) = ∫ y in Set.Ioo 0 T, f y := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_comp_sub_left f T, sub_zero, sub_self,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]

private lemma integrable_rlKernel_prod {β T : ℝ} (hβ : 0 < β) (i j : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ if p.2 < p.1 then (Real.Gamma β)⁻¹ * (p.1 - p.2) ^ (β - 1) *
        hatLegendrePoly T i p.1 * hatLegendrePoly T j p.2 else 0)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.Ioo 0 T))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨Mi, hMi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_hatLegendrePoly T i).continuousOn
  obtain ⟨Mj, hMj⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_hatLegendrePoly T j).continuousOn
  let M : ℝ := max Mi 0 * max Mj 0 / Real.Gamma β
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hM_nn : 0 ≤ M := by positivity
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then
    (Real.Gamma β)⁻¹ * (p.1 - p.2) ^ (β - 1) * hatLegendrePoly T i p.1 * hatLegendrePoly T j p.2
    else 0
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (((measurable_const.mul ((measurable_fst.sub measurable_snd).pow_const (β - 1))).mul
        ((continuous_hatLegendrePoly T i).measurable.comp measurable_fst)).mul
        ((continuous_hatLegendrePoly T j).measurable.comp measurable_snd))
      measurable_const).aestronglyMeasurable
  have hsub_int (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (β - 1)) (Set.Ioo 0 t) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (β - 1)) volume 0 t := by
      simpa [sub_self] using (h0.comp_sub_left t).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp h1
  have hpt_bound {t τ : ℝ} (ht : t ∈ Set.Ioo 0 T) (hτ : τ ∈ Set.Ioo 0 T) (hτt : τ < t) :
      ‖(Real.Gamma β)⁻¹ * (t - τ) ^ (β - 1) * hatLegendrePoly T i t * hatLegendrePoly T j τ‖ ≤
        M * (t - τ) ^ (β - 1) := by
    have hpow : 0 ≤ (t - τ) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hτt.le) _
    have h1 : |hatLegendrePoly T i t| ≤ max Mi 0 :=
      (Real.norm_eq_abs _ ▸ hMi t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)
    have h2 : |hatLegendrePoly T j τ| ≤ max Mj 0 :=
      (Real.norm_eq_abs _ ▸ hMj τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hG),
      abs_of_nonneg hpow]
    calc (Real.Gamma β)⁻¹ * (t - τ) ^ (β - 1) * |hatLegendrePoly T i t| *
          |hatLegendrePoly T j τ|
        ≤ (Real.Gamma β)⁻¹ * (t - τ) ^ (β - 1) * max Mi 0 * max Mj 0 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
            (abs_nonneg _) (by positivity)
      _ = M * (t - τ) ^ (β - 1) := by dsimp [M]; ring
  have hslice_meas (t : ℝ) : Measurable (fun τ : ℝ ↦ F (t, τ)) := by
    dsimp only [F]
    exact Measurable.ite measurableSet_Iio
      (((measurable_const.mul ((measurable_const.sub measurable_id).pow_const (β - 1))).mul
        measurable_const).mul (continuous_hatLegendrePoly T j).measurable)
      measurable_const
  rw [integrable_prod_iff hF_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hdom : IntegrableOn (fun τ : ℝ ↦ if τ < t then M * (t - τ) ^ (β - 1) else 0)
        (Set.Ioo 0 T) := by
      have h1 : IntegrableOn (fun τ : ℝ ↦ M * (t - τ) ^ (β - 1)) (Set.Ioo 0 t) :=
        (hsub_int t ht).const_mul M
      exact ((h1.integrable_indicator measurableSet_Ioo).integrableOn).congr_fun
        (fun τ hτ ↦ by
          by_cases hτt : τ < t
          · rw [Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hτ.1, hτt⟩]
            simp only [hτt, ↓reduceIte]
          · rw [Set.indicator_of_notMem (s := Set.Ioo 0 t) (fun hm ↦ hτt hm.2)]
            simp only [hτt, ↓reduceIte])
        measurableSet_Ioo
    refine hdom.mono' (hslice_meas t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    dsimp only [F]
    split_ifs with hτt
    · exact hpt_bound ht hτ hτt
    · simp
  · have houter : IntegrableOn (fun _ : ℝ ↦ M * (T ^ β / β)) (Set.Ioo 0 T) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine houter.mono' hF_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_sub : (∫ τ : ℝ, ‖F (t, τ)‖ ∂μ) ≤ M * ∫ τ in Set.Ioo 0 t, (t - τ) ^ (β - 1) := by
      dsimp only [μ]; rw [← integral_const_mul]
      have hsub : Set.Ioo 0 t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2.le
      have hind : (∫ τ in Set.Ioo 0 T, ‖F (t, τ)‖) =
          ∫ τ in Set.Ioo 0 T, (Set.Ioo 0 t).indicator (fun τ ↦ ‖F (t, τ)‖) τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        dsimp only [F]; split_ifs with hτt
        · rw [Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hτ.1, hτt⟩]
          simp only [hτt, ↓reduceIte]
        · rw [Set.indicator_of_notMem (s := Set.Ioo 0 t) (fun hm ↦ hτt hm.2), norm_zero]
      rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
      have hdom_t : IntegrableOn (fun τ : ℝ ↦ M * (t - τ) ^ (β - 1)) (Set.Ioo 0 t) :=
        (hsub_int t ht).const_mul M
      refine setIntegral_mono_on (hdom_t.mono' (hslice_meas t).norm.aestronglyMeasurable ?_)
          hdom_t measurableSet_Ioo fun τ hτ ↦ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        dsimp only [F]; simp only [hτ.2, ↓reduceIte, norm_norm]
        exact hpt_bound ht ⟨hτ.1, hτ.2.trans ht.2⟩ hτ.2
      · dsimp only [F]; simp only [hτ.2, ↓reduceIte]
        exact hpt_bound ht ⟨hτ.1, hτ.2.trans ht.2⟩ hτ.2
    have hval : ∫ τ in Set.Ioo 0 t, (t - τ) ^ (β - 1) = t ^ β / β := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) t, sub_self, sub_zero,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]
    have htb : t ^ β / β ≤ T ^ β / β :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2.le hβ.le) hβ.le
    exact hint_sub.trans (by rw [hval]; exact mul_le_mul_of_nonneg_left htb hM_nn)

private lemma rlFracMatrix_eq_double_integral_Ioo {β T : ℝ} (hβ : 0 < β) (i j : ℕ) :
    rlFracMatrix β T i j = ∫ t in Set.Ioo 0 T, ∫ τ in Set.Ioo 0 T,
      (if τ < t then (Real.Gamma β)⁻¹ * (t - τ) ^ (β - 1) *
        hatLegendrePoly T i t * hatLegendrePoly T j τ else 0) := by
  rw [rlFracMatrix_eq_integral_rlFracIntegral hβ, integral_Icc_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
  have hsub : Set.Ioo 0 t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2.le
  have hind : (∫ τ in Set.Ioo 0 T,
      if τ < t then (Real.Gamma β)⁻¹ * (t - τ) ^ (β - 1) * hatLegendrePoly T i t *
        hatLegendrePoly T j τ else 0) =
      ∫ τ in Set.Ioo 0 T, (Set.Ioo 0 t).indicator
        (fun τ ↦ hatLegendrePoly T i t * (((t - τ) ^ (β - 1) / Real.Gamma β) •
          hatLegendrePoly T j τ)) τ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    by_cases hτt : τ < t
    · simp only [hτt, ↓reduceIte, Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hτ.1, hτt⟩,
        smul_eq_mul]
      ring
    · simp only [hτt, ↓reduceIte, Set.indicator_of_notMem (s := Set.Ioo 0 t) (fun hm ↦ hτt hm.2)]
  rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]

private lemma rlFracMatrix_skew_symm_pos {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) (i j : ℕ) :
    rlFracMatrix β T i j = (-1 : ℝ) ^ (i + j) * rlFracMatrix β T j i := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then
    (Real.Gamma β)⁻¹ * (p.1 - p.2) ^ (β - 1) * hatLegendrePoly T i p.1 * hatLegendrePoly T j p.2
    else 0
  have hF_int : Integrable F (μ.prod μ) := integrable_rlKernel_prod hβ i j
  rw [rlFracMatrix_eq_double_integral_Ioo hβ i j,
    MeasureTheory.integral_integral_swap (f := fun t τ ↦ F (t, τ)) hF_int]
  have h1 : (∫ τ in Set.Ioo 0 T, ∫ t in Set.Ioo 0 T, F (t, τ)) =
      ∫ τ in Set.Ioo 0 T, ∫ t' in Set.Ioo 0 T, F (T - t', τ) :=
    setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ (integral_Ioo_comp_sub_left T hT _).symm
  have h2 : (∫ τ in Set.Ioo 0 T, ∫ t' in Set.Ioo 0 T, F (T - t', τ)) =
      ∫ τ' in Set.Ioo 0 T, ∫ t' in Set.Ioo 0 T, F (T - t', T - τ') :=
    (integral_Ioo_comp_sub_left T hT (fun τ ↦ ∫ t' in Set.Ioo 0 T, F (T - t', τ))).symm
  rw [h1, h2, rlFracMatrix_eq_double_integral_Ioo hβ j i, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ' _ ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t' _ ↦ ?_
  dsimp only [F]
  by_cases htτ : t' < τ'
  · have hsub_lt : T - τ' < T - t' := by linarith
    simp only [hsub_lt, htτ, ↓reduceIte, hatLegendrePoly_sub hT]
    rw [show T - t' - (T - τ') = τ' - t' by ring, pow_add]
    ring
  · have hsub_not : ¬ T - τ' < T - t' := by linarith
    simp only [hsub_not, htτ, ↓reduceIte, mul_zero]

/-- Reflection symmetry / skew-symmetry `P_{ij}^{-β} = (-1)^{i + j} P_{ji}^{-β}` for `-1 < β`
and `0 < T`. -/
theorem rlFracMatrix_skew_symm {β T : ℝ} (hβ : -1 < β) (hT : 0 < T) (i j : ℕ) :
    rlFracMatrix β T i j = (-1 : ℝ) ^ (i + j) * rlFracMatrix β T j i := by
  let Q (a b : ℕ) : ℝ[X] := ∑ k ∈ Finset.range (b + 1),
    C (hatLegendreCoeff b k * (k ! : ℝ)) * ((_root_.descPochhammer ℝ a).comp (X + C (k : ℝ))) *
      ∏ m ∈ Finset.Ico (k + a + 1) (a + b + 1), (X + C ((m : ℝ) + 1))
  have hQ_eval {γ : ℝ} (hγ : -1 < γ) (a b : ℕ) :
      rlFracMatrix γ T a b = (T ^ γ * Real.sqrt (2 * (a : ℝ) + 1) *
        Real.sqrt (2 * (b : ℝ) + 1) / (Real.Gamma (γ + 1) *
          risingFactorial (γ + 1) (a + b + 1))) * (Q a b).eval γ := by
    rw [rlFracMatrix_eq_sum hγ hT a b]
    dsimp only [Q]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X,
      descPochhammer_eval_eq_fallingFactorial, eval_prod]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [powerLegendreCoeff_eq_factorial_ratio (by linarith [Nat.cast_nonneg (α := ℝ) k]) hT a]
    have hIco : ∏ m ∈ Finset.Ico (k + a + 1) (a + b + 1), (γ + ((m : ℝ) + 1)) =
        risingFactorial (γ + 1 + ((k + a + 1 : ℕ) : ℝ)) (b - k) := by
      rw [Finset.prod_Ico_eq_prod_range, show a + b + 1 - (k + a + 1) = b - k by omega,
        risingFactorial_def]
      refine Finset.prod_congr rfl fun r _ ↦ by push_cast; ring
    have hris : risingFactorial (γ + 1) k * risingFactorial (γ + (k : ℝ) + 1) (a + 1) *
        risingFactorial (γ + 1 + ((k + a + 1 : ℕ) : ℝ)) (b - k) =
        risingFactorial (γ + 1) (a + b + 1) := by
      have h1 := risingFactorial_add (γ + 1) k (a + 1)
      have h2 := risingFactorial_add (γ + 1) (k + a + 1) (b - k)
      rw [show γ + 1 + (k : ℝ) = γ + (k : ℝ) + 1 by ring,
        show k + (a + 1) = k + a + 1 by omega] at h1
      rw [show k + a + 1 + (b - k) = a + b + 1 by omega] at h2
      calc risingFactorial (γ + 1) k * risingFactorial (γ + (k : ℝ) + 1) (a + 1) *
            risingFactorial (γ + 1 + ((k + a + 1 : ℕ) : ℝ)) (b - k)
          = risingFactorial (γ + 1) (k + a + 1) *
              risingFactorial (γ + 1 + ((k + a + 1 : ℕ) : ℝ)) (b - k) := by rw [← h1]
        _ = risingFactorial (γ + 1) (a + b + 1) := h2.symm
    have hne1 : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hne2 : risingFactorial (γ + 1) k ≠ 0 := risingFactorial_ne_zero_of_pos (by linarith) k
    have hne3 : risingFactorial (γ + (k : ℝ) + 1) (a + 1) ≠ 0 :=
      risingFactorial_ne_zero_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (a + 1)
    have hne4 : risingFactorial (γ + 1 + ((k + a + 1 : ℕ) : ℝ)) (b - k) ≠ 0 :=
      risingFactorial_ne_zero_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (k + a + 1)]) (b - k)
    have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
    have hTsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    rw [hIco, ← hris, Real.sqrt_div (by positivity), Real.rpow_add hT, Real.rpow_natCast]
    field_simp [hne1, hne2, hne3, hne4, hTsqrt, hTk]
  let P : ℝ[X] := Q i j - C ((-1 : ℝ) ^ (i + j)) * Q j i
  have hP_zero : P = 0 := by
    by_contra hne
    let pts : Finset ℝ := (Finset.range (P.natDegree + 1)).image (fun n : ℕ ↦ ((n : ℝ) + 1))
    have hcard : pts.card = P.natDegree + 1 := by
      have hinj : Function.Injective (fun n : ℕ ↦ ((n : ℝ) + 1)) := fun a b h ↦
        Nat.cast_injective (add_right_cancel h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hroots : ∀ x ∈ pts, x ∈ P.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hskew := rlFracMatrix_skew_symm_pos hn hT i j
      rw [hQ_eval (by linarith) i j, hQ_eval (by linarith) j i] at hskew
      have hpre_ne : T ^ ((n : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1) *
          Real.sqrt (2 * (j : ℝ) + 1) / (Real.Gamma (((n : ℝ) + 1) + 1) *
            risingFactorial (((n : ℝ) + 1) + 1) (i + j + 1)) ≠ 0 := by
        have h1 : 0 < T ^ ((n : ℝ) + 1) := Real.rpow_pos_of_pos hT _
        have h2 : 0 < Real.sqrt (2 * (i : ℝ) + 1) := by positivity
        have h3 : 0 < Real.sqrt (2 * (j : ℝ) + 1) := by positivity
        have h4 : 0 < Real.Gamma (((n : ℝ) + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
        have h5 : 0 < risingFactorial (((n : ℝ) + 1) + 1) (i + j + 1) :=
          risingFactorial_pos (by positivity) _
        positivity
      have hcomm : T ^ ((n : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1) /
          (Real.Gamma (((n : ℝ) + 1) + 1) * risingFactorial (((n : ℝ) + 1) + 1) (j + i + 1)) =
          T ^ ((n : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1) /
            (Real.Gamma (((n : ℝ) + 1) + 1) * risingFactorial (((n : ℝ) + 1) + 1) (i + j + 1)) := by
        rw [add_comm j i]; ring
      rw [hcomm] at hskew
      have hev : (Q i j).eval ((n : ℝ) + 1) = (-1 : ℝ) ^ (i + j) * (Q j i).eval ((n : ℝ) + 1) := by
        refine mul_left_cancel₀ hpre_ne ?_
        linarith
      simp only [P, eval_sub, eval_mul, eval_C, hev, sub_self]
    have hle := (Finset.card_le_card hroots).trans ((Multiset.toFinset_card_le _).trans
      (card_roots' P))
    omega
  have hQ_eq : (Q i j).eval β = (-1 : ℝ) ^ (i + j) * (Q j i).eval β := by
    have h0 := congrArg (eval β) hP_zero
    simp only [P, eval_sub, eval_mul, eval_C, eval_zero, sub_eq_zero] at h0
    exact h0
  rw [hQ_eval hβ i j, hQ_eval hβ j i, hQ_eq, show j + i = i + j by omega]
  ring

/-- Multiplicative recurrence factor `Π_k^{(ij)}` for the safe computation of `P_{ij}^{-β}`. -/
def rlFracRecTerm (β : ℝ) (i j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    ((β + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) *
      (((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (β - (i : ℝ) + ((k + 1 : ℕ) : ℝ))) *
      (((j : ℝ) + ((k + 1 : ℕ) : ℝ)) / (β + (i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) *
      rlFracRecTerm β i j k

@[simp, grind =] theorem rlFracRecTerm_zero (β : ℝ) (i j : ℕ) :
    rlFracRecTerm β i j 0 = 1 := by rw [rlFracRecTerm]

@[simp, grind =] theorem rlFracRecTerm_succ (β : ℝ) (i j k : ℕ) :
    rlFracRecTerm β i j (k + 1) =
      ((β + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) *
        (((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (β - (i : ℝ) + ((k + 1 : ℕ) : ℝ))) *
        (((j : ℝ) + ((k + 1 : ℕ) : ℝ)) / (β + (i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) *
        rlFracRecTerm β i j k := by rw [rlFracRecTerm]

private lemma rlFracRecTerm_eq_prod (β : ℝ) (i j k : ℕ) :
    rlFracRecTerm β i j k = ∏ m ∈ Finset.Icc 1 k,
      (((β + (m : ℝ)) / (m : ℝ)) *
        (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
        (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rlFracRecTerm_succ, Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, mul_comm]

/-- Expanded product formula for `rlFracMatrix β T i j` when `-1 < β`, `0 < T`, and `β ∉ ℕ`. -/
theorem rlFracMatrix_eq_prod {β T : ℝ} (hβ : -1 < β) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, β ≠ (n : ℝ)) (i j : ℕ) :
    rlFracMatrix β T i j =
      (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        powerLegendreCoeff β T i * ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - k) *
          ∏ m ∈ Finset.Icc 1 k,
            (((β + (m : ℝ)) / (m : ℝ)) *
              (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
              (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1))) := by
  rw [rlFracMatrix_eq_sum hβ hT i j,
    mul_assoc ((1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hatLegendreCoeff_eq_prod hkj, powerLegendreCoeff_add_nat hβ hT hnotNat i k]
  have hris1 : risingFactorial (β + 1) k = ∏ m ∈ Finset.Icc 1 k, (β + (m : ℝ)) := by
    rw [risingFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  have hris2 : risingFactorial (β - (i : ℝ) + 1) k =
      ∏ m ∈ Finset.Icc 1 k, (β - (i : ℝ) + (m : ℝ)) := by
    rw [risingFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  have hris3 : risingFactorial (β + (i : ℝ) + 2) k =
      ∏ m ∈ Finset.Icc 1 k, (β + (i : ℝ) + (m : ℝ) + 1) := by
    rw [risingFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  have hfac : (k ! : ℝ) = ∏ m ∈ Finset.Icc 1 k, (m : ℝ) := factorial_eq_prod_Icc k
  have hprod : (∏ m ∈ Finset.Icc 1 k, (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) /
        ((m : ℝ) ^ 2))) * (∏ m ∈ Finset.Icc 1 k, (m : ℝ)) *
      (∏ m ∈ Finset.Icc 1 k, (β + (m : ℝ))) /
      ((∏ m ∈ Finset.Icc 1 k, (β - (i : ℝ) + (m : ℝ))) *
        ∏ m ∈ Finset.Icc 1 k, (β + (i : ℝ) + (m : ℝ) + 1)) =
      ∏ m ∈ Finset.Icc 1 k, (((β + (m : ℝ)) / (m : ℝ)) *
        (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
        (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    field_simp [hm_ne]
  have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
  have hris1_ne : risingFactorial (β + 1) k ≠ 0 := risingFactorial_ne_zero_of_pos (by linarith) k
  rw [← hprod, hfac, hris1, hris2, hris3]
  have hris1_prod_ne : (∏ m ∈ Finset.Icc 1 k, (β + (m : ℝ))) ≠ 0 := hris1 ▸ hris1_ne
  field_simp [hTk, hris1_prod_ne]

/-- Safe symmetric/skew-symmetric product form (Eq. (17)) of
`rlFracMatrix`. -/
theorem rlFracMatrix_eq_safe_prod {β T : ℝ} (hβ : -1 < β) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, β ≠ (n : ℝ)) (i j : ℕ) :
    rlFracMatrix β T i j =
      if j ≤ i then
        (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
          powerLegendreCoeff β T i * ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - k) *
            ∏ m ∈ Finset.Icc 1 k,
              (((β + (m : ℝ)) / (m : ℝ)) *
                (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
                (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1)))
      else (-1 : ℝ) ^ (i + j) * rlFracMatrix β T j i := by
  split_ifs with hji
  · exact rlFracMatrix_eq_prod hβ hT hnotNat i j
  · exact rlFracMatrix_skew_symm hβ hT i j

/-- Safe symmetric/skew-symmetric recurrence form (Eq. (18)) of
`rlFracMatrix`. -/
theorem rlFracMatrix_eq_safe_rec {β T : ℝ} (hβ : -1 < β) (hT : 0 < T)
    (hnotNat : ∀ n : ℕ, β ≠ (n : ℝ)) (i j : ℕ) :
    rlFracMatrix β T i j =
      if j ≤ i then
        (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
          powerLegendreCoeff β T i * ∑ k ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (j - k) * rlFracRecTerm β i j k
      else (-1 : ℝ) ^ (i + j) * rlFracMatrix β T j i := by
  rw [rlFracMatrix_eq_safe_prod hβ hT hnotNat i j]
  simp_rw [rlFracRecTerm_eq_prod]

/-- Explicit tridiagonal matrix `P_{ij}^{-1}` (Eq. (19)) for the first-order
integration operator `𝒥_{0+}^1`. -/
def rlIntegralOneMatrix (T : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 0 then T / 2
  else if i = j + 1 then T / (2 * Real.sqrt (4 * (i : ℝ) ^ 2 - 1))
  else if j = i + 1 then -T / (2 * Real.sqrt (4 * (j : ℝ) ^ 2 - 1))
  else 0

/-- Definitional formula for `rlIntegralOneMatrix`. -/
theorem rlIntegralOneMatrix_def (T : ℝ) (i j : ℕ) :
    rlIntegralOneMatrix T i j =
      if i = 0 ∧ j = 0 then T / 2
      else if i = j + 1 then T / (2 * Real.sqrt (4 * (i : ℝ) ^ 2 - 1))
      else if j = i + 1 then -T / (2 * Real.sqrt (4 * (j : ℝ) ^ 2 - 1))
      else 0 := by rfl

@[simp, grind =] theorem rlIntegralOneMatrix_zero_zero (T : ℝ) :
    rlIntegralOneMatrix T 0 0 = T / 2 := by
  simp [rlIntegralOneMatrix_def]

/-- Subdiagonal entry `P_{j+1, j}^{-1} = T / (2 √(4(j+1)² - 1))`. -/
theorem rlIntegralOneMatrix_succ_left (T : ℝ) (j : ℕ) :
    rlIntegralOneMatrix T (j + 1) j = T / (2 * Real.sqrt (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
  rw [rlIntegralOneMatrix_def, ite_eq_right (by omega), ite_eq_left rfl]

/-- Superdiagonal entry `P_{i, i+1}^{-1} = -T / (2 √(4(i+1)² - 1))`. -/
theorem rlIntegralOneMatrix_succ_right (T : ℝ) (i : ℕ) :
    rlIntegralOneMatrix T i (i + 1) = -T / (2 * Real.sqrt (4 * ((i + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
  rw [rlIntegralOneMatrix_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- `rlFracMatrix 1 T i j` agrees with `∫_0^T P̂(i, t) (∫_0^t P̂(j, τ) dτ) dt`. -/
theorem rlFracMatrix_one_eq_integral_Ioo (T : ℝ) (i j : ℕ) :
    rlFracMatrix 1 T i j =
      ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * ∫ τ in Set.Ioo 0 t, hatLegendrePoly T j τ := by
  simp only [rlFracMatrix_def, rlFracOp_of_pos zero_lt_one, rlFracIntegral_def,
    MeasureTheory.riemannLiouvilleIntegral_one]

/-- Explicit tridiagonal evaluation (Eq. (19)) `P_{ij}^{-1}` for `0 < T`. -/
theorem rlFracMatrix_one_eq_rlIntegralOneMatrix {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    rlFracMatrix 1 T i j = rlIntegralOneMatrix T i j := by
  rw [rlFracMatrix_one_eq_integral_Ioo]
  cases j with
  | zero =>
    have hcongr : ∫ t in Set.Icc 0 T,
          hatLegendrePoly T i t * ∫ τ in Set.Ioo 0 t, hatLegendrePoly T 0 τ =
        ∫ t in Set.Icc 0 T, ((T / 2) * (hatLegendrePoly T i t * hatLegendrePoly T 0 t) +
          (T / (2 * Real.sqrt 3)) * (hatLegendrePoly T i t * hatLegendrePoly T 1 t)) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [integral_Ioo_hatLegendrePoly_zero hT ht.1]; ring
    rw [hcongr, integral_add ((integrableOn_Icc_hatLegendrePoly_mul i 0).const_mul _)
        ((integrableOn_Icc_hatLegendrePoly_mul i 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_Icc_hatLegendrePoly_mul hT i 0,
      integral_Icc_hatLegendrePoly_mul hT i 1]
    rcases i with _ | _ | i
    · simp [rlIntegralOneMatrix_def]
    · rw [rlIntegralOneMatrix_succ_left]; norm_num
    · rw [rlIntegralOneMatrix_def]; simp
  | succ m =>
    have hcongr : ∫ t in Set.Icc 0 T,
          hatLegendrePoly T i t * ∫ τ in Set.Ioo 0 t, hatLegendrePoly T (m + 1) τ =
        ∫ t in Set.Icc 0 T,
          ((T / (2 * Real.sqrt (4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1))) *
            (hatLegendrePoly T i t * hatLegendrePoly T (m + 2) t) -
          (T / (2 * Real.sqrt (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) *
            (hatLegendrePoly T i t * hatLegendrePoly T m t)) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [integral_Ioo_hatLegendrePoly_succ hT m ht.1]; ring
    rw [hcongr, integral_sub ((integrableOn_Icc_hatLegendrePoly_mul i (m + 2)).const_mul _)
        ((integrableOn_Icc_hatLegendrePoly_mul i m).const_mul _),
      integral_const_mul, integral_const_mul, integral_Icc_hatLegendrePoly_mul hT i (m + 2),
      integral_Icc_hatLegendrePoly_mul hT i m]
    by_cases h1 : i = m + 2
    · subst h1
      rw [rlIntegralOneMatrix_succ_left, ite_eq_left rfl, ite_eq_right (by omega)]
      ring
    · by_cases h2 : i = m
      · subst h2
        rw [rlIntegralOneMatrix_succ_right, ite_eq_right (by omega), ite_eq_left rfl]
        ring
      · rw [rlIntegralOneMatrix_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
        ring

/-- Direct integral formula for `rlIntegralOneMatrix` (`∫_0^T P̂(i, t) (∫_0^t P̂(j, τ) dτ) dt`). -/
theorem integral_Icc_hatLegendrePoly_mul_integral_Ioo {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * ∫ τ in Set.Ioo 0 t, hatLegendrePoly T j τ =
      rlIntegralOneMatrix T i j := by
  rw [← rlFracMatrix_one_eq_integral_Ioo, rlFracMatrix_one_eq_rlIntegralOneMatrix hT]

end RLFracMatrix

/-! ### 4. Kernel Expansion Matrix `K^H` and Theorem 1 (`fbmKernelMatrix`,
`fbmKernelMatrix_eq_sum`, `fbmKernelMatrix_eq_expanded`) -/

section KernelMatrix

/-- Kernel expansion matrix `K_{ij}^H = ∫_0^T P̂(i, t) (𝒦_H P̂(j, ·))(t) dt` of the
Decreusefond–Üstünel operator `𝒦_H`. -/
def fbmKernelMatrix (H T : ℝ) (i j : ℕ) : ℝ :=
  ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * fbmKernelOp H (hatLegendrePoly T j) t

/-- Definitional formula for `fbmKernelMatrix`. -/
theorem fbmKernelMatrix_def (H T : ℝ) (i j : ℕ) :
    fbmKernelMatrix H T i j =
      ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * fbmKernelOp H (hatLegendrePoly T j) t := by rfl

private lemma integral_rpow_sub_mul_rpow_Ioo' {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∫ τ in Set.Ioo 0 s, (s - τ) ^ (a - 1) * τ ^ (b - 1) =
      (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) * s ^ (a + b - 1) := by
  have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := a) (β := b - 1) (a := 0)
    (x := s) ha (by linarith) hs
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hcongr : (∫ τ in Set.Ioo 0 s, ((s - τ) ^ (a - 1) / Real.Gamma a) • (τ - 0) ^ (b - 1)) =
      (Real.Gamma a)⁻¹ * ∫ τ in Set.Ioo 0 s, (s - τ) ^ (a - 1) * τ ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      simp only [sub_zero, smul_eq_mul]; ring
  rw [hcongr, sub_zero, sub_add_cancel] at hrl
  rw [show a + (b - 1) + 1 = a + b by ring, show a + (b - 1) = a + b - 1 by ring] at hrl
  calc ∫ τ in Set.Ioo 0 s, (s - τ) ^ (a - 1) * τ ^ (b - 1)
      = Real.Gamma a *
          ((Real.Gamma a)⁻¹ * ∫ τ in Set.Ioo 0 s, (s - τ) ^ (a - 1) * τ ^ (b - 1)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hG, one_mul]
    _ = Real.Gamma a * (Real.Gamma b / Real.Gamma (a + b) * s ^ (a + b - 1)) := by rw [hrl]
    _ = _ := by ring

private lemma fbmKernel_exponents_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < 1 - max (1 / 2 - H) 0 ∧ 0 < 1 - |H - 1 / 2| ∧
      0 < (1 - max (1 / 2 - H) 0) + (1 - |H - 1 / 2|) - 1 := by
  rcases le_or_gt H (1 / 2) with hle | hgt
  · have hmax : max (1 / 2 - H) 0 = 1 / 2 - H := max_eq_left (by linarith)
    have habs : |H - 1 / 2| = 1 / 2 - H := by rw [abs_of_nonpos (by linarith)]; ring
    rw [hmax, habs]; refine ⟨by linarith, by linarith, by linarith⟩
  · have hmax : max (1 / 2 - H) 0 = 0 := max_eq_right (by linarith)
    have habs : |H - 1 / 2| = H - 1 / 2 := abs_of_pos (by linarith)
    rw [hmax, habs]; refine ⟨by linarith, by linarith, by linarith⟩

private lemma integrable_hatLegendrePoly_mul_fbmKernel_prod {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (i j : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ hatLegendrePoly T i p.1 * hatLegendrePoly T j p.2 *
        fbmKernel H p.1 p.2)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.Ioo 0 T))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨C, hC_pos, hC⟩ := abs_fbmKernel_le hH0 hH1 hT
  obtain ⟨Mi, hMi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_hatLegendrePoly T i).continuousOn
  obtain ⟨Mj, hMj⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_hatLegendrePoly T j).continuousOn
  let M : ℝ := max Mi 0 * max Mj 0 * C
  have hM_nn : 0 ≤ M := by positivity
  obtain ⟨ha, hb, hab⟩ := fbmKernel_exponents_pos hH0 hH1
  let a : ℝ := 1 - max (1 / 2 - H) 0
  let b : ℝ := 1 - |H - 1 / 2|
  have ha_eq : a - 1 = -max (1 / 2 - H) 0 := by dsimp [a]; ring
  have hb_eq : b - 1 = -|H - 1 / 2| := by dsimp [b]; ring
  let G : ℝ × ℝ → ℝ :=
    fun p ↦ hatLegendrePoly T i p.1 * hatLegendrePoly T j p.2 * fbmKernel H p.1 p.2
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    ((((continuous_hatLegendrePoly T i).measurable.comp measurable_fst).mul
      ((continuous_hatLegendrePoly T j).measurable.comp measurable_snd)).mul
      (measurable_fbmKernel hH0)).aestronglyMeasurable
  have hsub_int (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (a - 1) * τ ^ (b - 1)) (Set.Ioo 0 t) :=
    (MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow ha hb ht.1).congr_fun
      (fun _ _ ↦ by dsimp only; rw [sub_zero]) measurableSet_Ioo
  have hpt_bound {t τ : ℝ} (ht : t ∈ Set.Ioo 0 T) (hτ : τ ∈ Set.Ioo 0 T) (hτt : τ < t) :
      ‖G (t, τ)‖ ≤ M * ((t - τ) ^ (a - 1) * τ ^ (b - 1)) := by
    have h1 : |hatLegendrePoly T i t| ≤ max Mi 0 :=
      (Real.norm_eq_abs _ ▸ hMi t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)
    have h2 : |hatLegendrePoly T j τ| ≤ max Mj 0 :=
      (Real.norm_eq_abs _ ▸ hMj τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left _ _)
    have hk := hC t τ ht.2.le
    simp only [hτ.1, hτt, and_self, ↓reduceIte, mul_one] at hk
    rw [Real.norm_eq_abs, show G (t, τ) = hatLegendrePoly T i t * hatLegendrePoly T j τ *
        fbmKernel H t τ from rfl, abs_mul, abs_mul]
    calc |hatLegendrePoly T i t| * |hatLegendrePoly T j τ| * |fbmKernel H t τ|
        ≤ max Mi 0 * max Mj 0 *
            (C * τ ^ (-|H - 1 / 2|) * (t - τ) ^ (-max (1 / 2 - H) 0)) :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)) hk
            (abs_nonneg _) (by positivity)
      _ = M * ((t - τ) ^ (a - 1) * τ ^ (b - 1)) := by
          rw [ha_eq, hb_eq]; dsimp [M]; ring
  have hslice_meas (t : ℝ) : Measurable (fun τ : ℝ ↦ G (t, τ)) := by
    dsimp only [G]
    exact (measurable_const.mul (continuous_hatLegendrePoly T j).measurable).mul
      ((measurable_fbmKernel hH0).comp (measurable_const.prodMk measurable_id))
  rw [integrable_prod_iff hG_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hdom : IntegrableOn (fun τ : ℝ ↦ if τ < t then
        M * ((t - τ) ^ (a - 1) * τ ^ (b - 1)) else 0) (Set.Ioo 0 T) := by
      have h1 : IntegrableOn (fun τ : ℝ ↦ M * ((t - τ) ^ (a - 1) * τ ^ (b - 1))) (Set.Ioo 0 t) :=
        (hsub_int t ht).const_mul M
      exact ((h1.integrable_indicator measurableSet_Ioo).integrableOn).congr_fun
        (fun τ hτ ↦ by
          by_cases hτt : τ < t
          · rw [Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hτ.1, hτt⟩]
            simp only [hτt, ↓reduceIte]
          · rw [Set.indicator_of_notMem (s := Set.Ioo 0 t) (fun hm ↦ hτt hm.2)]
            simp only [hτt, ↓reduceIte])
        measurableSet_Ioo
    refine hdom.mono' (hslice_meas t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    by_cases hτt : τ < t
    · simp only [hτt, ↓reduceIte]; exact hpt_bound ht hτ hτt
    · dsimp only [G]
      simp only [fbmKernel_def, hτt, and_false, ↓reduceIte, mul_zero, norm_zero, le_rfl]
  · have houter : IntegrableOn (fun _ : ℝ ↦
        M * ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) * T ^ (a + b - 1)))
        (Set.Ioo 0 T) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine houter.mono' hG_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_sub : (∫ τ : ℝ, ‖G (t, τ)‖ ∂μ) ≤
        M * ∫ τ in Set.Ioo 0 t, (t - τ) ^ (a - 1) * τ ^ (b - 1) := by
      dsimp only [μ]; rw [← integral_const_mul]
      have hsub : Set.Ioo 0 t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2.le
      have hind : (∫ τ in Set.Ioo 0 T, ‖G (t, τ)‖) =
          ∫ τ in Set.Ioo 0 T, (Set.Ioo 0 t).indicator (fun τ ↦ ‖G (t, τ)‖) τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        by_cases hτt : τ < t
        · rw [Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hτ.1, hτt⟩]
        · rw [Set.indicator_of_notMem (s := Set.Ioo 0 t) (fun hm ↦ hτt hm.2)]
          simp only [G, fbmKernel_def, show ¬ (0 < τ ∧ τ < t) from fun h ↦ hτt h.2, ↓reduceIte,
            mul_zero, norm_zero]
      rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
      have hdom_t := (hsub_int t ht).const_mul M
      refine setIntegral_mono_on (hdom_t.mono' (hslice_meas t).norm.aestronglyMeasurable ?_)
          hdom_t measurableSet_Ioo fun τ hτ ↦ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_norm]
        exact hpt_bound ht ⟨hτ.1, hτ.2.trans ht.2⟩ hτ.2
      · exact hpt_bound ht ⟨hτ.1, hτ.2.trans ht.2⟩ hτ.2
    have hval := integral_rpow_sub_mul_rpow_Ioo' ha hb ht.1
    have hpow_le : t ^ (a + b - 1) ≤ T ^ (a + b - 1) :=
      Real.rpow_le_rpow ht.1.le ht.2.le hab.le
    have hcoeff_nn : 0 ≤ Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
      have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
      have hGab : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    rw [hval] at hint_sub
    exact hint_sub.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow_le hcoeff_nn) hM_nn)

/-- Double-integral representation (Eq. (5)) of `fbmKernelMatrix`:
`K_{ij}^H = ∫_{[0, T] × [0, T]} P̂(i, t) P̂(j, τ) k_H(t, τ) d(t, τ)`. -/
theorem fbmKernelMatrix_eq_integral_prod {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (i j : ℕ) :
    fbmKernelMatrix H T i j =
      ∫ p in (Set.Icc 0 T) ×ˢ (Set.Icc 0 T),
        hatLegendrePoly T i p.1 * hatLegendrePoly T j p.2 * fbmKernel H p.1 p.2 := by
  let μ_Icc : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let μ_Ioo : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hμ_eq : μ_Icc = μ_Ioo :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm).trans
      (Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm)
  have hprod_eq : μ_Icc.prod μ_Icc = μ_Ioo.prod μ_Ioo := by rw [hμ_eq]
  let G : ℝ × ℝ → ℝ :=
    fun p ↦ hatLegendrePoly T i p.1 * hatLegendrePoly T j p.2 * fbmKernel H p.1 p.2
  have hG_int : Integrable G (μ_Ioo.prod μ_Ioo) :=
    integrable_hatLegendrePoly_mul_fbmKernel_prod hH0 hH1 hT i j
  rw [show ∫ p in (Set.Icc 0 T) ×ˢ (Set.Icc 0 T), G p = ∫ p, G p ∂(μ_Icc.prod μ_Icc) by
      rw [Measure.prod_restrict]; rfl,
    hprod_eq, MeasureTheory.integral_prod G hG_int, fbmKernelMatrix_def,
    integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [fbmKernelOp_def, ← integral_const_mul]
  have hsub : Set.Ioo 0 t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2.le
  have hind : (∫ τ in Set.Ioo 0 T, hatLegendrePoly T i t * hatLegendrePoly T j τ *
        fbmKernel H t τ) =
      ∫ τ in Set.Ioo 0 T, (Set.Ioo 0 t).indicator
        (fun τ ↦ hatLegendrePoly T i t * (fbmKernel H t τ * hatLegendrePoly T j τ)) τ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    by_cases hτt : τ < t
    · simp only [Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hτ.1, hτt⟩]; ring
    · simp only [Set.indicator_of_notMem (s := Set.Ioo 0 t) (fun hm ↦ hτt hm.2),
        fbmKernel_def, show ¬ (0 < τ ∧ τ < t) from fun h ↦ hτt h.2, ↓reduceIte, mul_zero]
  rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]

/-- **Theorem 1, Column Expansion** (Eq. (21)):
for `H ∈ (0, 1)` and `0 < T`,
`K_{ij}^H = a_H Γ(3/2 - H) √((2j + 1) / T) ∑_{k=0}^j (l_{jk} (3/2 - H)^{\overline{k}} /`
`(T^k (H + 1/2 + k) k!)) F_i^{H + 1/2 + k}`. -/
theorem fbmKernelMatrix_eq_sum {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (i j : ℕ) :
    fbmKernelMatrix H T i j =
      fbmKernelConst H * Real.Gamma (3 / 2 - H) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (j + 1),
          (hatLegendreCoeff j k * risingFactorial (3 / 2 - H) k /
            (T ^ k * (H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) *
          powerLegendreCoeff (H + 1 / 2 + (k : ℝ)) T i := by
  have hfact_op {t : ℝ} (ht : 0 < t) :
      fbmKernelOp H (hatLegendrePoly T j) t =
        fbmKernelConst H * Real.Gamma (3 / 2 - H) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
          ∑ k ∈ Finset.range (j + 1),
            (hatLegendreCoeff j k * risingFactorial (3 / 2 - H) k /
              (T ^ k * (H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) * t ^ (H + 1 / 2 + (k : ℝ)) := by
    rw [fbmKernelOp_eq_fbmFactoredOp hH0 hH1 ht (continuous_hatLegendrePoly T j).continuousOn]
    have hsplit : ∀ k ∈ Finset.range (j + 1),
        fbmFactoredOp H (fun τ : ℝ ↦ (hatLegendreCoeff j k / T ^ k) * τ ^ k) t =
          (hatLegendreCoeff j k / T ^ k) * fbmFactoredOp H (fun τ : ℝ ↦ τ ^ k) t := by
      intro k _
      have hk_cont : ContinuousOn (fun τ : ℝ ↦ τ ^ k) (Set.Icc 0 t) :=
        (continuous_pow k).continuousOn
      have hck_cont : ContinuousOn (fun τ : ℝ ↦ (hatLegendreCoeff j k / T ^ k) * τ ^ k)
          (Set.Icc 0 t) := (continuous_const.mul (continuous_pow k)).continuousOn
      rw [← fbmKernelOp_eq_fbmFactoredOp hH0 hH1 ht hck_cont,
        ← fbmKernelOp_eq_fbmFactoredOp hH0 hH1 ht hk_cont, fbmKernelOp_def, fbmKernelOp_def,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have hlin : fbmFactoredOp H (hatLegendrePoly T j) t =
        Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∑ k ∈ Finset.range (j + 1),
          (hatLegendreCoeff j k / T ^ k) * fbmFactoredOp H (fun τ : ℝ ↦ τ ^ k) t := by
      rw [← fbmKernelOp_eq_fbmFactoredOp hH0 hH1 ht (continuous_hatLegendrePoly T j).continuousOn,
        fbmKernelOp_def]
      have hcongr : (∫ τ in Set.Ioo 0 t, fbmKernel H t τ * hatLegendrePoly T j τ) =
          Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∫ τ in Set.Ioo 0 t,
            ∑ k ∈ Finset.range (j + 1),
              fbmKernel H t τ * ((hatLegendreCoeff j k / T ^ k) * τ ^ k) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [hatLegendrePoly_def]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hint : ∀ k ∈ Finset.range (j + 1),
          IntegrableOn (fun τ : ℝ ↦ fbmKernel H t τ * ((hatLegendreCoeff j k / T ^ k) * τ ^ k))
            (Set.Ioo 0 t) := by
        intro k _
        obtain ⟨C, hC_pos, hC⟩ := abs_fbmKernel_le hH0 hH1 ht
        obtain ⟨ha, hb, _⟩ := fbmKernel_exponents_pos hH0 hH1
        let a : ℝ := 1 - max (1 / 2 - H) 0
        let b : ℝ := 1 - |H - 1 / 2|
        have ha_eq : a - 1 = -max (1 / 2 - H) 0 := by dsimp [a]; ring
        have hb_eq : b - 1 = -|H - 1 / 2| := by dsimp [b]; ring
        let M : ℝ := C * |hatLegendreCoeff j k / T ^ k| * t ^ k
        have hdom : IntegrableOn (fun τ : ℝ ↦ M * ((t - τ) ^ (a - 1) * τ ^ (b - 1)))
            (Set.Ioo 0 t) :=
          ((MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow ha hb ht).congr_fun
            (fun _ _ ↦ by rw [sub_zero]) measurableSet_Ioo).const_mul M
        have hmeas : AEStronglyMeasurable
            (fun τ : ℝ ↦ fbmKernel H t τ * ((hatLegendreCoeff j k / T ^ k) * τ ^ k))
            (volume.restrict (Set.Ioo 0 t)) :=
          (((measurable_fbmKernel hH0).comp (measurable_const.prodMk measurable_id)).mul
            (measurable_const.mul (measurable_id.pow_const k))).aestronglyMeasurable
        refine hdom.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hk := hC t τ le_rfl
        simp only [hτ.1, hτ.2, and_self, ↓reduceIte, mul_one] at hk
        have hτk : |τ ^ k| ≤ t ^ k := by
          rw [abs_of_nonneg (pow_nonneg hτ.1.le k)]
          exact pow_le_pow_left₀ hτ.1.le hτ.2.le k
        have hτ_nn : 0 ≤ τ ^ (-|H - 1 / 2|) := Real.rpow_nonneg hτ.1.le _
        have hdt_nn : 0 ≤ (t - τ) ^ (-max (1 / 2 - H) 0) :=
          Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |fbmKernel H t τ| * (|hatLegendreCoeff j k / T ^ k| * |τ ^ k|)
            ≤ (C * τ ^ (-|H - 1 / 2|) * (t - τ) ^ (-max (1 / 2 - H) 0)) *
                (|hatLegendreCoeff j k / T ^ k| * t ^ k) :=
              mul_le_mul hk (mul_le_mul_of_nonneg_left hτk (abs_nonneg _))
                (by positivity) (mul_nonneg (mul_nonneg hC_pos.le hτ_nn) hdt_nn)
          _ = M * ((t - τ) ^ (a - 1) * τ ^ (b - 1)) := by
              rw [ha_eq, hb_eq]; dsimp [M]; ring
      rw [hcongr, integral_finsetSum _ hint]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← fbmKernelOp_def]
      calc fbmKernelOp H (fun τ ↦ hatLegendreCoeff j k / T ^ k * τ ^ k) t
          = fbmFactoredOp H (fun τ ↦ hatLegendreCoeff j k / T ^ k * τ ^ k) t :=
            fbmKernelOp_eq_fbmFactoredOp hH0 hH1 ht
              (continuous_const.mul (continuous_pow k)).continuousOn
        _ = hatLegendreCoeff j k / T ^ k * fbmFactoredOp H (fun τ ↦ τ ^ k) t := hsplit k hk
    rw [hlin, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fbmFactoredOp_pow hH0 hH1 ht k]
    have hG : Real.Gamma (3 / 2 - H + (k : ℝ)) =
        Real.Gamma (3 / 2 - H) * risingFactorial (3 / 2 - H) k :=
      gamma_add_nat_eq_mul_risingFactorial (by linarith) k
    have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hden_ne : H + 1 / 2 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
    rw [hG]; field_simp [hfac_ne, hden_ne, hTk]
  rw [fbmKernelMatrix_def, integral_Icc_eq_integral_Ioc]
  have hcongr : ∫ t in Set.Ioc 0 T, hatLegendrePoly T i t * fbmKernelOp H (hatLegendrePoly T j) t =
      fbmKernelConst H * Real.Gamma (3 / 2 - H) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        ∫ t in Set.Ioc 0 T, ∑ k ∈ Finset.range (j + 1),
          (hatLegendreCoeff j k * risingFactorial (3 / 2 - H) k /
            (T ^ k * (H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) *
          (hatLegendrePoly T i t * t ^ (H + 1 / 2 + (k : ℝ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hfact_op ht.1]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, integral_Ioc_sum_const_mul_hatLegendrePoly_mul_rpow (by linarith) hT i j]

/-- Multiplicative recurrence factor `Π_k^{(ij)}` in Theorem 1 (Eq. (22)). -/
def fbmKernelRecTerm (H : ℝ) (i j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    ((H + 1 / 2 + ((k + 1 : ℕ) : ℝ)) ^ 2 * (((k + 1 : ℕ) : ℝ) - 1 / 2 - H) /
        ((k + 1 : ℕ) : ℝ) ^ 3) *
      (((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (H + 1 / 2 - (i : ℝ) + ((k + 1 : ℕ) : ℝ))) *
      (((j : ℝ) + ((k + 1 : ℕ) : ℝ)) / (H + 1 / 2 + (i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) *
      fbmKernelRecTerm H i j k

@[simp, grind =] theorem fbmKernelRecTerm_zero (H : ℝ) (i j : ℕ) :
    fbmKernelRecTerm H i j 0 = 1 := by rw [fbmKernelRecTerm]

@[simp, grind =] theorem fbmKernelRecTerm_succ (H : ℝ) (i j k : ℕ) :
    fbmKernelRecTerm H i j (k + 1) =
      ((H + 1 / 2 + ((k + 1 : ℕ) : ℝ)) ^ 2 * (((k + 1 : ℕ) : ℝ) - 1 / 2 - H) /
          ((k + 1 : ℕ) : ℝ) ^ 3) *
        (((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (H + 1 / 2 - (i : ℝ) + ((k + 1 : ℕ) : ℝ))) *
        (((j : ℝ) + ((k + 1 : ℕ) : ℝ)) / (H + 1 / 2 + (i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) *
        fbmKernelRecTerm H i j k := by rw [fbmKernelRecTerm]

private lemma fbmKernelRecTerm_eq_prod (H : ℝ) (i j k : ℕ) :
    fbmKernelRecTerm H i j k = ∏ m ∈ Finset.Icc 1 k,
      (((H + 1 / 2 + (m : ℝ)) ^ 2 * ((m : ℝ) - 1 / 2 - H) / (m : ℝ) ^ 3) *
        (((j : ℝ) - (m : ℝ) + 1) / (H + 1 / 2 - (i : ℝ) + (m : ℝ))) *
        (((j : ℝ) + (m : ℝ)) / (H + 1 / 2 + (i : ℝ) + (m : ℝ) + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fbmKernelRecTerm_succ, Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, mul_comm]

/-- **Theorem 1, Expanded Recurrence Formula** (Eq. (22)):
for `H ∈ (0, 1)`, `H ≠ 1 / 2`, and `0 < T`,
`K_{ij}^H = a_H Γ(1/2 - H) √((2j + 1) / T) F_i^{H + 1/2} ∑_{k=0}^j (-1)^{j - k} ((1/2 - H + k)/`
`(H + 1/2 + k)) Π_k^{(ij)}`. -/
theorem fbmKernelMatrix_eq_expanded {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hH_half : H ≠ 1 / 2)
    (hT : 0 < T) (i j : ℕ) :
    fbmKernelMatrix H T i j =
      fbmKernelConst H * Real.Gamma (1 / 2 - H) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        powerLegendreCoeff (H + 1 / 2) T i *
        ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (j - k) * ((1 / 2 - H + (k : ℝ)) / (H + 1 / 2 + (k : ℝ))) *
            fbmKernelRecTerm H i j k := by
  have hne_half : 1 / 2 - H ≠ 0 := sub_ne_zero.mpr hH_half.symm
  have hG32 : Real.Gamma (3 / 2 - H) = (1 / 2 - H) * Real.Gamma (1 / 2 - H) := by
    rw [show (3 / 2 - H : ℝ) = (1 / 2 - H) + 1 by ring, Real.Gamma_add_one hne_half]
  have hnotNat : ∀ n : ℕ, H + 1 / 2 ≠ (n : ℝ) := by
    intro n hn
    rcases n with _ | n
    · simp only [Nat.cast_zero] at hn; linarith
    · rcases n with _ | n
      · exact hH_half (by push_cast at hn; linarith)
      · have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
        linarith
  rw [fbmKernelMatrix_eq_sum hH0 hH1 hT i j, hG32]
  simp only [fbmKernelRecTerm_eq_prod]
  have hpre : fbmKernelConst H * ((1 / 2 - H) * Real.Gamma (1 / 2 - H)) *
        Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (j + 1),
          (hatLegendreCoeff j k * risingFactorial (3 / 2 - H) k /
            (T ^ k * (H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) *
          powerLegendreCoeff (H + 1 / 2 + (k : ℝ)) T i =
      fbmKernelConst H * Real.Gamma (1 / 2 - H) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        powerLegendreCoeff (H + 1 / 2) T i *
        ∑ k ∈ Finset.range (j + 1),
          ((1 / 2 - H) *
            (hatLegendreCoeff j k * risingFactorial (3 / 2 - H) k /
              (T ^ k * (H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) *
            (T ^ k * risingFactorial (H + 1 / 2 + 1) k ^ 2 /
              (risingFactorial (H + 1 / 2 - (i : ℝ) + 1) k *
                risingFactorial (H + 1 / 2 + (i : ℝ) + 2) k))) := by
    rw [mul_assoc (fbmKernelConst H * Real.Gamma (1 / 2 - H) *
          Real.sqrt ((2 * (j : ℝ) + 1) / T)) (powerLegendreCoeff (H + 1 / 2) T i),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [powerLegendreCoeff_add_nat (by linarith) hT hnotNat i k]; ring
  rw [hpre]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hshift : ∀ r : ℕ, (1 / 2 - H) * risingFactorial (3 / 2 - H) r =
      (1 / 2 - H + (r : ℝ)) * ∏ m ∈ Finset.Icc 1 r, ((m : ℝ) - 1 / 2 - H) := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      rw [risingFactorial_succ, ← mul_assoc, ih, Finset.prod_Icc_succ_top (Nat.succ_pos r)]
      push_cast; ring
  have hris1 : risingFactorial (H + 1 / 2 + 1) k =
      ∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (m : ℝ)) := by
    rw [risingFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  have hris2 : risingFactorial (H + 1 / 2 - (i : ℝ) + 1) k =
      ∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 - (i : ℝ) + (m : ℝ)) := by
    rw [risingFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  have hris3 : risingFactorial (H + 1 / 2 + (i : ℝ) + 2) k =
      ∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (i : ℝ) + (m : ℝ) + 1) := by
    rw [risingFactorial_eq_prod_Icc]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  have hfac : (k ! : ℝ) = ∏ m ∈ Finset.Icc 1 k, (m : ℝ) := factorial_eq_prod_Icc k
  rw [hatLegendreCoeff_eq_prod hkj, hris1, hris2, hris3]
  have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hden_ne : H + 1 / 2 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod : (∏ m ∈ Finset.Icc 1 k,
        (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) *
      (∏ m ∈ Finset.Icc 1 k, ((m : ℝ) - 1 / 2 - H)) *
      (∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (m : ℝ))) ^ 2 /
      ((∏ m ∈ Finset.Icc 1 k, (m : ℝ)) *
        ((∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 - (i : ℝ) + (m : ℝ))) *
          ∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (i : ℝ) + (m : ℝ) + 1))) =
      ∏ m ∈ Finset.Icc 1 k,
        (((H + 1 / 2 + (m : ℝ)) ^ 2 * ((m : ℝ) - 1 / 2 - H) / (m : ℝ) ^ 3) *
          (((j : ℝ) - (m : ℝ) + 1) / (H + 1 / 2 - (i : ℝ) + (m : ℝ))) *
          (((j : ℝ) + (m : ℝ)) / (H + 1 / 2 + (i : ℝ) + (m : ℝ) + 1))) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    field_simp [hm_ne]
  calc (1 / 2 - H) * ((-1 : ℝ) ^ (j - k) * (∏ m ∈ Finset.Icc 1 k,
          (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) *
          risingFactorial (3 / 2 - H) k /
          (T ^ k * (H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) *
        (T ^ k * (∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (m : ℝ))) ^ 2 /
          ((∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 - (i : ℝ) + (m : ℝ))) *
            ∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (i : ℝ) + (m : ℝ) + 1)))
      = (-1 : ℝ) ^ (j - k) * ((1 / 2 - H + (k : ℝ)) / (H + 1 / 2 + (k : ℝ))) *
          ((∏ m ∈ Finset.Icc 1 k,
              (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) *
            (∏ m ∈ Finset.Icc 1 k, ((m : ℝ) - 1 / 2 - H)) *
            (∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (m : ℝ))) ^ 2 /
            ((∏ m ∈ Finset.Icc 1 k, (m : ℝ)) *
              ((∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 - (i : ℝ) + (m : ℝ))) *
                ∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (i : ℝ) + (m : ℝ) + 1)))) := by
        have hstep : (1 / 2 - H) * risingFactorial (3 / 2 - H) k =
            (1 / 2 - H + (k : ℝ)) * ∏ m ∈ Finset.Icc 1 k, ((m : ℝ) - 1 / 2 - H) := hshift k
        have heq1 : (1 / 2 - H) *
            ((-1 : ℝ) ^ (j - k) *
              (∏ m ∈ Finset.Icc 1 k, ((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2) *
              risingFactorial (3 / 2 - H) k /
              (T ^ k * (H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) *
            (T ^ k * (∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (m : ℝ))) ^ 2 /
              ((∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 - (i : ℝ) + (m : ℝ))) *
                ∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (i : ℝ) + (m : ℝ) + 1))) =
            ((1 / 2 - H) * risingFactorial (3 / 2 - H) k) * (-1 : ℝ) ^ (j - k) *
              (∏ m ∈ Finset.Icc 1 k, ((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2) *
              (T ^ k / T ^ k) * (∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (m : ℝ))) ^ 2 /
              ((H + 1 / 2 + (k : ℝ)) * (k ! : ℝ) *
                ((∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 - (i : ℝ) + (m : ℝ))) *
                  ∏ m ∈ Finset.Icc 1 k, (H + 1 / 2 + (i : ℝ) + (m : ℝ) + 1))) := by
          field_simp [hTk, hfac_ne, hden_ne]
        rw [heq1, hstep, div_self hTk, mul_one, ← hfac]
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hprod]

end KernelMatrix

/-! ### 5. Remark 1 (`H = 1 / 2` Reduction and `T^{H + 1 / 2}` Self-Similarity Scaling) -/

section Remark1Scaling

/-- **Remark 1**: at `H = 1 / 2`, `K_{ij}^{1/2}` coincides with the tridiagonal
integration matrix `P_{ij}^{-1}` (`rlIntegralOneMatrix T i j`) for `0 < T`. -/
theorem fbmKernelMatrix_half_eq {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    fbmKernelMatrix (1 / 2) T i j = rlIntegralOneMatrix T i j := by
  rw [fbmKernelMatrix_def, ← integral_Icc_hatLegendrePoly_mul_integral_Ioo hT i j]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [fbmKernelOp_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  simp only [fbmKernel_half, hτ.1, hτ.2, and_self, ↓reduceIte, one_mul]

/-- **Self-similarity scaling law** (Section 4, lines 388–391): for `H ∈ (0, 1)` and `0 < T`,
`K_{ij}^H(T) = T^{H + 1 / 2} K_{ij}^H(1)`. -/
theorem fbmKernelMatrix_mul_scale {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (i j : ℕ) :
    fbmKernelMatrix H T i j = T ^ (H + 1 / 2) * fbmKernelMatrix H 1 i j := by
  rw [fbmKernelMatrix_eq_sum hH0 hH1 hT i j, fbmKernelMatrix_eq_sum hH0 hH1 zero_lt_one i j,
    div_one, Real.sqrt_div (by positivity)]
  have hTsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  rw [mul_assoc (fbmKernelConst H * Real.Gamma (3 / 2 - H)),
    show Real.sqrt (2 * (j : ℝ) + 1) / Real.sqrt T *
        ∑ k ∈ Finset.range (j + 1),
          (hatLegendreCoeff j k * risingFactorial (3 / 2 - H) k /
            (T ^ k * (H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) *
          powerLegendreCoeff (H + 1 / 2 + (k : ℝ)) T i =
      T ^ (H + 1 / 2) *
        (Real.sqrt (2 * (j : ℝ) + 1) *
          ∑ k ∈ Finset.range (j + 1),
            (hatLegendreCoeff j k * risingFactorial (3 / 2 - H) k /
              ((1 : ℝ) ^ k * (H + 1 / 2 + (k : ℝ)) * (k ! : ℝ))) *
            powerLegendreCoeff (H + 1 / 2 + (k : ℝ)) 1 i) by
      rw [mul_left_comm (T ^ (H + 1 / 2)) (Real.sqrt (2 * (j : ℝ) + 1)), Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [powerLegendreCoeff_mul_scale (by linarith [Nat.cast_nonneg (α := ℝ) k]) hT,
        one_pow, one_mul, Real.rpow_add hT, Real.rpow_add hT, Real.rpow_natCast]
      have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
      have hTpow : T ^ (H + 1 / 2) * T ^ (1 / 2 : ℝ) / Real.sqrt T = T ^ (H + 1 / 2) := by
        rw [Real.sqrt_eq_rpow, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hT _).ne']
      have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hden_ne : H + 1 / 2 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [← hTpow]
      field_simp [hTk, hfac_ne, hden_ne, hTsqrt]
      rw [Real.sqrt_eq_rpow]; ring]
  ring

end Remark1Scaling

end Papers.arxiv_2503_04575


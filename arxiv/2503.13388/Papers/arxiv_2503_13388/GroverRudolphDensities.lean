module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2503_13388.TrigonometricDecomposition

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analytical Densities and Grover--Rudolph Angle Evaluations for Sections 4.3 and 4.4

Formalization of the probability density functions, dyadic subinterval integrals, and exact
Grover--Rudolph rotation parameters for the powers-of-two task in Section 4.3 (lines 1530--1596)
and the piecewise-linear tent density example in Section 4.4 (lines 1601--1691) of Antonio Falcó,
Daniela Falcó--Pomares, and Hermann G. Matthies, *"A mathematical model for a universal digital
quantum computer with an application to the Grover-Rudolph algorithm"* (`arXiv:2503.13388v5`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- **Powers-of-two step density (`powersOfTwoDensity`)**:
  - `powersOfTwoDensity`, `powersOfTwoDensity_nonneg`, `powersOfTwoDensity_nonneg_on_Icc`,
    `intervalIntegrable_powersOfTwoDensity`, `integral_powersOfTwoDensity_dyadic`,
    `integral_powersOfTwoDensity_unit`, `prod_trigAmp_groverAngle_powersOfTwoDensity_sq`.
  - Exact evaluation of all seven 3-qubit Grover--Rudolph angle parameters:
    `groverAngle_powersOfTwoDensity_nil` (`= arccos √(2/3)`),
    `groverAngle_powersOfTwoDensity_zero` (`= π / 4`),
    `groverAngle_powersOfTwoDensity_one` (`= 0`),
    `groverAngle_powersOfTwoDensity_zero_zero` (`= π / 2`),
    `groverAngle_powersOfTwoDensity_one_zero` (`= 0`),
    `groverAngle_powersOfTwoDensity_zero_one` (`= 0`),
    `groverAngle_powersOfTwoDensity_one_one` (`= π / 2`), together with
    `arccos_sqrt_two_div_three_ne_pi_div_six` and
    `groverAngle_powersOfTwoDensity_zero_ne_pi_div_two`.
- **Piecewise-linear tent density (`tentDensity`)**:
  - `tentDensity`, `continuous_tentDensity`, `intervalIntegrable_tentDensity`,
    `tentDensity_nonneg`, `integral_tentDensity_unit`, `integral_tentDensity_dyadic`,
    `prod_trigAmp_groverAngle_tentDensity_sq`.
  - Exact evaluation of all seven 3-qubit Grover--Rudolph angle parameters:
    `groverAngle_tentDensity_nil` (`= π / 4`),
    `groverAngle_tentDensity_zero` (`= π / 3`),
    `groverAngle_tentDensity_one` (`= π / 6`),
    `groverAngle_tentDensity_zero_zero` (`= π / 3`),
    `groverAngle_tentDensity_one_one` (`= π / 6`),
    `groverAngle_tentDensity_zero_one` (`= arccos (√21 / 6)`),
    `groverAngle_tentDensity_one_zero` (`= arccos (√15 / 6)`), plus
    `groverAngle_tentDensity_mem_Ioo` and `groverAngle_tentDensity_mem_Ioc`.

## Source correspondence

`article_v5.tex` (`arXiv:2503.13388v5`):
- Section 4.3 (lines 1541--1595): `powersOfTwoDensity`, `integral_powersOfTwoDensity_dyadic`,
  `groverAngle_powersOfTwoDensity_*`.
- Section 4.4 (lines 1603--1684): `tentDensity`, `integral_tentDensity_dyadic`,
  `groverAngle_tentDensity_*`.

## Formalization Notes

1. **Powers-of-two angle arithmetic** (`arXiv:2503.13388v5`, Sec. 4.3, lines 1560, 1569, 1593):
   line 1560 writes $\arccos\sqrt{2/3} = \pi / 6$ (whereas $\cos(\pi/6) = \sqrt{3}/2$, so
   $\arccos\sqrt{2/3} \ne \pi / 6$, `arccos_sqrt_two_div_three_ne_pi_div_six`), and line 1569
   writes $\theta_0 = \arccos\sqrt{(\int_0^{1/4}\varrho)/(\int_0^{1/2}\varrho)} = \pi / 2$
   (whereas $(\int_0^{1/4}\varrho)/(\int_0^{1/2}\varrho) = (1/3)/(2/3) = 1/2$, so
   $\theta_0 = \arccos(1/\sqrt{2}) = \pi / 4 \ne \pi / 2$, `groverAngle_powersOfTwoDensity_zero`
   and `groverAngle_powersOfTwoDensity_zero_ne_pi_div_two`).
-/

public section

namespace Papers.arxiv_2503_13388

/-! ### 1. Trigonometric and binary evaluation helpers -/

private lemma symm_binaryEquiv_nil (w : Fin 0 → Fin 2) :
    ((binaryEquiv 0).symm w).val = 0 := by
  simp

private lemma symm_binaryEquiv_one (b : Fin 2) :
    ((binaryEquiv 1).symm ![b]).val = b.val := by
  rw [binaryEquiv_symm_apply]
  simp

private lemma symm_binaryEquiv_two (b₀ b₁ : Fin 2) :
    ((binaryEquiv 2).symm ![b₀, b₁]).val = b₀.val + 2 * b₁.val := by
  rw [binaryEquiv_symm_apply]
  simp [Fin.sum_univ_two, mul_comm]

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_thirty_six_eq_six : Real.sqrt 36 = 6 := by
  rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma arccos_sqrt_half : Real.arccos (Real.sqrt (1 / 2)) = Real.pi / 4 := by
  refine Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) ?_
  have hhalf : (1 / 2 : ℝ) = 2 / 4 := by norm_num
  rw [hhalf, Real.sqrt_div (by norm_num), sqrt_four_eq_two, Real.cos_pi_div_four]

private lemma arccos_sqrt_quarter : Real.arccos (Real.sqrt (1 / 4)) = Real.pi / 3 := by
  refine Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, sqrt_four_eq_two, Real.cos_pi_div_three]

private lemma arccos_sqrt_three_quarters : Real.arccos (Real.sqrt (3 / 4)) = Real.pi / 6 := by
  refine Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [Real.sqrt_div (by norm_num), sqrt_four_eq_two, Real.cos_pi_div_six]

/-! ### 2. Powers-of-two step density (`powersOfTwoDensity`) -/

/-- Step probability density $\varrho(x) = \frac{8}{3}(\mathbf{1}_{[1/8,2/8]}(x) +
\mathbf{1}_{[2/8,3/8]}(x) + \mathbf{1}_{[4/8,5/8]}(x))$ on $[0, 1]$ encoding the uniform
distribution over $\{1, 2, 4\} \subset \mathbb{Z}_8$. -/
noncomputable def powersOfTwoDensity (x : ℝ) : ℝ :=
  (8 / 3 : ℝ) *
    (Set.indicator (Set.Icc (1 / 8 : ℝ) (2 / 8)) (fun _ ↦ (1 : ℝ)) x +
      Set.indicator (Set.Icc (2 / 8 : ℝ) (3 / 8)) (fun _ ↦ (1 : ℝ)) x +
      Set.indicator (Set.Icc (4 / 8 : ℝ) (5 / 8)) (fun _ ↦ (1 : ℝ)) x)

lemma powersOfTwoDensity_def (x : ℝ) :
    powersOfTwoDensity x =
      (8 / 3 : ℝ) *
        (Set.indicator (Set.Icc (1 / 8 : ℝ) (2 / 8)) (fun _ ↦ (1 : ℝ)) x +
          Set.indicator (Set.Icc (2 / 8 : ℝ) (3 / 8)) (fun _ ↦ (1 : ℝ)) x +
          Set.indicator (Set.Icc (4 / 8 : ℝ) (5 / 8)) (fun _ ↦ (1 : ℝ)) x) := by rfl

private lemma indicator_one_nonneg (s : Set ℝ) (x : ℝ) :
    0 ≤ Set.indicator s (fun _ ↦ (1 : ℝ)) x :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Pointwise nonnegativity of `powersOfTwoDensity` on all of $\mathbb{R}$. -/
theorem powersOfTwoDensity_nonneg (x : ℝ) : 0 ≤ powersOfTwoDensity x := by
  rw [powersOfTwoDensity_def]
  exact mul_nonneg (by positivity)
    (add_nonneg (add_nonneg (indicator_one_nonneg _ x) (indicator_one_nonneg _ x))
      (indicator_one_nonneg _ x))

/-- Nonnegativity of `powersOfTwoDensity` on $[0, 1]$. -/
theorem powersOfTwoDensity_nonneg_on_Icc :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ powersOfTwoDensity x := fun x _ ↦
  powersOfTwoDensity_nonneg x

private lemma intervalIntegrable_indicator_Icc (c d a b : ℝ) :
    IntervalIntegrable (Set.indicator (Set.Icc c d) (fun _ ↦ (1 : ℝ)))
      MeasureTheory.volume a b := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  exact ⟨h1.1.indicator measurableSet_Icc, h1.2.indicator measurableSet_Icc⟩

/-- Interval integrability of `powersOfTwoDensity` over any interval $[a, b]$. -/
theorem intervalIntegrable_powersOfTwoDensity_ab (a b : ℝ) :
    IntervalIntegrable powersOfTwoDensity MeasureTheory.volume a b := by
  have h12 := intervalIntegrable_indicator_Icc (1 / 8) (2 / 8) a b
  have h23 := intervalIntegrable_indicator_Icc (2 / 8) (3 / 8) a b
  have h45 := intervalIntegrable_indicator_Icc (4 / 8) (5 / 8) a b
  exact ((h12.add h23).add h45).const_mul (8 / 3)

/-- Interval integrability of `powersOfTwoDensity` on $[0, 1]$. -/
theorem intervalIntegrable_powersOfTwoDensity :
    IntervalIntegrable powersOfTwoDensity MeasureTheory.volume 0 1 :=
  intervalIntegrable_powersOfTwoDensity_ab 0 1

private lemma integral_indicator_Icc_of_subset {c d a b : ℝ} (hab : a ≤ b)
    (hca : c ≤ a) (hbd : b ≤ d) :
    (∫ x in a..b, Set.indicator (Set.Icc c d) (fun _ ↦ (1 : ℝ)) x) = b - a := by
  have hcongr : Set.EqOn (Set.indicator (Set.Icc c d) (fun _ ↦ (1 : ℝ)))
      (fun _ ↦ (1 : ℝ)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    exact Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hca.trans hx.1, hx.2.trans hbd⟩) _
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

private lemma integral_indicator_Icc_of_disjoint {c d a b : ℝ} (hab : a ≤ b)
    (hdisj : d ≤ a ∨ b ≤ c) :
    (∫ x in a..b, Set.indicator (Set.Icc c d) (fun _ ↦ (1 : ℝ)) x) = 0 := by
  have hcongr : (Set.Ioo a b).EqOn (Set.indicator (Set.Icc c d) (fun _ ↦ (1 : ℝ)))
      (fun _ ↦ (0 : ℝ)) := by
    intro x hx
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    rcases hdisj with hda | hbc
    · linarith [hx.1, hmem.2]
    · linarith [hx.2, hmem.1]
  rw [intervalIntegral.integral_congr_Ioo_of_le hab hcongr, intervalIntegral.integral_zero]

private lemma integral_powersOfTwoDensity_subinterval {a b : ℝ}
    (v₁ v₂ v₃ : ℝ)
    (h₁ : (∫ x in a..b, Set.indicator (Set.Icc (1 / 8 : ℝ) (2 / 8)) (fun _ ↦ (1 : ℝ)) x) = v₁)
    (h₂ : (∫ x in a..b, Set.indicator (Set.Icc (2 / 8 : ℝ) (3 / 8)) (fun _ ↦ (1 : ℝ)) x) = v₂)
    (h₃ : (∫ x in a..b, Set.indicator (Set.Icc (4 / 8 : ℝ) (5 / 8)) (fun _ ↦ (1 : ℝ)) x) = v₃) :
    (∫ x in a..b, powersOfTwoDensity x) = (8 / 3 : ℝ) * (v₁ + v₂ + v₃) := by
  have hi₁ := intervalIntegrable_indicator_Icc (1 / 8) (2 / 8) a b
  have hi₂ := intervalIntegrable_indicator_Icc (2 / 8) (3 / 8) a b
  have hi₃ := intervalIntegrable_indicator_Icc (4 / 8) (5 / 8) a b
  simp only [powersOfTwoDensity_def]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi₁.add hi₂) hi₃,
    intervalIntegral.integral_add hi₁ hi₂, h₁, h₂, h₃]

private lemma dyadicPoint_three (m : ℕ) : dyadicPoint 3 m = (m : ℝ) / 8 := by
  norm_num [dyadicPoint_def]

/-- Dyadic integral of `powersOfTwoDensity` over $[k / 8, (k + 1) / 8]$ for $k \in \mathbb{Z}_8$:
equals $1 / 3$ when $k \in \{1, 2, 4\}$ and $0$ otherwise. -/
theorem integral_powersOfTwoDensity_dyadic (k : Fin 8) :
    (∫ x in dyadicPoint 3 k.val..dyadicPoint 3 (k.val + 1), powersOfTwoDensity x) =
      if k ∈ ({1, 2, 4} : Finset (Fin 8)) then (1 / 3 : ℝ) else 0 := by
  rw [dyadicPoint_three, dyadicPoint_three]
  fin_cases k
  · have hmem : (0 : Fin 8) ∉ ({1, 2, 4} : Finset (Fin 8)) := by decide
    simp only [Fin.zero_eta, zero_add, Nat.cast_zero, Nat.cast_one, zero_div, hmem, ↓reduceIte]
    rw [integral_powersOfTwoDensity_subinterval 0 0 0
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inr (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inr (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inr (by norm_num)))]
    norm_num
  · have hmem : (1 : Fin 8) ∈ ({1, 2, 4} : Finset (Fin 8)) := by decide
    simp only [Fin.mk_one, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, hmem, ↓reduceIte]
    rw [integral_powersOfTwoDensity_subinterval (2 / 8 - 1 / 8) 0 0
      (integral_indicator_Icc_of_subset (by norm_num) (by norm_num) (by norm_num))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inr (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inr (by norm_num)))]
    norm_num
  · have hmem : (2 : Fin 8) ∈ ({1, 2, 4} : Finset (Fin 8)) := by decide
    change (∫ x in ((2 : ℕ) : ℝ) / 8..((3 : ℕ) : ℝ) / 8, powersOfTwoDensity x) =
      if (2 : Fin 8) ∈ ({1, 2, 4} : Finset (Fin 8)) then 1 / 3 else 0
    simp only [Nat.cast_ofNat, hmem, ↓reduceIte]
    rw [integral_powersOfTwoDensity_subinterval 0 (3 / 8 - 2 / 8) 0
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_subset (by norm_num) (by norm_num) (by norm_num))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inr (by norm_num)))]
    norm_num
  · have hmem : (3 : Fin 8) ∉ ({1, 2, 4} : Finset (Fin 8)) := by decide
    change (∫ x in ((3 : ℕ) : ℝ) / 8..((4 : ℕ) : ℝ) / 8, powersOfTwoDensity x) =
      if (3 : Fin 8) ∈ ({1, 2, 4} : Finset (Fin 8)) then 1 / 3 else 0
    simp only [Nat.cast_ofNat, hmem, ↓reduceIte]
    rw [integral_powersOfTwoDensity_subinterval 0 0 0
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inr (by norm_num)))]
    norm_num
  · have hmem : (4 : Fin 8) ∈ ({1, 2, 4} : Finset (Fin 8)) := by decide
    change (∫ x in ((4 : ℕ) : ℝ) / 8..((5 : ℕ) : ℝ) / 8, powersOfTwoDensity x) =
      if (4 : Fin 8) ∈ ({1, 2, 4} : Finset (Fin 8)) then 1 / 3 else 0
    simp only [Nat.cast_ofNat, hmem, ↓reduceIte]
    rw [integral_powersOfTwoDensity_subinterval 0 0 (5 / 8 - 4 / 8)
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_subset (by norm_num) (by norm_num) (by norm_num))]
    norm_num
  · have hmem : (5 : Fin 8) ∉ ({1, 2, 4} : Finset (Fin 8)) := by decide
    change (∫ x in ((5 : ℕ) : ℝ) / 8..((6 : ℕ) : ℝ) / 8, powersOfTwoDensity x) =
      if (5 : Fin 8) ∈ ({1, 2, 4} : Finset (Fin 8)) then 1 / 3 else 0
    simp only [Nat.cast_ofNat, hmem, ↓reduceIte]
    rw [integral_powersOfTwoDensity_subinterval 0 0 0
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))]
    norm_num
  · have hmem : (6 : Fin 8) ∉ ({1, 2, 4} : Finset (Fin 8)) := by decide
    change (∫ x in ((6 : ℕ) : ℝ) / 8..((7 : ℕ) : ℝ) / 8, powersOfTwoDensity x) =
      if (6 : Fin 8) ∈ ({1, 2, 4} : Finset (Fin 8)) then 1 / 3 else 0
    simp only [Nat.cast_ofNat, hmem, ↓reduceIte]
    rw [integral_powersOfTwoDensity_subinterval 0 0 0
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))]
    norm_num
  · have hmem : (7 : Fin 8) ∉ ({1, 2, 4} : Finset (Fin 8)) := by decide
    change (∫ x in ((7 : ℕ) : ℝ) / 8..((8 : ℕ) : ℝ) / 8, powersOfTwoDensity x) =
      if (7 : Fin 8) ∈ ({1, 2, 4} : Finset (Fin 8)) then 1 / 3 else 0
    simp only [Nat.cast_ofNat, hmem, ↓reduceIte]
    rw [integral_powersOfTwoDensity_subinterval 0 0 0
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))
      (integral_indicator_Icc_of_disjoint (by norm_num) (Or.inl (by norm_num)))]
    norm_num

/-- Normalization $\int_0^1 \varrho(x)\,dx = 1$ for `powersOfTwoDensity`. -/
theorem integral_powersOfTwoDensity_unit :
    (∫ x in (0 : ℝ)..1, powersOfTwoDensity x) = 1 := by
  rw [← sum_integral_dyadicPoint_eq 3 intervalIntegrable_powersOfTwoDensity]
  simp_rw [integral_powersOfTwoDensity_dyadic]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcard : ({1, 2, 4} : Finset (Fin 8)).card = 3 := by decide
  rw [Finset.sum_const, hcard]
  norm_num

private lemma groverAngle_nil_eq (ϱ : ℝ → ℝ) (w : Fin 0 → Fin 2) :
    groverAngle ϱ w =
      let parent := ∫ x in (0 : ℝ)..1, ϱ x
      let left := ∫ x in (0 : ℝ)..(1 / 2), ϱ x
      if parent = 0 then Real.pi / 2 else Real.arccos (Real.sqrt (left / parent)) := by
  rw [groverAngle_def, symm_binaryEquiv_nil w]
  have d01 : dyadicPoint 0 1 = 1 := by norm_num [dyadicPoint_def]
  have d11 : dyadicPoint 1 1 = 1 / 2 := by norm_num [dyadicPoint_def]
  simp only [Nat.mul_zero, zero_add, dyadicPoint_zero, d01, d11]

private lemma groverAngle_singleton_eq (ϱ : ℝ → ℝ) (b : Fin 2) :
    groverAngle ϱ ![b] =
      let parent := ∫ x in dyadicPoint 1 b.val..dyadicPoint 1 (b.val + 1), ϱ x
      let left := ∫ x in dyadicPoint 2 (2 * b.val)..dyadicPoint 2 (2 * b.val + 1), ϱ x
      if parent = 0 then Real.pi / 2 else Real.arccos (Real.sqrt (left / parent)) := by
  rw [groverAngle_def, symm_binaryEquiv_one b]

private lemma groverAngle_pair_eq (ϱ : ℝ → ℝ) (b₀ b₁ : Fin 2) :
    groverAngle ϱ ![b₀, b₁] =
      let k := b₀.val + 2 * b₁.val
      let parent := ∫ x in dyadicPoint 2 k..dyadicPoint 2 (k + 1), ϱ x
      let left := ∫ x in dyadicPoint 3 (2 * k)..dyadicPoint 3 (2 * k + 1), ϱ x
      if parent = 0 then Real.pi / 2 else Real.arccos (Real.sqrt (left / parent)) := by
  rw [groverAngle_def, symm_binaryEquiv_two b₀ b₁]

private lemma integral_powersOfTwoDensity_level2 :
    (∫ x in dyadicPoint 2 0..dyadicPoint 2 1, powersOfTwoDensity x) = 1 / 3 ∧
    (∫ x in dyadicPoint 2 1..dyadicPoint 2 2, powersOfTwoDensity x) = 1 / 3 ∧
    (∫ x in dyadicPoint 2 2..dyadicPoint 2 3, powersOfTwoDensity x) = 1 / 3 ∧
    (∫ x in dyadicPoint 2 3..dyadicPoint 2 4, powersOfTwoDensity x) = 0 := by
  have hs0 := integral_dyadicInterval_split (ℓ := 2) (k := 0) (by omega)
    intervalIntegrable_powersOfTwoDensity
  have hs1 := integral_dyadicInterval_split (ℓ := 2) (k := 1) (by omega)
    intervalIntegrable_powersOfTwoDensity
  have hs2 := integral_dyadicInterval_split (ℓ := 2) (k := 2) (by omega)
    intervalIntegrable_powersOfTwoDensity
  have hs3 := integral_dyadicInterval_split (ℓ := 2) (k := 3) (by omega)
    intervalIntegrable_powersOfTwoDensity
  have d0 : (∫ x in dyadicPoint 3 0..dyadicPoint 3 1, powersOfTwoDensity x) = 0 := by
    simpa using integral_powersOfTwoDensity_dyadic 0
  have d1 : (∫ x in dyadicPoint 3 1..dyadicPoint 3 2, powersOfTwoDensity x) = 1 / 3 := by
    simpa using integral_powersOfTwoDensity_dyadic 1
  have d2 : (∫ x in dyadicPoint 3 2..dyadicPoint 3 3, powersOfTwoDensity x) = 1 / 3 := by
    simpa using integral_powersOfTwoDensity_dyadic 2
  have d3 : (∫ x in dyadicPoint 3 3..dyadicPoint 3 4, powersOfTwoDensity x) = 0 := by
    simpa using integral_powersOfTwoDensity_dyadic 3
  have d4 : (∫ x in dyadicPoint 3 4..dyadicPoint 3 5, powersOfTwoDensity x) = 1 / 3 := by
    simpa using integral_powersOfTwoDensity_dyadic 4
  have d5 : (∫ x in dyadicPoint 3 5..dyadicPoint 3 6, powersOfTwoDensity x) = 0 := by
    simpa using integral_powersOfTwoDensity_dyadic 5
  have d6 : (∫ x in dyadicPoint 3 6..dyadicPoint 3 7, powersOfTwoDensity x) = 0 := by
    simpa using integral_powersOfTwoDensity_dyadic 6
  have d7 : (∫ x in dyadicPoint 3 7..dyadicPoint 3 8, powersOfTwoDensity x) = 0 := by
    simpa using integral_powersOfTwoDensity_dyadic 7
  simp only [Nat.mul_zero, zero_add] at hs0 hs1 hs2 hs3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma integral_powersOfTwoDensity_level1 :
    (∫ x in dyadicPoint 1 0..dyadicPoint 1 1, powersOfTwoDensity x) = 2 / 3 ∧
    (∫ x in dyadicPoint 1 1..dyadicPoint 1 2, powersOfTwoDensity x) = 1 / 3 := by
  obtain ⟨h20, h21, h22, h23⟩ := integral_powersOfTwoDensity_level2
  have hs0 := integral_dyadicInterval_split (ℓ := 1) (k := 0) (by omega)
    intervalIntegrable_powersOfTwoDensity
  have hs1 := integral_dyadicInterval_split (ℓ := 1) (k := 1) (by omega)
    intervalIntegrable_powersOfTwoDensity
  simp only [Nat.mul_zero, zero_add] at hs0 hs1
  exact ⟨by linarith, by linarith⟩

/-- Root Grover--Rudolph angle $\theta = \arccos\sqrt{2 / 3}$ for `powersOfTwoDensity`. -/
theorem groverAngle_powersOfTwoDensity_nil (w : Fin 0 → Fin 2) :
    groverAngle powersOfTwoDensity w = Real.arccos (Real.sqrt (2 / 3)) := by
  have hl : (∫ x in (0 : ℝ)..(1 / 2), powersOfTwoDensity x) = 2 / 3 := by
    have h1 := integral_powersOfTwoDensity_level1.1
    have hd1 : dyadicPoint 1 1 = 1 / 2 := by norm_num [dyadicPoint_def]
    rwa [dyadicPoint_zero, hd1] at h1
  rw [groverAngle_nil_eq, integral_powersOfTwoDensity_unit, hl]
  simp only [one_ne_zero, ↓reduceIte, div_one]

/-- Refutation of the arithmetic identity $\arccos\sqrt{2 / 3} = \pi / 6$. -/
theorem arccos_sqrt_two_div_three_ne_pi_div_six :
    Real.arccos (Real.sqrt (2 / 3)) ≠ Real.pi / 6 := by
  intro h
  have hcos := congrArg Real.cos h
  rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg (2 / 3 : ℝ)])
      (Real.sqrt_le_one.mpr (by norm_num)), Real.cos_pi_div_six] at hcos
  have hsq : Real.sqrt (2 / 3) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := congrArg (· ^ 2) hcos
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- The root Grover--Rudolph angle for `powersOfTwoDensity` is not equal to $\pi / 6$. -/
theorem groverAngle_powersOfTwoDensity_nil_ne_pi_div_six (w : Fin 0 → Fin 2) :
    groverAngle powersOfTwoDensity w ≠ Real.pi / 6 := by
  rw [groverAngle_powersOfTwoDensity_nil w]
  exact arccos_sqrt_two_div_three_ne_pi_div_six

/-- Level-1 Grover--Rudolph angle $\theta_0 = \pi / 4$ for `powersOfTwoDensity`. -/
theorem groverAngle_powersOfTwoDensity_zero :
    groverAngle powersOfTwoDensity ![0] = Real.pi / 4 := by
  have hp := integral_powersOfTwoDensity_level1.1
  have hl := integral_powersOfTwoDensity_level2.1
  rw [groverAngle_singleton_eq]
  simp only [Fin.val_zero, Nat.mul_zero, zero_add]
  rw [hp, hl]
  have hne : (2 / 3 : ℝ) ≠ 0 := by norm_num
  have hdiv : (1 / 3 : ℝ) / (2 / 3) = 1 / 2 := by norm_num
  simp only [hne, ↓reduceIte, hdiv, arccos_sqrt_half]

/-- Refutation of $\theta_0 = \pi / 2$ for `powersOfTwoDensity`. -/
theorem groverAngle_powersOfTwoDensity_zero_ne_pi_div_two :
    groverAngle powersOfTwoDensity ![0] ≠ Real.pi / 2 := by
  rw [groverAngle_powersOfTwoDensity_zero]
  linarith [Real.pi_pos]

/-- Level-1 Grover--Rudolph angle $\theta_1 = 0$ for `powersOfTwoDensity`. -/
theorem groverAngle_powersOfTwoDensity_one :
    groverAngle powersOfTwoDensity ![1] = 0 := by
  have hp := integral_powersOfTwoDensity_level1.2
  have hl := integral_powersOfTwoDensity_level2.2.2.1
  rw [groverAngle_singleton_eq]
  simp only [Fin.val_one]
  rw [hp, hl]
  norm_num

/-- Level-2 Grover--Rudolph angle $\theta_{00} = \pi / 2$ for `powersOfTwoDensity`. -/
theorem groverAngle_powersOfTwoDensity_zero_zero :
    groverAngle powersOfTwoDensity ![0, 0] = Real.pi / 2 := by
  have hp := integral_powersOfTwoDensity_level2.1
  have hl : (∫ x in dyadicPoint 3 0..dyadicPoint 3 1, powersOfTwoDensity x) = 0 := by
    rw [dyadicPoint_zero]
    simpa using integral_powersOfTwoDensity_dyadic 0
  rw [groverAngle_pair_eq]
  simp only [Fin.val_zero, Nat.mul_zero, zero_add]
  rw [hp, hl]
  norm_num

/-- Level-2 Grover--Rudolph angle $\theta_{10} = 0$ for `powersOfTwoDensity`
(subinterval $[1 / 4, 1 / 2]$, corresponding to $b_2(1) = (1, 0)$). -/
theorem groverAngle_powersOfTwoDensity_one_zero :
    groverAngle powersOfTwoDensity ![1, 0] = 0 := by
  have hp := integral_powersOfTwoDensity_level2.2.1
  have hl : (∫ x in dyadicPoint 3 2..dyadicPoint 3 3, powersOfTwoDensity x) = 1 / 3 := by
    simpa using integral_powersOfTwoDensity_dyadic 2
  rw [groverAngle_pair_eq]
  simp only [Fin.val_one, Fin.val_zero, Nat.mul_zero, add_zero]
  rw [hp, hl]
  norm_num

/-- Level-2 Grover--Rudolph angle $\theta_{01} = 0$ for `powersOfTwoDensity`
(subinterval $[1 / 2, 3 / 4]$, corresponding to $b_2(2) = (0, 1)$). -/
theorem groverAngle_powersOfTwoDensity_zero_one :
    groverAngle powersOfTwoDensity ![0, 1] = 0 := by
  have hp := integral_powersOfTwoDensity_level2.2.2.1
  have hl : (∫ x in dyadicPoint 3 4..dyadicPoint 3 5, powersOfTwoDensity x) = 1 / 3 := by
    simpa using integral_powersOfTwoDensity_dyadic 4
  rw [groverAngle_pair_eq]
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_one, zero_add]
  rw [hp, hl]
  norm_num

/-- Level-2 Grover--Rudolph angle $\theta_{11} = \pi / 2$ for `powersOfTwoDensity`
(subinterval $[3 / 4, 1]$, corresponding to $b_2(3) = (1, 1)$). -/
theorem groverAngle_powersOfTwoDensity_one_one :
    groverAngle powersOfTwoDensity ![1, 1] = Real.pi / 2 := by
  have hp := integral_powersOfTwoDensity_level2.2.2.2
  rw [groverAngle_pair_eq]
  simp only [Fin.val_one, Nat.mul_one]
  change (let parent := ∫ x in dyadicPoint 2 3..dyadicPoint 2 4, powersOfTwoDensity x
    let left := ∫ x in dyadicPoint 3 6..dyadicPoint 3 7, powersOfTwoDensity x
    if parent = 0 then Real.pi / 2 else Real.arccos (Real.sqrt (left / parent))) = Real.pi / 2
  dsimp only
  rw [hp]
  simp

/-- Trigonometric product identity for `powersOfTwoDensity` across all $k \in \mathbb{Z}_8$. -/
theorem prod_trigAmp_groverAngle_powersOfTwoDensity_sq (k : Fin 8) :
    (∏ j : Fin 3,
      trigAmp (binaryEquiv 3 k j)
        (groverAngle powersOfTwoDensity (bitSuffix (binaryEquiv 3 k) j)) ^ 2) =
      if k ∈ ({1, 2, 4} : Finset (Fin 8)) then (1 / 3 : ℝ) else 0 := by
  have hrg := (rudolph_grover_proposition (n := 3) (by omega)
    intervalIntegrable_powersOfTwoDensity powersOfTwoDensity_nonneg_on_Icc
    integral_powersOfTwoDensity_unit).2.1 k
  rw [← hrg, integral_powersOfTwoDensity_dyadic]

/-! ### 3. Piecewise-linear tent density (`tentDensity`) -/

/-- Piecewise-linear tent probability density on $[0, 1]$:
$\varrho(x) = 4 x$ for $x \le 1 / 2$ and $\varrho(x) = 4 - 4 x$ for $x > 1 / 2$. -/
noncomputable def tentDensity (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 4 * x else 4 - 4 * x

lemma tentDensity_def (x : ℝ) :
    tentDensity x = if x ≤ 1 / 2 then 4 * x else 4 - 4 * x := by rfl

lemma tentDensity_of_le {x : ℝ} (hx : x ≤ 1 / 2) : tentDensity x = 4 * x := by
  rw [tentDensity_def]
  split_ifs
  rfl

lemma tentDensity_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : tentDensity x = 4 - 4 * x := by
  rw [tentDensity_def]
  split_ifs with hle
  · linarith
  · rfl

/-- Global continuity of `tentDensity` on $\mathbb{R}$. -/
theorem continuous_tentDensity : Continuous tentDensity :=
  (continuous_const.mul continuous_id).if_le
    (continuous_const.sub (continuous_const.mul continuous_id))
    continuous_id continuous_const fun x hx ↦ by norm_num [hx]

/-- Interval integrability of `tentDensity` over any interval $[a, b]$. -/
theorem intervalIntegrable_tentDensity_ab (a b : ℝ) :
    IntervalIntegrable tentDensity MeasureTheory.volume a b :=
  continuous_tentDensity.intervalIntegrable a b

/-- Interval integrability of `tentDensity` on $[0, 1]$. -/
theorem intervalIntegrable_tentDensity :
    IntervalIntegrable tentDensity MeasureTheory.volume 0 1 :=
  intervalIntegrable_tentDensity_ab 0 1

/-- Nonnegativity of `tentDensity` on $[0, 1]$. -/
theorem tentDensity_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ tentDensity x := by
  rintro x ⟨hx0, hx1⟩
  rw [tentDensity_def]
  split_ifs with hle <;> linarith

private lemma integral_tentDensity_of_le_half {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    (∫ x in a..b, tentDensity x) = 2 * (b ^ 2 - a ^ 2) := by
  have hcongr : Set.EqOn tentDensity (fun x : ℝ ↦ 4 * x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun x hx ↦ tentDensity_of_le (hx.2.trans hb)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
  ring

private lemma integral_tentDensity_of_half_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, tentDensity x) = 4 * (b - a) - 2 * (b ^ 2 - a ^ 2) := by
  have hcongr : Set.EqOn tentDensity (fun x : ℝ ↦ 4 - 4 * x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun x hx ↦ tentDensity_of_ge (ha.trans hx.1)
  have hi_const : IntervalIntegrable (fun _ : ℝ ↦ (4 : ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hi_lin : IntervalIntegrable (fun x : ℝ ↦ 4 * x) MeasureTheory.volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hi_const hi_lin,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul]
  ring

/-- Subinterval integral $\int_0^{1/2} \varrho(x)\,dx = 1 / 2$ for `tentDensity`. -/
theorem integral_tentDensity_zero_half :
    (∫ x in (0 : ℝ)..(1 / 2), tentDensity x) = 1 / 2 := by
  rw [integral_tentDensity_of_le_half (by norm_num) le_rfl]; norm_num

/-- Subinterval integral $\int_{1/2}^1 \varrho(x)\,dx = 1 / 2$ for `tentDensity`. -/
theorem integral_tentDensity_half_one :
    (∫ x in (1 / 2 : ℝ)..1, tentDensity x) = 1 / 2 := by
  rw [integral_tentDensity_of_half_le le_rfl (by norm_num)]; norm_num

/-- Subinterval integral $\int_0^{1/4} \varrho(x)\,dx = 1 / 8$ for `tentDensity`. -/
theorem integral_tentDensity_zero_quarter :
    (∫ x in (0 : ℝ)..(1 / 4), tentDensity x) = 1 / 8 := by
  rw [integral_tentDensity_of_le_half (by norm_num) (by norm_num)]; norm_num

/-- Subinterval integral $\int_{1/4}^{1/2} \varrho(x)\,dx = 3 / 8$ for `tentDensity`. -/
theorem integral_tentDensity_quarter_half :
    (∫ x in (1 / 4 : ℝ)..(1 / 2), tentDensity x) = 3 / 8 := by
  rw [integral_tentDensity_of_le_half (by norm_num) le_rfl]; norm_num

/-- Subinterval integral $\int_{1/2}^{3/4} \varrho(x)\,dx = 3 / 8$ for `tentDensity`. -/
theorem integral_tentDensity_half_threeQuarters :
    (∫ x in (1 / 2 : ℝ)..(3 / 4), tentDensity x) = 3 / 8 := by
  rw [integral_tentDensity_of_half_le le_rfl (by norm_num)]; norm_num

/-- Subinterval integral $\int_{3/4}^1 \varrho(x)\,dx = 1 / 8$ for `tentDensity`. -/
theorem integral_tentDensity_threeQuarters_one :
    (∫ x in (3 / 4 : ℝ)..1, tentDensity x) = 1 / 8 := by
  rw [integral_tentDensity_of_half_le (by norm_num) (by norm_num)]; norm_num

/-- Normalization $\int_0^1 \varrho(x)\,dx = 1$ for `tentDensity`. -/
theorem integral_tentDensity_unit :
    (∫ x in (0 : ℝ)..1, tentDensity x) = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_tentDensity_ab 0 (1 / 2))
      (intervalIntegrable_tentDensity_ab (1 / 2) 1),
    integral_tentDensity_zero_half, integral_tentDensity_half_one]
  norm_num

/-- Exact level-3 dyadic integrals $\int_{k/8}^{(k+1)/8} \varrho(x)\,dx$ for `tentDensity`,
yielding $(1/32, 3/32, 5/32, 7/32, 7/32, 5/32, 3/32, 1/32)$. -/
theorem integral_tentDensity_dyadic (k : Fin 8) :
    (∫ x in dyadicPoint 3 k.val..dyadicPoint 3 (k.val + 1), tentDensity x) =
      (![1 / 32, 3 / 32, 5 / 32, 7 / 32, 7 / 32, 5 / 32, 3 / 32, 1 / 32] : Fin 8 → ℝ) k := by
  fin_cases k <;> simp only [dyadicPoint_def]
  · rw [integral_tentDensity_of_le_half (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_of_le_half (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_of_le_half (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_of_le_half (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_of_half_le (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_of_half_le (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_of_half_le (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_of_half_le (by norm_num) (by norm_num)]; norm_num

private lemma integral_tentDensity_level1_2 :
    (∫ x in dyadicPoint 1 0..dyadicPoint 1 1, tentDensity x) = 1 / 2 ∧
    (∫ x in dyadicPoint 1 1..dyadicPoint 1 2, tentDensity x) = 1 / 2 ∧
    (∫ x in dyadicPoint 2 0..dyadicPoint 2 1, tentDensity x) = 1 / 8 ∧
    (∫ x in dyadicPoint 2 1..dyadicPoint 2 2, tentDensity x) = 3 / 8 ∧
    (∫ x in dyadicPoint 2 2..dyadicPoint 2 3, tentDensity x) = 3 / 8 ∧
    (∫ x in dyadicPoint 2 3..dyadicPoint 2 4, tentDensity x) = 1 / 8 := by
  have hd10 : dyadicPoint 1 0 = 0 := by norm_num [dyadicPoint_def]
  have hd11 : dyadicPoint 1 1 = 1 / 2 := by norm_num [dyadicPoint_def]
  have hd12 : dyadicPoint 1 2 = 1 := by norm_num [dyadicPoint_def]
  have hd20 : dyadicPoint 2 0 = 0 := by norm_num [dyadicPoint_def]
  have hd21 : dyadicPoint 2 1 = 1 / 4 := by norm_num [dyadicPoint_def]
  have hd22 : dyadicPoint 2 2 = 1 / 2 := by norm_num [dyadicPoint_def]
  have hd23 : dyadicPoint 2 3 = 3 / 4 := by norm_num [dyadicPoint_def]
  have hd24 : dyadicPoint 2 4 = 1 := by norm_num [dyadicPoint_def]
  exact ⟨by rw [hd10, hd11]; exact integral_tentDensity_zero_half,
    by rw [hd11, hd12]; exact integral_tentDensity_half_one,
    by rw [hd20, hd21]; exact integral_tentDensity_zero_quarter,
    by rw [hd21, hd22]; exact integral_tentDensity_quarter_half,
    by rw [hd22, hd23]; exact integral_tentDensity_half_threeQuarters,
    by rw [hd23, hd24]; exact integral_tentDensity_threeQuarters_one⟩

/-- Root Grover--Rudolph angle $\theta = \pi / 4$ for `tentDensity`. -/
theorem groverAngle_tentDensity_nil (w : Fin 0 → Fin 2) :
    groverAngle tentDensity w = Real.pi / 4 := by
  rw [groverAngle_nil_eq, integral_tentDensity_unit, integral_tentDensity_zero_half]
  have hne : (1 : ℝ) ≠ 0 := one_ne_zero
  have hdiv : (1 / 2 : ℝ) / 1 = 1 / 2 := by norm_num
  simp only [hne, ↓reduceIte, hdiv, arccos_sqrt_half]

/-- Level-1 Grover--Rudolph angle $\theta_0 = \pi / 3$ for `tentDensity`. -/
theorem groverAngle_tentDensity_zero :
    groverAngle tentDensity ![0] = Real.pi / 3 := by
  obtain ⟨hp, _, hl, _, _, _⟩ := integral_tentDensity_level1_2
  rw [groverAngle_singleton_eq]
  simp only [Fin.val_zero, Nat.mul_zero, zero_add]
  rw [hp, hl]
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hdiv : (1 / 8 : ℝ) / (1 / 2) = 1 / 4 := by norm_num
  simp only [hne, ↓reduceIte, hdiv, arccos_sqrt_quarter]

/-- Level-1 Grover--Rudolph angle $\theta_1 = \pi / 6$ for `tentDensity`. -/
theorem groverAngle_tentDensity_one :
    groverAngle tentDensity ![1] = Real.pi / 6 := by
  obtain ⟨_, hp, _, _, hl, _⟩ := integral_tentDensity_level1_2
  rw [groverAngle_singleton_eq]
  simp only [Fin.val_one]
  rw [hp, hl]
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hdiv : (3 / 8 : ℝ) / (1 / 2) = 3 / 4 := by norm_num
  simp only [hne, ↓reduceIte, hdiv, arccos_sqrt_three_quarters]

/-- Level-2 Grover--Rudolph angle $\theta_{00} = \pi / 3$ for `tentDensity`. -/
theorem groverAngle_tentDensity_zero_zero :
    groverAngle tentDensity ![0, 0] = Real.pi / 3 := by
  obtain ⟨_, _, hp, _, _, _⟩ := integral_tentDensity_level1_2
  have hl : (∫ x in dyadicPoint 3 0..dyadicPoint 3 1, tentDensity x) = 1 / 32 := by
    rw [dyadicPoint_zero]
    simpa using integral_tentDensity_dyadic 0
  rw [groverAngle_pair_eq]
  simp only [Fin.val_zero, Nat.mul_zero, zero_add]
  rw [hp, hl]
  have hne : (1 / 8 : ℝ) ≠ 0 := by norm_num
  have hdiv : (1 / 32 : ℝ) / (1 / 8) = 1 / 4 := by norm_num
  simp only [hne, ↓reduceIte, hdiv, arccos_sqrt_quarter]

/-- Level-2 Grover--Rudolph angle $\theta_{11} = \pi / 6$ for `tentDensity`. -/
theorem groverAngle_tentDensity_one_one :
    groverAngle tentDensity ![1, 1] = Real.pi / 6 := by
  obtain ⟨_, _, _, _, _, hp⟩ := integral_tentDensity_level1_2
  have hl : (∫ x in dyadicPoint 3 6..dyadicPoint 3 7, tentDensity x) = 3 / 32 := by
    simpa using integral_tentDensity_dyadic 6
  rw [groverAngle_pair_eq]
  simp only [Fin.val_one, Nat.mul_one]
  change (let parent := ∫ x in dyadicPoint 2 3..dyadicPoint 2 4, tentDensity x
    let left := ∫ x in dyadicPoint 3 6..dyadicPoint 3 7, tentDensity x
    if parent = 0 then Real.pi / 2 else Real.arccos (Real.sqrt (left / parent))) = Real.pi / 6
  dsimp only
  rw [hp, hl]
  have hne : (1 / 8 : ℝ) ≠ 0 := by norm_num
  have hdiv : (3 / 32 : ℝ) / (1 / 8) = 3 / 4 := by norm_num
  simp only [hne, ↓reduceIte, hdiv, arccos_sqrt_three_quarters]

/-- Level-2 Grover--Rudolph angle $\theta_{01} = \arccos(\sqrt{21} / 6)$ for `tentDensity`
(subinterval $[1 / 2, 3 / 4]$, corresponding to $b_2(2) = (0, 1)$). -/
theorem groverAngle_tentDensity_zero_one :
    groverAngle tentDensity ![0, 1] = Real.arccos (Real.sqrt 21 / 6) := by
  obtain ⟨_, _, _, _, hp, _⟩ := integral_tentDensity_level1_2
  have hl : (∫ x in dyadicPoint 3 4..dyadicPoint 3 5, tentDensity x) = 7 / 32 := by
    simpa using integral_tentDensity_dyadic 4
  rw [groverAngle_pair_eq]
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_one, zero_add]
  rw [hp, hl]
  have hne : (3 / 8 : ℝ) ≠ 0 := by norm_num
  have hrat : (7 / 32 : ℝ) / (3 / 8) = 21 / 36 := by norm_num
  simp only [hne, ↓reduceIte, hrat]
  congr 1
  rw [Real.sqrt_div (by norm_num), sqrt_thirty_six_eq_six]

/-- Level-2 Grover--Rudolph angle $\theta_{10} = \arccos(\sqrt{15} / 6)$ for `tentDensity`
(subinterval $[1 / 4, 1 / 2]$, corresponding to $b_2(1) = (1, 0)$). -/
theorem groverAngle_tentDensity_one_zero :
    groverAngle tentDensity ![1, 0] = Real.arccos (Real.sqrt 15 / 6) := by
  obtain ⟨_, _, _, hp, _, _⟩ := integral_tentDensity_level1_2
  have hl : (∫ x in dyadicPoint 3 2..dyadicPoint 3 3, tentDensity x) = 5 / 32 := by
    simpa using integral_tentDensity_dyadic 2
  rw [groverAngle_pair_eq]
  simp only [Fin.val_one, Fin.val_zero, Nat.mul_zero, add_zero]
  rw [hp, hl]
  have hne : (3 / 8 : ℝ) ≠ 0 := by norm_num
  have hrat : (5 / 32 : ℝ) / (3 / 8) = 15 / 36 := by norm_num
  simp only [hne, ↓reduceIte, hrat]
  congr 1
  rw [Real.sqrt_div (by norm_num), sqrt_thirty_six_eq_six]

/-- Every 3-qubit Grover--Rudolph angle for `tentDensity` lies strictly inside $(0, \pi / 2)$. -/
theorem groverAngle_tentDensity_mem_Ioo {m : ℕ} (w : Fin m → Fin 2) (hm : m < 3) :
    groverAngle tentDensity w ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  match m, hm with
  | 0, _ =>
    rw [groverAngle_tentDensity_nil w]
    exact ⟨by linarith, by linarith⟩
  | 1, _ =>
    have hw : w = ![w 0] := by ext i; fin_cases i; rfl
    rw [hw]
    generalize w 0 = b₀
    fin_cases b₀ <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [groverAngle_tentDensity_zero]; exact ⟨by linarith, by linarith⟩
    · rw [groverAngle_tentDensity_one]; exact ⟨by linarith, by linarith⟩
  | 2, _ =>
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw]
    generalize w 0 = b₀, w 1 = b₁
    fin_cases b₀ <;> fin_cases b₁ <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [groverAngle_tentDensity_zero_zero]; exact ⟨by linarith, by linarith⟩
    · rw [groverAngle_tentDensity_zero_one]
      rw [Set.mem_Ioo, Real.arccos_pos, Real.arccos_lt_pi_div_two]
      refine ⟨?_, by positivity⟩
      have hlt : Real.sqrt 21 < 6 := by
        calc Real.sqrt 21 < Real.sqrt 36 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 6 := sqrt_thirty_six_eq_six
      linarith
    · rw [groverAngle_tentDensity_one_zero]
      rw [Set.mem_Ioo, Real.arccos_pos, Real.arccos_lt_pi_div_two]
      refine ⟨?_, by positivity⟩
      have hlt : Real.sqrt 15 < 6 := by
        calc Real.sqrt 15 < Real.sqrt 36 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 6 := sqrt_thirty_six_eq_six
      linarith
    · rw [groverAngle_tentDensity_one_one]; exact ⟨by linarith, by linarith⟩

/-- Every 3-qubit Grover--Rudolph angle for `tentDensity` lies in $(0, \pi / 2]$. -/
theorem groverAngle_tentDensity_mem_Ioc {m : ℕ} (w : Fin m → Fin 2) (hm : m < 3) :
    groverAngle tentDensity w ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) :=
  Set.Ioo_subset_Ioc_self (groverAngle_tentDensity_mem_Ioo w hm)

/-- Trigonometric product identity for `tentDensity` across all $k \in \mathbb{Z}_8$. -/
theorem prod_trigAmp_groverAngle_tentDensity_sq (k : Fin 8) :
    (∏ j : Fin 3,
      trigAmp (binaryEquiv 3 k j)
        (groverAngle tentDensity (bitSuffix (binaryEquiv 3 k) j)) ^ 2) =
      (![1 / 32, 3 / 32, 5 / 32, 7 / 32, 7 / 32, 5 / 32, 3 / 32, 1 / 32] : Fin 8 → ℝ) k := by
  have hrg := (rudolph_grover_proposition (n := 3) (by omega)
    intervalIntegrable_tentDensity tentDensity_nonneg integral_tentDensity_unit).2.1 k
  rw [← hrg, integral_tentDensity_dyadic]

end Papers.arxiv_2503_13388

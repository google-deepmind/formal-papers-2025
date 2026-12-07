module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus-Pablo Toledo-Zucco, Frédéric
   Gouaisbaut, Gaetan Chapput, "Reduced-order Smith predictor for state feedback control with
   guaranteed stability", arXiv:2512.02579 (v1), https://arxiv.org/abs/2512.02579. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_02579.ProblemAndDiscretization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# General-Order Piecewise-Linear Galerkin Identities and Energy Balance

This module proves that the piecewise-linear hat basis `pwLinearBasis D N` and its piecewise
spatial derivative `pwLinearBasisDeriv D N` satisfy the continuity, interval integrability, and
off-nodes differentiability hypotheses of the Section III.A Galerkin integration-by-parts theory,
and verifies `galerkinEd = matrixEd`, `galerkinAd = matrixAd`, and the Remark 1 scattering energy
balance for every $D > 0$ and every discretization order $N \ge 2$.

## Main declarations

* `integral_leftHat_sq`, `integral_rightHat_sq`, `integral_adjacentHat_mul`: Elementary segment
  integrals on $[0, h]$.
* `pwLinearBasis_continuousOn`, `pwLinearBasisDeriv_intervalIntegrable`,
  `pwLinearBasis_hasDerivAt_off_nodes`: Regularity of the hat basis on $[0, D]$ for all $N \ge 2$.
* `galerkinEd_pwLinearBasis`, `galerkinAd_pwLinearBasis`: Exact equivalence between general
  Galerkin integrals and closed-form tridiagonal matrices `matrixEd D N` and `matrixAd N` for
  all $D > 0$ and $N \ge 2$ (with $N = 2$ corollaries `galerkinEd_pwLinearBasis_two` and
  `galerkinAd_pwLinearBasis_two`).
* `hasDerivAt_approxTransportEnergy_pwLinearBasis`: Structure-preserving Remark 1 energy balance
  specialized to `pwLinearBasis D N` for every $D > 0$ and $N \ge 2$.

## Source correspondence

* Section III.A (Remark 1, equations (7)–(13)) and Section III.B (equations (14)–(16)).
-/

public section

namespace Papers.arxiv_2512_02579

open Matrix Topology intervalIntegral

private theorem meshStep_eq (D : ℝ) (N : ℕ) : meshStep D N = D / ((N : ℝ) - 1) := rfl

private theorem pwLinearBasis_eq (D : ℝ) (N : ℕ) (j : Fin N) (ζ : ℝ) :
    pwLinearBasis D N j ζ =
      let h := meshStep D N
      if j.val = 0 then
        if ζ ∈ Set.Icc 0 h then -(1 / h) * (ζ - h) else 0
      else if j.val + 1 = N then
        if ζ ∈ Set.Icc (((N : ℝ) - 2) * h) (((N : ℝ) - 1) * h) then
          (1 / h) * (ζ - ((N : ℝ) - 2) * h)
        else 0
      else
        if ζ ∈ Set.Icc (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) then
          (1 / h) * (ζ - ((j.val : ℝ) - 1) * h)
        else if ζ ∈ Set.Ioc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) then
          -(1 / h) * (ζ - ((j.val : ℝ) + 1) * h)
        else 0 := rfl

private theorem pwLinearBasisDeriv_eq (D : ℝ) (N : ℕ) (j : Fin N) (ζ : ℝ) :
    pwLinearBasisDeriv D N j ζ =
      let h := meshStep D N
      if j.val = 0 then
        if ζ ∈ Set.Ioo 0 h then -(1 / h) else 0
      else if j.val + 1 = N then
        if ζ ∈ Set.Ioo (((N : ℝ) - 2) * h) (((N : ℝ) - 1) * h) then 1 / h else 0
      else
        if ζ ∈ Set.Ioo (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) then 1 / h
        else if ζ ∈ Set.Ioo ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) then -(1 / h)
        else 0 := rfl

private theorem galerkinEd_eq {N : ℕ} (D : ℝ) (φ : ℝ → Fin N → ℝ) :
    galerkinEd D φ = Matrix.of fun i j ↦ ∫ ζ in (0 : ℝ)..D, φ ζ i * φ ζ j := rfl

private theorem matrixEd_eq (D : ℝ) (N : ℕ) :
    matrixEd D N = Matrix.of fun i j ↦
      (meshStep D N / 6) *
        if i.val = j.val then
          if i.val = 0 ∨ i.val + 1 = N then 2 else 4
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
        else 0 := rfl

private theorem galerkinAd_eq {N : ℕ} (D : ℝ) (φ φ' : ℝ → Fin N → ℝ) :
    galerkinAd D φ φ' =
      Matrix.of fun i j ↦ -(∫ ζ in (0 : ℝ)..D, φ' ζ i * φ ζ j) - φ 0 i * φ 0 j := rfl

private theorem matrixAd_eq (N : ℕ) :
    matrixAd N = Matrix.of fun i j ↦
      (1 / 2 : ℝ) *
        if (i.val = 0 ∧ j.val = 0) ∨ (i.val + 1 = N ∧ j.val + 1 = N) ∨ i.val = j.val + 1 then
          -1
        else if j.val = i.val + 1 then 1
        else 0 := rfl

/-- Elementary integral of the squared left-falling linear hat segment on $[0, h]$:
$$\int_0^h \left(-\frac{1}{h}(\zeta - h)\right)^2 d\zeta = \frac{2 h}{6}.$$ -/
theorem integral_leftHat_sq {h : ℝ} (hh : h ≠ 0) :
    (∫ ζ in (0 : ℝ)..h, (-(1 / h) * (ζ - h)) ^ 2) = (h / 6) * 2 := by
  let F : ℝ → ℝ := fun ζ ↦ (1 / (3 * h ^ 2)) * (ζ - h) ^ 3
  have hDeriv : ∀ ζ ∈ Set.uIcc 0 h, HasDerivAt F ((-(1 / h) * (ζ - h)) ^ 2) ζ := by
    intro ζ _
    have h1 : HasDerivAt (fun y : ℝ ↦ y - h) 1 ζ := (hasDerivAt_id ζ).sub_const h
    have h2 : HasDerivAt (fun y : ℝ ↦ (y - h) ^ 3) (3 * (ζ - h) ^ 2 * 1) ζ := by
      simpa using h1.fun_pow 3
    have h3 := h2.const_mul (1 / (3 * h ^ 2))
    convert h3 using 1
    field_simp
  have hInt : IntervalIntegrable (fun ζ ↦ (-(1 / h) * (ζ - h)) ^ 2) MeasureTheory.volume 0 h :=
    Continuous.intervalIntegrable (by continuity) 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  dsimp [F]
  field_simp
  ring

/-- Elementary integral of the squared right-rising linear hat segment on $[0, h]$:
$$\int_0^h \left(\frac{1}{h}\zeta\right)^2 d\zeta = \frac{2 h}{6}.$$ -/
theorem integral_rightHat_sq {h : ℝ} (hh : h ≠ 0) :
    (∫ ζ in (0 : ℝ)..h, ((1 / h) * ζ) ^ 2) = (h / 6) * 2 := by
  let F : ℝ → ℝ := fun ζ ↦ (1 / (3 * h ^ 2)) * ζ ^ 3
  have hDeriv : ∀ ζ ∈ Set.uIcc 0 h, HasDerivAt F (((1 / h) * ζ) ^ 2) ζ := by
    intro ζ _
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * ζ ^ 2 * 1) ζ := by
      simpa using (hasDerivAt_id ζ).fun_pow 3
    have h3 := h2.const_mul (1 / (3 * h ^ 2))
    convert h3 using 1
    field_simp
  have hInt : IntervalIntegrable (fun ζ ↦ ((1 / h) * ζ) ^ 2) MeasureTheory.volume 0 h :=
    Continuous.intervalIntegrable (by continuity) 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  dsimp [F]
  field_simp
  ring

/-- Elementary integral of the product of adjacent hat segments on $[0, h]$:
$$\int_0^h \left(-\frac{1}{h}(\zeta - h)\right)\left(\frac{1}{h}\zeta\right) d\zeta
  = \frac{h}{6}.$$ -/
theorem integral_adjacentHat_mul {h : ℝ} (hh : h ≠ 0) :
    (∫ ζ in (0 : ℝ)..h, (-(1 / h) * (ζ - h)) * ((1 / h) * ζ)) = (h / 6) * 1 := by
  let F : ℝ → ℝ := fun ζ ↦ (1 / h ^ 2) * (h * (ζ ^ 2 / 2) - ζ ^ 3 / 3)
  have hDeriv : ∀ ζ ∈ Set.uIcc 0 h,
      HasDerivAt F ((-(1 / h) * (ζ - h)) * ((1 / h) * ζ)) ζ := by
    intro ζ _
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * ζ ^ 1 * 1) ζ := by
      simpa using (hasDerivAt_id ζ).fun_pow 2
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * ζ ^ 2 * 1) ζ := by
      simpa using (hasDerivAt_id ζ).fun_pow 3
    have h4 := (((h2.div_const 2).const_mul h).sub (h3.div_const 3)).const_mul (1 / h ^ 2)
    convert h4 using 1
    field_simp
    ring
  have hInt : IntervalIntegrable
      (fun ζ ↦ (-(1 / h) * (ζ - h)) * ((1 / h) * ζ)) MeasureTheory.volume 0 h :=
    Continuous.intervalIntegrable (by continuity) 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  dsimp [F]
  field_simp
  ring

private theorem integral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hNe : ∀ᵐ x ∂MeasureTheory.volume, x ≠ b :=
    MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hNe] with x hxb hxIoc
  rw [Set.uIoc_of_le hab] at hxIoc
  exact h x ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hxb⟩

private theorem meshStep_mul_sub_one {D : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    ((N : ℝ) - 1) * meshStep D N = D := by
  rw [meshStep_eq]
  have hNe : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  exact mul_div_cancel₀ D hNe

private theorem pwLinearBasis_eq_on_Ioo {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N)
    {k : ℕ} (hk : k + 1 < N) (j : Fin N) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ioo ((k : ℝ) * meshStep D N) (((k : ℝ) + 1) * meshStep D N)) :
    pwLinearBasis D N j ζ =
      (if j.val = k then -(1 / meshStep D N) * (ζ - ((k : ℝ) + 1) * meshStep D N)
       else if j.val = k + 1 then (1 / meshStep D N) * (ζ - (k : ℝ) * meshStep D N)
       else 0) ∧
    pwLinearBasisDeriv D N j ζ =
      (if j.val = k then -(1 / meshStep D N)
       else if j.val = k + 1 then 1 / meshStep D N
       else 0) := by
  have hh : 0 < meshStep D N := meshStep_pos hD hN
  generalize h_eq : meshStep D N = h at hh hζ ⊢
  rw [pwLinearBasis_eq, pwLinearBasisDeriv_eq]
  dsimp only
  rw [h_eq]
  rcases hζ with ⟨hlo, hhi⟩
  by_cases hj0 : j.val = 0
  · simp only [hj0, ite_true]
    by_cases hk0 : k = 0
    · subst hk0
      have hIcc : ζ ∈ Set.Icc 0 h := ⟨le_of_lt (by simpa using hlo), le_of_lt (by simpa using hhi)⟩
      have hIoo : ζ ∈ Set.Ioo 0 h := ⟨by simpa using hlo, by simpa using hhi⟩
      simp [hIcc, hIoo]
    · have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hOut1 : ζ ∉ Set.Icc 0 h := fun hm ↦ by nlinarith [hm.2]
      have hOut2 : ζ ∉ Set.Ioo 0 h := fun hm ↦ hOut1 ⟨le_of_lt hm.1, le_of_lt hm.2⟩
      have hk_ne : (0 : ℕ) ≠ k := fun heq ↦ hk0 heq.symm
      simp [hOut1, hOut2, hk_ne]
  · by_cases hjN : j.val + 1 = N
    · simp only [hj0, hjN, ite_true, ite_false]
      by_cases hkN : k + 2 = N
      · have hjk : j.val ≠ k := by omega
        have hjk1 : j.val = k + 1 := by omega
        have hkR : (k : ℝ) = (N : ℝ) - 2 := by
          have : (k : ℝ) + 2 = (N : ℝ) := by exact_mod_cast hkN
          linarith
        have hlo' : ((N : ℝ) - 2) * h < ζ := by rw [← hkR]; exact hlo
        have hhi' : ζ < ((N : ℝ) - 1) * h := by
          have : ((N : ℝ) - 1) * h = ((k : ℝ) + 1) * h := by rw [hkR]; ring
          rw [this]; exact hhi
        have hIcc : ζ ∈ Set.Icc (((N : ℝ) - 2) * h) (((N : ℝ) - 1) * h) :=
          ⟨le_of_lt hlo', le_of_lt hhi'⟩
        have hIoo : ζ ∈ Set.Ioo (((N : ℝ) - 2) * h) (((N : ℝ) - 1) * h) := ⟨hlo', hhi'⟩
        simp [hIcc, hIoo, hjk1, hkR]
      · have hjk : j.val ≠ k := by omega
        have hjk1 : j.val ≠ k + 1 := by omega
        have hkLe : (k : ℝ) + 1 ≤ (N : ℝ) - 2 := by
          have : (k : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 3 ≤ N)
          linarith
        have hOut1 : ζ ∉ Set.Icc (((N : ℝ) - 2) * h) (((N : ℝ) - 1) * h) :=
          fun hm ↦ by nlinarith [hm.1]
        have hOut2 : ζ ∉ Set.Ioo (((N : ℝ) - 2) * h) (((N : ℝ) - 1) * h) :=
          fun hm ↦ hOut1 ⟨le_of_lt hm.1, le_of_lt hm.2⟩
        simp [hOut1, hOut2, hjk, hjk1]
    · simp only [hj0, hjN, ite_false]
      by_cases hjk : j.val = k
      · have hjk1 : j.val ≠ k + 1 := by omega
        have hjR : (j.val : ℝ) = (k : ℝ) := by exact_mod_cast hjk
        have hlo' : (j.val : ℝ) * h < ζ := by rw [hjR]; exact hlo
        have hhi' : ζ < ((j.val : ℝ) + 1) * h := by rw [hjR]; exact hhi
        have hOut1 : ζ ∉ Set.Icc (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) :=
          fun hm ↦ by linarith [hm.2, hlo']
        have hOut1' : ζ ∉ Set.Ioo (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) :=
          fun hm ↦ hOut1 ⟨le_of_lt hm.1, le_of_lt hm.2⟩
        have hIoc : ζ ∈ Set.Ioc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) :=
          ⟨hlo', le_of_lt hhi'⟩
        have hIoo : ζ ∈ Set.Ioo ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) := ⟨hlo', hhi'⟩
        simp only [hOut1, hOut1', hIoc, hIoo, ite_true, ite_false]
        exact ⟨by rw [← hjR]; simp [hjk], by simp [hjk]⟩
      · by_cases hjk1 : j.val = k + 1
        · have hjR : (j.val : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hjk1
          have hlo' : ((j.val : ℝ) - 1) * h < ζ := by
            have : ((j.val : ℝ) - 1) * h = (k : ℝ) * h := by rw [hjR]; ring
            rw [this]; exact hlo
          have hhi' : ζ < (j.val : ℝ) * h := by rw [hjR]; exact hhi
          have hIcc : ζ ∈ Set.Icc (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) :=
            ⟨le_of_lt hlo', le_of_lt hhi'⟩
          have hIoo : ζ ∈ Set.Ioo (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) := ⟨hlo', hhi'⟩
          simp only [hIcc, hIoo, ite_true]
          simp [hjk1]
        · rcases (by omega : j.val + 1 ≤ k ∨ k + 2 ≤ j.val) with hLe | hGe
          · have hj1 : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hLe
            have h1 : ζ ∉ Set.Icc (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) :=
              fun hm ↦ by nlinarith [hm.2]
            have h1' : ζ ∉ Set.Ioo (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) :=
              fun hm ↦ h1 ⟨le_of_lt hm.1, le_of_lt hm.2⟩
            have h2 : ζ ∉ Set.Ioc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) :=
              fun hm ↦ by nlinarith [hm.2]
            have h2' : ζ ∉ Set.Ioo ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) :=
              fun hm ↦ h2 ⟨hm.1, le_of_lt hm.2⟩
            simp [h1, h1', h2, h2', hjk, hjk1]
          · have hj1 : (k : ℝ) + 1 ≤ (j.val : ℝ) - 1 := by
              have : (k : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast hGe
              linarith
            have h1 : ζ ∉ Set.Icc (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) :=
              fun hm ↦ by nlinarith [hm.1]
            have h1' : ζ ∉ Set.Ioo (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) :=
              fun hm ↦ h1 ⟨le_of_lt hm.1, le_of_lt hm.2⟩
            have h2 : ζ ∉ Set.Ioc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) :=
              fun hm ↦ by nlinarith [hm.1]
            have h2' : ζ ∉ Set.Ioo ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) :=
              fun hm ↦ h2 ⟨hm.1, le_of_lt hm.2⟩
            simp [h1, h1', h2, h2', hjk, hjk1]

/-- For $D > 0$ and $N \ge 2$, every piecewise-linear hat basis function `pwLinearBasis D N j`
is continuous on $[0, D]$. -/
theorem pwLinearBasis_continuousOn {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) (j : Fin N) :
    ContinuousOn (fun ζ ↦ pwLinearBasis D N j ζ) (Set.uIcc 0 D) := by
  rw [Set.uIcc_of_le (le_of_lt hD)]
  have hh : 0 < meshStep D N := meshStep_pos hD hN
  have hDh : ((N : ℝ) - 1) * meshStep D N = D := meshStep_mul_sub_one hN
  generalize h_eq : meshStep D N = h at hh hDh
  by_cases hj0 : j.val = 0
  · refine ContinuousOn.congr (f := fun ζ ↦ max 0 (-(1 / h) * (ζ - h)))
        (continuous_const.max (by continuity)).continuousOn fun ζ hζ ↦ ?_
    rw [pwLinearBasis_eq]
    dsimp only
    rw [h_eq]
    simp only [hj0, ite_true]
    split_ifs with hIn
    · exact (max_eq_right (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (div_nonneg zero_le_one hh.le)) (sub_nonpos.mpr hIn.2))).symm
    · have hGt : h < ζ := lt_of_not_ge fun hle ↦ hIn ⟨hζ.1, hle⟩
      exact (max_eq_left (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg zero_le_one hh.le)) (sub_nonneg.mpr hGt.le))).symm
  · by_cases hjN : j.val + 1 = N
    · refine ContinuousOn.congr (f := fun ζ ↦ max 0 ((1 / h) * (ζ - ((N : ℝ) - 2) * h)))
          (continuous_const.max (by continuity)).continuousOn fun ζ hζ ↦ ?_
      rw [pwLinearBasis_eq]
      dsimp only
      rw [h_eq]
      simp only [hj0, hjN, ite_true, ite_false]
      split_ifs with hIn
      · exact (max_eq_right (mul_nonneg (div_nonneg zero_le_one hh.le)
          (sub_nonneg.mpr hIn.1))).symm
      · have hLt : ζ < ((N : ℝ) - 2) * h := lt_of_not_ge fun hge ↦ hIn ⟨hge, by linarith [hζ.2]⟩
        exact (max_eq_left (mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg zero_le_one hh.le) (sub_nonpos.mpr hLt.le))).symm
    · refine ContinuousOn.congr
          (f := fun ζ ↦ max 0 (1 - |ζ - (j.val : ℝ) * h| / h))
          (continuous_const.max (by continuity)).continuousOn fun ζ _ ↦ ?_
      rw [pwLinearBasis_eq]
      dsimp only
      rw [h_eq]
      simp only [hj0, hjN, ite_false]
      split_ifs with h1 h2
      · have hAbs : |ζ - (j.val : ℝ) * h| = (j.val : ℝ) * h - ζ := by
          rw [abs_of_nonpos (sub_nonpos.mpr h1.2), neg_sub]
        have hEq : 1 - |ζ - (j.val : ℝ) * h| / h = (1 / h) * (ζ - ((j.val : ℝ) - 1) * h) := by
          rw [hAbs]; field_simp; ring
        rw [hEq, max_eq_right (mul_nonneg (div_nonneg zero_le_one hh.le) (sub_nonneg.mpr h1.1))]
      · have hAbs : |ζ - (j.val : ℝ) * h| = ζ - (j.val : ℝ) * h :=
          abs_of_pos (sub_pos.mpr h2.1)
        have hEq : 1 - |ζ - (j.val : ℝ) * h| / h = -(1 / h) * (ζ - ((j.val : ℝ) + 1) * h) := by
          rw [hAbs]; field_simp; ring
        rw [hEq, max_eq_right (mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.mpr (div_nonneg zero_le_one hh.le)) (sub_nonpos.mpr h2.2))]
      · have hOut : h ≤ |ζ - (j.val : ℝ) * h| := by
          rcases le_or_gt ζ ((j.val : ℝ) * h) with hle | hgt
          · have hlt : ζ < ((j.val : ℝ) - 1) * h := lt_of_not_ge fun hge ↦ h1 ⟨hge, hle⟩
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith
          · have hlt : ((j.val : ℝ) + 1) * h < ζ := lt_of_not_ge fun hle ↦ h2 ⟨hgt, hle⟩
            rw [abs_of_pos (sub_pos.mpr hgt)]
            linarith
        have hLe : 1 - |ζ - (j.val : ℝ) * h| / h ≤ 0 := by
          have : 1 ≤ |ζ - (j.val : ℝ) * h| / h := (one_le_div hh).mpr hOut
          linarith
        exact (max_eq_left hLe).symm

/-- For $D > 0$ and $N \ge 2$, `pwLinearBasisDeriv D N j` is interval integrable on $[0, D]$. -/
theorem pwLinearBasisDeriv_intervalIntegrable {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N)
    (j : Fin N) :
    IntervalIntegrable (fun ζ ↦ pwLinearBasisDeriv D N j ζ) MeasureTheory.volume 0 D := by
  let h := meshStep D N
  have hStep : ∀ k < N - 1,
      IntervalIntegrable (fun ζ ↦ pwLinearBasisDeriv D N j ζ)
        MeasureTheory.volume ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
    intro k hk
    let c : ℝ := if j.val = k then -(1 / h) else if j.val = k + 1 then 1 / h else 0
    refine (intervalIntegrable_const (c := c) (a := (k : ℝ) * h)
      (b := ((k : ℝ) + 1) * h)).congr_ae ?_
    have hNe : ∀ᵐ ζ ∂MeasureTheory.volume, ζ ≠ ((k : ℝ) + 1) * h :=
      MeasureTheory.ae_iff.mpr (by simp)
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hNe] with ζ hζb hζIoc
    have hkle : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h := by
      have hh := (meshStep_pos hD hN).le
      linarith
    rw [Set.uIoc_of_le hkle] at hζIoc
    exact (pwLinearBasis_eq_on_Ioo hD hN (by omega : k + 1 < N) j
      ⟨hζIoc.1, lt_of_le_of_ne hζIoc.2 hζb⟩).2.symm
  have hSum := IntervalIntegrable.trans_iterate
    (f := fun ζ ↦ pwLinearBasisDeriv D N j ζ) (a := fun k : ℕ ↦ (k : ℝ) * h)
    (n := N - 1) (fun k hk ↦ by simpa [Nat.cast_add, Nat.cast_one] using hStep k hk)
  have hEnd : ((N - 1 : ℕ) : ℝ) * h = D := by
    have hSub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hSub]
    exact meshStep_mul_sub_one hN
  simpa [hEnd] using hSum

/-- Outside the finite set of mesh nodes $\{k h : k \in \{0, \dots, N - 1\}\}$, every hat basis
function `pwLinearBasis D N j` is differentiable on $(0, D)$ with derivative
`pwLinearBasisDeriv D N j`. -/
theorem pwLinearBasis_hasDerivAt_off_nodes {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) :
    ∃ S : Finset ℝ,
      ∀ ζ ∈ Set.Ioo (min 0 D) (max 0 D), ζ ∉ S → ∀ j : Fin N,
        HasDerivAt (fun y ↦ pwLinearBasis D N j y) (pwLinearBasisDeriv D N j ζ) ζ := by
  let h := meshStep D N
  have hh : 0 < h := meshStep_pos hD hN
  refine ⟨Finset.univ.image (fun k : Fin N ↦ (k : ℝ) * h), fun ζ hζ hζS j ↦ ?_⟩
  rw [min_eq_left hD.le, max_eq_right hD.le] at hζ
  have hDh : ((N : ℝ) - 1) * h = D := meshStep_mul_sub_one hN
  have hKEx : ∃ k : ℕ, k + 1 < N ∧ ζ ∈ Set.Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
    have hPos : 0 < ζ / h := div_pos hζ.1 hh
    have hLt : ζ / h < (N : ℝ) - 1 := (div_lt_iff₀ hh).mpr (by linarith [hζ.2])
    let k : ℕ := Nat.floor (ζ / h)
    have hkLe : (k : ℝ) ≤ ζ / h := Nat.floor_le hPos.le
    have hkLt1 : ζ / h < (k : ℝ) + 1 := Nat.lt_floor_add_one (ζ / h)
    have hkLtN : k + 1 < N := by
      have : (k : ℝ) < (N : ℝ) - 1 := lt_of_le_of_lt hkLe hLt
      have : k < N - 1 := by
        rw [← @Nat.cast_lt ℝ, Nat.cast_sub (by omega), Nat.cast_one]
        exact this
      omega
    have hNotEq : (k : ℝ) * h ≠ ζ := by
      intro heq
      apply hζS
      exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, heq⟩
    refine ⟨k, hkLtN, ?_, (div_lt_iff₀ hh).mp hkLt1⟩
    exact lt_of_le_of_ne ((le_div_iff₀ hh).mp hkLe) hNotEq
  obtain ⟨k, hk, hζk⟩ := hKEx
  have hEq : pwLinearBasis D N j =ᶠ[𝓝 ζ]
      fun y ↦ if j.val = k then -(1 / h) * (y - ((k : ℝ) + 1) * h)
              else if j.val = k + 1 then (1 / h) * (y - (k : ℝ) * h)
              else 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hζk] with y hy
    exact (pwLinearBasis_eq_on_Ioo hD hN hk j hy).1
  rw [(pwLinearBasis_eq_on_Ioo hD hN hk j hζk).2]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  split_ifs
  · have hd := ((hasDerivAt_id ζ).sub_const (((k : ℝ) + 1) * h)).const_mul (-(1 / h))
    simpa using hd
  · have hd := ((hasDerivAt_id ζ).sub_const ((k : ℝ) * h)).const_mul (1 / h)
    simpa using hd
  · exact hasDerivAt_const ζ 0

/-- For all $D > 0$ and all discretization orders $N \ge 2$, the general Galerkin mass matrix
`galerkinEd` of the piecewise-linear hat basis `pwLinearBasis D N` equals the closed-form
tridiagonal matrix `matrixEd D N`. -/
theorem galerkinEd_pwLinearBasis {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) :
    galerkinEd D (fun ζ i ↦ pwLinearBasis D N i ζ) = matrixEd D N := by
  have hh : 0 < meshStep D N := meshStep_pos hD hN
  have hh_ne : meshStep D N ≠ 0 := ne_of_gt hh
  have hCont := pwLinearBasis_continuousOn hD hN
  have hEnd : ((N - 1 : ℕ) : ℝ) * meshStep D N = D := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact meshStep_mul_sub_one hN
  let h := meshStep D N
  ext i j
  rw [galerkinEd_eq, matrixEd_eq]
  simp only [of_apply]
  have hSplit :
      (∫ ζ in (0 : ℝ)..D, pwLinearBasis D N i ζ * pwLinearBasis D N j ζ) =
        ∑ k ∈ Finset.range (N - 1),
          ∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            pwLinearBasis D N i ζ * pwLinearBasis D N j ζ := by
    have hInt : ∀ k < N - 1,
        IntervalIntegrable (fun ζ ↦ pwLinearBasis D N i ζ * pwLinearBasis D N j ζ)
          MeasureTheory.volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := by
      intro k hk
      simp only [Nat.cast_add, Nat.cast_one]
      refine (((hCont i).mul (hCont j)).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith [hh]), Set.uIcc_of_le hD.le]
      refine Set.Icc_subset_Icc (by nlinarith) ?_
      have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) - 1 := by
        have hlt : k + 1 ≤ N - 1 := hk
        rw [← @Nat.cast_le ℝ, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hlt
        exact hlt
      have := meshStep_mul_sub_one hN (D := D)
      nlinarith
    have hSum := (intervalIntegral.sum_integral_adjacent_intervals hInt).symm
    simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] at hSum
    rwa [hEnd] at hSum
  have hSub : ∀ k ∈ Finset.range (N - 1),
      (∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
        pwLinearBasis D N i ζ * pwLinearBasis D N j ζ) =
        (h / 6) *
          if i.val = k ∧ j.val = k then 2
          else if i.val = k + 1 ∧ j.val = k + 1 then 2
          else if (i.val = k ∧ j.val = k + 1) ∨ (i.val = k + 1 ∧ j.val = k) then 1
          else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkN : k + 1 < N := by omega
    have hCongr :
        (∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
          pwLinearBasis D N i ζ * pwLinearBasis D N j ζ) =
          ∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            (if i.val = k then -(1 / h) * (ζ - ((k : ℝ) + 1) * h)
             else if i.val = k + 1 then (1 / h) * (ζ - (k : ℝ) * h) else 0) *
            (if j.val = k then -(1 / h) * (ζ - ((k : ℝ) + 1) * h)
             else if j.val = k + 1 then (1 / h) * (ζ - (k : ℝ) * h) else 0) := by
      refine integral_congr_Ioo (by linarith) fun ζ hζ ↦ ?_
      rw [(pwLinearBasis_eq_on_Ioo hD hN hkN i hζ).1,
        (pwLinearBasis_eq_on_Ioo hD hN hkN j hζ).1]
    rw [hCongr]
    have hShift := intervalIntegral.integral_comp_sub_right
      (fun u ↦
        (if i.val = k then -(1 / h) * (u - h)
         else if i.val = k + 1 then (1 / h) * u else 0) *
        (if j.val = k then -(1 / h) * (u - h)
         else if j.val = k + 1 then (1 / h) * u else 0))
      ((k : ℝ) * h) (a := (k : ℝ) * h) (b := ((k : ℝ) + 1) * h)
    have hShift' :
        (∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
          (if i.val = k then -(1 / h) * (ζ - ((k : ℝ) + 1) * h)
           else if i.val = k + 1 then (1 / h) * (ζ - (k : ℝ) * h) else 0) *
          (if j.val = k then -(1 / h) * (ζ - ((k : ℝ) + 1) * h)
           else if j.val = k + 1 then (1 / h) * (ζ - (k : ℝ) * h) else 0)) =
        ∫ u in (0 : ℝ)..h,
          (if i.val = k then -(1 / h) * (u - h)
           else if i.val = k + 1 then (1 / h) * u else 0) *
          (if j.val = k then -(1 / h) * (u - h)
           else if j.val = k + 1 then (1 / h) * u else 0) := by
      convert hShift using 1
      · refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
        have h1 : ζ - (k : ℝ) * h - h = ζ - ((k : ℝ) + 1) * h := by ring
        rw [h1]
      · simp [show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring]
    rw [hShift']
    have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
    have hne' : k + 1 ≠ k := hne.symm
    by_cases hik : i.val = k
    · rw [hik]
      by_cases hjk : j.val = k
      · rw [hjk]
        simp only [ite_true, and_self]
        simpa [sq] using integral_leftHat_sq hh_ne
      · by_cases hjk1 : j.val = k + 1
        · rw [hjk1]
          simp only [hne, hne', ite_true, ite_false, and_true, true_and, false_and, or_false]
          exact integral_adjacentHat_mul hh_ne
        · simp [hjk, hjk1]
    · by_cases hik1 : i.val = k + 1
      · rw [hik1]
        by_cases hjk : j.val = k
        · rw [hjk]
          simp only [hne, hne', ite_true, ite_false, and_false, false_and]
          have hMul : (fun u ↦ ((1 / h) * u) * (-(1 / h) * (u - h))) =
              fun u ↦ (-(1 / h) * (u - h)) * ((1 / h) * u) := by
            ext u; ring
          rw [hMul]
          exact integral_adjacentHat_mul hh_ne
        · by_cases hjk1 : j.val = k + 1
          · rw [hjk1]
            simp only [hne', ite_true, ite_false, false_and, and_self]
            simpa [sq] using integral_rightHat_sq hh_ne
          · simp [hjk, hjk1]
      · simp [hik, hik1]
  rw [hSplit, Finset.sum_congr rfl hSub, ← Finset.mul_sum]
  congr 1
  by_cases hij : i.val = j.val
  · obtain rfl : i = j := Fin.ext hij
    have hSimp :
        (∑ k ∈ Finset.range (N - 1),
          if i.val = k ∧ i.val = k then (2 : ℝ)
          else if i.val = k + 1 ∧ i.val = k + 1 then 2
          else if (i.val = k ∧ i.val = k + 1) ∨ (i.val = k + 1 ∧ i.val = k) then 1
          else 0) =
        ∑ k ∈ Finset.range (N - 1),
          ((if k = i.val then (2 : ℝ) else 0) + if k + 1 = i.val then 2 else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : i.val = k
      · rw [h1]
        simp
      · by_cases h2 : i.val = k + 1
        · rw [h2]
          simp
        · have h1s : k ≠ i.val := fun heq ↦ h1 heq.symm
          have h2s : k + 1 ≠ i.val := fun heq ↦ h2 heq.symm
          simp [h1, h1s, h2, h2s]
    rw [hSimp, Finset.sum_add_distrib]
    have hS1 : (∑ k ∈ Finset.range (N - 1), if k = i.val then (2 : ℝ) else 0) =
        if i.val + 1 = N then 0 else 2 := by
      split_ifs with hiN
      · exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr
          (fun heq ↦ by rw [Finset.mem_range] at hk; omega)
      · rw [Finset.sum_ite_eq']
        simp [Finset.mem_range, show i.val < N - 1 by omega]
    have hS2 : (∑ k ∈ Finset.range (N - 1), if k + 1 = i.val then (2 : ℝ) else 0) =
        if i.val = 0 then 0 else 2 := by
      split_ifs with hi0
      · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr (fun heq ↦ by omega)
      · have : (∑ k ∈ Finset.range (N - 1), if k + 1 = i.val then (2 : ℝ) else 0) =
            ∑ k ∈ Finset.range (N - 1), if k = i.val - 1 then (2 : ℝ) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases h : k + 1 = i.val <;> simp [h, show (k = i.val - 1) ↔ k + 1 = i.val by omega]
        rw [this, Finset.sum_ite_eq']
        simp [Finset.mem_range, show i.val - 1 < N - 1 by omega]
    rw [hS1, hS2]
    simp only [ite_true]
    by_cases hi0 : i.val = 0
    · have h1N : (1 : ℕ) ≠ N := by omega
      simp [hi0, h1N]
    · by_cases hiN : i.val + 1 = N
      · simp [hi0, hiN]
      · simp [hi0, hiN]; norm_num
  · have hSimp :
        (∑ k ∈ Finset.range (N - 1),
          if i.val = k ∧ j.val = k then (2 : ℝ)
          else if i.val = k + 1 ∧ j.val = k + 1 then 2
          else if (i.val = k ∧ j.val = k + 1) ∨ (i.val = k + 1 ∧ j.val = k) then 1
          else 0) =
        (if i.val + 1 = j.val then ∑ k ∈ Finset.range (N - 1), if k = i.val then (1 : ℝ) else 0
         else if j.val + 1 = i.val then ∑ k ∈ Finset.range (N - 1), if k = j.val then (1 : ℝ) else 0
         else 0) := by
      split_ifs with h1 h2
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = i.val
        · subst hk; simp [← h1]
        · have hn1 : ¬(i.val = k ∧ j.val = k) := fun ⟨a, _⟩ ↦ hk a.symm
          have hn2 : ¬(i.val = k + 1 ∧ j.val = k + 1) := fun ⟨a, b⟩ ↦ hij (a.trans b.symm)
          have hn3 : ¬((i.val = k ∧ j.val = k + 1) ∨ (i.val = k + 1 ∧ j.val = k)) := by omega
          simp [hk, hn1, hn2, hn3]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = j.val
        · subst hk; simp [← h2]
        · have hn1 : ¬(i.val = k ∧ j.val = k) := fun ⟨_, b⟩ ↦ hk b.symm
          have hn2 : ¬(i.val = k + 1 ∧ j.val = k + 1) := fun ⟨a, b⟩ ↦ hij (a.trans b.symm)
          have hn3 : ¬((i.val = k ∧ j.val = k + 1) ∨ (i.val = k + 1 ∧ j.val = k)) := by omega
          simp [hk, hn1, hn2, hn3]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hn1 : ¬(i.val = k ∧ j.val = k) := fun ⟨a, b⟩ ↦ hij (a.trans b.symm)
        have hn2 : ¬(i.val = k + 1 ∧ j.val = k + 1) := fun ⟨a, b⟩ ↦ hij (a.trans b.symm)
        have hn3 : ¬((i.val = k ∧ j.val = k + 1) ∨ (i.val = k + 1 ∧ j.val = k)) := by omega
        simp [hn1, hn2, hn3]
    rw [hSimp, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    by_cases h1 : i.val + 1 = j.val
    · simp [h1, show i.val < N - 1 by omega]
    · by_cases h2 : j.val + 1 = i.val
      · simp [h1, h2, show j.val < N - 1 by omega]
      · simp [h1, h2]

/-- For $N = 2$ and $D > 0$, the general Galerkin mass matrix `galerkinEd` of the piecewise-linear
basis `pwLinearBasis D 2` is identical to `matrixEd D 2`. -/
theorem galerkinEd_pwLinearBasis_two {D : ℝ} (hD : 0 < D) :
    galerkinEd D (fun ζ i ↦ pwLinearBasis D 2 i ζ) = matrixEd D 2 :=
  galerkinEd_pwLinearBasis hD (le_refl 2)

/-- For all $D > 0$ and all discretization orders $N \ge 2$, the general Galerkin drift matrix
`galerkinAd` of the piecewise-linear hat basis `pwLinearBasis D N` with piecewise derivative
`pwLinearBasisDeriv D N` equals the closed-form skew-boundary matrix `matrixAd N`. -/
theorem galerkinAd_pwLinearBasis {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) :
    galerkinAd D (fun ζ i ↦ pwLinearBasis D N i ζ)
      (fun ζ i ↦ pwLinearBasisDeriv D N i ζ) = matrixAd N := by
  have hh : 0 < meshStep D N := meshStep_pos hD hN
  have hh_ne : meshStep D N ≠ 0 := ne_of_gt hh
  have hCont := pwLinearBasis_continuousOn hD hN
  have hInt' := pwLinearBasisDeriv_intervalIntegrable hD hN
  have hEnd : ((N - 1 : ℕ) : ℝ) * meshStep D N = D := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact meshStep_mul_sub_one hN
  let h := meshStep D N
  have hh_ne' : h ≠ 0 := hh_ne
  have hHalfL : (∫ u in (0 : ℝ)..h, -(1 / h) * (u - h)) = h / 2 := by
    let F : ℝ → ℝ := fun u ↦ -(1 / (2 * h)) * (u - h) ^ 2
    have hDeriv : ∀ u ∈ Set.uIcc 0 h, HasDerivAt F (-(1 / h) * (u - h)) u := by
      intro u _
      have h0 : HasDerivAt (fun y : ℝ ↦ y - h) 1 u := (hasDerivAt_id u).sub_const h
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - h) ^ 2) (2 * (u - h) ^ 1 * 1) u := by
        simpa using h0.fun_pow 2
      have h3 := h2.const_mul (-(1 / (2 * h)))
      convert h3 using 1
      field_simp [hh_ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
      (Continuous.intervalIntegrable (by continuity) 0 h)]
    dsimp [F]; field_simp [hh_ne']; ring
  have hHalfR : (∫ u in (0 : ℝ)..h, (1 / h) * u) = h / 2 := by
    let F : ℝ → ℝ := fun u ↦ (1 / (2 * h)) * u ^ 2
    have hDeriv : ∀ u ∈ Set.uIcc 0 h, HasDerivAt F ((1 / h) * u) u := by
      intro u _
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * u ^ 1 * 1) u := by
        simpa using (hasDerivAt_id u).fun_pow 2
      have h3 := h2.const_mul (1 / (2 * h))
      convert h3 using 1
      field_simp [hh_ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
      (Continuous.intervalIntegrable (by continuity) 0 h)]
    dsimp [F]; field_simp [hh_ne']; ring
  ext i j
  rw [galerkinAd_eq, matrixAd_eq]
  simp only [of_apply, pwLinearBasis_zero hD hN]
  have hSplit :
      (∫ ζ in (0 : ℝ)..D, pwLinearBasisDeriv D N i ζ * pwLinearBasis D N j ζ) =
        ∑ k ∈ Finset.range (N - 1),
          ∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            pwLinearBasisDeriv D N i ζ * pwLinearBasis D N j ζ := by
    have hInt : ∀ k < N - 1,
        IntervalIntegrable (fun ζ ↦ pwLinearBasisDeriv D N i ζ * pwLinearBasis D N j ζ)
          MeasureTheory.volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := by
      intro k hk
      simp only [Nat.cast_add, Nat.cast_one]
      refine ((hInt' i).mul_continuousOn (hCont j)).mono_set ?_
      rw [Set.uIcc_of_le (by linarith [hh]), Set.uIcc_of_le hD.le]
      refine Set.Icc_subset_Icc (by nlinarith) ?_
      have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) - 1 := by
        have hlt : k + 1 ≤ N - 1 := hk
        rw [← @Nat.cast_le ℝ, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hlt
        exact hlt
      have := meshStep_mul_sub_one hN (D := D)
      nlinarith
    have hSum := (intervalIntegral.sum_integral_adjacent_intervals hInt).symm
    simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] at hSum
    rwa [hEnd] at hSum
  have hSub : ∀ k ∈ Finset.range (N - 1),
      (∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
        pwLinearBasisDeriv D N i ζ * pwLinearBasis D N j ζ) =
        (1 / 2 : ℝ) *
          if i.val = k ∧ j.val = k then -1
          else if i.val = k + 1 ∧ j.val = k + 1 then 1
          else if i.val = k ∧ j.val = k + 1 then -1
          else if i.val = k + 1 ∧ j.val = k then 1
          else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkN : k + 1 < N := by omega
    have hCongr :
        (∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
          pwLinearBasisDeriv D N i ζ * pwLinearBasis D N j ζ) =
          ∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            (if i.val = k then -(1 / h)
             else if i.val = k + 1 then 1 / h else 0) *
            (if j.val = k then -(1 / h) * (ζ - ((k : ℝ) + 1) * h)
             else if j.val = k + 1 then (1 / h) * (ζ - (k : ℝ) * h) else 0) := by
      refine integral_congr_Ioo (by linarith) fun ζ hζ ↦ ?_
      rw [(pwLinearBasis_eq_on_Ioo hD hN hkN i hζ).2,
        (pwLinearBasis_eq_on_Ioo hD hN hkN j hζ).1]
    rw [hCongr]
    have hShift := intervalIntegral.integral_comp_sub_right
      (fun u ↦
        (if i.val = k then -(1 / h) else if i.val = k + 1 then 1 / h else 0) *
        (if j.val = k then -(1 / h) * (u - h)
         else if j.val = k + 1 then (1 / h) * u else 0))
      ((k : ℝ) * h) (a := (k : ℝ) * h) (b := ((k : ℝ) + 1) * h)
    have hShift' :
        (∫ ζ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
          (if i.val = k then -(1 / h) else if i.val = k + 1 then 1 / h else 0) *
          (if j.val = k then -(1 / h) * (ζ - ((k : ℝ) + 1) * h)
           else if j.val = k + 1 then (1 / h) * (ζ - (k : ℝ) * h) else 0)) =
        ∫ u in (0 : ℝ)..h,
          (if i.val = k then -(1 / h) else if i.val = k + 1 then 1 / h else 0) *
          (if j.val = k then -(1 / h) * (u - h)
           else if j.val = k + 1 then (1 / h) * u else 0) := by
      convert hShift using 1
      · refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
        have h1 : ζ - (k : ℝ) * h - h = ζ - ((k : ℝ) + 1) * h := by ring
        rw [h1]
      · simp [show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring]
    rw [hShift']
    have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
    have hne' : k + 1 ≠ k := hne.symm
    by_cases hik : i.val = k
    · rw [hik]
      by_cases hjk : j.val = k
      · rw [hjk]
        simp only [ite_true, and_self, intervalIntegral.integral_const_mul, hHalfL]
        field_simp [hh_ne']
      · by_cases hjk1 : j.val = k + 1
        · rw [hjk1]
          simp only [hne, hne', ite_true, ite_false, and_true, true_and, false_and,
            intervalIntegral.integral_const_mul, hHalfR]
          field_simp [hh_ne']
        · simp [hjk, hjk1]
    · by_cases hik1 : i.val = k + 1
      · rw [hik1]
        by_cases hjk : j.val = k
        · rw [hjk]
          simp only [hne, hne', ite_true, ite_false, and_false, false_and, and_self,
            intervalIntegral.integral_const_mul, hHalfL]
          field_simp [hh_ne']
        · by_cases hjk1 : j.val = k + 1
          · rw [hjk1]
            simp only [hne', ite_true, ite_false, false_and, and_self,
              intervalIntegral.integral_const_mul, hHalfR]
            field_simp [hh_ne']
          · simp [hjk, hjk1]
      · simp [hik, hik1]
  rw [hSplit, Finset.sum_congr rfl hSub, ← Finset.mul_sum]
  by_cases hij : i.val = j.val
  · obtain rfl : i = j := Fin.ext hij
    have hSimp :
        (∑ k ∈ Finset.range (N - 1),
          if i.val = k ∧ i.val = k then (-1 : ℝ)
          else if i.val = k + 1 ∧ i.val = k + 1 then 1
          else if i.val = k ∧ i.val = k + 1 then -1
          else if i.val = k + 1 ∧ i.val = k then 1
          else 0) =
        (∑ k ∈ Finset.range (N - 1), if k = i.val then (-1 : ℝ) else 0) +
          ∑ k ∈ Finset.range (N - 1), if k + 1 = i.val then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : i.val = k
      · rw [h1]; simp
      · by_cases h2 : i.val = k + 1
        · rw [h2]; simp
        · have h1s : k ≠ i.val := fun heq ↦ h1 heq.symm
          have h2s : k + 1 ≠ i.val := fun heq ↦ h2 heq.symm
          simp [h1, h1s, h2, h2s]
    have hS1 : (∑ k ∈ Finset.range (N - 1), if k = i.val then (-1 : ℝ) else 0) =
        if i.val + 1 = N then 0 else -1 := by
      split_ifs with hiN
      · exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr
          (fun heq ↦ by rw [Finset.mem_range] at hk; omega)
      · rw [Finset.sum_ite_eq']; simp [Finset.mem_range, show i.val < N - 1 by omega]
    have hS2 : (∑ k ∈ Finset.range (N - 1), if k + 1 = i.val then (1 : ℝ) else 0) =
        if i.val = 0 then 0 else 1 := by
      split_ifs with hi0
      · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr (fun heq ↦ by omega)
      · have : (∑ k ∈ Finset.range (N - 1), if k + 1 = i.val then (1 : ℝ) else 0) =
            ∑ k ∈ Finset.range (N - 1), if k = i.val - 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases h : k + 1 = i.val <;> simp [h, show (k = i.val - 1) ↔ k + 1 = i.val by omega]
        rw [this, Finset.sum_ite_eq']; simp [Finset.mem_range, show i.val - 1 < N - 1 by omega]
    rw [hSimp, hS1, hS2]
    by_cases hi0 : i.val = 0
    · have h1N : (1 : ℕ) ≠ N := by omega
      simp [hi0, h1N]
      norm_num
    · by_cases hiN : i.val + 1 = N
      · simp [hi0, hiN]
      · simp [hi0, hiN]
  · have hSimp :
        (∑ k ∈ Finset.range (N - 1),
          if i.val = k ∧ j.val = k then (-1 : ℝ)
          else if i.val = k + 1 ∧ j.val = k + 1 then 1
          else if i.val = k ∧ j.val = k + 1 then -1
          else if i.val = k + 1 ∧ j.val = k then 1
          else 0) =
        (if j.val = i.val + 1 then ∑ k ∈ Finset.range (N - 1), if k = i.val then (-1 : ℝ) else 0
         else if i.val = j.val + 1 then ∑ k ∈ Finset.range (N - 1), if k = j.val then (1 : ℝ) else 0
         else 0) := by
      split_ifs with h1 h2
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = i.val
        · subst hk; simp [h1]
        · have hn1 : ¬(i.val = k ∧ j.val = k) := fun ⟨a, _⟩ ↦ hk a.symm
          have hn2 : ¬(i.val = k + 1 ∧ j.val = k + 1) := fun ⟨a, b⟩ ↦ hij (a.trans b.symm)
          have hn3 : ¬(i.val = k ∧ j.val = k + 1) := fun ⟨a, _⟩ ↦ hk a.symm
          have hn4 : ¬(i.val = k + 1 ∧ j.val = k) := by omega
          simp [hk, hn1, hn2, hn3, hn4]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = j.val
        · subst hk; simp [h2]
        · have hn1 : ¬(i.val = k ∧ j.val = k) := fun ⟨_, b⟩ ↦ hk b.symm
          have hn2 : ¬(i.val = k + 1 ∧ j.val = k + 1) := fun ⟨a, b⟩ ↦ hij (a.trans b.symm)
          have hn3 : ¬(i.val = k ∧ j.val = k + 1) := by omega
          have hn4 : ¬(i.val = k + 1 ∧ j.val = k) := fun ⟨_, b⟩ ↦ hk b.symm
          simp [hk, hn1, hn2, hn3, hn4]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hn1 : ¬(i.val = k ∧ j.val = k) := fun ⟨a, b⟩ ↦ hij (a.trans b.symm)
        have hn2 : ¬(i.val = k + 1 ∧ j.val = k + 1) := fun ⟨a, b⟩ ↦ hij (a.trans b.symm)
        have hn3 : ¬(i.val = k ∧ j.val = k + 1) := by omega
        have hn4 : ¬(i.val = k + 1 ∧ j.val = k) := by omega
        simp [hn1, hn2, hn3, hn4]
    rw [hSimp]
    by_cases h1 : j.val = i.val + 1
    · have hRange : i.val < N - 1 := by omega
      have h1' : ¬((i.val = 0 ∧ j.val = 0) ∨ (i.val + 1 = N ∧ j.val + 1 = N) ∨
          i.val = j.val + 1) := by omega
      simp only [h1', ite_false]
      simp [h1, hRange]
    · by_cases h2 : i.val = j.val + 1
      · have hRange : j.val < N - 1 := by omega
        simp only [h1, ite_false]
        simp [h2, hRange]
      · have hc1 : ¬(i.val = 0 ∧ j.val = 0) := by omega
        have hc2 : ¬(i.val + 1 = N ∧ j.val + 1 = N) := by omega
        simp only [hc1, hc2, h2, h1, ite_false, or_self]
        by_cases hi0 : i.val = 0
        · have hj0 : j.val ≠ 0 := by omega
          simp [hi0, hj0]
        · simp [hi0]

/-- For $N = 2$ and $D > 0$, the general Galerkin drift matrix `galerkinAd` of the piecewise-linear
basis `pwLinearBasis D 2` with spatial derivatives $\phi'_0(\zeta) = -1/D$ and
$\phi'_1(\zeta) = 1/D$ is identical to `matrixAd 2`. -/
theorem galerkinAd_pwLinearBasis_two {D : ℝ} (hD : 0 < D) :
    galerkinAd D (fun ζ i ↦ pwLinearBasis D 2 i ζ)
      (fun _ i ↦ if i.val = 0 then -1 / D else 1 / D) = matrixAd 2 := by
  rw [← galerkinAd_pwLinearBasis hD (le_refl 2)]
  have hStep : meshStep D 2 = D := by rw [meshStep_eq]; norm_num
  ext i j
  simp only [galerkinAd_eq, of_apply]
  have hCongr :
      (∫ ζ in (0 : ℝ)..D,
        (if i.val = 0 then -1 / D else 1 / D) * pwLinearBasis D 2 j ζ) =
      ∫ ζ in (0 : ℝ)..D,
        pwLinearBasisDeriv D 2 i ζ * pwLinearBasis D 2 j ζ := by
    refine integral_congr_Ioo hD.le fun ζ hζ ↦ ?_
    have hEq := (pwLinearBasis_eq_on_Ioo hD (le_refl 2) (k := 0) (by omega) i
      (by simpa [hStep] using hζ)).2
    rw [hEq, hStep]
    fin_cases i <;> simp [neg_div]
  rw [hCongr]

/-- Structure-preserving scattering energy balance (Remark 1) specialized to the piecewise-linear
hat basis `pwLinearBasis D N` for every $D > 0$ and every discretization order $N \ge 2$:
$$\dot{\mathcal{E}}_d(t) = -\frac{1}{2}\hat{u}(0, t)^2
  - \frac{1}{2}\bigl(\hat{u}(D, t) - U(t)\bigr)^2 + \frac{1}{2}U(t)^2.$$ -/
theorem hasDerivAt_approxTransportEnergy_pwLinearBasis {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N)
    (ud : ℝ → Fin N → ℝ) (ud' : Fin N → ℝ) (U : ℝ → ℝ) (t : ℝ)
    (hUd : ∀ i : Fin N, HasDerivAt (fun s ↦ ud s i) (ud' i) t)
    (hODE : matrixEd D N *ᵥ ud' =
      matrixAd N *ᵥ ud t + fun i ↦ matrixBd N i 0 * U t) :
    HasDerivAt (approxTransportEnergy D (fun ζ i ↦ pwLinearBasis D N i ζ) ud)
      (-(1 / 2 : ℝ) * (approxTransportState (fun ζ i ↦ pwLinearBasis D N i ζ) ud 0 t) ^ 2 -
        (1 / 2 : ℝ) *
          (approxTransportState (fun ζ i ↦ pwLinearBasis D N i ζ) ud D t - U t) ^ 2 +
        (1 / 2 : ℝ) * (U t) ^ 2) t := by
  refine hasDerivAt_approxTransportEnergy D (fun ζ i ↦ pwLinearBasis D N i ζ)
    (fun ζ i ↦ pwLinearBasisDeriv D N i ζ) (pwLinearBasis_continuousOn hD hN)
    (pwLinearBasisDeriv_intervalIntegrable hD hN) (pwLinearBasis_hasDerivAt_off_nodes hD hN)
    ud ud' U t hUd ?_
  rwa [galerkinEd_pwLinearBasis hD hN, galerkinAd_pwLinearBasis hD hN,
    galerkinBd_pwLinearBasis hD hN]

end Papers.arxiv_2512_02579

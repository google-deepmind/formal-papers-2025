module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "A note on modular
   properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer
   level", arXiv:2512.10556, https://arxiv.org/abs/2512.10556. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.ModularForms.KacTheta.Transform

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5.1 Functions $f_{j,m}^{(\pm)}$ and Remarks 5.4–5.6

This module formalizes Section 5.1 (eq. (`eqn:2025-721d`), Lemma 5.1, Remarks 5.1–5.2, and
Lemma 5.2) together with Remarks 5.4–5.6 of Minoru Wakimoto (`arXiv:2512.10556`), giving the
$S T^2 S$ and $T$ modular transformations of the auxiliary theta combinations
$f_{j,m}^{(\pm)} = \widetilde{\theta}_{j,m} \pm \widetilde{\theta}_{j+m,m}$ and the four
canonical combinations at level $m = 2(K + 3)$ for odd integers $K \ge -1$.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2512_10556

open Complex Real
open UpperHalfPlane hiding I
open ModularForm hiding eta

/-! ### 1. Definition and Basic Symmetries of $f_{j, m}^{(\pm)}$ -/

/-- Auxiliary Kac theta combinations `f_{j,m}^{(±)} = Θ_{j,m} ± Θ_{j+m,m}` (`eqn:2025-721d`),
where `s = true` gives `f^{(+)}` and `s = false` gives `f^{(-)}`. -/
def funcF (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  if s then extendedKacTheta j m τ z t + extendedKacTheta (j + (m : ℤ)) m τ z t
  else extendedKacTheta j m τ z t - extendedKacTheta (j + (m : ℤ)) m τ z t

/-- Definitional expansion of `funcF`. -/
theorem funcF_def (s : Bool) (j : ℤ) (m : ℕ) :
    funcF s j m = fun (τ : ℍ) z t ↦
      if s then extendedKacTheta j m τ z t + extendedKacTheta (j + (m : ℤ)) m τ z t
      else extendedKacTheta j m τ z t - extendedKacTheta (j + (m : ℤ)) m τ z t := by rfl

/-- Pointwise evaluation of `funcF`. -/
theorem funcF_apply (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s j m τ z t =
      if s then extendedKacTheta j m τ z t + extendedKacTheta (j + (m : ℤ)) m τ z t
      else extendedKacTheta j m τ z t - extendedKacTheta (j + (m : ℤ)) m τ z t := by rfl

/-- Evaluation of `funcF true` (`f^{(+)}`). -/
@[simp] theorem funcF_true (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF true j m τ z t =
      extendedKacTheta j m τ z t + extendedKacTheta (j + (m : ℤ)) m τ z t := by rfl

/-- Evaluation of `funcF false` (`f^{(-)}`). -/
@[simp] theorem funcF_false (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF false j m τ z t =
      extendedKacTheta j m τ z t - extendedKacTheta (j + (m : ℤ)) m τ z t := by rfl

/-- Unified sign-factor form `f_{j,m}^{(±)} = Θ_{j,m} + (±1) · Θ_{j+m,m}`. -/
theorem funcF_eq_add_sign_mul (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s j m τ z t =
      extendedKacTheta j m τ z t +
        (if s then (1 : ℂ) else -1) * extendedKacTheta (j + (m : ℤ)) m τ z t := by
  cases s <;> simp [sub_eq_add_neg]

/-- Periodicity `f_{j + 2m, m}^{(±)} = f_{j, m}^{(±)}`. -/
theorem funcF_add_two_mul (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s (j + 2 * (m : ℤ)) m τ z t = funcF s j m τ z t := by
  have h1 : extendedKacTheta (j + 2 * (m : ℤ)) m τ z t = extendedKacTheta j m τ z t :=
    extendedKacTheta_add_two_mul j m τ z t
  have h2 : extendedKacTheta (j + 2 * (m : ℤ) + (m : ℤ)) m τ z t =
      extendedKacTheta (j + (m : ℤ)) m τ z t := by
    rw [show j + 2 * (m : ℤ) + (m : ℤ) = (j + (m : ℤ)) + 2 * (m : ℤ) by ring]
    exact extendedKacTheta_add_two_mul (j + (m : ℤ)) m τ z t
  cases s <;> simp only [funcF_true, funcF_false, h1, h2]

/-- Reflection symmetry `f_{j, m}^{(±)}(τ, -z, t) = f_{-j, m}^{(±)}(τ, z, t)`. -/
theorem funcF_neg_z (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s j m τ (-z) t = funcF s (-j) m τ z t := by
  have h1 : extendedKacTheta j m τ (-z) t = extendedKacTheta (-j) m τ z t :=
    extendedKacTheta_neg_z j m τ z t
  have h2 : extendedKacTheta (j + (m : ℤ)) m τ (-z) t =
      extendedKacTheta (-j + (m : ℤ)) m τ z t := by
    rw [extendedKacTheta_neg_z, ← extendedKacTheta_add_two_mul (-(j + (m : ℤ))) m]
    congr 1; ring
  cases s <;> simp only [funcF_true, funcF_false, h1, h2]

/-- Remark 5.1(1) (`note:2025-717d`): half-period shift `f_{j + m, m}^{(±)} = ± f_{j, m}^{(±)}`. -/
theorem funcF_add_m (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s (j + (m : ℤ)) m τ z t = (if s then (1 : ℂ) else -1) * funcF s j m τ z t := by
  have h : extendedKacTheta (j + (m : ℤ) + (m : ℤ)) m τ z t = extendedKacTheta j m τ z t := by
    rw [show j + (m : ℤ) + (m : ℤ) = j + 2 * (m : ℤ) by ring]
    exact extendedKacTheta_add_two_mul j m τ z t
  cases s <;> simp only [funcF_true, funcF_false, h, ↓reduceIte, Bool.false_eq_true] <;> ring

/-- Inverse half-period shift `f_{j - m, m}^{(±)} = ± f_{j, m}^{(±)}`. -/
theorem funcF_sub_m (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s (j - (m : ℤ)) m τ z t = (if s then (1 : ℂ) else -1) * funcF s j m τ z t := by
  have h := funcF_add_m s (j - (m : ℤ)) m τ z t
  rw [sub_add_cancel] at h
  cases s <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h ⊢
  · linear_combination h
  · exact h.symm

/-- Remark 5.1(2) (`note:2025-717d`), `+` case:
`f_{m/2, m}^{(+)} - f_{-m/2, m}^{(+)} = 0` for even `m`. -/
theorem funcF_half_m_sub {m : ℕ} (heven : Even m) (τ : ℍ) (z t : ℂ) :
    funcF true ((m : ℤ) / 2) m τ z t - funcF true (-((m : ℤ) / 2)) m τ z t = 0 := by
  obtain ⟨r, rfl⟩ := heven
  have hEq : -(((r + r : ℕ) : ℤ) / 2) + ((r + r : ℕ) : ℤ) = (((r + r : ℕ) : ℤ) / 2) := by omega
  have h := funcF_add_m true (-(((r + r : ℕ) : ℤ) / 2)) (r + r) τ z t
  rw [hEq] at h
  simp only [↓reduceIte, one_mul] at h
  rw [h, sub_self]

/-- Remark 5.1(2) (`note:2025-717d`), `-` case:
`f_{m/2, m}^{(-)} + f_{-m/2, m}^{(-)} = 0` for even `m`. -/
theorem funcF_half_m_add {m : ℕ} (heven : Even m) (τ : ℍ) (z t : ℂ) :
    funcF false ((m : ℤ) / 2) m τ z t + funcF false (-((m : ℤ) / 2)) m τ z t = 0 := by
  obtain ⟨r, rfl⟩ := heven
  have hEq : -(((r + r : ℕ) : ℤ) / 2) + ((r + r : ℕ) : ℤ) = (((r + r : ℕ) : ℤ) / 2) := by omega
  have h := funcF_add_m false (-(((r + r : ℕ) : ℤ) / 2)) (r + r) τ z t
  rw [hEq] at h
  simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h
  rw [h, neg_add_cancel]

/-- Remark 5.2(1) (`note:2025-717b`): shifting `j ∈ (m/2, m/2 + m]` by `-m` lands in
`(-m/2, m/2]` for even `m`. -/
theorem funcF_shift_bounds {m : ℕ} (heven : Even m) {j : ℤ}
    (hlo : (m : ℤ) / 2 < j) (hhi : j ≤ (m : ℤ) / 2 + (m : ℤ)) :
    -((m : ℤ) / 2) < j - (m : ℤ) ∧ j - (m : ℤ) ≤ (m : ℤ) / 2 := by
  obtain ⟨r, rfl⟩ := heven
  omega

/-- Remark 5.2(2) (`note:2025-717b`): `f_{j, m}^{(±)} = ± f_{j - m, m}^{(±)}`. -/
theorem funcF_eq_sign_mul_sub_m (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s j m τ z t = (if s then (1 : ℂ) else -1) * funcF s (j - (m : ℤ)) m τ z t := by
  have h := funcF_add_m s (j - (m : ℤ)) m τ z t
  rwa [sub_add_cancel] at h

/-- Remark 5.2(3) (`note:2025-717b`):
`f_{j, m}^{(±)} + f_{-j, m}^{(±)} = ± (f_{j - m, m}^{(±)} + f_{-(j - m), m}^{(±)})`. -/
theorem funcF_add_neg_eq_sign_mul_sub_m (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s j m τ z t + funcF s (-j) m τ z t =
      (if s then (1 : ℂ) else -1) *
        (funcF s (j - (m : ℤ)) m τ z t + funcF s (-(j - (m : ℤ))) m τ z t) := by
  have h1 := funcF_eq_sign_mul_sub_m s j m τ z t
  have h2 : funcF s (-j) m τ z t =
      (if s then (1 : ℂ) else -1) * funcF s (-(j - (m : ℤ))) m τ z t := by
    have h := funcF_sub_m s (-(j - (m : ℤ))) m τ z t
    rw [show -(j - (m : ℤ)) - (m : ℤ) = -j by ring] at h
    exact h
  rw [h1, h2, ← mul_add]

/-- Remark 5.2(4) (`note:2025-717b`):
`f_{j, m}^{(±)} - f_{-j, m}^{(±)} = ± (f_{j - m, m}^{(±)} - f_{-(j - m), m}^{(±)})`. -/
theorem funcF_sub_neg_eq_sign_mul_sub_m (s : Bool) (j : ℤ) (m : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s j m τ z t - funcF s (-j) m τ z t =
      (if s then (1 : ℂ) else -1) *
        (funcF s (j - (m : ℤ)) m τ z t - funcF s (-(j - (m : ℤ))) m τ z t) := by
  have h1 := funcF_eq_sign_mul_sub_m s j m τ z t
  have h2 : funcF s (-j) m τ z t =
      (if s then (1 : ℂ) else -1) * funcF s (-(j - (m : ℤ))) m τ z t := by
    have h := funcF_sub_m s (-(j - (m : ℤ))) m τ z t
    rw [show -(j - (m : ℤ)) - (m : ℤ) = -j by ring] at h
    exact h
  rw [h1, h2, ← mul_sub]

/-- Bundled statement of Remark 5.2 (`note:2025-717b`). -/
theorem funcF_remark_5_2 {m : ℕ} (heven : Even m) {j : ℤ}
    (hlo : (m : ℤ) / 2 < j) (hhi : j ≤ (m : ℤ) / 2 + (m : ℤ))
    (s : Bool) (τ : ℍ) (z t : ℂ) :
    let j' := j - (m : ℤ)
    (-((m : ℤ) / 2) < j' ∧ j' ≤ (m : ℤ) / 2) ∧
      funcF s j m τ z t = (if s then (1 : ℂ) else -1) * funcF s j' m τ z t ∧
      funcF s j m τ z t + funcF s (-j) m τ z t =
        (if s then (1 : ℂ) else -1) * (funcF s j' m τ z t + funcF s (-j') m τ z t) ∧
      funcF s j m τ z t - funcF s (-j) m τ z t =
        (if s then (1 : ℂ) else -1) * (funcF s j' m τ z t - funcF s (-j') m τ z t) :=
  ⟨funcF_shift_bounds heven hlo hhi, funcF_eq_sign_mul_sub_m s j m τ z t,
    funcF_add_neg_eq_sign_mul_sub_m s j m τ z t, funcF_sub_neg_eq_sign_mul_sub_m s j m τ z t⟩

/-! ### 2. Modular Transformations of $f_{j, m}^{(\pm)}$ (Lemma 5.1) -/

private lemma cexp_int_mul_pi_I (n : ℤ) : cexp ((n : ℂ) * (π * I)) = (-1 : ℂ) ^ n := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma cexp_neg_int_mul_pi_I (n : ℤ) : cexp (-(n : ℂ) * (π * I)) = (-1 : ℂ) ^ n := by
  have h : -(n : ℂ) * (π * I) = ((-n : ℤ) : ℂ) * (π * I) := by push_cast; ring
  rw [h, cexp_int_mul_pi_I, zpow_neg, ← inv_zpow, inv_neg_one]

private lemma neg_one_zpow_eq_ite (n : ℤ) :
    (-1 : ℂ) ^ n = if Even n then (1 : ℂ) else -1 := by
  by_cases hn : Even n
  · simp [hn, Even.neg_one_zpow]
  · simp [hn, Odd.neg_one_zpow (Int.not_even_iff_odd.mp hn)]

private lemma cexp_sq_add_two_mul {m : ℕ} (hm : 0 < m) (heven : Even m) {j k : ℤ}
    (hk : k % 2 = j % 2) :
    cexp (-π * I * ((j : ℂ) + (k : ℂ) + 2 * (m : ℂ)) ^ 2 / (4 * (m : ℂ))) =
      cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 0 < r := by omega
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ (j + k) := by omega
  have hqC : (j : ℂ) + (k : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hq
  have h1 := Complex.exp_int_mul_two_pi_mul_I (-(q + (r : ℤ)))
  have hdiff :
      -π * I * ((j : ℂ) + (k : ℂ) + 2 * ((r + r : ℕ) : ℂ)) ^ 2 / (4 * ((r + r : ℕ) : ℂ)) =
        -π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * ((r + r : ℕ) : ℂ)) +
          ((-(q + (r : ℤ)) : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; field_simp [hr0]
    linear_combination (-8 * (r : ℂ)) * hqC
  rw [hdiff, Complex.exp_add, h1, mul_one]

private lemma cexp_neg_j_two_mul_sub {m : ℕ} (hm : 0 < m) (heven : Even m) {j : ℤ} {k : ℕ}
    (hk : (k : ℤ) % 2 = j % 2) :
    cexp (-π * I * (-(j : ℂ) + ((2 * m - k : ℤ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
      cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 0 < r := by omega
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ (j + (k : ℤ)) := by omega
  have hqC : (j : ℂ) + (k : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hq
  have h1 := Complex.exp_int_mul_two_pi_mul_I (q - (r : ℤ))
  have hdiff :
      -π * I * (-(j : ℂ) + ((2 * (r + r : ℕ) - k : ℤ) : ℂ)) ^ 2 / (4 * ((r + r : ℕ) : ℂ)) =
        -π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * ((r + r : ℕ) : ℂ)) +
          ((q - (r : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; field_simp [hr0]
    linear_combination (8 * (r : ℂ)) * hqC
  rw [hdiff, Complex.exp_add, h1, mul_one]

private lemma sum_filter_range_shift_m {m : ℕ} (heven : Even m) (j : ℤ) (g : ℕ → ℂ) :
    ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2), g k =
      ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
        g (if k < m then k + m else k - m) := by
  obtain ⟨r, rfl⟩ := heven
  refine Finset.sum_bij (fun k _ ↦ if k < r + r then k + (r + r) else k - (r + r)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    split_ifs <;> exact ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    split_ifs at heq <;> omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨if k < r + r then k + (r + r) else k - (r + r), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      split_ifs <;> exact ⟨by omega, by omega⟩
    · split_ifs <;> omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    congr 1; split_ifs <;> omega

private lemma sum_filter_range_neg_inv {m : ℕ} (j : ℤ) (g : ℕ → ℂ) :
    ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2), g k =
      ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
        g (if k = 0 then 0 else 2 * m - k) := by
  refine Finset.sum_bij (fun k _ ↦ if k = 0 then 0 else 2 * m - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    split_ifs with h0
    · subst h0; exact ⟨by omega, hk.2⟩
    · exact ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    split_ifs at heq <;> omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨if k = 0 then 0 else 2 * m - k, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      split_ifs with h0
      · subst h0; exact ⟨by omega, hk.2⟩
      · exact ⟨by omega, by omega⟩
    · split_ifs <;> omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    congr 1; split_ifs <;> omega

/-- Lemma 5.1 1(i) (`lemma:2025-721b`): `ST2S` modular transformation of `f_{j,m}^{(±)}` at
positive even level `m`. -/
theorem funcF_kacSlash_ST2S {m : ℕ} (hm : 0 < m) (heven : Even m) (s : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (funcF s j m) τ z t =
      (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) * funcF s k m τ z t := by
  have hfun : funcF s j m =
      extendedKacTheta j m + (if s then (1 : ℂ) else -1) • extendedKacTheta (j + (m : ℤ)) m := by
    ext τ' z' t'; exact funcF_eq_add_sign_mul s j m τ' z' t'
  rw [hfun, kacSlash_add, kacSlash_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [extendedKacTheta_kacSlash_ST2S_of_even hm heven j,
    extendedKacTheta_kacSlash_ST2S_of_even hm heven (j + (m : ℤ))]
  have hflt :
      (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (j + (m : ℤ)) % 2) =
        (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2) := by
    obtain ⟨r, rfl⟩ := heven
    ext k; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hflt, sum_filter_range_shift_m heven j
    (fun k ↦ cexp (-π * I * (((j + (m : ℤ) : ℤ) : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
      extendedKacTheta k m τ z t)]
  rw [mul_left_comm (if s then (1 : ℂ) else -1) (-I * kacGaussSum m / (2 * (m : ℂ))),
    ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  rw [funcF_eq_add_sign_mul, mul_add]
  congr 1
  by_cases hlt : k < m
  · simp only [hlt, ↓reduceIte]
    have hexp :
        cexp (-π * I * (((j + (m : ℤ) : ℤ) : ℂ) + ((k + m : ℕ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
      have hcast : ((j + (m : ℤ) : ℤ) : ℂ) + ((k + m : ℕ) : ℂ) =
          (j : ℂ) + (k : ℂ) + 2 * (m : ℂ) := by push_cast; ring
      rw [hcast]
      exact cexp_sq_add_two_mul hm heven hk.2
    have hcastZ : ((k + m : ℕ) : ℤ) = (k : ℤ) + (m : ℤ) := by push_cast; rfl
    rw [hexp, hcastZ]; ring
  · simp only [hlt, ↓reduceIte]
    have hexp :
        cexp (-π * I * (((j + (m : ℤ) : ℤ) : ℂ) + ((k - m : ℕ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
      have hcast : ((k - m : ℕ) : ℂ) = (k : ℂ) - (m : ℂ) := by
        rw [Nat.cast_sub (by omega)]
      congr 1; rw [hcast]; push_cast; ring
    have htheta : extendedKacTheta ((k - m : ℕ) : ℤ) m τ z t =
        extendedKacTheta ((k : ℤ) + (m : ℤ)) m τ z t := by
      rw [← extendedKacTheta_add_two_mul ((k - m : ℕ) : ℤ) m]
      congr 1; omega
    rw [hexp, htheta]; ring

/-- Lemma 5.1 1(ii) (`lemma:2025-721b`): `T` modular transformation of `f_{j,m}^{(±)}` at
positive even level `m`. -/
theorem funcF_kacSlash_T {m : ℕ} (hm : 0 < m) (heven : Even m) (s : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (funcF s j m) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (2 * (m : ℂ))) *
        funcF (if Even (j + (m : ℤ) / 2) then s else !s) j m τ z t := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfun : funcF s j m =
      extendedKacTheta j m + (if s then (1 : ℂ) else -1) • extendedKacTheta (j + (m : ℤ)) m := by
    ext τ' z' t'; exact funcF_eq_add_sign_mul s j m τ' z' t'
  rw [hfun, kacSlash_add, kacSlash_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [extendedKacTheta_kacSlash_T hm j, extendedKacTheta_kacSlash_T hm (j + (m : ℤ))]
  have hhalf : (((m : ℤ) / 2 : ℤ) : ℂ) = (m : ℂ) / 2 := by
    obtain ⟨r, rfl⟩ := heven
    have hdiv : ((r + r : ℕ) : ℤ) / 2 = (r : ℤ) := by omega
    rw [hdiv]; push_cast; ring
  have hexp :
      cexp (π * I * ((j + (m : ℤ) : ℤ) : ℂ) ^ 2 / (2 * (m : ℂ))) =
        cexp (π * I * (j : ℂ) ^ 2 / (2 * (m : ℂ))) *
          (if Even (j + (m : ℤ) / 2) then (1 : ℂ) else -1) := by
    rw [← neg_one_zpow_eq_ite, ← cexp_int_mul_pi_I, ← Complex.exp_add]
    congr 1; push_cast; rw [hhalf]; field_simp [hm0]; ring
  rw [hexp]
  cases s <;> by_cases hev : Even (j + (m : ℤ) / 2) <;>
    simp only [hev, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      funcF_true, funcF_false] <;> ring

/-- Action of `ST2S` on `f_{-j, m}^{(±)}` written with the `(j + k)^2` kernel. -/
theorem funcF_neg_kacSlash_ST2S {m : ℕ} (hm : 0 < m) (heven : Even m) (s : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (funcF s (-j) m) τ z t =
      (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            funcF s (-(k : ℤ)) m τ z t := by
  rw [funcF_kacSlash_ST2S hm heven s (-j)]
  have hflt :
      (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (-j) % 2) =
        (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2) := by
    ext k; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hflt, sum_filter_range_neg_inv j]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  split_ifs with h0
  · subst h0; simp
  · have hcast : ((2 * m - k : ℕ) : ℤ) = 2 * (m : ℤ) - (k : ℤ) := by omega
    have hcoeff :
        cexp (-π * I * (((-j : ℤ) : ℂ) + ((2 * m - k : ℕ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
      have hc := cexp_neg_j_two_mul_sub hm heven hk.2
      have hcastC : ((2 * m - k : ℕ) : ℂ) = ((2 * (m : ℤ) - (k : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast hcast
      simpa [hcastC] using hc
    have hf : funcF s ((2 * m - k : ℕ) : ℤ) m τ z t = funcF s (-(k : ℤ)) m τ z t := by
      rw [hcast, show 2 * (m : ℤ) - (k : ℤ) = -(k : ℤ) + 2 * (m : ℤ) by ring, funcF_add_two_mul]
    rw [hcoeff, hf]

/-- Lemma 5.1 2(i) (`paper:eqn:2025-1105e1`): `ST2S` transformation of
`f_{j,m}^{(±)} + f_{-j,m}^{(±)}`. -/
theorem funcF_add_neg_kacSlash_ST2S {m : ℕ} (hm : 0 < m) (heven : Even m) (s : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ funcF s j m τ z t + funcF s (-j) m τ z t) τ z t =
      (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (funcF s k m τ z t + funcF s (-(k : ℤ)) m τ z t) := by
  have hadd := congrFun (congrFun (congrFun
    (kacSlash_add 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
      (funcF s j m) (funcF s (-j) m)) τ) z) t
  change kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
      (fun τ z t ↦ funcF s j m τ z t + funcF s (-j) m τ z t) τ z t = _ at hadd
  rw [hadd]
  simp only [Pi.add_apply]
  rw [funcF_kacSlash_ST2S hm heven s j, funcF_neg_kacSlash_ST2S hm heven s j,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Lemma 5.1 2(ii) (`paper:eqn:2025-1105e2`): `ST2S` transformation of
`f_{j,m}^{(±)} - f_{-j,m}^{(±)}`. -/
theorem funcF_sub_neg_kacSlash_ST2S {m : ℕ} (hm : 0 < m) (heven : Even m) (s : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ funcF s j m τ z t - funcF s (-j) m τ z t) τ z t =
      (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (funcF s k m τ z t - funcF s (-(k : ℤ)) m τ z t) := by
  have hsub := congrFun (congrFun (congrFun
    (kacSlash_sub 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
      (funcF s j m) (funcF s (-j) m)) τ) z) t
  change kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
      (fun τ z t ↦ funcF s j m τ z t - funcF s (-j) m τ z t) τ z t = _ at hsub
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [funcF_kacSlash_ST2S hm heven s j, funcF_neg_kacSlash_ST2S hm heven s j,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Lemma 5.1 3(i) (`paper:eqn:2025-1105f1`): `T` transformation of
`f_{j,m}^{(±)} + f_{-j,m}^{(±)}`. -/
theorem funcF_add_neg_kacSlash_T {m : ℕ} (hm : 0 < m) (heven : Even m) (s : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
        (fun τ z t ↦ funcF s j m τ z t + funcF s (-j) m τ z t) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (2 * (m : ℂ))) *
        (funcF (if Even (j + (m : ℤ) / 2) then s else !s) j m τ z t +
          funcF (if Even (j + (m : ℤ) / 2) then s else !s) (-j) m τ z t) := by
  have hadd := congrFun (congrFun (congrFun
    (kacSlash_add 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
      (funcF s j m) (funcF s (-j) m)) τ) z) t
  change kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
      (fun τ z t ↦ funcF s j m τ z t + funcF s (-j) m τ z t) τ z t = _ at hadd
  rw [hadd]
  simp only [Pi.add_apply]
  rw [funcF_kacSlash_T hm heven s j, funcF_kacSlash_T hm heven s (-j)]
  have hpar : Even (-j + (m : ℤ) / 2) ↔ Even (j + (m : ℤ) / 2) := by
    simp only [Int.even_iff]; omega
  simp only [hpar, Int.cast_neg, neg_sq]; ring

/-- Lemma 5.1 3(ii) (`paper:eqn:2025-1105f2`): `T` transformation of
`f_{j,m}^{(±)} - f_{-j,m}^{(±)}`. -/
theorem funcF_sub_neg_kacSlash_T {m : ℕ} (hm : 0 < m) (heven : Even m) (s : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
        (fun τ z t ↦ funcF s j m τ z t - funcF s (-j) m τ z t) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (2 * (m : ℂ))) *
        (funcF (if Even (j + (m : ℤ) / 2) then s else !s) j m τ z t -
          funcF (if Even (j + (m : ℤ) / 2) then s else !s) (-j) m τ z t) := by
  have hsub := congrFun (congrFun (congrFun
    (kacSlash_sub 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
      (funcF s j m) (funcF s (-j) m)) τ) z) t
  change kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
      (fun τ z t ↦ funcF s j m τ z t - funcF s (-j) m τ z t) τ z t = _ at hsub
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [funcF_kacSlash_T hm heven s j, funcF_kacSlash_T hm heven s (-j)]
  have hpar : Even (-j + (m : ℤ) / 2) ↔ Even (j + (m : ℤ) / 2) := by
    simp only [Int.even_iff]; omega
  simp only [hpar, Int.cast_neg, neg_sq]; ring

/-! ### 3. Folded Half-Range $S T^2 S$ Transformation (Lemma 5.2) -/

private lemma sum_range_eq_sum_Ioc_shift {m : ℕ} (hm : 0 < m) (heven : Even m) (j : ℤ)
    (g : ℤ → ℂ) (hg : ∀ k : ℤ, k % 2 = j % 2 → g (k + 2 * (m : ℤ)) = g k) :
    ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2), g (k : ℤ) =
      ∑ k ∈ (Finset.Ioc (-((m : ℤ) / 2)) ((m : ℤ) / 2 + (m : ℤ))).filter
          (fun k : ℤ ↦ k % 2 = j % 2), g k := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 0 < r := by omega
  have hdiv : ((r + r : ℕ) : ℤ) / 2 = (r : ℤ) := by omega
  rw [hdiv]
  symm
  refine Finset.sum_bij (fun k _ ↦ (if 0 ≤ k then k else k + 2 * ((r + r : ℕ) : ℤ)).toNat)
    ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    split_ifs with h0
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk₁ hk₂
    split_ifs at heq <;> omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨if (k : ℤ) ≤ (r : ℤ) + ((r + r : ℕ) : ℤ) then (k : ℤ)
        else (k : ℤ) - 2 * ((r + r : ℕ) : ℤ), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Ioc]
      split_ifs <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
    · split_ifs <;> omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk
    split_ifs with h0
    · have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg h0
      rw [hcast]
    · have hcast : ((k + 2 * ((r + r : ℕ) : ℤ)).toNat : ℤ) = k + 2 * ((r + r : ℕ) : ℤ) := by
        omega
      rw [hcast, hg k hk.2]

private lemma cexp_sq_add_m_factor {m : ℕ} (hm : 0 < m) {j k : ℤ} (hk : k % 2 = j % 2) :
    cexp (-π * I * ((j : ℂ) + (k : ℂ) + (m : ℂ)) ^ 2 / (4 * (m : ℂ))) =
      cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
        (-1 : ℂ) ^ ((j + k) / 2) * cexp (-π * I * (m : ℂ) / 4) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiv : 2 * ((j + k) / 2) = j + k := by omega
  have hdivC : (j : ℂ) + (k : ℂ) = 2 * (((j + k) / 2 : ℤ) : ℂ) := by
    exact_mod_cast hdiv.symm
  rw [← cexp_neg_int_mul_pi_I ((j + k) / 2), ← Complex.exp_add, ← Complex.exp_add]
  congr 1; rw [hdivC]; field_simp [hm0]; ring

/-- Unified Lemma 5.2 (`lemma:2025-721d`): folded `ST2S` transformation of
`f_{j,m}^{(±)} ±' f_{-j,m}^{(±)}` over `-m/2 < k ≤ m/2`. -/
theorem funcF_sign_neg_kacSlash_ST2S_Ioc {m : ℕ} (hm : 0 < m) (heven : Even m) (s ε : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ funcF s j m τ z t + (if ε then (1 : ℂ) else -1) * funcF s (-j) m τ z t)
        τ z t =
      (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.Ioc (-((m : ℤ) / 2)) ((m : ℤ) / 2)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (1 + (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ ((j + k) / 2) *
              cexp (-π * I * (m : ℂ) / 4)) *
            (funcF s k m τ z t + (if ε then (1 : ℂ) else -1) * funcF s (-k) m τ z t) := by
  have hstart :
      kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
          (fun τ z t ↦ funcF s j m τ z t + (if ε then (1 : ℂ) else -1) * funcF s (-j) m τ z t)
          τ z t =
        (-I * kacGaussSum m / (2 * (m : ℂ))) *
          ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
            cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
              (funcF s (k : ℤ) m τ z t +
                (if ε then (1 : ℂ) else -1) * funcF s (-(k : ℤ)) m τ z t) := by
    cases ε
    · simpa [sub_eq_add_neg] using funcF_sub_neg_kacSlash_ST2S hm heven s j τ z t
    · simpa using funcF_add_neg_kacSlash_ST2S hm heven s j τ z t
  rw [hstart]
  let g : ℤ → ℂ := fun k ↦
    cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
      (funcF s k m τ z t + (if ε then (1 : ℂ) else -1) * funcF s (-k) m τ z t)
  have hg_per : ∀ k : ℤ, k % 2 = j % 2 → g (k + 2 * (m : ℤ)) = g k := fun k hk ↦ by
    simp only [g]
    have h1 : cexp (-π * I * ((j : ℂ) + ((k + 2 * (m : ℤ) : ℤ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
        cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
      have hcast : (j : ℂ) + ((k + 2 * (m : ℤ) : ℤ) : ℂ) = (j : ℂ) + (k : ℂ) + 2 * (m : ℂ) := by
        push_cast; ring
      rw [hcast]
      exact cexp_sq_add_two_mul hm heven hk
    have h2 : funcF s (k + 2 * (m : ℤ)) m τ z t = funcF s k m τ z t :=
      funcF_add_two_mul s k m τ z t
    have h3 : funcF s (-(k + 2 * (m : ℤ))) m τ z t = funcF s (-k) m τ z t := by
      rw [← funcF_add_two_mul s (-(k + 2 * (m : ℤ))) m]
      congr 1; ring
    rw [h1, h2, h3]
  have hshift := sum_range_eq_sum_Ioc_shift hm heven j g hg_per
  have hrange :
      ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (funcF s (k : ℤ) m τ z t +
              (if ε then (1 : ℂ) else -1) * funcF s (-(k : ℤ)) m τ z t) =
        ∑ k ∈ (Finset.Ioc (-((m : ℤ) / 2)) ((m : ℤ) / 2 + (m : ℤ))).filter
            (fun k : ℤ ↦ k % 2 = j % 2), g k := by
    convert hshift using 2
  rw [hrange]
  congr 1
  let A : Finset ℤ := (Finset.Ioc (-((m : ℤ) / 2)) ((m : ℤ) / 2)).filter
    (fun k : ℤ ↦ k % 2 = j % 2)
  let B : Finset ℤ := (Finset.Ioc ((m : ℤ) / 2) ((m : ℤ) / 2 + (m : ℤ))).filter
    (fun k : ℤ ↦ k % 2 = j % 2)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    rw [Finset.mem_filter, Finset.mem_Ioc] at hkA hkB; omega
  have hunion :
      (Finset.Ioc (-((m : ℤ) / 2)) ((m : ℤ) / 2 + (m : ℤ))).filter
          (fun k : ℤ ↦ k % 2 = j % 2) = A ∪ B := by
    ext k
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hle : k ≤ (m : ℤ) / 2
      · exact Or.inl ⟨⟨h1, hle⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) <;> exact ⟨⟨by omega, by omega⟩, h3⟩
  have hB : ∑ k ∈ B, g k = ∑ k ∈ A, g (k + (m : ℤ)) := by
    obtain ⟨r, rfl⟩ := heven
    refine Finset.sum_bij (fun k _ ↦ k - ((r + r : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      refine ⟨k + ((r + r : ℕ) : ℤ), ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro k _; congr 1; ring
  rw [hunion, Finset.sum_union hdisj, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  have hcomb :
      funcF s (k + (m : ℤ)) m τ z t +
          (if ε then (1 : ℂ) else -1) * funcF s (-(k + (m : ℤ))) m τ z t =
        (if s then (1 : ℂ) else -1) *
          (funcF s k m τ z t + (if ε then (1 : ℂ) else -1) * funcF s (-k) m τ z t) := by
    have h1 := funcF_add_m s k m τ z t
    have h2 : funcF s (-(k + (m : ℤ))) m τ z t =
        (if s then (1 : ℂ) else -1) * funcF s (-k) m τ z t := by
      have h := funcF_sub_m s (-k) m τ z t
      rwa [show -k - (m : ℤ) = -(k + (m : ℤ)) by ring] at h
    rw [h1, h2]; ring
  have hexp :
      cexp (-π * I * ((j : ℂ) + ((k + (m : ℤ) : ℤ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
        cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
          (-1 : ℂ) ^ ((j + k) / 2) * cexp (-π * I * (m : ℂ) / 4) := by
    have hcast : (j : ℂ) + ((k + (m : ℤ) : ℤ) : ℂ) = (j : ℂ) + (k : ℂ) + (m : ℂ) := by
      push_cast; ring
    rw [hcast]
    exact cexp_sq_add_m_factor hm hk.2
  simp only [g, hexp, hcomb]
  ring

/-- Lemma 5.2(1) (`paper:eqn:2025-1105g1`): folded `ST2S` transformation of
`f_{j,m}^{(±)} + f_{-j,m}^{(±)}` over `-m/2 < k ≤ m/2`. -/
theorem funcF_add_neg_kacSlash_ST2S_Ioc {m : ℕ} (hm : 0 < m) (heven : Even m) (s : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ funcF s j m τ z t + funcF s (-j) m τ z t) τ z t =
      (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.Ioc (-((m : ℤ) / 2)) ((m : ℤ) / 2)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (1 + (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ ((j + k) / 2) *
              cexp (-π * I * (m : ℂ) / 4)) *
            (funcF s k m τ z t + funcF s (-k) m τ z t) := by
  simpa using funcF_sign_neg_kacSlash_ST2S_Ioc hm heven s true j τ z t

/-- Lemma 5.2(2) (`paper:eqn:2025-1105g2`): folded `ST2S` transformation of
`f_{j,m}^{(±)} - f_{-j,m}^{(±)}` over `-m/2 < k ≤ m/2`. -/
theorem funcF_sub_neg_kacSlash_ST2S_Ioc {m : ℕ} (hm : 0 < m) (heven : Even m) (s : Bool)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ funcF s j m τ z t - funcF s (-j) m τ z t) τ z t =
      (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.Ioc (-((m : ℤ) / 2)) ((m : ℤ) / 2)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (1 + (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ ((j + k) / 2) *
              cexp (-π * I * (m : ℂ) / 4)) *
            (funcF s k m τ z t - funcF s (-k) m τ z t) := by
  simpa [sub_eq_add_neg] using funcF_sign_neg_kacSlash_ST2S_Ioc hm heven s false j τ z t

/-! ### 4. Specialization to Level $m = 2(K + 3)$ (Remark 5.4) -/

private lemma level_two_mul_pos {K : ℤ} (hK : -1 ≤ K) : 0 < 2 * (K + 3).toNat := by omega

private lemma level_two_mul_even (K : ℤ) : Even (2 * (K + 3).toNat) :=
  ⟨(K + 3).toNat, by omega⟩

private lemma level_two_mul_half_Z {K : ℤ} (hK : -1 ≤ K) :
    ((2 * (K + 3).toNat : ℕ) : ℤ) / 2 = K + 3 := by omega

private lemma level_two_mul_cast_C {K : ℤ} (hK : -1 ≤ K) :
    ((2 * (K + 3).toNat : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) := by
  have h : ((2 * (K + 3).toNat : ℕ) : ℤ) = 2 * (K + 3) := by omega
  exact_mod_cast h

private lemma cexp_level_two_mul_quarter {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K) :
    cexp (-π * I * ((2 * (K + 3).toNat : ℕ) : ℂ) / 4) = (-1 : ℂ) ^ ((K + 3) / 2) := by
  obtain ⟨r, hr⟩ := hKodd
  have hdiv : (K + 3) / 2 = r + 2 := by omega
  have hC : ((K + 3) / 2 : ℤ) * 2 = K + 3 := by omega
  have hC' : (((K + 3) / 2 : ℤ) : ℂ) * 2 = (K : ℂ) + 3 := by exact_mod_cast hC
  rw [level_two_mul_cast_C hK, ← cexp_neg_int_mul_pi_I ((K + 3) / 2)]
  congr 1
  rw [← hC']; ring

/-- Remark 5.4(1) (`eqn:2025-724a1`): `ST2S` transformation of
`f_{j, 2(K+3)}^{(±)} ± f_{-j, 2(K+3)}^{(±)}` over `-(K + 3) < k ≤ K + 3`. -/
theorem funcF_level_two_mul_add_three_same_sign_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K)
    (hKodd : Odd K) (s : Bool) (j : ℤ) (τ : ℍ) (z t : ℂ) :
    let m := 2 * (K + 3).toNat
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ funcF s j m τ z t + (if s then (1 : ℂ) else -1) * funcF s (-j) m τ z t)
        τ z t =
      (-I * kacGaussSum m / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioc (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            (1 + (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ ((j + k) / 2) *
              (-1 : ℂ) ^ ((K + 3) / 2)) *
            (funcF s k m τ z t + (if s then (1 : ℂ) else -1) * funcF s (-k) m τ z t) := by
  intro m
  have h := funcF_sign_neg_kacSlash_ST2S_Ioc (level_two_mul_pos hK) (level_two_mul_even K)
    s s j τ z t
  rw [level_two_mul_half_Z hK, cexp_level_two_mul_quarter hK hKodd] at h
  rw [h]
  have hmC : (m : ℂ) = 2 * ((K : ℂ) + 3) := level_two_mul_cast_C hK
  have h2m : 2 * (m : ℂ) = 4 * ((K : ℂ) + 3) := by rw [hmC]; ring
  have h4m : 4 * (m : ℂ) = 8 * ((K : ℂ) + 3) := by rw [hmC]; ring
  rw [h2m]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h4m]

/-- Remark 5.4(2) (`eqn:2025-724a2`): `ST2S` transformation of
`f_{j, 2(K+3)}^{(±)} ∓ f_{-j, 2(K+3)}^{(±)}` over `-(K + 3) < k < K + 3`. -/
theorem funcF_level_two_mul_add_three_opp_sign_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K)
    (hKodd : Odd K) (s : Bool) (j : ℤ) (τ : ℍ) (z t : ℂ) :
    let m := 2 * (K + 3).toNat
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ funcF s j m τ z t + (if !s then (1 : ℂ) else -1) * funcF s (-j) m τ z t)
        τ z t =
      (-I * kacGaussSum m / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            (1 + (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ ((j + k) / 2) *
              (-1 : ℂ) ^ ((K + 3) / 2)) *
            (funcF s k m τ z t + (if !s then (1 : ℂ) else -1) * funcF s (-k) m τ z t) := by
  intro m
  have h := funcF_sign_neg_kacSlash_ST2S_Ioc (level_two_mul_pos hK) (level_two_mul_even K)
    s (!s) j τ z t
  rw [level_two_mul_half_Z hK, cexp_level_two_mul_quarter hK hKodd] at h
  rw [h]
  have hmC : (m : ℂ) = 2 * ((K : ℂ) + 3) := level_two_mul_cast_C hK
  have h2m : 2 * (m : ℂ) = 4 * ((K : ℂ) + 3) := by rw [hmC]; ring
  have h4m : 4 * (m : ℂ) = 8 * ((K : ℂ) + 3) := by rw [hmC]; ring
  rw [h2m]
  congr 1
  have hdrop :
      ∑ k ∈ (Finset.Ioc (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (1 + (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ ((j + k) / 2) *
              (-1 : ℂ) ^ ((K + 3) / 2)) *
            (funcF s k m τ z t + (if !s then (1 : ℂ) else -1) * funcF s (-k) m τ z t) =
        ∑ k ∈ (Finset.Ioo (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (1 + (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ ((j + k) / 2) *
              (-1 : ℂ) ^ ((K + 3) / 2)) *
            (funcF s k m τ z t + (if !s then (1 : ℂ) else -1) * funcF s (-k) m τ z t) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioo] at hk
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hk.1.1, hk.1.2.le⟩, hk.2⟩
    · intro k hk hk_not
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      rw [Finset.mem_filter, Finset.mem_Ioo] at hk_not
      have hkEq : k = K + 3 := by omega
      subst hkEq
      have hvanish : funcF s (K + 3) m τ z t +
          (if !s then (1 : ℂ) else -1) * funcF s (-(K + 3)) m τ z t = 0 := by
        have hhalf := level_two_mul_half_Z hK
        cases s
        · have hv := funcF_half_m_add (level_two_mul_even K) τ z t
          rw [hhalf] at hv
          simp only [Bool.not_false, ↓reduceIte, one_mul]
          exact hv
        · have hv := funcF_half_m_sub (level_two_mul_even K) τ z t
          rw [hhalf] at hv
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
          exact hv
      rw [hvanish, mul_zero]
  rw [hdrop]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h4m]

/-- Remark 5.4(3) (`eqn:2025-724a3`): for odd `j`, `k = K + 3` has opposite parity and drops
from the `ST2S` sum for `f_{j, 2(K+3)}^{(±)} ± f_{-j, 2(K+3)}^{(±)}`. -/
theorem funcF_level_two_mul_add_three_same_sign_odd_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K)
    (hKodd : Odd K) (s : Bool) {j : ℤ} (hjodd : Odd j) (τ : ℍ) (z t : ℂ) :
    let m := 2 * (K + 3).toNat
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ funcF s j m τ z t + (if s then (1 : ℂ) else -1) * funcF s (-j) m τ z t)
        τ z t =
      (-I * kacGaussSum m / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            (1 + (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ ((j + k) / 2) *
              (-1 : ℂ) ^ ((K + 3) / 2)) *
            (funcF s k m τ z t + (if s then (1 : ℂ) else -1) * funcF s (-k) m τ z t) := by
  intro m
  rw [funcF_level_two_mul_add_three_same_sign_kacSlash_ST2S hK hKodd s j τ z t]
  have hflt :
      (Finset.Ioc (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2) =
        (Finset.Ioo (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2) := by
    obtain ⟨r, rfl⟩ := hKodd
    obtain ⟨q, rfl⟩ := hjodd
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioo]
    constructor <;> intro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hflt]

/-! ### 5. Canonical $f$-Combinations and Remarks 5.5–5.6 -/

/-- Canonical combination `(f_j^{(+)} - f_{-j}^{(+)}) + (f_j^{(-)} + f_{-j}^{(-)})` at level
`m = 2(K + 3)`. -/
def funcComboEvenPlus (K : ℤ) (j : ℤ) (τ : ℍ) (z t : ℂ) : ℂ :=
  let m := 2 * (K + 3).toNat
  (funcF true j m τ z t - funcF true (-j) m τ z t) +
    (funcF false j m τ z t + funcF false (-j) m τ z t)

/-- Definitional expansion of `funcComboEvenPlus`. -/
theorem funcComboEvenPlus_def (K : ℤ) (j : ℤ) :
    funcComboEvenPlus K j = fun (τ : ℍ) z t ↦
      let m := 2 * (K + 3).toNat
      (funcF true j m τ z t - funcF true (-j) m τ z t) +
        (funcF false j m τ z t + funcF false (-j) m τ z t) := by rfl

/-- Pointwise evaluation of `funcComboEvenPlus`. -/
@[simp] theorem funcComboEvenPlus_apply (K : ℤ) (j : ℤ) (τ : ℍ) (z t : ℂ) :
    funcComboEvenPlus K j τ z t =
      (funcF true j (2 * (K + 3).toNat) τ z t - funcF true (-j) (2 * (K + 3).toNat) τ z t) +
        (funcF false j (2 * (K + 3).toNat) τ z t +
          funcF false (-j) (2 * (K + 3).toNat) τ z t) := by rfl

/-- Canonical combination `(f_j^{(+)} - f_{-j}^{(+)}) - (f_j^{(-)} + f_{-j}^{(-)})` at level
`m = 2(K + 3)`. -/
def funcComboEvenMinus (K : ℤ) (j : ℤ) (τ : ℍ) (z t : ℂ) : ℂ :=
  let m := 2 * (K + 3).toNat
  (funcF true j m τ z t - funcF true (-j) m τ z t) -
    (funcF false j m τ z t + funcF false (-j) m τ z t)

/-- Definitional expansion of `funcComboEvenMinus`. -/
theorem funcComboEvenMinus_def (K : ℤ) (j : ℤ) :
    funcComboEvenMinus K j = fun (τ : ℍ) z t ↦
      let m := 2 * (K + 3).toNat
      (funcF true j m τ z t - funcF true (-j) m τ z t) -
        (funcF false j m τ z t + funcF false (-j) m τ z t) := by rfl

/-- Pointwise evaluation of `funcComboEvenMinus`. -/
@[simp] theorem funcComboEvenMinus_apply (K : ℤ) (j : ℤ) (τ : ℍ) (z t : ℂ) :
    funcComboEvenMinus K j τ z t =
      (funcF true j (2 * (K + 3).toNat) τ z t - funcF true (-j) (2 * (K + 3).toNat) τ z t) -
        (funcF false j (2 * (K + 3).toNat) τ z t +
          funcF false (-j) (2 * (K + 3).toNat) τ z t) := by rfl

/-- Canonical combination `(f_j^{(+)} + f_{-j}^{(+)}) + (f_j^{(-)} - f_{-j}^{(-)})` at level
`m = 2(K + 3)`. -/
def funcComboOddPlus (K : ℤ) (j : ℤ) (τ : ℍ) (z t : ℂ) : ℂ :=
  let m := 2 * (K + 3).toNat
  (funcF true j m τ z t + funcF true (-j) m τ z t) +
    (funcF false j m τ z t - funcF false (-j) m τ z t)

/-- Definitional expansion of `funcComboOddPlus`. -/
theorem funcComboOddPlus_def (K : ℤ) (j : ℤ) :
    funcComboOddPlus K j = fun (τ : ℍ) z t ↦
      let m := 2 * (K + 3).toNat
      (funcF true j m τ z t + funcF true (-j) m τ z t) +
        (funcF false j m τ z t - funcF false (-j) m τ z t) := by rfl

/-- Pointwise evaluation of `funcComboOddPlus`. -/
@[simp] theorem funcComboOddPlus_apply (K : ℤ) (j : ℤ) (τ : ℍ) (z t : ℂ) :
    funcComboOddPlus K j τ z t =
      (funcF true j (2 * (K + 3).toNat) τ z t + funcF true (-j) (2 * (K + 3).toNat) τ z t) +
        (funcF false j (2 * (K + 3).toNat) τ z t -
          funcF false (-j) (2 * (K + 3).toNat) τ z t) := by rfl

/-- Canonical combination `(f_j^{(+)} + f_{-j}^{(+)}) - (f_j^{(-)} - f_{-j}^{(-)})` at level
`m = 2(K + 3)`. -/
def funcComboOddMinus (K : ℤ) (j : ℤ) (τ : ℍ) (z t : ℂ) : ℂ :=
  let m := 2 * (K + 3).toNat
  (funcF true j m τ z t + funcF true (-j) m τ z t) -
    (funcF false j m τ z t - funcF false (-j) m τ z t)

/-- Definitional expansion of `funcComboOddMinus`. -/
theorem funcComboOddMinus_def (K : ℤ) (j : ℤ) :
    funcComboOddMinus K j = fun (τ : ℍ) z t ↦
      let m := 2 * (K + 3).toNat
      (funcF true j m τ z t + funcF true (-j) m τ z t) -
        (funcF false j m τ z t - funcF false (-j) m τ z t) := by rfl

/-- Pointwise evaluation of `funcComboOddMinus`. -/
@[simp] theorem funcComboOddMinus_apply (K : ℤ) (j : ℤ) (τ : ℍ) (z t : ℂ) :
    funcComboOddMinus K j τ z t =
      (funcF true j (2 * (K + 3).toNat) τ z t + funcF true (-j) (2 * (K + 3).toNat) τ z t) -
        (funcF false j (2 * (K + 3).toNat) τ z t -
          funcF false (-j) (2 * (K + 3).toNat) τ z t) := by rfl

/-- Remark 5.5 1(i) (`note:2025-724d`): `ST2S` transformation of `funcComboEvenPlus`. -/
theorem funcComboEvenPlus_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (funcComboEvenPlus K j) τ z t =
      (-I * kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            (funcComboEvenPlus K k τ z t +
              (-1 : ℂ) ^ ((j + k) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) *
                funcComboEvenMinus K k τ z t) := by
  let m := 2 * (K + 3).toNat
  have hfun : funcComboEvenPlus K j =
      (fun τ z t ↦ funcF true j m τ z t - funcF true (-j) m τ z t) +
      (fun τ z t ↦ funcF false j m τ z t + funcF false (-j) m τ z t) := by
    ext τ' z' t'; rfl
  have h1 := funcF_level_two_mul_add_three_opp_sign_kacSlash_ST2S hK hKodd true j τ z t
  have h2 := funcF_level_two_mul_add_three_opp_sign_kacSlash_ST2S hK hKodd false j τ z t
  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
    ← sub_eq_add_neg] at h1 h2
  rw [hfun, kacSlash_add]
  simp only [Pi.add_apply]
  rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [funcComboEvenPlus_apply, funcComboEvenMinus_apply]; ring

/-- Remark 5.5 1(ii) (`note:2025-724d`): `ST2S` transformation of `funcComboEvenMinus`. -/
theorem funcComboEvenMinus_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (funcComboEvenMinus K j) τ z t =
      (-I * kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            (funcComboEvenMinus K k τ z t +
              (-1 : ℂ) ^ ((j + k) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) *
                funcComboEvenPlus K k τ z t) := by
  let m := 2 * (K + 3).toNat
  have hfun : funcComboEvenMinus K j =
      (fun τ z t ↦ funcF true j m τ z t - funcF true (-j) m τ z t) -
      (fun τ z t ↦ funcF false j m τ z t + funcF false (-j) m τ z t) := by
    ext τ' z' t'; rfl
  have h1 := funcF_level_two_mul_add_three_opp_sign_kacSlash_ST2S hK hKodd true j τ z t
  have h2 := funcF_level_two_mul_add_three_opp_sign_kacSlash_ST2S hK hKodd false j τ z t
  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
    ← sub_eq_add_neg] at h1 h2
  rw [hfun, kacSlash_sub]
  simp only [Pi.sub_apply]
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [funcComboEvenPlus_apply, funcComboEvenMinus_apply]; ring

/-- Remark 5.5 2(i) (`note:2025-724d`): `ST2S` transformation of `funcComboOddPlus` for odd `j`. -/
theorem funcComboOddPlus_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {j : ℤ} (hjodd : Odd j) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (funcComboOddPlus K j) τ z t =
      (-I * kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            (funcComboOddPlus K k τ z t +
              (-1 : ℂ) ^ ((j + k) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) *
                funcComboOddMinus K k τ z t) := by
  let m := 2 * (K + 3).toNat
  have hfun : funcComboOddPlus K j =
      (fun τ z t ↦ funcF true j m τ z t + funcF true (-j) m τ z t) +
      (fun τ z t ↦ funcF false j m τ z t - funcF false (-j) m τ z t) := by
    ext τ' z' t'; rfl
  have h1 := funcF_level_two_mul_add_three_same_sign_odd_kacSlash_ST2S hK hKodd true hjodd τ z t
  have h2 := funcF_level_two_mul_add_three_same_sign_odd_kacSlash_ST2S hK hKodd false hjodd τ z t
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  rw [hfun, kacSlash_add]
  simp only [Pi.add_apply]
  rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [funcComboOddPlus_apply, funcComboOddMinus_apply]; ring

/-- Remark 5.5 2(ii) (`note:2025-724d`): `ST2S` transformation of `funcComboOddMinus` for
odd `j`. -/
theorem funcComboOddMinus_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {j : ℤ} (hjodd : Odd j) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (funcComboOddMinus K j) τ z t =
      (-I * kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            (funcComboOddMinus K k τ z t +
              (-1 : ℂ) ^ ((j + k) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) *
                funcComboOddPlus K k τ z t) := by
  let m := 2 * (K + 3).toNat
  have hfun : funcComboOddMinus K j =
      (fun τ z t ↦ funcF true j m τ z t + funcF true (-j) m τ z t) -
      (fun τ z t ↦ funcF false j m τ z t - funcF false (-j) m τ z t) := by
    ext τ' z' t'; rfl
  have h1 := funcF_level_two_mul_add_three_same_sign_odd_kacSlash_ST2S hK hKodd true hjodd τ z t
  have h2 := funcF_level_two_mul_add_three_same_sign_odd_kacSlash_ST2S hK hKodd false hjodd τ z t
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  rw [hfun, kacSlash_sub]
  simp only [Pi.sub_apply]
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [funcComboOddPlus_apply, funcComboOddMinus_apply]; ring

private lemma sum_Ioo_neg_shift {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K) (j : ℤ) (g : ℤ → ℂ) :
    ∑ k ∈ (Finset.Ioo (-(K + 3)) (K + 3)).filter (fun k : ℤ ↦ k % 2 = (-j + (K + 3)) % 2), g k =
      ∑ k ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
        g (-(k : ℤ) + (K + 3)) := by
  obtain ⟨r, rfl⟩ := hKodd
  refine Finset.sum_bij (fun k _ ↦ (2 * r + 1 + 3 - k).toNat) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk
    refine ⟨-(k : ℤ) + (2 * r + 1 + 3), ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk
    congr 1; omega

private lemma shifted_ST2S_kernel_swap {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {j : ℤ} {k : ℕ} (hk : (k : ℤ) % 2 = j % 2) (X Y : ℂ) :
    cexp (-π * I * (((-j + (K + 3) : ℤ) : ℂ) + ((-(k : ℤ) + (K + 3) : ℤ) : ℂ)) ^ 2 /
        (8 * ((K : ℂ) + 3))) *
      (X + (-1 : ℂ) ^ (((-j + (K + 3)) + (-(k : ℤ) + (K + 3))) / 2) *
        (-1 : ℂ) ^ ((K + 3) / 2) * Y) =
      cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
        ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) * X + Y) := by
  obtain ⟨r, rfl⟩ := hKodd
  have hdiv : 2 * ((j + (k : ℤ)) / 2) = j + (k : ℤ) := by omega
  have hdivC : (j : ℂ) + (k : ℂ) = 2 * (((j + (k : ℤ)) / 2 : ℤ) : ℂ) := by
    exact_mod_cast hdiv.symm
  have hMdiv : (2 * r + 1 + 3) / 2 = r + 2 := by omega
  have hexp :
      cexp (-π * I * (((-j + (2 * r + 1 + 3) : ℤ) : ℂ) +
          ((-(k : ℤ) + (2 * r + 1 + 3) : ℤ) : ℂ)) ^ 2 / (8 * (((2 * r + 1 : ℤ) : ℂ) + 3))) =
        cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * (((2 * r + 1 : ℤ) : ℂ) + 3))) *
          ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((2 * r + 1 + 3) / 2)) := by
    rw [← cexp_int_mul_pi_I ((j + (k : ℤ)) / 2),
      ← cexp_neg_int_mul_pi_I ((2 * r + 1 + 3) / 2), ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hMdiv]
    have hsum : (((-j + (2 * r + 1 + 3) : ℤ) : ℂ) + ((-(k : ℤ) + (2 * r + 1 + 3) : ℤ) : ℂ)) =
        -((j : ℂ) + (k : ℂ)) + 2 * (((2 * r + 1 : ℤ) : ℂ) + 3) := by push_cast; ring
    rw [hsum, hdivC]
    have hM2 : ((2 * r + 1 : ℤ) : ℂ) + 3 = 2 * ((r : ℂ) + 2) := by push_cast; ring
    have hr0 : (r : ℂ) + 2 ≠ 0 := by
      have hpos : (0 : ℤ) < r + 2 := by omega
      exact_mod_cast hpos.ne'
    rw [hM2]; push_cast; field_simp [hr0]; ring
  have hpow :
      (-1 : ℂ) ^ (((-j + (2 * r + 1 + 3)) + (-(k : ℤ) + (2 * r + 1 + 3))) / 2) =
        (-1 : ℂ) ^ ((j + (k : ℤ)) / 2) := by
    have hEq : ((-j + (2 * r + 1 + 3)) + (-(k : ℤ) + (2 * r + 1 + 3))) / 2 =
        -((j + (k : ℤ)) / 2) + 2 * (r + 2) := by omega
    rw [hEq, zpow_add₀ (by norm_num), zpow_neg, ← inv_zpow, inv_neg_one]
    have hev : Even (2 * (r + 2)) := ⟨r + 2, by ring⟩
    rw [hev.neg_one_zpow, mul_one]
  have hsq : ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((2 * r + 1 + 3) / 2)) *
      ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((2 * r + 1 + 3) / 2)) = 1 := by
    have h1 : ∀ n : ℤ, (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := fun n ↦ by
      rw [← zpow_add₀ (by norm_num)]
      exact Even.neg_one_zpow ⟨n, rfl⟩
    calc
      ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((2 * r + 1 + 3) / 2)) *
          ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((2 * r + 1 + 3) / 2))
        = ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((j + (k : ℤ)) / 2)) *
            ((-1 : ℂ) ^ ((2 * r + 1 + 3) / 2) * (-1 : ℂ) ^ ((2 * r + 1 + 3) / 2)) := by ring
      _ = 1 * 1 := by rw [h1, h1]
      _ = 1 := one_mul 1
  rw [hexp, hpow]
  linear_combination
    cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * (((2 * r + 1 : ℤ) : ℂ) + 3))) * Y * hsq

/-- Remark 5.6 1(i) (`note:2025-724e`): shifted `ST2S` transformation of `funcComboEvenPlus`
at `-j + (K + 3)`. -/
theorem funcComboEvenPlus_shifted_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (funcComboEvenPlus K (-j + (K + 3))) τ z t =
      (-I * kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) *
              funcComboEvenPlus K (-(k : ℤ) + (K + 3)) τ z t +
              funcComboEvenMinus K (-(k : ℤ) + (K + 3)) τ z t) := by
  rw [funcComboEvenPlus_kacSlash_ST2S hK hKodd (-j + (K + 3)), sum_Ioo_neg_shift hK hKodd j]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  exact shifted_ST2S_kernel_swap hK hKodd hk.2 _ _

/-- Remark 5.6 1(ii) (`note:2025-724e`): shifted `ST2S` transformation of `funcComboEvenMinus`
at `-j + (K + 3)`. -/
theorem funcComboEvenMinus_shifted_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (funcComboEvenMinus K (-j + (K + 3))) τ z t =
      (-I * kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) *
              funcComboEvenMinus K (-(k : ℤ) + (K + 3)) τ z t +
              funcComboEvenPlus K (-(k : ℤ) + (K + 3)) τ z t) := by
  rw [funcComboEvenMinus_kacSlash_ST2S hK hKodd (-j + (K + 3)), sum_Ioo_neg_shift hK hKodd j]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  exact shifted_ST2S_kernel_swap hK hKodd hk.2 _ _

/-- Remark 5.6 2(i) (`note:2025-724e`): shifted `ST2S` transformation of `funcComboOddPlus`
at `-j + (K + 3)` for odd `j`. -/
theorem funcComboOddPlus_shifted_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {j : ℤ} (hjodd : Odd j) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (funcComboOddPlus K (-j + (K + 3))) τ z t =
      (-I * kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) *
              funcComboOddPlus K (-(k : ℤ) + (K + 3)) τ z t +
              funcComboOddMinus K (-(k : ℤ) + (K + 3)) τ z t) := by
  have hjodd' : Odd (-j + (K + 3)) := by
    obtain ⟨r, rfl⟩ := hKodd; obtain ⟨q, rfl⟩ := hjodd; exact ⟨r - q + 1, by ring⟩
  rw [funcComboOddPlus_kacSlash_ST2S hK hKodd hjodd', sum_Ioo_neg_shift hK hKodd j]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  exact shifted_ST2S_kernel_swap hK hKodd hk.2 _ _

/-- Remark 5.6 2(ii) (`note:2025-724e`): shifted `ST2S` transformation of `funcComboOddMinus`
at `-j + (K + 3)` for odd `j`. -/
theorem funcComboOddMinus_shifted_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {j : ℤ} (hjodd : Odd j) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (funcComboOddMinus K (-j + (K + 3))) τ z t =
      (-I * kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) *
        ∑ k ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
            ((-1 : ℂ) ^ ((j + (k : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) *
              funcComboOddMinus K (-(k : ℤ) + (K + 3)) τ z t +
              funcComboOddPlus K (-(k : ℤ) + (K + 3)) τ z t) := by
  have hjodd' : Odd (-j + (K + 3)) := by
    obtain ⟨r, rfl⟩ := hKodd; obtain ⟨q, rfl⟩ := hjodd; exact ⟨r - q + 1, by ring⟩
  rw [funcComboOddMinus_kacSlash_ST2S hK hKodd hjodd', sum_Ioo_neg_shift hK hKodd j]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  exact shifted_ST2S_kernel_swap hK hKodd hk.2 _ _

/-! ### 6. $T$-Transformations of the Four Canonical Combinations -/

private lemma even_add_level_half_iff {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K) (j : ℤ) :
    Even (j + ((2 * (K + 3).toNat : ℕ) : ℤ) / 2) ↔ Even j := by
  rw [level_two_mul_half_Z hK]
  obtain ⟨r, rfl⟩ := hKodd
  simp only [Int.even_iff]; omega

private lemma cexp_shifted_sq_T {K : ℤ} (hK : -1 ≤ K) (j : ℤ) :
    cexp (π * I * ((-j + (K + 3) : ℤ) : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) =
      cexp (π * I * (j : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        cexp (-π * I * (j : ℂ) / 2) * cexp (π * I * ((K : ℂ) + 3) / 4) := by
  have hM0 : (K : ℂ) + 3 ≠ 0 := by
    have hpos : (0 : ℤ) < K + 3 := by omega
    exact_mod_cast hpos.ne'
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hM0]; ring

/-- `T` modular transformation of `funcComboEvenPlus K j` for odd `K ≥ -1`. -/
theorem funcComboEvenPlus_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (funcComboEvenPlus K j) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        (if Even j then funcComboEvenPlus K j τ z t else funcComboOddPlus K j τ z t) := by
  let m := 2 * (K + 3).toNat
  have hfun : funcComboEvenPlus K j =
      (fun τ z t ↦ funcF true j m τ z t - funcF true (-j) m τ z t) +
      (fun τ z t ↦ funcF false j m τ z t + funcF false (-j) m τ z t) := by
    ext τ' z' t'; rfl
  rw [hfun, kacSlash_add]
  simp only [Pi.add_apply]
  rw [funcF_sub_neg_kacSlash_T (level_two_mul_pos hK) (level_two_mul_even K) true j,
    funcF_add_neg_kacSlash_T (level_two_mul_pos hK) (level_two_mul_even K) false j]
  have h2m : 2 * (m : ℂ) = 4 * ((K : ℂ) + 3) := by rw [level_two_mul_cast_C hK]; ring
  rw [h2m]
  simp only [even_add_level_half_iff hK hKodd j]
  by_cases hj : Even j
  · simp only [hj, ↓reduceIte, m]; ring
  · simp only [hj, ↓reduceIte, Bool.not_true, Bool.not_false, funcComboOddPlus_apply]; ring

/-- `T` modular transformation of `funcComboEvenMinus K j` for odd `K ≥ -1`. -/
theorem funcComboEvenMinus_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (funcComboEvenMinus K j) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        (if Even j then funcComboEvenMinus K j τ z t else -funcComboOddMinus K j τ z t) := by
  let m := 2 * (K + 3).toNat
  have hfun : funcComboEvenMinus K j =
      (fun τ z t ↦ funcF true j m τ z t - funcF true (-j) m τ z t) -
      (fun τ z t ↦ funcF false j m τ z t + funcF false (-j) m τ z t) := by
    ext τ' z' t'; rfl
  rw [hfun, kacSlash_sub]
  simp only [Pi.sub_apply]
  rw [funcF_sub_neg_kacSlash_T (level_two_mul_pos hK) (level_two_mul_even K) true j,
    funcF_add_neg_kacSlash_T (level_two_mul_pos hK) (level_two_mul_even K) false j]
  have h2m : 2 * (m : ℂ) = 4 * ((K : ℂ) + 3) := by rw [level_two_mul_cast_C hK]; ring
  rw [h2m]
  simp only [even_add_level_half_iff hK hKodd j]
  by_cases hj : Even j
  · simp only [hj, ↓reduceIte, m]; ring
  · simp only [hj, ↓reduceIte, Bool.not_true, Bool.not_false, funcComboOddMinus_apply]; ring

/-- `T` modular transformation of `funcComboOddPlus K j` for odd `K ≥ -1`. -/
theorem funcComboOddPlus_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (funcComboOddPlus K j) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        (if Even j then funcComboOddPlus K j τ z t else funcComboEvenPlus K j τ z t) := by
  let m := 2 * (K + 3).toNat
  have hfun : funcComboOddPlus K j =
      (fun τ z t ↦ funcF true j m τ z t + funcF true (-j) m τ z t) +
      (fun τ z t ↦ funcF false j m τ z t - funcF false (-j) m τ z t) := by
    ext τ' z' t'; rfl
  rw [hfun, kacSlash_add]
  simp only [Pi.add_apply]
  rw [funcF_add_neg_kacSlash_T (level_two_mul_pos hK) (level_two_mul_even K) true j,
    funcF_sub_neg_kacSlash_T (level_two_mul_pos hK) (level_two_mul_even K) false j]
  have h2m : 2 * (m : ℂ) = 4 * ((K : ℂ) + 3) := by rw [level_two_mul_cast_C hK]; ring
  rw [h2m]
  simp only [even_add_level_half_iff hK hKodd j]
  by_cases hj : Even j
  · simp only [hj, ↓reduceIte, m]; ring
  · simp only [hj, ↓reduceIte, Bool.not_true, Bool.not_false, funcComboEvenPlus_apply]; ring

/-- `T` modular transformation of `funcComboOddMinus K j` for odd `K ≥ -1`. -/
theorem funcComboOddMinus_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (funcComboOddMinus K j) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        (if Even j then funcComboOddMinus K j τ z t else -funcComboEvenMinus K j τ z t) := by
  let m := 2 * (K + 3).toNat
  have hfun : funcComboOddMinus K j =
      (fun τ z t ↦ funcF true j m τ z t + funcF true (-j) m τ z t) -
      (fun τ z t ↦ funcF false j m τ z t - funcF false (-j) m τ z t) := by
    ext τ' z' t'; rfl
  rw [hfun, kacSlash_sub]
  simp only [Pi.sub_apply]
  rw [funcF_add_neg_kacSlash_T (level_two_mul_pos hK) (level_two_mul_even K) true j,
    funcF_sub_neg_kacSlash_T (level_two_mul_pos hK) (level_two_mul_even K) false j]
  have h2m : 2 * (m : ℂ) = 4 * ((K : ℂ) + 3) := by rw [level_two_mul_cast_C hK]; ring
  rw [h2m]
  simp only [even_add_level_half_iff hK hKodd j]
  by_cases hj : Even j
  · simp only [hj, ↓reduceIte, m]; ring
  · simp only [hj, ↓reduceIte, Bool.not_true, Bool.not_false, funcComboEvenMinus_apply]; ring

private lemma even_neg_add_three_iff {K : ℤ} (hKodd : Odd K) (j : ℤ) :
    Even (-j + (K + 3)) ↔ Even j := by
  obtain ⟨r, rfl⟩ := hKodd
  simp only [Int.even_iff]; omega

/-- Shifted `T` modular transformation of `funcComboEvenPlus K (-j + (K + 3))`. -/
theorem funcComboEvenPlus_shifted_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
        (funcComboEvenPlus K (-j + (K + 3))) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        cexp (-π * I * (j : ℂ) / 2) * cexp (π * I * ((K : ℂ) + 3) / 4) *
        (if Even j then funcComboEvenPlus K (-j + (K + 3)) τ z t
          else funcComboOddPlus K (-j + (K + 3)) τ z t) := by
  rw [funcComboEvenPlus_kacSlash_T hK hKodd (-j + (K + 3)), cexp_shifted_sq_T hK j]
  simp only [even_neg_add_three_iff hKodd j]

/-- Shifted `T` modular transformation of `funcComboEvenMinus K (-j + (K + 3))`. -/
theorem funcComboEvenMinus_shifted_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
        (funcComboEvenMinus K (-j + (K + 3))) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        cexp (-π * I * (j : ℂ) / 2) * cexp (π * I * ((K : ℂ) + 3) / 4) *
        (if Even j then funcComboEvenMinus K (-j + (K + 3)) τ z t
          else -funcComboOddMinus K (-j + (K + 3)) τ z t) := by
  rw [funcComboEvenMinus_kacSlash_T hK hKodd (-j + (K + 3)), cexp_shifted_sq_T hK j]
  simp only [even_neg_add_three_iff hKodd j]

/-- Shifted `T` modular transformation of `funcComboOddPlus K (-j + (K + 3))`. -/
theorem funcComboOddPlus_shifted_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
        (funcComboOddPlus K (-j + (K + 3))) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        cexp (-π * I * (j : ℂ) / 2) * cexp (π * I * ((K : ℂ) + 3) / 4) *
        (if Even j then funcComboOddPlus K (-j + (K + 3)) τ z t
          else funcComboEvenPlus K (-j + (K + 3)) τ z t) := by
  rw [funcComboOddPlus_kacSlash_T hK hKodd (-j + (K + 3)), cexp_shifted_sq_T hK j]
  simp only [even_neg_add_three_iff hKodd j]

/-- Shifted `T` modular transformation of `funcComboOddMinus K (-j + (K + 3))`. -/
theorem funcComboOddMinus_shifted_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T
        (funcComboOddMinus K (-j + (K + 3))) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        cexp (-π * I * (j : ℂ) / 2) * cexp (π * I * ((K : ℂ) + 3) / 4) *
        (if Even j then funcComboOddMinus K (-j + (K + 3)) τ z t
          else -funcComboEvenMinus K (-j + (K + 3)) τ z t) := by
  rw [funcComboOddMinus_kacSlash_T hK hKodd (-j + (K + 3)), cexp_shifted_sq_T hK j]
  simp only [even_neg_add_three_iff hKodd j]

end Papers.arxiv_2512_10556

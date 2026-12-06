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

public import Papers.arxiv_2512_10556.AdmissibleNumerator
public import Papers.arxiv_2512_10556.FunctionsF

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimal Quantum Hamiltonian Reduction Numerators (Propositions 5.1–5.3 & Remark 5.3)

This module formalizes Section 5.2 (Propositions 5.1, 5.2, Remark 5.3, and Proposition 5.3) of
Minoru Wakimoto (`arXiv:2512.10556`), computing the minimal quantum Hamiltonian reduction
numerators of non-principal and non-coprincipal admissible $C_2^{(1)}$-modules at integer level
$K \ge -1$ (for the minimal $\mathfrak{sl}_2$-triple with $x = \frac{1}{2}\theta$, $H = z\alpha_2$)
and proving their exact $S T^2 S$ and $T$ modular transformation formulas for odd $K \ge -1$, odd
$n_1$, and even $n_2$.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2512_10556

open Complex Real
open UpperHalfPlane hiding I
open ModularForm hiding eta
open scoped MatrixGroups

/-! ### 1. Minimal QHR Numerator Definitions and Slash Factorization -/

/-- Covariant minimal QHR numerator `(R^{(+)} · ch^{(+)} H(Λ^{[K]}_{n₁,n₂}))(τ, z α₂, t)`
(`paper:eqn:2025-1105b1`) evaluated at `H - τ x = (-z - τ/2) α₁ + (z - τ/2) (α₁ + α₂)` and
`t + |x|² τ / 2 = t + τ/4`. -/
def c2MinQHRNumPlus (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  c2WeylNumerator K n₁ n₂ τ ![-z - (τ : ℂ) / 2, z - (τ : ℂ) / 2] (t + (τ : ℂ) / 4)

/-- Definitional expansion of `c2MinQHRNumPlus`. -/
theorem c2MinQHRNumPlus_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2MinQHRNumPlus K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2WeylNumerator K n₁ n₂ τ ![-z - (τ : ℂ) / 2, z - (τ : ℂ) / 2] (t + (τ : ℂ) / 4) := by rfl

/-- Pointwise evaluation of `c2MinQHRNumPlus`. -/
@[simp] theorem c2MinQHRNumPlus_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumPlus K n₁ n₂ τ z t =
      c2WeylNumerator K n₁ n₂ τ ![-z - (τ : ℂ) / 2, z - (τ : ℂ) / 2] (t + (τ : ℂ) / 4) := by rfl

/-- Covariant minimal QHR twisted numerator `(R^{(-)} · ch^{(-)} H(Λ^{[K]}_{n₁,n₂}))(τ, z α₂, t)`
(`paper:eqn:2025-1105b2`) evaluated at `H - τ x + x = (-z + 1/2 - τ/2) α₁ + (z + 1/2 - τ/2) (α₁+α₂)`
and `t + τ/4`. -/
def c2MinQHRNumMinus (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  c2WeylNumerator K n₁ n₂ τ
    ![-z + 1 / 2 - (τ : ℂ) / 2, z + 1 / 2 - (τ : ℂ) / 2] (t + (τ : ℂ) / 4)

/-- Definitional expansion of `c2MinQHRNumMinus`. -/
theorem c2MinQHRNumMinus_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2MinQHRNumMinus K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2WeylNumerator K n₁ n₂ τ
        ![-z + 1 / 2 - (τ : ℂ) / 2, z + 1 / 2 - (τ : ℂ) / 2] (t + (τ : ℂ) / 4) := by rfl

/-- Pointwise evaluation of `c2MinQHRNumMinus`. -/
@[simp] theorem c2MinQHRNumMinus_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumMinus K n₁ n₂ τ z t =
      c2WeylNumerator K n₁ n₂ τ
        ![-z + 1 / 2 - (τ : ℂ) / 2, z + 1 / 2 - (τ : ℂ) / 2] (t + (τ : ℂ) / 4) := by rfl

/-- Covariant minimal QHR Ramond-sector numerator (`paper:eqn:2025-1105b3`) evaluated at
`H = z α₂ = -z α₁ + z (α₁ + α₂)`. -/
def c2MinQHRNumStar (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  c2WeylNumerator K n₁ n₂ τ ![-z, z] t

/-- Definitional expansion of `c2MinQHRNumStar`. -/
theorem c2MinQHRNumStar_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2MinQHRNumStar K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2WeylNumerator K n₁ n₂ τ ![-z, z] t := by rfl

/-- Pointwise evaluation of `c2MinQHRNumStar`. -/
@[simp] theorem c2MinQHRNumStar_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumStar K n₁ n₂ τ z t = c2WeylNumerator K n₁ n₂ τ ![-z, z] t := by rfl

/-- Printed (`2t`-rescaled) minimal QHR numerator `(R^{(+)} · ch^{(+)})` from eq.
(`eqn:2025-720b1`). -/
def c2MinPrintedQHRNumPlus (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  c2WeylNumerator K n₁ n₂ τ ![-z - (τ : ℂ) / 2, z - (τ : ℂ) / 2] (2 * t + (τ : ℂ) / 4)

/-- Definitional expansion of `c2MinPrintedQHRNumPlus`. -/
theorem c2MinPrintedQHRNumPlus_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2MinPrintedQHRNumPlus K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2WeylNumerator K n₁ n₂ τ
        ![-z - (τ : ℂ) / 2, z - (τ : ℂ) / 2] (2 * t + (τ : ℂ) / 4) := by rfl

/-- Pointwise evaluation of `c2MinPrintedQHRNumPlus`. -/
@[simp] theorem c2MinPrintedQHRNumPlus_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRNumPlus K n₁ n₂ τ z t =
      c2WeylNumerator K n₁ n₂ τ
        ![-z - (τ : ℂ) / 2, z - (τ : ℂ) / 2] (2 * t + (τ : ℂ) / 4) := by rfl

/-- Printed (`2t`-rescaled) minimal QHR twisted numerator `(R^{(-)} · ch^{(-)})` from eq.
(`eqn:2025-720b2`). -/
def c2MinPrintedQHRNumMinus (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  c2WeylNumerator K n₁ n₂ τ
    ![-z + 1 / 2 - (τ : ℂ) / 2, z + 1 / 2 - (τ : ℂ) / 2] (2 * t + (τ : ℂ) / 4)

/-- Definitional expansion of `c2MinPrintedQHRNumMinus`. -/
theorem c2MinPrintedQHRNumMinus_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2MinPrintedQHRNumMinus K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2WeylNumerator K n₁ n₂ τ
        ![-z + 1 / 2 - (τ : ℂ) / 2, z + 1 / 2 - (τ : ℂ) / 2] (2 * t + (τ : ℂ) / 4) := by rfl

/-- Pointwise evaluation of `c2MinPrintedQHRNumMinus`. -/
@[simp] theorem c2MinPrintedQHRNumMinus_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRNumMinus K n₁ n₂ τ z t =
      c2WeylNumerator K n₁ n₂ τ
        ![-z + 1 / 2 - (τ : ℂ) / 2, z + 1 / 2 - (τ : ℂ) / 2] (2 * t + (τ : ℂ) / 4) := by rfl

/-- Rescaling relation between printed and covariant minimal QHR `+`-numerators. -/
theorem c2MinPrintedQHRNumPlus_eq_cov (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRNumPlus K n₁ n₂ τ z t = c2MinQHRNumPlus K n₁ n₂ τ z (2 * t) := by rfl

/-- Inverse rescaling relation for the covariant minimal QHR `+`-numerator. -/
theorem c2MinQHRNumPlus_eq_printed (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumPlus K n₁ n₂ τ z t = c2MinPrintedQHRNumPlus K n₁ n₂ τ z (t / 2) := by
  simp only [c2MinQHRNumPlus_apply, c2MinPrintedQHRNumPlus_apply]
  congr 1; ring

/-- Rescaling relation between printed and covariant minimal QHR `-`-numerators. -/
theorem c2MinPrintedQHRNumMinus_eq_cov (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRNumMinus K n₁ n₂ τ z t = c2MinQHRNumMinus K n₁ n₂ τ z (2 * t) := by rfl

/-- Inverse rescaling relation for the covariant minimal QHR `-`-numerator. -/
theorem c2MinQHRNumMinus_eq_printed (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumMinus K n₁ n₂ τ z t = c2MinPrintedQHRNumMinus K n₁ n₂ τ z (t / 2) := by
  simp only [c2MinQHRNumMinus_apply, c2MinPrintedQHRNumMinus_apply]
  congr 1; ring

private lemma c2Inner_admissibleWeight_add_ρ_half_θ (K : ℚ) (n₁ n₂ : ℕ) :
    c2Inner (admissibleWeight K n₁ n₂ + ρ) ((1 / 2 : ℂ) • θ) =
      ((n₁ : ℂ) + (n₂ : ℂ)) / 4 := by
  rw [admissibleWeight_add_ρ, θ_eq, ← α₁₂_def, α₁₂_eq, Λ₀_def, α₁_def, c2Inner_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.smul_apply, Pi.add_apply,
    Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Second equality of (`paper:eqn:2025-1105b2`): shifting `+x` to `-x` multiplies
`c2MinQHRNumMinus` by `exp(4πi (Λ^{[K]}_{n₁,n₂} + ρ | x))`. -/
theorem c2MinQHRNumMinus_eq_sub_x {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumMinus K n₁ n₂ τ z t =
      cexp (4 * π * I * c2Inner (admissibleWeight (K : ℚ) n₁ n₂ + ρ) ((1 / 2 : ℂ) • θ)) *
        c2WeylNumerator K n₁ n₂ τ
          ![-z - 1 / 2 - (τ : ℂ) / 2, z - 1 / 2 - (τ : ℂ) / 2] (t + (τ : ℂ) / 4) := by
  set m : ℕ := 2 * (K + 3).toNat
  have hm : 0 < m := by omega
  have hshift : ∀ (n : ℕ) (w : ℂ),
      kacTheta (n : ℤ) m τ (w + 1) - kacTheta (-(n : ℤ)) m τ (w + 1) =
        cexp (π * I * (n : ℂ)) * (kacTheta (n : ℤ) m τ w - kacTheta (-(n : ℤ)) m τ w) := by
    intro n w
    have h1 := kacTheta_z_add hm (n : ℤ) (m : ℤ) τ w 1 (by simp)
    have h2 := kacTheta_z_add hm (-(n : ℤ)) (m : ℤ) τ w 1 (by simp)
    have hsign : cexp (π * I * ((-(n : ℤ) : ℤ) : ℂ) * 1) = cexp (π * I * (n : ℂ)) := by
      have hdiff : π * I * ((-(n : ℤ) : ℤ) : ℂ) * 1 =
          π * I * (n : ℂ) + ((-(n : ℤ) : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1, h2, hsign, Int.cast_natCast, mul_one, ← mul_sub]
  rw [c2MinQHRNumMinus_apply, c2WeylNumerator_eq_kacTheta hK, c2WeylNumerator_eq_kacTheta hK,
    c2Inner_admissibleWeight_add_ρ_half_θ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hw0 : -z + 1 / 2 - (τ : ℂ) / 2 = (-z - 1 / 2 - (τ : ℂ) / 2) + 1 := by ring
  have hw1 : z + 1 / 2 - (τ : ℂ) / 2 = (z - 1 / 2 - (τ : ℂ) / 2) + 1 := by ring
  rw [hw0, hw1, hshift n₁, hshift n₂]
  have hexp : cexp (4 * π * I * (((n₁ : ℂ) + (n₂ : ℂ)) / 4)) =
      cexp (π * I * (n₁ : ℂ)) * cexp (π * I * (n₂ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Weight-`2` quadratic-form `2 w²` slash factorization for products evaluated at `t / 2`. -/
theorem kacSlash_two_two_mul_sq_half_t (A : SL(2, ℤ)) (F₁ F₂ : ℍ → ℂ → ℂ → ℂ)
    (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) A (fun τ z t ↦ F₁ τ z (t / 2) * F₂ τ z (t / 2)) τ z t =
      kacSlash 1 (fun w : ℂ ↦ w ^ 2) A F₁ τ z (t / 2) *
        kacSlash 1 (fun w : ℂ ↦ w ^ 2) A F₂ τ z (t / 2) := by
  simp only [kacSlash_apply, smul_eq_mul]
  have ht : (t - (A 1 0 : ℂ) * (2 * z ^ 2) / (2 * denom A τ)) / 2 =
      t / 2 - (A 1 0 : ℂ) * z ^ 2 / (2 * denom A τ) := by ring
  have hlog : cexp (-(2 / 2 : ℂ) * Complex.log (denom A τ)) =
      cexp (-(1 / 2 : ℂ) * Complex.log (denom A τ)) *
        cexp (-(1 / 2 : ℂ) * Complex.log (denom A τ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [ht, hlog]; ring

/-! ### 2. Proposition 5.1 (`prop:2025-720a`) -/

private lemma level_pos {K : ℤ} (hK : -1 ≤ K) : 0 < 2 * (K + 3).toNat := by omega

private lemma level_even (K : ℤ) : Even (2 * (K + 3).toNat) := ⟨(K + 3).toNat, by omega⟩

private lemma level_cast_Z {K : ℤ} (hK : -1 ≤ K) :
    ((2 * (K + 3).toNat : ℕ) : ℤ) = 2 * (K + 3) := by omega

private lemma level_cast_C {K : ℤ} (hK : -1 ≤ K) :
    ((2 * (K + 3).toNat : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) := by
  exact_mod_cast level_cast_Z hK

private lemma extendedKacTheta_shift_sub_half_tau {K : ℤ} (hK : -1 ≤ K) (j : ℤ)
    (τ : ℍ) (w s : ℂ) :
    extendedKacTheta j (2 * (K + 3).toNat) τ (w - (τ : ℂ) / 2) s =
      cexp (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * w) *
        extendedKacTheta (j - (K + 3)) (2 * (K + 3).toNat) τ w s := by
  have hm := level_pos hK
  have hmC := level_cast_C hK
  have hc : (-1 / 2 : ℂ) * ((2 * (K + 3).toNat : ℕ) : ℂ) = ((-(K + 3) : ℤ) : ℂ) := by
    rw [hmC]; push_cast; ring
  have h := extendedKacTheta_z_add_mul_tau hm j (-(K + 3)) τ w s (-1 / 2) hc
  have hw : w - (τ : ℂ) / 2 = w + (-1 / 2 : ℂ) * (τ : ℂ) := by ring
  rw [hw, h]
  congr 2; rw [hmC]; ring

private lemma extendedKacTheta_shift_add_half_sub_half_tau {K : ℤ} (hK : -1 ≤ K) (j : ℤ)
    (τ : ℍ) (w s : ℂ) :
    extendedKacTheta j (2 * (K + 3).toNat) τ (w + 1 / 2 - (τ : ℂ) / 2) s =
      cexp (π * I * (j : ℂ) / 2) *
        cexp (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * w) *
        extendedKacTheta (j - (K + 3)) (2 * (K + 3).toNat) τ w s := by
  have hm := level_pos hK
  have hmC := level_cast_C hK
  have hc : (1 / 2 : ℂ) * ((2 * (K + 3).toNat : ℕ) : ℂ) = ((K + 3 : ℤ) : ℂ) := by
    rw [hmC]; push_cast; ring
  have hw : w + 1 / 2 - (τ : ℂ) / 2 = (w - (τ : ℂ) / 2) + (1 / 2 : ℂ) := by ring
  rw [hw, extendedKacTheta_z_add hm j (K + 3) τ (w - (τ : ℂ) / 2) s (1 / 2) hc,
    extendedKacTheta_shift_sub_half_tau hK j τ w s]
  have h1 : π * I * (j : ℂ) * (1 / 2 : ℂ) = π * I * (j : ℂ) / 2 := by ring
  rw [h1]; ring

/-- Proposition 5.1(1) (`prop:2025-720a`): extended Kac theta factorization of `c2MinQHRNumPlus`
at integer level `K ≥ -1` (carrying the exact leading `-` sign derived in the proof). -/
theorem c2MinQHRNumPlus_eq_extendedKacTheta {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ)
    (τ : ℍ) (z t : ℂ) :
    let m := 2 * (K + 3).toNat
    c2MinQHRNumPlus K n₁ n₂ τ z t =
      -(extendedKacTheta ((n₁ : ℤ) + (K + 3)) m τ z (t / 2) -
          extendedKacTheta (-(n₁ : ℤ) + (K + 3)) m τ z (t / 2)) *
        (extendedKacTheta ((n₂ : ℤ) - (K + 3)) m τ z (t / 2) -
          extendedKacTheta (-(n₂ : ℤ) - (K + 3)) m τ z (t / 2)) := by
  intro m
  have hmC : (m : ℂ) = 2 * ((K : ℂ) + 3) := level_cast_C hK
  rw [c2MinQHRNumPlus_apply, c2WeylNumerator_eq_kacTheta hK]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hbase :
      cexp (2 * π * I * ((K : ℂ) + 3) * (t + (τ : ℂ) / 4)) *
          (kacTheta (n₁ : ℤ) m τ (-z - (τ : ℂ) / 2) -
            kacTheta (-(n₁ : ℤ)) m τ (-z - (τ : ℂ) / 2)) *
          (kacTheta (n₂ : ℤ) m τ (z - (τ : ℂ) / 2) -
            kacTheta (-(n₂ : ℤ)) m τ (z - (τ : ℂ) / 2)) =
        cexp (π * I * ((K : ℂ) + 3) * (τ : ℂ) / 2) *
          (extendedKacTheta (n₁ : ℤ) m τ (-z - (τ : ℂ) / 2) (t / 2) -
            extendedKacTheta (-(n₁ : ℤ)) m τ (-z - (τ : ℂ) / 2) (t / 2)) *
          (extendedKacTheta (n₂ : ℤ) m τ (z - (τ : ℂ) / 2) (t / 2) -
            extendedKacTheta (-(n₂ : ℤ)) m τ (z - (τ : ℂ) / 2) (t / 2)) := by
    simp only [extendedKacTheta_apply]
    have ht : cexp (2 * π * I * ((K : ℂ) + 3) * (t + (τ : ℂ) / 4)) =
        cexp (π * I * ((K : ℂ) + 3) * (τ : ℂ) / 2) *
          cexp (π * I * (m : ℂ) * (t / 2)) * cexp (π * I * (m : ℂ) * (t / 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hmC]; ring
    rw [ht]; ring
  rw [hbase, extendedKacTheta_shift_sub_half_tau hK (n₁ : ℤ) τ (-z) (t / 2),
    extendedKacTheta_shift_sub_half_tau hK (-(n₁ : ℤ)) τ (-z) (t / 2),
    extendedKacTheta_shift_sub_half_tau hK (n₂ : ℤ) τ z (t / 2),
    extendedKacTheta_shift_sub_half_tau hK (-(n₂ : ℤ)) τ z (t / 2),
    extendedKacTheta_neg_z, extendedKacTheta_neg_z]
  have h1 : -((n₁ : ℤ) - (K + 3)) = -(n₁ : ℤ) + (K + 3) := by ring
  have h2 : -(-(n₁ : ℤ) - (K + 3)) = (n₁ : ℤ) + (K + 3) := by ring
  have hcancel :
      cexp (π * I * ((K : ℂ) + 3) * (τ : ℂ) / 2) *
        cexp (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * (-z)) *
        cexp (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * z) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : π * I * ((K : ℂ) + 3) * (τ : ℂ) / 2 +
        (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * (-z)) +
        (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * z) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [h1, h2]
  linear_combination
    (extendedKacTheta (-(n₁ : ℤ) + (K + 3)) m τ z (t / 2) -
        extendedKacTheta ((n₁ : ℤ) + (K + 3)) m τ z (t / 2)) *
      (extendedKacTheta ((n₂ : ℤ) - (K + 3)) m τ z (t / 2) -
        extendedKacTheta (-(n₂ : ℤ) - (K + 3)) m τ z (t / 2)) * hcancel

/-- Proposition 5.1(1) for the `2t`-rescaled printed numerator `c2MinPrintedQHRNumPlus`. -/
theorem c2MinPrintedQHRNumPlus_eq_extendedKacTheta {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ)
    (τ : ℍ) (z t : ℂ) :
    let m := 2 * (K + 3).toNat
    c2MinPrintedQHRNumPlus K n₁ n₂ τ z t =
      -(extendedKacTheta ((n₁ : ℤ) + (K + 3)) m τ z t -
          extendedKacTheta (-(n₁ : ℤ) + (K + 3)) m τ z t) *
        (extendedKacTheta ((n₂ : ℤ) - (K + 3)) m τ z t -
          extendedKacTheta (-(n₂ : ℤ) - (K + 3)) m τ z t) := by
  intro m
  rw [c2MinPrintedQHRNumPlus_eq_cov, c2MinQHRNumPlus_eq_extendedKacTheta hK,
    show 2 * t / 2 = t by ring]

/-- Proposition 5.1(2) (`prop:2025-720a`): extended Kac theta factorization of `c2MinQHRNumMinus`
at integer level `K ≥ -1`. -/
theorem c2MinQHRNumMinus_eq_extendedKacTheta {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ)
    (τ : ℍ) (z t : ℂ) :
    let m := 2 * (K + 3).toNat
    c2MinQHRNumMinus K n₁ n₂ τ z t =
      -cexp (π * I / 2 * ((n₂ : ℂ) - (n₁ : ℂ))) *
        (extendedKacTheta ((n₁ : ℤ) + (K + 3)) m τ z (t / 2) -
          cexp (π * I * (n₁ : ℂ)) * extendedKacTheta (-(n₁ : ℤ) + (K + 3)) m τ z (t / 2)) *
        (extendedKacTheta ((n₂ : ℤ) - (K + 3)) m τ z (t / 2) -
          cexp (-π * I * (n₂ : ℂ)) * extendedKacTheta (-(n₂ : ℤ) - (K + 3)) m τ z (t / 2)) := by
  intro m
  have hmC : (m : ℂ) = 2 * ((K : ℂ) + 3) := level_cast_C hK
  rw [c2MinQHRNumMinus_apply, c2WeylNumerator_eq_kacTheta hK]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hbase :
      cexp (2 * π * I * ((K : ℂ) + 3) * (t + (τ : ℂ) / 4)) *
          (kacTheta (n₁ : ℤ) m τ (-z + 1 / 2 - (τ : ℂ) / 2) -
            kacTheta (-(n₁ : ℤ)) m τ (-z + 1 / 2 - (τ : ℂ) / 2)) *
          (kacTheta (n₂ : ℤ) m τ (z + 1 / 2 - (τ : ℂ) / 2) -
            kacTheta (-(n₂ : ℤ)) m τ (z + 1 / 2 - (τ : ℂ) / 2)) =
        cexp (π * I * ((K : ℂ) + 3) * (τ : ℂ) / 2) *
          (extendedKacTheta (n₁ : ℤ) m τ (-z + 1 / 2 - (τ : ℂ) / 2) (t / 2) -
            extendedKacTheta (-(n₁ : ℤ)) m τ (-z + 1 / 2 - (τ : ℂ) / 2) (t / 2)) *
          (extendedKacTheta (n₂ : ℤ) m τ (z + 1 / 2 - (τ : ℂ) / 2) (t / 2) -
            extendedKacTheta (-(n₂ : ℤ)) m τ (z + 1 / 2 - (τ : ℂ) / 2) (t / 2)) := by
    simp only [extendedKacTheta_apply]
    have ht : cexp (2 * π * I * ((K : ℂ) + 3) * (t + (τ : ℂ) / 4)) =
        cexp (π * I * ((K : ℂ) + 3) * (τ : ℂ) / 2) *
          cexp (π * I * (m : ℂ) * (t / 2)) * cexp (π * I * (m : ℂ) * (t / 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hmC]; ring
    rw [ht]; ring
  rw [hbase, extendedKacTheta_shift_add_half_sub_half_tau hK (n₁ : ℤ) τ (-z) (t / 2),
    extendedKacTheta_shift_add_half_sub_half_tau hK (-(n₁ : ℤ)) τ (-z) (t / 2),
    extendedKacTheta_shift_add_half_sub_half_tau hK (n₂ : ℤ) τ z (t / 2),
    extendedKacTheta_shift_add_half_sub_half_tau hK (-(n₂ : ℤ)) τ z (t / 2),
    extendedKacTheta_neg_z, extendedKacTheta_neg_z]
  have h1 : -((n₁ : ℤ) - (K + 3)) = -(n₁ : ℤ) + (K + 3) := by ring
  have h2 : -(-(n₁ : ℤ) - (K + 3)) = (n₁ : ℤ) + (K + 3) := by ring
  have hcancel :
      cexp (π * I * ((K : ℂ) + 3) * (τ : ℂ) / 2) *
        cexp (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * (-z)) *
        cexp (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * z) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : π * I * ((K : ℂ) + 3) * (τ : ℂ) / 2 +
        (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * (-z)) +
        (-π * I * ((K : ℂ) + 3) * (τ : ℂ) / 4 + π * I * ((K : ℂ) + 3) * z) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have he1 : cexp (π * I * (n₁ : ℂ) / 2) =
      cexp (π * I * -(n₁ : ℂ) / 2) * cexp (π * I * (n₁ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : cexp (π * I * -(n₂ : ℂ) / 2) =
      cexp (π * I * (n₂ : ℂ) / 2) * cexp (-π * I * (n₂ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he3 : cexp (π * I * -(n₁ : ℂ) / 2) * cexp (π * I * (n₂ : ℂ) / 2) =
      cexp (π * I / 2 * ((n₂ : ℂ) - (n₁ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1, h2]
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [he1, he2]
  linear_combination
    -(cexp (π * I * -(n₁ : ℂ) / 2) *
        (extendedKacTheta ((n₁ : ℤ) + (K + 3)) m τ z (t / 2) -
          cexp (π * I * (n₁ : ℂ)) * extendedKacTheta (-(n₁ : ℤ) + (K + 3)) m τ z (t / 2)) *
        (cexp (π * I * (n₂ : ℂ) / 2) *
          (extendedKacTheta ((n₂ : ℤ) - (K + 3)) m τ z (t / 2) -
            cexp (-π * I * (n₂ : ℂ)) * extendedKacTheta (-(n₂ : ℤ) - (K + 3)) m τ z (t / 2)))) *
      hcancel -
    (extendedKacTheta ((n₁ : ℤ) + (K + 3)) m τ z (t / 2) -
        cexp (π * I * (n₁ : ℂ)) * extendedKacTheta (-(n₁ : ℤ) + (K + 3)) m τ z (t / 2)) *
      (extendedKacTheta ((n₂ : ℤ) - (K + 3)) m τ z (t / 2) -
        cexp (-π * I * (n₂ : ℂ)) * extendedKacTheta (-(n₂ : ℤ) - (K + 3)) m τ z (t / 2)) * he3

/-- Proposition 5.1(2) for the `2t`-rescaled printed numerator `c2MinPrintedQHRNumMinus`. -/
theorem c2MinPrintedQHRNumMinus_eq_extendedKacTheta {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ)
    (τ : ℍ) (z t : ℂ) :
    let m := 2 * (K + 3).toNat
    c2MinPrintedQHRNumMinus K n₁ n₂ τ z t =
      -cexp (π * I / 2 * ((n₂ : ℂ) - (n₁ : ℂ))) *
        (extendedKacTheta ((n₁ : ℤ) + (K + 3)) m τ z t -
          cexp (π * I * (n₁ : ℂ)) * extendedKacTheta (-(n₁ : ℤ) + (K + 3)) m τ z t) *
        (extendedKacTheta ((n₂ : ℤ) - (K + 3)) m τ z t -
          cexp (-π * I * (n₂ : ℂ)) * extendedKacTheta (-(n₂ : ℤ) - (K + 3)) m τ z t) := by
  intro m
  rw [c2MinPrintedQHRNumMinus_eq_cov, c2MinQHRNumMinus_eq_extendedKacTheta hK,
    show 2 * t / 2 = t by ring]

/-! ### 3. Proposition 5.2 (`paper:prop:2025-1105b`) & Remark 5.3 (`note:2025-1020b`) -/

private lemma funcF_shifted_expand {K : ℤ} (hK : -1 ≤ K) (s : Bool) (n : ℕ) (τ : ℍ) (z t : ℂ) :
    funcF s (-(n : ℤ) + (K + 3)) (2 * (K + 3).toNat) τ z t =
      extendedKacTheta (-(n : ℤ) + (K + 3)) (2 * (K + 3).toNat) τ z t +
        (if s then (1 : ℂ) else -1) *
          extendedKacTheta (-(n : ℤ) - (K + 3)) (2 * (K + 3).toNat) τ z t := by
  have hmZ := level_cast_Z hK
  have h1 : -(n : ℤ) + (K + 3) + ((2 * (K + 3).toNat : ℕ) : ℤ) =
      (-(n : ℤ) - (K + 3)) + 2 * ((2 * (K + 3).toNat : ℕ) : ℤ) := by rw [hmZ]; ring
  rw [funcF_eq_add_sign_mul, h1, extendedKacTheta_add_two_mul]

private lemma funcF_neg_shifted_expand {K : ℤ} (hK : -1 ≤ K) (s : Bool) (n : ℕ)
    (τ : ℍ) (z t : ℂ) :
    funcF s (-(-(n : ℤ) + (K + 3))) (2 * (K + 3).toNat) τ z t =
      extendedKacTheta ((n : ℤ) - (K + 3)) (2 * (K + 3).toNat) τ z t +
        (if s then (1 : ℂ) else -1) *
          extendedKacTheta ((n : ℤ) + (K + 3)) (2 * (K + 3).toNat) τ z t := by
  have hmZ := level_cast_Z hK
  have h2 : -(-(n : ℤ) + (K + 3)) = (n : ℤ) - (K + 3) := by ring
  have h3 : -(-(n : ℤ) + (K + 3)) + ((2 * (K + 3).toNat : ℕ) : ℤ) = (n : ℤ) + (K + 3) := by
    rw [hmZ]; ring
  rw [funcF_eq_add_sign_mul, h3, h2]

private lemma funcComboEvenPlus_shifted_eq {K : ℤ} (hK : -1 ≤ K) (n : ℕ) (τ : ℍ) (z s : ℂ) :
    funcComboEvenPlus K (-(n : ℤ) + (K + 3)) τ z s =
      -2 * (extendedKacTheta ((n : ℤ) + (K + 3)) (2 * (K + 3).toNat) τ z s -
        extendedKacTheta (-(n : ℤ) + (K + 3)) (2 * (K + 3).toNat) τ z s) := by
  rw [funcComboEvenPlus_apply, funcF_shifted_expand hK true, funcF_neg_shifted_expand hK true,
    funcF_shifted_expand hK false, funcF_neg_shifted_expand hK false]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

private lemma funcComboEvenMinus_shifted_eq {K : ℤ} (hK : -1 ≤ K) (n : ℕ) (τ : ℍ) (z s : ℂ) :
    funcComboEvenMinus K (-(n : ℤ) + (K + 3)) τ z s =
      -2 * (extendedKacTheta ((n : ℤ) - (K + 3)) (2 * (K + 3).toNat) τ z s -
        extendedKacTheta (-(n : ℤ) - (K + 3)) (2 * (K + 3).toNat) τ z s) := by
  rw [funcComboEvenMinus_apply, funcF_shifted_expand hK true, funcF_neg_shifted_expand hK true,
    funcF_shifted_expand hK false, funcF_neg_shifted_expand hK false]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

private lemma funcComboOddPlus_shifted_eq {K : ℤ} (hK : -1 ≤ K) (n : ℕ) (τ : ℍ) (z s : ℂ) :
    funcComboOddPlus K (-(n : ℤ) + (K + 3)) τ z s =
      2 * (extendedKacTheta ((n : ℤ) + (K + 3)) (2 * (K + 3).toNat) τ z s +
        extendedKacTheta (-(n : ℤ) + (K + 3)) (2 * (K + 3).toNat) τ z s) := by
  rw [funcComboOddPlus_apply, funcF_shifted_expand hK true, funcF_neg_shifted_expand hK true,
    funcF_shifted_expand hK false, funcF_neg_shifted_expand hK false]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

private lemma funcComboEvenPlus_neg (K j : ℤ) (τ : ℍ) (z s : ℂ) :
    funcComboEvenPlus K (-j) τ z s = -funcComboEvenMinus K j τ z s := by
  simp only [funcComboEvenPlus_apply, funcComboEvenMinus_apply, neg_neg]; ring

private lemma funcComboEvenMinus_neg (K j : ℤ) (τ : ℍ) (z s : ℂ) :
    funcComboEvenMinus K (-j) τ z s = -funcComboEvenPlus K j τ z s := by
  simp only [funcComboEvenPlus_apply, funcComboEvenMinus_apply, neg_neg]; ring

private lemma funcComboOddPlus_neg (K j : ℤ) (τ : ℍ) (z s : ℂ) :
    funcComboOddPlus K (-j) τ z s = funcComboOddMinus K j τ z s := by
  simp only [funcComboOddPlus_apply, funcComboOddMinus_apply, neg_neg]; ring

private lemma reflect_shift_idx {K : ℤ} (hK : -1 ≤ K) {n : ℕ} (hn : n ≤ 2 * (K + 3).toNat) :
    -((2 * (K + 3).toNat - n : ℕ) : ℤ) + (K + 3) = -(-(n : ℤ) + (K + 3)) := by omega

private lemma cexp_int_mul_pi_I' (n : ℤ) : cexp ((n : ℂ) * (π * I)) = (-1 : ℂ) ^ n := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma cexp_nat_mul_pi_I (n : ℕ) : cexp (π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  have h : π * I * (n : ℂ) = ((n : ℤ) : ℂ) * (π * I) := by push_cast; ring
  rw [h, cexp_int_mul_pi_I', zpow_natCast]

private lemma cexp_neg_nat_mul_pi_I (n : ℕ) : cexp (-π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  have h : -π * I * (n : ℂ) = ((-(n : ℤ) : ℤ) : ℂ) * (π * I) := by push_cast; ring
  rw [h, cexp_int_mul_pi_I', zpow_neg, ← inv_zpow, inv_neg_one, zpow_natCast]

/-- Proposition 5.2(1)(i) (`eqn:2025-724b1`): `4 * c2MinQHRNumPlus` in terms of
`funcComboEvenPlus` and `funcComboEvenMinus`. -/
theorem four_mul_c2MinQHRNumPlus_eq {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    4 * c2MinQHRNumPlus K n₁ n₂ τ z t =
      -(funcComboEvenPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) := by
  rw [c2MinQHRNumPlus_eq_extendedKacTheta hK, funcComboEvenPlus_shifted_eq hK,
    funcComboEvenMinus_shifted_eq hK]; ring

/-- Proposition 5.2(1)(ii) (`eqn:2025-724b2`): left-reflected `4 * c2MinQHRNumPlus`. -/
theorem four_mul_c2MinQHRNumPlus_reflect_left {K : ℤ} (hK : -1 ≤ K) {n₁ : ℕ}
    (hn₁ : n₁ ≤ 2 * (K + 3).toNat) (n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    4 * c2MinQHRNumPlus K (2 * (K + 3).toNat - n₁) n₂ τ z t =
      funcComboEvenMinus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2) := by
  rw [four_mul_c2MinQHRNumPlus_eq hK, reflect_shift_idx hK hn₁, funcComboEvenPlus_neg]; ring

/-- Proposition 5.2(1)(iii) (`eqn:2025-724b3`): right-reflected `4 * c2MinQHRNumPlus`. -/
theorem four_mul_c2MinQHRNumPlus_reflect_right {K : ℤ} (hK : -1 ≤ K) (n₁ : ℕ) {n₂ : ℕ}
    (hn₂ : n₂ ≤ 2 * (K + 3).toNat) (τ : ℍ) (z t : ℂ) :
    4 * c2MinQHRNumPlus K n₁ (2 * (K + 3).toNat - n₂) τ z t =
      funcComboEvenPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenPlus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2) := by
  rw [four_mul_c2MinQHRNumPlus_eq hK, reflect_shift_idx hK hn₂, funcComboEvenMinus_neg]; ring

/-- Proposition 5.2(1)(iv) (`eqn:2025-724b4`): doubly-reflected `4 * c2MinQHRNumPlus`. -/
theorem four_mul_c2MinQHRNumPlus_reflect_both {K : ℤ} (hK : -1 ≤ K) {n₁ n₂ : ℕ}
    (hn₁ : n₁ ≤ 2 * (K + 3).toNat) (hn₂ : n₂ ≤ 2 * (K + 3).toNat) (τ : ℍ) (z t : ℂ) :
    4 * c2MinQHRNumPlus K (2 * (K + 3).toNat - n₁) (2 * (K + 3).toNat - n₂) τ z t =
      -(funcComboEvenMinus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenPlus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) := by
  rw [four_mul_c2MinQHRNumPlus_eq hK, reflect_shift_idx hK hn₁, reflect_shift_idx hK hn₂,
    funcComboEvenPlus_neg, funcComboEvenMinus_neg]; ring

/-- Proposition 5.2(2)(i) (`eqn:2025-724c1`): `4 * c2MinQHRNumMinus` for odd `n₁` and even `n₂`. -/
theorem four_mul_c2MinQHRNumMinus_eq {K : ℤ} (hK : -1 ≤ K) {n₁ n₂ : ℕ}
    (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    4 * c2MinQHRNumMinus K n₁ n₂ τ z t =
      -cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) *
        funcComboOddPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2) := by
  rw [c2MinQHRNumMinus_eq_extendedKacTheta hK, funcComboOddPlus_shifted_eq hK,
    funcComboEvenMinus_shifted_eq hK, cexp_nat_mul_pi_I, cexp_neg_nat_mul_pi_I,
    hn₁odd.neg_one_pow, hn₂even.neg_one_pow]
  have hphase : cexp (π * I / 2 * ((n₂ : ℂ) - (n₁ : ℂ))) =
      -cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) := by
    have hodd : Odd ((n₂ : ℤ) - (n₁ : ℤ)) := by
      obtain ⟨q₁, rfl⟩ := hn₁odd; obtain ⟨q₂, rfl⟩ := hn₂even
      exact ⟨(q₂ : ℤ) - (q₁ : ℤ) - 1, by push_cast; ring⟩
    have hdiff : π * I / 2 * ((n₂ : ℂ) - (n₁ : ℂ)) =
        π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ)) + (((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℂ) * (π * I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, cexp_int_mul_pi_I', hodd.neg_one_zpow]; ring
  rw [hphase]; ring

/-- Proposition 5.2(2)(ii) (`eqn:2025-724c2`): left-reflected `4 * c2MinQHRNumMinus`. -/
theorem four_mul_c2MinQHRNumMinus_reflect_left {K : ℤ} (hK : -1 ≤ K) {n₁ n₂ : ℕ}
    (hn₁ : n₁ ≤ 2 * (K + 3).toNat) (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    4 * c2MinQHRNumMinus K (2 * (K + 3).toNat - n₁) n₂ τ z t =
      (-1 : ℂ) ^ (K + 3) * cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) *
        funcComboOddMinus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2) := by
  have hn₁'odd : Odd (2 * (K + 3).toNat - n₁) := by
    obtain ⟨q, rfl⟩ := hn₁odd; exact ⟨(K + 3).toNat - q - 1, by omega⟩
  rw [four_mul_c2MinQHRNumMinus_eq hK hn₁'odd hn₂even, reflect_shift_idx hK hn₁,
    funcComboOddPlus_neg]
  have hphase : cexp (π * I / 2 * (((2 * (K + 3).toNat - n₁ : ℕ) : ℂ) - (n₂ : ℂ))) =
      -(-1 : ℂ) ^ (K + 3) * cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) := by
    have hcast : ((2 * (K + 3).toNat - n₁ : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) - (n₁ : ℂ) := by
      rw [Nat.cast_sub hn₁, level_cast_C hK]
    have hdiff : π * I / 2 * (((2 * (K + 3).toNat - n₁ : ℕ) : ℂ) - (n₂ : ℂ)) =
        π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ)) + ((K + 3 : ℤ) : ℂ) * (π * I) +
          ((-(n₁ : ℤ) : ℤ) : ℂ) * (π * I) := by
      rw [hcast]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_add, cexp_int_mul_pi_I', cexp_int_mul_pi_I',
      zpow_neg, ← inv_zpow, inv_neg_one, zpow_natCast, hn₁odd.neg_one_pow]; ring
  rw [hphase]; ring

/-- Proposition 5.2(2)(iii) (`eqn:2025-724c3`): right-reflected `4 * c2MinQHRNumMinus`. -/
theorem four_mul_c2MinQHRNumMinus_reflect_right {K : ℤ} (hK : -1 ≤ K) {n₁ n₂ : ℕ}
    (hn₂ : n₂ ≤ 2 * (K + 3).toNat) (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    4 * c2MinQHRNumMinus K n₁ (2 * (K + 3).toNat - n₂) τ z t =
      (-1 : ℂ) ^ (K + 3) * cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) *
        funcComboOddPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenPlus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2) := by
  have hn₂'even : Even (2 * (K + 3).toNat - n₂) := by
    obtain ⟨q, rfl⟩ := hn₂even; exact ⟨(K + 3).toNat - q, by omega⟩
  rw [four_mul_c2MinQHRNumMinus_eq hK hn₁odd hn₂'even, reflect_shift_idx hK hn₂,
    funcComboEvenMinus_neg]
  have hphase : cexp (π * I / 2 * ((n₁ : ℂ) - ((2 * (K + 3).toNat - n₂ : ℕ) : ℂ))) =
      (-1 : ℂ) ^ (K + 3) * cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) := by
    have hcast : ((2 * (K + 3).toNat - n₂ : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) - (n₂ : ℂ) := by
      rw [Nat.cast_sub hn₂, level_cast_C hK]
    have hdiff : π * I / 2 * ((n₁ : ℂ) - ((2 * (K + 3).toNat - n₂ : ℕ) : ℂ)) =
        π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ)) + ((-(K + 3) : ℤ) : ℂ) * (π * I) +
          ((n₂ : ℤ) : ℂ) * (π * I) := by
      rw [hcast]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_add, cexp_int_mul_pi_I', cexp_int_mul_pi_I',
      zpow_neg, ← inv_zpow, inv_neg_one, zpow_natCast, hn₂even.neg_one_pow]; ring
  rw [hphase]; ring

/-- Proposition 5.2(2)(iv) (`eqn:2025-724c4`): doubly-reflected `4 * c2MinQHRNumMinus`. -/
theorem four_mul_c2MinQHRNumMinus_reflect_both {K : ℤ} (hK : -1 ≤ K) {n₁ n₂ : ℕ}
    (hn₁ : n₁ ≤ 2 * (K + 3).toNat) (hn₂ : n₂ ≤ 2 * (K + 3).toNat)
    (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    4 * c2MinQHRNumMinus K (2 * (K + 3).toNat - n₁) (2 * (K + 3).toNat - n₂) τ z t =
      -(cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) *
        funcComboOddMinus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenPlus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) := by
  have hn₁'odd : Odd (2 * (K + 3).toNat - n₁) := by
    obtain ⟨q, rfl⟩ := hn₁odd; exact ⟨(K + 3).toNat - q - 1, by omega⟩
  have hn₂'even : Even (2 * (K + 3).toNat - n₂) := by
    obtain ⟨q, rfl⟩ := hn₂even; exact ⟨(K + 3).toNat - q, by omega⟩
  rw [four_mul_c2MinQHRNumMinus_eq hK hn₁'odd hn₂'even, reflect_shift_idx hK hn₁,
    reflect_shift_idx hK hn₂, funcComboOddPlus_neg, funcComboEvenMinus_neg]
  have hphase :
      cexp (π * I / 2 *
          (((2 * (K + 3).toNat - n₁ : ℕ) : ℂ) - ((2 * (K + 3).toNat - n₂ : ℕ) : ℂ))) =
        -cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) := by
    have hc1 : ((2 * (K + 3).toNat - n₁ : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) - (n₁ : ℂ) := by
      rw [Nat.cast_sub hn₁, level_cast_C hK]
    have hc2 : ((2 * (K + 3).toNat - n₂ : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) - (n₂ : ℂ) := by
      rw [Nat.cast_sub hn₂, level_cast_C hK]
    have hodd : Odd ((n₂ : ℤ) - (n₁ : ℤ)) := by
      obtain ⟨q₁, rfl⟩ := hn₁odd; obtain ⟨q₂, rfl⟩ := hn₂even
      exact ⟨(q₂ : ℤ) - (q₁ : ℤ) - 1, by push_cast; ring⟩
    have hdiff : π * I / 2 *
        (((2 * (K + 3).toNat - n₁ : ℕ) : ℂ) - ((2 * (K + 3).toNat - n₂ : ℕ) : ℂ)) =
        π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ)) + (((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℂ) * (π * I) := by
      rw [hc1, hc2]; push_cast; ring
    rw [hdiff, Complex.exp_add, cexp_int_mul_pi_I', hodd.neg_one_zpow]; ring
  rw [hphase]; ring

/-- Remark 5.3 (`note:2025-1020b`), `+` case: reflection-swap symmetry of `c2MinQHRNumPlus`. -/
theorem c2MinQHRNumPlus_swap_reflect {K : ℤ} (hK : -1 ≤ K) {n₁ n₂ : ℕ}
    (hn₁ : n₁ ≤ 2 * (K + 3).toNat) (hn₂ : n₂ ≤ 2 * (K + 3).toNat) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumPlus K (2 * (K + 3).toNat - n₂) (2 * (K + 3).toNat - n₁) τ z t =
      c2MinQHRNumPlus K n₁ n₂ τ z t := by
  have h1 := four_mul_c2MinQHRNumPlus_reflect_both hK hn₂ hn₁ τ z t
  have h2 := four_mul_c2MinQHRNumPlus_eq hK n₁ n₂ τ z t
  have h4 : (4 : ℂ) * c2MinQHRNumPlus K (2 * (K + 3).toNat - n₂) (2 * (K + 3).toNat - n₁) τ z t =
      (4 : ℂ) * c2MinQHRNumPlus K n₁ n₂ τ z t := by rw [h1, h2]; ring
  exact mul_left_cancel₀ (by norm_num) h4

/-- Remark 5.3 (`note:2025-1020b`), `-` case: reflection-swap antisymmetry of `c2MinQHRNumMinus`
when `n₁` and `n₂` have opposite parity. -/
theorem c2MinQHRNumMinus_swap_reflect {K : ℤ} (hK : -1 ≤ K) {n₁ n₂ : ℕ}
    (hn₁ : n₁ ≤ 2 * (K + 3).toNat) (hn₂ : n₂ ≤ 2 * (K + 3).toNat)
    (hpar : n₁ % 2 ≠ n₂ % 2) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumMinus K (2 * (K + 3).toNat - n₂) (2 * (K + 3).toNat - n₁) τ z t =
      -c2MinQHRNumMinus K n₁ n₂ τ z t := by
  set m : ℕ := 2 * (K + 3).toNat
  have hmZ : (m : ℤ) = 2 * (K + 3) := level_cast_Z hK
  have hc1 : ((m - n₁ : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) - (n₁ : ℂ) := by
    rw [Nat.cast_sub hn₁, level_cast_C hK]
  have hc2 : ((m - n₂ : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) - (n₂ : ℂ) := by
    rw [Nat.cast_sub hn₂, level_cast_C hK]
  rw [c2MinQHRNumMinus_eq_extendedKacTheta hK, c2MinQHRNumMinus_eq_extendedKacTheta hK]
  have hphase : ((m - n₁ : ℕ) : ℂ) - ((m - n₂ : ℕ) : ℂ) = (n₂ : ℂ) - (n₁ : ℂ) := by
    rw [hc1, hc2]; ring
  have ht1 : extendedKacTheta (((m - n₂ : ℕ) : ℤ) + (K + 3)) m τ z (t / 2) =
      extendedKacTheta (-(n₂ : ℤ) - (K + 3)) m τ z (t / 2) := by
    rw [show ((m - n₂ : ℕ) : ℤ) + (K + 3) = (-(n₂ : ℤ) - (K + 3)) + 2 * (m : ℤ) by omega,
      extendedKacTheta_add_two_mul]
  have ht2 : extendedKacTheta (-((m - n₂ : ℕ) : ℤ) + (K + 3)) m τ z (t / 2) =
      extendedKacTheta ((n₂ : ℤ) - (K + 3)) m τ z (t / 2) := by
    congr 1; omega
  have ht3 : extendedKacTheta (((m - n₁ : ℕ) : ℤ) - (K + 3)) m τ z (t / 2) =
      extendedKacTheta (-(n₁ : ℤ) + (K + 3)) m τ z (t / 2) := by
    congr 1; omega
  have ht4 : extendedKacTheta (-((m - n₁ : ℕ) : ℤ) - (K + 3)) m τ z (t / 2) =
      extendedKacTheta ((n₁ : ℤ) + (K + 3)) m τ z (t / 2) := by
    rw [← extendedKacTheta_add_two_mul (-((m - n₁ : ℕ) : ℤ) - (K + 3)) m]
    congr 1; omega
  have hm_ev : m % 2 = 0 := by omega
  have he1 : cexp (π * I * ((m - n₂ : ℕ) : ℂ)) = (-1 : ℂ) ^ n₂ := by
    rw [cexp_nat_mul_pi_I]
    rcases Nat.even_or_odd n₂ with h | h
    · have h' : Even (m - n₂) := Nat.even_iff.mpr (by rw [Nat.even_iff] at h; omega)
      rw [h.neg_one_pow, h'.neg_one_pow]
    · have h' : Odd (m - n₂) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at h; omega)
      rw [h.neg_one_pow, h'.neg_one_pow]
  have he2 : cexp (-π * I * ((m - n₁ : ℕ) : ℂ)) = (-1 : ℂ) ^ n₁ := by
    rw [cexp_neg_nat_mul_pi_I]
    rcases Nat.even_or_odd n₁ with h | h
    · have h' : Even (m - n₁) := Nat.even_iff.mpr (by rw [Nat.even_iff] at h; omega)
      rw [h.neg_one_pow, h'.neg_one_pow]
    · have h' : Odd (m - n₁) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at h; omega)
      rw [h.neg_one_pow, h'.neg_one_pow]
  rw [hphase, ht1, ht2, ht3, ht4, he1, he2, cexp_nat_mul_pi_I, cexp_neg_nat_mul_pi_I]
  rcases Nat.even_or_odd n₁ with h1 | h1 <;> rcases Nat.even_or_odd n₂ with h2 | h2
  · exfalso; rw [Nat.even_iff] at h1 h2; omega
  · rw [h1.neg_one_pow, h2.neg_one_pow]; ring
  · rw [h1.neg_one_pow, h2.neg_one_pow]; ring
  · exfalso; rw [Nat.odd_iff] at h1 h2; omega

/-! ### 4. Proposition 5.3 (`prop:2025-725a`): $S T^2 S$ and $T$ Transformations -/

private lemma sum_Ioo_reflect {m : ℕ} (heven : Even m) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k : ℕ, k < m → (P (m - k) ↔ P k)) (g : ℕ → ℂ) :
    ∑ k ∈ (Finset.Ioo 0 m).filter P, g k =
      ∑ k ∈ (Finset.Ioo 0 m).filter P, g (m - k) := by
  obtain ⟨r, rfl⟩ := heven
  refine Finset.sum_bij (fun k _ ↦ r + r - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk ⊢
    exact ⟨⟨by omega, by omega⟩, (hP k hk.1.2).mpr hk.2⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂; omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk
    refine ⟨r + r - k, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, (hP k hk.1.2).mpr hk.2⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk
    rw [Nat.sub_sub_self (by omega)]

private lemma cexp_reflect_ST2S_kernel {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {n k : ℕ} (hk : k ≤ 2 * (K + 3).toNat) (hpar : n % 2 = k % 2) :
    cexp (-π * I * ((n : ℂ) + ((2 * (K + 3).toNat - k : ℕ) : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) =
      cexp (-π * I * ((n : ℂ) - (k : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) *
        (-1 : ℂ) ^ (((n : ℤ) - (k : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) := by
  obtain ⟨r, rfl⟩ := hKodd
  have hr0 : (r : ℂ) + 2 ≠ 0 := by
    have hpos : (0 : ℤ) < r + 2 := by omega
    exact_mod_cast hpos.ne'
  have hcast : ((2 * (2 * r + 1 + 3).toNat - k : ℕ) : ℂ) =
      2 * (((2 * r + 1 : ℤ) : ℂ) + 3) - (k : ℂ) := by
    rw [Nat.cast_sub hk, level_cast_C hK]
  have hdiv : 2 * (((n : ℤ) - (k : ℤ)) / 2) = (n : ℤ) - (k : ℤ) := by omega
  have hdivC : (n : ℂ) - (k : ℂ) = 2 * ((((n : ℤ) - (k : ℤ)) / 2 : ℤ) : ℂ) := by
    exact_mod_cast hdiv.symm
  have hMdiv : (2 * r + 1 + 3) / 2 = r + 2 := by omega
  have hneg : ∀ q : ℤ, cexp (-(q : ℂ) * (π * I)) = (-1 : ℂ) ^ q := fun q ↦ by
    have hq : -(q : ℂ) * (π * I) = ((-q : ℤ) : ℂ) * (π * I) := by push_cast; ring
    rw [hq, cexp_int_mul_pi_I', zpow_neg, ← inv_zpow, inv_neg_one]
  rw [← hneg (((n : ℤ) - (k : ℤ)) / 2), ← hneg ((2 * r + 1 + 3) / 2),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hcast, hMdiv]
  have hsum : (n : ℂ) + (2 * (((2 * r + 1 : ℤ) : ℂ) + 3) - (k : ℂ)) =
      ((n : ℂ) - (k : ℂ)) + 2 * (((2 * r + 1 : ℤ) : ℂ) + 3) := by ring
  rw [hsum, hdivC]
  have hM2 : ((2 * r + 1 : ℤ) : ℂ) + 3 = 2 * ((r : ℂ) + 2) := by push_cast; ring
  rw [hM2]; push_cast; field_simp [hr0]; ring

private lemma neg_one_zpow_sq (n : ℤ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num)]
  exact Even.neg_one_zpow ⟨n, rfl⟩

private lemma neg_one_zpow_sub_half_of_even {n k : ℕ} (hn : Even n) (hk : Even k) :
    (-1 : ℂ) ^ (((n : ℤ) - (k : ℤ)) / 2) = (-1 : ℂ) ^ (((n : ℤ) + (k : ℤ)) / 2) := by
  obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := hk
  have h1 : (((a + a : ℕ) : ℤ) - ((b + b : ℕ) : ℤ)) / 2 =
      (((a + a : ℕ) : ℤ) + ((b + b : ℕ) : ℤ)) / 2 + (-(2 * (b : ℤ))) := by omega
  have hev : Even (2 * (b : ℤ)) := ⟨(b : ℤ), by ring⟩
  rw [h1, zpow_add₀ (by norm_num), zpow_neg, ← inv_zpow, inv_neg_one, hev.neg_one_zpow, mul_one]

private lemma neg_one_zpow_sub_half_of_odd {n k : ℕ} (hn : Odd n) (hk : Odd k) :
    (-1 : ℂ) ^ (((n : ℤ) - (k : ℤ)) / 2) = -(-1 : ℂ) ^ (((n : ℤ) + (k : ℤ)) / 2) := by
  obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := hk
  have h1 : (((2 * a + 1 : ℕ) : ℤ) - ((2 * b + 1 : ℕ) : ℤ)) / 2 =
      (((2 * a + 1 : ℕ) : ℤ) + ((2 * b + 1 : ℕ) : ℤ)) / 2 + (-(2 * (b : ℤ) + 1)) := by omega
  have hodd : Odd (2 * (b : ℤ) + 1) := ⟨(b : ℤ), rfl⟩
  rw [h1, zpow_add₀ (by norm_num), zpow_neg, ← inv_zpow, inv_neg_one, hodd.neg_one_zpow]; ring

private lemma nat_odd_to_int {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  obtain ⟨q, rfl⟩ := hn; exact ⟨(q : ℤ), by push_cast; ring⟩

private lemma nat_even_to_int {n : ℕ} (hn : Even n) : Even (n : ℤ) := by
  obtain ⟨q, rfl⟩ := hn; exact ⟨(q : ℤ), by push_cast; ring⟩

private lemma neg_one_zpow_sum4_half {n₁ n₂ k₁ k₂ : ℕ}
    (hn₁ : Odd n₁) (hn₂ : Even n₂) (hk₁ : Odd k₁) (hk₂ : Even k₂) :
    (-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) =
      (-1 : ℂ) ^ (((n₁ : ℤ) + (n₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ)) / 2) := by
  rw [← zpow_add₀ (by norm_num)]
  congr 1
  obtain ⟨a₁, rfl⟩ := hn₁; obtain ⟨a₂, rfl⟩ := hn₂
  obtain ⟨b₁, rfl⟩ := hk₁; obtain ⟨b₂, rfl⟩ := hk₂
  omega

private lemma filter_mod_eq_odd (m : ℕ) {n : ℕ} (hn : Odd n) :
    (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n : ℤ) % 2) =
      (Finset.Ioo 0 m).filter (fun k : ℕ ↦ Odd k) := by
  obtain ⟨a, rfl⟩ := hn
  ext k; simp only [Finset.mem_filter, Nat.odd_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
    exact ⟨h1, by omega⟩

private lemma filter_mod_eq_even (m : ℕ) {n : ℕ} (hn : Even n) :
    (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n : ℤ) % 2) =
      (Finset.Ioo 0 m).filter (fun k : ℕ ↦ Even k) := by
  obtain ⟨a, rfl⟩ := hn
  ext k; simp only [Finset.mem_filter, Nat.even_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
    exact ⟨h1, by omega⟩

/-- Proposition 5.3 1(i) (`prop:2025-725a`): `ST2S` modular transformation of `c2MinQHRNumPlus`
for odd `K ≥ -1`, odd `n₁`, and even `n₂`. -/
theorem c2MinQHRNumPlus_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {n₁ n₂ : ℕ} (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    let M : ℂ := (K : ℂ) + 3
    let S₁ := (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Odd k)
    let S₂ := (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Even k)
    kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S (c2MinQHRNumPlus K n₁ n₂) τ z t =
      -(kacGaussSum (2 * (K + 3).toNat) / (4 * M)) ^ 2 *
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
          (-1 : ℂ) ^ (((n₁ : ℤ) + (n₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
            (cexp (-π * I * ((n₁ : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * M)) +
              cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M))) *
            (cexp (-π * I * ((n₂ : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * M)) -
              cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M))) *
            c2MinQHRNumPlus K k₁ k₂ τ z t := by
  intro M S₁ S₂
  set m : ℕ := 2 * (K + 3).toNat
  have hfun : (4 : ℂ) • c2MinQHRNumPlus K n₁ n₂ =
      -(fun τ z t ↦ funcComboEvenPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) := by
    ext τ' z' t'
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    exact four_mul_c2MinQHRNumPlus_eq hK n₁ n₂ τ' z' t'
  have hslash := congrFun (congrFun (congrFun
    (congrArg (kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S) hfun) τ) z) t
  rw [kacSlash_smul, kacSlash_neg] at hslash
  simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hslash
  rw [kacSlash_two_two_mul_sq_half_t,
    funcComboEvenPlus_shifted_kacSlash_ST2S hK hKodd (n₁ : ℤ),
    funcComboEvenMinus_shifted_kacSlash_ST2S hK hKodd (n₂ : ℤ),
    filter_mod_eq_odd m hn₁odd, filter_mod_eq_even m hn₂even] at hslash
  set C : ℂ := -I * kacGaussSum m / (4 * M)
  have hCsq : C ^ 2 = -(kacGaussSum m / (4 * M)) ^ 2 := by
    simp only [C]; ring_nf; rw [Complex.I_sq]; ring
  let E₁ : ℕ → ℂ := fun k₁ ↦ cexp (-π * I * ((n₁ : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * M))
  let E₂ : ℕ → ℂ := fun k₂ ↦ cexp (-π * I * ((n₂ : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * M))
  let σ₁ : ℕ → ℂ := fun k₁ ↦ (-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)
  let σ₂ : ℕ → ℂ := fun k₂ ↦ (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)
  have hexpand :
      (4 : ℂ) * kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S
          (c2MinQHRNumPlus K n₁ n₂) τ z t =
        4 * (C ^ 2 *
          ((∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, E₁ k₁ * E₂ k₂ * (σ₁ k₁ * σ₂ k₂) *
              c2MinQHRNumPlus K k₁ k₂ τ z t) +
           (∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, -(E₁ k₁ * E₂ k₂ * σ₁ k₁) *
              c2MinQHRNumPlus K k₁ (m - k₂) τ z t) +
           (∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, -(E₁ k₁ * E₂ k₂ * σ₂ k₂) *
              c2MinQHRNumPlus K (m - k₁) k₂ τ z t) +
           (∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, E₁ k₁ * E₂ k₂ *
              c2MinQHRNumPlus K (m - k₁) (m - k₂) τ z t))) := by
    rw [hslash, show -(C * (∑ k₁ ∈ S₁, _) * (C * (∑ k₂ ∈ S₂, _))) =
      C ^ 2 * -((∑ k₁ ∈ S₁, _) * (∑ k₂ ∈ S₂, _)) by ring, mul_left_comm (4 : ℂ) (C ^ 2)]
    congr 1
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₂
    have h1 := four_mul_c2MinQHRNumPlus_eq hK k₁ k₂ τ z t
    have h2 := four_mul_c2MinQHRNumPlus_reflect_right hK k₁ hk₂.1.2.le τ z t
    have h3 := four_mul_c2MinQHRNumPlus_reflect_left hK hk₁.1.2.le k₂ τ z t
    have h4 := four_mul_c2MinQHRNumPlus_reflect_both hK hk₁.1.2.le hk₂.1.2.le τ z t
    simp only [Int.cast_natCast]
    linear_combination
      -(E₁ k₁ * E₂ k₂ * σ₁ k₁ * σ₂ k₂) * h1 + E₁ k₁ * E₂ k₂ * σ₁ k₁ * h2 +
        E₁ k₁ * E₂ k₂ * σ₂ k₂ * h3 - E₁ k₁ * E₂ k₂ * h4
  have hA1 :
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, E₁ k₁ * E₂ k₂ * (σ₁ k₁ * σ₂ k₂) * c2MinQHRNumPlus K k₁ k₂ τ z t =
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
          (-1 : ℂ) ^ (((n₁ : ℤ) + (n₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
            (E₁ k₁ * E₂ k₂) * c2MinQHRNumPlus K k₁ k₂ τ z t := by
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter] at hk₁ hk₂
    have hσ : σ₁ k₁ * σ₂ k₂ =
        (-1 : ℂ) ^ (((n₁ : ℤ) + (n₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ)) / 2) := by
      simp only [σ₁, σ₂]
      calc
        ((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)) *
            ((-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2))
          = ((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) *
              ((-1 : ℂ) ^ ((K + 3) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)) := by ring
        _ = _ := by
          rw [neg_one_zpow_sum4_half hn₁odd hn₂even hk₁.2 hk₂.2, neg_one_zpow_sq, mul_one]
    rw [hσ]; ring
  have hP1 : ∀ k : ℕ, k < m → (Odd (m - k) ↔ Odd k) := fun k hk ↦ by
    simp only [Nat.odd_iff]; omega
  have hP2 : ∀ k : ℕ, k < m → (Even (m - k) ↔ Even k) := fun k hk ↦ by
    simp only [Nat.even_iff]; omega
  have hA2 :
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, -(E₁ k₁ * E₂ k₂ * σ₁ k₁) * c2MinQHRNumPlus K k₁ (m - k₂) τ z t =
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
          -((-1 : ℂ) ^ (((n₁ : ℤ) + (n₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
            (E₁ k₁ * cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M))) *
            c2MinQHRNumPlus K k₁ k₂ τ z t) := by
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁
    rw [sum_Ioo_reflect (level_even K) Even hP2]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₂
    have hpar2 : n₂ % 2 = k₂ % 2 := by
      rw [Nat.even_iff.mp hn₂even, Nat.even_iff.mp hk₂.2]
    rw [Nat.sub_sub_self hk₂.1.2.le]
    have hE2 : E₂ (m - k₂) =
        cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
          (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) := by
      simpa [E₂, M, neg_one_zpow_sub_half_of_even hn₂even hk₂.2] using
        cexp_reflect_ST2S_kernel hK hKodd hk₂.1.2.le hpar2
    rw [hE2]
    have hσ := neg_one_zpow_sum4_half hn₁odd hn₂even hk₁.2 hk₂.2
    have hMsq := neg_one_zpow_sq ((K + 3) / 2)
    simp only [σ₁]
    linear_combination
      -(E₁ k₁ * cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
        c2MinQHRNumPlus K k₁ k₂ τ z t) *
        (((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) *
          hMsq + hσ)
  have hA3 :
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, -(E₁ k₁ * E₂ k₂ * σ₂ k₂) * c2MinQHRNumPlus K (m - k₁) k₂ τ z t =
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
          (-1 : ℂ) ^ (((n₁ : ℤ) + (n₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
            (cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) * E₂ k₂) *
            c2MinQHRNumPlus K k₁ k₂ τ z t := by
    rw [sum_Ioo_reflect (level_even K) Odd hP1]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂
    have hpar1 : n₁ % 2 = k₁ % 2 := by
      rw [Nat.odd_iff.mp hn₁odd, Nat.odd_iff.mp hk₁.2]
    rw [Nat.sub_sub_self hk₁.1.2.le]
    have hE1 : E₁ (m - k₁) =
        cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) *
          (-(-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) * (-1 : ℂ) ^ ((K + 3) / 2) := by
      simpa [E₁, M, neg_one_zpow_sub_half_of_odd hn₁odd hk₁.2] using
        cexp_reflect_ST2S_kernel hK hKodd hk₁.1.2.le hpar1
    rw [hE1]
    have hσ := neg_one_zpow_sum4_half hn₁odd hn₂even hk₁.2 hk₂.2
    have hMsq := neg_one_zpow_sq ((K + 3) / 2)
    simp only [σ₂]
    linear_combination
      (cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) * E₂ k₂ *
        c2MinQHRNumPlus K k₁ k₂ τ z t) *
        (((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) *
          hMsq + hσ)
  have hA4 :
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, E₁ k₁ * E₂ k₂ * c2MinQHRNumPlus K (m - k₁) (m - k₂) τ z t =
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
          -((-1 : ℂ) ^ (((n₁ : ℤ) + (n₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
            (cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) *
              cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M))) *
            c2MinQHRNumPlus K k₁ k₂ τ z t) := by
    rw [sum_Ioo_reflect (level_even K) Odd hP1]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁
    rw [sum_Ioo_reflect (level_even K) Even hP2]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₂
    have hpar1 : n₁ % 2 = k₁ % 2 := by
      rw [Nat.odd_iff.mp hn₁odd, Nat.odd_iff.mp hk₁.2]
    have hpar2 : n₂ % 2 = k₂ % 2 := by
      rw [Nat.even_iff.mp hn₂even, Nat.even_iff.mp hk₂.2]
    rw [Nat.sub_sub_self hk₁.1.2.le, Nat.sub_sub_self hk₂.1.2.le]
    have hE1 : E₁ (m - k₁) =
        cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) *
          (-(-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) * (-1 : ℂ) ^ ((K + 3) / 2) := by
      simpa [E₁, M, neg_one_zpow_sub_half_of_odd hn₁odd hk₁.2] using
        cexp_reflect_ST2S_kernel hK hKodd hk₁.1.2.le hpar1
    have hE2 : E₂ (m - k₂) =
        cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
          (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) := by
      simpa [E₂, M, neg_one_zpow_sub_half_of_even hn₂even hk₂.2] using
        cexp_reflect_ST2S_kernel hK hKodd hk₂.1.2.le hpar2
    rw [hE1, hE2]
    have hσ := neg_one_zpow_sum4_half hn₁odd hn₂even hk₁.2 hk₂.2
    have hMsq := neg_one_zpow_sq ((K + 3) / 2)
    linear_combination
      -(cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) *
        cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
        c2MinQHRNumPlus K k₁ k₂ τ z t) *
        (((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) *
          hMsq + hσ)
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  rw [hexpand, hCsq, hA1, hA2, hA3, hA4]
  congr 2
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  simp only [E₁, E₂]; ring

private lemma cexp_half_diff_ratio {n₁ n₂ k₁ k₂ : ℕ}
    (hn₁ : Odd n₁) (hn₂ : Even n₂) (hk₁ : Odd k₁) (hk₂ : Even k₂) :
    cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) *
        cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) =
      -((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) := by
  have h1 : 2 * (((n₁ : ℤ) - (k₁ : ℤ)) / 2) = (n₁ : ℤ) - (k₁ : ℤ) := by
    obtain ⟨a, rfl⟩ := hn₁; obtain ⟨b, rfl⟩ := hk₁; omega
  have h2 : 2 * (((n₂ : ℤ) - (k₂ : ℤ)) / 2) = (n₂ : ℤ) - (k₂ : ℤ) := by
    obtain ⟨a, rfl⟩ := hn₂; obtain ⟨b, rfl⟩ := hk₂; omega
  have h1C : (n₁ : ℂ) - (k₁ : ℂ) = 2 * ((((n₁ : ℤ) - (k₁ : ℤ)) / 2 : ℤ) : ℂ) := by
    exact_mod_cast h1.symm
  have h2C : (n₂ : ℂ) - (k₂ : ℂ) = 2 * ((((n₂ : ℤ) - (k₂ : ℤ)) / 2 : ℤ) : ℂ) := by
    exact_mod_cast h2.symm
  rw [← Complex.exp_add]
  have hexp : π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ)) + -(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ))) =
      ((((n₁ : ℤ) - (k₁ : ℤ)) / 2 : ℤ) : ℂ) * (π * I) +
        ((-(((n₂ : ℤ) - (k₂ : ℤ)) / 2) : ℤ) : ℂ) * (π * I) := by
    push_cast
    linear_combination (π * I / 2) * h1C - (π * I / 2) * h2C
  rw [hexp, Complex.exp_add, cexp_int_mul_pi_I', cexp_int_mul_pi_I', zpow_neg, ← inv_zpow,
    inv_neg_one, neg_one_zpow_sub_half_of_odd hn₁ hk₁, neg_one_zpow_sub_half_of_even hn₂ hk₂]; ring

/-- Proposition 5.3 1(ii) (`prop:2025-725a`): `ST2S` modular transformation of `c2MinQHRNumMinus`
for odd `K ≥ -1`, odd `n₁`, and even `n₂` (with the exact minus sign in the `(n₁, k₁)` kernel). -/
theorem c2MinQHRNumMinus_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {n₁ n₂ : ℕ} (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    let M : ℂ := (K : ℂ) + 3
    let S₁ := (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Odd k)
    let S₂ := (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Even k)
    kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S (c2MinQHRNumMinus K n₁ n₂) τ z t =
      (kacGaussSum (2 * (K + 3).toNat) / (4 * M)) ^ 2 *
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
          (cexp (-π * I * ((n₁ : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * M)) -
            cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M))) *
          (cexp (-π * I * ((n₂ : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * M)) -
            cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M))) *
          c2MinQHRNumMinus K k₁ k₂ τ z t := by
  intro M S₁ S₂
  set m : ℕ := 2 * (K + 3).toNat
  have hMev : (-1 : ℂ) ^ (K + 3) = 1 := by
    obtain ⟨r, rfl⟩ := hKodd; exact Even.neg_one_zpow ⟨r + 2, by ring⟩
  let P0 : ℂ := cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ)))
  have hfun : (4 : ℂ) • c2MinQHRNumMinus K n₁ n₂ =
      (-P0) • (fun τ z t ↦ funcComboOddPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) := by
    ext τ' z' t'
    simp only [Pi.smul_apply, smul_eq_mul, P0]
    rw [four_mul_c2MinQHRNumMinus_eq hK hn₁odd hn₂even]; ring
  have hslash := congrFun (congrFun (congrFun
    (congrArg (kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S) hfun) τ) z) t
  rw [kacSlash_smul, kacSlash_smul] at hslash
  simp only [Pi.smul_apply, smul_eq_mul] at hslash
  rw [kacSlash_two_two_mul_sq_half_t,
    funcComboOddPlus_shifted_kacSlash_ST2S hK hKodd (nat_odd_to_int hn₁odd),
    funcComboEvenMinus_shifted_kacSlash_ST2S hK hKodd (n₂ : ℤ),
    filter_mod_eq_odd m hn₁odd, filter_mod_eq_even m hn₂even] at hslash
  set C : ℂ := -I * kacGaussSum m / (4 * M)
  have hCsq : -(C ^ 2) = (kacGaussSum m / (4 * M)) ^ 2 := by
    simp only [C]; ring_nf; rw [Complex.I_sq]; ring
  let E₁ : ℕ → ℂ := fun k₁ ↦ cexp (-π * I * ((n₁ : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * M))
  let E₂ : ℕ → ℂ := fun k₂ ↦ cexp (-π * I * ((n₂ : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * M))
  let σ₁ : ℕ → ℂ := fun k₁ ↦ (-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)
  let σ₂ : ℕ → ℂ := fun k₂ ↦ (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)
  let Q : ℕ → ℕ → ℂ := fun k₁ k₂ ↦ P0 * cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ))))
  have hexpand :
      (4 : ℂ) * kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S
          (c2MinQHRNumMinus K n₁ n₂) τ z t =
        4 * (C ^ 2 *
          ((∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, E₁ k₁ * E₂ k₂ * Q k₁ k₂ * (σ₁ k₁ * σ₂ k₂) *
              c2MinQHRNumMinus K k₁ k₂ τ z t) +
           (∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, -(E₁ k₁ * E₂ k₂ * Q k₁ k₂ * σ₁ k₁) *
              c2MinQHRNumMinus K k₁ (m - k₂) τ z t) +
           (∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, -(E₁ k₁ * E₂ k₂ * Q k₁ k₂ * σ₂ k₂) *
              c2MinQHRNumMinus K (m - k₁) k₂ τ z t) +
           (∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, E₁ k₁ * E₂ k₂ * Q k₁ k₂ *
              c2MinQHRNumMinus K (m - k₁) (m - k₂) τ z t))) := by
    rw [hslash, show -P0 * (C * (∑ k₁ ∈ S₁, _) * (C * (∑ k₂ ∈ S₂, _))) =
      C ^ 2 * ((-P0) * ((∑ k₁ ∈ S₁, _) * (∑ k₂ ∈ S₂, _))) by ring, mul_left_comm (4 : ℂ) (C ^ 2)]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₂
    have h1 := four_mul_c2MinQHRNumMinus_eq hK hk₁.2 hk₂.2 τ z t
    have h2 := four_mul_c2MinQHRNumMinus_reflect_right hK hk₂.1.2.le hk₁.2 hk₂.2 τ z t
    have h3 := four_mul_c2MinQHRNumMinus_reflect_left hK hk₁.1.2.le hk₁.2 hk₂.2 τ z t
    have h4 := four_mul_c2MinQHRNumMinus_reflect_both hK hk₁.1.2.le hk₂.1.2.le hk₁.2 hk₂.2 τ z t
    rw [hMev, one_mul] at h2 h3
    have hcancel : cexp (π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ))) *
        cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp only [Q, Int.cast_natCast]
    have h1' : (4 : ℂ) * cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) *
        c2MinQHRNumMinus K k₁ k₂ τ z t =
        -(funcComboOddPlus K (-(k₁ : ℤ) + (K + 3)) τ z (t / 2) *
          funcComboEvenMinus K (-(k₂ : ℤ) + (K + 3)) τ z (t / 2)) := by
      linear_combination cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) * h1 -
        funcComboOddPlus K (-(k₁ : ℤ) + (K + 3)) τ z (t / 2) *
          funcComboEvenMinus K (-(k₂ : ℤ) + (K + 3)) τ z (t / 2) * hcancel
    have h2' : (4 : ℂ) * cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) *
        c2MinQHRNumMinus K k₁ (m - k₂) τ z t =
        funcComboOddPlus K (-(k₁ : ℤ) + (K + 3)) τ z (t / 2) *
          funcComboEvenPlus K (-(k₂ : ℤ) + (K + 3)) τ z (t / 2) := by
      linear_combination cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) * h2 +
        funcComboOddPlus K (-(k₁ : ℤ) + (K + 3)) τ z (t / 2) *
          funcComboEvenPlus K (-(k₂ : ℤ) + (K + 3)) τ z (t / 2) * hcancel
    have h3' : (4 : ℂ) * cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) *
        c2MinQHRNumMinus K (m - k₁) k₂ τ z t =
        funcComboOddMinus K (-(k₁ : ℤ) + (K + 3)) τ z (t / 2) *
          funcComboEvenMinus K (-(k₂ : ℤ) + (K + 3)) τ z (t / 2) := by
      linear_combination cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) * h3 +
        funcComboOddMinus K (-(k₁ : ℤ) + (K + 3)) τ z (t / 2) *
          funcComboEvenMinus K (-(k₂ : ℤ) + (K + 3)) τ z (t / 2) * hcancel
    have h4' : (4 : ℂ) * cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) *
        c2MinQHRNumMinus K (m - k₁) (m - k₂) τ z t =
        -(funcComboOddMinus K (-(k₁ : ℤ) + (K + 3)) τ z (t / 2) *
          funcComboEvenPlus K (-(k₂ : ℤ) + (K + 3)) τ z (t / 2)) := by
      linear_combination cexp (-(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ)))) * h4 -
        funcComboOddMinus K (-(k₁ : ℤ) + (K + 3)) τ z (t / 2) *
          funcComboEvenPlus K (-(k₂ : ℤ) + (K + 3)) τ z (t / 2) * hcancel
    linear_combination
      -(E₁ k₁ * E₂ k₂ * P0 * σ₁ k₁ * σ₂ k₂) * h1' + E₁ k₁ * E₂ k₂ * P0 * σ₁ k₁ * h2' +
        E₁ k₁ * E₂ k₂ * P0 * σ₂ k₂ * h3' - E₁ k₁ * E₂ k₂ * P0 * h4'
  have hP1 : ∀ k : ℕ, k < m → (Odd (m - k) ↔ Odd k) := fun k hk ↦ by
    simp only [Nat.odd_iff]; omega
  have hP2 : ∀ k : ℕ, k < m → (Even (m - k) ↔ Even k) := fun k hk ↦ by
    simp only [Nat.even_iff]; omega
  have hQ_eval : ∀ {k₁ k₂ : ℕ}, Odd k₁ → Even k₂ →
      Q k₁ k₂ = -((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) *
        (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) := fun hk₁ hk₂ ↦
    cexp_half_diff_ratio hn₁odd hn₂even hk₁ hk₂
  have hQ_ref2 : ∀ {k₁ k₂ : ℕ}, k₂ ≤ m → Odd k₁ → Even k₂ →
      Q k₁ (m - k₂) = Q k₁ k₂ := fun {k₁ k₂} hk₂m hk₁ hk₂ ↦ by
    have hc : ((m - k₂ : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) - (k₂ : ℂ) := by
      rw [Nat.cast_sub hk₂m, level_cast_C hK]
    simp only [Q]; congr 1
    have hdiff : -(π * I / 2 * ((k₁ : ℂ) - ((m - k₂ : ℕ) : ℂ))) =
        -(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ))) + ((K + 3 : ℤ) : ℂ) * (π * I) +
          ((-(k₂ : ℤ) : ℤ) : ℂ) * (π * I) := by rw [hc]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_add, cexp_int_mul_pi_I', cexp_int_mul_pi_I',
      hMev, zpow_neg, ← inv_zpow, inv_neg_one, zpow_natCast, hk₂.neg_one_pow]; ring
  have hQ_ref1 : ∀ {k₁ k₂ : ℕ}, k₁ ≤ m → Odd k₁ → Even k₂ →
      Q (m - k₁) k₂ = -Q k₁ k₂ := fun {k₁ k₂} hk₁m hk₁ hk₂ ↦ by
    have hc : ((m - k₁ : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) - (k₁ : ℂ) := by
      rw [Nat.cast_sub hk₁m, level_cast_C hK]
    simp only [Q]
    have hdiff : -(π * I / 2 * (((m - k₁ : ℕ) : ℂ) - (k₂ : ℂ))) =
        -(π * I / 2 * ((k₁ : ℂ) - (k₂ : ℂ))) + ((-(K + 3) : ℤ) : ℂ) * (π * I) +
          ((k₁ : ℤ) : ℂ) * (π * I) := by rw [hc]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_add, cexp_int_mul_pi_I', cexp_int_mul_pi_I',
      zpow_neg, ← inv_zpow, inv_neg_one, hMev, zpow_natCast, hk₁.neg_one_pow]; ring
  have hB1 :
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, E₁ k₁ * E₂ k₂ * Q k₁ k₂ * (σ₁ k₁ * σ₂ k₂) *
          c2MinQHRNumMinus K k₁ k₂ τ z t =
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, -(E₁ k₁ * E₂ k₂ * c2MinQHRNumMinus K k₁ k₂ τ z t) := by
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter] at hk₁ hk₂
    rw [hQ_eval hk₁.2 hk₂.2]
    have h1 := neg_one_zpow_sq (((n₁ : ℤ) + (k₁ : ℤ)) / 2)
    have h2 := neg_one_zpow_sq (((n₂ : ℤ) + (k₂ : ℤ)) / 2)
    have h3 := neg_one_zpow_sq ((K + 3) / 2)
    simp only [σ₁, σ₂]
    have hprod :
        -((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) *
          (((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)) *
            ((-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2))) = -1 := by
      calc
        _ = -(((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) *
              ((-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) *
              ((-1 : ℂ) ^ ((K + 3) / 2) * (-1 : ℂ) ^ ((K + 3) / 2))) := by ring
        _ = -1 := by rw [h1, h2, h3]; ring
    linear_combination (E₁ k₁ * E₂ k₂ * c2MinQHRNumMinus K k₁ k₂ τ z t) * hprod
  have hB2 :
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, -(E₁ k₁ * E₂ k₂ * Q k₁ k₂ * σ₁ k₁) *
          c2MinQHRNumMinus K k₁ (m - k₂) τ z t =
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
          E₁ k₁ * cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
            c2MinQHRNumMinus K k₁ k₂ τ z t := by
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁
    rw [sum_Ioo_reflect (level_even K) Even hP2]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₂
    have hpar2 : n₂ % 2 = k₂ % 2 := by
      rw [Nat.even_iff.mp hn₂even, Nat.even_iff.mp hk₂.2]
    rw [Nat.sub_sub_self hk₂.1.2.le, hQ_ref2 hk₂.1.2.le hk₁.2 hk₂.2, hQ_eval hk₁.2 hk₂.2]
    have hE2 : E₂ (m - k₂) =
        cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
          (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) := by
      simpa [E₂, M, neg_one_zpow_sub_half_of_even hn₂even hk₂.2] using
        cexp_reflect_ST2S_kernel hK hKodd hk₂.1.2.le hpar2
    rw [hE2]
    have h1 := neg_one_zpow_sq (((n₁ : ℤ) + (k₁ : ℤ)) / 2)
    have h2 := neg_one_zpow_sq (((n₂ : ℤ) + (k₂ : ℤ)) / 2)
    have h3 := neg_one_zpow_sq ((K + 3) / 2)
    simp only [σ₁]
    have hprod :
        -((-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) *
          (-((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2))) *
          ((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2))) = 1 := by
      calc
        _ = ((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) *
            ((-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) *
            ((-1 : ℂ) ^ ((K + 3) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)) := by ring
        _ = 1 := by rw [h1, h2, h3]; ring
    linear_combination
      (E₁ k₁ * cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
        c2MinQHRNumMinus K k₁ k₂ τ z t) * hprod
  have hB3 :
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, -(E₁ k₁ * E₂ k₂ * Q k₁ k₂ * σ₂ k₂) *
          c2MinQHRNumMinus K (m - k₁) k₂ τ z t =
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
          cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) * E₂ k₂ *
            c2MinQHRNumMinus K k₁ k₂ τ z t := by
    rw [sum_Ioo_reflect (level_even K) Odd hP1]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂
    have hpar1 : n₁ % 2 = k₁ % 2 := by
      rw [Nat.odd_iff.mp hn₁odd, Nat.odd_iff.mp hk₁.2]
    rw [Nat.sub_sub_self hk₁.1.2.le, hQ_ref1 hk₁.1.2.le hk₁.2 hk₂.2, hQ_eval hk₁.2 hk₂.2]
    have hE1 : E₁ (m - k₁) =
        cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) *
          (-(-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) * (-1 : ℂ) ^ ((K + 3) / 2) := by
      simpa [E₁, M, neg_one_zpow_sub_half_of_odd hn₁odd hk₁.2] using
        cexp_reflect_ST2S_kernel hK hKodd hk₁.1.2.le hpar1
    rw [hE1]
    have h1 := neg_one_zpow_sq (((n₁ : ℤ) + (k₁ : ℤ)) / 2)
    have h2 := neg_one_zpow_sq (((n₂ : ℤ) + (k₂ : ℤ)) / 2)
    have h3 := neg_one_zpow_sq ((K + 3) / 2)
    simp only [σ₂]
    have hprod :
        -((-(-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) * (-1 : ℂ) ^ ((K + 3) / 2) *
          (-(-((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) *
            (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)))) *
          ((-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2))) = 1 := by
      calc
        _ = ((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) *
            ((-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) *
            ((-1 : ℂ) ^ ((K + 3) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)) := by ring
        _ = 1 := by rw [h1, h2, h3]; ring
    linear_combination
      (cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) * E₂ k₂ *
        c2MinQHRNumMinus K k₁ k₂ τ z t) * hprod
  have hB4 :
      ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, E₁ k₁ * E₂ k₂ * Q k₁ k₂ *
          c2MinQHRNumMinus K (m - k₁) (m - k₂) τ z t =
        ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
          -(cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) *
            cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
            c2MinQHRNumMinus K k₁ k₂ τ z t) := by
    rw [sum_Ioo_reflect (level_even K) Odd hP1]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁
    rw [sum_Ioo_reflect (level_even K) Even hP2]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk₂
    have hpar1 : n₁ % 2 = k₁ % 2 := by
      rw [Nat.odd_iff.mp hn₁odd, Nat.odd_iff.mp hk₁.2]
    have hpar2 : n₂ % 2 = k₂ % 2 := by
      rw [Nat.even_iff.mp hn₂even, Nat.even_iff.mp hk₂.2]
    have hk₁' : Odd (m - k₁) := (hP1 k₁ hk₁.1.2).mpr hk₁.2
    rw [Nat.sub_sub_self hk₁.1.2.le, Nat.sub_sub_self hk₂.1.2.le,
      hQ_ref2 hk₂.1.2.le hk₁' hk₂.2, hQ_ref1 hk₁.1.2.le hk₁.2 hk₂.2, hQ_eval hk₁.2 hk₂.2]
    have hE1 : E₁ (m - k₁) =
        cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) *
          (-(-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) * (-1 : ℂ) ^ ((K + 3) / 2) := by
      simpa [E₁, M, neg_one_zpow_sub_half_of_odd hn₁odd hk₁.2] using
        cexp_reflect_ST2S_kernel hK hKodd hk₁.1.2.le hpar1
    have hE2 : E₂ (m - k₂) =
        cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
          (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2) := by
      simpa [E₂, M, neg_one_zpow_sub_half_of_even hn₂even hk₂.2] using
        cexp_reflect_ST2S_kernel hK hKodd hk₂.1.2.le hpar2
    rw [hE1, hE2]
    have h1 := neg_one_zpow_sq (((n₁ : ℤ) + (k₁ : ℤ)) / 2)
    have h2 := neg_one_zpow_sq (((n₂ : ℤ) + (k₂ : ℤ)) / 2)
    have h3 := neg_one_zpow_sq ((K + 3) / 2)
    have hprod :
        (-(-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) * (-1 : ℂ) ^ ((K + 3) / 2) *
          ((-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ ((K + 3) / 2)) *
          (-(-((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) *
            (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)))) = -1 := by
      calc
        _ = -(((-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₁ : ℤ) + (k₁ : ℤ)) / 2)) *
              ((-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2) * (-1 : ℂ) ^ (((n₂ : ℤ) + (k₂ : ℤ)) / 2)) *
              ((-1 : ℂ) ^ ((K + 3) / 2) * (-1 : ℂ) ^ ((K + 3) / 2))) := by ring
        _ = -1 := by rw [h1, h2, h3]; ring
    linear_combination
      (cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * M)) *
        cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * M)) *
        c2MinQHRNumMinus K k₁ k₂ τ z t) * hprod
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  rw [hexpand, hB1, hB2, hB3, hB4, ← hCsq]
  congr 1
  rw [show -(C ^ 2) * (∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, _) =
    C ^ 2 * -(∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, _) by ring]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  simp only [E₁, E₂]; ring

private lemma cexp_half_M_eq_neg_one_zpow {K : ℤ} (hKodd : Odd K) :
    cexp (π * I * ((K : ℂ) + 3) / 4) * cexp (π * I * ((K : ℂ) + 3) / 4) =
      (-1 : ℂ) ^ ((K + 3) / 2) := by
  obtain ⟨r, rfl⟩ := hKodd
  have hdiv : (2 * r + 1 + 3) / 2 = r + 2 := by omega
  rw [← Complex.exp_add, ← cexp_int_mul_pi_I', hdiv]
  congr 1; push_cast; ring

/-- Proposition 5.3 2(i) (`prop:2025-725a`): `T` modular transformation of `c2MinQHRNumPlus`
for odd `K ≥ -1`, odd `n₁`, and even `n₂`. -/
theorem c2MinQHRNumPlus_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {n₁ n₂ : ℕ} (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T (c2MinQHRNumPlus K n₁ n₂) τ z t =
      -(-1 : ℂ) ^ ((K + 3) / 2) *
        cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) *
        c2MinQHRNumMinus K n₁ n₂ τ z t := by
  have hfun : (4 : ℂ) • c2MinQHRNumPlus K n₁ n₂ =
      -(fun τ z t ↦ funcComboEvenPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) := by
    ext τ' z' t'
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    exact four_mul_c2MinQHRNumPlus_eq hK n₁ n₂ τ' z' t'
  have hslash := congrFun (congrFun (congrFun
    (congrArg (kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T) hfun) τ) z) t
  rw [kacSlash_smul, kacSlash_neg] at hslash
  simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hslash
  rw [kacSlash_two_two_mul_sq_half_t,
    funcComboEvenPlus_shifted_kacSlash_T hK hKodd (n₁ : ℤ),
    funcComboEvenMinus_shifted_kacSlash_T hK hKodd (n₂ : ℤ)] at hslash
  have hnot1 : ¬ Even (n₁ : ℤ) := Int.not_even_iff_odd.mpr (nat_odd_to_int hn₁odd)
  have hev2 : Even (n₂ : ℤ) := nat_even_to_int hn₂even
  simp only [hnot1, hev2, ↓reduceIte, Int.cast_natCast] at hslash
  have hminus := four_mul_c2MinQHRNumMinus_eq hK hn₁odd hn₂even τ z t
  have hphase :
      cexp (π * I * (n₁ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) * cexp (-π * I * (n₁ : ℂ) / 2) *
        cexp (π * I * ((K : ℂ) + 3) / 4) *
        (cexp (π * I * (n₂ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) * cexp (-π * I * (n₂ : ℂ) / 2) *
          cexp (π * I * ((K : ℂ) + 3) / 4)) =
        -(-1 : ℂ) ^ ((K + 3) / 2) *
          cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) *
          cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) := by
    have hsq : cexp (π * I * (n₁ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        cexp (π * I * (n₂ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) =
        cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hlin : cexp (-π * I * (n₁ : ℂ) / 2) * cexp (-π * I * (n₂ : ℂ) / 2) =
        -cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) := by
      rw [← Complex.exp_add]
      have hdiff : -π * I * (n₁ : ℂ) / 2 + -π * I * (n₂ : ℂ) / 2 =
          π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ)) + (-π * I * (n₁ : ℂ)) := by ring
      rw [hdiff, Complex.exp_add, cexp_neg_nat_mul_pi_I, hn₁odd.neg_one_pow]; ring
    have hM := cexp_half_M_eq_neg_one_zpow hKodd
    calc
      _ = (cexp (π * I * (n₁ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
            cexp (π * I * (n₂ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3)))) *
          (cexp (-π * I * (n₁ : ℂ) / 2) * cexp (-π * I * (n₂ : ℂ) / 2)) *
          (cexp (π * I * ((K : ℂ) + 3) / 4) * cexp (π * I * ((K : ℂ) + 3) / 4)) := by ring
      _ = _ := by rw [hsq, hlin, hM]; ring
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  linear_combination hslash -
    (funcComboOddPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
      funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) * hphase -
    (-(-1 : ℂ) ^ ((K + 3) / 2) *
      cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3)))) * hminus

/-- Proposition 5.3 2(ii) (`prop:2025-725a`): `T` modular transformation of `c2MinQHRNumMinus`
for odd `K ≥ -1`, odd `n₁`, and even `n₂`. -/
theorem c2MinQHRNumMinus_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {n₁ n₂ : ℕ} (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T (c2MinQHRNumMinus K n₁ n₂) τ z t =
      (-1 : ℂ) ^ ((K + 3) / 2) *
        cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) *
        c2MinQHRNumPlus K n₁ n₂ τ z t := by
  let P0 : ℂ := cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ)))
  have hfun : (4 : ℂ) • c2MinQHRNumMinus K n₁ n₂ =
      (-P0) • (fun τ z t ↦ funcComboOddPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) := by
    ext τ' z' t'
    simp only [Pi.smul_apply, smul_eq_mul, P0]
    rw [four_mul_c2MinQHRNumMinus_eq hK hn₁odd hn₂even]; ring
  have hslash := congrFun (congrFun (congrFun
    (congrArg (kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T) hfun) τ) z) t
  rw [kacSlash_smul, kacSlash_smul] at hslash
  simp only [Pi.smul_apply, smul_eq_mul] at hslash
  rw [kacSlash_two_two_mul_sq_half_t,
    funcComboOddPlus_shifted_kacSlash_T hK hKodd (n₁ : ℤ),
    funcComboEvenMinus_shifted_kacSlash_T hK hKodd (n₂ : ℤ)] at hslash
  have hnot1 : ¬ Even (n₁ : ℤ) := Int.not_even_iff_odd.mpr (nat_odd_to_int hn₁odd)
  have hev2 : Even (n₂ : ℤ) := nat_even_to_int hn₂even
  simp only [hnot1, hev2, ↓reduceIte, Int.cast_natCast] at hslash
  have hplus := four_mul_c2MinQHRNumPlus_eq hK n₁ n₂ τ z t
  have hphase :
      P0 * (cexp (π * I * (n₁ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) * cexp (-π * I * (n₁ : ℂ) / 2) *
        cexp (π * I * ((K : ℂ) + 3) / 4) *
        (cexp (π * I * (n₂ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) * cexp (-π * I * (n₂ : ℂ) / 2) *
          cexp (π * I * ((K : ℂ) + 3) / 4))) =
        (-1 : ℂ) ^ ((K + 3) / 2) *
          cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) := by
    have hsq : cexp (π * I * (n₁ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
        cexp (π * I * (n₂ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) =
        cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hlin : P0 * (cexp (-π * I * (n₁ : ℂ) / 2) * cexp (-π * I * (n₂ : ℂ) / 2)) = 1 := by
      simp only [P0]; rw [← Complex.exp_add, ← Complex.exp_add]
      have hdiff : π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ)) +
          (-π * I * (n₁ : ℂ) / 2 + -π * I * (n₂ : ℂ) / 2) = -π * I * (n₂ : ℂ) := by ring
      rw [hdiff, cexp_neg_nat_mul_pi_I, hn₂even.neg_one_pow]
    have hM := cexp_half_M_eq_neg_one_zpow hKodd
    calc
      _ = (P0 * (cexp (-π * I * (n₁ : ℂ) / 2) * cexp (-π * I * (n₂ : ℂ) / 2))) *
          (cexp (π * I * (n₁ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3))) *
            cexp (π * I * (n₂ : ℂ) ^ 2 / (4 * ((K : ℂ) + 3)))) *
          (cexp (π * I * ((K : ℂ) + 3) / 4) * cexp (π * I * ((K : ℂ) + 3) / 4)) := by ring
      _ = _ := by rw [hlin, hsq, hM]; ring
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  linear_combination hslash -
    (funcComboEvenPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
      funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) * hphase -
    ((-1 : ℂ) ^ ((K + 3) / 2) *
      cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3)))) * hplus

end Papers.arxiv_2512_10556

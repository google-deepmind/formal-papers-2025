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

public import PaperLib.NumberTheory.ModularForms.KacTheta.Basic
public import Papers.arxiv_2512_10556.C2AffineRootSystem

import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Admissible $C_2^{(1)}$ Weyl Numerators, Weyl Denominator Product, and Character Formulas

This module formalizes Section 2.2 (Cartan coordinates, Lemma 2.2, and eq. (2.11)),
Proposition 3.1(1), Proposition 3.2(1) (the affine Weyl–Kac denominator product of $C_2^{(1)}$
and its Mumford theta factorization), and the character definitions of Proposition 3.3(1) for
non-principal and non-coprincipal admissible $C_2^{(1)}$-modules at integer level $K \ge -1$,
following Minoru Wakimoto (`arXiv:2512.10556`).

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2512_10556

open Complex Real
open UpperHalfPlane hiding I
open ModularForm hiding eta
open scoped ModularForm

/-! ### 1. Cartan Coordinates and the $C_2$ Quadratic Form -/

/-- Cartan coordinate embedding
`h(τ, z, t) = 2πi (-τ Λ₀ + z₀ α₁ + z₁ (α₁ + α₂) + t δ)` into `C2Cartan`. -/
def c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) : C2Cartan :=
  (2 * π * I) • ((-(τ : ℂ)) • Λ₀ + z 0 • α₁ + z 1 • (α₁ + α₂) + t • δ)

theorem c2Coord_def (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Coord τ z t =
      (2 * π * I) • ((-(τ : ℂ)) • Λ₀ + z 0 • α₁ + z 1 • (α₁ + α₂) + t • δ) := by rfl

private lemma c2Coord_val (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Coord τ z t =
      (-2 * π * I * (τ : ℂ), ![2 * π * I * z 0, 2 * π * I * z 1], 2 * π * I * t) := by
  rw [c2Coord_def, ← α₁₂_def, Λ₀_def, α₁_def, α₁₂_eq, δ_def]
  refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
  funext i; fin_cases i <;> simp

private lemma c2Inner_mk_c2Coord (a b : ℂ) (v : Fin 2 → ℂ) (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Inner (a, v, b) (c2Coord τ z t) =
      2 * π * I * (a * t - b * (τ : ℂ) + v 0 * z 0 + v 1 * z 1) := by
  rw [c2Coord_val, c2Inner_apply]; simp; ring

/-- Coordinate pairing `(α₁ | h(τ, z, t)) = 2πi z₀`. -/
@[simp] theorem c2Inner_α₁_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Inner α₁ (c2Coord τ z t) = 2 * π * I * z 0 := by rw [α₁_def, c2Inner_mk_c2Coord]; simp

/-- Coordinate pairing `(α₁ + α₂ | h(τ, z, t)) = 2πi z₁`. -/
theorem c2Inner_α₁₂_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Inner (α₁ + α₂) (c2Coord τ z t) = 2 * π * I * z 1 := by
  rw [← α₁₂_def, α₁₂_eq, c2Inner_mk_c2Coord]; simp

/-- Coordinate pairing `(α₂ | h(τ, z, t)) = 2πi (z₁ - z₀)`. -/
@[simp] theorem c2Inner_α₂_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Inner α₂ (c2Coord τ z t) = 2 * π * I * (z 1 - z 0) := by
  rw [α₂_def, c2Inner_mk_c2Coord]; simp; ring

/-- Coordinate pairing `(θ | h(τ, z, t)) = 2πi (z₀ + z₁)` for `θ = 2α₁ + α₂`. -/
@[simp] theorem c2Inner_θ_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Inner θ (c2Coord τ z t) = 2 * π * I * (z 0 + z 1) := by rw [θ_eq, c2Inner_mk_c2Coord]; simp

/-- Coordinate pairing `(Λ₀ | h(τ, z, t)) = 2πi t`. -/
@[simp] theorem c2Inner_Λ₀_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Inner Λ₀ (c2Coord τ z t) = 2 * π * I * t := by rw [Λ₀_def, c2Inner_mk_c2Coord]; simp

/-- Coordinate pairing `(δ | h(τ, z, t)) = -2πi τ`. -/
@[simp] theorem c2Inner_δ_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Inner δ (c2Coord τ z t) = -2 * π * I * (τ : ℂ) := by rw [δ_def, c2Inner_mk_c2Coord]; simp

/-- Coordinate pairing `(ρ | h(τ, z, t)) = 6πi t + πi (z₀ + 3 z₁)`. -/
@[simp] theorem c2Inner_ρ_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Inner ρ (c2Coord τ z t) = 6 * π * I * t + π * I * (z 0 + 3 * z 1) := by
  rw [ρ_eq_orth, map_add, map_add, map_smul, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, c2Inner_Λ₀_c2Coord, c2Inner_α₁_c2Coord,
    c2Inner_α₁₂_c2Coord]; ring

/-- The affine modular parameter `q = e^{-δ(h)} = e^{2πi τ}`. -/
theorem cexp_neg_c2Inner_δ_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    cexp (-c2Inner δ (c2Coord τ z t)) = cexp (2 * π * I * (τ : ℂ)) := by
  rw [c2Inner_δ_c2Coord]; congr 1; ring

/-- Coordinate exponentials `e^{α(h)}` for the positive roots of `C₂` (`paper:eqn:2025-1101h2`). -/
theorem cexp_c2Inner_α₁_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    cexp (c2Inner α₁ (c2Coord τ z t)) = cexp (2 * π * I * z 0) := by rw [c2Inner_α₁_c2Coord]

theorem cexp_c2Inner_α₁₂_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    cexp (c2Inner (α₁ + α₂) (c2Coord τ z t)) = cexp (2 * π * I * z 1) := by
  rw [c2Inner_α₁₂_c2Coord]

theorem cexp_c2Inner_α₂_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    cexp (c2Inner α₂ (c2Coord τ z t)) = cexp (2 * π * I * (z 1 - z 0)) := by
  rw [c2Inner_α₂_c2Coord]

theorem cexp_c2Inner_θ_c2Coord (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    cexp (c2Inner θ (c2Coord τ z t)) = cexp (2 * π * I * (z 0 + z 1)) := by rw [c2Inner_θ_c2Coord]

/-- The `C₂` quadratic form `Q(z) = z₀² + z₁²` on `Fin 2 → ℂ`. -/
def c2QuadForm (z : Fin 2 → ℂ) : ℂ := z 0 ^ 2 + z 1 ^ 2

theorem c2QuadForm_def : c2QuadForm = fun z : Fin 2 → ℂ ↦ z 0 ^ 2 + z 1 ^ 2 := by rfl
@[simp] theorem c2QuadForm_apply (z : Fin 2 → ℂ) : c2QuadForm z = z 0 ^ 2 + z 1 ^ 2 := by rfl

/-- Homogeneity `Q(c • z) = c² Q(z)` of the `C₂` quadratic form. -/
theorem c2QuadForm_smul (c : ℂ) (z : Fin 2 → ℂ) :
    c2QuadForm (c • z) = c ^ 2 * c2QuadForm z := by
  simp only [c2QuadForm_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Identification of `c2QuadForm z` with the invariant norm squared on `ℂ α₁ ⊕ ℂ (α₁ + α₂)`. -/
theorem c2QuadForm_eq_c2NormSq (z : Fin 2 → ℂ) :
    c2QuadForm z = c2NormSq (z 0 • α₁ + z 1 • (α₁ + α₂)) := by
  have hv : z 0 • α₁ + z 1 • (α₁ + α₂) = (0, ![z 0, z 1], 0) := by
    rw [← α₁₂_def, α₁_def, α₁₂_eq]
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    funext i; fin_cases i <;> simp
  rw [hv, c2NormSq_mk, c2QuadForm_apply]; simp; ring

/-! ### 2. Weyl Translation Sum $F^{[K]}_{n_1,n_2}$ and Numerator $A^{[K]}_{n_1,n_2}$ -/

/-- The four elements of the finite Weyl subgroup `⟨r_{α₁}, r_{α₁ + α₂}⟩ ≃ (ℤ/2ℤ)²` of
`W_{(u=1)}`, indexed by `s₁, s₂ : Bool`. -/
def c2FiniteWeyl : Bool → Bool → (C2Cartan →ₗ[ℂ] C2Cartan)
  | false, false => LinearMap.id
  | true, false => c2Refl α₁
  | false, true => c2Refl (α₁ + α₂)
  | true, true => (c2Refl α₁).comp (c2Refl (α₁ + α₂))

theorem c2FiniteWeyl_false_false : c2FiniteWeyl false false = LinearMap.id := by rfl
theorem c2FiniteWeyl_true_false : c2FiniteWeyl true false = c2Refl α₁ := by rfl
theorem c2FiniteWeyl_false_true : c2FiniteWeyl false true = c2Refl (α₁ + α₂) := by rfl
theorem c2FiniteWeyl_true_true :
    c2FiniteWeyl true true = (c2Refl α₁).comp (c2Refl (α₁ + α₂)) := by rfl

/-- The Weyl translation sum
`F^{[K]}_{n₁,n₂}(τ, z, t) = q^{|Λ̄+ρ̄|²/(2(K+3))} ∑_{j,k ∈ ℤ} e^{t_{2jα₁+2k(α₁+α₂)}(Λ+ρ)(h)}`. -/
def c2WeylTransSum (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) : ℂ :=
  cexp (2 * π * I * (τ : ℂ) *
      (c2NormSq (finitePart (admissibleWeight (K : ℚ) n₁ n₂ + ρ)) / (2 * ((K : ℂ) + 3)))) *
    ∑' p : ℤ × ℤ, cexp (c2Inner
      (c2Trans ((2 * (p.1 : ℂ)) • α₁ + (2 * (p.2 : ℂ)) • (α₁ + α₂))
        (admissibleWeight (K : ℚ) n₁ n₂ + ρ)) (c2Coord τ z t))

theorem c2WeylTransSum_def (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylTransSum K n₁ n₂ τ z t =
      cexp (2 * π * I * (τ : ℂ) *
          (c2NormSq (finitePart (admissibleWeight (K : ℚ) n₁ n₂ + ρ)) / (2 * ((K : ℂ) + 3)))) *
        ∑' p : ℤ × ℤ, cexp (c2Inner
          (c2Trans ((2 * (p.1 : ℂ)) • α₁ + (2 * (p.2 : ℂ)) • (α₁ + α₂))
            (admissibleWeight (K : ℚ) n₁ n₂ + ρ)) (c2Coord τ z t)) := by rfl

/-- The admissible Weyl–Kac numerator
`A^{[K]}_{n₁,n₂}(τ, z, t) = q^{|Λ̄+ρ̄|²/(2(K+3))} ∑_{w ∈ W_{(u=1)}} ε(w) e^{w(Λ+ρ)(h)}`
for `W_{(u=1)} = T_{u=1} ⋊ ⟨r_{α₁}, r_{α₁ + α₂}⟩`. -/
def c2WeylNumerator (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) : ℂ :=
  ∑ s₁ : Bool, ∑ s₂ : Bool, (if xor s₁ s₂ then (-1 : ℂ) else 1) *
    (cexp (2 * π * I * (τ : ℂ) *
        (c2NormSq (finitePart (admissibleWeight (K : ℚ) n₁ n₂ + ρ)) / (2 * ((K : ℂ) + 3)))) *
      ∑' p : ℤ × ℤ, cexp (c2Inner
        (c2Trans ((2 * (p.1 : ℂ)) • α₁ + (2 * (p.2 : ℂ)) • (α₁ + α₂))
          (c2FiniteWeyl s₁ s₂ (admissibleWeight (K : ℚ) n₁ n₂ + ρ))) (c2Coord τ z t)))

theorem c2WeylNumerator_def (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylNumerator K n₁ n₂ τ z t =
      ∑ s₁ : Bool, ∑ s₂ : Bool, (if xor s₁ s₂ then (-1 : ℂ) else 1) *
        (cexp (2 * π * I * (τ : ℂ) *
            (c2NormSq (finitePart (admissibleWeight (K : ℚ) n₁ n₂ + ρ)) / (2 * ((K : ℂ) + 3)))) *
          ∑' p : ℤ × ℤ, cexp (c2Inner
            (c2Trans ((2 * (p.1 : ℂ)) • α₁ + (2 * (p.2 : ℂ)) • (α₁ + α₂))
              (c2FiniteWeyl s₁ s₂ (admissibleWeight (K : ℚ) n₁ n₂ + ρ)))
            (c2Coord τ z t))) := by rfl

private lemma c2FiniteWeyl_admissibleWeight_add_ρ (s₁ s₂ : Bool) (K : ℤ) (n₁ n₂ : ℕ) :
    c2FiniteWeyl s₁ s₂ (admissibleWeight (K : ℚ) n₁ n₂ + ρ) =
      ((K : ℂ) + 3) • Λ₀ +
        (((if s₁ then -(n₁ : ℤ) else (n₁ : ℤ) : ℤ) : ℂ) / 2) • α₁ +
        (((if s₂ then -(n₂ : ℤ) else (n₂ : ℤ) : ℤ) : ℂ) / 2) • (α₁ + α₂) := by
  rw [admissibleWeight_add_ρ, Rat.cast_intCast]
  have h1 : ∀ a b c : ℂ, c2Refl α₁ (a • Λ₀ + b • α₁ + c • (α₁ + α₂)) =
      a • Λ₀ + (-b) • α₁ + c • (α₁ + α₂) := fun a b c ↦ by
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      c2Refl_α₁_Λ₀, c2Refl_α₁_α₁, c2Refl_α₁_α₁₂, smul_neg, ← _root_.neg_smul]
  have h2 : ∀ a b c : ℂ, c2Refl (α₁ + α₂) (a • Λ₀ + b • α₁ + c • (α₁ + α₂)) =
      a • Λ₀ + b • α₁ + (-c) • (α₁ + α₂) := fun a b c ↦ by
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      c2Refl_α₁₂_Λ₀, c2Refl_α₁₂_α₁, c2Refl_α₁₂_α₁₂, smul_neg, ← _root_.neg_smul]
  cases s₁ <;> cases s₂
  · simp [c2FiniteWeyl_false_false]
  · rw [c2FiniteWeyl_false_true, h2]; simp [neg_div]
  · rw [c2FiniteWeyl_true_false, h1]; simp [neg_div]
  · rw [c2FiniteWeyl_true_true, LinearMap.comp_apply, h2, h1]; simp [neg_div]

private lemma c2Inner_c2Trans_shifted_c2Coord (K j₁ j₂ : ℤ) (p : ℤ × ℤ)
    (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2Inner (c2Trans ((2 * (p.1 : ℂ)) • α₁ + (2 * (p.2 : ℂ)) • (α₁ + α₂))
        (((K : ℂ) + 3) • Λ₀ + ((j₁ : ℂ) / 2) • α₁ + ((j₂ : ℂ) / 2) • (α₁ + α₂)))
      (c2Coord τ z t) =
      2 * π * I * ((K : ℂ) + 3) * t +
        2 * π * I * (2 * ((K : ℂ) + 3) * (p.1 : ℂ) + (j₁ : ℂ) / 2) * z 0 +
        2 * π * I * (2 * ((K : ℂ) + 3) * (p.2 : ℂ) + (j₂ : ℂ) / 2) * z 1 +
        2 * π * I * (τ : ℂ) *
          (2 * ((K : ℂ) + 3) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
            (j₁ : ℂ) * (p.1 : ℂ) + (j₂ : ℂ) * (p.2 : ℂ)) := by
  have ht : c2Trans ((2 * (p.1 : ℂ)) • α₁ + (2 * (p.2 : ℂ)) • (α₁ + α₂))
      (((K : ℂ) + 3) • Λ₀ + ((j₁ : ℂ) / 2) • α₁ + ((j₂ : ℂ) / 2) • (α₁ + α₂)) =
      ((K : ℂ) + 3) • (Λ₀ + (2 * (p.1 : ℂ)) • α₁ + (2 * (p.2 : ℂ)) • (α₁ + α₂) -
          (2 * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) • δ) +
        ((j₁ : ℂ) / 2) • (α₁ - (2 * (p.1 : ℂ)) • δ) +
        ((j₂ : ℂ) / 2) • ((α₁ + α₂) - (2 * (p.2 : ℂ)) • δ) := by
    rw [map_add, map_add, map_smul, map_smul, map_smul, c2Trans_Λ₀, c2Trans_α₁, c2Trans_α₁₂]
  rw [ht]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, c2Inner_Λ₀_c2Coord, c2Inner_α₁_c2Coord,
    c2Inner_α₂_c2Coord, c2Inner_δ_c2Coord]; ring

private lemma two_mul_toNat_cast {K : ℤ} (hK : -1 ≤ K) :
    ((2 * (K + 3).toNat : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) := by
  have h1 : ((K + 3).toNat : ℤ) = K + 3 := Int.toNat_of_nonneg (by omega)
  have h2 : ((K + 3).toNat : ℂ) = (K : ℂ) + 3 := by exact_mod_cast h1
  push_cast; rw [h2]

private lemma K_add_three_ne_zero {K : ℤ} (hK : -1 ≤ K) : ((K : ℂ) + 3) ≠ 0 := by
  exact_mod_cast (by omega : (K + 3 : ℤ) ≠ 0)

/-- Relation `A^{[K]}_{n₁,n₂} = ∑_{w ∈ ⟨r_{α₁}, r_{α₁+α₂}⟩} ε(w) w(F^{[K]}_{n₁,n₂})` between the
alternating Weyl numerator and the signed reflections of the translation sum `F`. -/
theorem c2WeylNumerator_eq_altSum_c2WeylTransSum (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylNumerator K n₁ n₂ τ z t =
      c2WeylTransSum K n₁ n₂ τ z t - c2WeylTransSum K n₁ n₂ τ ![-z 0, z 1] t -
        c2WeylTransSum K n₁ n₂ τ ![z 0, -z 1] t + c2WeylTransSum K n₁ n₂ τ ![-z 0, -z 1] t := by
  have hterm : ∀ (s₁ s₂ : Bool),
      (∑' p : ℤ × ℤ, cexp (c2Inner
        (c2Trans ((2 * (p.1 : ℂ)) • α₁ + (2 * (p.2 : ℂ)) • (α₁ + α₂))
          (c2FiniteWeyl s₁ s₂ (admissibleWeight (K : ℚ) n₁ n₂ + ρ))) (c2Coord τ z t))) =
      ∑' p : ℤ × ℤ, cexp (c2Inner
        (c2Trans ((2 * (p.1 : ℂ)) • α₁ + (2 * (p.2 : ℂ)) • (α₁ + α₂))
          (admissibleWeight (K : ℚ) n₁ n₂ + ρ))
        (c2Coord τ ![if s₁ then -z 0 else z 0, if s₂ then -z 1 else z 1] t)) := by
    intro s₁ s₂
    let e₁ : ℤ ≃ ℤ := if s₁ then Equiv.neg ℤ else Equiv.refl ℤ
    let e₂ : ℤ ≃ ℤ := if s₂ then Equiv.neg ℤ else Equiv.refl ℤ
    rw [← (Equiv.prodCongr e₁ e₂).tsum_eq]
    refine tsum_congr fun p ↦ congrArg cexp ?_
    rw [c2FiniteWeyl_admissibleWeight_add_ρ, admissibleWeight_add_ρ, Rat.cast_intCast]
    have hL := c2Inner_c2Trans_shifted_c2Coord K (if s₁ then -(n₁ : ℤ) else (n₁ : ℤ))
      (if s₂ then -(n₂ : ℤ) else (n₂ : ℤ)) (e₁ p.1, e₂ p.2) τ z t
    have hR := c2Inner_c2Trans_shifted_c2Coord K (n₁ : ℤ) (n₂ : ℤ) p τ
      ![if s₁ then -z 0 else z 0, if s₂ then -z 1 else z 1] t
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Int.cast_natCast] at hL hR ⊢
    rw [hL, hR]; cases s₁ <;> cases s₂ <;> simp [e₁, e₂] <;> ring
  rw [c2WeylNumerator_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [hterm, c2WeylTransSum_def, Bool.false_eq_true, ↓reduceIte, Bool.xor_false,
    Bool.xor_true, Bool.not_false, Bool.not_true, one_mul, neg_one_mul]
  rw [show ![z 0, z 1] = z from by funext i; fin_cases i <;> rfl]; ring

/-- Lemma 2.2(1) (`paper:eqn:2025-1101k1`): explicit double-series expansion of `F^{[K]}_{n₁,n₂}`
at integer level `K ≥ -1`. -/
theorem lemma_F_eq_tsum {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylTransSum K n₁ n₂ τ z t =
      cexp (c2Inner (((K : ℂ) + 3) • Λ₀) (c2Coord τ z t)) *
        ∑' p : ℤ × ℤ,
          cexp (c2Inner
            ((2 * ((K : ℂ) + 3) * ((p.1 : ℂ) + (n₁ : ℂ) / (4 * ((K : ℂ) + 3)))) • α₁ +
              (2 * ((K : ℂ) + 3) * ((p.2 : ℂ) + (n₂ : ℂ) / (4 * ((K : ℂ) + 3)))) • (α₁ + α₂))
            (c2Coord τ z t)) *
          cexp (2 * π * I * (τ : ℂ) *
            (2 * ((K : ℂ) + 3) * ((p.1 : ℂ) + (n₁ : ℂ) / (4 * ((K : ℂ) + 3))) ^ 2 +
              2 * ((K : ℂ) + 3) * ((p.2 : ℂ) + (n₂ : ℂ) / (4 * ((K : ℂ) + 3))) ^ 2)) := by
  have hK3 : ((K : ℂ) + 3) ≠ 0 := K_add_three_ne_zero hK
  rw [c2WeylTransSum_def, c2NormSq_finitePart_admissibleWeight_add_ρ, admissibleWeight_add_ρ,
    Rat.cast_intCast, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hL := c2Inner_c2Trans_shifted_c2Coord K (n₁ : ℤ) (n₂ : ℤ) p τ z t
  simp only [Int.cast_natCast] at hL
  rw [hL, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    c2Inner_Λ₀_c2Coord, c2Inner_α₁_c2Coord, c2Inner_α₂_c2Coord]
  congr 1; field_simp [hK3]; ring

/-- Lemma 2.2(1) in Kac theta form: `F^{[K]}_{n₁,n₂}` factors into level-`2(K+3)` Kac theta
functions. -/
theorem lemma_F_eq_kacTheta {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylTransSum K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 3) * t) *
        kacTheta (n₁ : ℤ) (2 * (K + 3).toNat) τ (z 0) *
        kacTheta (n₂ : ℤ) (2 * (K + 3).toNat) τ (z 1) := by
  set m : ℕ := 2 * (K + 3).toNat
  have hm : 0 < m := by omega
  have hmC : (m : ℂ) = 2 * ((K : ℂ) + 3) := two_mul_toNat_cast hK
  have hK3 : ((K : ℂ) + 3) ≠ 0 := K_add_three_ne_zero hK
  rw [c2WeylTransSum_def, c2NormSq_finitePart_admissibleWeight_add_ρ, admissibleWeight_add_ρ,
    Rat.cast_intCast, mul_assoc (cexp (2 * π * I * ((K : ℂ) + 3) * t)), kacTheta_apply,
    kacTheta_apply,
    tsum_mul_tsum_of_summable_norm (summable_norm_iff.mpr (summable_kacTheta_term hm n₁ τ (z 0)))
      (summable_norm_iff.mpr (summable_kacTheta_term hm n₂ τ (z 1))),
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hL := c2Inner_c2Trans_shifted_c2Coord K (n₁ : ℤ) (n₂ : ℤ) p τ z t
  simp only [Int.cast_natCast] at hL
  rw [hL, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; rw [hmC]; push_cast; field_simp [hK3]; ring

/-- Eq. (2.11) (`paper:eqn:2025-1031j`): Kac theta factorization of the admissible Weyl numerator
`A^{[K]}_{n₁,n₂}` at integer level `K ≥ -1`. -/
theorem c2WeylNumerator_eq_kacTheta {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylNumerator K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 3) * t) *
        (kacTheta (n₁ : ℤ) (2 * (K + 3).toNat) τ (z 0) -
          kacTheta (-(n₁ : ℤ)) (2 * (K + 3).toNat) τ (z 0)) *
        (kacTheta (n₂ : ℤ) (2 * (K + 3).toNat) τ (z 1) -
          kacTheta (-(n₂ : ℤ)) (2 * (K + 3).toNat) τ (z 1)) := by
  rw [c2WeylNumerator_eq_altSum_c2WeylTransSum, lemma_F_eq_kacTheta hK, lemma_F_eq_kacTheta hK,
    lemma_F_eq_kacTheta hK, lemma_F_eq_kacTheta hK]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    kacTheta_neg_z]; ring

/-- Lemma 2.2(2) (`paper:eqn:2025-1101k2`): explicit alternating double-series expansion of
`A^{[K]}_{n₁,n₂}` at integer level `K ≥ -1`. -/
theorem lemma_A_eq_tsum {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylNumerator K n₁ n₂ τ z t =
      cexp (c2Inner (((K : ℂ) + 3) • Λ₀) (c2Coord τ z t)) *
        ∑' p : ℤ × ℤ,
          (cexp (c2Inner
              ((2 * ((K : ℂ) + 3) * ((p.1 : ℂ) + (n₁ : ℂ) / (4 * ((K : ℂ) + 3)))) • α₁)
              (c2Coord τ z t)) -
            cexp (c2Inner
              ((-(2 * ((K : ℂ) + 3) * ((p.1 : ℂ) + (n₁ : ℂ) / (4 * ((K : ℂ) + 3))))) • α₁)
              (c2Coord τ z t))) *
          (cexp (c2Inner
              ((2 * ((K : ℂ) + 3) * ((p.2 : ℂ) + (n₂ : ℂ) / (4 * ((K : ℂ) + 3)))) • (α₁ + α₂))
              (c2Coord τ z t)) -
            cexp (c2Inner
              ((-(2 * ((K : ℂ) + 3) * ((p.2 : ℂ) + (n₂ : ℂ) / (4 * ((K : ℂ) + 3))))) •
                (α₁ + α₂)) (c2Coord τ z t))) *
          cexp (2 * π * I * (τ : ℂ) *
            (2 * ((K : ℂ) + 3) * ((p.1 : ℂ) + (n₁ : ℂ) / (4 * ((K : ℂ) + 3))) ^ 2 +
              2 * ((K : ℂ) + 3) * ((p.2 : ℂ) + (n₂ : ℂ) / (4 * ((K : ℂ) + 3))) ^ 2)) := by
  set m : ℕ := 2 * (K + 3).toNat
  have hm : 0 < m := by omega
  have hmC : (m : ℂ) = 2 * ((K : ℂ) + 3) := two_mul_toNat_cast hK
  have hK3 : ((K : ℂ) + 3) ≠ 0 := K_add_three_ne_zero hK
  let f : ℕ → ℂ → ℤ → ℂ := fun n w j ↦ cexp
    (2 * π * I * (m : ℂ) * ((j : ℂ) + ((n : ℤ) : ℂ) / (2 * (m : ℂ))) * w +
      2 * π * I * (m : ℂ) * ((j : ℂ) + ((n : ℤ) : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ))
  have hf : ∀ (n : ℕ) (w : ℂ), Summable (f n w) :=
    fun n w ↦ summable_kacTheta_term hm (n : ℤ) τ w
  have hsub : ∀ (n : ℕ) (w : ℂ),
      kacTheta (n : ℤ) m τ w - kacTheta (-(n : ℤ)) m τ w = ∑' j : ℤ, (f n w j - f n (-w) j) :=
    fun n w ↦ by
      rw [← kacTheta_neg_z (n : ℤ) m τ w, kacTheta_apply, kacTheta_apply]
      exact ((hf n w).tsum_sub (hf n (-w))).symm
  rw [c2WeylNumerator_eq_kacTheta hK, mul_assoc, hsub n₁ (z 0), hsub n₂ (z 1),
    tsum_mul_tsum_of_summable_norm (summable_norm_iff.mpr ((hf n₁ (z 0)).sub (hf n₁ (-z 0))))
      (summable_norm_iff.mpr ((hf n₂ (z 1)).sub (hf n₂ (-z 1))))]
  have hΛ : cexp (2 * π * I * ((K : ℂ) + 3) * t) =
      cexp (c2Inner (((K : ℂ) + 3) • Λ₀) (c2Coord τ z t)) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, c2Inner_Λ₀_c2Coord]; congr 1; ring
  rw [hΛ]; congr 1; refine tsum_congr fun p ↦ ?_
  simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul,
    c2Inner_α₁_c2Coord, c2Inner_α₁₂_c2Coord, hmC, Int.cast_natCast, Complex.exp_add]
  have hq :
      cexp (2 * π * I * (τ : ℂ) *
        (2 * ((K : ℂ) + 3) * ((p.1 : ℂ) + (n₁ : ℂ) / (4 * ((K : ℂ) + 3))) ^ 2 +
          2 * ((K : ℂ) + 3) * ((p.2 : ℂ) + (n₂ : ℂ) / (4 * ((K : ℂ) + 3))) ^ 2)) =
      cexp (2 * π * I * (2 * ((K : ℂ) + 3)) *
          ((p.1 : ℂ) + (n₁ : ℂ) / (2 * (2 * ((K : ℂ) + 3)))) ^ 2 * (τ : ℂ)) *
        cexp (2 * π * I * (2 * ((K : ℂ) + 3)) *
          ((p.2 : ℂ) + (n₂ : ℂ) / (2 * (2 * ((K : ℂ) + 3)))) ^ 2 * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hK3]; ring
  have harg : ∀ (k : ℤ) (n : ℕ) (w : ℂ),
      2 * ((K : ℂ) + 3) * ((k : ℂ) + (n : ℂ) / (4 * ((K : ℂ) + 3))) * (2 * π * I * w) =
      2 * π * I * (2 * ((K : ℂ) + 3)) * ((k : ℂ) + (n : ℂ) / (2 * (2 * ((K : ℂ) + 3)))) * w :=
    fun k n w ↦ by field_simp [hK3]; ring
  have harg' : ∀ (k : ℤ) (n : ℕ) (w : ℂ),
      -(2 * ((K : ℂ) + 3) * ((k : ℂ) + (n : ℂ) / (4 * ((K : ℂ) + 3)))) * (2 * π * I * w) =
      2 * π * I * (2 * ((K : ℂ) + 3)) * ((k : ℂ) + (n : ℂ) / (2 * (2 * ((K : ℂ) + 3)))) * (-w) :=
    fun k n w ↦ by field_simp [hK3]; ring
  rw [hq, harg p.1 n₁ (z 0), harg' p.1 n₁ (z 0), harg p.2 n₂ (z 1), harg' p.2 n₂ (z 1)]; ring

/-- The time-rescaled numerator `A'^{[K]}_{n₁,n₂}(τ, z, t) = A^{[K]}_{n₁,n₂}(τ, z, 2t)` of
Proposition 3.1(1). -/
def printedWeylNumeratorPrime (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) : ℂ :=
  c2WeylNumerator K n₁ n₂ τ z (2 * t)

theorem printedWeylNumeratorPrime_def (K : ℤ) (n₁ n₂ : ℕ) :
    printedWeylNumeratorPrime K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2WeylNumerator K n₁ n₂ τ z (2 * t) := by rfl

@[simp] theorem printedWeylNumeratorPrime_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    printedWeylNumeratorPrime K n₁ n₂ τ z t = c2WeylNumerator K n₁ n₂ τ z (2 * t) := by rfl

/-- Proposition 3.1(1) (`paper:eqn:2025-1105c1`): factorization of `A'^{[K]}_{n₁,n₂}` into
extended Kac theta functions `extendedKacTheta`. -/
theorem printedWeylNumeratorPrime_eq_extendedKacTheta {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ)
    (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    printedWeylNumeratorPrime K n₁ n₂ τ z t =
      (extendedKacTheta (n₁ : ℤ) (2 * (K + 3).toNat) τ (z 0) t -
        extendedKacTheta (-(n₁ : ℤ)) (2 * (K + 3).toNat) τ (z 0) t) *
      (extendedKacTheta (n₂ : ℤ) (2 * (K + 3).toNat) τ (z 1) t -
        extendedKacTheta (-(n₂ : ℤ)) (2 * (K + 3).toNat) τ (z 1) t) := by
  rw [printedWeylNumeratorPrime_apply, c2WeylNumerator_eq_kacTheta hK]
  simp only [extendedKacTheta_apply, two_mul_toNat_cast hK]
  have hexp : cexp (2 * π * I * ((K : ℂ) + 3) * (2 * t)) =
      cexp (π * I * (2 * ((K : ℂ) + 3)) * t) * cexp (π * I * (2 * ((K : ℂ) + 3)) * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Scaling comparison between `printedWeylNumeratorPrime` and `c2WeylNumerator`. -/
theorem printedWeylNumeratorPrime_eq_cexp_mul {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ)
    (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    printedWeylNumeratorPrime K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 3) * t) * c2WeylNumerator K n₁ n₂ τ z t := by
  rw [printedWeylNumeratorPrime_apply, c2WeylNumerator_eq_kacTheta hK,
    c2WeylNumerator_eq_kacTheta hK,
    show cexp (2 * π * I * ((K : ℂ) + 3) * (2 * t)) =
      cexp (2 * π * I * ((K : ℂ) + 3) * t) * cexp (2 * π * I * ((K : ℂ) + 3) * t) by
      rw [← Complex.exp_add]; congr 1; ring]; ring

/-! ### 3. Weyl Denominator $R$ of $C_2^{(1)}$ from Positive Roots (Proposition 3.2(1)) -/

/-- The affine Weyl–Kac denominator `R(τ, z, t)` of `C₂⁽¹⁾`, defined directly as the Kac
product over all positive roots (imaginary roots `n δ` of multiplicity `2` and real roots
`n δ ± α` for `α ∈ {α₁, α₂, α₁ + α₂, 2α₁ + α₂}`). -/
def c2WeylDenominator (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) : ℂ :=
  let q := cexp (2 * π * I * (τ : ℂ))
  cexp (2 * π * I * (τ : ℂ) * (c2NormSq ρ / (2 * c2Inner ρ δ))) *
    cexp (c2Inner ρ (c2Coord τ z t)) *
    ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 2 *
      ((1 - q ^ n * cexp (-c2Inner α₁ (c2Coord τ z t))) *
        (1 - q ^ (n + 1) * cexp (c2Inner α₁ (c2Coord τ z t)))) *
      ((1 - q ^ n * cexp (-c2Inner α₂ (c2Coord τ z t))) *
        (1 - q ^ (n + 1) * cexp (c2Inner α₂ (c2Coord τ z t)))) *
      ((1 - q ^ n * cexp (-c2Inner (α₁ + α₂) (c2Coord τ z t))) *
        (1 - q ^ (n + 1) * cexp (c2Inner (α₁ + α₂) (c2Coord τ z t)))) *
      ((1 - q ^ n * cexp (-c2Inner θ (c2Coord τ z t))) *
        (1 - q ^ (n + 1) * cexp (c2Inner θ (c2Coord τ z t))))

theorem c2WeylDenominator_def (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylDenominator τ z t =
      let q := cexp (2 * π * I * (τ : ℂ))
      cexp (2 * π * I * (τ : ℂ) * (c2NormSq ρ / (2 * c2Inner ρ δ))) *
        cexp (c2Inner ρ (c2Coord τ z t)) *
        ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 2 *
          ((1 - q ^ n * cexp (-c2Inner α₁ (c2Coord τ z t))) *
            (1 - q ^ (n + 1) * cexp (c2Inner α₁ (c2Coord τ z t)))) *
          ((1 - q ^ n * cexp (-c2Inner α₂ (c2Coord τ z t))) *
            (1 - q ^ (n + 1) * cexp (c2Inner α₂ (c2Coord τ z t)))) *
          ((1 - q ^ n * cexp (-c2Inner (α₁ + α₂) (c2Coord τ z t))) *
            (1 - q ^ (n + 1) * cexp (c2Inner (α₁ + α₂) (c2Coord τ z t)))) *
          ((1 - q ^ n * cexp (-c2Inner θ (c2Coord τ z t))) *
            (1 - q ^ (n + 1) * cexp (c2Inner θ (c2Coord τ z t)))) := by rfl

private lemma multipliable_one_sub_pow_mul_const {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    Multipliable fun n : ℕ ↦ 1 - q ^ n * u :=
  multipliable_one_sub_of_summable <| by
    simpa [norm_mul, norm_pow, mul_comm] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖u‖

private lemma multipliable_bilateral (τ : ℍ) (w : ℂ) :
    Multipliable fun n : ℕ ↦
      (1 - cexp (2 * π * I * (τ : ℂ)) ^ n * cexp (-2 * π * I * w)) *
      (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1) * cexp (2 * π * I * w)) := by
  have hq : ‖cexp (2 * π * I * (τ : ℂ))‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  refine (multipliable_one_sub_pow_mul_const hq _).mul ?_
  exact (multipliable_one_sub_pow_mul_const hq
    (cexp (2 * π * I * (τ : ℂ)) * cexp (2 * π * I * w))).congr fun n ↦ by rw [pow_succ]; ring

/-- Proposition 3.2(1) (`prop:2025-727a`(1), exact sign from `α₂(h) = 2πi(z₁ - z₀)`):
Mumford theta factorization of the `C₂⁽¹⁾` affine Weyl denominator `R`. -/
theorem c2WeylDenominator_eq_mumfordTheta (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylDenominator τ z t =
      cexp (6 * π * I * t) / ModularForm.eta (τ : ℂ) ^ 2 * mumfordTheta 1 1 τ (z 0) *
        mumfordTheta 1 1 τ (z 1) * mumfordTheta 1 1 τ (z 1 - z 0) *
        mumfordTheta 1 1 τ (z 0 + z 1) := by
  set q := cexp (2 * π * I * (τ : ℂ))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have heta_ne : ModularForm.eta (τ : ℂ) ≠ 0 := eta_ne_zero τ.im_pos
  have hneg : ∀ w : ℂ, -(2 * π * I * w) = -2 * π * I * w := fun w ↦ by ring
  rw [c2WeylDenominator_def, c2NormSq_ρ, c2Inner_ρ_δ, c2Inner_ρ_c2Coord]
  have hmE : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := multipliable_one_sub_pow hq
  have hmE2 : Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ 2 := by simpa only [sq] using hmE.mul hmE
  have hm1 := multipliable_bilateral τ (z 0); have hm2 := multipliable_bilateral τ (z 1 - z 0)
  have hm3 := multipliable_bilateral τ (z 1); have hm4 := multipliable_bilateral τ (z 0 + z 1)
  have hE2 : (∏' n : ℕ, (1 - q ^ (n + 1)) ^ 2) = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 := by
    simp only [sq]; exact hmE.tprod_mul hmE
  have hprod :
      (∏' n : ℕ, (1 - q ^ (n + 1)) ^ 2 *
        ((1 - q ^ n * cexp (-c2Inner α₁ (c2Coord τ z t))) *
          (1 - q ^ (n + 1) * cexp (c2Inner α₁ (c2Coord τ z t)))) *
        ((1 - q ^ n * cexp (-c2Inner α₂ (c2Coord τ z t))) *
          (1 - q ^ (n + 1) * cexp (c2Inner α₂ (c2Coord τ z t)))) *
        ((1 - q ^ n * cexp (-c2Inner (α₁ + α₂) (c2Coord τ z t))) *
          (1 - q ^ (n + 1) * cexp (c2Inner (α₁ + α₂) (c2Coord τ z t)))) *
        ((1 - q ^ n * cexp (-c2Inner θ (c2Coord τ z t))) *
          (1 - q ^ (n + 1) * cexp (c2Inner θ (c2Coord τ z t))))) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - q ^ n * cexp (-2 * π * I * z 0)) *
          (1 - q ^ (n + 1) * cexp (2 * π * I * z 0))) *
        (∏' n : ℕ, (1 - q ^ n * cexp (-2 * π * I * (z 1 - z 0))) *
          (1 - q ^ (n + 1) * cexp (2 * π * I * (z 1 - z 0)))) *
        (∏' n : ℕ, (1 - q ^ n * cexp (-2 * π * I * z 1)) *
          (1 - q ^ (n + 1) * cexp (2 * π * I * z 1))) *
        (∏' n : ℕ, (1 - q ^ n * cexp (-2 * π * I * (z 0 + z 1))) *
          (1 - q ^ (n + 1) * cexp (2 * π * I * (z 0 + z 1)))) := by
    rw [← hE2, ← hmE2.tprod_mul hm1, ← (hmE2.mul hm1).tprod_mul hm2,
      ← ((hmE2.mul hm1).mul hm2).tprod_mul hm3,
      ← (((hmE2.mul hm1).mul hm2).mul hm3).tprod_mul hm4]
    exact tprod_congr fun n ↦ by
      rw [c2Inner_α₁_c2Coord, c2Inner_α₂_c2Coord, c2Inner_α₁₂_c2Coord, c2Inner_θ_c2Coord,
        hneg, hneg, hneg, hneg]
  change _ * _ * _ = _
  rw [hprod, tprod_eq_mumfordTheta_one_one_div_eta τ (z 0),
    tprod_eq_mumfordTheta_one_one_div_eta τ (z 1 - z 0),
    tprod_eq_mumfordTheta_one_one_div_eta τ (z 1),
    tprod_eq_mumfordTheta_one_one_div_eta τ (z 0 + z 1)]
  have hEuler : (∏' n : ℕ, (1 - q ^ (n + 1))) =
      ModularForm.eta (τ : ℂ) * cexp (-2 * π * I * (τ : ℂ) / 24) := by
    have hinv : cexp (-2 * π * I * (τ : ℂ) / 24) * cexp (2 * π * I * (τ : ℂ) / 24) = 1 := by
      rw [← Complex.exp_add, show -2 * π * I * (τ : ℂ) / 24 + 2 * π * I * (τ : ℂ) / 24 = 0 by ring,
        Complex.exp_zero]
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod (τ : ℂ), mul_comm _ (cexp _), ← mul_assoc, hinv,
      one_mul]
  rw [hEuler]
  set c₀ := cexp (2 * π * I * (τ : ℂ) * (5 / 2 / (2 * 3))) *
    cexp (6 * π * I * t + π * I * (z 0 + 3 * z 1)) * cexp (-2 * π * I * (τ : ℂ) / 24) ^ 2 *
    cexp (-π * I * z 0) * cexp (-π * I * (τ : ℂ) / 6) *
    cexp (-π * I * (z 1 - z 0)) * cexp (-π * I * (τ : ℂ) / 6) *
    cexp (-π * I * z 1) * cexp (-π * I * (τ : ℂ) / 6) *
    cexp (-π * I * (z 0 + z 1)) * cexp (-π * I * (τ : ℂ) / 6)
  have hexp : c₀ = cexp (6 * π * I * t) := by
    simp only [c₀, sq, ← Complex.exp_add]; congr 1; ring
  have hI4 : (-I) ^ 4 = (1 : ℂ) := by simp [pow_succ]
  calc _ = (-I) ^ 4 * c₀ / ModularForm.eta (τ : ℂ) ^ 2 *
          mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) *
          mumfordTheta 1 1 τ (z 1 - z 0) * mumfordTheta 1 1 τ (z 0 + z 1) := by
        simp only [c₀]; field_simp [heta_ne]
    _ = _ := by rw [hI4, hexp, one_mul]

/-- Proposition 3.2(1) (`eqn:2025-727a1`) with `ϑ₁₁(τ, z₀ - z₁)` showing the exact overall
minus sign relative to the printed expression (from `ϑ₁₁(τ, z₁ - z₀) = -ϑ₁₁(τ, z₀ - z₁)`). -/
theorem c2WeylDenominator_eq_neg_printed (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylDenominator τ z t =
      -(cexp (6 * π * I * t) / ModularForm.eta (τ : ℂ) ^ 2 * mumfordTheta 1 1 τ (z 0) *
        mumfordTheta 1 1 τ (z 1) * mumfordTheta 1 1 τ (z 0 - z 1) *
        mumfordTheta 1 1 τ (z 0 + z 1)) := by
  have hodd : mumfordTheta 1 1 τ (z 1 - z 0) = -mumfordTheta 1 1 τ (z 0 - z 1) := by
    have h := mumfordTheta_neg_z 1 1 τ (z 0 - z 1); rw [neg_sub] at h; simpa using h
  rw [c2WeylDenominator_eq_mumfordTheta, hodd]; ring

/-- Extended-theta form of the `C₂⁽¹⁾` Weyl denominator `R` with argument `z₁ - z₀`. -/
theorem c2WeylDenominator_eq_extendedMumfordTheta (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylDenominator τ z t =
      1 / extendedEta τ t ^ 2 * extendedMumfordTheta 1 1 τ (z 0) t *
        extendedMumfordTheta 1 1 τ (z 1) t * extendedMumfordTheta 1 1 τ (z 1 - z 0) t *
        extendedMumfordTheta 1 1 τ (z 0 + z 1) t := by
  rw [c2WeylDenominator_eq_mumfordTheta]
  simp only [extendedEta_apply, extendedMumfordTheta_apply]
  have hexp : cexp (2 * π * I * t) ^ 4 = cexp (6 * π * I * t) * cexp (π * I * t) ^ 2 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  have h2 : cexp (π * I * t * 2) = cexp (2 * π * I * t) := by congr 1; ring
  field_simp [eta_ne_zero τ.im_pos, Complex.exp_ne_zero (π * I * t)]; rw [h2, hexp]; ring

/-- Proposition 3.2(1) (`eqn:2025-727a1`) in extended-theta form with `z₀ - z₁` and explicit
minus sign. -/
theorem c2WeylDenominator_eq_neg_extendedMumfordTheta (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    c2WeylDenominator τ z t =
      -(1 / extendedEta τ t ^ 2 * extendedMumfordTheta 1 1 τ (z 0) t *
        extendedMumfordTheta 1 1 τ (z 1) t * extendedMumfordTheta 1 1 τ (z 0 - z 1) t *
        extendedMumfordTheta 1 1 τ (z 0 + z 1) t) := by
  have hodd : extendedMumfordTheta 1 1 τ (z 1 - z 0) t =
      -extendedMumfordTheta 1 1 τ (z 0 - z 1) t := by
    have h := extendedMumfordTheta_neg_z 1 1 τ (z 0 - z 1) t; rw [neg_sub] at h; simpa using h
  rw [c2WeylDenominator_eq_extendedMumfordTheta, hodd]; ring

/-- Nonvanishing of `c2WeylDenominator` off the affine root hyperplanes
`z₀, z₁, z₁ - z₀, z₀ + z₁ ∈ ℤ τ + ℤ`. -/
theorem c2WeylDenominator_ne_zero (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ)
    (hz₀ : ∀ m n : ℤ, z 0 ≠ (m : ℂ) * (τ : ℂ) + (n : ℂ))
    (hz₁ : ∀ m n : ℤ, z 1 ≠ (m : ℂ) * (τ : ℂ) + (n : ℂ))
    (hz₁₀ : ∀ m n : ℤ, z 1 - z 0 ≠ (m : ℂ) * (τ : ℂ) + (n : ℂ))
    (hz₀₁ : ∀ m n : ℤ, z 0 + z 1 ≠ (m : ℂ) * (τ : ℂ) + (n : ℂ)) :
    c2WeylDenominator τ z t ≠ 0 := by
  rw [c2WeylDenominator_eq_mumfordTheta]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 (eta_ne_zero τ.im_pos)))
    (mumfordTheta_one_one_ne_zero τ (z 0) hz₀))
    (mumfordTheta_one_one_ne_zero τ (z 1) hz₁))
    (mumfordTheta_one_one_ne_zero τ (z 1 - z 0) hz₁₀))
    (mumfordTheta_one_one_ne_zero τ (z 0 + z 1) hz₀₁)

private lemma quarter_multiple_ne_lattice (a : ℤ) (ha : ¬ (4 : ℤ) ∣ a) (m n : ℤ) :
    (a : ℂ) / 4 ≠ (m : ℂ) * (UpperHalfPlane.I : ℂ) + (n : ℂ) := by
  intro h
  have hre : (a : ℝ) / 4 = (n : ℝ) := by
    simpa [UpperHalfPlane.coe_I] using congrArg Complex.re h
  exact ha ⟨n, Int.cast_injective (α := ℝ) (by push_cast; linarith)⟩

/-- Concrete non-vacuity witness: `c2WeylDenominator` does not vanish at `(I, ![1/4, 1/2], 0)`. -/
theorem c2WeylDenominator_ne_zero_witness :
    c2WeylDenominator UpperHalfPlane.I ![1 / 4, 1 / 2] 0 ≠ 0 := by
  refine c2WeylDenominator_ne_zero UpperHalfPlane.I ![1 / 4, 1 / 2] 0 ?_ ?_ ?_ ?_
  · intro m n; simpa using quarter_multiple_ne_lattice 1 (by decide) m n
  · intro m n
    have h := quarter_multiple_ne_lattice 2 (by decide) m n
    rw [show ((2 : ℤ) : ℂ) / 4 = 1 / 2 by norm_num] at h; exact h
  · intro m n
    rw [show (![(1 / 4 : ℂ), 1 / 2] 1 - ![(1 / 4 : ℂ), 1 / 2] 0) = ((1 : ℤ) : ℂ) / 4 by norm_num]
    exact quarter_multiple_ne_lattice 1 (by decide) m n
  · intro m n
    rw [show (![(1 / 4 : ℂ), 1 / 2] 0 + ![(1 / 4 : ℂ), 1 / 2] 1) = ((3 : ℤ) : ℂ) / 4 by norm_num]
    exact quarter_multiple_ne_lattice 3 (by decide) m n

/-! ### 4. Admissible Character Definition (Proposition 3.3(1)) -/

/-- The modular-covariant admissible `C₂⁽¹⁾`-module character
`ch_{L(Λ^{[K]}_{n₁,n₂})}(τ, z, t) = A^{[K]}_{n₁,n₂}(τ, z, t) / R(τ, z, t)`. -/
def c2AdmissibleChar (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) : ℂ :=
  c2WeylNumerator K n₁ n₂ τ z t / c2WeylDenominator τ z t

theorem c2AdmissibleChar_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2AdmissibleChar K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2WeylNumerator K n₁ n₂ τ z t / c2WeylDenominator τ z t := by rfl

@[simp] theorem c2AdmissibleChar_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    c2AdmissibleChar K n₁ n₂ τ z t =
      c2WeylNumerator K n₁ n₂ τ z t / c2WeylDenominator τ z t := by rfl

/-- Explicit theta-quotient formula for `c2AdmissibleChar`, exhibiting the level-`K` factor
`e^{2πi K t}`. -/
theorem c2AdmissibleChar_eq_theta_div {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    c2AdmissibleChar K n₁ n₂ τ z t =
      cexp (2 * π * I * (K : ℂ) * t) * ModularForm.eta (τ : ℂ) ^ 2 *
        (kacTheta (n₁ : ℤ) (2 * (K + 3).toNat) τ (z 0) -
          kacTheta (-(n₁ : ℤ)) (2 * (K + 3).toNat) τ (z 0)) *
        (kacTheta (n₂ : ℤ) (2 * (K + 3).toNat) τ (z 1) -
          kacTheta (-(n₂ : ℤ)) (2 * (K + 3).toNat) τ (z 1)) /
        (mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) *
          mumfordTheta 1 1 τ (z 1 - z 0) * mumfordTheta 1 1 τ (z 0 + z 1)) := by
  rw [c2AdmissibleChar_apply, c2WeylNumerator_eq_kacTheta hK, c2WeylDenominator_eq_mumfordTheta]
  set E := ModularForm.eta (τ : ℂ)
  set A₁ := kacTheta (n₁ : ℤ) (2 * (K + 3).toNat) τ (z 0) -
    kacTheta (-(n₁ : ℤ)) (2 * (K + 3).toNat) τ (z 0)
  set A₂ := kacTheta (n₂ : ℤ) (2 * (K + 3).toNat) τ (z 1) -
    kacTheta (-(n₂ : ℤ)) (2 * (K + 3).toNat) τ (z 1)
  set D := mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) *
    mumfordTheta 1 1 τ (z 1 - z 0) * mumfordTheta 1 1 τ (z 0 + z 1)
  have hexp : cexp (2 * π * I * ((K : ℂ) + 3) * t) =
      cexp (6 * π * I * t) * cexp (2 * π * I * (K : ℂ) * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hden : cexp (6 * π * I * t) / E ^ 2 * mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) *
      mumfordTheta 1 1 τ (z 1 - z 0) * mumfordTheta 1 1 τ (z 0 + z 1) =
      (cexp (6 * π * I * t) * D) / E ^ 2 := by simp only [D]; ring
  rw [hden, hexp, div_div_eq_mul_div,
    show cexp (6 * π * I * t) * cexp (2 * π * I * (K : ℂ) * t) * A₁ * A₂ * E ^ 2 =
      cexp (6 * π * I * t) * (cexp (2 * π * I * (K : ℂ) * t) * E ^ 2 * A₁ * A₂) by ring,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- Explicit theta-quotient formula for `c2AdmissibleChar` written with `ϑ₁₁(τ, z₀ - z₁)`. -/
theorem c2AdmissibleChar_eq_neg_theta_div {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    c2AdmissibleChar K n₁ n₂ τ z t =
      -(cexp (2 * π * I * (K : ℂ) * t) * ModularForm.eta (τ : ℂ) ^ 2 *
        (kacTheta (n₁ : ℤ) (2 * (K + 3).toNat) τ (z 0) -
          kacTheta (-(n₁ : ℤ)) (2 * (K + 3).toNat) τ (z 0)) *
        (kacTheta (n₂ : ℤ) (2 * (K + 3).toNat) τ (z 1) -
          kacTheta (-(n₂ : ℤ)) (2 * (K + 3).toNat) τ (z 1)) /
        (mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) *
          mumfordTheta 1 1 τ (z 0 - z 1) * mumfordTheta 1 1 τ (z 0 + z 1))) := by
  have hodd : mumfordTheta 1 1 τ (z 1 - z 0) = -mumfordTheta 1 1 τ (z 0 - z 1) := by
    have h := mumfordTheta_neg_z 1 1 τ (z 0 - z 1); rw [neg_sub] at h; simpa using h
  rw [c2AdmissibleChar_eq_theta_div hK, hodd,
    show mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) * (-mumfordTheta 1 1 τ (z 0 - z 1)) *
      mumfordTheta 1 1 τ (z 0 + z 1) = -(mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) *
        mumfordTheta 1 1 τ (z 0 - z 1) * mumfordTheta 1 1 τ (z 0 + z 1)) by ring, div_neg]

/-- The printed time-rescaled character quotient
`A'^{[K]}_{n₁,n₂}(τ, z, t) / R(τ, z, t)` of Proposition 3.3(1), kept for comparison in errata. -/
def printedAdmissibleChar (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) : ℂ :=
  printedWeylNumeratorPrime K n₁ n₂ τ z t / c2WeylDenominator τ z t

theorem printedAdmissibleChar_def (K : ℤ) (n₁ n₂ : ℕ) :
    printedAdmissibleChar K n₁ n₂ = fun (τ : ℍ) z t ↦
      printedWeylNumeratorPrime K n₁ n₂ τ z t / c2WeylDenominator τ z t := by rfl

@[simp] theorem printedAdmissibleChar_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    printedAdmissibleChar K n₁ n₂ τ z t =
      printedWeylNumeratorPrime K n₁ n₂ τ z t / c2WeylDenominator τ z t := by rfl

/-- Comparison between the printed character quotient `printedAdmissibleChar` and the covariant
character `c2AdmissibleChar`. -/
theorem printedAdmissibleChar_eq_cexp_mul_c2AdmissibleChar {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ)
    (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    printedAdmissibleChar K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 3) * t) * c2AdmissibleChar K n₁ n₂ τ z t := by
  rw [printedAdmissibleChar_apply, c2AdmissibleChar_apply,
    printedWeylNumeratorPrime_eq_cexp_mul hK, mul_div_assoc]

/-- Proposition 3.3(1) (`paper:prop:2025-1105d`(1)): extended-theta quotient expression for
`printedAdmissibleChar` with explicit overall minus sign from `R`. -/
theorem printedAdmissibleChar_eq_neg_extendedTheta_div {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ)
    (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    printedAdmissibleChar K n₁ n₂ τ z t =
      -(extendedEta τ t ^ 2 *
        (extendedKacTheta (n₁ : ℤ) (2 * (K + 3).toNat) τ (z 0) t -
          extendedKacTheta (-(n₁ : ℤ)) (2 * (K + 3).toNat) τ (z 0) t) *
        (extendedKacTheta (n₂ : ℤ) (2 * (K + 3).toNat) τ (z 1) t -
          extendedKacTheta (-(n₂ : ℤ)) (2 * (K + 3).toNat) τ (z 1) t) /
        (extendedMumfordTheta 1 1 τ (z 0) t * extendedMumfordTheta 1 1 τ (z 1) t *
          extendedMumfordTheta 1 1 τ (z 0 - z 1) t *
          extendedMumfordTheta 1 1 τ (z 0 + z 1) t)) := by
  rw [printedAdmissibleChar_apply, printedWeylNumeratorPrime_eq_extendedKacTheta hK,
    c2WeylDenominator_eq_neg_extendedMumfordTheta, div_neg]
  congr 1
  set E := extendedEta τ t
  set D := extendedMumfordTheta 1 1 τ (z 0) t * extendedMumfordTheta 1 1 τ (z 1) t *
    extendedMumfordTheta 1 1 τ (z 0 - z 1) t * extendedMumfordTheta 1 1 τ (z 0 + z 1) t
  have hden : 1 / E ^ 2 * extendedMumfordTheta 1 1 τ (z 0) t *
      extendedMumfordTheta 1 1 τ (z 1) t * extendedMumfordTheta 1 1 τ (z 0 - z 1) t *
      extendedMumfordTheta 1 1 τ (z 0 + z 1) t = D / E ^ 2 := by simp only [D]; ring
  rw [hden, div_div_eq_mul_div]; ring

end Papers.arxiv_2512_10556

end

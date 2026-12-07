module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudi Brits, Muhammad Hassen, Cheick Toure,
   "The Multiplicative Kowalski-Slodkowski Theorem for Hermitian Algebras", arXiv:2509.03663,
   https://arxiv.org/abs/2509.03663v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2509_03663.Defs

import PaperLib.Analysis.BanachAlgebra.Maouche

/-!
# Maouche's Theorem on Multiplicative Spectral Selections (`arXiv:2509.03663v2`)

This module formalizes Maouche's theorem (, Theorem 1.5) and its sharpness
counterexamples on `C([0, 1], ℂ)` and `ℂ × ℂ` cited in the Introduction of Rudi Brits, Muhammad
Hassen, and Cheick Touré, *"The Multiplicative Kowalski-Słodkowski Theorem for Hermitian Algebras"*
(`arXiv:2509.03663v2`), without assuming `[NormOneClass A]` or continuity of the functional:

* `existsUnique_algHom_eq_on_connectedComponent_of_map_mul_of_mem_spectrum`:
  every multiplicative map `φ : A → ℂ` on a unital complex Banach algebra satisfying
  `∀ x, φ x ∈ spectrum ℂ x` agrees on `connectedComponent (1 : Aˣ)` with a unique unital
  `ℂ`-algebra character `χ : A →ₐ[ℂ] ℂ`, deduced from `NormedAlgebra.maouche_theorem`.
* `exists_map_mul_mem_spectrum_and_not_map_add_continuousMap_unitInterval`:
  Maouche's concrete sharpness witness on `C(unitInterval, ℂ)` (`A = C[0, 1]`) showing that `φ`
  need not be additive or coincide globally with any character.
* `exists_map_mul_mem_spectrum_and_not_map_add_prod_complex`:
  concrete witness on `ℂ × ℂ` showing that global agreement with a character fails without
  continuity.

## Main declarations

* `existsUnique_algHom_eq_on_connectedComponent_of_map_mul_of_mem_spectrum`
* `exists_map_mul_mem_spectrum_and_not_map_add_continuousMap_unitInterval`
* `exists_map_mul_mem_spectrum_and_not_map_add_prod_complex`

## Source correspondence

* `Hermitian_star_Kowalski-Slodkowski.tex`:
  - Theorem 1.5 (, lines 116–118) and sharpness remark (line 120):
    `existsUnique_algHom_eq_on_connectedComponent_of_map_mul_of_mem_spectrum`,
    `exists_map_mul_mem_spectrum_and_not_map_add_continuousMap_unitInterval`,
    `exists_map_mul_mem_spectrum_and_not_map_add_prod_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_03663

section MaoucheTheorem

/-- **Maouche's theorem**: on any unital complex Banach algebra `A`, if a map `φ : A → ℂ` (not
assumed linear or continuous) satisfies `φ (x * y) = φ x * φ y` and `φ x ∈ spectrum ℂ x` for all
`x, y : A`, then there exists a unique unital `ℂ`-algebra homomorphism `χ : A →ₐ[ℂ] ℂ` agreeing with
`φ` on the connected component `connectedComponent (1 : Aˣ)` of the identity in `Aˣ`. -/
theorem existsUnique_algHom_eq_on_connectedComponent_of_map_mul_of_mem_spectrum
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {φ : A → ℂ}
    (hmul : ∀ x y : A, φ (x * y) = φ x * φ y) (hsp : ∀ x : A, φ x ∈ spectrum ℂ x) :
    ∃! χ : A →ₐ[ℂ] ℂ, ∀ u ∈ connectedComponent (1 : Aˣ), χ (u : A) = φ (u : A) :=
  NormedAlgebra.maouche_theorem ((NormedAlgebra.isMultiplicativeSpectral_iff φ).mpr ⟨hsp, hmul⟩)

/-- **Sharpness of Maouche's theorem on `C([0, 1], ℂ)`**: there exists a function
`φ : C(unitInterval, ℂ) → ℂ` satisfying `φ (f * g) = φ f * φ g` and `φ f ∈ spectrum ℂ f` for all
`f, g : C(unitInterval, ℂ)`, agreeing with evaluation at `0` on
`connectedComponent (1 : C(unitInterval, ℂ)ˣ)`, yet failing additivity and disagreeing with every
character `χ : C(unitInterval, ℂ) →ₐ[ℂ] ℂ` at some element of `C(unitInterval, ℂ)`. -/
theorem exists_map_mul_mem_spectrum_and_not_map_add_continuousMap_unitInterval :
    ∃ φ : C(unitInterval, ℂ) → ℂ,
      (∀ f g : C(unitInterval, ℂ), φ (f * g) = φ f * φ g) ∧
      (∀ f : C(unitInterval, ℂ), φ f ∈ spectrum ℂ f) ∧
      (∀ u ∈ connectedComponent (1 : C(unitInterval, ℂ)ˣ),
        (ContinuousMap.evalAlgHom ℂ ℂ (0 : unitInterval)) (u : C(unitInterval, ℂ)) =
          φ (u : C(unitInterval, ℂ))) ∧
      (∃ f g : C(unitInterval, ℂ), φ (f + g) ≠ φ f + φ g) ∧
      ∀ χ : C(unitInterval, ℂ) →ₐ[ℂ] ℂ, ∃ f : C(unitInterval, ℂ), χ f ≠ φ f := by
  classical
  let φ : C(unitInterval, ℂ) → ℂ := fun f ↦ if ∀ t : unitInterval, f t ≠ 0 then f 0 else 0
  let f₀ : C(unitInterval, ℂ) :=
    ⟨fun t ↦ (t : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
  let g₀ : C(unitInterval, ℂ) := 1 - f₀
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
  have hg₀_one : g₀ 1 = 0 := by simp [g₀, f₀]
  have hsum_one : f₀ + g₀ = 1 := add_sub_cancel f₀ 1
  have hφ_sum : φ (f₀ + g₀) = 1 := by
    rw [hsum_one]
    have hne : ∀ t : unitInterval, (1 : C(unitInterval, ℂ)) t ≠ 0 := fun t ↦ by simp
    exact (ite_eq_left hne).trans (ContinuousMap.one_apply 0)
  have hφ_f₀ : φ f₀ = 0 := by
    have hnot : ¬ ∀ t : unitInterval, f₀ t ≠ 0 := fun h ↦ h 0 hf₀_zero
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
  have hφ_g₀ : φ g₀ = 0 := by
    have hnot : ¬ ∀ t : unitInterval, g₀ t ≠ 0 := fun h ↦ h 1 hg₀_one
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
  have hnot_add : φ (f₀ + g₀) ≠ φ f₀ + φ g₀ := by
    rw [hφ_sum, hφ_f₀, hφ_g₀, add_zero]
    exact one_ne_zero
  refine ⟨φ, ?_, ?_, ?_, ⟨f₀, g₀, hnot_add⟩, fun χ ↦ ?_⟩
  · intro f g
    dsimp only [φ]
    by_cases hf : ∀ t : unitInterval, f t ≠ 0
    · by_cases hg : ∀ t : unitInterval, g t ≠ 0
      · have hfg : ∀ t : unitInterval, (f * g) t ≠ 0 := fun t ↦
          mul_ne_zero (hf t) (hg t)
        rw [ite_eq_left hfg, ite_eq_left hf, ite_eq_left hg, ContinuousMap.mul_apply]
      · have hfg : ¬ ∀ t : unitInterval, (f * g) t ≠ 0 := fun h ↦
          hg fun t ↦ right_ne_zero_of_mul (h t)
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hfg h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hg h), mul_zero]
    · have hfg : ¬ ∀ t : unitInterval, (f * g) t ≠ 0 := fun h ↦
        hf fun t ↦ left_ne_zero_of_mul (h t)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hfg h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hf h), zero_mul]
  · intro f
    dsimp only [φ]
    rw [spectrum.mem_iff]
    by_cases hf : ∀ t : unitInterval, f t ≠ 0
    · rw [ite_eq_left hf]
      rintro ⟨u, hu⟩
      have hmul_one : (u : C(unitInterval, ℂ)) 0 * (↑u⁻¹ : C(unitInterval, ℂ)) 0 = 1 := by
        rw [← ContinuousMap.mul_apply, Units.mul_inv, ContinuousMap.one_apply]
      have hu0 : (u : C(unitInterval, ℂ)) 0 = 0 := by
        rw [hu, ContinuousMap.sub_apply, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, smul_eq_mul, mul_one, sub_self]
      rw [hu0, zero_mul] at hmul_one
      exact zero_ne_one hmul_one
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hf h)]
      push Not at hf
      obtain ⟨t₀, ht₀⟩ := hf
      rintro ⟨u, hu⟩
      have hmul_one : (u : C(unitInterval, ℂ)) t₀ * (↑u⁻¹ : C(unitInterval, ℂ)) t₀ = 1 := by
        rw [← ContinuousMap.mul_apply, Units.mul_inv, ContinuousMap.one_apply]
      have hut₀ : (u : C(unitInterval, ℂ)) t₀ = 0 := by
        rw [hu, ContinuousMap.sub_apply, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, smul_eq_mul, mul_one, ht₀, sub_zero]
      rw [hut₀, zero_mul] at hmul_one
      exact zero_ne_one hmul_one
  · intro u _
    have hu : ∀ t : unitInterval, (u : C(unitInterval, ℂ)) t ≠ 0 := by
      intro t
      have hmul_one : (u : C(unitInterval, ℂ)) t * (↑u⁻¹ : C(unitInterval, ℂ)) t = 1 := by
        rw [← ContinuousMap.mul_apply, Units.mul_inv, ContinuousMap.one_apply]
      exact left_ne_zero_of_mul_eq_one hmul_one
    rw [ContinuousMap.evalAlgHom_apply]
    exact (ite_eq_left hu).symm
  · by_contra! h_all
    refine hnot_add ?_
    rw [← h_all (f₀ + g₀), ← h_all f₀, ← h_all g₀, map_add]

/-- **Sharpness of Maouche's theorem on `ℂ × ℂ`**: there exists a function `φ : ℂ × ℂ → ℂ`
satisfying `φ (x * y) = φ x * φ y` and `φ x ∈ spectrum ℂ x` for all `x, y : ℂ × ℂ`, agreeing with
`AlgHom.fst ℂ ℂ ℂ` on `connectedComponent (1 : (ℂ × ℂ)ˣ)`, yet failing additivity
`φ ((1, 0) + (0, 1)) ≠ φ (1, 0) + φ (0, 1)` and disagreeing with every character
`χ : ℂ × ℂ →ₐ[ℂ] ℂ` at some element of `ℂ × ℂ`. -/
theorem exists_map_mul_mem_spectrum_and_not_map_add_prod_complex :
    ∃ φ : ℂ × ℂ → ℂ,
      (∀ x y : ℂ × ℂ, φ (x * y) = φ x * φ y) ∧
      (∀ x : ℂ × ℂ, φ x ∈ spectrum ℂ x) ∧
      (∀ u ∈ connectedComponent (1 : (ℂ × ℂ)ˣ),
        (AlgHom.fst ℂ ℂ ℂ) (u : ℂ × ℂ) = φ (u : ℂ × ℂ)) ∧
      φ ((1, 0) + (0, 1)) ≠ φ (1, 0) + φ (0, 1) ∧
      ∀ χ : ℂ × ℂ →ₐ[ℂ] ℂ, ∃ x : ℂ × ℂ, χ x ≠ φ x := by
  classical
  let φ : ℂ × ℂ → ℂ := fun z ↦ if z.1 ≠ 0 ∧ z.2 ≠ 0 then z.1 else 0
  have hnot_add : φ ((1, 0) + (0, 1)) ≠ φ (1, 0) + φ (0, 1) := by
    simp [φ]
  refine ⟨φ, ?_, ?_, ?_, hnot_add, fun χ ↦ ?_⟩
  · intro x y
    dsimp only [φ, Prod.fst_mul, Prod.snd_mul]
    by_cases hx : x.1 ≠ 0 ∧ x.2 ≠ 0
    · by_cases hy : y.1 ≠ 0 ∧ y.2 ≠ 0
      · rw [ite_eq_left ⟨mul_ne_zero hx.1 hy.1, mul_ne_zero hx.2 hy.2⟩, ite_eq_left hx,
          ite_eq_left hy]
      · have hprod : ¬ (x.1 * y.1 ≠ 0 ∧ x.2 * y.2 ≠ 0) := fun ⟨h1, h2⟩ ↦
          hy ⟨right_ne_zero_of_mul h1, right_ne_zero_of_mul h2⟩
        rw [ite_eq_right hprod, ite_eq_right hy, mul_zero]
    · have hprod : ¬ (x.1 * y.1 ≠ 0 ∧ x.2 * y.2 ≠ 0) := fun ⟨h1, h2⟩ ↦
        hx ⟨left_ne_zero_of_mul h1, left_ne_zero_of_mul h2⟩
      rw [ite_eq_right hprod, ite_eq_right hx, zero_mul]
  · intro x
    dsimp only [φ]
    by_cases hx : x.1 ≠ 0 ∧ x.2 ≠ 0
    · rw [ite_eq_left hx, spectrum.mem_iff]
      rintro ⟨u, hu⟩
      have h1 : (u.val * u.inv).1 = 1 := by rw [u.val_inv]; rfl
      have hu1 : u.val.1 = 0 := by
        have h := congrArg Prod.fst hu
        simpa using h
      rw [Prod.fst_mul, hu1, zero_mul] at h1
      exact zero_ne_one h1
    · rw [ite_eq_right hx, spectrum.mem_iff]
      rintro ⟨u, hu⟩
      rw [not_and_or, not_not, not_not] at hx
      rcases hx with hx1 | hx2
      · have h1 : (u.val * u.inv).1 = 1 := by rw [u.val_inv]; rfl
        have hu1 : u.val.1 = 0 := by
          have h := congrArg Prod.fst hu
          simpa [hx1] using h
        rw [Prod.fst_mul, hu1, zero_mul] at h1
        exact zero_ne_one h1
      · have h2 : (u.val * u.inv).2 = 1 := by rw [u.val_inv]; rfl
        have hu2 : u.val.2 = 0 := by
          have h := congrArg Prod.snd hu
          simpa [hx2] using h
        rw [Prod.snd_mul, hu2, zero_mul] at h2
        exact zero_ne_one h2
  · intro u _
    have h1 : (u.val * u.inv).1 = 1 := by rw [u.val_inv]; rfl
    have h2 : (u.val * u.inv).2 = 1 := by rw [u.val_inv]; rfl
    have hu1 : u.val.1 ≠ 0 := left_ne_zero_of_mul_eq_one h1
    have hu2 : u.val.2 ≠ 0 := left_ne_zero_of_mul_eq_one h2
    simp [φ, hu1, hu2]
  · by_contra! h_all
    refine hnot_add ?_
    rw [← h_all ((1, 0) + (0, 1)), ← h_all (1, 0), ← h_all (0, 1), map_add]

end MaoucheTheorem

end Papers.arxiv_2509_03663

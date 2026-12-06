module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leena Mondal, Amrutha Chalil, Kalyan
   Banerjee, "Nagell-Lutz Theorem for Imaginary Quadratic Fields and class groups of quadratic
   fields", arXiv:2509.07524 (v2), https://arxiv.org/abs/2509.07524v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.RingTheory.Valuation.Discrete.Order

import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Standing Setup, Transformed Curve, and `p`-adic Filtration (`arXiv:2509.07524v2`)

Standing quadratic-field carriers, subring `ℤ[√D]`, divisibility conventions, denominator clearing,
birational transformation `φ : E \ {(x, 0)} → E'`, and `p`-adic filtration `E_r` for
Mondal–Chalil–Banerjee (`arXiv:2509.07524v2`).

## Main declarations

- `Papers.arxiv_2509_07524.KField`, `Papers.arxiv_2509_07524.euclideanHeegnerNumbers`,
  `Papers.arxiv_2509_07524.nonEuclideanHeegnerNumbers`,
  `Papers.arxiv_2509_07524.inZsqrtd`, `Papers.arxiv_2509_07524.halfGenElem`.
- `Papers.arxiv_2509_07524.StrongDvd`, `Papers.arxiv_2509_07524.clearDenominators_shortCurve`.
- `Papers.arxiv_2509_07524.OnTransformedCurve`, `Papers.arxiv_2509_07524.phi`,
  `Papers.arxiv_2509_07524.primeSpectrum`, `Papers.arxiv_2509_07524.pAdicVal`,
  `Papers.arxiv_2509_07524.filtrationE`.

## Source correspondence (`main.tex`, `arXiv:2509.07524v2`)

- Section 1 (`main.tex:120-129`): `KField`, `euclideanHeegnerNumbers`,
  `nonEuclideanHeegnerNumbers`, `isPrincipalIdealRing_ringOfIntegers`.
- Section 2 Definition (`main.tex:150-152`) & Subsection 2.1 Definition (`main.tex:507-509`):
  `StrongDvd`, `dvd_iff_mem_span`, `def_non_ed_divisibility_counterexample`.
- Section 2 Remark (`main.tex:153-178`) & Subsection 2.1 Remark (`main.tex:513-518`):
  `clearDenominators_shortCurve`.
- Section 2 Remark (`main.tex:208-223`) & Subsection 2.1 (`main.tex:546-555`):
  `OnTransformedCurve`, `phi`, `phi_mem_transformedCurve`, `phi_injOn`,
  `exists_preimage_transformedCurve`.
- Section 2 Remark (`main.tex:417-419`): `mem_ringOfIntegers_iff_inZsqrtd_of_modFourNeOne`,
  `halfGenElem_mem_ringOfIntegers`, `not_inZsqrtd_halfGenElem`.
- Section 2 Definition (`main.tex:269-290`) & Subsection 2.1 Definition (`main.tex:604-625`):
  `primeSpectrum`, `pAdicVal`, `filtrationE`, `filtrationE_antitone`.

## Formalization notes

- Subsection 2.1 Definition (`main.tex:507-509`) reverses ideal divisibility as `β ∈ ⟨α⟩` instead
  of `α ∈ ⟨β⟩` (`def_non_ed_divisibility_counterexample`).
-/

public section

namespace Papers.arxiv_2509_07524

open NumberField IsDedekindDomain WeierstrassCurve
open scoped QuadraticAlgebra

/-! ### 1. Imaginary Quadratic Fields of Class Number One and `ℤ[√D]` -/

/-- Canonical quadratic field model `ℚ(√(-d))` for a positive integer `d`. -/
abbrev KField (d : ℕ) : Type := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0

/-- The five Euclidean Heegner radicands `d ∈ {1, 2, 3, 7, 11}` (`D = -1, -2, -3, -7, -11`). -/
def euclideanHeegnerNumbers : Finset ℕ := {1, 2, 3, 7, 11}

/-- The four non-Euclidean Heegner radicands `d ∈ {19, 43, 67, 163}`
(`D = -19, -43, -67, -163`). -/
def nonEuclideanHeegnerNumbers : Finset ℕ := {19, 43, 67, 163}

/-- The two Heegner radicands `d ∈ {1, 2}` (`D = -1, -2`) with `D ≢ 1 (mod 4)`. -/
def modFourNeOneHeegner : Finset ℕ := {1, 2}

/-- The seven Heegner radicands `d ∈ {3, 7, 11, 19, 43, 67, 163}` with `D ≡ 1 (mod 4)`. -/
def modFourEqOneHeegner : Finset ℕ := {3, 7, 11, 19, 43, 67, 163}

lemma euclideanHeegnerNumbers_def : euclideanHeegnerNumbers = {1, 2, 3, 7, 11} := by
  simp [euclideanHeegnerNumbers]

lemma nonEuclideanHeegnerNumbers_def : nonEuclideanHeegnerNumbers = {19, 43, 67, 163} := by
  simp [nonEuclideanHeegnerNumbers]

lemma modFourNeOneHeegner_def : modFourNeOneHeegner = {1, 2} := by
  simp [modFourNeOneHeegner]

lemma modFourEqOneHeegner_def : modFourEqOneHeegner = {3, 7, 11, 19, 43, 67, 163} := by
  simp [modFourEqOneHeegner]

@[simp]
theorem mem_euclideanHeegnerNumbers {d : ℕ} :
    d ∈ euclideanHeegnerNumbers ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 11 := by
  simp [euclideanHeegnerNumbers]

@[simp]
theorem mem_nonEuclideanHeegnerNumbers {d : ℕ} :
    d ∈ nonEuclideanHeegnerNumbers ↔ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163 := by
  simp [nonEuclideanHeegnerNumbers]

@[simp]
theorem mem_modFourNeOneHeegner {d : ℕ} :
    d ∈ modFourNeOneHeegner ↔ d = 1 ∨ d = 2 := by
  simp [modFourNeOneHeegner]

@[simp]
theorem mem_modFourEqOneHeegner {d : ℕ} :
    d ∈ modFourEqOneHeegner ↔
      d = 3 ∨ d = 7 ∨ d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163 := by
  simp [modFourEqOneHeegner]

theorem ne_zero_of_mem_heegnerNumbers {d : ℕ} (hd : d ∈ TauCeti.heegnerNumbers) : d ≠ 0 := by
  simp only [TauCeti.mem_heegnerNumbers] at hd
  omega

theorem ne_zero_of_mem_euclideanHeegnerNumbers {d : ℕ}
    (hd : d ∈ euclideanHeegnerNumbers) : d ≠ 0 := by
  simp only [mem_euclideanHeegnerNumbers] at hd
  omega

theorem ne_zero_of_mem_nonEuclideanHeegnerNumbers {d : ℕ}
    (hd : d ∈ nonEuclideanHeegnerNumbers) : d ≠ 0 := by
  simp only [mem_nonEuclideanHeegnerNumbers] at hd
  omega

theorem mem_heegnerNumbers_of_euclidean {d : ℕ} (hd : d ∈ euclideanHeegnerNumbers) :
    d ∈ TauCeti.heegnerNumbers := by
  simp only [mem_euclideanHeegnerNumbers] at hd
  simp only [TauCeti.mem_heegnerNumbers]
  omega

theorem mem_heegnerNumbers_of_nonEuclidean {d : ℕ} (hd : d ∈ nonEuclideanHeegnerNumbers) :
    d ∈ TauCeti.heegnerNumbers := by
  simp only [mem_nonEuclideanHeegnerNumbers] at hd
  simp only [TauCeti.mem_heegnerNumbers]
  omega

theorem mem_heegnerNumbers_iff_euclidean_or_nonEuclidean {d : ℕ} :
    d ∈ TauCeti.heegnerNumbers ↔
      d ∈ euclideanHeegnerNumbers ∨ d ∈ nonEuclideanHeegnerNumbers := by
  simp only [TauCeti.mem_heegnerNumbers, mem_euclideanHeegnerNumbers,
    mem_nonEuclideanHeegnerNumbers]
  omega

theorem mod_four_eq_one_of_mem_modFourEqOneHeegner {d : ℕ}
    (hd : d ∈ modFourEqOneHeegner) : (-(d : ℤ)) % 4 = 1 := by
  simp only [mem_modFourEqOneHeegner] at hd
  omega

theorem mod_four_ne_one_of_mem_modFourNeOneHeegner {d : ℕ}
    (hd : d ∈ modFourNeOneHeegner) : (-(d : ℤ)) % 4 ≠ 1 := by
  simp only [mem_modFourNeOneHeegner] at hd
  omega

theorem mem_heegnerNumbers_iff_modFour {d : ℕ} :
    d ∈ TauCeti.heegnerNumbers ↔
      d ∈ modFourNeOneHeegner ∨ d ∈ modFourEqOneHeegner := by
  simp only [TauCeti.mem_heegnerNumbers, mem_modFourNeOneHeegner, mem_modFourEqOneHeegner]
  omega

/-- For every `d ∈ TauCeti.heegnerNumbers`, the ring of integers of `ℚ(√(-d))` is a PID. -/
theorem isPrincipalIdealRing_ringOfIntegers {d : ℕ} [NeZero d]
    (hd : d ∈ TauCeti.heegnerNumbers) : IsPrincipalIdealRing (𝓞 (KField d)) :=
  NumberField.classNumber_eq_one_iff.mp (TauCeti.classNumber_eq_one_of_mem_heegnerNumbers hd)

/-- For every `d ∈ TauCeti.heegnerNumbers`, the ring of integers of `ℚ(√(-d))` is a UFD. -/
theorem uniqueFactorizationMonoid_ringOfIntegers {d : ℕ} [NeZero d]
    (hd : d ∈ TauCeti.heegnerNumbers) : UniqueFactorizationMonoid (𝓞 (KField d)) := by
  have := isPrincipalIdealRing_ringOfIntegers hd
  infer_instance

/-- Canonical ring homomorphism from `ℤ√(-d)` into `ℚ(√(-d))`. -/
def zsqrtdToField (d : ℕ) : ℤ√(-(d : ℤ)) →+* KField d where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by
    dsimp only [KField]
    ext <;> simp
  map_mul' z w := by
    apply QuadraticAlgebra.ext
    · simp only [Zsqrtd.re_mul, QuadraticAlgebra.re_mul, Int.cast_add, Int.cast_mul,
        Int.cast_neg, Int.cast_natCast]
    · simp only [Zsqrtd.im_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero, Int.cast_add,
        Int.cast_mul]
  map_zero' := by
    dsimp only [KField]
    ext <;> simp
  map_add' z w := by
    apply QuadraticAlgebra.ext
    · simp only [Zsqrtd.re_add, QuadraticAlgebra.re_add, Int.cast_add]
    · simp only [Zsqrtd.im_add, QuadraticAlgebra.im_add, Int.cast_add]

lemma zsqrtdToField_def (d : ℕ) :
    (zsqrtdToField d : ℤ√(-(d : ℤ)) → KField d) = fun z ↦ ⟨(z.re : ℚ), (z.im : ℚ)⟩ := by
  ext z : 1
  dsimp [zsqrtdToField]
  rfl

@[simp]
theorem zsqrtdToField_apply (d : ℕ) (z : ℤ√(-(d : ℤ))) :
    zsqrtdToField d z = ⟨(z.re : ℚ), (z.im : ℚ)⟩ := by
  dsimp [zsqrtdToField]
  rfl

/-- Membership of `x : KField d` in the order `ℤ[√(-d)]`. -/
def inZsqrtd (d : ℕ) (x : KField d) : Prop :=
  (∃ a : ℤ, x.re = (a : ℚ)) ∧ (∃ b : ℤ, x.im = (b : ℚ))

lemma inZsqrtd_def (d : ℕ) (x : KField d) :
    inZsqrtd d x ↔ (∃ a : ℤ, x.re = (a : ℚ)) ∧ (∃ b : ℤ, x.im = (b : ℚ)) := Iff.rfl

theorem inZsqrtd_iff_coords (d : ℕ) (x : KField d) :
    inZsqrtd d x ↔ (∃ a : ℤ, x.re = (a : ℚ)) ∧ (∃ b : ℤ, x.im = (b : ℚ)) := Iff.rfl

theorem inZsqrtd_iff_mem_range (d : ℕ) (x : KField d) :
    inZsqrtd d x ↔ x ∈ (zsqrtdToField d).range := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    rw [zsqrtdToField_apply]
    apply QuadraticAlgebra.ext <;> simp [ha, hb]
  · rintro ⟨z, rfl⟩
    rw [zsqrtdToField_apply]
    exact ⟨⟨z.re, rfl⟩, ⟨z.im, rfl⟩⟩

theorem inZsqrtd_iff_mem_adjoin_omega (d : ℕ) (x : KField d) :
    inZsqrtd d x ↔ x ∈ Algebra.adjoin ℤ {(QuadraticAlgebra.omega : KField d)} := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hx : x = (a : ℤ) • (1 : KField d) + (b : ℤ) • (QuadraticAlgebra.omega : KField d) := by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, ha]
        ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, hb]
        ring
    rw [hx]
    exact add_mem (zsmul_mem (one_mem _) a)
      (zsmul_mem (Algebra.self_mem_adjoin_singleton ℤ _) b)
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem u hu =>
      rw [Set.mem_singleton_iff] at hu
      subst hu
      exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
    | algebraMap r =>
      exact ⟨⟨r, by simp⟩, ⟨0, by simp⟩⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
      rcases hv with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
      exact ⟨⟨a₁ + a₂, by simp [ha₁, ha₂]⟩, ⟨b₁ + b₂, by simp [hb₁, hb₂]⟩⟩
    | mul u v _ _ hu hv =>
      rcases hu with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
      rcases hv with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
      refine ⟨⟨a₁ * a₂ - (d : ℤ) * b₁ * b₂, ?_⟩, ⟨a₁ * b₂ + b₁ * a₂, ?_⟩⟩
      · simp [ha₁, ha₂, hb₁, hb₂]; ring
      · simp [ha₁, ha₂, hb₁, hb₂]

@[simp]
theorem inZsqrtd_zero (d : ℕ) : inZsqrtd d 0 :=
  ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩

@[simp]
theorem inZsqrtd_intCast (d : ℕ) (n : ℤ) : inZsqrtd d (n : KField d) :=
  ⟨⟨n, by simp⟩, ⟨0, by simp⟩⟩

theorem inZsqrtd_of_mem_ringOfIntegers_of_mod_four_ne_one {d : ℕ} [NeZero d]
    (hsf : Squarefree (-(d : ℤ))) (hd4 : (-(d : ℤ)) % 4 ≠ 1) {x : KField d}
    (hx : x ∈ (algebraMap (𝓞 (KField d)) (KField d)).range) : inZsqrtd d x := by
  obtain ⟨w, rfl⟩ := hx
  rw [← RingOfIntegers.coe_eq_algebraMap, inZsqrtd_iff_coords]
  exact (QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one hsf hd4 (w : KField d)).mp
    w.isIntegral_coe

/-- For `d ∈ {1, 2}`, `x ∈ 𝓞 (ℚ(√(-d)))` iff `x ∈ ℤ[√(-d)]`. -/
theorem mem_ringOfIntegers_iff_inZsqrtd_of_modFourNeOne {d : ℕ} [NeZero d]
    (hd : d ∈ modFourNeOneHeegner) (x : KField d) :
    x ∈ (algebraMap (𝓞 (KField d)) (KField d)).range ↔ inZsqrtd d x := by
  have hd_mem : d ∈ TauCeti.heegnerNumbers :=
    mem_heegnerNumbers_iff_modFour.mpr (Or.inl hd)
  have hsf : Squarefree (-(d : ℤ)) := Int.squarefree_natAbs.mp
    (by simpa [Int.natAbs_neg] using TauCeti.squarefree_of_mem_heegnerNumbers hd_mem)
  have hd4 : (-(d : ℤ)) % 4 ≠ 1 := mod_four_ne_one_of_mem_modFourNeOneHeegner hd
  constructor
  · exact inZsqrtd_of_mem_ringOfIntegers_of_mod_four_ne_one hsf hd4
  · intro hzx
    rw [inZsqrtd_iff_coords] at hzx
    have hint : IsIntegral ℤ x :=
      (QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one hsf hd4 x).mpr hzx
    exact ⟨⟨x, hint⟩, rfl⟩

/-- The half-integer generator `(1 + √(-d)) / 2` in `KField d`. -/
def halfGenElem (d : ℕ) : KField d := ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩

lemma halfGenElem_def (d : ℕ) :
    halfGenElem d = (⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩ : KField d) := by
  dsimp [halfGenElem]

@[simp]
theorem re_halfGenElem (d : ℕ) : (halfGenElem d).re = 1 / 2 := by
  rw [halfGenElem_def]

@[simp]
theorem im_halfGenElem (d : ℕ) : (halfGenElem d).im = 1 / 2 := by
  rw [halfGenElem_def]

/-- Minimal quadratic equation `(halfGenElem d)^2 - halfGenElem d + (1 + d)/4 = 0`
when `(-d) % 4 = 1`. -/
theorem halfGenElem_sq_sub_self_add (d : ℕ) (hd4 : (-(d : ℤ)) % 4 = 1) :
    halfGenElem d ^ 2 - halfGenElem d + (((1 + (d : ℤ)) / 4 : ℤ) : KField d) = 0 := by
  have h4 : (4 : ℤ) ∣ 1 + (d : ℤ) := by omega
  obtain ⟨k, hk⟩ := h4
  have hkdiv : (1 + (d : ℤ)) / 4 = k := by omega
  rw [hkdiv]
  apply QuadraticAlgebra.ext
  · simp only [sq, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_zero,
      re_halfGenElem, im_halfGenElem]
    have hdk : (1 + (d : ℚ)) = 4 * (k : ℚ) := by exact_mod_cast hk
    have hdq : ((-d : ℤ) : ℚ) = -(d : ℚ) := by push_cast; ring
    rw [hdq]
    linarith
  · simp only [sq, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_zero,
      re_halfGenElem, im_halfGenElem]
    ring

/-- For `d ∈ {3, 7, 11, 19, 43, 67, 163}`, `(1 + √(-d)) / 2` lies in `𝓞 K`. -/
theorem halfGenElem_mem_ringOfIntegers {d : ℕ} [NeZero d]
    (hd : d ∈ modFourEqOneHeegner) :
    halfGenElem d ∈ (algebraMap (𝓞 (KField d)) (KField d)).range := by
  have hd_mem : d ∈ TauCeti.heegnerNumbers :=
    mem_heegnerNumbers_iff_modFour.mpr (Or.inr hd)
  have hsf : Squarefree (-(d : ℤ)) := Int.squarefree_natAbs.mp
    (by simpa [Int.natAbs_neg] using TauCeti.squarefree_of_mem_heegnerNumbers hd_mem)
  have hd4 : (-(d : ℤ)) % 4 = 1 := mod_four_eq_one_of_mem_modFourEqOneHeegner hd
  have hint : IsIntegral ℤ (halfGenElem d) := by
    rw [QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one hsf hd4]
    exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  exact ⟨⟨halfGenElem d, hint⟩, rfl⟩

/-- `(1 + √(-d)) / 2` does not lie in `ℤ[√(-d)]`. -/
theorem not_inZsqrtd_halfGenElem (d : ℕ) : ¬ inZsqrtd d (halfGenElem d) := by
  rintro ⟨⟨a, ha⟩, -⟩
  simp only [re_halfGenElem] at ha
  have h2 : (2 : ℤ) * a = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * (a : ℚ) = 1)
  omega

/-- `3 * halfGenElem d ^ 2` does not lie in `ℤ[√(-d)]`. -/
theorem not_inZsqrtd_three_mul_halfGenElem_sq (d : ℕ) :
    ¬ inZsqrtd d (3 * halfGenElem d ^ 2) := by
  rintro ⟨-, ⟨b, hb⟩⟩
  have him : (3 * halfGenElem d ^ 2).im = 3 / 2 := by
    simp only [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, re_halfGenElem, im_halfGenElem]
    ring
  rw [him] at hb
  have h2 : (2 : ℤ) * b = 3 := by exact_mod_cast (by linarith : (2 : ℚ) * (b : ℚ) = 3)
  omega

/-- `3 * halfGenElem d - 1` does not lie in `ℤ[√(-d)]`. -/
theorem not_inZsqrtd_three_mul_halfGenElem_sub_one (d : ℕ) :
    ¬ inZsqrtd d (3 * halfGenElem d - 1) := by
  rintro ⟨⟨a, ha⟩, -⟩
  have hre : (3 * halfGenElem d - 1).re = 1 / 2 := by
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_one, re_halfGenElem, im_halfGenElem]
    ring
  rw [hre] at ha
  have h2 : (2 : ℤ) * a = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * (a : ℚ) = 1)
  omega

/-! ### 2. Divisibility in `𝓞 K` and Formalization Note on Subsection 2.1 Definition -/

/-- Divisibility relation `β ∣ α` with explicit nonzero divisor guard (`β ≠ 0 ∧ ∃ γ, α = β * γ`),
matching `main.tex:150-152`. -/
def StrongDvd {R : Type*} [CommRing R] (β α : R) : Prop :=
  β ≠ 0 ∧ β ∣ α

lemma strongDvd_def {R : Type*} [CommRing R] (β α : R) :
    StrongDvd β α ↔ β ≠ 0 ∧ β ∣ α := Iff.rfl

@[simp]
theorem strongDvd_iff {R : Type*} [CommRing R] (β α : R) :
    StrongDvd β α ↔ β ≠ 0 ∧ β ∣ α := Iff.rfl

theorem dvd_iff_mem_span {R : Type*} [CommRing R] (β α : R) :
    β ∣ α ↔ α ∈ Ideal.span {β} :=
  Ideal.mem_span_singleton.symm

/-- Counterexample to the reversed ideal divisibility condition (`main.tex:507-509`), which writes
`β ∈ ⟨α⟩` instead of `α ∈ ⟨β⟩`: taking `α = 1` and `β = 2` in `𝓞 (KField 19)`, `β ∈ ⟨α⟩` holds
whereas `β ∤ α`. -/
theorem def_non_ed_divisibility_counterexample :
    ∃ (α β : 𝓞 (KField 19)),
      β ∈ Ideal.span ({α} : Set (𝓞 (KField 19))) ∧ ¬ β ∣ α := by
  refine ⟨1, 2, by simp, fun hdvd ↦ ?_⟩
  have hunit : IsUnit (2 : 𝓞 (KField 19)) := isUnit_of_dvd_one hdvd
  have hnorm : Algebra.norm ℤ (2 : 𝓞 (KField 19)) = 4 := by
    change Algebra.norm ℤ (algebraMap ℤ (𝓞 (KField 19)) 2) = 4
    rw [Algebra.norm_algebraMap]
    have hfr : Module.finrank ℤ (𝓞 (KField 19)) = 2 := by
      rw [RingOfIntegers.rank]
      exact QuadraticAlgebra.finrank_eq_two _ _
    rw [hfr]
    norm_num
  have hu : IsUnit (Algebra.norm ℤ (2 : 𝓞 (KField 19))) := hunit.map (Algebra.norm ℤ)
  rw [hnorm] at hu
  exact absurd (Int.isUnit_iff.mp hu) (by norm_num)

/-! ### 3. Denominator Clearing for Short Weierstrass Curves over `ℚ(√D)` -/

private lemma int_mul_mem_ringOfIntegers {d : ℕ} [NeZero d] (z : KField d) :
    ∃ m : ℤ, m ≠ 0 ∧ (m : KField d) * z ∈ (algebraMap (𝓞 (KField d)) (KField d)).range := by
  let m : ℤ := (z.re.den * z.im.den : ℕ)
  have hm : m ≠ 0 := by positivity
  have hint_omega : IsIntegral ℤ (QuadraticAlgebra.omega : KField d) := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (d : ℤ), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add_C _ (by decide)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk, eq_intCast]
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_zero, QuadraticAlgebra.re_intCast]
        push_cast
        ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_zero]
        ring
  have hmre : (m : ℚ) * z.re = ((z.re.num * (z.im.den : ℤ) : ℤ) : ℚ) := by
    dsimp [m]
    push_cast
    have := Rat.mul_den_eq_num (q := z.re)
    linear_combination (z.im.den : ℚ) * this
  have hmim : (m : ℚ) * z.im = ((z.im.num * (z.re.den : ℤ) : ℤ) : ℚ) := by
    dsimp [m]
    push_cast
    have := Rat.mul_den_eq_num (q := z.im)
    linear_combination (z.re.den : ℚ) * this
  have hdecomp : (m : KField d) * z =
      (z.re.num * (z.im.den : ℤ) : ℤ) • (1 : KField d) +
      (z.im.num * (z.re.den : ℤ) : ℤ) • (QuadraticAlgebra.omega : KField d) := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
      linear_combination hmre
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
      linear_combination hmim
  have hint_mz : IsIntegral ℤ ((m : KField d) * z) := by
    rw [hdecomp]
    exact (IsIntegral.smul _ isIntegral_one).add (IsIntegral.smul _ hint_omega)
  exact ⟨m, hm, ⟨⟨(m : KField d) * z, hint_mz⟩, rfl⟩⟩

/-- Any short Weierstrass curve `y² = x³ + Ax + B` with `A, B ∈ ℚ(√(-d))` can be scaled by
`X = c² x, Y = c³ y` (`c ∈ ℤ, c ≠ 0`) to a short Weierstrass curve `Y² = X³ + A' X + B'` with
integral coefficients `A', B' ∈ 𝓞 (KField d)` (`main.tex:153-178`, `513-518`). -/
theorem clearDenominators_shortCurve (d : ℕ) [NeZero d] (A B : KField d) :
    ∃ (c : ℤ), c ≠ 0 ∧ ∃ (A' B' : 𝓞 (KField d)),
      (A' : KField d) = (c : KField d) ^ 4 * A ∧
      (B' : KField d) = (c : KField d) ^ 6 * B ∧
      ∀ (x y : KField d),
        (shortCurve A B).toAffine.Equation x y ↔
          (shortCurve (A' : KField d) (B' : KField d)).toAffine.Equation
            ((c : KField d) ^ 2 * x) ((c : KField d) ^ 3 * y) := by
  obtain ⟨mA, hmA, ⟨A₀, hA₀⟩⟩ := int_mul_mem_ringOfIntegers A
  obtain ⟨mB, hmB, ⟨B₀, hB₀⟩⟩ := int_mul_mem_ringOfIntegers B
  let c : ℤ := mA * mB
  have hc : c ≠ 0 := mul_ne_zero hmA hmB
  let A' : 𝓞 (KField d) := (mA ^ 3 * mB ^ 4 : ℤ) • A₀
  let B' : 𝓞 (KField d) := (mA ^ 6 * mB ^ 5 : ℤ) • B₀
  have hA' : (A' : KField d) = (c : KField d) ^ 4 * A := by
    rw [RingOfIntegers.coe_eq_algebraMap]
    dsimp [A', c]
    rw [map_zsmul, hA₀]
    push_cast [zsmul_eq_mul]
    ring
  have hB' : (B' : KField d) = (c : KField d) ^ 6 * B := by
    rw [RingOfIntegers.coe_eq_algebraMap]
    dsimp [B', c]
    rw [map_zsmul, hB₀]
    push_cast [zsmul_eq_mul]
    ring
  refine ⟨c, hc, A', B', hA', hB', fun x y ↦ ?_⟩
  rw [shortCurve_equation_iff, shortCurve_equation_iff, hA', hB']
  have hcK : (c : KField d) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hc6 : (c : KField d) ^ 6 ≠ 0 := pow_ne_zero 6 hcK
  constructor
  · intro h
    linear_combination (c : KField d) ^ 6 * h
  · intro h
    apply mul_left_cancel₀ hc6
    linear_combination h

/-! ### 4. Transformed Curve `E'`, Map `φ`, and `p`-adic Filtration `E_r` -/

/-- Equation of the transformed curve `E' : s = t³ + A t s² + B s³` (`main.tex:214`, `547`). -/
def OnTransformedCurve {F : Type*} [CommRing F] (A B t s : F) : Prop :=
  s = t ^ 3 + A * t * s ^ 2 + B * s ^ 3

lemma onTransformedCurve_def {F : Type*} [CommRing F] (A B t s : F) :
    OnTransformedCurve A B t s ↔ s = t ^ 3 + A * t * s ^ 2 + B * s ^ 3 := Iff.rfl

@[simp]
theorem onTransformedCurve_iff {F : Type*} [CommRing F] (A B t s : F) :
    OnTransformedCurve A B t s ↔ s = t ^ 3 + A * t * s ^ 2 + B * s ^ 3 := Iff.rfl

theorem onTransformedCurve_zero {F : Type*} [CommRing F] (A B : F) :
    OnTransformedCurve A B 0 0 := by
  simp

/-- Birational map `φ : E \ {(x, 0)} → E'` sending `(x, y) ↦ (x / y, 1 / y)` and `∞ ↦ (0, 0)`
(`main.tex:215-222`, `549-555`). -/
def phi {F : Type*} [Field F] {A B : F} :
    (shortCurve A B).toAffine.Point → F × F
  | 0 => (0, 0)
  | .some x y _ => (x / y, 1 / y)

lemma phi_zero {F : Type*} [Field F] (A B : F) :
    phi (0 : (shortCurve A B).toAffine.Point) = (0, 0) := by
  dsimp [phi]

lemma phi_some {F : Type*} [Field F] {A B x y : F}
    (h : (shortCurve A B).toAffine.Nonsingular x y) :
    phi (Affine.Point.some x y h) = (x / y, 1 / y) := by
  dsimp [phi]

@[simp]
theorem phi_zero_eq {F : Type*} [Field F] (A B : F) :
    phi (0 : (shortCurve A B).toAffine.Point) = (0, 0) := by
  dsimp [phi]

@[simp]
theorem phi_some_eq {F : Type*} [Field F] {A B x y : F}
    (h : (shortCurve A B).toAffine.Nonsingular x y) :
    phi (Affine.Point.some x y h) = (x / y, 1 / y) := by
  dsimp [phi]

/-- `φ` maps `E(F) \ {(x, 0)}` into `E'`. -/
theorem phi_mem_transformedCurve {F : Type*} [Field F] {A B : F}
    (P : (shortCurve A B).toAffine.Point)
    (hP : P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧ y ≠ 0) :
    OnTransformedCurve A B (phi P).1 (phi P).2 := by
  rcases hP with rfl | ⟨x, y, hns, rfl, hy⟩
  · simp
  · rw [phi_some_eq, onTransformedCurve_iff]
    have heq := (shortCurve_equation_iff A B x y).mp hns.left
    have hy3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy
    field_simp
    linear_combination heq

/-- `φ` is injective on `E(F) \ {(x, 0)}` (`main.tex:222`). -/
theorem phi_injOn {F : Type*} [Field F] (A B : F) :
    Set.InjOn (phi (A := A) (B := B))
      {P | P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧ y ≠ 0} := by
  intro P₁ h₁ P₂ h₂ hphi
  rcases h₁ with rfl | ⟨x₁, y₁, hn₁, rfl, hy₁⟩ <;>
    rcases h₂ with rfl | ⟨x₂, y₂, hn₂, rfl, hy₂⟩
  · rfl
  · simp only [phi_zero_eq, phi_some_eq, Prod.mk.injEq, one_div] at hphi
    exact absurd (inv_eq_zero.mp hphi.2.symm) hy₂
  · simp only [phi_some_eq, phi_zero_eq, Prod.mk.injEq, one_div] at hphi
    exact absurd (inv_eq_zero.mp hphi.2) hy₁
  · simp only [phi_some_eq, Prod.mk.injEq] at hphi
    have hy : y₁ = y₂ := by
      have h := hphi.2
      field_simp at h
      exact h.symm
    have hx : x₁ = x₂ := by
      have h := hphi.1
      rw [hy] at h
      exact (div_left_inj₀ (hy ▸ hy₁)).mp h
    subst hx hy
    rfl

/-- Inverse of `φ` on `E'`: every `(t, s) ∈ E'` comes from a unique point in `E \ {(x, 0)}`
when `shortCurve A B` is elliptic. -/
theorem exists_preimage_transformedCurve {F : Type*} [Field F] {A B : F}
    [(shortCurve A B).IsElliptic] {t s : F} (h : OnTransformedCurve A B t s) :
    ∃ P : (shortCurve A B).toAffine.Point,
      (P = 0 ∨ ∃ x y hns, P = Affine.Point.some x y hns ∧ y ≠ 0) ∧ phi P = (t, s) := by
  by_cases hs : s = 0
  · subst hs
    rw [onTransformedCurve_iff] at h
    have ht : t = 0 := by
      have ht3 : t ^ 3 = 0 := by linear_combination -h
      exact eq_zero_of_pow_eq_zero ht3
    subst ht
    exact ⟨0, Or.inl rfl, by simp⟩
  · have heq : (shortCurve A B).toAffine.Equation (t / s) (1 / s) := by
      rw [shortCurve_equation_iff]
      rw [onTransformedCurve_iff] at h
      field_simp
      linear_combination h
    have hns : (shortCurve A B).toAffine.Nonsingular (t / s) (1 / s) :=
      Affine.equation_iff_nonsingular.mp heq
    refine ⟨Affine.Point.some (t / s) (1 / s) hns,
      Or.inr ⟨t / s, 1 / s, hns, rfl, one_div_ne_zero hs⟩, ?_⟩
    rw [phi_some_eq]
    ext <;> field_simp

/-- The height-one prime spectrum point `⟨p⟩` associated to a prime element `p : R`. -/
def primeSpectrum {R : Type*} [CommRing R]
    {p : R} (hp : Prime p) : HeightOneSpectrum R where
  asIdeal := Ideal.span {p}
  isPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  ne_bot := by simp [hp.ne_zero]

@[simp]
theorem primeSpectrum_asIdeal {R : Type*} [CommRing R]
    {p : R} (hp : Prime p) : (primeSpectrum hp).asIdeal = Ideal.span {p} := by
  dsimp [primeSpectrum]

/-- The `p`-adic valuation `g_p(x)` on `KField d` associated to a prime element `p ∈ 𝓞 K`
(`main.tex:269-277`, `604-612`). -/
noncomputable def pAdicVal {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p)
    (x : KField d) : ℤ :=
  ((primeSpectrum hp).valuation (KField d)).ord x

lemma pAdicVal_def {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p) (x : KField d) :
    pAdicVal hp x = ((primeSpectrum hp).valuation (KField d)).ord x := by
  dsimp [pAdicVal]

@[simp]
theorem pAdicVal_prime {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p) :
    pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) p) = 1 := by
  rw [pAdicVal_def, Valuation.ord_def, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_of_span_singleton_eq_pow (primeSpectrum hp)
      (n := 1) (by simp),
    WithZero.log_exp, neg_neg]
  norm_num

theorem pAdicVal_nonneg_of_mem_ringOfIntegers {d : ℕ} [NeZero d] {p : 𝓞 (KField d)}
    (hp : Prime p) (a : 𝓞 (KField d)) : 0 ≤ pAdicVal hp (a : KField d) := by
  by_cases ha : a = 0
  · subst ha
    rw [RingOfIntegers.coe_eq_algebraMap, map_zero, pAdicVal_def, Valuation.ord_zero]
  have hle : (primeSpectrum hp).valuation (KField d) (a : KField d) ≤ 1 := by
    rw [RingOfIntegers.coe_eq_algebraMap]
    exact (primeSpectrum hp).valuation_le_one a
  have hne : (primeSpectrum hp).valuation (KField d) (a : KField d) ≠ 0 := by
    have ha' : (a : KField d) ≠ 0 := by
      rw [RingOfIntegers.coe_eq_algebraMap]
      exact (RingOfIntegers.coe_eq_zero_iff).not.mpr ha
    exact ((primeSpectrum hp).valuation (KField d)).ne_zero_iff.mpr ha'
  rw [pAdicVal_def, Valuation.ord_def]
  have hlog : WithZero.log ((primeSpectrum hp).valuation (KField d) (a : KField d)) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hne, WithZero.exp_zero]
    exact hle
  omega

theorem valuation_le_exp_neg_iff_le_pAdicVal {d : ℕ} [NeZero d] {p : 𝓞 (KField d)}
    (hp : Prime p) {x : KField d} (hx : x ≠ 0) (m : ℤ) :
    (primeSpectrum hp).valuation (KField d) x ≤ WithZero.exp (-m) ↔ m ≤ pAdicVal hp x := by
  have hvx : (primeSpectrum hp).valuation (KField d) x ≠ 0 :=
    ((primeSpectrum hp).valuation (KField d)).ne_zero_iff.mpr hx
  rw [pAdicVal_def, Valuation.valuation_eq_exp_neg_ord _ hvx, WithZero.exp_le_exp]
  omega

theorem exp_le_valuation_iff_pAdicVal_le {d : ℕ} [NeZero d] {p : 𝓞 (KField d)}
    (hp : Prime p) {x : KField d} (hx : x ≠ 0) (m : ℤ) :
    WithZero.exp (-m) ≤ (primeSpectrum hp).valuation (KField d) x ↔ pAdicVal hp x ≤ m := by
  have hvx : (primeSpectrum hp).valuation (KField d) x ≠ 0 :=
    ((primeSpectrum hp).valuation (KField d)).ne_zero_iff.mpr hx
  rw [pAdicVal_def, Valuation.valuation_eq_exp_neg_ord _ hvx, WithZero.exp_le_exp]
  omega

theorem pAdicVal_mul {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p)
    {x y : KField d} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAdicVal hp (x * y) = pAdicVal hp x + pAdicVal hp y := by
  rw [pAdicVal_def, pAdicVal_def, pAdicVal_def]
  exact Valuation.ord_mul _ (((primeSpectrum hp).valuation _).ne_zero_iff.mpr hx)
    (((primeSpectrum hp).valuation _).ne_zero_iff.mpr hy)

theorem pAdicVal_div {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p)
    {x y : KField d} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAdicVal hp (x / y) = pAdicVal hp x - pAdicVal hp y := by
  rw [pAdicVal_def, pAdicVal_def, pAdicVal_def, Valuation.ord_div _ hx hy]

@[simp]
theorem pAdicVal_neg {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p) (x : KField d) :
    pAdicVal hp (-x) = pAdicVal hp x := by
  rw [pAdicVal_def, pAdicVal_def, Valuation.ord_neg]

@[simp]
theorem pAdicVal_zero {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p) :
    pAdicVal hp 0 = 0 := by
  rw [pAdicVal_def, Valuation.ord_zero]

@[simp]
theorem pAdicVal_inv {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p) (x : KField d) :
    pAdicVal hp x⁻¹ = -pAdicVal hp x := by
  rw [pAdicVal_def, pAdicVal_def, Valuation.ord_inv]

/-- The filtration `E_r` of points with `p`-adic valuations `g_p(x) ≤ -2r` and `g_p(y) ≤ -3r`
together with `∞` (`main.tex:283-286`, `618-621`). -/
def filtrationE {d : ℕ} [NeZero d] (A B : 𝓞 (KField d))
    {p : 𝓞 (KField d)} (hp : Prime p) (r : ℕ) :
    Set (shortCurve (A : KField d) (B : KField d)).toAffine.Point :=
  {P | P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧
    x ≠ 0 ∧ y ≠ 0 ∧ pAdicVal hp x ≤ -2 * (r : ℤ) ∧ pAdicVal hp y ≤ -3 * (r : ℤ)}

lemma filtrationE_def {d : ℕ} [NeZero d] (A B : 𝓞 (KField d))
    {p : 𝓞 (KField d)} (hp : Prime p) (r : ℕ) :
    filtrationE A B hp r =
      {P | P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧
        x ≠ 0 ∧ y ≠ 0 ∧ pAdicVal hp x ≤ -2 * (r : ℤ) ∧ pAdicVal hp y ≤ -3 * (r : ℤ)} := by
  dsimp [filtrationE]

@[simp]
theorem mem_filtrationE_iff {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ}
    {P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point} :
    P ∈ filtrationE A B hp r ↔
      P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧
        x ≠ 0 ∧ y ≠ 0 ∧ pAdicVal hp x ≤ -2 * (r : ℤ) ∧ pAdicVal hp y ≤ -3 * (r : ℤ) := by
  rw [filtrationE_def, Set.mem_ofPred_eq]

theorem zero_mem_filtrationE {d : ℕ} [NeZero d] (A B : 𝓞 (KField d))
    {p : 𝓞 (KField d)} (hp : Prime p) (r : ℕ) :
    (0 : (shortCurve (A : KField d) (B : KField d)).toAffine.Point) ∈ filtrationE A B hp r := by
  rw [mem_filtrationE_iff]
  exact Or.inl rfl

/-- `E_r` decreases with `r` (`main.tex:289`, `624`). -/
theorem filtrationE_antitone {d : ℕ} [NeZero d] (A B : 𝓞 (KField d))
    {p : 𝓞 (KField d)} (hp : Prime p) :
    Antitone (filtrationE A B hp) := by
  intro r₁ r₂ hr P hP
  rw [mem_filtrationE_iff] at hP ⊢
  rcases hP with rfl | ⟨x, y, hns, rfl, hx0, hy0, hx, hy⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨x, y, hns, rfl, hx0, hy0, ?_, ?_⟩
    · have : (r₁ : ℤ) ≤ r₂ := Int.ofNat_le.mpr hr
      linarith
    · have : (r₁ : ℤ) ≤ r₂ := Int.ofNat_le.mpr hr
      linarith

end Papers.arxiv_2509_07524

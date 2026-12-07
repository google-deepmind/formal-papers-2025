module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Petukhov, "Countable separation
   property for associative algebras", arXiv:2510.25455, https://arxiv.org/abs/2510.25455.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.Ideal
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Aleph
import Papers.arxiv_2510_25455.Defs

/-!
# Differential Countable Separation Property and Theorem 3 (`T:stadD`, `Lbslr1`)

This module formalizes the differential algebra results from Alexey Petukhov, *Countable
separation property for associative algebras* (`TStabArx.tex`, lines 128–131 and 215–247),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Differential center and differential stabilization** (`TStabArx.tex:128–131`):
  `HasTrivialDiffCenter` (trivial differential center of `FractionRing A` with respect to a
  family of `K`-derivations `D`) and `IsDiffStabilizing` (a nonzero sequence whose consecutive
  entries generate shrinking principal ideals and eventually enter every nonzero `D`-differential
  ideal).
* **Differential `Var(V)` intersection lemma** (`Lbslr1`, `TStabArx.tex:222–242`):
  `lemma_differential_var_intersection`, with the required `[FiniteDimensional K V]` hypothesis
  and `V ≠ ⊥`.
* **Counterexample without finite-dimensionality**: `euler_derivation_trivial_diff_center` and
  `counterexample_lbslr1_infinite_dim`, showing that the literal statement of `Lbslr1` fails for
  `V = ⊤` on `ℚ[X]` with the Euler derivation `Polynomial.X • Polynomial.derivative'`.
* **Differential stabilization theorem and non-vacuity witness** (`T:stadD`,
  `TStabArx.tex:128–131, 215–247`): `theorem_3`, proving existence of a differential stabilizing
  sequence whenever `Module.rank K A ≤ Cardinal.aleph0` and `HasTrivialDiffCenter K A D`, together
  with `non_vacuity_theorem_3` on `ℚ[X]` over `ℚ` with `Polynomial.derivative'`.
-/

public section

namespace Papers.arxiv_2510_25455

universe u v w

/-! ### 1. Differential Center and Differential Stabilization -/

section Definitions

/-- A family of `K`-derivations `D : ι → Derivation K A A` on a commutative `K`-algebra `A` has
*trivial differential center* if every element of `FractionRing A` annihilated by all localized
derivations lies in the image of `K`. -/
def HasTrivialDiffCenter (K : Type v) (A : Type u) {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] (D : ι → Derivation K A A) : Prop :=
  ∀ f : FractionRing A,
    (∀ i : ι, (D i).localization (nonZeroDivisors A) (FractionRing A) f = 0) →
    f ∈ Set.range (algebraMap K (FractionRing A))

/-- Definitional expansion of `HasTrivialDiffCenter`. -/
theorem hasTrivialDiffCenter_def {K : Type v} {A : Type u} {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] {D : ι → Derivation K A A} :
    HasTrivialDiffCenter K A D ↔
      ∀ f : FractionRing A,
        (∀ i : ι, (D i).localization (nonZeroDivisors A) (FractionRing A) f = 0) →
        f ∈ Set.range (algebraMap K (FractionRing A)) :=
  Iff.rfl

/-- Simp characterization of `HasTrivialDiffCenter`. -/
@[simp]
theorem hasTrivialDiffCenter_iff {K : Type v} {A : Type u} {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] {D : ι → Derivation K A A} :
    HasTrivialDiffCenter K A D ↔
      ∀ f : FractionRing A,
        (∀ i : ι, (D i).localization (nonZeroDivisors A) (FractionRing A) f = 0) →
        f ∈ Set.range (algebraMap K (FractionRing A)) :=
  Iff.rfl

/-- A sequence `a : ℕ → A` is *differentially stabilizing* for a family of `K`-derivations
`D : ι → Derivation K A A` if every `a n` is nonzero, `a (n + 1) ∈ Ideal.span {a n}` for every
`n`, and every nonzero `D`-differential ideal contains `a n` for all sufficiently large `n`. -/
def IsDiffStabilizing (K : Type v) (A : Type u) {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] (D : ι → Derivation K A A) (a : ℕ → A) : Prop :=
  (∀ n, a n ≠ 0) ∧
    (∀ n, a (n + 1) ∈ Ideal.span {a n}) ∧
    ∀ I : Ideal A, I ≠ ⊥ → (∀ i, I.IsDifferential (D i)) → ∃ N, ∀ n ≥ N, a n ∈ I

/-- Definitional expansion of `IsDiffStabilizing`. -/
theorem isDiffStabilizing_def {K : Type v} {A : Type u} {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] {D : ι → Derivation K A A} {a : ℕ → A} :
    IsDiffStabilizing K A D a ↔
      (∀ n, a n ≠ 0) ∧
        (∀ n, a (n + 1) ∈ Ideal.span {a n}) ∧
        ∀ I : Ideal A, I ≠ ⊥ → (∀ i, I.IsDifferential (D i)) → ∃ N, ∀ n ≥ N, a n ∈ I :=
  Iff.rfl

/-- Simp characterization of `IsDiffStabilizing`. -/
@[simp]
theorem isDiffStabilizing_iff {K : Type v} {A : Type u} {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] {D : ι → Derivation K A A} {a : ℕ → A} :
    IsDiffStabilizing K A D a ↔
      (∀ n, a n ≠ 0) ∧
        (∀ n, a (n + 1) ∈ Ideal.span {a n}) ∧
        ∀ I : Ideal A, I ≠ ⊥ → (∀ i, I.IsDifferential (D i)) → ∃ N, ∀ n ≥ N, a n ∈ I :=
  Iff.rfl

end Definitions

private lemma submodule_ne_bot_of_mem_ne_zero {K : Type v} {A : Type u}
    [Semiring K] [AddCommMonoid A] [Module K A]
    {V : Submodule K A} {x : A} (hxV : x ∈ V) (hx0 : x ≠ 0) : V ≠ ⊥ := by
  intro h
  rw [h, Submodule.mem_bot] at hxV
  exact hx0 hxV

/-! ### 2. Differential `Var(V)` Intersection Lemma (`Lbslr1`) -/

section DifferentialVar

private lemma exists_deriv_wronskian_ne_zero {K : Type v} {A : Type u} {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    {D : ι → Derivation K A A} (hCenter : HasTrivialDiffCenter K A D)
    {v w : A} (hv0 : v ≠ 0) (hw : w ∉ Submodule.span K ({v} : Set A)) :
    ∃ i : ι, w * D i v - v * D i w ≠ 0 := by
  by_contra! hzero
  let Q := FractionRing A
  have hv_nzd : v ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hv0
  let s : nonZeroDivisors A := ⟨v, hv_nzd⟩
  let f : Q := IsLocalization.mk' Q w s
  have hf_all : ∀ i : ι, (D i).localization (nonZeroDivisors A) Q f = 0 := by
    intro i
    rw [Derivation.localization_mk']
    have hdiff : s.1 * D i w - w * D i s.1 = 0 := by
      have hi := hzero i
      change v * D i w - w * D i v = 0
      rw [← neg_sub (w * D i v) (v * D i w), hi, neg_zero]
    rw [hdiff, IsLocalization.mk'_zero]
  obtain ⟨c, hc⟩ := hCenter f hf_all
  have hmul : algebraMap A Q (c • v) = algebraMap A Q w := by
    calc
      algebraMap A Q (c • v) = algebraMap K Q c * algebraMap A Q v := by
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K A Q]
      _ = f * algebraMap A Q s.1 := by rw [hc]
      _ = algebraMap A Q w := by
        rw [mul_comm]
        exact IsLocalization.mk'_spec' Q w s
  exact hw (Submodule.mem_span_singleton.mpr ⟨c, IsFractionRing.injective A Q hmul⟩)

private lemma lemma_differential_var_intersection_aux {K : Type v} {A : Type u} {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    (D : ι → Derivation K A A) (hCenter : HasTrivialDiffCenter K A D) :
    ∀ (d : ℕ) (V : Submodule K A) [FiniteDimensional K V],
      V ≠ ⊥ → Module.finrank K V = d →
      ∃ a : A, a ≠ 0 ∧ ∀ I : Ideal A, (∀ i, I.IsDifferential (D i)) →
        (∃ y ∈ V, y ∈ I ∧ y ≠ 0) → a ∈ I := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V hFin hV hd
    have hone : 1 ≤ Module.finrank K V := Submodule.one_le_finrank_iff.mpr hV
    rcases Nat.lt_trichotomy 1 d with hd_gt | rfl | hd_lt
    · obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      let S : Submodule K A := Submodule.span K ({v} : Set A)
      have hSV : S ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV)
      have hSfin : Module.finrank K S = 1 := finrank_span_singleton hv0
      have hS_ne : S ≠ V := by
        intro hEq
        rw [hEq, hd] at hSfin
        omega
      have hw_ex : ∃ w ∈ V, w ∉ S := by
        by_contra! hsub
        exact hS_ne (le_antisymm hSV fun x hx ↦ hsub x hx)
      obtain ⟨w, hwV, hwS⟩ := hw_ex
      obtain ⟨i, hi_ne⟩ := exists_deriv_wronskian_ne_zero hCenter hv0 hwS
      let ψ : V →ₗ[K] A :=
        { toFun := fun u ↦ u.1 * D i v - v * D i u.1
          map_add' := fun u₁ u₂ ↦ by
            simp only [Submodule.coe_add, map_add, add_mul, mul_add]
            ring
          map_smul' := fun c u ↦ by
            change (c • u.1) * D i v - v * D i (c • u.1) =
              c • (u.1 * D i v - v * D i u.1)
            rw [Derivation.map_smul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
            ring }
      let V₁ : Submodule K A := (LinearMap.ker ψ).map V.subtype
      let V₂ : Submodule K A := LinearMap.range ψ
      have hV₁_fin : FiniteDimensional K V₁ := Module.Finite.map _ V.subtype
      have hV₂_fin : FiniteDimensional K V₂ := Module.Finite.range ψ
      have hv_V₁ : v ∈ V₁ := by
        refine ⟨⟨v, hvV⟩, ?_, rfl⟩
        simp [ψ, LinearMap.mem_ker]
      have hV₁_ne : V₁ ≠ ⊥ := submodule_ne_bot_of_mem_ne_zero hv_V₁ hv0
      have hw_V₂ : ψ ⟨w, hwV⟩ ∈ V₂ := LinearMap.mem_range_self ψ ⟨w, hwV⟩
      have hV₂_ne : V₂ ≠ ⊥ := submodule_ne_bot_of_mem_ne_zero hw_V₂ hi_ne
      have hdim_sum : Module.finrank K V₂ + Module.finrank K V₁ = d := by
        have hker : Module.finrank K V₁ = Module.finrank K (LinearMap.ker ψ) :=
          Submodule.finrank_map_subtype_eq V (LinearMap.ker ψ)
        rw [hker, ← hd]
        exact LinearMap.finrank_range_add_finrank_ker ψ
      have hdim₁_one : 1 ≤ Module.finrank K V₁ := Submodule.one_le_finrank_iff.mpr hV₁_ne
      have hdim₂_one : 1 ≤ Module.finrank K V₂ := Submodule.one_le_finrank_iff.mpr hV₂_ne
      have hdim₁_lt : Module.finrank K V₁ < d := by omega
      have hdim₂_lt : Module.finrank K V₂ < d := by omega
      obtain ⟨a₁, ha₁0, ha₁I⟩ := ih _ hdim₁_lt V₁ hV₁_ne rfl
      obtain ⟨a₂, ha₂0, ha₂I⟩ := ih _ hdim₂_lt V₂ hV₂_ne rfl
      refine ⟨a₁ * a₂, mul_ne_zero ha₁0 ha₂0, fun I hI ⟨y, hyV, hyI, hy0⟩ ↦ ?_⟩
      by_cases hψy : ψ ⟨y, hyV⟩ = 0
      · have hyV₁ : y ∈ V₁ := ⟨⟨y, hyV⟩, LinearMap.mem_ker.mpr hψy, rfl⟩
        exact I.mul_mem_right a₂ (ha₁I I hI ⟨y, hyV₁, hyI, hy0⟩)
      · have hyI₂ : ψ ⟨y, hyV⟩ ∈ I := by
          have h1 : y * D i v ∈ I := I.mul_mem_right (D i v) hyI
          have h2 : v * D i y ∈ I := I.mul_mem_left v (hI i hyI)
          exact I.sub_mem h1 h2
        have hyV₂ : ψ ⟨y, hyV⟩ ∈ V₂ := LinearMap.mem_range_self ψ ⟨y, hyV⟩
        exact I.mul_mem_left a₁ (ha₂I I hI ⟨ψ ⟨y, hyV⟩, hyV₂, hyI₂, hψy⟩)
    · obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      let S : Submodule K A := Submodule.span K ({v} : Set A)
      have hSV : S ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV)
      have hSfin : Module.finrank K S = Module.finrank K V := by
        rw [finrank_span_singleton hv0, hd]
      have hEq : S = V := Submodule.eq_of_le_of_finrank_eq hSV hSfin
      refine ⟨v, hv0, fun I _ ⟨y, hyV, hyI, hy0⟩ ↦ ?_⟩
      rw [← hEq, Submodule.mem_span_singleton] at hyV
      obtain ⟨c, rfl⟩ := hyV
      have hc0 : c ≠ 0 := by
        intro hc
        apply hy0
        simp [hc]
      have hv_eq : v = algebraMap K A c⁻¹ * (c • v) := by
        rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [hv_eq]
      exact I.mul_mem_left _ hyI
    · omega

/-- **Differential `Var(V)` intersection lemma** (`Lbslr1`, `TStabArx.tex:222–242`):
if `D : ι → Derivation K A A` has trivial differential center on `FractionRing A` and `V ≤ A` is
a nonzero finite-dimensional `K`-subspace, then there exists a nonzero `a ∈ A` lying in every
`D`-differential ideal of `A` that intersects `V` nontrivially. -/
theorem lemma_differential_var_intersection
    {K : Type v} {A : Type u} {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    (D : ι → Derivation K A A) (hCenter : HasTrivialDiffCenter K A D)
    (V : Submodule K A) [FiniteDimensional K V] (hV : V ≠ ⊥) :
    ∃ a : A, a ≠ 0 ∧ ∀ I : Ideal A, (∀ i, I.IsDifferential (D i)) →
      (∃ y ∈ V, y ∈ I ∧ y ≠ 0) → a ∈ I :=
  lemma_differential_var_intersection_aux D hCenter (Module.finrank K V) V hV rfl

end DifferentialVar

/-! ### 3. Counterexample to `Lbslr1` without Finite-Dimensionality -/

section PolynomialDifferentialCenter

open Polynomial

private lemma eq_range_algebraMap_of_mul_derivative_eq {p q : ℚ[X]} (hq : q ≠ 0)
    (h : q * derivative p = p * derivative q) :
    algebraMap ℚ[X] (FractionRing ℚ[X]) p / algebraMap ℚ[X] (FractionRing ℚ[X]) q ∈
      Set.range (algebraMap ℚ (FractionRing ℚ[X])) := by
  classical
  let d : ℚ[X] := EuclideanDomain.gcd p q
  have hd0 : d ≠ 0 := by
    intro hd
    have hdq : d ∣ q := EuclideanDomain.gcd_dvd_right p q
    rw [hd, zero_dvd_iff] at hdq
    exact hq hdq
  obtain ⟨p', hp'⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_right p q
  have hq'0 : q' ≠ 0 := by
    intro h0
    apply hq
    rw [hq', h0, mul_zero]
  have hbez : p' * EuclideanDomain.gcdA p q + q' * EuclideanDomain.gcdB p q = 1 := by
    apply mul_left_cancel₀ hd0
    calc
      d * (p' * EuclideanDomain.gcdA p q + q' * EuclideanDomain.gcdB p q)
        = (d * p') * EuclideanDomain.gcdA p q + (d * q') * EuclideanDomain.gcdB p q := by ring
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp', ← hq']
      _ = d := (EuclideanDomain.gcd_eq_gcd_ab p q).symm
      _ = d * 1 := (mul_one d).symm
  have hdp_deriv : derivative p = derivative d * p' + d * derivative p' := by
    rw [hp', derivative_mul]
  have hdq_deriv : derivative q = derivative d * q' + d * derivative q' := by
    rw [hq', derivative_mul]
  have hred : q' * derivative p' = p' * derivative q' := by
    have hmul : d * d * (q' * derivative p' - p' * derivative q') = 0 := by
      calc
        d * d * (q' * derivative p' - p' * derivative q')
          = (d * q') * (derivative d * p' + d * derivative p') -
              (d * p') * (derivative d * q' + d * derivative q') := by ring
        _ = q * derivative p - p * derivative q := by
            rw [← hp', ← hq', ← hdp_deriv, ← hdq_deriv]
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd0 hd0))
  have hdvd : q' ∣ derivative q' := by
    refine ⟨derivative p' * EuclideanDomain.gcdA p q +
      derivative q' * EuclideanDomain.gcdB p q, ?_⟩
    calc
      derivative q'
        = (p' * EuclideanDomain.gcdA p q + q' * EuclideanDomain.gcdB p q) * derivative q' := by
          rw [hbez, one_mul]
      _ = (p' * derivative q') * EuclideanDomain.gcdA p q +
            q' * (derivative q' * EuclideanDomain.gcdB p q) := by ring
      _ = (q' * derivative p') * EuclideanDomain.gcdA p q +
            q' * (derivative q' * EuclideanDomain.gcdB p q) := by rw [hred]
      _ = q' * (derivative p' * EuclideanDomain.gcdA p q +
            derivative q' * EuclideanDomain.gcdB p q) := by ring
  have hdq' : derivative q' = 0 := Polynomial.dvd_derivative_iff.mp hdvd
  have hdp' : derivative p' = 0 := by
    have h0 : q' * derivative p' = 0 := by rw [hred, hdq', mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left hq'0
  have hq'_C : q' = C (q'.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hdq'
  have hp'_C : p' = C (p'.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hdp'
  refine ⟨p'.coeff 0 / q'.coeff 0, ?_⟩
  let Q := FractionRing ℚ[X]
  have hdQ : algebraMap ℚ[X] Q d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd0)
  calc
    algebraMap ℚ Q (p'.coeff 0 / q'.coeff 0)
      = algebraMap ℚ Q (p'.coeff 0) / algebraMap ℚ Q (q'.coeff 0) := map_div₀ _ _ _
    _ = algebraMap ℚ[X] Q (C (p'.coeff 0)) / algebraMap ℚ[X] Q (C (q'.coeff 0)) := by
        simp only [← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply ℚ ℚ[X] Q]
    _ = algebraMap ℚ[X] Q p' / algebraMap ℚ[X] Q q' := by rw [← hp'_C, ← hq'_C]
    _ = (algebraMap ℚ[X] Q d * algebraMap ℚ[X] Q p') /
          (algebraMap ℚ[X] Q d * algebraMap ℚ[X] Q q') := (mul_div_mul_left _ _ hdQ).symm
    _ = algebraMap ℚ[X] Q p / algebraMap ℚ[X] Q q := by rw [← map_mul, ← map_mul, ← hp', ← hq']

/-- On `ℚ[X]` over `ℚ`, the single Euler derivation `X • derivative'` has trivial differential
center on `FractionRing ℚ[X]`. -/
theorem euler_derivation_trivial_diff_center :
    HasTrivialDiffCenter ℚ ℚ[X]
      (fun _ : PUnit ↦ (X : ℚ[X]) • (derivative' : Derivation ℚ ℚ[X] ℚ[X])) := by
  intro f hf
  let Q := FractionRing ℚ[X]
  let D₀ : Derivation ℚ ℚ[X] ℚ[X] := (X : ℚ[X]) • (derivative' : Derivation ℚ ℚ[X] ℚ[X])
  have hf₀ : D₀.localization (nonZeroDivisors ℚ[X]) Q f = 0 := hf PUnit.unit
  obtain ⟨p, q, hq_nzd, hpq⟩ := IsFractionRing.div_surjective ℚ[X] f
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq_nzd
  let s : nonZeroDivisors ℚ[X] := ⟨q, hq_nzd⟩
  have hf_mk : f = IsLocalization.mk' Q p s := by
    rw [← hpq, IsFractionRing.mk'_eq_div]
  rw [hf_mk, Derivation.localization_mk', IsFractionRing.mk'_eq_zero_iff_eq_zero] at hf₀
  have hX : (X : ℚ[X]) * (q * derivative p - p * derivative q) = 0 := by
    have hD : s.1 * D₀ p - p * D₀ s.1 = 0 := hf₀
    have hD' : q * (X * derivative p) - p * (X * derivative q) = 0 := by
      simpa only [D₀, smul_apply, smul_eq_mul, derivative'_apply, s] using hD
    calc
      (X : ℚ[X]) * (q * derivative p - p * derivative q)
        = q * (X * derivative p) - p * (X * derivative q) := by ring
      _ = 0 := hD'
  have hmul : q * derivative p = p * derivative q :=
    sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left Polynomial.X_ne_zero)
  rw [← hpq]
  exact eq_range_algebraMap_of_mul_derivative_eq hq0 hmul

/-- **Counterexample to literal `Lbslr1` without `[FiniteDimensional K V]`**:
on `ℚ[X]` over `ℚ` with the Euler derivation `X • derivative'`, the whole space `V = ⊤` is
nonzero and the differential center is trivial, yet no nonzero `a : ℚ[X]` belongs to every
differential ideal intersecting `⊤` nontrivially. -/
theorem counterexample_lbslr1_infinite_dim :
    let D : PUnit → Derivation ℚ ℚ[X] ℚ[X] :=
      fun _ ↦ (X : ℚ[X]) • (derivative' : Derivation ℚ ℚ[X] ℚ[X])
    let V : Submodule ℚ ℚ[X] := ⊤
    V ≠ ⊥ ∧ HasTrivialDiffCenter ℚ ℚ[X] D ∧
      ∀ a : ℚ[X], a ≠ 0 →
        ∃ I : Ideal ℚ[X], (∀ i, I.IsDifferential (D i)) ∧ (∃ y ∈ V, y ∈ I ∧ y ≠ 0) ∧ a ∉ I := by
  intro D V
  refine ⟨top_ne_bot, euler_derivation_trivial_diff_center, fun a ha0 ↦ ?_⟩
  let I : Ideal ℚ[X] := Ideal.span {(X : ℚ[X]) ^ (a.natDegree + 1)}
  refine ⟨I, fun _ ↦ Ideal.isDifferential_span_X_pow_succ_euler a.natDegree, ?_, ?_⟩
  · refine ⟨(X : ℚ[X]) ^ (a.natDegree + 1), Submodule.mem_top, Ideal.subset_span rfl,
      pow_ne_zero _ Polynomial.X_ne_zero⟩
  · intro haI
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp haI
    have hle : ((X : ℚ[X]) ^ (a.natDegree + 1)).natDegree ≤ a.natDegree :=
      Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ ha0
    rw [Polynomial.natDegree_X_pow] at hle
    omega

end PolynomialDifferentialCenter

/-! ### 4. Differential Stabilization Theorem (`Theorem 3`, `T:stadD`) -/

section Theorem3

private def diffCumProd {A : Type u} [Mul A] (b : ℕ → A) : ℕ → A
  | 0 => b 0
  | n + 1 => diffCumProd b n * b (n + 1)

private lemma diffCumProd_ne_zero {A : Type u} [Ring A] [IsDomain A] {b : ℕ → A}
    (hb : ∀ i, b i ≠ 0) : ∀ n, diffCumProd b n ≠ 0
  | 0 => hb 0
  | n + 1 => mul_ne_zero (diffCumProd_ne_zero hb n) (hb (n + 1))

private lemma diffCumProd_succ_mem_span {A : Type u} [CommRing A] (b : ℕ → A) (n : ℕ) :
    diffCumProd b (n + 1) ∈ Ideal.span {diffCumProd b n} := by
  rw [diffCumProd, mul_comm]
  exact Ideal.mul_mem_left _ (b (n + 1)) (Ideal.subset_span rfl)

private lemma exists_countable_exhaustion {K : Type v} {A : Type u}
    [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    (hRank : Module.rank K A ≤ Cardinal.aleph0) :
    ∃ L : ℕ → Submodule K A,
      (∀ n, FiniteDimensional K (L n)) ∧
      (∀ n, L n ≠ ⊥) ∧
      (∀ n, L n ≤ L (n + 1)) ∧
      (∀ y : A, ∃ N : ℕ, y ∈ L N) := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  have hrank_idx : Cardinal.mk (Module.Basis.ofVectorSpaceIndex K A) = Module.rank K A :=
    b.mk_eq_rank''
  have hcnt : Countable (Module.Basis.ofVectorSpaceIndex K A) := by
    rw [← Cardinal.mk_le_aleph0_iff, hrank_idx]
    exact hRank
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex K A) := by
    by_contra! hempty
    have h0 : Module.rank K A = 0 := by
      rw [← hrank_idx, Cardinal.mk_eq_zero_iff]
      exact hempty
    have hpos : 0 < Module.rank K A := rank_pos
    exact hpos.ne' h0
  obtain ⟨e, he⟩ := exists_surjective_nat (Module.Basis.ofVectorSpaceIndex K A)
  let L : ℕ → Submodule K A := fun n ↦
    Submodule.span K (insert (1 : A)
      ((Finset.image (fun k ↦ ((e k : Module.Basis.ofVectorSpaceIndex K A) : A))
        (Finset.range (n + 1)) : Finset A) : Set A))
  refine ⟨L, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun y ↦ ?_⟩
  · exact Module.Finite.span_of_finite K ((Finset.finite_toSet _).insert 1)
  · have h1 : (1 : A) ∈ L n := Submodule.subset_span (Set.mem_insert 1 _)
    exact submodule_ne_bot_of_mem_ne_zero h1 one_ne_zero
  · refine Submodule.span_mono (Set.insert_subset_insert ?_)
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
  · let g : Module.Basis.ofVectorSpaceIndex K A → ℕ := fun j ↦ Classical.choose (he j)
    let N : ℕ := (b.repr y).support.sup g
    refine ⟨N, ?_⟩
    have hy_sum : y = ∑ j ∈ (b.repr y).support, b.repr y j • b j := by
      have hrepr := b.linearCombination_repr y
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
      exact hrepr.symm
    rw [hy_sum]
    refine Submodule.sum_mem (L N) fun j hj ↦ Submodule.smul_mem (L N) _ ?_
    refine Submodule.subset_span (Set.mem_insert_of_mem 1 ?_)
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    refine ⟨g j, Nat.lt_succ_of_le (Finset.le_sup hj), ?_⟩
    have hchoose : e (g j) = j := Classical.choose_spec (he j)
    rw [hchoose, Module.Basis.ofVectorSpace_apply_self]

/-- **Theorem 3** (`T:stadD`, `TStabArx.tex:128–131, 215–247`):
if `A` is a countable-dimensional commutative domain over a field `K` and
`D : ι → Derivation K A A` is a family of `K`-derivations whose differential center in
`FractionRing A` is trivial, then `A` admits a differentially stabilizing sequence `a : ℕ → A`. -/
theorem theorem_3 {K : Type v} {A : Type u} {ι : Type w}
    [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    (hRank : Module.rank K A ≤ Cardinal.aleph0)
    (D : ι → Derivation K A A) (hCenter : HasTrivialDiffCenter K A D) :
    ∃ a : ℕ → A, IsDiffStabilizing K A D a := by
  obtain ⟨L, hLfin, hLne, _, hLex⟩ := exists_countable_exhaustion hRank
  have hstep : ∀ n : ℕ, ∃ b : A, b ≠ 0 ∧ ∀ I : Ideal A, (∀ i, I.IsDifferential (D i)) →
      (∃ y ∈ L n, y ∈ I ∧ y ≠ 0) → b ∈ I := fun n ↦
    have := hLfin n
    lemma_differential_var_intersection D hCenter (L n) (hLne n)
  choose b hb0 hbI using hstep
  refine ⟨diffCumProd b, diffCumProd_ne_zero hb0, diffCumProd_succ_mem_span b, fun I hI hDI ↦ ?_⟩
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨N, hyLN⟩ := hLex y
  have hbN : b N ∈ I := hbI N I hDI ⟨y, hyLN, hyI, hy0⟩
  have haN : diffCumProd b N ∈ I := by
    cases N with
    | zero => exact hbN
    | succ k => exact I.mul_mem_left (diffCumProd b k) hbN
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using haN
  | succ k ih =>
    have hk := ih (Nat.le_add_right N k)
    rw [← Nat.add_assoc, diffCumProd]
    exact I.mul_mem_right (b (N + k + 1)) hk

end Theorem3

/-! ### 5. Non-Vacuity Witness for Theorem 3 -/

section NonVacuity

open Polynomial

private lemma derivative_trivial_diff_center :
    HasTrivialDiffCenter ℚ ℚ[X]
      (fun _ : PUnit ↦ (derivative' : Derivation ℚ ℚ[X] ℚ[X])) := by
  intro f hf
  let Q := FractionRing ℚ[X]
  let D₀ : Derivation ℚ ℚ[X] ℚ[X] := derivative'
  have hf₀ : D₀.localization (nonZeroDivisors ℚ[X]) Q f = 0 := hf PUnit.unit
  obtain ⟨p, q, hq_nzd, hpq⟩ := IsFractionRing.div_surjective ℚ[X] f
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq_nzd
  let s : nonZeroDivisors ℚ[X] := ⟨q, hq_nzd⟩
  have hf_mk : f = IsLocalization.mk' Q p s := by
    rw [← hpq, IsFractionRing.mk'_eq_div]
  rw [hf_mk, Derivation.localization_mk', IsFractionRing.mk'_eq_zero_iff_eq_zero] at hf₀
  have hmul : q * derivative p = p * derivative q := by
    have hD : s.1 * D₀ p - p * D₀ s.1 = 0 := hf₀
    have hD' : q * derivative p - p * derivative q = 0 := by
      simpa only [D₀, derivative'_apply, s] using hD
    exact sub_eq_zero.mp hD'
  rw [← hpq]
  exact eq_range_algebraMap_of_mul_derivative_eq hq0 hmul

/-- Non-vacuity witness for `theorem_3`: over `ℚ`, the polynomial ring `ℚ[X]` has countable
dimension and trivial differential center under `Polynomial.derivative'`, hence admits a
differentially stabilizing sequence. -/
theorem non_vacuity_theorem_3 :
    Module.rank ℚ ℚ[X] ≤ Cardinal.aleph0 ∧
      HasTrivialDiffCenter ℚ ℚ[X]
        (fun _ : PUnit ↦ (derivative' : Derivation ℚ ℚ[X] ℚ[X])) ∧
      ∃ a : ℕ → ℚ[X],
        IsDiffStabilizing ℚ ℚ[X]
          (fun _ : PUnit ↦ (derivative' : Derivation ℚ ℚ[X] ℚ[X])) a := by
  have hRank : Module.rank ℚ ℚ[X] ≤ Cardinal.aleph0 := by
    rw [← (Polynomial.basisMonomials ℚ).mk_eq_rank'', Cardinal.mk_nat]
  exact ⟨hRank, derivative_trivial_diff_center, theorem_3 hRank _ derivative_trivial_diff_center⟩

end NonVacuity

end Papers.arxiv_2510_25455

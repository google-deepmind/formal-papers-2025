module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai-Hoan Nguyen-Dang, Nguyen Thai Hung,
   "α-monogeneity of pure number fields: criterion and density", arXiv:2510.20232v3,
   https://arxiv.org/abs/2510.20232v2, DOI: https://doi.org/10.1142/S1793042126501228. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.NumberTheory.NumberField.Index.Basic
public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Polynomial.MapZMod
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# $\alpha$-Monogeneity Criterion for Pure Number Fields

This module formalizes the Dedekind index criterion and the $\alpha$-monogeneity criterion for pure
number fields $K = \mathbb{Q}(\alpha)$ with $\alpha^n = m$ ($n \ge 2$, $X^n - m$ irreducible over
$\mathbb{Q}$), unconditionally under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2510.20232».IsPureGenerator`: predicate asserting that $\alpha \in \mathcal{O}_K$
  satisfies $\alpha^n = m$, $K = \mathbb{Q}(\alpha)$, and $X^n - m$ is irreducible over
  $\mathbb{Q}$ with $n \ge 2$.
* `Papers.«arxiv-2510.20232».IsPureNumberField`: existential predicate asserting that a field $K$ is
  a pure number field of degree $n$.
* `Papers.«arxiv-2510.20232».IsAlphaMonogenic`: predicate asserting $\mathbb{Z}[\alpha] =
  \mathcal{O}_K$.

## Main results

* `Papers.«arxiv-2510.20232».dedekind_index_criterion`,
  `Papers.«arxiv-2510.20232».dvd_index_iff_exists_two_le_and_dvd`,
  `Papers.«arxiv-2510.20232».sublattice_discr_eq_index_sq_mul_discr`,
  `Papers.«arxiv-2510.20232».discr_pure_eq_index_sq_mul_discr`: Dedekind's index criterion, the
  sublattice discriminant-index relation, and the specialization to $X^n - m$.
* `Papers.«arxiv-2510.20232».prime_dvd_mul_of_dvd_index_pure`: every prime dividing
  $[\mathcal{O}_K : \mathbb{Z}[\alpha]]$ divides $mn$.
* `Papers.«arxiv-2510.20232».emultiplicity_pow_prime_pow_sub_of_not_dvd`,
  `Papers.«arxiv-2510.20232».emultiplicity_pow_prime_pow_sub_of_emultiplicity_eq_one`:
  $p$-adic valuation reduction from $m^{p^r} - m$ to $m^p - m$ ($r \ge 1$).
* `Papers.«arxiv-2510.20232».isAlphaMonogenic_iff_squarefree_and_emultiplicity_eq_one`:
  $\mathbb{Z}[\alpha] = \mathcal{O}_K$ iff $m$ is square-free and $v_p(m^p - m) = 1$ for every
  prime $p \mid n$.
* `Papers.«arxiv-2510.20232».prime_support_index_eq`: exact prime support of
  $[\mathcal{O}_K : \mathbb{Z}[\alpha]]$.
* `Papers.«arxiv-2510.20232».isAlphaMonogenic_two_iff` through `isAlphaMonogenic_six_iff`:
  explicit congruence criteria for $n \in \{2, 3, 4, 5, 6\}$.
* Concrete witnesses for $\mathbb{Q}(\sqrt{-2})$, $\mathbb{Q}(\sqrt[3]{3})$,
  $\mathbb{Q}(\sqrt[5]{6})$ (all $\alpha$-monogenic) and $\mathbb{Q}(\sqrt{5})$,
  $\mathbb{Q}(\sqrt[3]{10})$, $\mathbb{Q}(\sqrt[3]{12})$ (non-$\alpha$-monogenic).

## Source correspondence

Formalizes Section 1 (`\label{thm:intro-criterion}`) and Section 2 (`\label{sec:criterion}`) of
`revised_IJNT_2.tex`:
* `\label{thm:dedekind-index}`: `dedekind_index_criterion`, `dvd_index_iff_exists_two_le_and_dvd`
* `\label{thm:index-disc}`: `sublattice_discr_eq_index_sq_mul_discr`,
  `discr_pure_eq_index_sq_mul_discr`
* `\label{lem:support}`: `prime_dvd_mul_of_dvd_index_pure`,
  `isAlphaMonogenic_iff_forall_prime_dvd_mul_not_dvd_index`
* `\label{lem:valuation-reduction}`: `emultiplicity_pow_prime_pow_sub_of_not_dvd`,
  `emultiplicity_pow_prime_pow_sub_of_emultiplicity_eq_one`
* `\label{thm:main}`, `\label{thm:intro-criterion}`:
  `isAlphaMonogenic_iff_squarefree_and_emultiplicity_eq_one`
* `\label{cor:prime-support}`: `prime_dvd_index_iff_prime_support`, `prime_support_index_eq`
* `\label{cor:small-degrees}`: `isAlphaMonogenic_two_iff`, `isAlphaMonogenic_three_iff`,
  `isAlphaMonogenic_four_iff`, `isAlphaMonogenic_five_iff`, `isAlphaMonogenic_six_iff`
* Examples (`\label{sec:criterion}`, opening paragraph): `sqrtNegTwo_witness`, `cbrtThree_witness`,
  `fifthRootSix_witness`, `sqrtFive_not_alphaMonogenic_witness`,
  `cbrtTen_not_alphaMonogenic_witness`, `cbrtTwelve_not_alphaMonogenic_witness`
-/

public section

namespace Papers.arxiv_2510_20232

open Polynomial NumberField TauCeti.NumberField
open scoped NumberField

/-! ### Pure number fields and $\alpha$-monogeneity -/

/-- An algebraic integer $\alpha \in \mathcal{O}_K$ is a pure generator of degree $n \ge 2$ and
radicand $m \in \mathbb{Z}$ when $X^n - m$ is irreducible over $\mathbb{Q}$, $\alpha^n = m$, and
$K = \mathbb{Q}(\alpha)$. -/
def IsPureGenerator (n : ℕ) (m : ℤ) {K : Type*} [Field K] [CharZero K] (α : 𝓞 K) : Prop :=
  2 ≤ n ∧ Irreducible (X ^ n - C (m : ℚ)) ∧ (α : K) ^ n = (m : K) ∧
    Algebra.adjoin ℚ {(α : K)} = ⊤

/-- Unfolding lemma for `IsPureGenerator`. -/
theorem isPureGenerator_def (n : ℕ) (m : ℤ) {K : Type*} [Field K] [CharZero K] (α : 𝓞 K) :
    IsPureGenerator n m α ↔
      2 ≤ n ∧ Irreducible (X ^ n - C (m : ℚ)) ∧ (α : K) ^ n = (m : K) ∧
        Algebra.adjoin ℚ {(α : K)} = ⊤ :=
  Iff.rfl

/-- Characterization of `IsPureGenerator`. -/
@[simp, grind =]
theorem isPureGenerator_iff (n : ℕ) (m : ℤ) {K : Type*} [Field K] [CharZero K] (α : 𝓞 K) :
    IsPureGenerator n m α ↔
      2 ≤ n ∧ Irreducible (X ^ n - C (m : ℚ)) ∧ (α : K) ^ n = (m : K) ∧
        Algebra.adjoin ℚ {(α : K)} = ⊤ :=
  Iff.rfl

/-- A field $K$ is a pure number field of degree $n$ if it admits a pure generator of degree $n$
with integer radicand. -/
def IsPureNumberField (n : ℕ) (K : Type*) [Field K] [CharZero K] : Prop :=
  ∃ (m : ℤ) (α : 𝓞 K), IsPureGenerator n m α

/-- Unfolding lemma for `IsPureNumberField`. -/
theorem isPureNumberField_def (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsPureNumberField n K ↔ ∃ (m : ℤ) (α : 𝓞 K), IsPureGenerator n m α :=
  Iff.rfl

/-- Characterization of `IsPureNumberField`. -/
@[simp, grind =]
theorem isPureNumberField_iff (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsPureNumberField n K ↔ ∃ (m : ℤ) (α : 𝓞 K), IsPureGenerator n m α :=
  Iff.rfl

/-- An algebraic integer $\alpha \in \mathcal{O}_K$ generates a power basis of the ring of integers
($\alpha$-monogeneity) when $\mathbb{Z}[\alpha] = \mathcal{O}_K$. -/
def IsAlphaMonogenic {K : Type*} [Field K] (α : 𝓞 K) : Prop :=
  Algebra.adjoin ℤ ({α} : Set (𝓞 K)) = ⊤

/-- Unfolding lemma for `IsAlphaMonogenic`. -/
theorem isAlphaMonogenic_def {K : Type*} [Field K] (α : 𝓞 K) :
    IsAlphaMonogenic α ↔ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) = ⊤ :=
  Iff.rfl

/-- Characterization of `IsAlphaMonogenic`. -/
@[simp, grind =]
theorem isAlphaMonogenic_iff {K : Type*} [Field K] (α : 𝓞 K) :
    IsAlphaMonogenic α ↔ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) = ⊤ :=
  Iff.rfl

namespace IsPureGenerator

section

variable {n : ℕ} {m : ℤ} {K : Type*} [Field K] [CharZero K] {α : 𝓞 K}

/-- A pure generator has degree at least $2$. -/
theorem two_le (h : IsPureGenerator n m α) : 2 ≤ n :=
  h.1

/-- A pure generator has positive degree. -/
theorem pos (h : IsPureGenerator n m α) : 0 < n := by
  have := h.two_le
  omega

/-- The defining binomial $X^n - m$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_rat (h : IsPureGenerator n m α) : Irreducible (X ^ n - C (m : ℚ)) :=
  h.2.1

/-- The defining binomial $X^n - m$ is irreducible over $\mathbb{Z}$. -/
theorem irreducible_int (h : IsPureGenerator n m α) : Irreducible (X ^ n - C m : ℤ[X]) := by
  have hmon : (X ^ n - C m : ℤ[X]).Monic := monic_X_pow_sub_C m h.pos.ne'
  rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  simpa using h.irreducible_rat

/-- The radicand $m$ of a pure generator is nonzero. -/
theorem ne_zero (h : IsPureGenerator n m α) : m ≠ 0 := by
  rintro rfl
  have hirr : Irreducible (X ^ n : ℚ[X]) := by simpa using h.irreducible_rat
  have h2 := h.two_le
  exact not_irreducible_pow (by omega) hirr

/-- In $K$, $\alpha^n = m$. -/
theorem pow_eq (h : IsPureGenerator n m α) : (α : K) ^ n = (m : K) :=
  h.2.2.1

/-- In $\mathcal{O}_K$, $\alpha^n = m$. -/
theorem pow_int_eq (h : IsPureGenerator n m α) : α ^ n = algebraMap ℤ (𝓞 K) m := by
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [map_pow, ← RingOfIntegers.coe_eq_algebraMap, h.pow_eq,
    ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, algebraMap_int_eq, eq_intCast]

/-- $\alpha$ generates $K$ as a $\mathbb{Q}$-algebra. -/
theorem adjoin_rat_eq_top (h : IsPureGenerator n m α) : Algebra.adjoin ℚ {(α : K)} = ⊤ :=
  h.2.2.2

/-- The minimal polynomial of $\alpha$ over $\mathbb{Q}$ is $X^n - m$. -/
theorem minpoly_rat (h : IsPureGenerator n m α) : minpoly ℚ (α : K) = X ^ n - C (m : ℚ) := by
  refine (minpoly.eq_of_irreducible_of_monic h.irreducible_rat ?_
    (monic_X_pow_sub_C (m : ℚ) h.pos.ne')).symm
  simp [h.pow_eq]

/-- The minimal polynomial of $\alpha$ over $\mathbb{Z}$ is $X^n - m$. -/
theorem minpoly_int (h : IsPureGenerator n m α) : minpoly ℤ α = X ^ n - C m := by
  have hint : IsIntegral ℤ α := RingOfIntegers.isIntegral α
  have hfrac := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hint
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← hfrac, ← RingOfIntegers.coe_eq_algebraMap, h.minpoly_rat]
  simp [Polynomial.map_sub, Polynomial.map_pow]

/-- A pure number field of degree $n$ has degree $n$ over $\mathbb{Q}$. -/
theorem finrank_eq (h : IsPureGenerator n m α) : Module.finrank ℚ K = n := by
  have hint : IsIntegral ℚ (α : K) := (α.2 : IsIntegral ℤ (α : K)).tower_top
  rw [(PowerBasis.ofAdjoinEqTop' hint h.adjoin_rat_eq_top).finrank,
    PowerBasis.ofAdjoinEqTop'_dim, h.minpoly_rat, natDegree_X_pow_sub_C]

/-- A field with a pure generator is a number field. -/
theorem numberField (h : IsPureGenerator n m α) : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional :=
    let hint : IsIntegral ℚ (α : K) := (α.2 : IsIntegral ℤ (α : K)).tower_top
    Module.Finite.of_basis (PowerBasis.ofAdjoinEqTop' hint h.adjoin_rat_eq_top).basis

end

/-- Package a pure generator as an `IntegralPrimitiveElement` of the number field $K$. -/
def toIntegralPrimitiveElement {n : ℕ} {m : ℤ} {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator n m α) : IntegralPrimitiveElement K :=
  ⟨α, h.adjoin_rat_eq_top⟩

/-- The underlying algebraic integer of `h.toIntegralPrimitiveElement` is $\alpha$. -/
@[simp]
theorem coe_toIntegralPrimitiveElement {n : ℕ} {m : ℤ} {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : IsPureGenerator n m α) :
    (h.toIntegralPrimitiveElement : 𝓞 K) = α := by
  unfold toIntegralPrimitiveElement
  rfl

end IsPureGenerator

/-- If $K$ is $\alpha$-monogenic, then $K$ is monogenic. -/
theorem IsAlphaMonogenic.isMonogenic {K : Type*} [Field K] {α : 𝓞 K}
    (h : IsAlphaMonogenic α) : IsMonogenic K :=
  isMonogenic_def.mpr ⟨α, h⟩

/-- An integral primitive element generates $\mathcal{O}_K$ over $\mathbb{Z}$ iff its index is $1$.
-/
theorem isAlphaMonogenic_iff_index_eq_one {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) :
    IsAlphaMonogenic (θ : 𝓞 K) ↔ θ.index = 1 := by
  rw [isAlphaMonogenic_def, ← IntegralPrimitiveElement.adjoin_def θ,
    IntegralPrimitiveElement.index_eq_one_iff]

/-- A pure generator $\alpha$ gives $\mathbb{Z}[\alpha] = \mathcal{O}_K$ iff its index in
$\mathcal{O}_K$ is $1$. -/
theorem isAlphaMonogenic_iff_toIntegralPrimitiveElement_index_eq_one
    {n : ℕ} {m : ℤ} {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator n m α) :
    IsAlphaMonogenic α ↔ h.toIntegralPrimitiveElement.index = 1 :=
  isAlphaMonogenic_iff_index_eq_one h.toIntegralPrimitiveElement

/-! ### Dedekind's index criterion and the discriminant–index identity -/

/-- Dedekind's index criterion for an integral primitive element $\theta$: a prime $p$ does not
divide $[\mathcal{O}_K : \mathbb{Z}[\theta]]$ iff for every irreducible factor $\varphi_i$ of
$f \bmod p$ with multiplicity $e_i \ge 1$ in a monic lift $f = \prod \Phi_i^{e_i} + p H$, either
$e_i = 1$ or $\varphi_i \nmid \overline{H}$. -/
theorem dedekind_index_criterion {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {φ : ι → (ZMod p)[X]} {e : ι → ℕ} {Φ : ι → ℤ[X]} {H : ℤ[X]}
    (hφ : ∀ i, Irreducible (φ i)) (hφm : ∀ i, (φ i).Monic)
    (hinj : Function.Injective φ) (he : ∀ i, 0 < e i)
    (hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod p)) = φ i)
    (hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ i, Φ i ^ e i) :
    ¬ p ∣ θ.index ↔ ∀ i, e i = 1 ∨ ¬ φ i ∣ H.map (Int.castRingHom (ZMod p)) :=
  θ.not_dvd_index_iff hφ hφm hinj he hΦ hH

/-- Positive form of Dedekind's index criterion: a prime $p$ divides
$[\mathcal{O}_K : \mathbb{Z}[\theta]]$ iff $\varphi_i \mid \overline{H}$ in $\mathbb{F}_p[X]$ for
some $i$ with $e_i \ge 2$. -/
theorem dvd_index_iff_exists_two_le_and_dvd {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {φ : ι → (ZMod p)[X]} {e : ι → ℕ} {Φ : ι → ℤ[X]} {H : ℤ[X]}
    (hφ : ∀ i, Irreducible (φ i)) (hφm : ∀ i, (φ i).Monic)
    (hinj : Function.Injective φ) (he : ∀ i, 0 < e i)
    (hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod p)) = φ i)
    (hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ i, Φ i ^ e i) :
    p ∣ θ.index ↔ ∃ i, 2 ≤ e i ∧ φ i ∣ H.map (Int.castRingHom (ZMod p)) := by
  rw [← not_iff_not, dedekind_index_criterion θ hφ hφm hinj he hΦ hH, not_exists]
  refine forall_congr' fun i => ?_
  have hi := he i
  constructor
  · rintro (he1 | hndvd) ⟨h2, hdvd⟩
    · omega
    · exact hndvd hdvd
  · intro hnot
    by_cases hdvd : φ i ∣ H.map (Int.castRingHom (ZMod p))
    · left
      have hlt : ¬ 2 ≤ e i := fun h2 => hnot ⟨h2, hdvd⟩
      omega
    · exact Or.inr hdvd

/-- A finite-index $\mathbb{Z}$-sublattice of $\mathcal{O}_K$ has the same $\mathbb{Z}$-rank as
$\mathcal{O}_K$. -/
private theorem card_eq_finrank_of_finite_quotient {K : Type*} [Field K] [NumberField K]
    (N : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ N)] {ι : Type*} [Fintype ι]
    (γ : Module.Basis ι ℤ N) :
    Fintype.card ι = Module.finrank ℤ (𝓞 K) := by
  classical
  let _ : Fintype (𝓞 K ⧸ N) := Fintype.ofFinite _
  have hk_pos : 0 < Fintype.card (𝓞 K ⧸ N) := Fintype.card_pos
  have hk_mem : ∀ x : 𝓞 K, (Fintype.card (𝓞 K ⧸ N) : ℤ) • x ∈ N := by
    intro x
    have hq : Fintype.card (𝓞 K ⧸ N) • N.mkQ x = 0 := by
      obtain ⟨d, hd⟩ := addOrderOf_dvd_card (x := N.mkQ x)
      rw [hd, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    rw [← map_nsmul, Submodule.mkQ_apply, ← natCast_zsmul] at hq
    exact (Submodule.Quotient.mk_eq_zero N).mp hq
  let f : 𝓞 K →ₗ[ℤ] N :=
    LinearMap.codRestrict N ((Fintype.card (𝓞 K ⧸ N) : ℤ) • LinearMap.id) hk_mem
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : (Fintype.card (𝓞 K ⧸ N) : ℤ) • x = (Fintype.card (𝓞 K ⧸ N) : ℤ) • y :=
      congrArg Subtype.val hxy
    exact smul_right_injective (𝓞 K) (Int.natCast_ne_zero.mpr hk_pos.ne') h1
  have hle : Module.finrank ℤ (𝓞 K) ≤ Module.finrank ℤ N :=
    LinearMap.finrank_le_finrank_of_injective hf_inj
  have hge : Module.finrank ℤ N ≤ Module.finrank ℤ (𝓞 K) := Submodule.finrank_le N
  rw [← Module.finrank_eq_card_basis γ]
  exact le_antisymm hge hle

/-- The discriminant of a $\mathbb{Z}$-basis of a finite-index sublattice $N \subset \mathcal{O}_K$
equals $[\mathcal{O}_K : N]^2 \mathrm{disc}(\mathcal{O}_K/\mathbb{Z})$. -/
theorem sublattice_discr_eq_index_sq_mul_discr {K : Type*} [Field K] [NumberField K]
    (N : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ N)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Module.Basis ι ℤ N) :
    Algebra.discr ℚ (fun i => algebraMap (𝓞 K) K (γ i : 𝓞 K)) =
      (N.cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) :=
  N.discr_eq_cardQuot_sq_mul_discr γ (card_eq_finrank_of_finite_quotient N γ)

/-- The polynomial discriminant of the minimal polynomial of an integral primitive element equals
the square of its index times the field discriminant. -/
theorem discr_minpoly_eq_index_sq_mul_discr {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) :
    (minpoly ℤ θ.1).discr = (θ.index : ℤ) ^ 2 * NumberField.discr K :=
  θ.discr_minpoly_eq_index_sq_mul_discr

/-- Discriminant formula for $X^n - m$ with $1 \le n$. -/
theorem discr_X_pow_sub_C_pure {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    (X ^ n - C m : ℤ[X]).discr =
      (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m ^ (n - 1) := by
  rw [discr_X_pow_sub_C, neg_pow m (n - 1)]
  have hparity : (n * (n - 1) / 2 + (n - 1)) % 2 = ((n - 1) * (n - 2) / 2) % 2 := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 1 - 2 = k - 1 := by omega
    rw [hsub1, hsub2]
    cases k with
    | zero => simp
    | succ j =>
      have hmul : (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by ring
      have hdiv : ((j + 1) * j + 2 * (j + 1)) / 2 = (j + 1) * j / 2 + (j + 1) :=
        Nat.add_mul_div_left _ _ zero_lt_two
      rw [Nat.add_sub_cancel, hmul, hdiv]
      omega
  have hsign : (-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (n - 1) =
      (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, hparity, ← neg_one_pow_eq_pow_mod_two]
  calc
    (-1 : ℤ) ^ (n * (n - 1) / 2) * (n : ℤ) ^ n * ((-1 : ℤ) ^ (n - 1) * m ^ (n - 1))
        = ((-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (n - 1)) * (n : ℤ) ^ n * m ^ (n - 1) := by
          ring
    _ = (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m ^ (n - 1) := by rw [hsign]

/-- Specialization of the discriminant–index identity to a pure generator $\alpha$ with
$\alpha^n = m$. -/
theorem discr_pure_eq_index_sq_mul_discr {n : ℕ} {m : ℤ} {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : IsPureGenerator n m α) :
    (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m ^ (n - 1) =
      (h.toIntegralPrimitiveElement.index : ℤ) ^ 2 * NumberField.discr K := by
  have hd := h.toIntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr
  rw [h.coe_toIntegralPrimitiveElement, h.minpoly_int,
    discr_X_pow_sub_C_pure (by have := h.two_le; omega)] at hd
  exact hd

/-! ### Prime support of the index -/

/-- Every prime dividing $[\mathcal{O}_K : \mathbb{Z}[\alpha]]$ divides $mn$. -/
theorem prime_dvd_mul_of_dvd_index_pure {n : ℕ} {m : ℤ} {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : IsPureGenerator n m α) {p : ℕ} (hp : p.Prime)
    (hpidx : p ∣ h.toIntegralPrimitiveElement.index) :
    (p : ℤ) ∣ m * n := by
  have hdisc := discr_pure_eq_index_sq_mul_discr h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_sq : (p : ℤ) ∣ (h.toIntegralPrimitiveElement.index : ℤ) ^ 2 := by
    rw [sq]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpidx) _
  have hdvd : (p : ℤ) ∣ (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m ^ (n - 1) := by
    rw [hdisc]
    exact hp_sq.mul_right _
  rcases hpZ.dvd_or_dvd hdvd with h1 | hm
  · rcases hpZ.dvd_or_dvd h1 with hneg | hn
    · exfalso
      exact hpZ.not_isUnit (isUnit_of_dvd_unit hneg (isUnit_one.neg.pow _))
    · exact dvd_mul_of_dvd_right (hpZ.dvd_of_dvd_pow hn) m
  · exact dvd_mul_of_dvd_left (hpZ.dvd_of_dvd_pow hm) n

/-- $K$ is $\alpha$-monogenic iff no prime dividing $mn$ divides
$[\mathcal{O}_K : \mathbb{Z}[\alpha]]$. -/
theorem isAlphaMonogenic_iff_forall_prime_dvd_mul_not_dvd_index {n : ℕ} {m : ℤ}
    {K : Type*} [Field K] [NumberField K] {α : 𝓞 K} (h : IsPureGenerator n m α) :
    IsAlphaMonogenic α ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m * n → ¬ p ∣ h.toIntegralPrimitiveElement.index := by
  rw [isAlphaMonogenic_iff_toIntegralPrimitiveElement_index_eq_one h]
  constructor
  · intro h1 p _ _ hdvd
    rw [h1, Nat.dvd_one] at hdvd
    exact Nat.Prime.ne_one ‹p.Prime› hdvd
  · intro hall
    by_contra hne
    have hpos : 0 < h.toIntegralPrimitiveElement.index :=
      IntegralPrimitiveElement.index_pos h.toIntegralPrimitiveElement
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    exact hall p hp (prime_dvd_mul_of_dvd_index_pure h hp hpdvd) hpdvd

/-! ### Valuation reduction from $m^{p^r} - m$ to $m^p - m$ -/

/-- If $p$ is prime, $p \nmid m$, and $r \ge 1$, then $v_p(m^{p^r} - m) = v_p(m^p - m)$. -/
theorem emultiplicity_pow_prime_pow_sub_of_not_dvd {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) :
    emultiplicity (p : ℤ) (m ^ p ^ r - m) = emultiplicity (p : ℤ) (m ^ p - m) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let u : ℕ := ∑ i ∈ Finset.range r, p ^ i
  have hsum_exp : (p - 1) * u = p ^ r - 1 := by
    have hgeomZ : ((u : ℤ)) * ((p : ℤ) - 1) = (p : ℤ) ^ r - 1 := by
      simpa [u] using geom_sum_mul (p : ℤ) r
    have hle1 : 1 ≤ p := hp.one_lt.le
    have hler : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    zify [hle1, hler]
    linarith
  let A : ℤ := m ^ (p - 1)
  have hfac_r : m ^ p ^ r - m = m * (A ^ u - 1) := by
    have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    calc
      m ^ p ^ r - m = m ^ (1 + (p ^ r - 1)) - m := by rw [Nat.add_sub_cancel' hpr]
      _ = m * (m ^ (p ^ r - 1) - 1) := by rw [pow_add, pow_one]; ring
      _ = m * ((m ^ (p - 1)) ^ u - 1) := by rw [← pow_mul, hsum_exp]
  have hfac_1 : m ^ p - m = m * (A - 1) := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc
      m ^ p - m = m ^ (1 + (p - 1)) - m := by rw [Nat.add_sub_cancel' hp1]
      _ = m * (m ^ (p - 1) - 1) := by rw [pow_add, pow_one]; ring
  have hS_factor : A ^ u - 1 = (A - 1) * ∑ i ∈ Finset.range u, A ^ i := by
    rw [← geom_sum_mul A u]
    ring
  have hA_mod : (A : ZMod p) = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hm0 : (m : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [A] using ZMod.pow_card_sub_one_eq_one hm0
  have hu_mod : (u : ZMod p) = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hsum : u = 1 + p * ∑ i ∈ Finset.range r', p ^ i := by
      simp only [u, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]
      ring
    rw [hsum]
    push_cast
    simp
  have hsum_mod : ((∑ i ∈ Finset.range u, A ^ i : ℤ) : ZMod p) = 1 := by
    push_cast
    simp [hA_mod, hu_mod]
  have hndvd_sum : ¬ (p : ℤ) ∣ ∑ i ∈ Finset.range u, A ^ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hsum_mod]
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero
  rw [hfac_r, hfac_1, emultiplicity_mul hpZ, emultiplicity_mul hpZ, hS_factor,
    emultiplicity_mul hpZ, emultiplicity_eq_zero.mpr hndvd_sum, add_zero]

/-- If $p$ is prime and $p \mid m$, then $v_p(m^p - m) = v_p(m)$. -/
private theorem emultiplicity_pow_prime_sub_of_dvd {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm : (p : ℤ) ∣ m) :
    emultiplicity (p : ℤ) (m ^ p - m) = emultiplicity (p : ℤ) m := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hfac : m ^ p - m = m * (m ^ (p - 1) - 1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hp1, add_comm, pow_add, pow_one]
    ring
  have hndvd : ¬ (p : ℤ) ∣ m ^ (p - 1) - 1 := by
    intro hdvd
    have hm_pow : (p : ℤ) ∣ m ^ (p - 1) := dvd_pow hm (by have := hp.two_le; omega)
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_sub hm_pow hdvd
    exact hpZ.not_isUnit (isUnit_of_dvd_one h1)
  rw [hfac, emultiplicity_mul hpZ, emultiplicity_eq_zero.mpr hndvd, add_zero]

/-- If $p$ is prime, $r \ge 1$, and $v_p(m) = 1$, then $v_p(m^{p^r} - m) = v_p(m^p - m) = 1$. -/
theorem emultiplicity_pow_prime_pow_sub_of_emultiplicity_eq_one {p r : ℕ} (hp : p.Prime)
    (hr : 1 ≤ r) {m : ℤ} (hm : emultiplicity (p : ℤ) m = 1) :
    emultiplicity (p : ℤ) (m ^ p ^ r - m) = 1 ∧ emultiplicity (p : ℤ) (m ^ p - m) = 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpm : (p : ℤ) ∣ m := dvd_of_emultiplicity_pos (by rw [hm]; exact zero_lt_one)
  have h1 : emultiplicity (p : ℤ) (m ^ p - m) = 1 := by
    rw [emultiplicity_pow_prime_sub_of_dvd hp hpm, hm]
  refine ⟨?_, h1⟩
  have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hpr2 : 2 ≤ p ^ r := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hfac : m ^ p ^ r - m = m * (m ^ (p ^ r - 1) - 1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hpr, add_comm, pow_add, pow_one]
    ring
  have hndvd : ¬ (p : ℤ) ∣ m ^ (p ^ r - 1) - 1 := by
    intro hdvd
    have hm_pow : (p : ℤ) ∣ m ^ (p ^ r - 1) := dvd_pow hpm (by omega)
    have h1' : (p : ℤ) ∣ 1 := by simpa using dvd_sub hm_pow hdvd
    exact hpZ.not_isUnit (isUnit_of_dvd_one h1')
  rw [hfac, emultiplicity_mul hpZ, emultiplicity_eq_zero.mpr hndvd, add_zero, hm]

/-! ### Local Dedekind analysis and the $\alpha$-monogeneity criterion -/

/-- When $p \mid m$, a prime $p$ divides $[\mathcal{O}_K : \mathbb{Z}[\alpha]]$ iff $p^2 \mid m$. -/
private theorem dvd_index_iff_two_le_emultiplicity_of_dvd {n : ℕ} {m : ℤ} {K : Type*}
    [Field K] [NumberField K] {α : 𝓞 K} (h : IsPureGenerator n m α) {p : ℕ}
    (hp : p.Prime) (hpm : (p : ℤ) ∣ m) :
    p ∣ h.toIntegralPrimitiveElement.index ↔ 2 ≤ emultiplicity (p : ℤ) m := by
  have : Fact p.Prime := ⟨hp⟩
  let θ := h.toIntegralPrimitiveElement
  let H : ℤ[X] := C (-(m / (p : ℤ)))
  have hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ _ : Fin 1, (X : ℤ[X]) ^ n := by
    rw [h.coe_toIntegralPrimitiveElement, h.minpoly_int, Fin.prod_univ_one]
    simp only [H, ← C_mul, mul_neg, Int.mul_ediv_cancel' hpm, map_neg]
    ring
  have hcrit := dedekind_index_criterion θ (ι := Fin 1) (φ := fun _ => (X : (ZMod p)[X]))
    (e := fun _ => n) (Φ := fun _ => (X : ℤ[X])) (H := H)
    (fun _ => irreducible_X) (fun _ => monic_X) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => h.pos) (fun _ => map_X _) hH
  have hn1 : n ≠ 1 := by have := h.two_le; omega
  have hHbar : H.map (Int.castRingHom (ZMod p)) = C ((-(m / (p : ℤ)) : ℤ) : ZMod p) := by
    simp [H]
  have h_not : ¬ p ∣ θ.index ↔ ¬ (p : ℤ) ^ 2 ∣ m := by
    rw [hcrit, hHbar]
    simp only [forall_const, hn1, false_or]
    have hdvd_iff : (X : (ZMod p)[X]) ∣ C ((-(m / (p : ℤ)) : ℤ) : ZMod p) ↔
        (p : ℤ) ^ 2 ∣ m := by
      have hC_iff : (X : (ZMod p)[X]) ∣ C ((-(m / (p : ℤ)) : ℤ) : ZMod p) ↔
          ((-(m / (p : ℤ)) : ℤ) : ZMod p) = 0 := by
        constructor
        · intro hXd
          by_contra hnz
          have hdeg : (X : (ZMod p)[X]).natDegree ≤
              (C ((-(m / (p : ℤ)) : ℤ) : ZMod p)).natDegree :=
            natDegree_le_of_dvd hXd (C_ne_zero.mpr hnz)
          simp at hdeg
        · intro hz
          rw [hz, map_zero]
          exact dvd_zero _
      rw [hC_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg, sq]
      obtain ⟨k, rfl⟩ := hpm
      rw [Int.mul_ediv_cancel_left k (Nat.cast_ne_zero.mpr hp.ne_zero),
        mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)]
    exact not_congr hdvd_iff
  rw [not_iff_not] at h_not
  rw [h_not, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ← pow_dvd_iff_le_emultiplicity]

/-- Congruence modulo $p^2$ for raising a lifted polynomial to the $p^r$-th power. -/
private theorem pow_prime_pow_sub_dvd_sq {p : ℕ} (hp : p.Prime) (g B : ℤ[X]) :
    ∀ r : ℕ, 1 ≤ r → C (p : ℤ) ^ 2 ∣ (g + C (p : ℤ) * B) ^ p ^ r - g ^ p ^ r
  | 0, h => by omega
  | 1, _ => by
    rw [pow_one, add_comm]
    refine hp.dvd_add_pow_sub_pow_of_dvd (C (p : ℤ) * B) g ?_ ?_
    · rw [mul_pow]
      have : (2 : ℕ) ≤ p := hp.two_le
      exact dvd_mul_of_dvd_left (pow_dvd_pow (C (p : ℤ)) this) _
    · have hpC : (p : ℤ[X]) = C (p : ℤ) := by simp
      rw [hpC, ← mul_assoc, ← sq]
      exact dvd_mul_right _ _
  | r + 2, _ => by
    have ih := pow_prime_pow_sub_dvd_sq hp g B (r + 1) (by omega)
    obtain ⟨W, hW⟩ := ih
    have hstep : (g + C (p : ℤ) * B) ^ p ^ (r + 1) = C (p : ℤ) ^ 2 * W + g ^ p ^ (r + 1) := by
      rw [← hW]
      ring
    rw [pow_succ (p : ℕ), pow_mul, pow_mul, hstep]
    refine hp.dvd_add_pow_sub_pow_of_dvd (C (p : ℤ) ^ 2 * W) (g ^ p ^ (r + 1)) ?_ ?_
    · rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ hp.ne_zero) _
    · rw [mul_left_comm]
      exact dvd_mul_right _ _

/-- When $p \mid n$ and $p \nmid m$, a prime $p$ divides $[\mathcal{O}_K : \mathbb{Z}[\alpha]]$ iff
$p^2 \mid m^p - m$. -/
private theorem dvd_index_iff_two_le_emultiplicity_of_dvd_nat_of_not_dvd {n : ℕ} {m : ℤ}
    {K : Type*} [Field K] [NumberField K] {α : 𝓞 K} (h : IsPureGenerator n m α)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hpm : ¬ (p : ℤ) ∣ m) :
    p ∣ h.toIntegralPrimitiveElement.index ↔ 2 ≤ emultiplicity (p : ℤ) (m ^ p - m) := by
  have : Fact p.Prime := ⟨hp⟩
  let θ := h.toIntegralPrimitiveElement
  obtain ⟨r, s, hs_ndvd, hn_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by have := h.pos; omega : n ≠ 0) p hp.ne_one
  have hr_pos : 1 ≤ r := by
    by_contra! hr0
    have : r = 0 := by omega
    subst r
    simp only [pow_zero, one_mul] at hn_eq
    exact hs_ndvd (hn_eq ▸ hpn)
  have hs_pos : 0 < s := by
    by_contra! hs0
    have : s = 0 := by omega
    subst s
    simp only [mul_zero] at hn_eq
    have := h.pos
    omega
  let g : ℤ[X] := X ^ s - C m
  let gbar : (ZMod p)[X] := g.map (Int.castRingHom (ZMod p))
  have hg_monic : g.Monic := monic_X_pow_sub_C m hs_pos.ne'
  have hgbar_monic : gbar.Monic := hg_monic.map _
  have hgbar_ne : gbar ≠ 0 := hgbar_monic.ne_zero
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hgbar_sep : gbar.Separable := by
    have hndvd_lc : ¬ (p : ℤ) ∣ g.leadingCoeff := by
      rw [hg_monic.leadingCoeff]
      exact fun hd => hpZ.not_isUnit (isUnit_of_dvd_one hd)
    rw [separable_map_zmod_iff_not_dvd_discr g p hndvd_lc, discr_X_pow_sub_C]
    intro hdvd
    rcases hpZ.dvd_or_dvd hdvd with h1 | hm
    · rcases hpZ.dvd_or_dvd h1 with hneg | hs
      · exact hpZ.not_isUnit (isUnit_of_dvd_unit hneg (isUnit_one.neg.pow _))
      · exact hs_ndvd (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hs))
    · exact hpm (dvd_neg.mp (hpZ.dvd_of_dvd_pow hm))
  have hgbar_sqf : Squarefree gbar := hgbar_sep.squarefree
  have hfin : Finite gbar.Factors := Polynomial.Factors.finite hgbar_ne
  classical
  let _ : Fintype gbar.Factors := Fintype.ofFinite _
  have hnonempty : Nonempty gbar.Factors := by
    refine Polynomial.Factors.nonempty ?_
    rw [isUnit_iff_degree_eq_zero]
    have hdeg : gbar.natDegree = s := by
      rw [hg_monic.natDegree_map, natDegree_X_pow_sub_C]
    intro h0
    have : gbar.natDegree = 0 := natDegree_eq_of_degree_eq_some h0
    omega
  have hprod_gbar : ∏ i : gbar.Factors, (i : (ZMod p)[X]) = gbar := by
    refine eq_of_monic_of_associated ?_ hgbar_monic (Polynomial.Factors.associated_prod hgbar_sqf)
    exact monic_prod_of_monic _ _ fun i _ => i.monic
  have hf_bar : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) =
      ∏ i : gbar.Factors, (i : (ZMod p)[X]) ^ p ^ r := by
    rw [Finset.prod_pow, hprod_gbar, h.coe_toIntegralPrimitiveElement, h.minpoly_int]
    simp only [gbar, g, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [sub_pow_char_pow, ← pow_mul, mul_comm s (p ^ r), ← hn_eq]
    congr 1
    rw [← C_pow, Int.coe_castRingHom, ZMod.pow_card_pow]
  have h_lift : ∀ i : gbar.Factors,
      ∃ Φ : ℤ[X], Φ.map (Int.castRingHom (ZMod p)) = (i : (ZMod p)[X]) :=
    fun i => Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective i.1
  choose Φ hΦ using h_lift
  obtain ⟨H, hH⟩ := exists_C_mul_eq_sub_of_map_zmod_eq (n := p)
    (G := minpoly ℤ θ.1) (G' := ∏ i : gbar.Factors, Φ i ^ p ^ r) (by
      rw [hf_bar, Polynomial.map_prod]
      simp only [Polynomial.map_pow, hΦ])
  have hcrit := dedekind_index_criterion θ (ι := gbar.Factors)
    (φ := fun i => (i : (ZMod p)[X])) (e := fun _ => p ^ r) (Φ := Φ) (H := H)
    (fun i => i.irreducible) (fun i => i.monic) Subtype.val_injective
    (fun _ => Nat.pow_pos hp.pos) hΦ hH
  have hpr_ne_one : p ^ r ≠ 1 := by
    have : 2 ≤ p ^ r := calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr_pos
    omega
  -- Compare `∏ Φ i` with `g` modulo `p` and raise to `p ^ r`.
  let Hprod : ℤ[X] := ∏ i : gbar.Factors, Φ i
  obtain ⟨B, hB⟩ := exists_C_mul_eq_sub_of_map_zmod_eq (n := p) (G := Hprod) (G' := g) (by
    rw [Polynomial.map_prod]
    simp only [hΦ, hprod_gbar]
    rfl)
  have hB_eq : Hprod = g + C (p : ℤ) * B := by
    linear_combination -hB
  have hpow_diff : C (p : ℤ) ^ 2 ∣ Hprod ^ p ^ r - g ^ p ^ r := by
    rw [hB_eq]
    exact pow_prime_pow_sub_dvd_sq hp g B r hr_pos
  obtain ⟨W, hW⟩ := hpow_diff
  -- Compute `minpoly ℤ θ.1 - g ^ p ^ r = C p * H_g`.
  have hg_pow_map : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) =
      (g ^ p ^ r).map (Int.castRingHom (ZMod p)) := by
    rw [Polynomial.map_pow]
    change (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) = gbar ^ p ^ r
    rw [hf_bar, Finset.prod_pow, hprod_gbar]
  obtain ⟨Hg, hHg⟩ := exists_C_mul_eq_sub_of_map_zmod_eq (n := p)
    (G := minpoly ℤ θ.1) (G' := g ^ p ^ r) hg_pow_map
  have hH_rel : H = Hg - C (p : ℤ) * W := by
    have hpZ0 : (C (p : ℤ) : ℤ[X]) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    apply mul_left_cancel₀ hpZ0
    have hprod_eq : ∏ i : gbar.Factors, Φ i ^ p ^ r = Hprod ^ p ^ r := by
      simp [Hprod, Finset.prod_pow]
    rw [hH, hprod_eq]
    calc
      minpoly ℤ θ.1 - Hprod ^ p ^ r
          = (minpoly ℤ θ.1 - g ^ p ^ r) - (Hprod ^ p ^ r - g ^ p ^ r) := by ring
      _ = C (p : ℤ) * Hg - C (p : ℤ) ^ 2 * W := by rw [hHg, hW]
      _ = C (p : ℤ) * (Hg - C (p : ℤ) * W) := by ring
  have hH_mod : H.map (Int.castRingHom (ZMod p)) = Hg.map (Int.castRingHom (ZMod p)) := by
    rw [hH_rel, Polynomial.map_sub, Polynomial.map_mul, map_C, map_natCast,
      ZMod.natCast_self]
    simp
  -- Decompose `minpoly ℤ θ.1 - g ^ p ^ r - C (m ^ p ^ r - m)` as a multiple of `g`.
  let R : ℤ[X] := minpoly ℤ θ.1 - g ^ p ^ r - C (m ^ p ^ r - m)
  have hg_dvd_R : g ∣ R := by
    have hmin_eq : minpoly ℤ θ.1 - C (m ^ p ^ r - m) = (X ^ s) ^ p ^ r - (C m) ^ p ^ r := by
      rw [h.coe_toIntegralPrimitiveElement, h.minpoly_int, hn_eq, mul_comm (p ^ r) s, pow_mul,
        ← C_pow]
      simp only [map_sub]
      ring
    have hR_eq : R = ((X ^ s) ^ p ^ r - (C m) ^ p ^ r) - g ^ p ^ r := by
      rw [← hmin_eq]
      ring
    rw [hR_eq]
    exact dvd_sub (sub_dvd_pow_sub_pow (X ^ s) (C m) (p ^ r))
      (dvd_pow_self g (Nat.pow_pos hp.pos).ne')
  obtain ⟨Q, hQ⟩ := hg_dvd_R
  have hpm_pow : (p : ℤ) ∣ m ^ p ^ r - m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, ZMod.pow_card_pow,
      sub_self]
  have hQ_mod : Q.map (Int.castRingHom (ZMod p)) = 0 := by
    have hm_mod : (Int.castRingHom (ZMod p)) (m ^ p ^ r - m) = 0 := by
      simp
    have hR_mod : R.map (Int.castRingHom (ZMod p)) = 0 := by
      simp only [R, Polynomial.map_sub, hg_pow_map, sub_self, map_C, hm_mod, map_zero]
    rw [hQ, Polynomial.map_mul] at hR_mod
    exact (mul_eq_zero.mp hR_mod).resolve_left hgbar_ne
  obtain ⟨Q₁, hQ₁⟩ := exists_C_mul_eq_sub_of_map_zmod_eq (n := p) (G := Q) (G' := 0) (by
    rw [hQ_mod, Polynomial.map_zero])
  rw [sub_zero] at hQ₁
  let c : ℤ := (m ^ p ^ r - m) / p
  have hc_mul : (p : ℤ) * c = m ^ p ^ r - m := Int.mul_ediv_cancel' hpm_pow
  have hHg_eq : Hg = g * Q₁ + C c := by
    have hpZ0 : (C (p : ℤ) : ℤ[X]) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    apply mul_left_cancel₀ hpZ0
    rw [hHg]
    have hR_def : minpoly ℤ θ.1 - g ^ p ^ r = R + C (m ^ p ^ r - m) := by
      simp only [R]
      ring
    rw [hR_def, hQ, ← hQ₁, ← hc_mul, C_mul]
    ring
  have hH_final : H.map (Int.castRingHom (ZMod p)) =
      gbar * Q₁.map (Int.castRingHom (ZMod p)) + C (c : ZMod p) := by
    rw [hH_mod, hHg_eq, Polynomial.map_add, Polynomial.map_mul, map_C]
    rfl
  have h_not : ¬ p ∣ θ.index ↔ ¬ (p : ℤ) ^ 2 ∣ m ^ p ^ r - m := by
    rw [hcrit]
    simp only [hpr_ne_one, false_or, hH_final]
    have hdvd_i : ∀ i : gbar.Factors,
        (i : (ZMod p)[X]) ∣ gbar * Q₁.map (Int.castRingHom (ZMod p)) + C (c : ZMod p) ↔
          (c : ZMod p) = 0 := by
      intro i
      rw [dvd_add_right (dvd_mul_of_dvd_left i.dvd _)]
      constructor
      · intro hiC
        by_contra hcz
        have hdeg_le : (i : (ZMod p)[X]).natDegree ≤ (C (c : ZMod p)).natDegree :=
          natDegree_le_of_dvd hiC (C_ne_zero.mpr hcz)
        have hdeg_pos : 0 < (i : (ZMod p)[X]).natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible i.irreducible)
        simp only [natDegree_C] at hdeg_le
        omega
      · intro hcz
        rw [hcz, map_zero]
        exact dvd_zero _
    have hall_iff : (∀ i : gbar.Factors,
          ¬ (i : (ZMod p)[X]) ∣ gbar * Q₁.map (Int.castRingHom (ZMod p)) + C (c : ZMod p)) ↔
        (c : ZMod p) ≠ 0 := by
      simp only [hdvd_i]
      exact ⟨fun hall => hall hnonempty.some, fun hc0 _ => hc0⟩
    rw [hall_iff, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine not_congr ?_
    obtain ⟨k, hk⟩ := hpm_pow
    have hck : c = k := by
      rw [hk] at hc_mul
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hc_mul
    rw [hk, ← hck, sq, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [not_iff_not] at h_not
  rw [h_not, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, pow_dvd_iff_le_emultiplicity,
    emultiplicity_pow_prime_pow_sub_of_not_dvd hp hr_pos hpm]

/-- Exact characterization of the prime divisors of $[\mathcal{O}_K : \mathbb{Z}[\alpha]]$: a prime
$p$ divides $[\mathcal{O}_K : \mathbb{Z}[\alpha]]$ iff either $p^2 \mid m$ or both $p \mid n$ and
$p^2 \mid m^p - m$. -/
theorem prime_dvd_index_iff_prime_support {n : ℕ} {m : ℤ} {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : IsPureGenerator n m α) (p : ℕ) :
    p.Prime ∧ p ∣ h.toIntegralPrimitiveElement.index ↔
      (p.Prime ∧ 2 ≤ emultiplicity (p : ℤ) m) ∨
        (p.Prime ∧ p ∣ n ∧ 2 ≤ emultiplicity (p : ℤ) (m ^ p - m)) := by
  constructor
  · rintro ⟨hp, hpidx⟩
    have hpmn : (p : ℤ) ∣ m * n := prime_dvd_mul_of_dvd_index_pure h hp hpidx
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases hpm : (p : ℤ) ∣ m
    · left
      exact ⟨hp, (dvd_index_iff_two_le_emultiplicity_of_dvd h hp hpm).mp hpidx⟩
    · have hpn : p ∣ n := Int.natCast_dvd_natCast.mp ((hpZ.dvd_or_dvd hpmn).resolve_left hpm)
      right
      exact ⟨hp, hpn,
        (dvd_index_iff_two_le_emultiplicity_of_dvd_nat_of_not_dvd h hp hpn hpm).mp hpidx⟩
  · rintro (⟨hp, hm2⟩ | ⟨hp, hpn, hmp2⟩)
    · have hpm : (p : ℤ) ∣ m :=
        dvd_of_emultiplicity_pos (lt_of_lt_of_le (by norm_num) hm2)
      exact ⟨hp, (dvd_index_iff_two_le_emultiplicity_of_dvd h hp hpm).mpr hm2⟩
    · by_cases hpm : (p : ℤ) ∣ m
      · rw [emultiplicity_pow_prime_sub_of_dvd hp hpm] at hmp2
        exact ⟨hp, (dvd_index_iff_two_le_emultiplicity_of_dvd h hp hpm).mpr hmp2⟩
      · exact ⟨hp,
          (dvd_index_iff_two_le_emultiplicity_of_dvd_nat_of_not_dvd h hp hpn hpm).mpr hmp2⟩

/-- Set equality describing the prime support of $[\mathcal{O}_K : \mathbb{Z}[\alpha]]$. -/
theorem prime_support_index_eq {n : ℕ} {m : ℤ} {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : IsPureGenerator n m α) :
    {p : ℕ | p.Prime ∧ p ∣ h.toIntegralPrimitiveElement.index} =
      {p : ℕ | p.Prime ∧ 2 ≤ emultiplicity (p : ℤ) m} ∪
        {p : ℕ | p.Prime ∧ p ∣ n ∧ 2 ≤ emultiplicity (p : ℤ) (m ^ p - m)} := by
  ext p
  exact prime_dvd_index_iff_prime_support h p

/-- **Criterion for $\alpha$-monogeneity of pure number fields.** For a pure generator $\alpha$ of
degree $n \ge 2$ with $\alpha^n = m$, $\mathbb{Z}[\alpha] = \mathcal{O}_K$ iff $m$ is square-free
and $v_p(m^p - m) = 1$ for every prime $p \mid n$. -/
theorem isAlphaMonogenic_iff_squarefree_and_emultiplicity_eq_one
    {n : ℕ} {m : ℤ} {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator n m α) :
    IsAlphaMonogenic α ↔
      Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ n → emultiplicity (p : ℤ) (m ^ p - m) = 1 := by
  have hm0 : m ≠ 0 := h.ne_zero
  have hsqf_iff : Squarefree m ↔ ∀ p : ℕ, p.Prime → ¬ 2 ≤ emultiplicity (p : ℤ) m := by
    constructor
    · intro hsq p hp h2
      have hp2 : (p : ℤ) ^ 2 ∣ m := by
        rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl] at h2
        exact pow_dvd_iff_le_emultiplicity.mpr h2
      rw [sq] at hp2
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsq (p : ℤ) hp2)
    · intro hall
      apply Int.squarefree_natAbs.mp
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hp_nat : p.Prime := hp
      apply hall p hp_nat
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ← pow_dvd_iff_le_emultiplicity, sq]
      exact Int.natCast_dvd.mpr hdvd
  rw [isAlphaMonogenic_iff_toIntegralPrimitiveElement_index_eq_one h]
  constructor
  · intro h1
    have hno : ∀ p : ℕ, ¬ (p.Prime ∧ p ∣ h.toIntegralPrimitiveElement.index) := by
      intro p ⟨hp, hdvd⟩
      rw [h1, Nat.dvd_one] at hdvd
      exact hp.ne_one hdvd
    simp only [prime_dvd_index_iff_prime_support h, not_or, not_and] at hno
    refine ⟨hsqf_iff.mpr (fun p hp => (hno p).1 hp), fun p hp hpn => ?_⟩
    have hnot2 : ¬ 2 ≤ emultiplicity (p : ℤ) (m ^ p - m) := (hno p).2 hp hpn
    have h1le : 1 ≤ emultiplicity (p : ℤ) (m ^ p - m) := by
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← pow_dvd_iff_le_emultiplicity, pow_one]
      exact Int.prime_dvd_pow_self_sub hp m
    have hlt : emultiplicity (p : ℤ) (m ^ p - m) < 2 := lt_of_not_ge hnot2
    exact le_antisymm (Order.le_of_lt_add_one hlt) h1le
  · rintro ⟨hsqf, hval⟩
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hsup := (prime_dvd_index_iff_prime_support h p).mp ⟨hp, hdvd⟩
    rcases hsup with ⟨_, hm2⟩ | ⟨_, hpn, hmp2⟩
    · exact hsqf_iff.mp hsqf p hp hm2
    · have h1 := hval p hp hpn
      rw [h1] at hmp2
      exact absurd hmp2 (by norm_num)

/-- Congruence reformulation of $v_p(m^p - m) = 1$ as $m^p \not\equiv m \pmod{p^2}$. -/
theorem emultiplicity_pow_prime_sub_eq_one_iff_zmod {p : ℕ} (hp : p.Prime) (m : ℤ) :
    emultiplicity (p : ℤ) (m ^ p - m) = 1 ↔ (m : ZMod (p ^ 2)) ^ p ≠ (m : ZMod (p ^ 2)) := by
  have h1le : 1 ≤ emultiplicity (p : ℤ) (m ^ p - m) := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← pow_dvd_iff_le_emultiplicity, pow_one]
    exact Int.prime_dvd_pow_self_sub hp m
  have heq1_iff : emultiplicity (p : ℤ) (m ^ p - m) = 1 ↔
      ¬ 2 ≤ emultiplicity (p : ℤ) (m ^ p - m) := by
    constructor
    · intro h1 h2
      rw [h1] at h2
      exact absurd h2 (by norm_num)
    · intro hnot2
      exact le_antisymm (Order.le_of_lt_add_one (lt_of_not_ge hnot2)) h1le
  rw [heq1_iff, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ← pow_dvd_iff_le_emultiplicity,
    ← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
    ne_eq, sub_eq_zero]

/-- Modular reformulation of the $\alpha$-monogeneity criterion:
$\mathbb{Z}[\alpha] = \mathcal{O}_K$ iff $m$ is square-free and
$m^p \not\equiv m \pmod{p^2}$ for every prime $p \mid n$. -/
theorem isAlphaMonogenic_iff_squarefree_and_zmod {n : ℕ} {m : ℤ} {K : Type*}
    [Field K] [NumberField K] {α : 𝓞 K} (h : IsPureGenerator n m α) :
    IsAlphaMonogenic α ↔
      Squarefree m ∧
        ∀ p : ℕ, p.Prime → p ∣ n → (m : ZMod (p ^ 2)) ^ p ≠ (m : ZMod (p ^ 2)) := by
  rw [isAlphaMonogenic_iff_squarefree_and_emultiplicity_eq_one h]
  refine and_congr_right fun _ => forall₂_congr fun p hp => imp_congr_right fun _ => ?_
  exact emultiplicity_pow_prime_sub_eq_one_iff_zmod hp m

/-! ### Small-degree corollaries ($n \in \{2, 3, 4, 5, 6\}$) -/

private theorem zmod_four_pow_two_ne_self_iff (x : ZMod 4) (hx : x ≠ 0) :
    x ^ 2 ≠ x ↔ x ≠ 1 := by
  revert x hx
  decide

private theorem zmod_nine_pow_three_ne_self_iff (x : ZMod 9) (hx : x ≠ 0) :
    x ^ 3 ≠ x ↔ x ≠ 1 ∧ x ≠ -1 := by
  revert x hx
  decide

private theorem zmod_twentyFive_pow_five_ne_self_iff (x : ZMod 25) (hx : x ≠ 0) :
    x ^ 5 ≠ x ↔ x ≠ 1 ∧ x ≠ 7 ∧ x ≠ 18 ∧ x ≠ 24 := by
  revert x hx
  decide

private theorem zmod_pow_sq_ne_zero_of_squarefree {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hsqf : Squarefree m) : (m : ZMod (p ^ 2)) ≠ 0 := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow, sq]
  intro hdvd
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsqf (p : ℤ) hdvd)

/-- Degree-$2$ specialization: for $K = \mathbb{Q}(\sqrt{m})$ with $m$ not a square,
$\mathbb{Z}[\sqrt{m}] = \mathcal{O}_K$ iff $m$ is square-free and $m \not\equiv 1 \pmod{4}$. -/
theorem isAlphaMonogenic_two_iff {m : ℤ} {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator 2 m α) :
    IsAlphaMonogenic α ↔ Squarefree m ∧ (m : ZMod 4) ≠ 1 := by
  rw [isAlphaMonogenic_iff_squarefree_and_zmod h]
  refine ⟨fun ⟨hsqf, hall⟩ => ⟨hsqf, ?_⟩, fun ⟨hsqf, hm4⟩ => ⟨hsqf, fun p hp hpdvd => ?_⟩⟩
  · have h2 := hall 2 Nat.prime_two dvd_rfl
    have hnz : (m : ZMod 4) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_two hsqf
    exact (zmod_four_pow_two_ne_self_iff (m : ZMod 4) hnz).mp (by simpa using h2)
  · have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hpdvd |>.resolve_left hp.ne_one
    subst hp2
    have hnz : (m : ZMod 4) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_two hsqf
    simpa using (zmod_four_pow_two_ne_self_iff (m : ZMod 4) hnz).mpr hm4

/-- Degree-$3$ specialization: for $K = \mathbb{Q}(\sqrt[3]{m})$ with $X^3 - m$ irreducible,
$\mathbb{Z}[\sqrt[3]{m}] = \mathcal{O}_K$ iff $m$ is square-free and
$m \not\equiv \pm 1 \pmod{9}$. -/
theorem isAlphaMonogenic_three_iff {m : ℤ} {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator 3 m α) :
    IsAlphaMonogenic α ↔ Squarefree m ∧ (m : ZMod 9) ≠ 1 ∧ (m : ZMod 9) ≠ -1 := by
  rw [isAlphaMonogenic_iff_squarefree_and_zmod h]
  refine ⟨fun ⟨hsqf, hall⟩ => ⟨hsqf, ?_⟩, fun ⟨hsqf, hm9⟩ => ⟨hsqf, fun p hp hpdvd => ?_⟩⟩
  · have h3 := hall 3 Nat.prime_three dvd_rfl
    have hnz : (m : ZMod 9) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_three hsqf
    exact (zmod_nine_pow_three_ne_self_iff (m : ZMod 9) hnz).mp (by simpa using h3)
  · have hp3 : p = 3 := (Nat.dvd_prime Nat.prime_three).mp hpdvd |>.resolve_left hp.ne_one
    subst hp3
    have hnz : (m : ZMod 9) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_three hsqf
    simpa using (zmod_nine_pow_three_ne_self_iff (m : ZMod 9) hnz).mpr hm9

/-- Degree-$4$ specialization: for $K = \mathbb{Q}(\sqrt[4]{m})$ with $X^4 - m$ irreducible,
$\mathbb{Z}[\sqrt[4]{m}] = \mathcal{O}_K$ iff $m$ is square-free and $m \not\equiv 1 \pmod{4}$. -/
theorem isAlphaMonogenic_four_iff {m : ℤ} {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator 4 m α) :
    IsAlphaMonogenic α ↔ Squarefree m ∧ (m : ZMod 4) ≠ 1 := by
  rw [isAlphaMonogenic_iff_squarefree_and_zmod h]
  refine ⟨fun ⟨hsqf, hall⟩ => ⟨hsqf, ?_⟩, fun ⟨hsqf, hm4⟩ => ⟨hsqf, fun p hp hpdvd => ?_⟩⟩
  · have h2 := hall 2 Nat.prime_two (by decide)
    have hnz : (m : ZMod 4) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_two hsqf
    exact (zmod_four_pow_two_ne_self_iff (m : ZMod 4) hnz).mp (by simpa using h2)
  · have hp2 : p = 2 := by
      have hd : p ∣ 2 ^ 2 := by simpa using hpdvd
      exact (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd) |>.resolve_left hp.ne_one
    subst hp2
    have hnz : (m : ZMod 4) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_two hsqf
    simpa using (zmod_four_pow_two_ne_self_iff (m : ZMod 4) hnz).mpr hm4

/-- Degree-$5$ specialization: for $K = \mathbb{Q}(\sqrt[5]{m})$ with $X^5 - m$ irreducible,
$\mathbb{Z}[\sqrt[5]{m}] = \mathcal{O}_K$ iff $m$ is square-free and
$m \not\equiv 1, 7, 18, 24 \pmod{25}$. -/
theorem isAlphaMonogenic_five_iff {m : ℤ} {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator 5 m α) :
    IsAlphaMonogenic α ↔
      Squarefree m ∧ (m : ZMod 25) ≠ 1 ∧ (m : ZMod 25) ≠ 7 ∧
        (m : ZMod 25) ≠ 18 ∧ (m : ZMod 25) ≠ 24 := by
  have hp5 : Nat.Prime 5 := by norm_num
  rw [isAlphaMonogenic_iff_squarefree_and_zmod h]
  refine ⟨fun ⟨hsqf, hall⟩ => ⟨hsqf, ?_⟩, fun ⟨hsqf, hm25⟩ => ⟨hsqf, fun p hp hpdvd => ?_⟩⟩
  · have h5 := hall 5 hp5 dvd_rfl
    have hnz : (m : ZMod 25) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree hp5 hsqf
    exact (zmod_twentyFive_pow_five_ne_self_iff (m : ZMod 25) hnz).mp (by simpa using h5)
  · have hp_eq : p = 5 := (Nat.dvd_prime hp5).mp hpdvd |>.resolve_left hp.ne_one
    subst hp_eq
    have hnz : (m : ZMod 25) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree hp5 hsqf
    simpa using (zmod_twentyFive_pow_five_ne_self_iff (m : ZMod 25) hnz).mpr hm25

/-- Degree-$6$ specialization: for $K = \mathbb{Q}(\sqrt[6]{m})$ with $X^6 - m$ irreducible,
$\mathbb{Z}[\sqrt[6]{m}] = \mathcal{O}_K$ iff $m$ is square-free, $m \not\equiv 1 \pmod{4}$, and
$m \not\equiv \pm 1 \pmod{9}$. -/
theorem isAlphaMonogenic_six_iff {m : ℤ} {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator 6 m α) :
    IsAlphaMonogenic α ↔
      Squarefree m ∧ (m : ZMod 4) ≠ 1 ∧ (m : ZMod 9) ≠ 1 ∧ (m : ZMod 9) ≠ -1 := by
  rw [isAlphaMonogenic_iff_squarefree_and_zmod h]
  refine ⟨fun ⟨hsqf, hall⟩ => ⟨hsqf, ?_, ?_⟩, fun ⟨hsqf, hm4, hm9⟩ => ⟨hsqf, fun p hp hd => ?_⟩⟩
  · have h2 := hall 2 Nat.prime_two (by decide)
    have hnz : (m : ZMod 4) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_two hsqf
    exact (zmod_four_pow_two_ne_self_iff (m : ZMod 4) hnz).mp (by simpa using h2)
  · have h3 := hall 3 Nat.prime_three (by decide)
    have hnz : (m : ZMod 9) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_three hsqf
    exact (zmod_nine_pow_three_ne_self_iff (m : ZMod 9) hnz).mp (by simpa using h3)
  · have hp_cases : p = 2 ∨ p = 3 := by
      have hd' : p ∣ 2 * 3 := by simpa using hd
      rcases hp.dvd_mul.mp hd' with h2 | h3
      · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
      · exact Or.inr ((Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp.ne_one)
    rcases hp_cases with rfl | rfl
    · have hnz : (m : ZMod 4) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_two hsqf
      simpa using (zmod_four_pow_two_ne_self_iff (m : ZMod 4) hnz).mpr hm4
    · have hnz : (m : ZMod 9) ≠ 0 := zmod_pow_sq_ne_zero_of_squarefree Nat.prime_three hsqf
      simpa using (zmod_nine_pow_three_ne_self_iff (m : ZMod 9) hnz).mpr hm9

/-! ### Concrete non-vacuity and separation witnesses -/

private theorem irreducible_X_pow_sub_C_of_prime_dvd {n : ℕ} (hn : 0 < n) {m : ℤ} {p : ℕ}
    (hp : p.Prime) (hdvd : (p : ℤ) ∣ m) (hndvd : ¬ (p : ℤ) ^ 2 ∣ m) :
    Irreducible (X ^ n - C (m : ℚ)) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP : P.IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hmem : m ∈ P := Ideal.mem_span_singleton.mpr hdvd
  have hnotmem : m ∉ P ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hndvd
  have heis : (X ^ n - C m : ℤ[X]).IsEisensteinAt P :=
    TauCeti.isEisensteinAt_X_pow_sub_C hmem hnotmem hn
  have hmon : (X ^ n - C m : ℤ[X]).Monic := monic_X_pow_sub_C m hn.ne'
  have hirrZ : Irreducible (X ^ n - C m : ℤ[X]) :=
    heis.irreducible hP hmon.isPrimitive (by rw [natDegree_X_pow_sub_C]; exact hn)
  simpa using (hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirrZ

private theorem exists_adjoinRoot_witness_aux (n : ℕ) (hn : 2 ≤ n) (m : ℤ)
    [hf : Fact (Irreducible (X ^ n - C (m : ℚ)))]
    (P : ∀ {K : Type} [Field K] [NumberField K], 𝓞 K → Prop)
    (hP : ∀ {K : Type} [Field K] [NumberField K] {α : 𝓞 K},
      IsPureGenerator n m α → P α) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator n m α ∧ P α := by
  let f : ℚ[X] := X ^ n - C (m : ℚ)
  let K := AdjoinRoot f
  have hchar : CharZero K := charZero_of_injective_ringHom (AdjoinRoot.coe_injective' (f := f))
  have hsub : (DivisionRing.toRatAlgebra : Algebra ℚ K) = AdjoinRoot.instAlgebra f :=
    Subsingleton.elim _ _
  have hfd : FiniteDimensional ℚ K := by
    have hfd_adj :
        @FiniteDimensional ℚ K _ _ (@Algebra.toModule _ _ _ _ (AdjoinRoot.instAlgebra f)) :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
    change @FiniteDimensional ℚ K _ _ (@Algebra.toModule _ _ _ _ DivisionRing.toRatAlgebra)
    rw [hsub]
    exact hfd_adj
  have hnf : NumberField K := ⟨⟩
  let x : K := AdjoinRoot.root f
  have hx : x ^ n = (m : K) := by
    change AdjoinRoot.root (X ^ n - C (m : ℚ)) ^ n = (m : K)
    rw [AdjoinRoot.root_X_pow_sub_C_pow]
    exact map_intCast (AdjoinRoot.of f) m
  have hint : IsIntegral ℤ x := by
    refine IsIntegral.of_pow (by omega : 0 < n) ?_
    rw [hx, ← eq_intCast (algebraMap ℤ K) m]
    exact isIntegral_algebraMap
  let α : 𝓞 K := ⟨x, hint⟩
  have hadj : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤ := by
    change @Algebra.adjoin ℚ K _ _ DivisionRing.toRatAlgebra {x} = ⊤
    rw [hsub]
    exact AdjoinRoot.adjoinRoot_eq_top (f := f)
  have hpure : IsPureGenerator n m α := ⟨hn, hf.out, hx, hadj⟩
  exact ⟨K, inferInstance, hnf, α, hpure, hP hpure⟩

private theorem exists_adjoinRoot_witness (n : ℕ) (hn : 2 ≤ n) (m : ℤ)
    (hirr : Irreducible (X ^ n - C (m : ℚ)))
    (P : ∀ {K : Type} [Field K] [NumberField K], 𝓞 K → Prop)
    (hP : ∀ {K : Type} [Field K] [NumberField K] {α : 𝓞 K},
      IsPureGenerator n m α → P α) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator n m α ∧ P α :=
  @exists_adjoinRoot_witness_aux n hn m ⟨hirr⟩ P hP

private theorem squarefree_of_natAbs_le_ten {m : ℤ} (hm : 0 < m.natAbs) (hm10 : m.natAbs ≤ 10)
    (h4 : ¬ 4 ∣ m.natAbs) (h9 : ¬ 9 ∣ m.natAbs) : Squarefree m := by
  apply (Int.squarefree_natAbs (n := m)).mp
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have h2 := hp.two_le
  have hle : p * p ≤ m.natAbs := Nat.le_of_dvd hm hdvd
  by_cases hp2 : p = 2
  · subst hp2
    exact h4 hdvd
  · by_cases hp3 : p = 3
    · subst hp3
      exact h9 hdvd
    · have hp4 : 4 ≤ p := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact False.elim (hp2 rfl)
        · omega
      have : 16 ≤ p * p := Nat.mul_le_mul hp4 hp4
      omega

private theorem squarefree_neg_two : Squarefree (-2 : ℤ) :=
  squarefree_of_natAbs_le_ten (by decide) (by decide) (by decide) (by decide)

private theorem squarefree_three : Squarefree (3 : ℤ) :=
  squarefree_of_natAbs_le_ten (by decide) (by decide) (by decide) (by decide)

private theorem squarefree_six : Squarefree (6 : ℤ) :=
  squarefree_of_natAbs_le_ten (by decide) (by decide) (by decide) (by decide)

private theorem squarefree_five : Squarefree (5 : ℤ) :=
  squarefree_of_natAbs_le_ten (by decide) (by decide) (by decide) (by decide)

private theorem squarefree_ten : Squarefree (10 : ℤ) :=
  squarefree_of_natAbs_le_ten (by decide) (by decide) (by decide) (by decide)

/-- Witness for $\mathbb{Q}(\sqrt{-2})$: $\sqrt{-2}$ is a pure generator of degree $2$ and
$\mathbb{Z}[\sqrt{-2}] = \mathcal{O}_{\mathbb{Q}(\sqrt{-2})}$. -/
theorem sqrtNegTwo_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator 2 (-2) α ∧ IsAlphaMonogenic α := by
  have hirr : Irreducible (X ^ 2 - C ((-2 : ℤ) : ℚ)) :=
    irreducible_X_pow_sub_C_of_prime_dvd (by decide) Nat.prime_two (by norm_num) (by norm_num)
  refine exists_adjoinRoot_witness 2 (by decide) (-2) hirr (fun α => IsAlphaMonogenic α) ?_
  intro K _ _ α hpure
  rw [isAlphaMonogenic_two_iff hpure]
  exact ⟨squarefree_neg_two, by decide⟩

/-- Witness for $\mathbb{Q}(\sqrt[3]{3})$: $\sqrt[3]{3}$ is a pure generator of degree $3$ and
$\mathbb{Z}[\sqrt[3]{3}] = \mathcal{O}_{\mathbb{Q}(\sqrt[3]{3})}$. -/
theorem cbrtThree_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator 3 3 α ∧ IsAlphaMonogenic α := by
  have hirr : Irreducible (X ^ 3 - C ((3 : ℤ) : ℚ)) :=
    irreducible_X_pow_sub_C_of_prime_dvd (by decide) Nat.prime_three (by norm_num) (by norm_num)
  refine exists_adjoinRoot_witness 3 (by decide) 3 hirr (fun α => IsAlphaMonogenic α) ?_
  intro K _ _ α hpure
  rw [isAlphaMonogenic_three_iff hpure]
  exact ⟨squarefree_three, by decide, by decide⟩

/-- Witness for $\mathbb{Q}(\sqrt[5]{6})$: $\sqrt[5]{6}$ is a pure generator of degree $5$ and
$\mathbb{Z}[\sqrt[5]{6}] = \mathcal{O}_{\mathbb{Q}(\sqrt[5]{6})}$. -/
theorem fifthRootSix_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator 5 6 α ∧ IsAlphaMonogenic α := by
  have hirr : Irreducible (X ^ 5 - C ((6 : ℤ) : ℚ)) :=
    irreducible_X_pow_sub_C_of_prime_dvd (by decide) Nat.prime_two (by norm_num) (by norm_num)
  refine exists_adjoinRoot_witness 5 (by decide) 6 hirr (fun α => IsAlphaMonogenic α) ?_
  intro K _ _ α hpure
  rw [isAlphaMonogenic_five_iff hpure]
  exact ⟨squarefree_six, by decide, by decide, by decide, by decide⟩

/-- Negative witness $\mathbb{Q}(\sqrt{5})$: $5$ is square-free yet $5 \equiv 1 \pmod{4}$, so
$\mathbb{Z}[\sqrt{5}] \ne \mathcal{O}_{\mathbb{Q}(\sqrt{5})}$. -/
theorem sqrtFive_not_alphaMonogenic_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator 2 5 α ∧ ¬ IsAlphaMonogenic α := by
  have hirr : Irreducible (X ^ 2 - C ((5 : ℤ) : ℚ)) :=
    irreducible_X_pow_sub_C_of_prime_dvd (by decide) (by norm_num : Nat.Prime 5)
      (by norm_num) (by norm_num)
  refine exists_adjoinRoot_witness 2 (by decide) 5 hirr (fun α => ¬ IsAlphaMonogenic α) ?_
  intro K _ _ α hpure
  rw [isAlphaMonogenic_two_iff hpure]
  exact fun ⟨_, hne⟩ => hne (by decide)

/-- Negative witness $\mathbb{Q}(\sqrt[3]{10})$: $10$ is square-free yet $10 \equiv 1 \pmod{9}$,
so $\mathbb{Z}[\sqrt[3]{10}] \ne \mathcal{O}_{\mathbb{Q}(\sqrt[3]{10})}$. -/
theorem cbrtTen_not_alphaMonogenic_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator 3 10 α ∧ ¬ IsAlphaMonogenic α := by
  have hirr : Irreducible (X ^ 3 - C ((10 : ℤ) : ℚ)) :=
    irreducible_X_pow_sub_C_of_prime_dvd (by decide) Nat.prime_two (by norm_num) (by norm_num)
  refine exists_adjoinRoot_witness 3 (by decide) 10 hirr (fun α => ¬ IsAlphaMonogenic α) ?_
  intro K _ _ α hpure
  rw [isAlphaMonogenic_three_iff hpure]
  exact fun ⟨_, hne, _⟩ => hne (by decide)

/-- Negative witness $\mathbb{Q}(\sqrt[3]{12})$: $12$ is not square-free ($2^2 \mid 12$), so
$\mathbb{Z}[\sqrt[3]{12}] \ne \mathcal{O}_{\mathbb{Q}(\sqrt[3]{12})}$. -/
theorem cbrtTwelve_not_alphaMonogenic_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator 3 12 α ∧ ¬ IsAlphaMonogenic α := by
  have hirr : Irreducible (X ^ 3 - C ((12 : ℤ) : ℚ)) :=
    irreducible_X_pow_sub_C_of_prime_dvd (by decide) Nat.prime_three (by norm_num) (by norm_num)
  refine exists_adjoinRoot_witness 3 (by decide) 12 hirr (fun α => ¬ IsAlphaMonogenic α) ?_
  intro K _ _ α hpure
  rw [isAlphaMonogenic_three_iff hpure]
  intro ⟨hsqf, _⟩
  exact (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit (hsqf 2 (by norm_num))

end Papers.arxiv_2510_20232

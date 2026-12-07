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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2510_20232.Criterion
public import Papers.arxiv_2510_20232.Density

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Discriminant-Ordered Counts of $\alpha$-Monogenic Pure Number Fields

Formalizes Theorems `\label{thm:intro-disc}` and `\label{thm:fields-by-disc}` from Sections 1
and 3 of the paper, unconditionally under standard Lean axioms.

Let $N_n(Y)$ denote the number of isomorphism classes of number fields $K = \mathbb{Q}(\alpha)$
such that $\alpha^n = m$ for some $m \in \mathbb{Z} \setminus \{0\}$, $X^n - m$ is irreducible over
$\mathbb{Q}$, $\mathbb{Z}[\alpha] = \mathcal{O}_K$, and $|\mathrm{disc}(K)| \le Y$. Putting
$X = (Y / n^n)^{1/(n-1)}$, we prove as $Y \to \infty$:
$$N_n(Y) = \begin{cases}
\delta_n X + O_n(X^{1/2}), & n \text{ odd}, \\
2\delta_n X + O_n(X^{1/2}), & n \text{ even}.
\end{cases}$$

## Main declarations

* `Papers.«arxiv-2510.20232».AlgebraicNumberField`,
  `Papers.«arxiv-2510.20232».NumberFieldIsoClass`,
  `Papers.«arxiv-2510.20232».exists_algebraicNumberField_ringEquiv`: bundled `Type`-level number
  fields, their quotient modulo field isomorphism (`RingEquiv`), and universe-polymorphic
  realizability of every `NumberField` in `AlgebraicNumberField`.
* `Papers.«arxiv-2510.20232».NumberFieldIsoClass.discr`,
  `Papers.«arxiv-2510.20232».NumberFieldIsoClass.IsPureAlphaMonogenic`: isomorphism-invariant
  field discriminant and $\alpha$-monogenic pure-field predicate on `NumberFieldIsoClass`.
* `Papers.«arxiv-2510.20232».pureAlphaMonogenicFieldCount`,
  `Papers.«arxiv-2510.20232».fieldCountScale`: the discriminant-ordered counting function
  $N_n(Y)$ and rescaled height $X = (Y / n^n)^{1/(n-1)}$.
* `Papers.«arxiv-2510.20232».pureAlphaMonogenicFieldCount_eq_twoSidedCount`,
  `Papers.«arxiv-2510.20232».pureAlphaMonogenicFieldCount_eq_oneSidedCount`: exact reduction of
  $N_n(Y)$ to parameter counts via discriminant-index equality and sign symmetry.
* `Papers.«arxiv-2510.20232».pureAlphaMonogenicFieldCount_odd_sub_isBigO`,
  `Papers.«arxiv-2510.20232».pureAlphaMonogenicFieldCount_even_sub_isBigO`,
  `Papers.«arxiv-2510.20232».pureAlphaMonogenicFieldCount_sub_isBigO`: asymptotic formulas
  for discriminant-ordered counts of $\alpha$-monogenic pure number fields.

## Source correspondence

From `revised_IJNT_2.tex`, Sections `\label{sec:intro}` and
`\label{sec:density}`:
* `\label{thm:intro-disc}`, `\label{thm:fields-by-disc}`: `pureAlphaMonogenicFieldCount`,
  `fieldCountScale`, `pureAlphaMonogenicFieldCount_odd_sub_isBigO`,
  `pureAlphaMonogenicFieldCount_even_sub_isBigO`, `pureAlphaMonogenicFieldCount_sub_isBigO`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20232

open Asymptotics Filter Polynomial NumberField
open scoped NumberField Topology

/-! ### Section 1: Number Field Isomorphism Classes and Invariance -/

section NumberFieldIsoClasses

/-- A number field packaged in `Type` with its `Field` and `NumberField` instances. -/
structure AlgebraicNumberField : Type 1 where
  /-- The underlying field type. -/
  Carrier : Type
  /-- Field instance on `Carrier`. -/
  [field : Field Carrier]
  /-- NumberField instance on `Carrier`. -/
  [numberField : NumberField Carrier]

attribute [local instance] AlgebraicNumberField.field AlgebraicNumberField.numberField

/-- Isomorphism (`RingEquiv`) relation on `AlgebraicNumberField`. -/
def algebraicNumberFieldSetoid : Setoid AlgebraicNumberField where
  r K L := Nonempty (K.Carrier ≃+* L.Carrier)
  iseqv :=
    ⟨fun K ↦ ⟨RingEquiv.refl K.Carrier⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Quotient of `Type`-level number fields modulo field isomorphism (`RingEquiv`). -/
def NumberFieldIsoClass : Type 1 := Quotient algebraicNumberFieldSetoid

/-- Canonical projection from a number field `K : Type` to its isomorphism class. -/
def numberFieldClassOf (K : Type) [Field K] [NumberField K] : NumberFieldIsoClass :=
  ⟦⟨K⟩⟧

/-- Every universe-polymorphic number field `K : Type*` is ring-isomorphic to a `Type`-level
`AlgebraicNumberField` representative, so `NumberFieldIsoClass` realizes all isomorphism classes
of number fields across arbitrary universes. -/
theorem exists_algebraicNumberField_ringEquiv (K : Type*) [Field K] [NumberField K] :
    ∃ K₀ : AlgebraicNumberField, Nonempty (K ≃+* K₀.Carrier) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  let f : ℚ[X] := minpoly ℚ α
  let _ : Fact (Irreducible f) := ⟨minpoly.irreducible hint⟩
  let L := AdjoinRoot f
  have _ : CharZero L := charZero_of_injective_ringHom (AdjoinRoot.coe_injective' (f := f))
  have hsub : (DivisionRing.toRatAlgebra : Algebra ℚ L) = AdjoinRoot.instAlgebra f :=
    Subsingleton.elim _ _
  have _ : FiniteDimensional ℚ L := by
    rw [hsub]
    exact Module.Finite.of_basis (AdjoinRoot.powerBasis (minpoly.ne_zero hint)).basis
  let pbK : PowerBasis ℚ K :=
    (IntermediateField.adjoin.powerBasis hint).map
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have hgen : pbK.gen = α := by
    simp [pbK, IntermediateField.adjoin.powerBasis_gen]
  let e : AdjoinRoot f ≃ₐ[ℚ] K :=
    AdjoinRoot.equiv' f pbK (by rw [hgen, Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root f)
      (by rw [hgen]; exact minpoly.aeval ℚ α)
  exact ⟨⟨L⟩, ⟨e.symm.toRingEquiv⟩⟩

/-- A number field `K` belongs to the $\alpha$-monogenic pure degree-$n$ family when it admits
an algebraic integer $\alpha \in \mathcal{O}_K$ with $\alpha^n = m \ne 0$, $X^n - m$ irreducible
over $\mathbb{Q}$, $K = \mathbb{Q}(\alpha)$, and $\mathbb{Z}[\alpha] = \mathcal{O}_K$. -/
def IsPureAlphaMonogenicField (n : ℕ) (K : Type*) [Field K] [CharZero K] : Prop :=
  ∃ (m : ℤ) (α : 𝓞 K), IsPureGenerator n m α ∧ IsAlphaMonogenic α

/-- Unfolding lemma for `IsPureAlphaMonogenicField`. -/
theorem isPureAlphaMonogenicField_def (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsPureAlphaMonogenicField n K ↔
      ∃ (m : ℤ) (α : 𝓞 K), IsPureGenerator n m α ∧ IsAlphaMonogenic α :=
  Iff.rfl

private theorem adjoin_rat_map_algEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [NumberField K₁] [NumberField K₂] (e : K₁ ≃ₐ[ℚ] K₂) (x : K₁)
    (hx : Algebra.adjoin ℚ ({x} : Set K₁) = ⊤) :
    Algebra.adjoin ℚ ({e x} : Set K₂) = ⊤ := by
  have hmap : Algebra.adjoin ℚ ({e x} : Set K₂) =
      (Algebra.adjoin ℚ ({x} : Set K₁)).map (e : K₁ →ₐ[ℚ] K₂) := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    rfl
  rw [hmap, hx]
  exact eq_top_iff.mpr fun y _ ↦ ⟨e.symm y, Algebra.mem_top, e.apply_symm_apply y⟩

private theorem isAlphaMonogenic_of_ringEquiv_roi {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (er : 𝓞 K₁ ≃+* 𝓞 K₂) {α : 𝓞 K₁} (hα : IsAlphaMonogenic α) :
    IsAlphaMonogenic (er α) := by
  rw [isAlphaMonogenic_def] at hα ⊢
  let erAlg : 𝓞 K₁ →ₐ[ℤ] 𝓞 K₂ :=
    { er.toRingHom with
      commutes' := fun r ↦ by
        change er (algebraMap ℤ (𝓞 K₁) r) = algebraMap ℤ (𝓞 K₂) r
        simp }
  have hmap : Algebra.adjoin ℤ ({er α} : Set (𝓞 K₂)) =
      (Algebra.adjoin ℤ ({α} : Set (𝓞 K₁))).map erAlg := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    rfl
  rw [hmap, hα]
  exact eq_top_iff.mpr fun y _ ↦ ⟨er.symm y, Algebra.mem_top, er.apply_symm_apply y⟩

private theorem isPureAlphaMonogenicField_of_ringEquiv {n : ℕ} {K₁ K₂ : Type*} [Field K₁]
    [Field K₂] [NumberField K₁] [NumberField K₂] (e : K₁ ≃+* K₂)
    (h : IsPureAlphaMonogenicField n K₁) : IsPureAlphaMonogenicField n K₂ := by
  obtain ⟨m, α, hpure, hmono⟩ := h
  let eₐ : K₁ ≃ₐ[ℚ] K₂ := AlgEquiv.ofRingEquiv (f := e) fun _ ↦ by simp
  let er : 𝓞 K₁ ≃+* 𝓞 K₂ := NumberField.RingOfIntegers.mapRingEquiv e
  refine ⟨m, er α, ?_, isAlphaMonogenic_of_ringEquiv_roi er hmono⟩
  rw [isPureGenerator_def]
  have hcoe : ((er α : 𝓞 K₂) : K₂) = eₐ (α : K₁) := rfl
  refine ⟨hpure.two_le, hpure.irreducible_rat, ?_, ?_⟩
  · rw [hcoe, ← map_pow, hpure.pow_eq, map_intCast]
  · rw [hcoe]
    exact adjoin_rat_map_algEquiv eₐ (α : K₁) hpure.adjoin_rat_eq_top

/-- Equivalence invariance of `IsPureAlphaMonogenicField` under `RingEquiv`. -/
theorem isPureAlphaMonogenicField_iff_of_ringEquiv {n : ℕ} {K₁ K₂ : Type*} [Field K₁]
    [Field K₂] [NumberField K₁] [NumberField K₂] (e : K₁ ≃+* K₂) :
    IsPureAlphaMonogenicField n K₁ ↔ IsPureAlphaMonogenicField n K₂ :=
  ⟨isPureAlphaMonogenicField_of_ringEquiv e, isPureAlphaMonogenicField_of_ringEquiv e.symm⟩

/-- Absolute discriminant on `NumberFieldIsoClass`, invariant under field isomorphism. -/
noncomputable def NumberFieldIsoClass.discr : NumberFieldIsoClass → ℤ :=
  Quotient.lift (fun K ↦ NumberField.discr K.Carrier)
    (fun K _ ⟨e⟩ ↦ NumberField.discr_eq_discr_of_ringEquiv K.Carrier e)

/-- Evaluation of `NumberFieldIsoClass.discr` on any representative field `K`. -/
@[simp, grind =]
theorem NumberFieldIsoClass.discr_mk (K : Type) [Field K] [NumberField K] :
    (numberFieldClassOf K).discr = NumberField.discr K := rfl

/-- Predicate on `NumberFieldIsoClass` asserting that the isomorphism class lies in the pure
$\alpha$-monogenic degree-$n$ family. -/
def NumberFieldIsoClass.IsPureAlphaMonogenic (n : ℕ) : NumberFieldIsoClass → Prop :=
  Quotient.lift (fun K ↦ IsPureAlphaMonogenicField n K.Carrier)
    (fun _ _ ⟨e⟩ ↦ propext (isPureAlphaMonogenicField_iff_of_ringEquiv e))

/-- Evaluation of `NumberFieldIsoClass.IsPureAlphaMonogenic` on any representative field `K`. -/
@[simp, grind =]
theorem NumberFieldIsoClass.isPureAlphaMonogenic_mk (n : ℕ) (K : Type) [Field K] [NumberField K] :
    (numberFieldClassOf K).IsPureAlphaMonogenic n ↔ IsPureAlphaMonogenicField n K := Iff.rfl

/-- Counting function $N_n(Y)$ of isomorphism classes of pure $\alpha$-monogenic degree-$n$
number fields with $|\mathrm{disc}(K)| \le Y$. -/
noncomputable def pureAlphaMonogenicFieldCount (n : ℕ) (Y : ℝ) : ℕ :=
  Set.ncard {C : NumberFieldIsoClass |
    C.IsPureAlphaMonogenic n ∧ (C.discr.natAbs : ℝ) ≤ Y}

/-- Unfolding lemma for `pureAlphaMonogenicFieldCount`. -/
theorem pureAlphaMonogenicFieldCount_def (n : ℕ) (Y : ℝ) :
    pureAlphaMonogenicFieldCount n Y =
      Set.ncard {C : NumberFieldIsoClass |
        C.IsPureAlphaMonogenic n ∧ (C.discr.natAbs : ℝ) ≤ Y} := rfl

/-- Rescaled height $X = (Y / n^n)^{1/(n-1)}$ converting field-discriminant bounds into
parameter bounds. -/
noncomputable def fieldCountScale (n : ℕ) (Y : ℝ) : ℝ :=
  (Y / (n : ℝ) ^ n) ^ (1 / ((n : ℝ) - 1))

/-- Unfolding lemma for `fieldCountScale`. -/
theorem fieldCountScale_def (n : ℕ) (Y : ℝ) :
    fieldCountScale n Y = (Y / (n : ℝ) ^ n) ^ (1 / ((n : ℝ) - 1)) := rfl

end NumberFieldIsoClasses

/-! ### Section 2: Discriminant-to-Parameter Reduction -/

section ParameterReduction

attribute [local instance] AlgebraicNumberField.field AlgebraicNumberField.numberField

private theorem abs_discr_pure_eq_of_isAlphaMonogenic {n : ℕ} {m : ℤ} {K : Type*} [Field K]
    [NumberField K] {α : 𝓞 K} (hpure : IsPureGenerator n m α) (hmono : IsAlphaMonogenic α) :
    (NumberField.discr K).natAbs = n ^ n * m.natAbs ^ (n - 1) := by
  have hidx : hpure.toIntegralPrimitiveElement.index = 1 :=
    (isAlphaMonogenic_iff_toIntegralPrimitiveElement_index_eq_one hpure).mp hmono
  have hdisc := discr_pure_eq_index_sq_mul_discr hpure
  rw [hidx, Nat.cast_one, one_pow, one_mul] at hdisc
  have hnat := congrArg Int.natAbs hdisc
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow,
    Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast] at hnat
  exact hnat.symm

private theorem discr_le_iff_natAbs_le_fieldCountScale {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    {Y : ℝ} (hY : 0 ≤ Y) :
    ((n ^ n * m.natAbs ^ (n - 1) : ℕ) : ℝ) ≤ Y ↔
      (m.natAbs : ℝ) ≤ fieldCountScale n Y := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ n := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (0 : ℝ) ≤ (m.natAbs : ℝ) := Nat.cast_nonneg _
  have hY0 : 0 ≤ Y / (n : ℝ) ^ n := div_nonneg hY hn0.le
  rw [fieldCountScale_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_comm, ← le_div_iff₀ hn0]
  have hpow : (m.natAbs : ℝ) ^ (n - 1) = (m.natAbs : ℝ) ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_natCast (m.natAbs : ℝ) (n - 1), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hpow]
  calc
    (m.natAbs : ℝ) ^ ((n : ℝ) - 1) ≤ Y / (n : ℝ) ^ n ↔
        ((m.natAbs : ℝ) ^ ((n : ℝ) - 1)) ^ (1 / ((n : ℝ) - 1)) ≤
          (Y / (n : ℝ) ^ n) ^ (1 / ((n : ℝ) - 1)) :=
      (Real.rpow_le_rpow_iff (Real.rpow_nonneg hm0 _) hY0 (div_pos one_pos hn1)).symm
    _ ↔ (m.natAbs : ℝ) ≤ (Y / (n : ℝ) ^ n) ^ (1 / ((n : ℝ) - 1)) := by
      rw [← Real.rpow_mul hm0, mul_one_div_cancel hn1.ne', Real.rpow_one]

private theorem pow_eq_pow_implies_eq_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {m₁ m₂ : ℤ} (hpow : m₁ ^ (n - 1) = m₂ ^ (n - 1)) : m₁ = m₂ := by
  have hodd : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := heven
    refine ⟨k - 1, ?_⟩
    omega
  have hnat : m₁.natAbs ^ (n - 1) = m₂.natAbs ^ (n - 1) := by
    have h := congrArg Int.natAbs hpow
    simpa [Int.natAbs_pow] using h
  have habs : m₁.natAbs = m₂.natAbs :=
    (Nat.pow_left_injective (by omega : n - 1 ≠ 0)) hnat
  rcases Int.natAbs_eq_natAbs_iff.mp habs with rfl | hneg
  · rfl
  · rw [hneg, hodd.neg_pow] at hpow
    have hneg2 : m₂ ^ (n - 1) = 0 := by linarith
    have hm2 : m₂ = 0 := by
      by_contra hne
      exact pow_ne_zero (n - 1) hne hneg2
    subst hm2
    simp [hneg]

private theorem pow_eq_pow_implies_eq_or_neg_of_odd {m₁ m₂ : ℤ} {k : ℕ} (hk : k ≠ 0)
    (hpow : m₁ ^ k = m₂ ^ k) : m₁ = m₂ ∨ m₁ = -m₂ := by
  have hnat : m₁.natAbs ^ k = m₂.natAbs ^ k := by
    have h := congrArg Int.natAbs hpow
    simpa [Int.natAbs_pow] using h
  exact Int.natAbs_eq_natAbs_iff.mp (Nat.pow_left_injective hk hnat)

private theorem isPureGenerator_neg_of_odd {n : ℕ} (hodd : Odd n) {m : ℤ} {K : Type*} [Field K]
    [NumberField K] {α : 𝓞 K} (h : IsPureGenerator n m α) :
    IsPureGenerator n (-m) (-α) := by
  have hadj_neg : Algebra.adjoin ℚ {((-α : 𝓞 K) : K)} = ⊤ := by
    rw [eq_top_iff, ← h.adjoin_rat_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hmem : ((-α : 𝓞 K) : K) ∈ Algebra.adjoin ℚ {((-α : 𝓞 K) : K)} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    have hneg : -((-α : 𝓞 K) : K) ∈ Algebra.adjoin ℚ {((-α : 𝓞 K) : K)} :=
      Subalgebra.neg_mem _ hmem
    simpa using hneg
  have hpow_neg : ((-α : 𝓞 K) : K) ^ n = ((-m : ℤ) : K) := by
    push_cast
    rw [hodd.neg_pow, h.pow_eq]
  have hirr_neg : Irreducible (Polynomial.X ^ n - Polynomial.C ((-m : ℤ) : ℚ)) := by
    let x : K := ((-α : 𝓞 K) : K)
    have hint : IsIntegral ℚ x := ((-α : 𝓞 K).isIntegral_coe).tower_top
    have hdeg : (minpoly ℚ x).natDegree = n := by
      rw [← PowerBasis.ofAdjoinEqTop'_dim hint hadj_neg,
        ← (PowerBasis.ofAdjoinEqTop' hint hadj_neg).finrank, h.finrank_eq]
    have hdvd : minpoly ℚ x ∣ Polynomial.X ^ n - Polynomial.C ((-m : ℤ) : ℚ) := by
      refine minpoly.dvd ℚ x ?_
      simp [x, hodd.neg_pow, h.pow_eq]
    have heq : minpoly ℚ x = Polynomial.X ^ n - Polynomial.C ((-m : ℤ) : ℚ) := by
      refine Polynomial.eq_of_monic_of_associated (minpoly.monic hint)
        (Polynomial.monic_X_pow_sub_C _ h.pos.ne') ?_
      exact Polynomial.associated_of_dvd_of_natDegree_le hdvd
        (Polynomial.monic_X_pow_sub_C _ h.pos.ne').ne_zero
        (by rw [Polynomial.natDegree_X_pow_sub_C, hdeg])
    rw [← heq]
    exact minpoly.irreducible hint
  exact (isPureGenerator_iff n (-m) (-α)).mpr ⟨h.two_le, hirr_neg, hpow_neg, hadj_neg⟩

private theorem isAlphaMonogenic_neg_iff {K : Type*} [Field K] (α : 𝓞 K) :
    IsAlphaMonogenic (-α) ↔ IsAlphaMonogenic α := by
  have heq : Algebra.adjoin ℤ ({-α} : Set (𝓞 K)) = Algebra.adjoin ℤ ({α} : Set (𝓞 K)) := by
    refine le_antisymm ?_ ?_
    · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact Subalgebra.neg_mem _ (Algebra.subset_adjoin (Set.mem_singleton α))
    · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      simpa using Subalgebra.neg_mem _ (Algebra.subset_adjoin (Set.mem_singleton (-α)))
  simp [heq]

private noncomputable def pureFieldClassOfParam (n : ℕ) (m : ℤ)
    (hm : m ∈ alphaMonogenicParamSet n) : NumberFieldIsoClass :=
  let _ : Fact (Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ))) := ⟨hm.2.1⟩
  numberFieldClassOf (AdjoinRoot (Polynomial.X ^ n - Polynomial.C (m : ℚ)))

private theorem pureFieldClassOfParam_aux {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : m ∈ alphaMonogenicParamSet n) :
    let C := pureFieldClassOfParam n m hm
    C.IsPureAlphaMonogenic n ∧ C.discr.natAbs = n ^ n * m.natAbs ^ (n - 1) := by
  let _hf : Fact (Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ))) := ⟨hm.2.1⟩
  let f : ℚ[X] := Polynomial.X ^ n - Polynomial.C (m : ℚ)
  let K := AdjoinRoot f
  have hsub : (DivisionRing.toRatAlgebra : Algebra ℚ K) = AdjoinRoot.instAlgebra f :=
    Subsingleton.elim _ _
  let x : K := AdjoinRoot.root f
  have hx : x ^ n = (m : K) := by
    change AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (m : ℚ)) ^ n = (m : K)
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
  have hpure : IsPureGenerator n m α := (isPureGenerator_iff n m α).mpr ⟨hn, hm.2.1, hx, hadj⟩
  have hmono : IsAlphaMonogenic α := isAlphaMonogenic_of_mem_alphaMonogenicParamSet hm hpure
  refine ⟨⟨m, α, hpure, hmono⟩, abs_discr_pure_eq_of_isAlphaMonogenic hpure hmono⟩

private theorem pureFieldClassOfParam_eq_numberFieldClassOf {n : ℕ} {m : ℤ}
    (hm : m ∈ alphaMonogenicParamSet n) {K : Type} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator n m α) :
    pureFieldClassOfParam n m hm = numberFieldClassOf K := by
  let _hf : Fact (Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ))) := ⟨hm.2.1⟩
  let L := AdjoinRoot (Polynomial.X ^ n - Polynomial.C (m : ℚ))
  let x : L := AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (m : ℚ))
  have hsub : (DivisionRing.toRatAlgebra : Algebra ℚ L) =
      AdjoinRoot.instAlgebra (Polynomial.X ^ n - Polynomial.C (m : ℚ)) := Subsingleton.elim _ _
  have hx : x ^ n = (m : L) := by
    change AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (m : ℚ)) ^ n = (m : L)
    rw [AdjoinRoot.root_X_pow_sub_C_pow]
    exact map_intCast (AdjoinRoot.of _) m
  have hint : IsIntegral ℚ x := (IsIntegral.of_pow h.pos
    (by rw [hx, ← eq_intCast (algebraMap ℤ L) m]; exact isIntegral_algebraMap)).tower_top
  have hadj : Algebra.adjoin ℚ ({x} : Set L) = ⊤ := by
    change @Algebra.adjoin ℚ L _ _ DivisionRing.toRatAlgebra {x} = ⊤
    rw [hsub]
    exact AdjoinRoot.adjoinRoot_eq_top (f := Polynomial.X ^ n - Polynomial.C (m : ℚ))
  let pb₁ := PowerBasis.ofAdjoinEqTop' hint hadj
  let pb₂ := PowerBasis.ofAdjoinEqTop' (α.isIntegral_coe.tower_top) h.adjoin_rat_eq_top
  have hmin₁ : minpoly ℚ pb₁.gen = Polynomial.X ^ n - Polynomial.C (m : ℚ) := by
    rw [PowerBasis.ofAdjoinEqTop'_gen]
    refine (minpoly.eq_of_irreducible_of_monic hm.2.1 ?_
      (Polynomial.monic_X_pow_sub_C _ h.pos.ne')).symm
    simp [x, hx]
  have hmin₂ : minpoly ℚ pb₂.gen = Polynomial.X ^ n - Polynomial.C (m : ℚ) := by
    rw [PowerBasis.ofAdjoinEqTop'_gen]
    exact h.minpoly_rat
  exact Quotient.sound ⟨(pb₁.equivOfMinpoly pb₂ (hmin₁.trans hmin₂.symm)).toRingEquiv⟩

private noncomputable def pureFieldMap (n : ℕ) (m : ℤ) : NumberFieldIsoClass := by
  classical
  exact if hm : m ∈ alphaMonogenicParamSet n then pureFieldClassOfParam n m hm
    else numberFieldClassOf ℚ

private theorem pureFieldMap_spec {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : m ∈ alphaMonogenicParamSet n) :
    (pureFieldMap n m).IsPureAlphaMonogenic n ∧
      (pureFieldMap n m).discr.natAbs = n ^ n * m.natAbs ^ (n - 1) := by
  classical
  simp only [pureFieldMap, dite_eq_left hm]
  exact pureFieldClassOfParam_aux hn hm

private theorem pureFieldMap_eq_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {m : ℤ}
    (hm : m ∈ alphaMonogenicParamSet n) :
    pureFieldMap n (-m) = pureFieldMap n m := by
  classical
  obtain ⟨K₀, _, _, α₀, hp₀⟩ := exists_pureGenerator_of_irreducible hn hm.2.1
  have hm₀ : IsAlphaMonogenic α₀ := isAlphaMonogenic_of_mem_alphaMonogenicParamSet hm hp₀
  have hp_neg := isPureGenerator_neg_of_odd hodd hp₀
  have hm_neg : IsAlphaMonogenic (-α₀) := (isAlphaMonogenic_neg_iff α₀).mpr hm₀
  have hmem_neg : -m ∈ alphaMonogenicParamSet n :=
    mem_alphaMonogenicParamSet_of_isPureGenerator hp_neg hm_neg
  have hclass_pos : pureFieldMap n m = numberFieldClassOf K₀ := by
    simp only [pureFieldMap, dite_eq_left hm]
    exact pureFieldClassOfParam_eq_numberFieldClassOf hm hp₀
  have hclass_neg : pureFieldMap n (-m) = numberFieldClassOf K₀ := by
    simp only [pureFieldMap, dite_eq_left hmem_neg]
    exact pureFieldClassOfParam_eq_numberFieldClassOf hmem_neg hp_neg
  exact hclass_neg.trans hclass_pos.symm

private theorem pureFieldMap_surjective_class {n : ℕ} :
    ∀ C : NumberFieldIsoClass, C.IsPureAlphaMonogenic n →
      ∃ (m : ℤ), m ∈ alphaMonogenicParamSet n ∧ pureFieldMap n m = C := by
  classical
  intro C hC
  induction C using Quotient.inductionOn with
  | h K =>
    obtain ⟨m, α, hpure, hmono⟩ := hC
    have hm : m ∈ alphaMonogenicParamSet n :=
      mem_alphaMonogenicParamSet_of_isPureGenerator hpure hmono
    refine ⟨m, hm, ?_⟩
    simp only [pureFieldMap, dite_eq_left hm]
    exact pureFieldClassOfParam_eq_numberFieldClassOf hm hpure

private theorem signed_discr_of_pureAlphaMonogenic {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : m ∈ alphaMonogenicParamSet n) :
    (pureFieldMap n m).discr =
      (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m ^ (n - 1) := by
  classical
  simp only [pureFieldMap, dite_eq_left hm, pureFieldClassOfParam]
  let _hf : Fact (Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ))) := ⟨hm.2.1⟩
  let L := AdjoinRoot (Polynomial.X ^ n - Polynomial.C (m : ℚ))
  let x : L := AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (m : ℚ))
  have hsub : (DivisionRing.toRatAlgebra : Algebra ℚ L) =
      AdjoinRoot.instAlgebra (Polynomial.X ^ n - Polynomial.C (m : ℚ)) := Subsingleton.elim _ _
  have hx : x ^ n = (m : L) := by
    change AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (m : ℚ)) ^ n = (m : L)
    rw [AdjoinRoot.root_X_pow_sub_C_pow]
    exact map_intCast (AdjoinRoot.of _) m
  have hint : IsIntegral ℤ x := IsIntegral.of_pow (by omega : 0 < n)
    (by rw [hx, ← eq_intCast (algebraMap ℤ L) m]; exact isIntegral_algebraMap)
  let α : 𝓞 L := ⟨x, hint⟩
  have hadj : Algebra.adjoin ℚ ({(α : L)} : Set L) = ⊤ := by
    change @Algebra.adjoin ℚ L _ _ DivisionRing.toRatAlgebra {x} = ⊤
    rw [hsub]
    exact AdjoinRoot.adjoinRoot_eq_top (f := Polynomial.X ^ n - Polynomial.C (m : ℚ))
  have hpure : IsPureGenerator n m α := (isPureGenerator_iff n m α).mpr ⟨hn, hm.2.1, hx, hadj⟩
  have hmono : IsAlphaMonogenic α := isAlphaMonogenic_of_mem_alphaMonogenicParamSet hm hpure
  have hidx : hpure.toIntegralPrimitiveElement.index = 1 :=
    (isAlphaMonogenic_iff_toIntegralPrimitiveElement_index_eq_one hpure).mp hmono
  have hdisc := discr_pure_eq_index_sq_mul_discr hpure
  rw [hidx, Nat.cast_one, one_pow, one_mul] at hdisc
  exact hdisc.symm

/-- For even $n \ge 2$ and $Y \ge 0$, the discriminant-ordered field count $N_n(Y)$ equals the
two-sided parameter count of $\mathcal{M}_n$ up to $X = (Y / n^n)^{1/(n-1)}$. -/
theorem pureAlphaMonogenicFieldCount_eq_twoSidedCount {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {Y : ℝ} (hY : 0 ≤ Y) :
    pureAlphaMonogenicFieldCount n Y =
      twoSidedCount (alphaMonogenicParamSet n) (fieldCountScale n Y) := by
  let S_par : Set ℤ :=
    {m : ℤ | m ∈ alphaMonogenicParamSet n ∧ 0 < m.natAbs ∧ (m.natAbs : ℝ) ≤ fieldCountScale n Y}
  let S_fld : Set NumberFieldIsoClass :=
    {C : NumberFieldIsoClass | C.IsPureAlphaMonogenic n ∧ (C.discr.natAbs : ℝ) ≤ Y}
  have himg : pureFieldMap n '' S_par = S_fld := by
    ext C
    constructor
    · rintro ⟨m, ⟨hm, _, hmX⟩, rfl⟩
      obtain ⟨hmono, hdisc⟩ := pureFieldMap_spec hn hm
      refine ⟨hmono, ?_⟩
      rw [hdisc]
      exact (discr_le_iff_natAbs_le_fieldCountScale hn hY).mpr hmX
    · intro ⟨hC, hdisc_le⟩
      obtain ⟨m, hm, rfl⟩ := pureFieldMap_surjective_class C hC
      obtain ⟨_, hdisc⟩ := pureFieldMap_spec hn hm
      rw [hdisc] at hdisc_le
      refine ⟨m, ⟨hm, Int.natAbs_pos.mpr hm.1,
        (discr_le_iff_natAbs_le_fieldCountScale hn hY).mp hdisc_le⟩, rfl⟩
  have hinj : Set.InjOn (pureFieldMap n) S_par := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := signed_discr_of_pureAlphaMonogenic hn hm₁.1
    have h2 := signed_discr_of_pureAlphaMonogenic hn hm₂.1
    rw [heq] at h1
    have hpow_eq : (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m₁ ^ (n - 1) =
        (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m₂ ^ (n - 1) := h1.symm.trans h2
    have hunit : (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n ≠ 0 := by
      have hs : (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hn0 : (n : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
      exact mul_ne_zero hs hn0
    exact pow_eq_pow_implies_eq_of_even hn heven (mul_left_cancel₀ hunit hpow_eq)
  rw [pureAlphaMonogenicFieldCount_def, twoSidedCount_def]
  change Set.ncard S_fld = Set.ncard S_par
  rw [← himg, hinj.ncard_image]

/-- For odd $n \ge 2$ and $Y \ge 0$, the discriminant-ordered field count $N_n(Y)$ equals the
one-sided parameter count of $\mathcal{M}_n$ up to $X = (Y / n^n)^{1/(n-1)}$. -/
theorem pureAlphaMonogenicFieldCount_eq_oneSidedCount {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {Y : ℝ} (hY : 0 ≤ Y) :
    pureAlphaMonogenicFieldCount n Y =
      oneSidedCount (alphaMonogenicParamSet n) (fieldCountScale n Y) := by
  let S_par : Set ℤ :=
    {m : ℤ | m ∈ alphaMonogenicParamSet n ∧ 1 ≤ m ∧ (m : ℝ) ≤ fieldCountScale n Y}
  let S_fld : Set NumberFieldIsoClass :=
    {C : NumberFieldIsoClass | C.IsPureAlphaMonogenic n ∧ (C.discr.natAbs : ℝ) ≤ Y}
  have himg : pureFieldMap n '' S_par = S_fld := by
    ext C
    constructor
    · rintro ⟨m, ⟨hm, hm1, hmX⟩, rfl⟩
      obtain ⟨hmono, hdisc⟩ := pureFieldMap_spec hn hm
      refine ⟨hmono, ?_⟩
      rw [hdisc]
      have hm_nat : (m.natAbs : ℝ) = (m : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
      exact (discr_le_iff_natAbs_le_fieldCountScale hn hY).mpr (hm_nat ▸ hmX)
    · intro ⟨hC, hdisc_le⟩
      obtain ⟨m, hm, rfl⟩ := pureFieldMap_surjective_class C hC
      obtain ⟨_, hdisc⟩ := pureFieldMap_spec hn hm
      rw [hdisc] at hdisc_le
      have hm_le : (m.natAbs : ℝ) ≤ fieldCountScale n Y :=
        (discr_le_iff_natAbs_le_fieldCountScale hn hY).mp hdisc_le
      rcases le_or_gt 1 m with hm1 | hm0
      · have hm_nat : (m.natAbs : ℝ) = (m : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
        exact ⟨m, ⟨hm, hm1, hm_nat ▸ hm_le⟩, rfl⟩
      · have hm_neg : m ≤ -1 := by have := hm.1; omega
        obtain ⟨K, _, _, α, hp⟩ := exists_pureGenerator_of_irreducible hn hm.2.1
        have hmono : IsAlphaMonogenic α := isAlphaMonogenic_of_mem_alphaMonogenicParamSet hm hp
        have hmem_neg : -m ∈ alphaMonogenicParamSet n :=
          mem_alphaMonogenicParamSet_of_isPureGenerator (isPureGenerator_neg_of_odd hodd hp)
            ((isAlphaMonogenic_neg_iff α).mpr hmono)
        have hneg_nat : ((-m).natAbs : ℝ) = ((-m : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
        have hm_abs : ((-m : ℤ) : ℝ) ≤ fieldCountScale n Y := by
          rw [← hneg_nat, Int.natAbs_neg]
          exact hm_le
        refine ⟨-m, ⟨hmem_neg, by omega, hm_abs⟩, ?_⟩
        exact pureFieldMap_eq_of_odd hn hodd hm
  have hinj : Set.InjOn (pureFieldMap n) S_par := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := signed_discr_of_pureAlphaMonogenic hn hm₁.1
    have h2 := signed_discr_of_pureAlphaMonogenic hn hm₂.1
    rw [heq] at h1
    have hpow_eq : (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m₁ ^ (n - 1) =
        (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m₂ ^ (n - 1) := h1.symm.trans h2
    have hunit : (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n ≠ 0 := by
      have hs : (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hn0 : (n : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
      exact mul_ne_zero hs hn0
    rcases pow_eq_pow_implies_eq_or_neg_of_odd (by omega : n - 1 ≠ 0)
        (mul_left_cancel₀ hunit hpow_eq) with h | h
    · exact h
    · have := hm₁.2.1; have := hm₂.2.1; omega
  rw [pureAlphaMonogenicFieldCount_def, oneSidedCount_def]
  change Set.ncard S_fld = Set.ncard S_par
  rw [← himg, hinj.ncard_image]

end ParameterReduction

/-! ### Section 3: Discriminant-Ordered Field Asymptotics (`thm:fields-by-disc`) -/

section FieldAsymptotics

private theorem tendsto_fieldCountScale_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fieldCountScale n) atTop atTop := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ n := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hexp : (0 : ℝ) < 1 / ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos one_pos (by linarith)
  have hdiv : Tendsto (fun Y : ℝ ↦ Y / (n : ℝ) ^ n) atTop atTop :=
    tendsto_id.atTop_div_const hn0
  exact (tendsto_rpow_atTop hexp).comp hdiv

/-- For odd $n \ge 2$, the discriminant-ordered field count satisfies
$N_n(Y) = \delta_n X + O_n(X^{1/2})$ as $Y \to \infty$, where $X = (Y / n^n)^{1/(n-1)}$. -/
theorem pureAlphaMonogenicFieldCount_odd_sub_isBigO {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    (fun Y : ℝ ↦ (pureAlphaMonogenicFieldCount n Y : ℝ) - deltaN n * fieldCountScale n Y)
      =O[atTop] fun Y : ℝ ↦ (fieldCountScale n Y) ^ (1 / 2 : ℝ) := by
  have hpar := (oneSidedCount_alphaMonogenicParamSet_sub_isBigO hn).comp_tendsto
    (tendsto_fieldCountScale_atTop hn)
  refine hpar.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  dsimp only [Function.comp_apply]
  rw [pureAlphaMonogenicFieldCount_eq_oneSidedCount hn hodd hY]

/-- For even $n \ge 2$, the discriminant-ordered field count satisfies
$N_n(Y) = 2\delta_n X + O_n(X^{1/2})$ as $Y \to \infty$, where $X = (Y / n^n)^{1/(n-1)}$. -/
theorem pureAlphaMonogenicFieldCount_even_sub_isBigO {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (fun Y : ℝ ↦
        (pureAlphaMonogenicFieldCount n Y : ℝ) - 2 * deltaN n * fieldCountScale n Y)
      =O[atTop] fun Y : ℝ ↦ (fieldCountScale n Y) ^ (1 / 2 : ℝ) := by
  have hpar := (twoSidedCount_alphaMonogenicParamSet_sub_isBigO hn).comp_tendsto
    (tendsto_fieldCountScale_atTop hn)
  refine hpar.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  dsimp only [Function.comp_apply]
  rw [pureAlphaMonogenicFieldCount_eq_twoSidedCount hn heven hY]

/-- For every fixed degree $n \ge 2$, with $X = (Y / n^n)^{1/(n-1)}$,
$N_n(Y) = (\text{if } 2 \mid n \text{ then } 2 \delta_n \text{ else } \delta_n) X + O_n(X^{1/2})$
as $Y \to \infty$. -/
theorem pureAlphaMonogenicFieldCount_sub_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun Y : ℝ ↦
        (pureAlphaMonogenicFieldCount n Y : ℝ) -
          (if Even n then 2 * deltaN n else deltaN n) * fieldCountScale n Y)
      =O[atTop] fun Y : ℝ ↦ (fieldCountScale n Y) ^ (1 / 2 : ℝ) := by
  by_cases heven : Even n
  · simpa [heven] using pureAlphaMonogenicFieldCount_even_sub_isBigO hn heven
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    simpa [heven] using pureAlphaMonogenicFieldCount_odd_sub_isBigO hn hodd

/-- Concrete inhabitation witness on `NumberFieldIsoClass`: $\mathbb{Q}(\sqrt[3]{3})$ belongs
to `IsPureAlphaMonogenic 3` with discriminant $-243$. -/
theorem cbrtThree_isoClass_witness :
    ∃ C : NumberFieldIsoClass, C.IsPureAlphaMonogenic 3 ∧ C.discr = -243 := by
  obtain ⟨K, _, _, α, hpure, hmono⟩ := cbrtThree_witness
  refine ⟨numberFieldClassOf K, ⟨3, α, hpure, hmono⟩, ?_⟩
  have hidx : hpure.toIntegralPrimitiveElement.index = 1 :=
    (isAlphaMonogenic_iff_toIntegralPrimitiveElement_index_eq_one hpure).mp hmono
  have hdisc := discr_pure_eq_index_sq_mul_discr hpure
  rw [hidx, Nat.cast_one, one_pow, one_mul] at hdisc
  rw [NumberFieldIsoClass.discr_mk, ← hdisc]
  norm_num

end FieldAsymptotics

end Papers.arxiv_2510_20232

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces", arXiv:2507.09357 (v1), https://arxiv.org/abs/2507.09357v1. Original paper copyright (c)
2025 Maram Almahariq, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2507_09357.IdealDefs
import Mathlib.RingTheory.PowerSeries.Inverse
import Papers.arxiv_2507_09357.AbsorbingPrimary
import Papers.arxiv_2507_09357.PrimaryIdeals
import Papers.arxiv_2507_09357.SemiPrimary

/-!
# Intended-Domain Models and Joint Non-Vacuity Witnesses

This module constructs concrete intended-domain models and joint non-vacuity benchmarks for the
approximate ring and approximate ideal hierarchy formalized from Maram Almahariq, *"On
approximately ideals: primary and 1-absorbing ideals in descriptive relator spaces"*
(`arXiv:2507.09357v1`).

Unlike classical subrings and ideals, every carrier `R` and ideal subset constructed here fails
classical additive or multiplicative closure (`0 ∉ R` and `a + b ∉ R`), while satisfying all joint
hypotheses required across `Papers.arxiv_2507_09357.PrimaryIdeals`,
`Papers.arxiv_2507_09357.SemiPrimary`, and `Papers.arxiv_2507_09357.AbsorbingPrimary`:

1. **Pixel Relator Space Model (`ZMod 2 × ZMod 2`)**: On the two-point off-diagonal subset
   `R₁ = {(0, 1), (1, 0)}` equipped with feature projection `Prod.fst`, neither `(0, 0)` nor
   `(1, 1)` belongs to `R₁`, neither addition nor multiplication is classically closed on `R₁`,
   yet `R₁` is an approximate unital commutative ring and `I₁ = {(0, 1)}` is strictly contained in
   its upper approximation `(ofFeature Prod.fst).closure I₁` and forms both an approximate prime
   ideal and an approximate primary ideal (`Papers.arxiv_2507_09357.pixelModel_benchmark`).
2. **Non-Ring Primary-Not-Prime and Quotient Model (`ZMod 4 × ZMod 2`)**: On the affine slice
   `R = Set.univ ×ˢ {1}` under `Φ = RingHom.fst (ZMod 4) (ZMod 2)`, no sum of two elements of `R`
   lies in `R`, while `W = {(0, 1)}` is an approximate primary ideal that is not an approximate
   prime ideal, `R` satisfies `EveryApproxSemiPrimaryIsPrimary Φ R`, and the section theorems yield
   approximate nilpotency of nonzero quotient zero divisors, quotient descent of
   `EveryApproxSemiPrimaryIsPrimary`, primality and minimality of `approxRadical R W`, approximate
   ideal closure of `approxColon R W (2, 1)`, and `1`-absorbing primarity of `W`
   (`Papers.arxiv_2507_09357.zmodFourProdTwo_joint_benchmark`).
3. **Non-Ring, Non-Primary `1`-Absorbing Primary Power-Series Model (`(ZMod 4)⟦X⟧ × ZMod 2`)**: On
   the formal power-series slice `R = Set.univ ×ˢ {1}` over `A = PowerSeries (ZMod 4)` under
   `Φ = RingHom.fst A (ZMod 2)`, the subset `Q = Q₀ ×ˢ {1}` where `Q₀` consists of power series
   with zero constant term and zero mod-`2` reduction is an approximate `1`-absorbing primary ideal
   that is not an approximate primary ideal, witnessing primality of `approxRadical R Q`,
   semi-primarity of `Q`, and approximate irreducibility of `(2, 1)` in `R`
   (`Papers.arxiv_2507_09357.powerSeriesModel_joint_benchmark`).
4. **Companion Constant-Probe Integral Domain, Intersection, Sandwiched Radical, and Product
   Benchmark**: On `ZMod 3 × ZMod 2` under the constant probe `fun _ ↦ ()`, `(ZMod 3)ˣ ×ˢ {1}` is a
   non-ring approximate integral domain; on `ZMod 4 × ZMod 2` under `RingHom.fst (ZMod 4) (ZMod 2)`,
   finite intersections of approximate `P`-primary ideals commute with `approxRadical`,
   `approxColon`, and `(ofFeature Φ).closure`, intermediate approximate ideals between `Q` and
   `approxRadical R Q` inherit `P`-primarity, and product primary ideals descend to the first
   factor (`Papers.arxiv_2507_09357.zmodFourProdTwo_constProbe_inter_and_prod_benchmark`).

## Main declarations

* `Papers.arxiv_2507_09357.pixelModel_benchmark`: intended-domain pixel-space model on
  `ZMod 2 × ZMod 2` witnessing an approximate unital commutative ring failing classical `0`, `1`,
  `+`, and `*` closure together with an approximate prime and primary ideal strictly contained in
  `(ofFeature Prod.fst).closure I₁`.
* `Papers.arxiv_2507_09357.zmodFourProdTwo_joint_benchmark`: joint non-ring witness on
  `ZMod 4 × ZMod 2` separating approximate primary from approximate prime ideals and instantiating
  the radical, colon, `1`-absorbing primary, quotient zero-divisor nilpotency, and quotient
  semi-primary descent theorems simultaneously.
* `Papers.arxiv_2507_09357.powerSeriesModel_joint_benchmark`: joint non-ring formal power-series
  witness on `PowerSeries (ZMod 4) × ZMod 2` separating approximate `1`-absorbing primary ideals
  from approximate primary ideals and instantiating radical primality, semi-primarity, and
  approximate irreducibility of non-primary factor witnesses.
* `Papers.arxiv_2507_09357.zmodFourProdTwo_constProbe_inter_and_prod_benchmark`: companion
  non-ring benchmark witnessing `IsApproxIntegralDomain`, `IsApproxPPrimaryIdeal`,
  `approxRadical_iInter_of_sat`, `isApproxPPrimaryIdeal_iInter_of_sat`, `approxColon_iInter`,
  `isApproxPPrimaryIdeal_of_subset_approxRadical`, `IsApproxPrimaryIdeal.of_prod`, and
  `IsApproxPrimaryIdeal.of_prod_prodMap`.

## Source correspondence

* Section 1, Definitions 2, 3, and 5, and Section 2.1, Definition 6 and
  prime-to-primary inclusion: `pixelModel_benchmark`.
* Section 2.1 (primary ideals, quotient zero divisors, radicals, Proposition 1, and colon
  ideals), Section 2.2 (semi-primary ideals and quotient descent), and Section 2.3 (primary to
  `1`-absorbing primary): `zmodFourProdTwo_joint_benchmark`.
* Section 2.3, Definitions 10–11 (`IsApproxOneAbsorbingPrimaryIdeal`, `IsApproxIrreducible`),
  radical primality of `1`-absorbing primary ideals, and approximate irreducibility of factors
  witnessing failure of approximate primarity: `powerSeriesModel_joint_benchmark`.
* Section 1, Definition 4 (`IsApproxIntegralDomain`), Section 2.1, Definition 8, Lemma 1,
  Theorem 4, and Theorem 5 (`IsApproxPPrimaryIdeal`, `approxRadical_iInter_of_sat`,
  `isApproxPPrimaryIdeal_iInter_of_sat`, `approxColon_iInter`), Section 2.2, Proposition 3(2)
  (`isApproxPPrimaryIdeal_of_subset_approxRadical`), and Section 2.3, Theorem 9
  (`IsApproxPrimaryIdeal.of_prod`, `IsApproxPrimaryIdeal.of_prod_prodMap`):
  `zmodFourProdTwo_constProbe_inter_and_prod_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09357

open CechProximity
open scoped Papers.arxiv_2507_09357

section SliceHelpers

private lemma neg_one_eq_one_zmod2 : -(1 : ZMod 2) = 1 := by decide

private lemma one_add_one_ne_one_zmod2 : (1 : ZMod 2) + 1 ≠ 1 := by decide

private lemma zero_ne_one_zmod2 : (0 : ZMod 2) ≠ 1 := by decide

private lemma prodOne_upperApprox_univ (B : Type*) [CommRing B] :
    (ofFeature (RingHom.fst B (ZMod 2))).closure ((Set.univ : Set B) ×ˢ ({1} : Set (ZMod 2))) =
      Set.univ := by
  ext ⟨b, c⟩
  simp only [mem_closure_ofFeature_iff_exists, Set.mem_univ, iff_true]
  exact ⟨(b, 1), ⟨trivial, rfl⟩, rfl⟩

private lemma prodOne_nonRing_and_approxRing (B : Type*) [CommRing B] :
    let Φ : B × ZMod 2 →+* B := RingHom.fst B (ZMod 2)
    let R : Set (B × ZMod 2) := (Set.univ : Set B) ×ˢ ({1} : Set (ZMod 2))
    (0 : B × ZMod 2) ∉ R ∧
      (∀ x ∈ R, ∀ y ∈ R, x + y ∉ R) ∧
      IsApproxUnitalCommRing Φ R ∧
      (∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R) := by
  intro Φ R
  have hR_univ : (ofFeature Φ).closure R = Set.univ := prodOne_upperApprox_univ B
  have hneg : ∀ ⦃a : B × ZMod 2⦄, a ∈ R → -a ∈ R := by
    rintro ⟨a₁, a₂⟩ ⟨-, ha₂⟩
    have ha₂' : a₂ = 1 := ha₂
    subst ha₂'
    exact ⟨trivial, neg_one_eq_one_zmod2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    exact zero_ne_one_zmod2 h0.2
  · rintro ⟨x₁, x₂⟩ ⟨-, hx₂⟩ ⟨y₁, y₂⟩ ⟨-, hy₂⟩ hxy
    have hx₂' : x₂ = 1 := hx₂
    have hy₂' : y₂ = 1 := hy₂
    subst hx₂' hy₂'
    exact one_add_one_ne_one_zmod2 hxy.2
  · exact IsApproxUnitalCommRing.of_commRing
      (by rw [hR_univ]; trivial)
      (by rw [hR_univ]; trivial)
      (fun _ _ _ _ ↦ by rw [hR_univ]; trivial)
      hneg
      (fun _ _ _ _ ↦ by rw [hR_univ]; trivial)
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨-, ha₂⟩ ⟨-, hb₂⟩
    have ha₂' : a₂ = 1 := ha₂
    have hb₂' : b₂ = 1 := hb₂
    subst ha₂' hb₂'
    exact ⟨trivial, mul_one (1 : ZMod 2)⟩

private lemma prodOne_upperApprox_inter_subset {B : Type*} [CommRing B] (S : Set B) :
    (ofFeature (RingHom.fst B (ZMod 2))).closure (S ×ˢ ({1} : Set (ZMod 2))) ∩
      ((Set.univ : Set B) ×ˢ ({1} : Set (ZMod 2))) ⊆ S ×ˢ ({1} : Set (ZMod 2)) := by
  rintro ⟨x₁, x₂⟩ ⟨hxU, -, hx₂⟩
  rcases mem_closure_ofFeature_iff_exists.mp hxU with ⟨⟨w₁, w₂⟩, ⟨hwS, -⟩, hwx⟩
  have hfst : w₁ = x₁ := hwx
  exact ⟨hfst ▸ hwS, hx₂⟩

private lemma prodOne_zero_not_mem_and_ssubset {B : Type*} [CommRing B] {S : Set B}
    (h0 : (0 : B) ∈ S) :
    (0 : B × ZMod 2) ∉ S ×ˢ ({1} : Set (ZMod 2)) ∧
      S ×ˢ ({1} : Set (ZMod 2)) ⊂
        (ofFeature (RingHom.fst B (ZMod 2))).closure (S ×ˢ ({1} : Set (ZMod 2))) := by
  have hnot0 : (0 : B × ZMod 2) ∉ S ×ˢ ({1} : Set (ZMod 2)) := fun h ↦ zero_ne_one_zmod2 h.2
  refine ⟨hnot0, ssubset_iff_subset_not_subset.mpr ⟨subset_closure_ofFeature _ _, ?_⟩⟩
  intro hsub
  exact hnot0 (hsub (mem_closure_ofFeature_iff_exists.mpr ⟨(0, 1), ⟨h0, rfl⟩, rfl⟩))

private lemma prodOne_isApproxIdeal_of_closure {B : Type*} [CommRing B] {S : Set B}
    (h0 : (0 : B) ∈ S)
    (hadd : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S)
    (hneg : ∀ ⦃x⦄, x ∈ S → -x ∈ S)
    (hmul : ∀ ⦃r x⦄, x ∈ S → r * x ∈ S) :
    IsApproxIdeal (RingHom.fst B (ZMod 2))
      ((Set.univ : Set B) ×ˢ ({1} : Set (ZMod 2)))
      (S ×ˢ ({1} : Set (ZMod 2))) := by
  refine isApproxIdeal_iff.mpr
    ⟨Set.prod_mono (Set.subset_univ S) Set.Subset.rfl, ⟨(0, 1), h0, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨haS, -⟩ ⟨hbS, -⟩
    exact mem_closure_ofFeature_iff_exists.mpr ⟨(a₁ + b₁, 1), ⟨hadd haS hbS, rfl⟩, rfl⟩
  · rintro ⟨a₁, a₂⟩ ⟨haS, ha₂⟩
    have ha₂' : a₂ = 1 := ha₂
    subst ha₂'
    exact ⟨hneg haS, neg_one_eq_one_zmod2⟩
  · rintro ⟨r₁, r₂⟩ ⟨a₁, a₂⟩ ⟨-, hr₂⟩ ⟨haS, ha₂⟩
    have hr₂' : r₂ = 1 := hr₂
    have ha₂' : a₂ = 1 := ha₂
    subst hr₂' ha₂'
    exact subset_closure_ofFeature _ _ ⟨hmul haS, mul_one (1 : ZMod 2)⟩

private lemma prodOne_isApproxUnit_iff {B : Type*} [CommRing B] {f : B} :
    IsApproxUnit ((Set.univ : Set B) ×ˢ ({1} : Set (ZMod 2))) (f, 1) ↔ IsUnit f := by
  rw [isApproxUnit_iff]
  constructor
  · rintro ⟨-, ⟨y, -, hyf⟩, -⟩
    exact isUnit_iff_exists_inv'.mpr ⟨y.1, congrArg Prod.fst hyf⟩
  · intro hf
    rcases isUnit_iff_exists_inv.mp hf with ⟨g, hfg⟩
    have hgf : g * f = 1 := mul_comm g f ▸ hfg
    refine ⟨⟨trivial, rfl⟩, ⟨(g, 1), ⟨trivial, rfl⟩, ?_⟩, ⟨(g, 1), ⟨trivial, rfl⟩, ?_⟩⟩
    · exact Prod.ext hgf (mul_one (1 : ZMod 2))
    · exact Prod.ext hfg (mul_one (1 : ZMod 2))

end SliceHelpers

section PixelModel

/-- Intended-domain pixel relator space benchmark on `ZMod 2 × ZMod 2`: under the first-coordinate
probe `Prod.fst`, the two-element subset `R₁ = {(0, 1), (1, 0)}` contains neither `(0, 0)` nor
`(1, 1)` and is closed under neither addition nor multiplication, yet forms an approximate unital
commutative ring in which `I₁ = {(0, 1)}` is strictly contained in `(ofFeature Prod.fst).closure I₁`
and is both an approximate prime ideal and an approximate primary ideal. -/
theorem pixelModel_benchmark :
    (let R₁ : Set (ZMod 2 × ZMod 2) := {(0, 1), (1, 0)}
     let I₁ : Set (ZMod 2 × ZMod 2) := {(0, 1)}
     (0, 0) ∉ R₁ ∧ (1, 1) ∉ R₁ ∧
       (∃ a ∈ R₁, ∃ b ∈ R₁, a + b ∉ R₁) ∧
       (∃ a ∈ R₁, ∃ b ∈ R₁, a * b ∉ R₁) ∧
       I₁ ⊂ (ofFeature Prod.fst).closure I₁ ∧
       IsApproxUnitalCommRing Prod.fst R₁ ∧
       IsApproxPrimeIdeal Prod.fst R₁ I₁ ∧
       IsApproxPrimaryIdeal Prod.fst R₁ I₁) := by
  dsimp only
  let R₁ : Set (ZMod 2 × ZMod 2) := {(0, 1), (1, 0)}
  let I₁ : Set (ZMod 2 × ZMod 2) := {(0, 1)}
  have h00 : ((0 : ZMod 2), (0 : ZMod 2)) ∉ R₁ := by decide
  have h11 : ((1 : ZMod 2), (1 : ZMod 2)) ∉ R₁ := by decide
  have hR₁_univ : (ofFeature Prod.fst).closure R₁ = Set.univ := by
    ext ⟨x, y⟩
    simp only [mem_closure_ofFeature_iff_exists, Set.mem_univ, iff_true]
    fin_cases x
    · exact ⟨(0, 1), Or.inl rfl, rfl⟩
    · exact ⟨(1, 0), Or.inr rfl, rfl⟩
  have hR₁_ring : IsApproxUnitalCommRing Prod.fst R₁ := by
    refine IsApproxUnitalCommRing.of_commRing
      (by rw [hR₁_univ]; trivial)
      (by rw [hR₁_univ]; trivial)
      (fun _ _ _ _ ↦ by rw [hR₁_univ]; trivial)
      ?_
      (fun _ _ _ _ ↦ by rw [hR₁_univ]; trivial)
    rintro a (rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  have hI₁_ssub : I₁ ⊂ (ofFeature Prod.fst).closure I₁ := by
    refine ssubset_iff_subset_not_subset.mpr ⟨subset_closure_ofFeature Prod.fst I₁, fun hsub ↦ ?_⟩
    have h00_mem : ((0 : ZMod 2), (0 : ZMod 2)) ∈ I₁ :=
      hsub (mem_closure_ofFeature_iff_exists.mpr ⟨(0, 1), rfl, rfl⟩)
    exact (by decide : ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1)) h00_mem
  have hI₁_ideal : IsApproxIdeal Prod.fst R₁ I₁ := by
    refine isApproxIdeal_iff.mpr ⟨?_, ⟨(0, 1), rfl⟩, ?_, ?_, ?_⟩
    · rintro x rfl; exact Or.inl rfl
    · rintro a b rfl rfl
      exact mem_closure_ofFeature_iff_exists.mpr ⟨(0, 1), rfl, by decide⟩
    · rintro a rfl; exact by decide
    · rintro r a - rfl
      exact mem_closure_ofFeature_iff_exists.mpr ⟨(0, 1), rfl, (mul_zero r.1).symm⟩
  have hI₁_prime : IsApproxPrimeIdeal Prod.fst R₁ I₁ := by
    refine isApproxPrimeIdeal_iff.mpr ⟨hI₁_ideal, ?_⟩
    rintro a b (rfl | rfl) (rfl | rfl) hab
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases mem_closure_ofFeature_iff_exists.mp hab with ⟨w, rfl, hfst⟩
      exact absurd hfst (by decide)
  refine ⟨h00, h11, ?_, ?_, hI₁_ssub, hR₁_ring, hI₁_prime, hI₁_prime.isApproxPrimaryIdeal⟩
  · exact ⟨(0, 1), Or.inl rfl, (1, 0), Or.inr rfl, by decide⟩
  · exact ⟨(0, 1), Or.inl rfl, (1, 0), Or.inr rfl, by decide⟩

end PixelModel

section ZModFourProdTwoModel

private lemma zmod4_mul_self_zero_or_one :
    ∀ y : ZMod 4, y * y = 0 ∨ y * y = 1 := by decide

private lemma zmodFourProdTwo_isApproxPrimaryIdeal_of_isApproxIdeal
    {O : Set (ZMod 4 × ZMod 2)}
    (hId : IsApproxIdeal (RingHom.fst (ZMod 4) (ZMod 2))
      ((Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))) O) :
    IsApproxPrimaryIdeal (RingHom.fst (ZMod 4) (ZMod 2))
      ((Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))) O := by
  let Φ : ZMod 4 × ZMod 2 →+* ZMod 4 := RingHom.fst (ZMod 4) (ZMod 2)
  let R : Set (ZMod 4 × ZMod 2) := (Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))
  have hO_sat : (ofFeature Φ).closure O ∩ R ⊆ O := by
    rintro ⟨x₁, x₂⟩ ⟨hxU, -, hx₂⟩
    rcases mem_closure_ofFeature_iff_exists.mp hxU with ⟨⟨w₁, w₂⟩, hwO, hwx⟩
    have hw₂ : w₂ = 1 := (hId.subset hwO).2
    have hx₂' : x₂ = 1 := hx₂
    have hfst : w₁ = x₁ := hwx
    subst hw₂ hx₂' hfst
    exact hwO
  have h01_mem : ((0 : ZMod 4), (1 : ZMod 2)) ∈ O := by
    rcases mem_closure_ofFeature_iff_exists.mp (zero_mem_upperApprox_of_isApproxIdeal hId) with
      ⟨⟨w₁, w₂⟩, hwO, hw0⟩
    have hw₁ : w₁ = 0 := hw0
    have hw₂ : w₂ = 1 := (hId.subset hwO).2
    subst hw₁ hw₂
    exact hwO
  refine isApproxPrimaryIdeal_iff.mpr ⟨hId, ?_⟩
  rintro ⟨x, x₂⟩ ⟨y, y₂⟩ hxR hyR hxyU
  have hx₂ : x₂ = 1 := hxR.2
  have hy₂ : y₂ = 1 := hyR.2
  subst hx₂ hy₂
  rcases zmod4_mul_self_zero_or_one y with hy0 | hy1
  · refine Or.inr ⟨1 + 1, ?_⟩
    rw [posPow_add_one, posPow_one, Prod.mk_mul_mk, hy0, mul_one]
    exact h01_mem
  · refine Or.inl (hO_sat ⟨?_, hxR⟩)
    have hmulU : (y, (1 : ZMod 2)) * ((x, 1) * (y, 1)) ∈ (ofFeature Φ).closure O :=
      hId.upperApprox_mul_mem (subset_closure_ofFeature Φ R hyR) hxyU
    have heq : (y, (1 : ZMod 2)) * ((x, 1) * (y, 1)) = (x, 1) := by
      rw [Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one]
      have hfst : y * (x * y) = x := calc
        y * (x * y) = x * (y * y) := by ac_rfl
        _ = x * 1 := by rw [hy1]
        _ = x := mul_one x
      rw [hfst]
    rwa [heq] at hmulU

private lemma zmodFourProdTwo_everyApproxSemiPrimaryIsPrimary :
    EveryApproxSemiPrimaryIsPrimary (RingHom.fst (ZMod 4) (ZMod 2))
      ((Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))) :=
  everyApproxSemiPrimaryIsPrimary_iff.mpr fun _ hO ↦
    zmodFourProdTwo_isApproxPrimaryIdeal_of_isApproxIdeal hO.isApproxIdeal

/-- Joint non-ring benchmark on `ZMod 4 × ZMod 2` under `Φ = RingHom.fst (ZMod 4) (ZMod 2)`:
on `R = Set.univ ×ˢ {1}`, zero does not belong to `R` and no sum of two elements of `R` belongs to
`R`, while `W = {(0, 1)}` is strictly contained in `(ofFeature Φ).closure W`, relatively saturated
in `R`, approximately primary, and not approximately prime; moreover
`EveryApproxSemiPrimaryIsPrimary Φ R` holds and the radical, colon, `1`-absorbing primary, quotient
zero-divisor nilpotency, and quotient semi-primary descent theorems all apply simultaneously to
`(Φ, R, W)`. -/
theorem zmodFourProdTwo_joint_benchmark :
    (let Φ : ZMod 4 × ZMod 2 →+* ZMod 4 := RingHom.fst (ZMod 4) (ZMod 2)
     let R : Set (ZMod 4 × ZMod 2) := (Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))
     let W : Set (ZMod 4 × ZMod 2) := {((0 : ZMod 4), (1 : ZMod 2))}
     (0 : ZMod 4 × ZMod 2) ∉ R ∧
       (∀ a ∈ R, ∀ b ∈ R, a + b ∉ R) ∧
       W ⊂ (ofFeature Φ).closure W ∧
       IsApproxUnitalCommRing Φ R ∧
       (∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R) ∧
       (ofFeature Φ).closure W ∩ R ⊆ W ∧
       IsApproxPrimaryIdeal Φ R W ∧
       ¬ IsApproxPrimeIdeal Φ R W ∧
       EveryApproxSemiPrimaryIsPrimary Φ R ∧
       IsApproxPrimeIdeal Φ R (approxRadical R W) ∧
       IsApproxIdeal Φ R (approxColon R W (2, 1)) ∧
       IsApproxOneAbsorbingPrimaryIdeal Φ R W ∧
       ∃ (hW : IsApproxPrimaryIdeal Φ R W) (hR_univ : (ofFeature Φ).closure R = Set.univ)
         (hΦ_ker : ∀ ⦃x y⦄, x - y ∈ (ofFeature Φ).closure W → Φ x = Φ y),
         let I : Ideal (ZMod 4 × ZMod 2) := upperApproxIdeal Φ hW.isApproxIdeal hR_univ
         let hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y :=
           fun _ _ hxy ↦ hΦ_ker ((mem_upperApproxIdeal_iff Φ hW.isApproxIdeal hR_univ).mp hxy)
         let q : (ZMod 4 × ZMod 2) ⧸ I := Ideal.Quotient.mk I (2, 1)
         q ≠ 0 ∧ q * q = 0 ∧
           IsApproxNilpotent (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R) q ∧
           EveryApproxSemiPrimaryIsPrimary (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R)) := by
  dsimp only
  let Φ : ZMod 4 × ZMod 2 →+* ZMod 4 := RingHom.fst (ZMod 4) (ZMod 2)
  let R : Set (ZMod 4 × ZMod 2) := (Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))
  let W : Set (ZMod 4 × ZMod 2) := {((0 : ZMod 4), (1 : ZMod 2))}
  have hW_eq : W = ({0} : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2)) := by
    ext ⟨a, b⟩
    simp [W]
  rcases prodOne_nonRing_and_approxRing (ZMod 4) with ⟨h0_not_R, hadd_not_R, hR, hR_mul⟩
  have hR_univ : (ofFeature Φ).closure R = Set.univ := prodOne_upperApprox_univ (ZMod 4)
  have hW_ssub : W ⊂ (ofFeature Φ).closure W := by
    rw [hW_eq]
    exact (prodOne_zero_not_mem_and_ssubset (S := ({0} : Set (ZMod 4))) rfl).2
  have hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W := by
    rw [hW_eq]
    exact prodOne_upperApprox_inter_subset ({0} : Set (ZMod 4))
  have hW_ideal : IsApproxIdeal Φ R W := by
    rw [hW_eq]
    exact prodOne_isApproxIdeal_of_closure (S := ({0} : Set (ZMod 4))) rfl
      (by rintro _ _ rfl rfl; exact add_zero 0)
      (by rintro _ rfl; exact neg_zero)
      (by rintro r _ rfl; exact mul_zero r)
  have hSP : EveryApproxSemiPrimaryIsPrimary Φ R :=
    zmodFourProdTwo_everyApproxSemiPrimaryIsPrimary
  have hW_prim : IsApproxPrimaryIdeal Φ R W :=
    zmodFourProdTwo_isApproxPrimaryIdeal_of_isApproxIdeal hW_ideal
  have hW_not_prime : ¬ IsApproxPrimeIdeal Φ R W := by
    intro hp
    have h21R : ((2 : ZMod 4), (1 : ZMod 2)) ∈ R := ⟨trivial, rfl⟩
    have hmulU : ((2 : ZMod 4), (1 : ZMod 2)) * (2, 1) ∈ (ofFeature Φ).closure W := by
      have hprod : ((2 : ZMod 4), (1 : ZMod 2)) * (2, 1) = (0, 1) := by decide
      rw [hprod]
      exact subset_closure_ofFeature Φ W rfl
    rcases hp.mem_or_mem h21R h21R hmulU with h2W | h2W <;>
      exact (by decide : ((2 : ZMod 4), (1 : ZMod 2)) ≠ (0, 1)) h2W
  have hΦ_ker : ∀ ⦃x y : ZMod 4 × ZMod 2⦄, x - y ∈ (ofFeature Φ).closure W → Φ x = Φ y := by
    intro x y hxy
    rcases mem_closure_ofFeature_iff_exists.mp hxy with ⟨w, rfl, hwx⟩
    have hsub0 : Φ x - Φ y = 0 := by
      rw [← map_sub, ← hwx]
      rfl
    exact sub_eq_zero.mp hsub0
  let I : Ideal (ZMod 4 × ZMod 2) := upperApproxIdeal Φ hW_prim.isApproxIdeal hR_univ
  let hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y :=
    fun _ _ hxy ↦ hΦ_ker ((mem_upperApproxIdeal_iff Φ hW_prim.isApproxIdeal hR_univ).mp hxy)
  let q : (ZMod 4 × ZMod 2) ⧸ I := Ideal.Quotient.mk I (2, 1)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hmemI : ((2 : ZMod 4), (1 : ZMod 2)) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hq0
    have hmemU : ((2 : ZMod 4), (1 : ZMod 2)) ∈ (ofFeature Φ).closure W :=
      (mem_upperApproxIdeal_iff Φ hW_prim.isApproxIdeal hR_univ).mp hmemI
    rcases mem_closure_ofFeature_iff_exists.mp hmemU with ⟨w, rfl, hw⟩
    exact (by decide : (0 : ZMod 4) ≠ 2) hw
  have hqq_zero : q * q = 0 := by
    change Ideal.Quotient.mk I (2, 1) * Ideal.Quotient.mk I (2, 1) = 0
    rw [← map_mul]
    have hprod : ((2 : ZMod 4), (1 : ZMod 2)) * (2, 1) = (0, 1) := by decide
    rw [hprod]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((mem_upperApproxIdeal_iff Φ hW_prim.isApproxIdeal hR_univ).mpr
        (subset_closure_ofFeature Φ W rfl))
  have hqR : q ∈ Ideal.Quotient.mk I '' R := ⟨(2, 1), ⟨trivial, rfl⟩, rfl⟩
  have hq_nilp : IsApproxNilpotent (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R) q :=
    hW_prim.isApproxNilpotent_quotient_of_zeroDivisor
      (coe_upperApproxIdeal Φ hW_prim.isApproxIdeal hR_univ) hΦ hqR hqR hq_ne hqq_zero
  have hquot_SP : EveryApproxSemiPrimaryIsPrimary (quotientProbe I Φ hΦ)
      (Ideal.Quotient.mk I '' R) :=
    hSP.quotient_upperApproxIdeal Φ hR.isApproxCommRing hR_mul hR_univ
      hW_prim.isApproxIdeal hΦ_ker
  exact ⟨h0_not_R, hadd_not_R, hW_ssub, hR, hR_mul, hW_sat, hW_prim, hW_not_prime, hSP,
    hW_prim.isApproxPrimeIdeal_approxRadical hR.isApproxCommRing,
    hW_prim.isApproxIdeal.isApproxIdeal_approxColon hR.isApproxCommRing hR_mul hW_sat
      (⟨trivial, rfl⟩ : ((2 : ZMod 4), (1 : ZMod 2)) ∈ R),
    hW_prim.isApproxOneAbsorbingPrimaryIdeal hR_mul,
    hW_prim, hR_univ, hΦ_ker, hq_ne, hqq_zero, hq_nilp, hquot_SP⟩

end ZModFourProdTwoModel

section PowerSeriesModel

private lemma zmod4_eq_zero_or_two_or_mul_self_one :
    ∀ c : ZMod 4, c = 0 ∨ c = 2 ∨ c * c = 1 := by decide

private lemma zmod4_two_mul_ne_one :
    ∀ u : ZMod 4, (2 : ZMod 4) * u ≠ 1 := by decide

private lemma mul_eq_zero_of_not_isUnit_zmod4 {c d : ZMod 4}
    (hc : ¬ IsUnit c) (hd : ¬ IsUnit d) : c * d = 0 := by
  have hc' : c = 0 ∨ c = 2 := by
    rcases zmod4_eq_zero_or_two_or_mul_self_one c with h0 | h2 | h1
    · exact Or.inl h0
    · exact Or.inr h2
    · exact False.elim (hc (isUnit_iff_exists_inv.mpr ⟨c, h1⟩))
  have hd' : d = 0 ∨ d = 2 := by
    rcases zmod4_eq_zero_or_two_or_mul_self_one d with h0 | h2 | h1
    · exact Or.inl h0
    · exact Or.inr h2
    · exact False.elim (hd (isUnit_iff_exists_inv.mpr ⟨d, h1⟩))
  rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> decide

private lemma zmod4_eq_two_mul_ite_of_castHom_eq_zero :
    ∀ c : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) c = 0 →
      c = 2 * if c = 0 then 0 else 1 := by decide

private lemma mul_self_eq_zero_of_map_zmod2_eq_zero {h : PowerSeries (ZMod 4)}
    (hh : PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) h = 0) :
    h * h = 0 := by
  let u : PowerSeries (ZMod 4) :=
    PowerSeries.mk fun n ↦ if PowerSeries.coeff n h = 0 then 0 else 1
  have h_eq : h = PowerSeries.C 2 * u := by
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    have hcoeff : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (PowerSeries.coeff n h) = 0 := by
      simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hh
    exact zmod4_eq_two_mul_ite_of_castHom_eq_zero (PowerSeries.coeff n h) hcoeff
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  rw [h_eq, mul_mul_mul_comm, ← map_mul, h22, map_zero, zero_mul]

private lemma powerSeriesModel_isApproxOneAbsorbingPrimaryIdeal :
    let A := PowerSeries (ZMod 4)
    let π : A →+* PowerSeries (ZMod 2) :=
      PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
    let Φ : A × ZMod 2 →+* A := RingHom.fst A (ZMod 2)
    let R : Set (A × ZMod 2) := (Set.univ : Set A) ×ˢ ({1} : Set (ZMod 2))
    let Q₀ : Set A := {f : A | PowerSeries.constantCoeff f = 0 ∧ π f = 0}
    IsApproxOneAbsorbingPrimaryIdeal Φ R (Q₀ ×ˢ ({1} : Set (ZMod 2))) := by
  intro A π Φ R Q₀
  have hId : IsApproxIdeal Φ R (Q₀ ×ˢ ({1} : Set (ZMod 2))) := by
    refine prodOne_isApproxIdeal_of_closure (S := Q₀) ⟨map_zero _, map_zero _⟩ ?_ ?_ ?_
    · rintro x y ⟨hx0, hxπ⟩ ⟨hy0, hyπ⟩
      exact ⟨by rw [map_add, hx0, hy0, add_zero], by rw [map_add, hxπ, hyπ, add_zero]⟩
    · rintro x ⟨hx0, hxπ⟩
      exact ⟨by rw [map_neg, hx0, neg_zero], by rw [map_neg, hxπ, neg_zero]⟩
    · rintro r x ⟨hx0, hxπ⟩
      exact ⟨by rw [map_mul, hx0, mul_zero], by rw [map_mul, hxπ, mul_zero]⟩
  have hQ_sat : (ofFeature Φ).closure (Q₀ ×ˢ ({1} : Set (ZMod 2))) ∩ R ⊆
      Q₀ ×ˢ ({1} : Set (ZMod 2)) :=
    prodOne_upperApprox_inter_subset Q₀
  have hNZD_base : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  refine isApproxOneAbsorbingPrimaryIdeal_iff.mpr ⟨hId, ?_⟩
  rintro ⟨f, f₂⟩ ⟨g, g₂⟩ ⟨h, h₂⟩ hfR hnf hgR hng hhR _ hfghU
  have hf₂ : f₂ = 1 := hfR.2
  have hg₂ : g₂ = 1 := hgR.2
  have hh₂ : h₂ = 1 := hhR.2
  subst hf₂ hg₂ hh₂
  have hf_nu : ¬ IsUnit (PowerSeries.constantCoeff f) := fun huf ↦
    hnf (prodOne_isApproxUnit_iff.mpr (PowerSeries.isUnit_iff_constantCoeff.mpr huf))
  have hg_nu : ¬ IsUnit (PowerSeries.constantCoeff g) := fun hug ↦
    hng (prodOne_isApproxUnit_iff.mpr (PowerSeries.isUnit_iff_constantCoeff.mpr hug))
  have hfgh_mem : (f * g * h, (1 : ZMod 2)) ∈ Q₀ ×ˢ ({1} : Set (ZMod 2)) := by
    have hfghU' : (f * g * h, (1 : ZMod 2)) ∈
        (ofFeature Φ).closure (Q₀ ×ˢ ({1} : Set (ZMod 2))) := by
      simpa only [Prod.mk_mul_mk, mul_one] using hfghU
    exact hQ_sat ⟨hfghU', trivial, rfl⟩
  have hπ_prod : π f * π g * π h = 0 := by
    simpa only [map_mul] using hfgh_mem.1.2
  rcases mul_eq_zero.mp hπ_prod with hπ_fg | hπ_h
  · refine Or.inl ?_
    rw [Prod.mk_mul_mk, mul_one]
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · rw [map_mul]
      exact mul_eq_zero_of_not_isUnit_zmod4 hf_nu hg_nu
    · rwa [map_mul]
  · refine Or.inr (mem_approxRadical_iff.mpr ⟨hhR, 1 + 1, ?_⟩)
    rw [posPow_add_one, posPow_one, Prod.mk_mul_mk, mul_one,
      mul_self_eq_zero_of_map_zmod2_eq_zero hπ_h]
    exact ⟨⟨map_zero _, map_zero _⟩, rfl⟩

/-- Joint non-ring formal power-series benchmark on `PowerSeries (ZMod 4) × ZMod 2`: on the slice
`R = Set.univ ×ˢ {1}` under `Φ = RingHom.fst (PowerSeries (ZMod 4)) (ZMod 2)`, the subset
`Q = Q₀ ×ˢ {1}` where `Q₀ = {f | constantCoeff f = 0 ∧ π f = 0}` contains neither `0` nor its full
upper approximation, is relatively saturated in `R`, and is an approximate `1`-absorbing primary
ideal that is not an approximate primary ideal, witnessing primality of `approxRadical R Q`,
semi-primarity of `Q`, and approximate irreducibility of `(2, 1)` in `R`. -/
theorem powerSeriesModel_joint_benchmark :
    (let A := PowerSeries (ZMod 4)
     let π : A →+* PowerSeries (ZMod 2) :=
       PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
     let Φ : A × ZMod 2 →+* A := RingHom.fst A (ZMod 2)
     let R : Set (A × ZMod 2) := (Set.univ : Set A) ×ˢ ({1} : Set (ZMod 2))
     let Q₀ : Set A := {f : A | PowerSeries.constantCoeff f = 0 ∧ π f = 0}
     let Q : Set (A × ZMod 2) := Q₀ ×ˢ ({1} : Set (ZMod 2))
     (0 : A × ZMod 2) ∉ R ∧
       (∀ x ∈ R, ∀ y ∈ R, x + y ∉ R) ∧
       (0 : A × ZMod 2) ∉ Q ∧
       Q ⊂ (ofFeature Φ).closure Q ∧
       IsApproxUnitalCommRing Φ R ∧
       (∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R) ∧
       (ofFeature Φ).closure Q ∩ R ⊆ Q ∧
       IsApproxOneAbsorbingPrimaryIdeal Φ R Q ∧
       ¬ IsApproxPrimaryIdeal Φ R Q ∧
       IsApproxPrimeIdeal Φ R (approxRadical R Q) ∧
       IsApproxSemiPrimaryIdeal Φ R Q ∧
       IsApproxIrreducible Φ R ((2 : A), (1 : ZMod 2)) ∧
       (∃ a ∈ R, ∃ b ∈ R, ¬ IsApproxUnit R a ∧ ¬ IsApproxUnit R b ∧
         a * b ∈ (ofFeature Φ).closure Q ∧ a ∉ Q ∧ b ∉ approxRadical R Q ∧
         IsApproxIrreducible Φ R a)) := by
  dsimp only
  let A := PowerSeries (ZMod 4)
  let π : A →+* PowerSeries (ZMod 2) :=
    PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  let Φ : A × ZMod 2 →+* A := RingHom.fst A (ZMod 2)
  let R : Set (A × ZMod 2) := (Set.univ : Set A) ×ˢ ({1} : Set (ZMod 2))
  let Q₀ : Set A := {f : A | PowerSeries.constantCoeff f = 0 ∧ π f = 0}
  let Q : Set (A × ZMod 2) := Q₀ ×ˢ ({1} : Set (ZMod 2))
  rcases prodOne_nonRing_and_approxRing A with ⟨h0_not_R, hadd_not_R, hR, hR_mul⟩
  rcases prodOne_zero_not_mem_and_ssubset (S := Q₀) ⟨map_zero _, map_zero _⟩ with
    ⟨h0_not_Q, hQ_ssub⟩
  have hQ_sat : (ofFeature Φ).closure Q ∩ R ⊆ Q := prodOne_upperApprox_inter_subset Q₀
  have hQ : IsApproxOneAbsorbingPrimaryIdeal Φ R Q :=
    powerSeriesModel_isApproxOneAbsorbingPrimaryIdeal
  let a : A × ZMod 2 := ((2 : A), (1 : ZMod 2))
  let b : A × ZMod 2 := (PowerSeries.X, (1 : ZMod 2))
  have ha : a ∈ R := ⟨trivial, rfl⟩
  have hb : b ∈ R := ⟨trivial, rfl⟩
  have hna : ¬ IsApproxUnit R a := by
    intro hua
    have hu2 : IsUnit (PowerSeries.constantCoeff (2 : A)) :=
      PowerSeries.isUnit_iff_constantCoeff.mp (prodOne_isApproxUnit_iff.mp hua)
    rw [map_ofNat] at hu2
    rcases isUnit_iff_exists_inv.mp hu2 with ⟨u, hu⟩
    exact zmod4_two_mul_ne_one u hu
  have hnb : ¬ IsApproxUnit R b := by
    intro hub
    have huX : IsUnit (PowerSeries.constantCoeff (PowerSeries.X : A)) :=
      PowerSeries.isUnit_iff_constantCoeff.mp (prodOne_isApproxUnit_iff.mp hub)
    rw [PowerSeries.constantCoeff_X] at huX
    rcases isUnit_iff_exists_inv.mp huX with ⟨u, hu⟩
    rw [zero_mul] at hu
    exact (by decide : (0 : ZMod 4) ≠ 1) hu
  have hab : a * b ∈ (ofFeature Φ).closure Q := by
    apply subset_closure_ofFeature Φ Q
    change ((2 : A), (1 : ZMod 2)) * (PowerSeries.X, 1) ∈ Q
    rw [Prod.mk_mul_mk, mul_one]
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
    · have hπ2 : π (2 : A) = 0 := by
        rw [← map_ofNat PowerSeries.C 2, PowerSeries.map_C]
        have hc2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by decide
        rw [hc2, map_zero]
      rw [map_mul, hπ2, zero_mul]
  have haQ : a ∉ Q := by
    intro ha_mem
    have hc0 : PowerSeries.constantCoeff (2 : A) = 0 := ha_mem.1.1
    rw [map_ofNat] at hc0
    exact (by decide : (2 : ZMod 4) ≠ 0) hc0
  have hbRad : b ∉ approxRadical R Q := by
    intro hb_mem
    rcases mem_approxRadical_iff.mp hb_mem with ⟨-, n, hbnQ⟩
    change posPow ((PowerSeries.X : A), (1 : ZMod 2)) n ∈ Q at hbnQ
    rw [posPow_prod, posPow_eq_pow] at hbnQ
    have hπXn : π ((PowerSeries.X : A) ^ (n : ℕ)) = 0 := hbnQ.1.2
    rw [map_pow, PowerSeries.map_X] at hπXn
    have hcoeff1 :
        PowerSeries.coeff (n : ℕ) ((PowerSeries.X : PowerSeries (ZMod 2)) ^ (n : ℕ)) = 0 := by
      rw [hπXn, map_zero]
    rw [PowerSeries.coeff_X_pow_self] at hcoeff1
    exact one_ne_zero hcoeff1
  have hnp : ¬ IsApproxPrimaryIdeal Φ R Q := by
    intro hp
    rcases hp.mem_or_exists_posPow_mem ha hb hab with ha_in | ⟨n, hbn_in⟩
    · exact haQ ha_in
    · exact hbRad (mem_approxRadical_iff.mpr ⟨hb, n, hbn_in⟩)
  exact ⟨h0_not_R, hadd_not_R, h0_not_Q, hQ_ssub, hR, hR_mul, hQ_sat, hQ, hnp,
    hQ.isApproxPrimeIdeal_approxRadical Φ hR.isApproxCommRing hQ_sat,
    hQ.isApproxSemiPrimaryIdeal Φ hR.isApproxCommRing hQ_sat,
    hQ.isApproxIrreducible_of_mul_mem_upperApprox ha hna hb hnb hab haQ hbRad,
    hQ.exists_isApproxIrreducible_of_not_isApproxPrimaryIdeal Φ hnp hQ_sat⟩

end PowerSeriesModel

section CompanionBenchmarks

private lemma zmod3_units_mul_closed :
    ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide

private lemma zmod3_units_neg_closed :
    ∀ a : ZMod 3, a ≠ 0 → -a ≠ 0 := by decide

private lemma zmod3Prod2_probe_eq_zero_iff (p : ZMod 3 × ZMod 2) :
    (if p = (0, 0) then (0 : ZMod 3) else if p.1 = 0 then 1 else p.1) = 0 ↔ p = (0, 0) := by
  rcases p with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

private lemma prodOne_lift_isApproxPrimaryIdeal
    {Y_prod : Type*} (Φ_prod : (ZMod 4 × ZMod 2) × ZMod 2 → Y_prod)
    (hΦ_iff : ∀ p q : (ZMod 4 × ZMod 2) × ZMod 2, Φ_prod p = Φ_prod q ↔ p.1.1 = q.1.1)
    {W : Set (ZMod 4 × ZMod 2)}
    (hW : IsApproxPrimaryIdeal (RingHom.fst (ZMod 4) (ZMod 2))
      ((Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))) W) :
    IsApproxPrimaryIdeal Φ_prod
      (((Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))) ×ˢ ({1} : Set (ZMod 2)))
      (W ×ˢ ({1} : Set (ZMod 2))) := by
  let Φ : ZMod 4 × ZMod 2 →+* ZMod 4 := RingHom.fst (ZMod 4) (ZMod 2)
  have hmem_iff :
      ∀ p : (ZMod 4 × ZMod 2) × ZMod 2,
        p ∈ (ofFeature Φ_prod).closure (W ×ˢ ({1} : Set (ZMod 2))) ↔
          p.1 ∈ (ofFeature Φ).closure W := by
    intro p
    rw [mem_closure_ofFeature_iff_exists, mem_closure_ofFeature_iff_exists]
    constructor
    · rintro ⟨⟨w₁, _⟩, ⟨hw₁, -⟩, h⟩
      exact ⟨w₁, hw₁, (hΦ_iff _ _).mp h⟩
    · rintro ⟨w₁, hw₁, h⟩
      exact ⟨(w₁, 1), ⟨hw₁, rfl⟩, (hΦ_iff _ _).mpr h⟩
  refine isApproxPrimaryIdeal_iff.mpr ⟨?_, ?_⟩
  · refine isApproxIdeal_iff.mpr
      ⟨Set.prod_mono hW.isApproxIdeal.subset Set.Subset.rfl,
        hW.isApproxIdeal.nonempty.prod ⟨1, rfl⟩, ?_, ?_, ?_⟩
    · rintro a b ⟨haW, -⟩ ⟨hbW, -⟩
      exact (hmem_iff (a + b)).mpr (hW.isApproxIdeal.add_mem_upperApprox haW hbW)
    · rintro ⟨a₁, a₂⟩ ⟨haW, ha₂⟩
      have ha₂' : a₂ = 1 := ha₂
      subst ha₂'
      exact ⟨hW.isApproxIdeal.neg_mem haW, neg_one_eq_one_zmod2⟩
    · rintro r a ⟨hrR, -⟩ ⟨haW, -⟩
      exact (hmem_iff (r * a)).mpr (hW.isApproxIdeal.mul_mem_upperApprox hrR haW)
  · rintro a b ⟨haR, ha₂⟩ ⟨hbR, hb₂⟩ hab
    rcases hW.mem_or_exists_posPow_mem haR hbR ((hmem_iff (a * b)).mp hab) with
      haW | ⟨n, hbnW⟩
    · exact Or.inl ⟨haW, ha₂⟩
    · refine Or.inr ⟨n, ?_⟩
      have hb₂' : b.2 = 1 := hb₂
      have h1 : posPow b.2 n = 1 := by rw [hb₂', posPow_eq_pow, one_pow]
      rw [show b = (b.1, b.2) from rfl, posPow_prod]
      exact ⟨hbnW, h1⟩

/-- Companion non-ring benchmark instantiating `IsApproxIntegralDomain`,
`isApproxIntegralDomain_iff_zero_isApproxPrimeIdeal`, `IsApproxPPrimaryIdeal`,
`approxRadical_iInter_of_sat`, `isApproxPPrimaryIdeal_iInter_of_sat`, `approxColon_iInter`,
`isApproxPPrimaryIdeal_of_subset_approxRadical`, `IsApproxPrimaryIdeal.of_prod`, and
`IsApproxPrimaryIdeal.of_prod_prodMap` on non-ring subsets with `0 ∉ R`, `a + b ∉ R`, and
`W ⊂ (ofFeature Φ).closure W`. -/
theorem zmodFourProdTwo_constProbe_inter_and_prod_benchmark :
    (let Φ₃ : ZMod 3 × ZMod 2 → Unit := fun _ ↦ ()
     let R₃ : Set (ZMod 3 × ZMod 2) := {p : ZMod 3 × ZMod 2 | p.1 ≠ 0 ∧ p.2 = 1}
     let Φ₀ : ZMod 3 × ZMod 2 → ZMod 3 :=
       fun p ↦ if p = (0, 0) then 0 else if p.1 = 0 then 1 else p.1
     let R₀ : Set (ZMod 3 × ZMod 2) := {(0, 0), (1, 1), (2, 1)}
     let Φ : ZMod 4 × ZMod 2 →+* ZMod 4 := RingHom.fst (ZMod 4) (ZMod 2)
     let R : Set (ZMod 4 × ZMod 2) := (Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))
     let W₀ : Set (ZMod 4 × ZMod 2) := {((0 : ZMod 4), (1 : ZMod 2))}
     let W₁ : Set (ZMod 4 × ZMod 2) := {((0 : ZMod 4), (1 : ZMod 2)), ((2 : ZMod 4), (1 : ZMod 2))}
     let P : Set (ZMod 4 × ZMod 2) := approxRadical R W₀
     let fam : Fin 2 → Set (ZMod 4 × ZMod 2) := ![W₀, W₁]
     (0 : ZMod 3 × ZMod 2) ∉ R₃ ∧ (∃ a ∈ R₃, ∃ b ∈ R₃, a + b ∉ R₃) ∧
       R₃ ⊂ (ofFeature Φ₃).closure R₃ ∧ IsApproxIntegralDomain Φ₃ R₃ ∧
       (∃ a ∈ R₀, ∃ b ∈ R₀, a + b ∉ R₀) ∧
       (IsApproxIntegralDomain Φ₀ R₀ ↔ IsApproxPrimeIdeal Φ₀ R₀ {0}) ∧
       (0 : ZMod 4 × ZMod 2) ∉ R ∧ (∃ a ∈ R, ∃ b ∈ R, a + b ∉ R) ∧
       W₀ ⊂ (ofFeature Φ).closure W₀ ∧ IsApproxPPrimaryIdeal Φ R P W₀ ∧
       approxRadical R (⋂ i, fam i) = ⋂ i, approxRadical R (fam i) ∧
       IsApproxPPrimaryIdeal Φ R P (⋂ i, fam i) ∧
       approxColon R (⋂ i, fam i) (2, 1) = ⋂ i, approxColon R (fam i) (2, 1) ∧
       IsApproxPPrimaryIdeal Φ R (approxRadical R W₀) W₁ ∧
       W₁ ⊂ (ofFeature (Prod.fst : ZMod 4 × ZMod 2 → ZMod 4)).closure W₁ ∧
       IsApproxPrimaryIdeal Φ R W₀ ∧
       IsApproxPrimaryIdeal (Prod.fst : ZMod 4 × ZMod 2 → ZMod 4) R W₁) := by
  dsimp only
  let Φ₃ : ZMod 3 × ZMod 2 → Unit := fun _ ↦ ()
  let R₃ : Set (ZMod 3 × ZMod 2) := {p : ZMod 3 × ZMod 2 | p.1 ≠ 0 ∧ p.2 = 1}
  let Φ₀ : ZMod 3 × ZMod 2 → ZMod 3 :=
    fun p ↦ if p = (0, 0) then 0 else if p.1 = 0 then 1 else p.1
  let R₀ : Set (ZMod 3 × ZMod 2) := {(0, 0), (1, 1), (2, 1)}
  have hR₃_univ : (ofFeature Φ₃).closure R₃ = Set.univ := by
    ext ⟨_, _⟩
    simp only [mem_closure_ofFeature_iff_exists, Set.mem_univ, iff_true]
    exact ⟨((1 : ZMod 3), (1 : ZMod 2)), ⟨by decide, rfl⟩, trivial⟩
  have hR₃_ssub : R₃ ⊂ (ofFeature Φ₃).closure R₃ := by
    rw [hR₃_univ]
    refine ssubset_iff_subset_not_subset.mpr ⟨Set.subset_univ R₃, fun hsub ↦ ?_⟩
    exact absurd (hsub trivial : ((0 : ZMod 3), (0 : ZMod 2)) ∈ R₃).1 (by decide)
  have hR₃_id : IsApproxIntegralDomain Φ₃ R₃ := by
    refine isApproxIntegralDomain_iff.mpr ⟨?_, ?_⟩
    · refine IsApproxCommRing.of_commRing (by rw [hR₃_univ]; trivial)
        (fun _ _ _ _ ↦ by rw [hR₃_univ]; trivial)
        (fun ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ↦ ⟨zmod3_units_neg_closed a₁ ha₁, ha₂ ▸ neg_one_eq_one_zmod2⟩)
        (fun _ _ _ _ ↦ by rw [hR₃_univ]; trivial)
    · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨ha₁, -⟩ ⟨hb₁, -⟩ _ hab
      exact False.elim (zmod3_units_mul_closed a₁ b₁ ha₁ hb₁ (congrArg Prod.fst hab))
  have hR₀_univ : (ofFeature Φ₀).closure R₀ = Set.univ := by
    ext ⟨x, y⟩
    simp only [mem_closure_ofFeature_iff_exists, Set.mem_univ, iff_true]
    fin_cases x <;> fin_cases y
    · exact ⟨(0, 0), Or.inl rfl, by decide⟩
    · exact ⟨(1, 1), Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨(1, 1), Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨(1, 1), Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨(2, 1), Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨(2, 1), Or.inr (Or.inr rfl), by decide⟩
  have hR₀_comm : IsApproxCommRing Φ₀ R₀ := by
    refine IsApproxCommRing.of_commRing (by rw [hR₀_univ]; trivial)
      (fun _ _ _ _ ↦ by rw [hR₀_univ]; trivial) ?_ (fun _ _ _ _ ↦ by rw [hR₀_univ]; trivial)
    rintro x (rfl | rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inr (by decide))
    · exact Or.inr (Or.inl (by decide))
  have h0_closure : (ofFeature Φ₀).closure ({0} : Set (ZMod 3 × ZMod 2)) = {0} := by
    ext p
    simp only [mem_closure_ofFeature_iff_exists, Set.mem_singleton_iff, exists_eq_left]
    have hr0 : Φ₀ (0 : ZMod 3 × ZMod 2) = 0 := by decide
    rw [hr0, eq_comm]
    exact zmod3Prod2_probe_eq_zero_iff p
  let Φ : ZMod 4 × ZMod 2 →+* ZMod 4 := RingHom.fst (ZMod 4) (ZMod 2)
  let R : Set (ZMod 4 × ZMod 2) := (Set.univ : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2))
  let W₀ : Set (ZMod 4 × ZMod 2) := {((0 : ZMod 4), (1 : ZMod 2))}
  let W₁ : Set (ZMod 4 × ZMod 2) := {((0 : ZMod 4), (1 : ZMod 2)), ((2 : ZMod 4), (1 : ZMod 2))}
  let P : Set (ZMod 4 × ZMod 2) := approxRadical R W₀
  let fam : Fin 2 → Set (ZMod 4 × ZMod 2) := ![W₀, W₁]
  rcases prodOne_nonRing_and_approxRing (ZMod 4) with ⟨h0_not_R, hadd_not_R, hR, hR_mul⟩
  have hW₀_eq : W₀ = ({0} : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2)) := by ext ⟨a, b⟩; simp [W₀]
  have hW₁_eq : W₁ = ({0, 2} : Set (ZMod 4)) ×ˢ ({1} : Set (ZMod 2)) := by
    ext ⟨a, b⟩; simp [W₁]; tauto
  have hW₀_ssub : W₀ ⊂ (ofFeature Φ).closure W₀ :=
    hW₀_eq ▸ (prodOne_zero_not_mem_and_ssubset (S := ({0} : Set (ZMod 4))) rfl).2
  have hW₁_ssub : W₁ ⊂ (ofFeature (Prod.fst : ZMod 4 × ZMod 2 → ZMod 4)).closure W₁ :=
    hW₁_eq ▸ (prodOne_zero_not_mem_and_ssubset (S := ({0, 2} : Set (ZMod 4))) (Or.inl rfl)).2
  have hW₀_sat : (ofFeature Φ).closure W₀ ∩ R ⊆ W₀ :=
    hW₀_eq ▸ prodOne_upperApprox_inter_subset ({0} : Set (ZMod 4))
  have hW₁_sat : (ofFeature Φ).closure W₁ ∩ R ⊆ W₁ :=
    hW₁_eq ▸ prodOne_upperApprox_inter_subset ({0, 2} : Set (ZMod 4))
  have hW₀_ideal : IsApproxIdeal Φ R W₀ :=
    hW₀_eq ▸ prodOne_isApproxIdeal_of_closure (S := ({0} : Set (ZMod 4))) rfl
      (by rintro _ _ rfl rfl; exact add_zero 0) (by rintro _ rfl; exact neg_zero)
      (by rintro r _ rfl; exact mul_zero r)
  have hW₁_ideal : IsApproxIdeal Φ R W₁ :=
    hW₁_eq ▸ prodOne_isApproxIdeal_of_closure (S := ({0, 2} : Set (ZMod 4))) (Or.inl rfl)
      (by rintro a b (rfl | rfl) (rfl | rfl) <;> decide) (by rintro a (rfl | rfl) <;> decide)
      (by intro r x hx; rcases hx with rfl | rfl <;> revert r <;> decide)
  have hW₀_prim : IsApproxPrimaryIdeal Φ R W₀ :=
    zmodFourProdTwo_isApproxPrimaryIdeal_of_isApproxIdeal hW₀_ideal
  have hP_prime : IsApproxPrimeIdeal Φ R P :=
    hW₀_prim.isApproxPrimeIdeal_approxRadical hR.isApproxCommRing
  have hP₀ : IsApproxPPrimaryIdeal Φ R P W₀ :=
    isApproxPPrimaryIdeal_iff.mpr ⟨hW₀_prim, hP_prime, rfl⟩
  have hW₀_sub_W₁ : W₀ ⊆ W₁ := by rintro x rfl; exact Or.inl rfl
  have hW₁_sub_P : W₁ ⊆ P := by
    rintro x (rfl | rfl)
    · exact subset_approxRadical hW₀_ideal.subset rfl
    · refine mem_approxRadical_iff.mpr ⟨⟨trivial, rfl⟩, 1 + 1, ?_⟩
      rw [posPow_add_one, posPow_one]
      have hprod : ((2 : ZMod 4), (1 : ZMod 2)) * (2, 1) = (0, 1) := by decide
      exact hprod ▸ rfl
  have hP₁ : IsApproxPPrimaryIdeal Φ R P W₁ := by
    have hW₁_prim := isApproxPPrimaryIdeal_of_subset_approxRadical
      zmodFourProdTwo_everyApproxSemiPrimaryIsPrimary hP₀ hW₁_ideal hW₀_sub_W₁ hW₁_sub_P
    exact isApproxPPrimaryIdeal_iff.mpr
      ⟨hW₁_prim.isApproxPrimaryIdeal, hP_prime, hW₁_prim.approxRadical_eq⟩
  have hfam_ideal : ∀ i, IsApproxIdeal Φ R (fam i) := fun i ↦ by
    fin_cases i; exacts [hW₀_ideal, hW₁_ideal]
  have hfam_sat : ∀ i, (ofFeature Φ).closure (fam i) ∩ R ⊆ fam i := fun i ↦ by
    fin_cases i; exacts [hW₀_sat, hW₁_sat]
  have hfam_pprim : ∀ i, IsApproxPPrimaryIdeal Φ R P (fam i) := fun i ↦ by
    fin_cases i; exacts [hP₀, hP₁]
  have hinter_eq : (⋂ i, fam i) = W₀ := by
    ext x
    simp only [Set.mem_iInter, Fin.forall_fin_two, fam, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hW₀_sub_W₁ hx⟩⟩
  have hUpper_inter : (ofFeature Φ).closure (⋂ i, fam i) = ⋂ i, (ofFeature Φ).closure (fam i) := by
    apply Set.Subset.antisymm
    · exact Set.subset_iInter fun i ↦ closure_ofFeature_mono Φ (Set.iInter_subset fam i)
    · intro x hx; rw [hinter_eq]
      exact (Set.mem_iInter.mp hx 0 : x ∈ (ofFeature Φ).closure W₀)
  have hR₂_grp : IsApproxMulGroupoid (fun _ : ZMod 2 ↦ ()) ({1} : Set (ZMod 2)) := by
    rw [isApproxMulGroupoid_iff]
    intro a b ha hb; have ha' : a = 1 := ha; have hb' : b = 1 := hb; subst ha' hb'
    exact subset_closure_ofFeature _ _ (by decide)
  have hUpper_prod :
      (ofFeature (fun p : (ZMod 4 × ZMod 2) × ZMod 2 ↦ p.1.1)).closure
          (W₀ ×ˢ ({1} : Set (ZMod 2))) =
        (ofFeature Φ).closure W₀ ×ˢ
          (ofFeature (fun _ : ZMod 2 ↦ ())).closure ({1} : Set (ZMod 2)) := by
    ext ⟨⟨x₁, x₂⟩, x₃⟩
    simp only [mem_closure_ofFeature_iff_exists, Set.mem_prod]
    exact ⟨fun ⟨⟨a, _⟩, ⟨ha, _⟩, hax⟩ ↦ ⟨⟨a, ha, hax⟩, ⟨1, rfl, trivial⟩⟩,
      fun ⟨⟨a, ha, hax⟩, _⟩ ↦ ⟨(a, 1), ⟨ha, rfl⟩, hax⟩⟩
  have hM₀ :
      IsApproxPrimaryIdeal (fun p : (ZMod 4 × ZMod 2) × ZMod 2 ↦ p.1.1)
        (R ×ˢ ({1} : Set (ZMod 2))) (W₀ ×ˢ ({1} : Set (ZMod 2))) :=
    prodOne_lift_isApproxPrimaryIdeal _ (fun _ _ ↦ Iff.rfl) hW₀_prim
  have hM₁ :
      IsApproxPrimaryIdeal
        (Prod.map (Prod.fst : ZMod 4 × ZMod 2 → ZMod 4) (fun _ : ZMod 2 ↦ ()))
        (R ×ˢ ({1} : Set (ZMod 2))) (W₁ ×ˢ ({1} : Set (ZMod 2))) :=
    prodOne_lift_isApproxPrimaryIdeal
      (Prod.map (Prod.fst : ZMod 4 × ZMod 2 → ZMod 4) (fun _ : ZMod 2 ↦ ()))
      (fun _ _ ↦ ⟨fun h ↦ congrArg (Prod.fst : ZMod 4 × Unit → ZMod 4) h, fun h ↦ Prod.ext h rfl⟩)
      hP₁.isApproxPrimaryIdeal
  refine ⟨by decide, ⟨((1 : ZMod 3), (1 : ZMod 2)), ⟨by decide, rfl⟩,
      ((2 : ZMod 3), (1 : ZMod 2)), ⟨by decide, rfl⟩, by decide⟩,
    hR₃_ssub, hR₃_id, ⟨(1, 1), Or.inr (Or.inl rfl), (1, 1), Or.inr (Or.inl rfl), by decide⟩,
    isApproxIntegralDomain_iff_zero_isApproxPrimeIdeal hR₀_comm (Or.inl rfl) h0_closure,
    h0_not_R, ⟨((0 : ZMod 4), (1 : ZMod 2)), ⟨trivial, rfl⟩,
      ((0 : ZMod 4), (1 : ZMod 2)), ⟨trivial, rfl⟩,
      hadd_not_R ((0 : ZMod 4), (1 : ZMod 2)) ⟨trivial, rfl⟩
        ((0 : ZMod 4), (1 : ZMod 2)) ⟨trivial, rfl⟩⟩,
    hW₀_ssub, hP₀, approxRadical_iInter_of_sat hR_mul hfam_ideal hfam_sat,
    hR.isApproxRing.isApproxPPrimaryIdeal_iInter_of_sat hR_mul hfam_pprim hfam_sat hUpper_inter,
    approxColon_iInter R fam (2, 1),
    isApproxPPrimaryIdeal_of_subset_approxRadical
      zmodFourProdTwo_everyApproxSemiPrimaryIsPrimary hP₀ hW₁_ideal hW₀_sub_W₁ hW₁_sub_P,
    hW₁_ssub,
    hM₀.of_prod hR₂_grp hUpper_prod,
    IsApproxPrimaryIdeal.of_prod_prodMap (Prod.fst : ZMod 4 × ZMod 2 → ZMod 4)
      (fun _ : ZMod 2 ↦ ()) hR₂_grp hM₁⟩

end CompanionBenchmarks

end Papers.arxiv_2507_09357

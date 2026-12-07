module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces", arXiv:2507.09357 (v1), https://arxiv.org/abs/2507.09357v1. Original paper copyright (c)
2025 Maram Almahariq, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2507_09357.IdealDefs
import Papers.arxiv_2507_09357.PrimaryIdeals

/-!
# Approximate 1-Absorbing Primary Ideals, Irreducibility, and Products

This module formalizes Section 2.3 (*Approximately 1-absorbing primary ideals*) of Maram
Almahariq, *"On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces"* (`arXiv:2507.09357v1`).

We establish the hierarchy linking approximate prime, approximate primary, and approximate
`1`-absorbing primary ideals, prove that the radical `approxRadical R Q` of an approximate
`1`-absorbing primary ideal `Q` is an approximate prime ideal (and hence `Q` is an approximate
semi-primary ideal), derive approximate irreducibility of left factors witnessing the failure of
approximate primarity in an approximate `1`-absorbing primary ideal, and prove descent of
approximate primarity from a product ideal `N ×ˢ R₂` in `R₁ ×ˢ R₂` to `N` in `R₁`.

## Main declarations

* `Papers.arxiv_2507_09357.IsApproxPrimaryIdeal.isApproxOneAbsorbingPrimaryIdeal`,
  `Papers.arxiv_2507_09357.IsApproxPrimeIdeal.isApproxOneAbsorbingPrimaryIdeal`: every
  approximate primary ideal (and hence every approximate prime ideal) of a multiplicatively closed
  subset `R` is an approximate `1`-absorbing primary ideal of `R`.
* `Papers.arxiv_2507_09357.IsApproxOneAbsorbingPrimaryIdeal.isApproxPrimeIdeal_approxRadical`,
  `Papers.arxiv_2507_09357.IsApproxOneAbsorbingPrimaryIdeal.isApproxSemiPrimaryIdeal`: under a
  ring homomorphism `Φ : X →+* Y` into an arbitrary ring `Y`, the radical `approxRadical R Q` of
  a relatively saturated approximate `1`-absorbing primary ideal `Q` in an approximate commutative
  ring `R` is an approximate prime ideal of `R`, making `Q` an approximate semi-primary ideal.
* `IsApproxOneAbsorbingPrimaryIdeal.isApproxIrreducible_of_mul_mem_upperApprox`,
  `IsApproxOneAbsorbingPrimaryIdeal.exists_isApproxIrreducible_of_not_isApproxPrimaryIdeal`
  (in `Papers.arxiv_2507_09357`): in an approximate `1`-absorbing primary ideal `W`, any non-unit
  factor `a ∈ R \ W` paired with a non-unit `b ∈ R \ approxRadical R W` such that
  `a * b ∈ (ofFeature Φ).closure W` is approximately irreducible in `R`; when `W` is relatively
  saturated under `Φ : X →+* Y` and not approximately primary, such a pair `(a, b)` exists.
* `Papers.arxiv_2507_09357.IsApproxPrimaryIdeal.of_prod`,
  `Papers.arxiv_2507_09357.IsApproxPrimaryIdeal.of_prod_prodMap`: if `N ×ˢ R₂` is an
  approximate primary ideal of `R₁ ×ˢ R₂` and `(ofFeature Φ).closure` factors over `N ×ˢ R₂` (in
  particular for `Prod.map Φ₁ Φ₂`), then `N` is an approximate primary ideal of `R₁`.

## Source correspondence

* Abstract (`main.tex` line 117) and Section 2.3, Definition 10 (`main.tex` line 415) and Theorem 6
  (`main.tex` line 422): `IsApproxUnit` and `IsApproxOneAbsorbingPrimaryIdeal` (defined in
  `Papers.arxiv_2507_09357.IdealDefs`),
  `IsApproxPrimaryIdeal.isApproxOneAbsorbingPrimaryIdeal`,
  `IsApproxPrimeIdeal.isApproxOneAbsorbingPrimaryIdeal`.
* Abstract (`main.tex` line 117) and Section 2.3, Theorem 7 (`main.tex` line 430):
  `IsApproxOneAbsorbingPrimaryIdeal.isApproxPrimeIdeal_approxRadical`,
  `IsApproxOneAbsorbingPrimaryIdeal.isApproxSemiPrimaryIdeal`.
* Section 2.3, Definition 11 (`main.tex` line 438) and Theorem 8 (`main.tex` line 442):
  `IsApproxIrreducible` (defined in `Papers.arxiv_2507_09357.IdealDefs`),
  `IsApproxOneAbsorbingPrimaryIdeal.isApproxIrreducible_of_mul_mem_upperApprox`,
  `IsApproxOneAbsorbingPrimaryIdeal.exists_isApproxIrreducible_of_not_isApproxPrimaryIdeal`.
* Section 2.3, Theorem 9 (`main.tex` line 451): `IsApproxPrimaryIdeal.of_prod`,
  `IsApproxPrimaryIdeal.of_prod_prodMap`.

## Formalization Notes

Several statements and proofs in Section 2.3 of `arXiv:2507.09357v1` use implicit algebraic and
upper-approximation compatibility hypotheses beyond the bare approximate ring and approximate ideal
axioms:

* In Theorem 6 (`main.tex` line 422) and the Abstract (`main.tex` line 117), applying approximate
  primarity of `Q` to `(a * b) * c ∈ (ofFeature Φ).closure Q` requires the product `h = a * b` to
  belong to `R` rather than merely `(ofFeature Φ).closure R`;
  `IsApproxPrimaryIdeal.isApproxOneAbsorbingPrimaryIdeal` and
  `IsApproxPrimeIdeal.isApproxOneAbsorbingPrimaryIdeal` therefore assume multiplicative closure
  `∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R`.
* In Theorem 7 (`main.tex` line 430), ensuring that `approxRadical R Q` is an approximate ideal of
  `R`, pulling `a * b ∈ (ofFeature Φ).closure (approxRadical R Q)` back to `posPow (a * b) n ∈ Q`,
  and covering unit factors `a` or `b` in `IsApproxPrimeIdeal` (the proof in `main.tex` line 435
  considers only non-unit elements `a, b ∈ R`) require a ring homomorphism `Φ : X →+* Y` and
  relative saturation `(ofFeature Φ).closure Q ∩ R ⊆ Q` (without assuming multiplicative closure
  of `R`).
* In Theorem 8 (`main.tex` line 442), the pointwise implication that `a` is approximately
  irreducible holds for any approximate `1`-absorbing primary ideal `W` without assuming
  `¬ IsApproxPrimaryIdeal Φ R W`
  (`IsApproxOneAbsorbingPrimaryIdeal.isApproxIrreducible_of_mul_mem_upperApprox`), while deducing
  in the opening step of the proof (`main.tex` line 448) that a counterexample pair `a, b ∈ R` to
  approximate primarity consists of non-units uses a ring homomorphism `Φ : X →+* Y` and relative
  saturation `(ofFeature Φ).closure W ∩ R ⊆ W`
  (`IsApproxOneAbsorbingPrimaryIdeal.exists_isApproxIrreducible_of_not_isApproxPrimaryIdeal`).
* In Theorem 9 (`main.tex` line 451), the proof (`main.tex` line 456) takes `i, j ∈ R₂` (and
  `hM.isApproxIdeal.nonempty` suffices for `R₂.Nonempty`) and rewrites
  `(ofFeature Φ).closure (N ×ˢ R₂)` as `(ofFeature Φ₁).closure N ×ˢ (ofFeature Φ₂).closure R₂`,
  which for a general probe `Φ : X₁ × X₂ → Y` does not follow from
  `(ofFeature Φ).closure (R₁ ×ˢ R₂) = (ofFeature Φ₁).closure R₁ ×ˢ (ofFeature Φ₂).closure R₂`
  alone; `IsApproxPrimaryIdeal.of_prod` assumes the ideal-level product identity directly, and
  `IsApproxPrimaryIdeal.of_prod_prodMap` supplies it unconditionally for `Prod.map Φ₁ Φ₂`.
-/

public section

namespace Papers.arxiv_2507_09357

open CechProximity
open scoped Papers.arxiv_2507_09357

section Hierarchy

variable {X Y : Type*}

/-- Every approximate primary ideal of a multiplicatively closed subset `R` is an approximate
`1`-absorbing primary ideal of `R`. -/
theorem IsApproxPrimaryIdeal.isApproxOneAbsorbingPrimaryIdeal
    [One X] [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hQ : IsApproxPrimaryIdeal Φ R Q) :
    IsApproxOneAbsorbingPrimaryIdeal Φ R Q :=
  isApproxOneAbsorbingPrimaryIdeal_iff.mpr ⟨hQ.isApproxIdeal,
    fun _ _ _ ha _ hb _ hc _ habc ↦
      (hQ.mem_or_exists_posPow_mem (hR_mul ha hb) hc habc).imp id
        fun hcn ↦ mem_approxRadical_iff.mpr ⟨hc, hcn⟩⟩

/-- Every approximate prime ideal of a multiplicatively closed subset `R` is an approximate
`1`-absorbing primary ideal of `R`. -/
theorem IsApproxPrimeIdeal.isApproxOneAbsorbingPrimaryIdeal
    [One X] [Add X] [Neg X] [Mul X] {Φ : X → Y} {R W : Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW : IsApproxPrimeIdeal Φ R W) :
    IsApproxOneAbsorbingPrimaryIdeal Φ R W :=
  hW.isApproxPrimaryIdeal.isApproxOneAbsorbingPrimaryIdeal hR_mul

end Hierarchy

section RadicalPrime

private lemma mem_approxRadical_of_posPow_mem_upperApprox_of_oneAbsorbing_aux
    {X Y : Type*} [CommRing X] [Ring Y] (Φ : X →+* Y) {R Q : Set X}
    (hR : IsApproxCommRing Φ R)
    (hQ : IsApproxOneAbsorbingPrimaryIdeal Φ R Q)
    (hQ_sat : (ofFeature Φ).closure Q ∩ R ⊆ Q)
    {u : X} (huR : u ∈ R) :
    ∀ k : ℕ, ∀ n : ℕ+, (n : ℕ) = k →
      posPow u n ∈ (ofFeature Φ).closure Q → u ∈ approxRadical R Q := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n hn hun
    have hRcl_mul : ∀ ⦃x y⦄, x ∈ (ofFeature Φ).closure R → y ∈ (ofFeature Φ).closure R →
        x * y ∈ (ofFeature Φ).closure R :=
      isApproxMulGroupoid_closure_ofFeature_iff.mp hR.isApproxRing.upperApprox_isApproxMulGroupoid
    by_cases hu_unit : IsApproxUnit R u
    · rcases (isApproxUnit_iff.mp hu_unit).2.1 with ⟨v, hvR, hvu⟩
      have hvn_cl : posPow v n ∈ (ofFeature Φ).closure R :=
        posPow_mem_of_mul_closed hRcl_mul (subset_closure_ofFeature Φ R hvR) n
      have hprod_cl : (u * posPow v n) * posPow u n ∈ (ofFeature Φ).closure Q :=
        hQ.isApproxIdeal.upperApprox_mul_mem
          (hRcl_mul (subset_closure_ofFeature Φ R huR) hvn_cl) hun
      have heq : (u * posPow v n) * posPow u n = u := by
        rw [posPow_eq_pow, posPow_eq_pow, mul_assoc, ← mul_pow, hvu, one_pow, mul_one]
      rw [heq] at hprod_cl
      exact subset_approxRadical hQ.isApproxIdeal.subset (hQ_sat ⟨hprod_cl, huR⟩)
    · rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk2
      · have hn1 : n = 1 := Subtype.ext (by
          change (n : ℕ) = 1
          have := n.pos
          omega)
        subst hn1
        rw [posPow_one] at hun
        exact subset_approxRadical hQ.isApproxIdeal.subset (hQ_sat ⟨hun, huR⟩)
      · have hu3_cl : u * u * u ∈ (ofFeature Φ).closure Q := by
          have h2 : n = 2 := Subtype.ext hn
          subst h2
          have hpow : u * (u * u) = u * posPow u 2 := by
            rw [show (2 : ℕ+) = 1 + 1 from rfl, posPow_add_one, posPow_one]
          rw [mul_assoc, hpow]
          exact hQ.isApproxIdeal.upperApprox_mul_mem (subset_closure_ofFeature Φ R huR) hun
        rcases hQ.mul_mem_or_mem_approxRadical huR hu_unit huR hu_unit huR hu_unit hu3_cl with
          hu2Q | huRad
        · exact mem_approxRadical_iff.mpr
            ⟨huR, 2, by
              rw [show (2 : ℕ+) = 1 + 1 from rfl, posPow_add_one, posPow_one]
              exact hu2Q⟩
        · exact huRad
      · have hm_pos : 0 < k - 2 := Nat.sub_pos_of_lt hk2
        let m : ℕ+ := ⟨k - 2, hm_pos⟩
        have hm_eq : m + 2 = n := Subtype.ext (by change k - 2 + 2 = (n : ℕ); omega)
        have hm_cl : posPow u m ∈ (ofFeature Φ).closure R :=
          posPow_mem_of_mul_closed hRcl_mul (subset_closure_ofFeature Φ R huR) m
        rcases mem_closure_ofFeature_iff_exists.mp hm_cl with ⟨v, hvR, hvu⟩
        by_cases hv_unit : IsApproxUnit R v
        · rcases (isApproxUnit_iff.mp hv_unit).2.1 with ⟨w, hwR, hwv⟩
          have hwu_cl : w * posPow u n ∈ (ofFeature Φ).closure Q :=
            hQ.isApproxIdeal.upperApprox_mul_mem (subset_closure_ofFeature Φ R hwR) hun
          have hu2_cl : posPow u 2 ∈ (ofFeature Φ).closure Q := by
            rcases mem_closure_ofFeature_iff_exists.mp hwu_cl with ⟨q, hqQ, hq_eq⟩
            refine mem_closure_ofFeature_iff_exists.mpr ⟨q, hqQ, ?_⟩
            rw [hq_eq, ← hm_eq, posPow_add, ← mul_assoc, map_mul, map_mul, ← hvu, ← map_mul, hwv,
              map_one, one_mul]
          exact ih 2 hk2 2 rfl hu2_cl
        · have hvuu_cl : v * u * u ∈ (ofFeature Φ).closure Q := by
            rcases mem_closure_ofFeature_iff_exists.mp hun with ⟨q, hqQ, hq_eq⟩
            refine mem_closure_ofFeature_iff_exists.mpr ⟨q, hqQ, ?_⟩
            rw [hq_eq, ← hm_eq, posPow_add, map_mul, ← hvu,
              show posPow u 2 = u * u by
                rw [show (2 : ℕ+) = 1 + 1 from rfl, posPow_add_one, posPow_one],
              map_mul, ← mul_assoc, ← map_mul, ← map_mul]
          rcases hQ.mul_mem_or_mem_approxRadical hvR hv_unit huR hu_unit huR hu_unit hvuu_cl with
            hvuQ | huRad
          · have hm1_cl : posPow u (m + 1) ∈ (ofFeature Φ).closure Q := by
              refine mem_closure_ofFeature_iff_exists.mpr ⟨v * u, hvuQ, ?_⟩
              rw [posPow_add_one, map_mul, map_mul, ← hvu]
            have hlt : ((m + 1 : ℕ+) : ℕ) < k := by change (k - 2) + 1 < k; omega
            exact ih _ hlt (m + 1) rfl hm1_cl
          · exact huRad

private lemma mem_approxRadical_of_posPow_mem_upperApprox_of_oneAbsorbing
    {X Y : Type*} [CommRing X] [Ring Y] (Φ : X →+* Y) {R Q : Set X}
    (hR : IsApproxCommRing Φ R)
    (hQ : IsApproxOneAbsorbingPrimaryIdeal Φ R Q)
    (hQ_sat : (ofFeature Φ).closure Q ∩ R ⊆ Q)
    {u : X} (huR : u ∈ R) (n : ℕ+)
    (hun : posPow u n ∈ (ofFeature Φ).closure Q) :
    u ∈ approxRadical R Q :=
  mem_approxRadical_of_posPow_mem_upperApprox_of_oneAbsorbing_aux
    Φ hR hQ hQ_sat huR n n rfl hun

/-- Under a ring homomorphism `Φ`, if `R` is an approximate commutative ring and `Q` is an
approximate `1`-absorbing primary ideal of `R` satisfying `(ofFeature Φ).closure Q ∩ R ⊆ Q`, then
`approxRadical R Q` is an approximate prime ideal of `R`. -/
theorem IsApproxOneAbsorbingPrimaryIdeal.isApproxPrimeIdeal_approxRadical
    {X Y : Type*} [CommRing X] [Ring Y] (Φ : X →+* Y) {R Q : Set X}
    (hR : IsApproxCommRing Φ R)
    (hQ : IsApproxOneAbsorbingPrimaryIdeal Φ R Q)
    (hQ_sat : (ofFeature Φ).closure Q ∩ R ⊆ Q) :
    IsApproxPrimeIdeal Φ R (approxRadical R Q) := by
  have hRcl_mul : ∀ ⦃x y⦄, x ∈ (ofFeature Φ).closure R → y ∈ (ofFeature Φ).closure R →
      x * y ∈ (ofFeature Φ).closure R :=
    isApproxMulGroupoid_closure_ofFeature_iff.mp hR.isApproxRing.upperApprox_isApproxMulGroupoid
  have hideal : IsApproxIdeal Φ R (approxRadical R Q) := by
    refine isApproxIdeal_iff.mpr ⟨approxRadical_subset_left R Q,
      hQ.isApproxIdeal.nonempty.mono (subset_approxRadical hQ.isApproxIdeal.subset), ?_, ?_, ?_⟩
    · intro s k hs hk
      rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnQ⟩
      rcases mem_approxRadical_iff.mp hk with ⟨hkR, m, hkmQ⟩
      have hadd_cl : posPow (s + k) (n + m) ∈ (ofFeature Φ).closure Q :=
        posPow_add_mem_upperApprox hQ.isApproxIdeal hsR hkR hsnQ hkmQ
      rcases mem_closure_ofFeature_iff_exists.mp (hR.isApproxRing.add_mem_upperApprox hsR hkR) with
        ⟨u, huR, husk⟩
      have hu_cl : posPow u (n + m) ∈ (ofFeature Φ).closure Q := by
        rcases mem_closure_ofFeature_iff_exists.mp hadd_cl with ⟨q, hqQ, hq_eq⟩
        refine mem_closure_ofFeature_iff_exists.mpr ⟨q, hqQ, ?_⟩
        rw [hq_eq, map_posPow, map_posPow, husk]
      exact mem_closure_ofFeature_iff_exists.mpr
        ⟨u, mem_approxRadical_of_posPow_mem_upperApprox_of_oneAbsorbing
          Φ hR hQ hQ_sat huR (n + m) hu_cl, husk⟩
    · intro s hs
      exact neg_mem_approxRadical (fun _ hq ↦ hQ.isApproxIdeal.neg_mem hq)
        (fun _ hr ↦ hR.isApproxRing.neg_mem hr) hs
    · intro l s hlR hs
      rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnQ⟩
      have hl_cl : posPow l n ∈ (ofFeature Φ).closure R :=
        posPow_mem_of_mul_closed hRcl_mul (subset_closure_ofFeature Φ R hlR) n
      have hmul_cl : posPow (l * s) n ∈ (ofFeature Φ).closure Q := by
        rw [posPow_mul_distrib]
        exact hQ.isApproxIdeal.upperApprox_mul_mem hl_cl (subset_closure_ofFeature Φ Q hsnQ)
      rcases mem_closure_ofFeature_iff_exists.mp (hR.isApproxRing.mul_mem_upperApprox hlR hsR) with
        ⟨u, huR, huls⟩
      have hu_cl : posPow u n ∈ (ofFeature Φ).closure Q := by
        rcases mem_closure_ofFeature_iff_exists.mp hmul_cl with ⟨q, hqQ, hq_eq⟩
        refine mem_closure_ofFeature_iff_exists.mpr ⟨q, hqQ, ?_⟩
        rw [hq_eq, map_posPow, map_posPow, huls]
      exact mem_closure_ofFeature_iff_exists.mpr
        ⟨u, mem_approxRadical_of_posPow_mem_upperApprox_of_oneAbsorbing
          Φ hR hQ hQ_sat huR n hu_cl, huls⟩
  refine isApproxPrimeIdeal_iff.mpr ⟨hideal, ?_⟩
  intro a b ha hb habU
  rcases mem_closure_ofFeature_iff_exists.mp habU with ⟨t, ht_rad, htab⟩
  rcases mem_approxRadical_iff.mp ht_rad with ⟨-, n, htnQ⟩
  have han_cl : posPow a n ∈ (ofFeature Φ).closure R :=
    posPow_mem_of_mul_closed hRcl_mul (subset_closure_ofFeature Φ R ha) n
  have hb2n_cl : posPow b (n + n) ∈ (ofFeature Φ).closure R :=
    posPow_mem_of_mul_closed hRcl_mul (subset_closure_ofFeature Φ R hb) (n + n)
  rcases mem_closure_ofFeature_iff_exists.mp han_cl with ⟨a', ha'R, ha'eq⟩
  rcases mem_closure_ofFeature_iff_exists.mp hb2n_cl with ⟨b', hb'R, hb'eq⟩
  have hab_pow_cl : posPow (a * b) n ∈ (ofFeature Φ).closure Q := by
    refine mem_closure_ofFeature_iff_exists.mpr ⟨posPow t n, htnQ, ?_⟩
    rw [map_posPow, htab, ← map_posPow]
  have hab2n_cl : posPow (a * b) (n + n) ∈ (ofFeature Φ).closure Q := by
    rw [posPow_add]
    exact hQ.isApproxIdeal.upperApprox_mul_mem
      (posPow_mem_of_mul_closed hRcl_mul (hR.isApproxRing.mul_mem_upperApprox ha hb) n) hab_pow_cl
  by_cases ha'_unit : IsApproxUnit R a'
  · rcases (isApproxUnit_iff.mp ha'_unit).2.1 with ⟨w, hwR, hwa'⟩
    have hbn_cl : posPow b n ∈ (ofFeature Φ).closure Q := by
      have hw_cl : w * posPow (a * b) n ∈ (ofFeature Φ).closure Q :=
        hQ.isApproxIdeal.upperApprox_mul_mem (subset_closure_ofFeature Φ R hwR) hab_pow_cl
      rcases mem_closure_ofFeature_iff_exists.mp hw_cl with ⟨q, hqQ, hq_eq⟩
      refine mem_closure_ofFeature_iff_exists.mpr ⟨q, hqQ, ?_⟩
      rw [hq_eq, posPow_mul_distrib, ← mul_assoc, map_mul, map_mul, ← ha'eq, ← map_mul, hwa',
        map_one, one_mul]
    exact Or.inr
      (mem_approxRadical_of_posPow_mem_upperApprox_of_oneAbsorbing Φ hR hQ hQ_sat hb n hbn_cl)
  · by_cases hb'_unit : IsApproxUnit R b'
    · rcases (isApproxUnit_iff.mp hb'_unit).2.1 with ⟨w, hwR, hwb'⟩
      have ha2n_cl : posPow a (n + n) ∈ (ofFeature Φ).closure Q := by
        have hw_cl : w * posPow (a * b) (n + n) ∈ (ofFeature Φ).closure Q :=
          hQ.isApproxIdeal.upperApprox_mul_mem (subset_closure_ofFeature Φ R hwR) hab2n_cl
        rcases mem_closure_ofFeature_iff_exists.mp hw_cl with ⟨q, hqQ, hq_eq⟩
        refine mem_closure_ofFeature_iff_exists.mpr ⟨q, hqQ, ?_⟩
        rw [hq_eq, posPow_mul_distrib, mul_comm (posPow a (n + n)) (posPow b (n + n)),
          ← mul_assoc, map_mul, map_mul, ← hb'eq, ← map_mul, hwb', map_one, one_mul]
      exact Or.inl
        (mem_approxRadical_of_posPow_mem_upperApprox_of_oneAbsorbing
          Φ hR hQ hQ_sat ha (n + n) ha2n_cl)
    · have haab_cl : a' * a' * b' ∈ (ofFeature Φ).closure Q := by
        rcases mem_closure_ofFeature_iff_exists.mp hab2n_cl with ⟨q, hqQ, hq_eq⟩
        refine mem_closure_ofFeature_iff_exists.mpr ⟨q, hqQ, ?_⟩
        rw [hq_eq, posPow_mul_distrib, posPow_add a n n, map_mul, map_mul, map_mul,
          ← ha'eq, ← hb'eq, ← map_mul, ← map_mul]
      rcases hQ.mul_mem_or_mem_approxRadical ha'R ha'_unit ha'R ha'_unit hb'R hb'_unit haab_cl with
        ha'2Q | hb'Rad
      · have ha2n_cl : posPow a (n + n) ∈ (ofFeature Φ).closure Q := by
          refine mem_closure_ofFeature_iff_exists.mpr ⟨a' * a', ha'2Q, ?_⟩
          rw [posPow_add, map_mul, map_mul, ← ha'eq]
        exact Or.inl
          (mem_approxRadical_of_posPow_mem_upperApprox_of_oneAbsorbing
            Φ hR hQ hQ_sat ha (n + n) ha2n_cl)
      · rcases mem_approxRadical_iff.mp hb'Rad with ⟨-, k, hb'kQ⟩
        have hb_cl : posPow b ((n + n) * k) ∈ (ofFeature Φ).closure Q := by
          refine mem_closure_ofFeature_iff_exists.mpr ⟨posPow b' k, hb'kQ, ?_⟩
          rw [posPow_mul, map_posPow, map_posPow, ← hb'eq]
        exact Or.inr
          (mem_approxRadical_of_posPow_mem_upperApprox_of_oneAbsorbing
            Φ hR hQ hQ_sat hb ((n + n) * k) hb_cl)

/-- Under a ring homomorphism `Φ`, every relatively saturated approximate `1`-absorbing primary
ideal of an approximate commutative ring `R` is an approximate semi-primary ideal of `R`. -/
theorem IsApproxOneAbsorbingPrimaryIdeal.isApproxSemiPrimaryIdeal
    {X Y : Type*} [CommRing X] [Ring Y] (Φ : X →+* Y) {R Q : Set X}
    (hR : IsApproxCommRing Φ R)
    (hQ : IsApproxOneAbsorbingPrimaryIdeal Φ R Q)
    (hQ_sat : (ofFeature Φ).closure Q ∩ R ⊆ Q) :
    IsApproxSemiPrimaryIdeal Φ R Q :=
  isApproxSemiPrimaryIdeal_iff.mpr
    ⟨hQ.isApproxIdeal, hQ.isApproxPrimeIdeal_approxRadical Φ hR hQ_sat⟩

end RadicalPrime

section Irreducibility

/-- For an approximate `1`-absorbing primary ideal `W` of `R`, if non-unit elements `a, b ∈ R`
satisfy `a * b ∈ (ofFeature Φ).closure W`, `a ∉ W`, and `b ∉ approxRadical R W`, then `a` is an
approximate irreducible element of `R`. -/
theorem IsApproxOneAbsorbingPrimaryIdeal.isApproxIrreducible_of_mul_mem_upperApprox
    {X Y : Type*} [One X] [Add X] [Neg X] [Mul X] {Φ : X → Y} {R W : Set X}
    (hW : IsApproxOneAbsorbingPrimaryIdeal Φ R W)
    {a b : X} (ha : a ∈ R) (hna : ¬ IsApproxUnit R a)
    (hb : b ∈ R) (hnb : ¬ IsApproxUnit R b)
    (hab : a * b ∈ (ofFeature Φ).closure W) (haW : a ∉ W) (hbRad : b ∉ approxRadical R W) :
    IsApproxIrreducible Φ R a := by
  refine isApproxIrreducible_iff.mpr ⟨ha, hna, fun y z hy hz hxyz _ ↦ ?_⟩
  by_contra hnyz
  rw [not_or] at hnyz
  have hyzb : y * z * b ∈ (ofFeature Φ).closure W := hxyz ▸ hab
  rcases hW.mul_mem_or_mem_approxRadical hy hnyz.1 hz hnyz.2 hb hnb hyzb with hyzW | hbW
  · exact haW (hxyz.symm ▸ hyzW)
  · exact hbRad hbW

private lemma mem_of_isApproxUnit_mul_mem_upperApprox
    {X Y : Type*} [CommRing X] [Ring Y] {Φ : X →+* Y} {R W : Set X}
    (hW : IsApproxIdeal Φ R W)
    (hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W)
    {a b : X} (hua : IsApproxUnit R a) (hb : b ∈ R)
    (hab : a * b ∈ (ofFeature Φ).closure W) :
    b ∈ W := by
  rcases (isApproxUnit_iff.mp hua).2.1 with ⟨u, huR, hua_eq⟩
  have hub : u * (a * b) ∈ (ofFeature Φ).closure W :=
    hW.upperApprox_mul_mem (subset_closure_ofFeature Φ R huR) hab
  rw [← mul_assoc, hua_eq, one_mul] at hub
  exact hW_sat ⟨hub, hb⟩

/-- Under a ring homomorphism `Φ`, if `W` is a relatively saturated approximate `1`-absorbing
primary ideal of `R` that is not an approximate primary ideal of `R`, then there exist non-unit
elements `a, b ∈ R` with `a * b ∈ (ofFeature Φ).closure W`, `a ∉ W`, `b ∉ approxRadical R W`, and
`a` approximately irreducible in `R`. -/
theorem IsApproxOneAbsorbingPrimaryIdeal.exists_isApproxIrreducible_of_not_isApproxPrimaryIdeal
    {X Y : Type*} [CommRing X] [Ring Y] (Φ : X →+* Y) {R W : Set X}
    (hW : IsApproxOneAbsorbingPrimaryIdeal Φ R W)
    (hnp : ¬ IsApproxPrimaryIdeal Φ R W)
    (hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W) :
    ∃ a ∈ R, ∃ b ∈ R, ¬ IsApproxUnit R a ∧ ¬ IsApproxUnit R b ∧
      a * b ∈ (ofFeature Φ).closure W ∧ a ∉ W ∧ b ∉ approxRadical R W ∧
      IsApproxIrreducible Φ R a := by
  rw [isApproxPrimaryIdeal_iff, not_and] at hnp
  have hnot_all := hnp hW.isApproxIdeal
  simp only [not_forall, not_or, not_exists] at hnot_all
  rcases hnot_all with ⟨a, b, ha, hb, hab, haW, hbnW⟩
  have hbRad : b ∉ approxRadical R W := fun hb_mem ↦
    let ⟨_, n, hbn⟩ := mem_approxRadical_iff.mp hb_mem
    hbnW n hbn
  have hna : ¬ IsApproxUnit R a := fun hua ↦
    hbRad (subset_approxRadical hW.isApproxIdeal.subset
      (mem_of_isApproxUnit_mul_mem_upperApprox hW.isApproxIdeal hW_sat hua hb hab))
  have hnb : ¬ IsApproxUnit R b := fun hub ↦
    haW (mem_of_isApproxUnit_mul_mem_upperApprox
      hW.isApproxIdeal hW_sat hub ha (mul_comm a b ▸ hab))
  exact ⟨a, ha, b, hb, hna, hnb, hab, haW, hbRad,
    hW.isApproxIrreducible_of_mul_mem_upperApprox ha hna hb hnb hab haW hbRad⟩

end Irreducibility

section ProductPrimary

/-- If `R₂` is an approximate multiplicative groupoid under `Φ₂`, `(ofFeature Φ).closure (N ×ˢ R₂)`
factors as `(ofFeature Φ₁).closure N ×ˢ (ofFeature Φ₂).closure R₂`, and `N ×ˢ R₂` is an approximate
primary ideal of `R₁ ×ˢ R₂` under `Φ`, then `N` is an approximate primary ideal of `R₁` under `Φ₁`.
-/
theorem IsApproxPrimaryIdeal.of_prod
    {X₁ X₂ Y₁ Y₂ Y : Type*} [Add X₁] [Neg X₁] [Mul X₁] [Add X₂] [Neg X₂] [Mul X₂]
    {Φ₁ : X₁ → Y₁} {Φ₂ : X₂ → Y₂} {Φ : X₁ × X₂ → Y} {R₁ N : Set X₁} {R₂ : Set X₂}
    (hR₂ : IsApproxMulGroupoid Φ₂ R₂)
    (hUpper : (ofFeature Φ).closure (N ×ˢ R₂) =
      (ofFeature Φ₁).closure N ×ˢ (ofFeature Φ₂).closure R₂)
    (hM : IsApproxPrimaryIdeal Φ (R₁ ×ˢ R₂) (N ×ˢ R₂)) :
    IsApproxPrimaryIdeal Φ₁ R₁ N := by
  rcases hM.isApproxIdeal.nonempty with ⟨⟨x₀, y₀⟩, hp₀⟩
  rcases Set.mem_prod.mp hp₀ with ⟨hx₀N, hy₀R₂⟩
  have hideal : IsApproxIdeal Φ₁ R₁ N := by
    refine isApproxIdeal_iff.mpr
      ⟨fun x hx ↦ (hM.isApproxIdeal.subset (Set.mk_mem_prod hx hy₀R₂)).1,
        ⟨x₀, hx₀N⟩, ?_, ?_, ?_⟩
    · intro a b ha hb
      have hsum : (a, y₀) + (b, y₀) ∈ (ofFeature Φ).closure (N ×ˢ R₂) :=
        hM.isApproxIdeal.add_mem_upperApprox (Set.mk_mem_prod ha hy₀R₂) (Set.mk_mem_prod hb hy₀R₂)
      rw [hUpper] at hsum
      exact hsum.1
    · intro a ha
      exact (hM.isApproxIdeal.neg_mem (Set.mk_mem_prod ha hy₀R₂)).1
    · intro r a hr ha
      have hmul : (r, y₀) * (a, y₀) ∈ (ofFeature Φ).closure (N ×ˢ R₂) :=
        hM.isApproxIdeal.mul_mem_upperApprox (Set.mk_mem_prod hr hy₀R₂) (Set.mk_mem_prod ha hy₀R₂)
      rw [hUpper] at hmul
      exact hmul.1
  refine isApproxPrimaryIdeal_iff.mpr ⟨hideal, ?_⟩
  intro a b ha hb hab
  have hyy : y₀ * y₀ ∈ (ofFeature Φ₂).closure R₂ := isApproxMulGroupoid_iff.mp hR₂ hy₀R₂ hy₀R₂
  have hprod : (a, y₀) * (b, y₀) ∈ (ofFeature Φ).closure (N ×ˢ R₂) := by
    rw [hUpper]
    exact Set.mk_mem_prod hab hyy
  rcases hM.mem_or_exists_posPow_mem
      (Set.mk_mem_prod ha hy₀R₂) (Set.mk_mem_prod hb hy₀R₂) hprod with
    haM | ⟨n, hbnM⟩
  · exact Or.inl haM.1
  · rw [posPow_prod] at hbnM
    exact Or.inr ⟨n, hbnM.1⟩

/-- If `R₂` is an approximate multiplicative groupoid under `Φ₂` and `N ×ˢ R₂` is an approximate
primary ideal of `R₁ ×ˢ R₂` under the componentwise probe `Prod.map Φ₁ Φ₂`, then `N` is an
approximate primary ideal of `R₁` under `Φ₁`. -/
theorem IsApproxPrimaryIdeal.of_prod_prodMap
    {X₁ X₂ Y₁ Y₂ : Type*} [Add X₁] [Neg X₁] [Mul X₁] [Add X₂] [Neg X₂] [Mul X₂]
    (Φ₁ : X₁ → Y₁) (Φ₂ : X₂ → Y₂) {R₁ N : Set X₁} {R₂ : Set X₂}
    (hR₂ : IsApproxMulGroupoid Φ₂ R₂)
    (hM : IsApproxPrimaryIdeal (Prod.map Φ₁ Φ₂) (R₁ ×ˢ R₂) (N ×ˢ R₂)) :
    IsApproxPrimaryIdeal Φ₁ R₁ N :=
  hM.of_prod hR₂ (closure_ofFeature_prodMap_prod Φ₁ Φ₂ N R₂)

end ProductPrimary

end Papers.arxiv_2507_09357

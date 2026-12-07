module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces", arXiv:2507.09357 (v1), https://arxiv.org/abs/2507.09357v1. Original paper copyright (c)
2025 Maram Almahariq, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2507_09357.IdealDefs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Approximate Primary Ideals, Radicals, and Colon Ideals

This module formalizes Section 2.1 (*Approximately primary ideals*) of Maram Almahariq, *"On
approximately ideals: primary and 1-absorbing ideals in descriptive relator spaces"*
(`arXiv:2507.09357v1`).

We establish the inclusion of approximate prime ideals in approximate primary ideals, the
approximate nilpotency of zero divisors in quotient rings modulo ideals between `W` and
`(ofFeature Φ).closure W`, the
radical closure properties of `approxRadical R W` (negation stability, idempotence, approximate
ideal structure, primality for primary ideals, minimality among containing approximate prime
ideals, and commutation with nonempty finite intersections), stability of approximate `P`-primary
ideals under nonempty finite intersections when `(ofFeature Φ).closure` commutes with the
intersection, and the approximate ideal and intersection properties of colon sets
`approxColon R W s`.

## Main declarations

* `Papers.arxiv_2507_09357.IsApproxPrimeIdeal.isApproxPrimaryIdeal`: every approximate prime
  ideal is an approximate primary ideal.
* `Papers.arxiv_2507_09357.IsApproxPrimaryIdeal.isApproxNilpotent_quotient_of_zeroDivisor`,
  `IsApproxPrimaryIdeal.isApproxNilpotent_quotient_of_zeroDivisor_of_subset`,
  `IsApproxPrimaryIdeal.isApproxNilpotent_quotient_of_zeroDivisor_eq`: zero divisors in the
  quotient image `Ideal.Quotient.mk I '' R` modulo an ideal `I` satisfying `W ⊆ (I : Set X)` and
  `(I : Set X) ⊆ (ofFeature Φ).closure W` (in particular `(I : Set X) = (ofFeature Φ).closure W`
  or `(I : Set X) = W`) are approximate nilpotent elements under `quotientProbe I Φ hΦ`.
* `Papers.arxiv_2507_09357.neg_mem_approxRadical`,
  `Papers.arxiv_2507_09357.upperApprox_approxRadical_inter_subset`,
  `Papers.arxiv_2507_09357.IsApproxIdeal.isApproxIdeal_approxRadical`,
  `Papers.arxiv_2507_09357.approxRadical_idem`: negation stability, relative saturation,
  approximate ideal closure, and idempotence of `approxRadical R W`.
* `Papers.arxiv_2507_09357.IsApproxPrimeIdeal.mem_of_posPow_mem`,
  `Papers.arxiv_2507_09357.approxRadical_subset_of_isApproxPrimeIdeal`,
  `Papers.arxiv_2507_09357.IsApproxPrimeIdeal.mem_of_posPow_mem_of_ringHom`,
  `Papers.arxiv_2507_09357.approxRadical_subset_of_isApproxPrimeIdeal_of_ringHom`,
  `Papers.arxiv_2507_09357.IsApproxPrimaryIdeal.isApproxPrimeIdeal_approxRadical`,
  `Papers.arxiv_2507_09357.IsApproxPrimaryIdeal.approxRadical_isLeast_isApproxPrimeIdeal`:
  `approxRadical R W` is the smallest approximate prime ideal containing an approximate primary
  ideal `W`.
* `Papers.arxiv_2507_09357.IsApproxPrimeIdeal.approxRadical_eq`,
  `Papers.arxiv_2507_09357.IsApproxPrimeIdeal.approxRadical_eq_of_ringHom`: an approximate prime
  ideal equals its own radical (for an arbitrary probe when `R` is multiplicatively closed, or
  under a ring homomorphism `Φ : X →+* Y` on an approximate commutative ring `R` without assuming
  multiplicative closure of `R`).
* `Papers.arxiv_2507_09357.approxRadical_iInter_subset`,
  `Papers.arxiv_2507_09357.approxRadical_iInter`,
  `Papers.arxiv_2507_09357.approxRadical_iInter_of_sat`: interaction of `approxRadical` with
  indexed intersections.
* `Papers.arxiv_2507_09357.isApproxIdeal_iInter`,
  `Papers.arxiv_2507_09357.IsApproxRing.isApproxIdeal_iInter`,
  `Papers.arxiv_2507_09357.isApproxPPrimaryIdeal_iInter`,
  `Papers.arxiv_2507_09357.IsApproxRing.isApproxPPrimaryIdeal_iInter`,
  `Papers.arxiv_2507_09357.isApproxPPrimaryIdeal_iInter_of_sat`,
  `Papers.arxiv_2507_09357.IsApproxRing.isApproxPPrimaryIdeal_iInter_of_sat`,
  `Papers.arxiv_2507_09357.isApproxPPrimaryIdeal_iInter_of_proper`,
  `Papers.arxiv_2507_09357.IsApproxRing.isApproxPPrimaryIdeal_iInter_of_proper`: nonempty finite
  intersections of approximate `P`-primary ideals remain approximate `P`-primary when
  `(ofFeature Φ).closure` commutes with the intersection.
* `Papers.arxiv_2507_09357.neg_mem_approxColon`,
  `Papers.arxiv_2507_09357.IsApproxIdeal.subset_approxColon`,
  `Papers.arxiv_2507_09357.upperApprox_approxColon_inter_subset`,
  `Papers.arxiv_2507_09357.IsApproxIdeal.isApproxIdeal_approxColon`,
  `Papers.arxiv_2507_09357.approxColon_iInter`: approximate ideal closure and intersection law
  for `approxColon R W s`.

## Source correspondence

* Section 2.1, Theorem 1 (`main.tex` line 280): `IsApproxPrimeIdeal.isApproxPrimaryIdeal`.
* Section 2.1, Theorem 2 (`main.tex` line 291):
  `IsApproxPrimaryIdeal.isApproxNilpotent_quotient_of_zeroDivisor_of_subset`,
  `IsApproxPrimaryIdeal.isApproxNilpotent_quotient_of_zeroDivisor`,
  `IsApproxPrimaryIdeal.isApproxNilpotent_quotient_of_zeroDivisor_eq`.
* Section 2.1, Theorem 3 (`main.tex` line 305): `neg_mem_approxRadical`,
  `upperApprox_approxRadical_inter_subset`, `IsApproxIdeal.isApproxIdeal_approxRadical`,
  `approxRadical_idem`.
* Section 2.1, Proposition 1 (`main.tex` line 317):
  `approxRadical_subset_of_isApproxPrimeIdeal`,
  `approxRadical_subset_of_isApproxPrimeIdeal_of_ringHom`,
  `IsApproxPrimaryIdeal.isApproxPrimeIdeal_approxRadical`,
  `IsApproxPrimaryIdeal.approxRadical_isLeast_isApproxPrimeIdeal`.
* Section 2.1, Corollary 1 (`main.tex` line 328): `IsApproxPrimeIdeal.approxRadical_eq`,
  `IsApproxPrimeIdeal.approxRadical_eq_of_ringHom`.
* Section 2.1, Lemma 1 (`main.tex` line 339): `approxRadical_iInter_subset`,
  `approxRadical_iInter`, `approxRadical_iInter_of_sat`.
* Section 2.1, Theorem 4 (`main.tex` line 349): `isApproxIdeal_iInter`,
  `IsApproxRing.isApproxIdeal_iInter`, `isApproxPPrimaryIdeal_iInter`,
  `IsApproxRing.isApproxPPrimaryIdeal_iInter`, `isApproxPPrimaryIdeal_iInter_of_sat`,
  `IsApproxRing.isApproxPPrimaryIdeal_iInter_of_sat`, `isApproxPPrimaryIdeal_iInter_of_proper`,
  `IsApproxRing.isApproxPPrimaryIdeal_iInter_of_proper`.
* Section 2.1, Proposition 2 (`main.tex` line 366): `neg_mem_approxColon`,
  `IsApproxIdeal.subset_approxColon`, `upperApprox_approxColon_inter_subset`,
  `IsApproxIdeal.isApproxIdeal_approxColon`.
* Section 2.1, Theorem 5 (`main.tex` line 377): `approxColon_iInter`.

## Formalization Notes

Several statements and proofs in Section 2.1 of `arXiv:2507.09357v1` rely on implicit algebraic
and compatibility hypotheses beyond the bare approximate ring and approximate ideal axioms:

* In Theorem 2 (`main.tex` line 291), forming the quotient ring `R / W` and descending the probe
  map `Φ` to cosets require an ambient ideal `I` satisfying `W ⊆ (I : Set X)` and
  `(I : Set X) ⊆ (ofFeature Φ).closure W` (for instance `(I : Set X) = (ofFeature Φ).closure W`
  or `(I : Set X) = W`) such that `Φ` is constant on cosets of `I`
  (`∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y`). Moreover, Theorem 2 omits commutativity of `R` (assumed in
  the Section 2 introduction at `main.tex` line 264): since `IsApproxPrimaryIdeal` is asymmetric
  (`a * b ∈ (ofFeature Φ).closure W` yields `a ∈ W` or `posPow b n ∈ W`), deducing
  `posPow s n ∈ W` from `s * l ∈ (ofFeature Φ).closure W` and `l ∉ W` requires `l * s = s * l`.
* In Theorem 3 (`main.tex` line 305) and Proposition 2 (`main.tex` line 366), pulling approximate
  sums and products from `(ofFeature Φ).closure W` back into `approxRadical R W` or
  `approxColon R W s` and ensuring nonemptiness of `approxColon R W s` require `Φ` to be a ring
  homomorphism (`Φ : X →+* Y`), `R` to be multiplicatively closed
  (`∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R`), and `W` to be relatively saturated in `R`
  (`(ofFeature Φ).closure W ∩ R ⊆ W`).
* In Proposition 1 (`main.tex` line 317), both
  `IsApproxPrimaryIdeal.isApproxPrimeIdeal_approxRadical` and
  `IsApproxPrimaryIdeal.approxRadical_isLeast_isApproxPrimeIdeal` require only `Φ : X →+* Y` and
  `IsApproxCommRing Φ R`, without assuming multiplicative closure of `R` or
  `(ofFeature Φ).closure W ∩ R ⊆ W` (any proper approximate prime ideal `P ≠ R` under
  `Φ : X →+* Y` automatically satisfies `(ofFeature Φ).closure P ∩ R ⊆ P`).
* In Corollary 1 (`main.tex` line 328), for an arbitrary probe `Φ : X → Y`, inductively reducing
  `posPow s k ∈ W` to `s ∈ W` via approximate primality requires `posPow s m ∈ R`, ensured by
  multiplicative closure of `R` (`IsApproxPrimeIdeal.approxRadical_eq`); when `Φ : X →+* Y` is a
  ring homomorphism on an approximate commutative ring `R`,
  `IsApproxPrimeIdeal.approxRadical_eq_of_ringHom` holds without assuming multiplicative closure of
  `R`.
* In Lemma 1 (`main.tex` line 339), Theorem 4 (`main.tex` line 349), and Theorem 5 (`main.tex`
  line 377), indexed intersections require a nonempty index type (`[Nonempty ι]`). Moreover, in
  Lemma 1 and Theorem 4, deducing `posPow s M ∈ W i` from `posPow s (m i) ∈ W i` for
  `M = max_i (m i) > m i` requires left `R`-absorption into each `W i`
  (`∀ ⦃r w⦄, r ∈ R → w ∈ W i → r * w ∈ W i`). This follows from multiplicative closure of `R`
  together with `(ofFeature Φ).closure (W i) ∩ R ⊆ W i` (`_of_sat`), or—in a commutative ambient
  semigroup with proper `P ≠ R`—from multiplicative closure of `R` alone without assuming relative
  saturation (`isApproxPPrimaryIdeal_iInter_of_proper`,
  `IsApproxRing.isApproxPPrimaryIdeal_iInter_of_proper`).
-/

public section

namespace Papers.arxiv_2507_09357

open CechProximity
open scoped Papers.arxiv_2507_09357

section PrimeToPrimary

variable {X Y : Type*}

/-- Every approximate prime ideal is an approximate primary ideal. -/
theorem IsApproxPrimeIdeal.isApproxPrimaryIdeal [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R W : Set X} (hW : IsApproxPrimeIdeal Φ R W) :
    IsApproxPrimaryIdeal Φ R W :=
  isApproxPrimaryIdeal_iff.mpr ⟨hW.isApproxIdeal, fun _ b ha hb hab ↦
    (hW.mem_or_mem ha hb hab).imp id fun hbW ↦ ⟨1, (posPow_one b).symm ▸ hbW⟩⟩

/-- Positive powers in a multiplicatively closed subset `R` reflect membership in an approximate
prime ideal `P`: if `s ∈ R` and `posPow s n ∈ P`, then `s ∈ P`. -/
theorem IsApproxPrimeIdeal.mem_of_posPow_mem [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R P : Set X} (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hP : IsApproxPrimeIdeal Φ R P) {s : X} (hsR : s ∈ R) {n : ℕ+}
    (hsn : posPow s n ∈ P) : s ∈ P := by
  induction n using PNat.recOn with
  | one => rwa [posPow_one] at hsn
  | succ m ih =>
    rw [posPow_add_one] at hsn
    rcases hP.mem_or_mem (posPow_mem_of_mul_closed hR_mul hsR m) hsR
      (subset_closure_ofFeature Φ P hsn) with hsm | hsP
    · exact ih hsm
    · exact hsP

/-- Any approximate prime ideal of a multiplicatively closed subset `R` containing `W` also
contains `approxRadical R W`. -/
theorem approxRadical_subset_of_isApproxPrimeIdeal [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R W P : Set X} (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hP : IsApproxPrimeIdeal Φ R P) (hWP : W ⊆ P) :
    approxRadical R W ⊆ P := by
  intro s hs
  rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnW⟩
  exact hP.mem_of_posPow_mem hR_mul hsR (hWP hsnW)

/-- The radical of an approximate prime ideal inside a multiplicatively closed subset `R` equals
the ideal itself. -/
theorem IsApproxPrimeIdeal.approxRadical_eq [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R W : Set X} (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW : IsApproxPrimeIdeal Φ R W) :
    approxRadical R W = W :=
  Set.Subset.antisymm
    (approxRadical_subset_of_isApproxPrimeIdeal hR_mul hW Set.Subset.rfl)
    (subset_approxRadical hW.isApproxIdeal.subset)

end PrimeToPrimary

section QuotientZeroDivisors

variable {X Y : Type*} [CommRing X]

/-- In the quotient ring `X ⧸ I` modulo an ideal `I` satisfying `W ⊆ (I : Set X)` and
`(I : Set X) ⊆ (ofFeature Φ).closure W` for an approximate primary ideal `W` of `R` (with `Φ`
constant on cosets of `I`), every element `q` of `Ideal.Quotient.mk I '' R` annihilating a nonzero
element `lq` of `Ideal.Quotient.mk I '' R` is approximately nilpotent under
`quotientProbe I Φ hΦ`. -/
theorem IsApproxPrimaryIdeal.isApproxNilpotent_quotient_of_zeroDivisor_of_subset
    {I : Ideal X} {Φ : X → Y} {R W : Set X}
    (hWI : W ⊆ (I : Set X))
    (hIW : (I : Set X) ⊆ (ofFeature Φ).closure W)
    (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y)
    (hW : IsApproxPrimaryIdeal Φ R W)
    {q lq : X ⧸ I}
    (hq : q ∈ Ideal.Quotient.mk I '' R)
    (hlq : lq ∈ Ideal.Quotient.mk I '' R)
    (hlq_ne : lq ≠ 0)
    (hmul : q * lq = 0) :
    IsApproxNilpotent (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R) q := by
  rcases hq with ⟨s, hsR, rfl⟩
  rcases hlq with ⟨l, hlR, rfl⟩
  have hl_not_I : l ∉ (I : Set X) := fun hlI ↦ hlq_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hlI)
  have hl_not_W : l ∉ W := fun hlW ↦ hl_not_I (hWI hlW)
  have hls_zero : Ideal.Quotient.mk I (l * s) = 0 := by
    rw [map_mul, mul_comm, hmul]
  have hls_mem_I : l * s ∈ (I : Set X) := Ideal.Quotient.eq_zero_iff_mem.mp hls_zero
  have hls_upper : l * s ∈ (ofFeature Φ).closure W := hIW hls_mem_I
  rcases hW.mem_or_exists_posPow_mem hlR hsR hls_upper with hlW | ⟨n, hsnW⟩
  · exact absurd hlW hl_not_W
  · refine isApproxNilpotent_iff.mpr ⟨⟨s, hsR, rfl⟩, n, ?_, ?_⟩
    · rw [← map_posPow (Ideal.Quotient.mk I) s n]
      exact subset_closure_ofFeature (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R)
        ⟨posPow s n, hW.isApproxIdeal.subset hsnW, rfl⟩
    · rw [← map_posPow (Ideal.Quotient.mk I) s n]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hWI hsnW)

/-- In the quotient ring `X ⧸ I` modulo an ideal `I` whose underlying set is
`(ofFeature Φ).closure W` for an approximate primary ideal `W` of `R` (with `Φ` constant on cosets
of `I`), every element `q` of `Ideal.Quotient.mk I '' R` annihilating a nonzero element `lq` of
`Ideal.Quotient.mk I '' R` is approximately nilpotent under `quotientProbe I Φ hΦ`. -/
theorem IsApproxPrimaryIdeal.isApproxNilpotent_quotient_of_zeroDivisor
    {I : Ideal X} {Φ : X → Y} {R W : Set X}
    (hI : (I : Set X) = (ofFeature Φ).closure W)
    (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y)
    (hW : IsApproxPrimaryIdeal Φ R W)
    {q lq : X ⧸ I}
    (hq : q ∈ Ideal.Quotient.mk I '' R)
    (hlq : lq ∈ Ideal.Quotient.mk I '' R)
    (hlq_ne : lq ≠ 0)
    (hmul : q * lq = 0) :
    IsApproxNilpotent (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R) q :=
  hW.isApproxNilpotent_quotient_of_zeroDivisor_of_subset
    (hI.symm ▸ subset_closure_ofFeature Φ W) (hI ▸ Set.Subset.rfl) hΦ hq hlq hlq_ne hmul

/-- In the quotient ring `X ⧸ I` modulo an ideal `I` whose underlying set is an approximate
primary ideal `W` of `R` (with `Φ` constant on cosets of `I`), every element `q` of
`Ideal.Quotient.mk I '' R` annihilating a nonzero element `lq` of `Ideal.Quotient.mk I '' R` is
approximately nilpotent under `quotientProbe I Φ hΦ`. -/
theorem IsApproxPrimaryIdeal.isApproxNilpotent_quotient_of_zeroDivisor_eq
    {I : Ideal X} {Φ : X → Y} {R W : Set X}
    (hI : (I : Set X) = W)
    (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y)
    (hW : IsApproxPrimaryIdeal Φ R W)
    {q lq : X ⧸ I}
    (hq : q ∈ Ideal.Quotient.mk I '' R)
    (hlq : lq ∈ Ideal.Quotient.mk I '' R)
    (hlq_ne : lq ≠ 0)
    (hmul : q * lq = 0) :
    IsApproxNilpotent (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R) q :=
  hW.isApproxNilpotent_quotient_of_zeroDivisor_of_subset
    (hI ▸ Set.Subset.rfl) (hI.symm ▸ subset_closure_ofFeature Φ W) hΦ hq hlq hlq_ne hmul

end QuotientZeroDivisors

section RadicalGeneral

/-- Positive powers of `-s` in a ring equal either `posPow s n` or `-posPow s n`. -/
private lemma posPow_neg_eq_or_eq_neg {X : Type*} [Ring X] (s : X) (n : ℕ+) :
    posPow (-s) n = posPow s n ∨ posPow (-s) n = -posPow s n := by
  induction n using PNat.recOn with
  | one =>
    rw [posPow_one, posPow_one]
    exact Or.inr rfl
  | succ m ih =>
    rw [posPow_add_one, posPow_add_one]
    rcases ih with hpos | hneg
    · right
      rw [hpos, mul_neg]
    · left
      rw [hneg, neg_mul_neg]

/-- If `W` and `R` are closed under negation in an ambient ring, then `approxRadical R W` is closed
under negation. -/
theorem neg_mem_approxRadical {X : Type*} [Ring X] {R W : Set X}
    (hW_neg : ∀ ⦃a⦄, a ∈ W → -a ∈ W) (hR_neg : ∀ ⦃a⦄, a ∈ R → -a ∈ R)
    {s : X} (hs : s ∈ approxRadical R W) : -s ∈ approxRadical R W := by
  rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnW⟩
  refine mem_approxRadical_iff.mpr ⟨hR_neg hsR, n, ?_⟩
  rcases posPow_neg_eq_or_eq_neg s n with hpos | hneg
  · rwa [hpos]
  · rw [hneg]
    exact hW_neg hsnW

/-- On any semigroup, taking the radical inside `R` is idempotent. -/
@[simp]
theorem approxRadical_idem {X : Type*} [Semigroup X] (R W : Set X) :
    approxRadical R (approxRadical R W) = approxRadical R W := by
  apply Set.Subset.antisymm
  · intro s hs
    rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsn⟩
    rcases mem_approxRadical_iff.mp hsn with ⟨-, m, hsnm⟩
    rw [← posPow_mul] at hsnm
    exact mem_approxRadical_iff.mpr ⟨hsR, n * m, hsnm⟩
  · exact subset_approxRadical (approxRadical_subset_left R W)

end RadicalGeneral

section RadicalCommRing

variable {X Y : Type*} [CommRing X] [Ring Y]

private lemma sum_range_mem_upperApprox_of_isApproxIdeal {Φ : X →+* Y} {R W : Set X}
    (hW : IsApproxIdeal Φ R W) (N : ℕ) {f : ℕ → X}
    (hf : ∀ i, f i ∈ (ofFeature Φ).closure W) :
    ∑ i ∈ Finset.range N, f i ∈ (ofFeature Φ).closure W := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact zero_mem_upperApprox_of_isApproxIdeal hW
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact hW.upperApprox_add_mem ih (hf k)

private lemma mul_natCast_mem_upperApprox_of_isApproxIdeal {Φ : X →+* Y} {R W : Set X}
    (hW : IsApproxIdeal Φ R W) {w : X} (hw : w ∈ (ofFeature Φ).closure W) (c : ℕ) :
    w * (c : X) ∈ (ofFeature Φ).closure W := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact zero_mem_upperApprox_of_isApproxIdeal hW
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact hW.upperApprox_add_mem ih hw

private lemma pow_mul_mem_upperApprox_of_isApproxIdeal {Φ : X →+* Y} {R W : Set X}
    (hW : IsApproxIdeal Φ R W) {a w : X} (haR : a ∈ R)
    (hw : w ∈ (ofFeature Φ).closure W) (j : ℕ) :
    a ^ j * w ∈ (ofFeature Φ).closure W := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul]
    exact hw
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact hW.upperApprox_mul_mem (subset_closure_ofFeature Φ R haR) ih

private lemma pow_mem_upperApprox_of_ge {Φ : X →+* Y} {R W : Set X}
    (hW : IsApproxIdeal Φ R W) {s : X} (hsR : s ∈ R) {n : ℕ+} (hsn : posPow s n ∈ W)
    {i : ℕ} (hi : (n : ℕ) ≤ i) :
    s ^ i ∈ (ofFeature Φ).closure W := by
  have hpow : s ^ (n : ℕ) ∈ (ofFeature Φ).closure W := by
    rw [← posPow_eq_pow]
    exact subset_closure_ofFeature Φ W hsn
  rw [← Nat.sub_add_cancel hi, pow_add]
  exact pow_mul_mem_upperApprox_of_isApproxIdeal hW hsR hpow (i - (n : ℕ))

/-- If `s, k ∈ R` have positive powers `posPow s n, posPow k m ∈ W` in an approximate ideal `W`
under a ring homomorphism `Φ`, then `posPow (s + k) (n + m) ∈ (ofFeature Φ).closure W`. -/
theorem posPow_add_mem_upperApprox {Φ : X →+* Y} {R W : Set X}
    (hW : IsApproxIdeal Φ R W) {s k : X} (hsR : s ∈ R) (hkR : k ∈ R) {n m : ℕ+}
    (hsn : posPow s n ∈ W) (hkm : posPow k m ∈ W) :
    posPow (s + k) (n + m) ∈ (ofFeature Φ).closure W := by
  rw [posPow_eq_pow, PNat.add_coe, add_pow]
  refine sum_range_mem_upperApprox_of_isApproxIdeal hW _ fun i ↦ ?_
  apply mul_natCast_mem_upperApprox_of_isApproxIdeal hW
  by_cases hni : (n : ℕ) ≤ i
  · rw [mul_comm]
    exact pow_mul_mem_upperApprox_of_isApproxIdeal hW hkR
      (pow_mem_upperApprox_of_ge hW hsR hsn hni) ((n : ℕ) + (m : ℕ) - i)
  · have hmi : (m : ℕ) ≤ (n : ℕ) + (m : ℕ) - i := by omega
    exact pow_mul_mem_upperApprox_of_isApproxIdeal hW hsR
      (pow_mem_upperApprox_of_ge hW hkR hkm hmi) i

/-- Under a ring homomorphism `Φ`, relative saturation `(ofFeature Φ).closure W ∩ R ⊆ W` inside a
multiplicatively closed subset `R` lifts to `approxRadical R W`. -/
theorem upperApprox_approxRadical_inter_subset {Φ : X →+* Y} {R W : Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W) :
    (ofFeature Φ).closure (approxRadical R W) ∩ R ⊆ approxRadical R W := by
  rintro x ⟨hxU, hxR⟩
  rcases mem_closure_ofFeature_iff_exists.mp hxU with ⟨y, hyRad, hyx⟩
  rcases mem_approxRadical_iff.mp hyRad with ⟨-, n, hynW⟩
  refine mem_approxRadical_iff.mpr ⟨hxR, n, hW_sat ⟨?_, posPow_mem_of_mul_closed hR_mul hxR n⟩⟩
  refine mem_closure_ofFeature_iff_exists.mpr ⟨posPow y n, hynW, ?_⟩
  rw [map_posPow, map_posPow, hyx]

/-- Under a ring homomorphism `Φ`, if `R` is a multiplicatively closed approximate commutative ring
and `W` is an approximate ideal of `R` satisfying `(ofFeature Φ).closure W ∩ R ⊆ W`, then
`approxRadical R W` is an approximate ideal of `R`. -/
theorem IsApproxIdeal.isApproxIdeal_approxRadical {Φ : X →+* Y} {R W : Set X}
    (hR : IsApproxCommRing Φ R)
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW : IsApproxIdeal Φ R W)
    (hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W) :
    IsApproxIdeal Φ R (approxRadical R W) := by
  refine isApproxIdeal_iff.mpr ⟨approxRadical_subset_left R W,
    hW.nonempty.mono (subset_approxRadical hW.subset), ?_, ?_, ?_⟩
  · intro s k hs hk
    rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnW⟩
    rcases mem_approxRadical_iff.mp hk with ⟨hkR, m, hkmW⟩
    rcases mem_closure_ofFeature_iff_exists.mp (hR.isApproxRing.add_mem_upperApprox hsR hkR) with
      ⟨t, htR, htsk⟩
    rcases mem_closure_ofFeature_iff_exists.mp
        (posPow_add_mem_upperApprox hW hsR hkR hsnW hkmW) with
      ⟨w, hwW, hwsk⟩
    have ht_upper : posPow t (n + m) ∈ (ofFeature Φ).closure W := by
      refine mem_closure_ofFeature_iff_exists.mpr ⟨w, hwW, ?_⟩
      rw [hwsk, map_posPow, map_posPow, htsk]
    have ht_rad : t ∈ approxRadical R W :=
      mem_approxRadical_iff.mpr
        ⟨htR, n + m, hW_sat ⟨ht_upper, posPow_mem_of_mul_closed hR_mul htR (n + m)⟩⟩
    exact mem_closure_ofFeature_iff_exists.mpr ⟨t, ht_rad, htsk⟩
  · intro s hs
    exact neg_mem_approxRadical (fun _ ha ↦ hW.neg_mem ha)
      (fun _ ha ↦ hR.isApproxRing.neg_mem ha) hs
  · intro l s hlR hs
    rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnW⟩
    have hls_pow_upper : posPow (l * s) n ∈ (ofFeature Φ).closure W := by
      rw [posPow_mul_distrib]
      exact hW.mul_mem_upperApprox (posPow_mem_of_mul_closed hR_mul hlR n) hsnW
    have hlsR : l * s ∈ R := hR_mul hlR hsR
    have hls_rad : l * s ∈ approxRadical R W :=
      mem_approxRadical_iff.mpr
        ⟨hlsR, n, hW_sat ⟨hls_pow_upper, posPow_mem_of_mul_closed hR_mul hlsR n⟩⟩
    exact subset_closure_ofFeature Φ (approxRadical R W) hls_rad

private lemma mem_approxRadical_of_posPow_mem_upperApprox_of_isApproxPrimaryIdeal
    {Φ : X →+* Y} {R W : Set X}
    (hR : IsApproxCommRing Φ R)
    (hW : IsApproxPrimaryIdeal Φ R W)
    (hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W)
    {u : X} (huR : u ∈ R) (n : ℕ+)
    (hun : posPow u n ∈ (ofFeature Φ).closure W) :
    u ∈ approxRadical R W := by
  induction n using PNat.recOn with
  | one =>
    rw [posPow_one] at hun
    exact subset_approxRadical hW.isApproxIdeal.subset (hW_sat ⟨hun, huR⟩)
  | succ m ih =>
    have hm_cl : posPow u m ∈ (ofFeature Φ).closure R :=
      posPow_mem_of_mul_closed
        (isApproxMulGroupoid_closure_ofFeature_iff.mp
          hR.isApproxRing.upperApprox_isApproxMulGroupoid)
        (subset_closure_ofFeature Φ R huR) m
    rcases mem_closure_ofFeature_iff_exists.mp hm_cl with ⟨v, hvR, hvu⟩
    have hvu_cl : v * u ∈ (ofFeature Φ).closure W := by
      rw [posPow_add_one] at hun
      rcases mem_closure_ofFeature_iff_exists.mp hun with ⟨w, hwW, hwu⟩
      refine mem_closure_ofFeature_iff_exists.mpr ⟨w, hwW, ?_⟩
      rw [hwu, map_mul, map_mul, hvu]
    rcases hW.mem_or_exists_posPow_mem hvR huR hvu_cl with hvW | ⟨k, hukW⟩
    · have hmW : posPow u m ∈ (ofFeature Φ).closure W :=
        mem_closure_ofFeature_iff_exists.mpr ⟨v, hvW, hvu⟩
      exact ih hmW
    · exact mem_approxRadical_iff.mpr ⟨huR, k, hukW⟩

/-- Under a ring homomorphism `Φ`, if `R` is an approximate commutative ring and `W` is an
approximate primary ideal of `R`, then `approxRadical R W` is an approximate prime ideal of `R`.
-/
theorem IsApproxPrimaryIdeal.isApproxPrimeIdeal_approxRadical {Φ : X →+* Y} {R W : Set X}
    (hR : IsApproxCommRing Φ R)
    (hW : IsApproxPrimaryIdeal Φ R W) :
    IsApproxPrimeIdeal Φ R (approxRadical R W) := by
  by_cases hfull : approxRadical R W = R
  · rw [hfull, isApproxPrimeIdeal_iff, isApproxIdeal_iff]
    refine ⟨⟨Set.Subset.rfl, hW.isApproxIdeal.nonempty.mono hW.isApproxIdeal.subset,
      fun _ _ ha hb ↦ hR.isApproxRing.add_mem_upperApprox ha hb,
      fun _ ha ↦ hR.isApproxRing.neg_mem ha,
      fun _ _ hr ha ↦ hR.isApproxRing.mul_mem_upperApprox hr ha⟩,
      fun _ _ ha _ _ ↦ Or.inl ha⟩
  · have hsub : approxRadical R W ⊆ R := approxRadical_subset_left R W
    have hnot : ¬ (R ⊆ approxRadical R W) := fun h ↦ hfull (Set.Subset.antisymm hsub h)
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨b, hbR, hbRad⟩
    have hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W := by
      intro a ⟨ha_cl, haR⟩
      have hba : b * a ∈ (ofFeature Φ).closure W :=
        hW.isApproxIdeal.upperApprox_mul_mem (subset_closure_ofFeature Φ R hbR) ha_cl
      have hab : a * b ∈ (ofFeature Φ).closure W := by rwa [mul_comm] at hba
      rcases hW.mem_or_exists_posPow_mem haR hbR hab with haW | ⟨n, hbn⟩
      · exact haW
      · exact False.elim (hbRad (mem_approxRadical_iff.mpr ⟨hbR, n, hbn⟩))
    have hRcl_mul : ∀ ⦃x y⦄, x ∈ (ofFeature Φ).closure R → y ∈ (ofFeature Φ).closure R →
        x * y ∈ (ofFeature Φ).closure R :=
      isApproxMulGroupoid_closure_ofFeature_iff.mp hR.isApproxRing.upperApprox_isApproxMulGroupoid
    have hideal : IsApproxIdeal Φ R (approxRadical R W) := by
      refine isApproxIdeal_iff.mpr ⟨approxRadical_subset_left R W,
        hW.isApproxIdeal.nonempty.mono (subset_approxRadical hW.isApproxIdeal.subset), ?_, ?_, ?_⟩
      · intro s k hs hk
        rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnW⟩
        rcases mem_approxRadical_iff.mp hk with ⟨hkR, m, hkmW⟩
        have hadd_cl : posPow (s + k) (n + m) ∈ (ofFeature Φ).closure W :=
          posPow_add_mem_upperApprox hW.isApproxIdeal hsR hkR hsnW hkmW
        rcases mem_closure_ofFeature_iff_exists.mp
            (hR.isApproxRing.add_mem_upperApprox hsR hkR) with
          ⟨u, huR, husk⟩
        have hu_cl : posPow u (n + m) ∈ (ofFeature Φ).closure W := by
          rcases mem_closure_ofFeature_iff_exists.mp hadd_cl with ⟨w, hwW, hw_eq⟩
          refine mem_closure_ofFeature_iff_exists.mpr ⟨w, hwW, ?_⟩
          rw [hw_eq, map_posPow, map_posPow, husk]
        exact mem_closure_ofFeature_iff_exists.mpr
          ⟨u, mem_approxRadical_of_posPow_mem_upperApprox_of_isApproxPrimaryIdeal
            hR hW hW_sat huR (n + m) hu_cl, husk⟩
      · intro s hs
        exact neg_mem_approxRadical (fun _ hw ↦ hW.isApproxIdeal.neg_mem hw)
          (fun _ hr ↦ hR.isApproxRing.neg_mem hr) hs
      · intro l s hlR hs
        rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnW⟩
        have hl_cl : posPow l n ∈ (ofFeature Φ).closure R :=
          posPow_mem_of_mul_closed hRcl_mul (subset_closure_ofFeature Φ R hlR) n
        have hmul_cl : posPow (l * s) n ∈ (ofFeature Φ).closure W := by
          rw [posPow_mul_distrib]
          exact hW.isApproxIdeal.upperApprox_mul_mem hl_cl (subset_closure_ofFeature Φ W hsnW)
        rcases mem_closure_ofFeature_iff_exists.mp
            (hR.isApproxRing.mul_mem_upperApprox hlR hsR) with
          ⟨u, huR, huls⟩
        have hu_cl : posPow u n ∈ (ofFeature Φ).closure W := by
          rcases mem_closure_ofFeature_iff_exists.mp hmul_cl with ⟨w, hwW, hw_eq⟩
          refine mem_closure_ofFeature_iff_exists.mpr ⟨w, hwW, ?_⟩
          rw [hw_eq, map_posPow, map_posPow, huls]
        exact mem_closure_ofFeature_iff_exists.mpr
          ⟨u, mem_approxRadical_of_posPow_mem_upperApprox_of_isApproxPrimaryIdeal
            hR hW hW_sat huR n hu_cl, huls⟩
    refine isApproxPrimeIdeal_iff.mpr ⟨hideal, ?_⟩
    intro s k hsR hkR hskU
    rcases mem_closure_ofFeature_iff_exists.mp hskU with ⟨t, ht_rad, htsk⟩
    rcases mem_approxRadical_iff.mp ht_rad with ⟨-, n, htnW⟩
    have hsn_cl : posPow s n ∈ (ofFeature Φ).closure R :=
      posPow_mem_of_mul_closed hRcl_mul (subset_closure_ofFeature Φ R hsR) n
    have hkn_cl : posPow k n ∈ (ofFeature Φ).closure R :=
      posPow_mem_of_mul_closed hRcl_mul (subset_closure_ofFeature Φ R hkR) n
    rcases mem_closure_ofFeature_iff_exists.mp hsn_cl with ⟨s', hs'R, hs'eq⟩
    rcases mem_closure_ofFeature_iff_exists.mp hkn_cl with ⟨k', hk'R, hk'eq⟩
    have hs'k'_cl : s' * k' ∈ (ofFeature Φ).closure W := by
      refine mem_closure_ofFeature_iff_exists.mpr ⟨posPow t n, htnW, ?_⟩
      rw [map_posPow, htsk, ← map_posPow, posPow_mul_distrib, map_mul, ← hs'eq, ← hk'eq,
        ← map_mul]
    rcases hW.mem_or_exists_posPow_mem hs'R hk'R hs'k'_cl with hs'W | ⟨m, hk'mW⟩
    · have hsnW_cl : posPow s n ∈ (ofFeature Φ).closure W :=
        mem_closure_ofFeature_iff_exists.mpr ⟨s', hs'W, hs'eq⟩
      exact Or.inl
        (mem_approxRadical_of_posPow_mem_upperApprox_of_isApproxPrimaryIdeal
          hR hW hW_sat hsR n hsnW_cl)
    · have hknm_cl : posPow k (n * m) ∈ (ofFeature Φ).closure W := by
        refine mem_closure_ofFeature_iff_exists.mpr ⟨posPow k' m, hk'mW, ?_⟩
        rw [posPow_mul, map_posPow, map_posPow, hk'eq]
      exact Or.inr
        (mem_approxRadical_of_posPow_mem_upperApprox_of_isApproxPrimaryIdeal
          hR hW hW_sat hkR (n * m) hknm_cl)

/-- Under a ring homomorphism `Φ`, positive powers in an approximate commutative ring `R` reflect
membership in an approximate prime ideal `P`: if `s ∈ R` and `posPow s n ∈ P`, then `s ∈ P`
(without assuming multiplicative closure of `R`). -/
theorem IsApproxPrimeIdeal.mem_of_posPow_mem_of_ringHom {Φ : X →+* Y} {R P : Set X}
    (hR : IsApproxCommRing Φ R)
    (hP : IsApproxPrimeIdeal Φ R P)
    {s : X} (hsR : s ∈ R) {n : ℕ+}
    (hsn : posPow s n ∈ P) : s ∈ P := by
  by_cases hfull : P = R
  · rwa [hfull]
  · have hsub : P ⊆ R := hP.isApproxIdeal.subset
    have hnot : ¬ (R ⊆ P) := fun h ↦ hfull (Set.Subset.antisymm hsub h)
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨b, hbR, hbP⟩
    have hP_sat : (ofFeature Φ).closure P ∩ R ⊆ P := by
      intro a ⟨ha_cl, haR⟩
      have hba : b * a ∈ (ofFeature Φ).closure P :=
        hP.isApproxIdeal.upperApprox_mul_mem (subset_closure_ofFeature Φ R hbR) ha_cl
      have hab : a * b ∈ (ofFeature Φ).closure P := by rwa [mul_comm] at hba
      rcases hP.mem_or_mem haR hbR hab with haP | hbP'
      · exact haP
      · exact False.elim (hbP hbP')
    have hRcl_mul : ∀ ⦃x y⦄, x ∈ (ofFeature Φ).closure R → y ∈ (ofFeature Φ).closure R →
        x * y ∈ (ofFeature Φ).closure R :=
      isApproxMulGroupoid_closure_ofFeature_iff.mp hR.isApproxRing.upperApprox_isApproxMulGroupoid
    have hmem_of_cl : ∀ m : ℕ+, posPow s m ∈ (ofFeature Φ).closure P → s ∈ P := by
      intro m hsm_cl
      induction m using PNat.recOn with
      | one =>
        rw [posPow_one] at hsm_cl
        exact hP_sat ⟨hsm_cl, hsR⟩
      | succ k ih =>
        have hk_cl : posPow s k ∈ (ofFeature Φ).closure R :=
          posPow_mem_of_mul_closed hRcl_mul (subset_closure_ofFeature Φ R hsR) k
        rcases mem_closure_ofFeature_iff_exists.mp hk_cl with ⟨v, hvR, hvk⟩
        have hvs_cl : v * s ∈ (ofFeature Φ).closure P := by
          rw [posPow_add_one] at hsm_cl
          rcases mem_closure_ofFeature_iff_exists.mp hsm_cl with ⟨w, hwP, hwk⟩
          refine mem_closure_ofFeature_iff_exists.mpr ⟨w, hwP, ?_⟩
          rw [hwk, map_mul, map_mul, hvk]
        rcases hP.mem_or_mem hvR hsR hvs_cl with hvP | hsP
        · exact ih (mem_closure_ofFeature_iff_exists.mpr ⟨v, hvP, hvk⟩)
        · exact hsP
    exact hmem_of_cl n (subset_closure_ofFeature Φ P hsn)

/-- Under a ring homomorphism `Φ`, any approximate prime ideal `P` of an approximate commutative
ring `R` containing `W` also contains `approxRadical R W` (without assuming multiplicative closure
of `R`). -/
theorem approxRadical_subset_of_isApproxPrimeIdeal_of_ringHom {Φ : X →+* Y} {R W P : Set X}
    (hR : IsApproxCommRing Φ R)
    (hP : IsApproxPrimeIdeal Φ R P) (hWP : W ⊆ P) :
    approxRadical R W ⊆ P := by
  intro s hs
  rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnW⟩
  exact hP.mem_of_posPow_mem_of_ringHom hR hsR (hWP hsnW)

/-- Under a ring homomorphism `Φ`, the radical of an approximate prime ideal of an approximate
commutative ring `R` equals the ideal itself (without assuming multiplicative closure of `R`). -/
theorem IsApproxPrimeIdeal.approxRadical_eq_of_ringHom {Φ : X →+* Y} {R W : Set X}
    (hR : IsApproxCommRing Φ R)
    (hW : IsApproxPrimeIdeal Φ R W) :
    approxRadical R W = W :=
  Set.Subset.antisymm
    (approxRadical_subset_of_isApproxPrimeIdeal_of_ringHom hR hW Set.Subset.rfl)
    (subset_approxRadical hW.isApproxIdeal.subset)

/-- Under a ring homomorphism `Φ`, for an approximate primary ideal `W` of an approximate
commutative ring `R`, `approxRadical R W` is the smallest approximate prime ideal of `R`
containing `W`. -/
theorem IsApproxPrimaryIdeal.approxRadical_isLeast_isApproxPrimeIdeal {Φ : X →+* Y} {R W : Set X}
    (hR : IsApproxCommRing Φ R)
    (hW : IsApproxPrimaryIdeal Φ R W) :
    W ⊆ approxRadical R W ∧
      IsApproxPrimeIdeal Φ R (approxRadical R W) ∧
      ∀ P, IsApproxPrimeIdeal Φ R P → W ⊆ P → approxRadical R W ⊆ P :=
  ⟨subset_approxRadical hW.isApproxIdeal.subset,
    hW.isApproxPrimeIdeal_approxRadical hR,
    fun _ hP hWP ↦ approxRadical_subset_of_isApproxPrimeIdeal_of_ringHom hR hP hWP⟩

end RadicalCommRing

section Intersections

/-- The radical of an indexed intersection is contained in the intersection of the radicals. -/
theorem approxRadical_iInter_subset {X ι : Type*} [Mul X] (R : Set X) (W : ι → Set X) :
    approxRadical R (⋂ i, W i) ⊆ ⋂ i, approxRadical R (W i) :=
  fun _ hs ↦ Set.mem_iInter.mpr fun i ↦ approxRadical_mono_right R (Set.iInter_subset W i) hs

private lemma posPow_add_nat_mem_of_mul_abs {X : Type*} [Semigroup X] {R W : Set X}
    (hW_abs : ∀ ⦃r w⦄, r ∈ R → w ∈ W → r * w ∈ W) {s : X} (hsR : s ∈ R) (m : ℕ+)
    (hm : posPow s m ∈ W) (d : ℕ) :
    posPow s ⟨(m : ℕ) + d, Nat.add_pos_left m.pos d⟩ ∈ W := by
  induction d with
  | zero => exact hm
  | succ d ih =>
    let p : ℕ+ := ⟨(m : ℕ) + d, Nat.add_pos_left m.pos d⟩
    have hsucc : (⟨(m : ℕ) + (d + 1), Nat.add_pos_left m.pos (d + 1)⟩ : ℕ+) = p + (1 : ℕ+) :=
      Subtype.ext rfl
    have hstep : posPow s (p + (1 : ℕ+)) = s * posPow s p := by
      rw [posPow_add_one, ← mul_posPow]
    rw [hsucc, hstep]
    exact hW_abs hsR ih

/-- For a nonempty finite family of subsets `W i` absorbing left multiplication by `R`,
`approxRadical R` commutes with `⋂ i, W i`. -/
theorem approxRadical_iInter {X ι : Type*} [Semigroup X] [Finite ι] [Nonempty ι]
    {R : Set X} {W : ι → Set X}
    (hW_abs : ∀ i, ∀ ⦃r w⦄, r ∈ R → w ∈ W i → r * w ∈ W i) :
    approxRadical R (⋂ i, W i) = ⋂ i, approxRadical R (W i) := by
  apply Set.Subset.antisymm (approxRadical_iInter_subset R W)
  intro s hs
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hs_all : ∀ i, s ∈ R ∧ ∃ n : ℕ+, posPow s n ∈ W i :=
    fun i ↦ mem_approxRadical_iff.mp (Set.mem_iInter.mp hs i)
  have hsR : s ∈ R := (hs_all i₀).1
  choose m hm using fun i ↦ (hs_all i).2
  cases nonempty_fintype ι
  let M : ℕ+ := Finset.univ.sup' Finset.univ_nonempty m
  refine mem_approxRadical_iff.mpr ⟨hsR, M, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hle : (m i : ℕ) ≤ M := Finset.le_sup' m (Finset.mem_univ i)
  have hM : (⟨(m i : ℕ) + ((M : ℕ) - (m i : ℕ)),
      Nat.add_pos_left (m i).pos _⟩ : ℕ+) = M :=
    Subtype.ext (Nat.add_sub_of_le hle)
  rw [← hM]
  exact posPow_add_nat_mem_of_mul_abs (hW_abs i) hsR (m i) (hm i) ((M : ℕ) - (m i : ℕ))

/-- For a nonempty finite family of approximate ideals `W i` of a multiplicatively closed subset
`R` each satisfying `(ofFeature Φ).closure (W i) ∩ R ⊆ W i`, `approxRadical R` commutes with
`⋂ i, W i`. -/
theorem approxRadical_iInter_of_sat {X Y ι : Type*} [Add X] [Neg X] [Semigroup X]
    [Finite ι] [Nonempty ι] {Φ : X → Y} {R : Set X} {W : ι → Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW : ∀ i, IsApproxIdeal Φ R (W i))
    (hW_sat : ∀ i, (ofFeature Φ).closure (W i) ∩ R ⊆ W i) :
    approxRadical R (⋂ i, W i) = ⋂ i, approxRadical R (W i) :=
  approxRadical_iInter fun i _ _ hr hw ↦
    hW_sat i ⟨(hW i).mul_mem_upperApprox hr hw, hR_mul hr ((hW i).subset hw)⟩

/-- A nonempty indexed intersection of approximate ideals of a subset `R` with additive inverse
cancellation `a + -a = 0` on `R` is an approximate ideal whenever `(ofFeature Φ).closure` commutes
with the intersection. -/
theorem isApproxIdeal_iInter {X Y ι : Type*} [Zero X] [Add X] [Neg X] [Mul X] [Nonempty ι]
    {Φ : X → Y} {R : Set X} {W : ι → Set X}
    (hR_inv : ∀ ⦃a⦄, a ∈ R → a + -a = 0)
    (hW : ∀ i, IsApproxIdeal Φ R (W i))
    (hUpper : (ofFeature Φ).closure (⋂ i, W i) = ⋂ i, (ofFeature Φ).closure (W i)) :
    IsApproxIdeal Φ R (⋂ i, W i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hzero : (0 : X) ∈ (ofFeature Φ).closure (⋂ i, W i) := by
    rw [hUpper]
    exact Set.mem_iInter.mpr fun i ↦
      zero_mem_upperApprox_of_isApproxIdeal_of_neg_cancel hR_inv (hW i)
  have hne : (⋂ i, W i).Nonempty := closure_ofFeature_nonempty_iff.mp ⟨0, hzero⟩
  refine isApproxIdeal_iff.mpr
    ⟨(Set.iInter_subset W i₀).trans (hW i₀).subset, hne, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [hUpper]
    exact Set.mem_iInter.mpr fun i ↦
      (hW i).add_mem_upperApprox (Set.mem_iInter.mp ha i) (Set.mem_iInter.mp hb i)
  · intro a ha
    exact Set.mem_iInter.mpr fun i ↦ (hW i).neg_mem (Set.mem_iInter.mp ha i)
  · intro r a hr ha
    rw [hUpper]
    exact Set.mem_iInter.mpr fun i ↦
      (hW i).mul_mem_upperApprox hr (Set.mem_iInter.mp ha i)

/-- A nonempty indexed intersection of approximate ideals of an approximate ring `R` is an
approximate ideal whenever `(ofFeature Φ).closure` commutes with the intersection. -/
theorem IsApproxRing.isApproxIdeal_iInter {X Y ι : Type*} [Zero X] [Add X] [Neg X] [Mul X]
    [Nonempty ι] {Φ : X → Y} {R : Set X} (hR : IsApproxRing Φ R) {W : ι → Set X}
    (hW : ∀ i, IsApproxIdeal Φ R (W i))
    (hUpper : (ofFeature Φ).closure (⋂ i, W i) = ⋂ i, (ofFeature Φ).closure (W i)) :
    IsApproxIdeal Φ R (⋂ i, W i) :=
  Papers.arxiv_2507_09357.isApproxIdeal_iInter
    (fun _ ha ↦ ((isApproxRing_iff.mp hR).2.2.2.2.2.2.1 ha).1) hW hUpper

/-- A nonempty finite intersection of approximate `P`-primary ideals absorbing left multiplication
by `R` (with additive inverse cancellation on `R`) is again an approximate `P`-primary ideal
whenever `(ofFeature Φ).closure` commutes with the intersection. -/
theorem isApproxPPrimaryIdeal_iInter {X Y ι : Type*} [Zero X] [Add X] [Neg X] [Semigroup X]
    [Finite ι] [Nonempty ι] {Φ : X → Y} {R P : Set X} {W : ι → Set X}
    (hR_inv : ∀ ⦃a⦄, a ∈ R → a + -a = 0)
    (hW : ∀ i, IsApproxPPrimaryIdeal Φ R P (W i))
    (hW_abs : ∀ i, ∀ ⦃r w⦄, r ∈ R → w ∈ W i → r * w ∈ W i)
    (hUpper : (ofFeature Φ).closure (⋂ i, W i) = ⋂ i, (ofFeature Φ).closure (W i)) :
    IsApproxPPrimaryIdeal Φ R P (⋂ i, W i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrad : approxRadical R (⋂ i, W i) = P := by
    rw [approxRadical_iInter hW_abs]
    simp_rw [(hW _).approxRadical_eq]
    exact Set.iInter_const P
  have hideal : IsApproxIdeal Φ R (⋂ i, W i) :=
    isApproxIdeal_iInter hR_inv (fun i ↦ (hW i).isApproxPrimaryIdeal.isApproxIdeal) hUpper
  refine isApproxPPrimaryIdeal_iff.mpr
    ⟨isApproxPrimaryIdeal_iff.mpr ⟨hideal, ?_⟩, (hW i₀).isApproxPrimeIdeal, hrad⟩
  intro s k hsR hkR hskU
  by_cases hs : s ∈ ⋂ i, W i
  · exact Or.inl hs
  · rw [Set.mem_iInter, not_forall] at hs
    rcases hs with ⟨j, hsj⟩
    rw [hUpper, Set.mem_iInter] at hskU
    rcases (hW j).isApproxPrimaryIdeal.mem_or_exists_posPow_mem hsR hkR (hskU j) with
      hsWj | ⟨m, hkmWj⟩
    · exact absurd hsWj hsj
    · have hkP : k ∈ P := by
        rw [← (hW j).approxRadical_eq]
        exact mem_approxRadical_iff.mpr ⟨hkR, m, hkmWj⟩
      rw [← hrad] at hkP
      exact Or.inr (mem_approxRadical_iff.mp hkP).2

/-- A nonempty finite intersection of approximate `P`-primary ideals absorbing left multiplication
by an approximate ring `R` is again an approximate `P`-primary ideal whenever
`(ofFeature Φ).closure` commutes with the intersection. -/
theorem IsApproxRing.isApproxPPrimaryIdeal_iInter {X Y ι : Type*} [Zero X] [Add X] [Neg X]
    [Semigroup X] [Finite ι] [Nonempty ι] {Φ : X → Y} {R P : Set X} (hR : IsApproxRing Φ R)
    {W : ι → Set X}
    (hW : ∀ i, IsApproxPPrimaryIdeal Φ R P (W i))
    (hW_abs : ∀ i, ∀ ⦃r w⦄, r ∈ R → w ∈ W i → r * w ∈ W i)
    (hUpper : (ofFeature Φ).closure (⋂ i, W i) = ⋂ i, (ofFeature Φ).closure (W i)) :
    IsApproxPPrimaryIdeal Φ R P (⋂ i, W i) :=
  Papers.arxiv_2507_09357.isApproxPPrimaryIdeal_iInter
    (fun _ ha ↦ ((isApproxRing_iff.mp hR).2.2.2.2.2.2.1 ha).1) hW hW_abs hUpper

/-- A nonempty finite intersection of approximate `P`-primary ideals of a multiplicatively closed
subset `R` with additive inverse cancellation on `R`, each satisfying
`(ofFeature Φ).closure (W i) ∩ R ⊆ W i`, is again an approximate `P`-primary ideal whenever
`(ofFeature Φ).closure` commutes with the intersection. -/
theorem isApproxPPrimaryIdeal_iInter_of_sat {X Y ι : Type*} [Zero X] [Add X] [Neg X] [Semigroup X]
    [Finite ι] [Nonempty ι] {Φ : X → Y} {R P : Set X} {W : ι → Set X}
    (hR_inv : ∀ ⦃a⦄, a ∈ R → a + -a = 0)
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW : ∀ i, IsApproxPPrimaryIdeal Φ R P (W i))
    (hW_sat : ∀ i, (ofFeature Φ).closure (W i) ∩ R ⊆ W i)
    (hUpper : (ofFeature Φ).closure (⋂ i, W i) = ⋂ i, (ofFeature Φ).closure (W i)) :
    IsApproxPPrimaryIdeal Φ R P (⋂ i, W i) :=
  isApproxPPrimaryIdeal_iInter hR_inv hW
    (fun i _ _ hr hw ↦ hW_sat i
      ⟨(hW i).isApproxPrimaryIdeal.isApproxIdeal.mul_mem_upperApprox hr hw,
        hR_mul hr ((hW i).isApproxPrimaryIdeal.isApproxIdeal.subset hw)⟩)
    hUpper

/-- A nonempty finite intersection of approximate `P`-primary ideals of a multiplicatively closed
approximate ring `R` each satisfying `(ofFeature Φ).closure (W i) ∩ R ⊆ W i` is again an
approximate `P`-primary ideal whenever `(ofFeature Φ).closure` commutes with the intersection. -/
theorem IsApproxRing.isApproxPPrimaryIdeal_iInter_of_sat {X Y ι : Type*} [Zero X] [Add X] [Neg X]
    [Semigroup X] [Finite ι] [Nonempty ι] {Φ : X → Y} {R P : Set X} (hR : IsApproxRing Φ R)
    {W : ι → Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW : ∀ i, IsApproxPPrimaryIdeal Φ R P (W i))
    (hW_sat : ∀ i, (ofFeature Φ).closure (W i) ∩ R ⊆ W i)
    (hUpper : (ofFeature Φ).closure (⋂ i, W i) = ⋂ i, (ofFeature Φ).closure (W i)) :
    IsApproxPPrimaryIdeal Φ R P (⋂ i, W i) :=
  Papers.arxiv_2507_09357.isApproxPPrimaryIdeal_iInter_of_sat
    (fun _ ha ↦ ((isApproxRing_iff.mp hR).2.2.2.2.2.2.1 ha).1) hR_mul hW hW_sat hUpper

/-- For a proper approximate prime ideal `P ≠ R` in a multiplicatively closed subset `R` of a
commutative semigroup with additive inverse cancellation, any nonempty finite intersection of
approximate `P`-primary ideals `W i` is approximate `P`-primary whenever `(ofFeature Φ).closure`
commutes with the intersection (without assuming `R`-absorption or relative saturation). -/
theorem isApproxPPrimaryIdeal_iInter_of_proper {X Y ι : Type*} [Zero X] [Add X] [Neg X]
    [CommSemigroup X] [Finite ι] [Nonempty ι] {Φ : X → Y} {R P : Set X} {W : ι → Set X}
    (hR_inv : ∀ ⦃a⦄, a ∈ R → a + -a = 0)
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hP_prop : P ≠ R)
    (hW : ∀ i, IsApproxPPrimaryIdeal Φ R P (W i))
    (hUpper : (ofFeature Φ).closure (⋂ i, W i) = ⋂ i, (ofFeature Φ).closure (W i)) :
    IsApproxPPrimaryIdeal Φ R P (⋂ i, W i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hPR : P ⊆ R := (hW i₀).isApproxPrimeIdeal.isApproxIdeal.subset
  have hnot : ¬ (R ⊆ P) := fun h ↦ hP_prop (Set.Subset.antisymm hPR h)
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨b, hbR, hbP⟩
  have hW_abs : ∀ i, ∀ ⦃r w⦄, r ∈ R → w ∈ W i → r * w ∈ W i := by
    intro i r w hr hw
    have hwR : w ∈ R := (hW i).isApproxPrimaryIdeal.isApproxIdeal.subset hw
    have hcl : (r * b) * w ∈ (ofFeature Φ).closure (W i) :=
      (hW i).isApproxPrimaryIdeal.isApproxIdeal.mul_mem_upperApprox (hR_mul hr hbR) hw
    have hcl' : (r * w) * b ∈ (ofFeature Φ).closure (W i) := by
      have heq : (r * w) * b = (r * b) * w := by rw [mul_assoc, mul_comm w b, ← mul_assoc]
      rwa [heq]
    rcases (hW i).isApproxPrimaryIdeal.mem_or_exists_posPow_mem (hR_mul hr hwR) hbR hcl' with
      h | ⟨n, hbn⟩
    · exact h
    · have hbRad : b ∈ approxRadical R (W i) := mem_approxRadical_iff.mpr ⟨hbR, n, hbn⟩
      rw [(hW i).approxRadical_eq] at hbRad
      exact False.elim (hbP hbRad)
  exact isApproxPPrimaryIdeal_iInter hR_inv hW hW_abs hUpper

/-- For a proper approximate prime ideal `P ≠ R` in a multiplicatively closed approximate
commutative ring `R`, any nonempty finite intersection of approximate `P`-primary ideals `W i` is
approximate `P`-primary whenever `(ofFeature Φ).closure` commutes with the intersection. -/
theorem IsApproxRing.isApproxPPrimaryIdeal_iInter_of_proper {X Y ι : Type*} [Zero X] [Add X] [Neg X]
    [CommSemigroup X] [Finite ι] [Nonempty ι] {Φ : X → Y} {R P : Set X} (hR : IsApproxRing Φ R)
    {W : ι → Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hP_prop : P ≠ R)
    (hW : ∀ i, IsApproxPPrimaryIdeal Φ R P (W i))
    (hUpper : (ofFeature Φ).closure (⋂ i, W i) = ⋂ i, (ofFeature Φ).closure (W i)) :
    IsApproxPPrimaryIdeal Φ R P (⋂ i, W i) :=
  Papers.arxiv_2507_09357.isApproxPPrimaryIdeal_iInter_of_proper
    (fun _ ha ↦ ((isApproxRing_iff.mp hR).2.2.2.2.2.2.1 ha).1) hR_mul hP_prop hW hUpper

end Intersections

section ColonIdeals

/-- If `R` and `W` are closed under negation in an ambient ring, then `approxColon R W s` is closed
under negation. -/
theorem neg_mem_approxColon {X : Type*} [Ring X] {R W : Set X}
    (hR_neg : ∀ ⦃a⦄, a ∈ R → -a ∈ R)
    (hW_neg : ∀ ⦃a⦄, a ∈ W → -a ∈ W)
    {s l : X} (hl : l ∈ approxColon R W s) :
    -l ∈ approxColon R W s := by
  rcases mem_approxColon_iff.mp hl with ⟨hlR, hslW⟩
  refine mem_approxColon_iff.mpr ⟨hR_neg hlR, ?_⟩
  rw [mul_neg]
  exact hW_neg hslW

/-- An approximate ideal `W` of a multiplicatively closed subset `R` satisfying
`(ofFeature Φ).closure W ∩ R ⊆ W` is contained in `approxColon R W s` for every `s ∈ R`. -/
theorem IsApproxIdeal.subset_approxColon {X Y : Type*} [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R W : Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW : IsApproxIdeal Φ R W)
    (hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W)
    {s : X} (hs : s ∈ R) :
    W ⊆ approxColon R W s :=
  fun _ hw ↦ mem_approxColon_iff.mpr
    ⟨hW.subset hw, hW_sat ⟨hW.mul_mem_upperApprox hs hw, hR_mul hs (hW.subset hw)⟩⟩

/-- Under a ring homomorphism `Φ`, relative saturation `(ofFeature Φ).closure W ∩ R ⊆ W` inside a
multiplicatively closed subset `R` lifts to `approxColon R W s` for every `s ∈ R`. -/
theorem upperApprox_approxColon_inter_subset {X Y : Type*} [CommRing X] [Ring Y]
    {Φ : X →+* Y} {R W : Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W)
    {s : X} (hs : s ∈ R) :
    (ofFeature Φ).closure (approxColon R W s) ∩ R ⊆ approxColon R W s := by
  rintro x ⟨hxU, hxR⟩
  rcases mem_closure_ofFeature_iff_exists.mp hxU with ⟨y, hyCol, hyx⟩
  rcases mem_approxColon_iff.mp hyCol with ⟨-, hsyW⟩
  refine mem_approxColon_iff.mpr ⟨hxR, hW_sat ⟨?_, hR_mul hs hxR⟩⟩
  refine mem_closure_ofFeature_iff_exists.mpr ⟨s * y, hsyW, ?_⟩
  rw [map_mul, map_mul, hyx]

/-- Under a ring homomorphism `Φ`, for an approximate ideal `W` of a multiplicatively closed
approximate commutative ring `R` satisfying `(ofFeature Φ).closure W ∩ R ⊆ W` and any `s ∈ R`,
the colon set `approxColon R W s` is an approximate ideal of `R`. -/
theorem IsApproxIdeal.isApproxIdeal_approxColon {X Y : Type*} [CommRing X] [Ring Y]
    {Φ : X →+* Y} {R W : Set X}
    (hR : IsApproxCommRing Φ R)
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hW : IsApproxIdeal Φ R W)
    (hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W)
    {s : X} (hs : s ∈ R) :
    IsApproxIdeal Φ R (approxColon R W s) := by
  refine isApproxIdeal_iff.mpr ⟨approxColon_subset_left R W s,
    hW.nonempty.mono (hW.subset_approxColon hR_mul hW_sat hs), ?_, ?_, ?_⟩
  · intro a b ha hb
    rcases mem_approxColon_iff.mp ha with ⟨haR, hsaW⟩
    rcases mem_approxColon_iff.mp hb with ⟨hbR, hsbW⟩
    rcases mem_closure_ofFeature_iff_exists.mp (hR.isApproxRing.add_mem_upperApprox haR hbR) with
      ⟨t, htR, htab⟩
    have hsab_upper : s * (a + b) ∈ (ofFeature Φ).closure W := by
      rw [mul_add]
      exact hW.add_mem_upperApprox hsaW hsbW
    rcases mem_closure_ofFeature_iff_exists.mp hsab_upper with ⟨w, hwW, hwsab⟩
    have hst_upper : s * t ∈ (ofFeature Φ).closure W := by
      refine mem_closure_ofFeature_iff_exists.mpr ⟨w, hwW, ?_⟩
      rw [hwsab, map_mul, map_mul, htab]
    have ht_col : t ∈ approxColon R W s :=
      mem_approxColon_iff.mpr ⟨htR, hW_sat ⟨hst_upper, hR_mul hs htR⟩⟩
    exact mem_closure_ofFeature_iff_exists.mpr ⟨t, ht_col, htab⟩
  · intro a ha
    exact neg_mem_approxColon (fun _ hx ↦ hR.isApproxRing.neg_mem hx)
      (fun _ hx ↦ hW.neg_mem hx) ha
  · intro r l hrR hl
    rcases mem_approxColon_iff.mp hl with ⟨hlR, hslW⟩
    have hsrl_upper : s * (r * l) ∈ (ofFeature Φ).closure W := by
      rw [mul_left_comm]
      exact hW.mul_mem_upperApprox hrR hslW
    have hrlR : r * l ∈ R := hR_mul hrR hlR
    have hrl_col : r * l ∈ approxColon R W s :=
      mem_approxColon_iff.mpr ⟨hrlR, hW_sat ⟨hsrl_upper, hR_mul hs hrlR⟩⟩
    exact subset_closure_ofFeature Φ (approxColon R W s) hrl_col

/-- For any nonempty index type `ι`, the colon construction `approxColon R · s` commutes with
indexed intersections `⋂ i, W i`. -/
theorem approxColon_iInter {X ι : Type*} [Mul X] [Nonempty ι] (R : Set X) (W : ι → Set X)
    (s : X) :
    approxColon R (⋂ i, W i) s = ⋂ i, approxColon R (W i) s := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext k
  simp only [mem_approxColon_iff, Set.mem_iInter]
  exact ⟨fun ⟨hkR, hsk⟩ i ↦ ⟨hkR, hsk i⟩, fun h ↦ ⟨(h i₀).1, fun i ↦ (h i).2⟩⟩

end ColonIdeals

end Papers.arxiv_2507_09357

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces", arXiv:2507.09357 (v1), https://arxiv.org/abs/2507.09357v1. Original paper copyright (c)
2025 Maram Almahariq, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2507_09357.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Approximate Ideals, Ring-Homomorphism Closure, and Quotient Probes

This module formalizes Definitions 3–11, ring-homomorphism closure for `(ofFeature Φ).closure`,
and quotient probe descent on `X ⧸ I` from Maram Almahariq, *"On approximately ideals: primary
and 1-absorbing ideals in descriptive relator spaces"* (`arXiv:2507.09357v1`).

## Main declarations

* `Papers.arxiv_2507_09357.IsApproxIdeal`, `IsApproxProperIdeal`, `IsApproxPrimeIdeal`,
  `IsApproxIntegralDomain`, `IsApproxPrimaryIdeal`, `IsApproxNilpotent`, `approxRadical`,
  `IsApproxPPrimaryIdeal`, `approxColon`, `IsApproxSemiPrimaryIdeal`,
  `EveryApproxSemiPrimaryIsPrimary`, `IsApproxUnit`, `IsApproxOneAbsorbingPrimaryIdeal`,
  `IsApproxIrreducible`: approximate ideal classes, radicals, colon sets, units, and irreducibles.
* `Papers.arxiv_2507_09357.upperApproxIdeal`, `quotientProbe`,
  `upperApprox_quotientProbe_image`, `IsApproxUnitalCommRing.quotient_image`: ring-homomorphism
  closure for `(ofFeature Φ).closure` and quotient probe descent on `X ⧸ I`.

## Source correspondence

* Section 1, Definitions 3–5: `IsApproxPrimeIdeal`, `IsApproxIntegralDomain`, `IsApproxIdeal`.
* Section 2.1, Definitions 6–8, `r(W)`, `W : s`: `IsApproxPrimaryIdeal`, `IsApproxNilpotent`,
  `approxRadical`, `IsApproxPPrimaryIdeal`, `approxColon`.
* Section 2.2, Definition 9 & Proposition 3 property: `IsApproxSemiPrimaryIdeal`,
  `IsApproxProperIdeal`, `EveryApproxSemiPrimaryIsPrimary`.
* Section 2.3, Definitions 10–11: `IsApproxUnit`, `IsApproxOneAbsorbingPrimaryIdeal`,
  `IsApproxIrreducible`.
-/

public section

namespace Papers.arxiv_2507_09357

open CechProximity
open scoped Papers.arxiv_2507_09357

section ApproxIdeals

variable {X Y : Type*}

/-- Approximate ideal `Q` of `R`: nonempty `Q ⊆ R` closed under `-` with `+` and `R * Q` in
`(ofFeature Φ).closure Q`. -/
def IsApproxIdeal [Add X] [Neg X] [Mul X] (Φ : X → Y) (R Q : Set X) : Prop :=
  Q ⊆ R ∧ Q.Nonempty ∧ (∀ ⦃a b⦄, a ∈ Q → b ∈ Q → a + b ∈ (ofFeature Φ).closure Q) ∧
    (∀ ⦃a⦄, a ∈ Q → -a ∈ Q) ∧ (∀ ⦃r a⦄, r ∈ R → a ∈ Q → r * a ∈ (ofFeature Φ).closure Q)

/-- Explicit unfolding characterization of `IsApproxIdeal`. -/
theorem isApproxIdeal_def [Add X] [Neg X] [Mul X] (Φ : X → Y) (R Q : Set X) :
    IsApproxIdeal Φ R Q ↔ Q ⊆ R ∧ Q.Nonempty ∧
      (∀ ⦃a b⦄, a ∈ Q → b ∈ Q → a + b ∈ (ofFeature Φ).closure Q) ∧ (∀ ⦃a⦄, a ∈ Q → -a ∈ Q) ∧
      (∀ ⦃r a⦄, r ∈ R → a ∈ Q → r * a ∈ (ofFeature Φ).closure Q) := Iff.rfl

@[grind =]
theorem isApproxIdeal_iff [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X} :
    IsApproxIdeal Φ R Q ↔ Q ⊆ R ∧ Q.Nonempty ∧
      (∀ ⦃a b⦄, a ∈ Q → b ∈ Q → a + b ∈ (ofFeature Φ).closure Q) ∧ (∀ ⦃a⦄, a ∈ Q → -a ∈ Q) ∧
      (∀ ⦃r a⦄, r ∈ R → a ∈ Q → r * a ∈ (ofFeature Φ).closure Q) := Iff.rfl

/-- An approximate ideal `Q` of `R` is a subset of `R`. -/
theorem IsApproxIdeal.subset [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ : IsApproxIdeal Φ R Q) : Q ⊆ R := hQ.1

/-- Every approximate ideal is nonempty. -/
theorem IsApproxIdeal.nonempty [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ : IsApproxIdeal Φ R Q) : Q.Nonempty := hQ.2.1

/-- Sums of elements of an approximate ideal lie in `(ofFeature Φ).closure Q`. -/
theorem IsApproxIdeal.add_mem_upperApprox [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ : IsApproxIdeal Φ R Q) {a b : X} (ha : a ∈ Q) (hb : b ∈ Q) :
    a + b ∈ (ofFeature Φ).closure Q := hQ.2.2.1 ha hb

/-- Negatives of elements of an approximate ideal belong to the ideal itself. -/
theorem IsApproxIdeal.neg_mem [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ : IsApproxIdeal Φ R Q) {a : X} (ha : a ∈ Q) : -a ∈ Q := hQ.2.2.2.1 ha

/-- Left multiplication by `r ∈ R` maps `a ∈ Q` into `(ofFeature Φ).closure Q`. -/
theorem IsApproxIdeal.mul_mem_upperApprox [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ : IsApproxIdeal Φ R Q) {r a : X} (hr : r ∈ R) (ha : a ∈ Q) :
    r * a ∈ (ofFeature Φ).closure Q := hQ.2.2.2.2 hr ha

/-- Right multiplication by `r ∈ R` in an approximate commutative ring maps `a ∈ Q` into
`(ofFeature Φ).closure Q`. -/
theorem IsApproxIdeal.mul_right_mem_upperApprox [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R Q : Set X} (hR : IsApproxCommRing Φ R) (hQ : IsApproxIdeal Φ R Q)
    {a r : X} (ha : a ∈ Q) (hr : r ∈ R) : a * r ∈ (ofFeature Φ).closure Q := by
  rw [hR.mul_comm (hQ.subset ha) hr]
  exact hQ.mul_mem_upperApprox hr ha

/-- Proper approximate ideal `Q` of `R`: an approximate ideal strictly unequal to `R`. -/
def IsApproxProperIdeal [Add X] [Neg X] [Mul X] (Φ : X → Y) (R Q : Set X) : Prop :=
  IsApproxIdeal Φ R Q ∧ Q ≠ R

/-- Explicit unfolding characterization of `IsApproxProperIdeal`. -/
theorem isApproxProperIdeal_def [Add X] [Neg X] [Mul X] (Φ : X → Y) (R Q : Set X) :
    IsApproxProperIdeal Φ R Q ↔ IsApproxIdeal Φ R Q ∧ Q ≠ R := Iff.rfl

@[grind =]
theorem isApproxProperIdeal_iff [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X} :
    IsApproxProperIdeal Φ R Q ↔ IsApproxIdeal Φ R Q ∧ Q ≠ R := Iff.rfl

/-- Underlying approximate ideal of a proper approximate ideal. -/
theorem IsApproxProperIdeal.isApproxIdeal [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ : IsApproxProperIdeal Φ R Q) : IsApproxIdeal Φ R Q := hQ.1

/-- Inequality `Q ≠ R` for a proper approximate ideal. -/
theorem IsApproxProperIdeal.ne [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ : IsApproxProperIdeal Φ R Q) : Q ≠ R := hQ.2

/-- Strict inclusion `Q ⊂ R` for a proper approximate ideal. -/
theorem IsApproxProperIdeal.ssubset [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ : IsApproxProperIdeal Φ R Q) : Q ⊂ R := ssubset_of_subset_of_ne hQ.1.subset hQ.2

/-- Approximate prime ideal `W` of `R`: an approximate ideal such that `a * b ∈ (ofFeature
Φ).closure W` with `a, b ∈ R` implies `a ∈ W` or `b ∈ W`. -/
def IsApproxPrimeIdeal [Add X] [Neg X] [Mul X] (Φ : X → Y) (R W : Set X) : Prop :=
  IsApproxIdeal Φ R W ∧ ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ (ofFeature Φ).closure W → a ∈ W ∨ b ∈ W

/-- Explicit unfolding characterization of `IsApproxPrimeIdeal`. -/
theorem isApproxPrimeIdeal_def [Add X] [Neg X] [Mul X] (Φ : X → Y) (R W : Set X) :
    IsApproxPrimeIdeal Φ R W ↔ IsApproxIdeal Φ R W ∧
      ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ (ofFeature Φ).closure W → a ∈ W ∨ b ∈ W := Iff.rfl

@[grind =]
theorem isApproxPrimeIdeal_iff [Add X] [Neg X] [Mul X] {Φ : X → Y} {R W : Set X} :
    IsApproxPrimeIdeal Φ R W ↔ IsApproxIdeal Φ R W ∧
      ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ (ofFeature Φ).closure W → a ∈ W ∨ b ∈ W := Iff.rfl

/-- Underlying approximate ideal of an approximate prime ideal. -/
theorem IsApproxPrimeIdeal.isApproxIdeal [Add X] [Neg X] [Mul X] {Φ : X → Y} {R W : Set X}
    (hW : IsApproxPrimeIdeal Φ R W) : IsApproxIdeal Φ R W := hW.1

/-- Primality elimination rule for `a * b ∈ (ofFeature Φ).closure W`. -/
theorem IsApproxPrimeIdeal.mem_or_mem [Add X] [Neg X] [Mul X] {Φ : X → Y} {R W : Set X}
    (hW : IsApproxPrimeIdeal Φ R W) {a b : X} (ha : a ∈ R) (hb : b ∈ R)
    (hab : a * b ∈ (ofFeature Φ).closure W) : a ∈ W ∨ b ∈ W := hW.2 ha hb hab

/-- Approximate integral domain: approximate commutative ring `R` with no nontrivial zero
products in `(ofFeature Φ).closure R`. -/
def IsApproxIntegralDomain [Zero X] [Add X] [Neg X] [Mul X] (Φ : X → Y) (R : Set X) : Prop :=
  IsApproxCommRing Φ R ∧
    ∀ ⦃m n⦄, m ∈ R → n ∈ R → m * n ∈ (ofFeature Φ).closure R → m * n = 0 → m = 0 ∨ n = 0

/-- Explicit unfolding characterization of `IsApproxIntegralDomain`. -/
theorem isApproxIntegralDomain_def [Zero X] [Add X] [Neg X] [Mul X] (Φ : X → Y) (R : Set X) :
    IsApproxIntegralDomain Φ R ↔ IsApproxCommRing Φ R ∧ ∀ ⦃m n⦄, m ∈ R → n ∈ R →
      m * n ∈ (ofFeature Φ).closure R → m * n = 0 → m = 0 ∨ n = 0 := Iff.rfl

@[grind =]
theorem isApproxIntegralDomain_iff [Zero X] [Add X] [Neg X] [Mul X] {Φ : X → Y} {R : Set X} :
    IsApproxIntegralDomain Φ R ↔ IsApproxCommRing Φ R ∧ ∀ ⦃m n⦄, m ∈ R → n ∈ R →
      m * n ∈ (ofFeature Φ).closure R → m * n = 0 → m = 0 ∨ n = 0 := Iff.rfl

/-- Underlying approximate commutative ring of an approximate integral domain. -/
theorem IsApproxIntegralDomain.isApproxCommRing [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxIntegralDomain Φ R) : IsApproxCommRing Φ R := hR.1

/-- Zero-product cancellation rule in an approximate integral domain. -/
theorem IsApproxIntegralDomain.eq_zero_or_eq_zero [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxIntegralDomain Φ R) {m n : X} (hm : m ∈ R)
    (hn : n ∈ R) (hmn_approx : m * n ∈ (ofFeature Φ).closure R) (hmn_zero : m * n = 0) :
    m = 0 ∨ n = 0 := hR.2 hm hn hmn_approx hmn_zero

/-- When `0 ∈ R` and `(ofFeature Φ).closure {0} = {0}`, `R` is an approximate integral domain iff
`{0}` is an approximate prime ideal of `R`. -/
theorem isApproxIntegralDomain_iff_zero_isApproxPrimeIdeal [MulZeroClass X] [Add X] [Neg X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxCommRing Φ R) (h0 : (0 : X) ∈ R)
    (h0_approx : (ofFeature Φ).closure ({0} : Set X) = {0}) :
    IsApproxIntegralDomain Φ R ↔ IsApproxPrimeIdeal Φ R {0} := by
  rcases isApproxRing_iff.mp hR.isApproxRing with ⟨-, -, -, -, hzero_id, hneg, hinv, -, -⟩
  have hzero_add : (0 : X) + 0 = 0 := (hzero_id h0).1
  have hneg_zero : -(0 : X) = 0 := ((hzero_id (hneg h0)).1).symm.trans (hinv h0).2
  have hideal : IsApproxIdeal Φ R {0} := by
    refine ⟨Set.singleton_subset_iff.mpr h0, Set.singleton_nonempty 0, ?_, ?_, ?_⟩
    · rintro a b rfl rfl; rw [hzero_add]; exact subset_closure_ofFeature Φ {0} rfl
    · rintro a rfl; simpa using hneg_zero
    · rintro r a - rfl; rw [mul_zero]; exact subset_closure_ofFeature Φ {0} rfl
  refine ⟨fun hd ↦ ⟨hideal, fun a b ha hb hab ↦ ?_⟩, fun hp ↦ ⟨hR, fun m n hm hn _ hmn ↦ ?_⟩⟩
  · rw [h0_approx, Set.mem_singleton_iff] at hab
    simpa using hd.eq_zero_or_eq_zero ha hb
      (hd.isApproxCommRing.isApproxRing.mul_mem_upperApprox ha hb) hab
  · simpa using hp.mem_or_mem hm hn (subset_closure_ofFeature Φ {0} (by simpa using hmn))

/-- Approximate primary ideal `W` of `R`: an approximate ideal such that `a * b ∈ (ofFeature
Φ).closure W` with `a, b ∈ R` implies `a ∈ W` or `posPow b n ∈ W` for some `n : ℕ+`. -/
def IsApproxPrimaryIdeal [Add X] [Neg X] [Mul X] (Φ : X → Y) (R W : Set X) : Prop :=
  IsApproxIdeal Φ R W ∧
    ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ (ofFeature Φ).closure W → a ∈ W ∨ ∃ n : ℕ+, posPow b n ∈ W

/-- Explicit unfolding characterization of `IsApproxPrimaryIdeal`. -/
theorem isApproxPrimaryIdeal_def [Add X] [Neg X] [Mul X] (Φ : X → Y) (R W : Set X) :
    IsApproxPrimaryIdeal Φ R W ↔ IsApproxIdeal Φ R W ∧ ∀ ⦃a b⦄, a ∈ R → b ∈ R →
      a * b ∈ (ofFeature Φ).closure W → a ∈ W ∨ ∃ n : ℕ+, posPow b n ∈ W := Iff.rfl

@[grind =]
theorem isApproxPrimaryIdeal_iff [Add X] [Neg X] [Mul X] {Φ : X → Y} {R W : Set X} :
    IsApproxPrimaryIdeal Φ R W ↔ IsApproxIdeal Φ R W ∧ ∀ ⦃a b⦄, a ∈ R → b ∈ R →
      a * b ∈ (ofFeature Φ).closure W → a ∈ W ∨ ∃ n : ℕ+, posPow b n ∈ W := Iff.rfl

/-- Underlying approximate ideal of an approximate primary ideal. -/
theorem IsApproxPrimaryIdeal.isApproxIdeal [Add X] [Neg X] [Mul X] {Φ : X → Y} {R W : Set X}
    (hW : IsApproxPrimaryIdeal Φ R W) : IsApproxIdeal Φ R W := hW.1

/-- Primary elimination rule for `a * b ∈ (ofFeature Φ).closure W`. -/
theorem IsApproxPrimaryIdeal.mem_or_exists_posPow_mem [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R W : Set X} (hW : IsApproxPrimaryIdeal Φ R W) {a b : X} (ha : a ∈ R)
    (hb : b ∈ R) (hab : a * b ∈ (ofFeature Φ).closure W) : a ∈ W ∨ ∃ n : ℕ+, posPow b n ∈ W :=
  hW.2 ha hb hab

/-- Approximate nilpotent element `s ∈ R`: some positive power `posPow s m` lies in
`(ofFeature Φ).closure R` and equals `0`. -/
def IsApproxNilpotent [Zero X] [Mul X] (Φ : X → Y) (R : Set X) (s : X) : Prop :=
  s ∈ R ∧ ∃ m : ℕ+, posPow s m ∈ (ofFeature Φ).closure R ∧ posPow s m = 0

/-- Explicit unfolding characterization of `IsApproxNilpotent`. -/
theorem isApproxNilpotent_def [Zero X] [Mul X] (Φ : X → Y) (R : Set X) (s : X) :
    IsApproxNilpotent Φ R s ↔
      s ∈ R ∧ ∃ m : ℕ+, posPow s m ∈ (ofFeature Φ).closure R ∧ posPow s m = 0 := Iff.rfl

@[grind =]
theorem isApproxNilpotent_iff [Zero X] [Mul X] {Φ : X → Y} {R : Set X} {s : X} :
    IsApproxNilpotent Φ R s ↔
      s ∈ R ∧ ∃ m : ℕ+, posPow s m ∈ (ofFeature Φ).closure R ∧ posPow s m = 0 := Iff.rfl

/-- An approximate nilpotent element of `R` belongs to `R`. -/
theorem IsApproxNilpotent.mem [Zero X] [Mul X] {Φ : X → Y} {R : Set X} {s : X}
    (hs : IsApproxNilpotent Φ R s) : s ∈ R := hs.1

/-- Radical `r(W)` of `W` inside `R`: all `s ∈ R` with a positive power `posPow s n` in `W`. -/
def approxRadical [Mul X] (R W : Set X) : Set X := {s ∈ R | ∃ n : ℕ+, posPow s n ∈ W}

/-- Explicit set-builder formula for `approxRadical`. -/
theorem approxRadical_def [Mul X] (R W : Set X) :
    approxRadical R W = {s ∈ R | ∃ n : ℕ+, posPow s n ∈ W} := by rfl

@[grind =]
theorem mem_approxRadical_iff [Mul X] {R W : Set X} {s : X} :
    s ∈ approxRadical R W ↔ s ∈ R ∧ ∃ n : ℕ+, posPow s n ∈ W := Iff.rfl

/-- The radical `approxRadical R W` is always contained in `R`. -/
theorem approxRadical_subset_left [Mul X] (R W : Set X) : approxRadical R W ⊆ R := fun _ h ↦ h.1

/-- Any subset `W ⊆ R` is contained in its radical `approxRadical R W`. -/
theorem subset_approxRadical [Mul X] {R W : Set X} (hWR : W ⊆ R) : W ⊆ approxRadical R W :=
  fun _ hs ↦ ⟨hWR hs, 1, by simpa using hs⟩

/-- Radical `approxRadical R` is monotone in its right argument. -/
theorem approxRadical_mono_right [Mul X] (R : Set X) : Monotone (approxRadical R) :=
  fun _ _ h₁₂ _ ⟨hsR, n, hsn⟩ ↦ ⟨hsR, n, h₁₂ hsn⟩

/-- Approximate `P`-primary ideal: `W` is approximate primary, `P` is approximate prime, and
`approxRadical R W = P`. -/
def IsApproxPPrimaryIdeal [Add X] [Neg X] [Mul X] (Φ : X → Y) (R P W : Set X) : Prop :=
  IsApproxPrimaryIdeal Φ R W ∧ IsApproxPrimeIdeal Φ R P ∧ approxRadical R W = P

/-- Explicit unfolding characterization of `IsApproxPPrimaryIdeal`. -/
theorem isApproxPPrimaryIdeal_def [Add X] [Neg X] [Mul X] (Φ : X → Y) (R P W : Set X) :
    IsApproxPPrimaryIdeal Φ R P W ↔
      IsApproxPrimaryIdeal Φ R W ∧ IsApproxPrimeIdeal Φ R P ∧ approxRadical R W = P := Iff.rfl

@[grind =]
theorem isApproxPPrimaryIdeal_iff [Add X] [Neg X] [Mul X] {Φ : X → Y} {R P W : Set X} :
    IsApproxPPrimaryIdeal Φ R P W ↔
      IsApproxPrimaryIdeal Φ R W ∧ IsApproxPrimeIdeal Φ R P ∧ approxRadical R W = P := Iff.rfl

/-- Underlying approximate primary ideal of an approximate `P`-primary ideal. -/
theorem IsApproxPPrimaryIdeal.isApproxPrimaryIdeal [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R P W : Set X} (hW : IsApproxPPrimaryIdeal Φ R P W) :
    IsApproxPrimaryIdeal Φ R W := hW.1

/-- Underlying approximate prime radical ideal `P` of an approximate `P`-primary ideal. -/
theorem IsApproxPPrimaryIdeal.isApproxPrimeIdeal [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R P W : Set X} (hW : IsApproxPPrimaryIdeal Φ R P W) :
    IsApproxPrimeIdeal Φ R P := hW.2.1

/-- Radical identity `approxRadical R W = P` for an approximate `P`-primary ideal. -/
theorem IsApproxPPrimaryIdeal.approxRadical_eq [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R P W : Set X} (hW : IsApproxPPrimaryIdeal Φ R P W) :
    approxRadical R W = P := hW.2.2

/-- Colon subset `W : s` inside `R`, consisting of all `l ∈ R` such that `s * l ∈ W`. -/
def approxColon [Mul X] (R W : Set X) (s : X) : Set X := {l ∈ R | s * l ∈ W}

/-- Explicit set-builder formula for `approxColon`. -/
theorem approxColon_def [Mul X] (R W : Set X) (s : X) :
    approxColon R W s = {l ∈ R | s * l ∈ W} := by rfl

@[grind =]
theorem mem_approxColon_iff [Mul X] {R W : Set X} {s l : X} :
    l ∈ approxColon R W s ↔ l ∈ R ∧ s * l ∈ W := Iff.rfl

/-- The colon set `approxColon R W s` is contained in `R`. -/
theorem approxColon_subset_left [Mul X] (R W : Set X) (s : X) : approxColon R W s ⊆ R :=
  fun _ hl ↦ hl.1

/-- The colon construction `approxColon R W s` is monotone in `W`. -/
theorem approxColon_mono_right [Mul X] (R : Set X) (s : X) : Monotone (fun W ↦ approxColon R W s) :=
  fun _ _ h₁₂ _ ⟨hlR, hsl⟩ ↦ ⟨hlR, h₁₂ hsl⟩

/-- Approximate semi-primary ideal `O` of `R`: approximate ideal with approximate prime radical
`approxRadical R O`. -/
def IsApproxSemiPrimaryIdeal [Add X] [Neg X] [Mul X] (Φ : X → Y) (R O : Set X) : Prop :=
  IsApproxIdeal Φ R O ∧ IsApproxPrimeIdeal Φ R (approxRadical R O)

/-- Explicit unfolding characterization of `IsApproxSemiPrimaryIdeal`. -/
theorem isApproxSemiPrimaryIdeal_def [Add X] [Neg X] [Mul X] (Φ : X → Y) (R O : Set X) :
    IsApproxSemiPrimaryIdeal Φ R O ↔
      IsApproxIdeal Φ R O ∧ IsApproxPrimeIdeal Φ R (approxRadical R O) := Iff.rfl

@[grind =]
theorem isApproxSemiPrimaryIdeal_iff [Add X] [Neg X] [Mul X] {Φ : X → Y} {R O : Set X} :
    IsApproxSemiPrimaryIdeal Φ R O ↔
      IsApproxIdeal Φ R O ∧ IsApproxPrimeIdeal Φ R (approxRadical R O) := Iff.rfl

/-- Underlying approximate ideal of an approximate semi-primary ideal. -/
theorem IsApproxSemiPrimaryIdeal.isApproxIdeal [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R O : Set X} (hO : IsApproxSemiPrimaryIdeal Φ R O) : IsApproxIdeal Φ R O := hO.1

/-- Approximate primality of the radical of an approximate semi-primary ideal. -/
theorem IsApproxSemiPrimaryIdeal.approxRadical_isApproxPrimeIdeal [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R O : Set X} (hO : IsApproxSemiPrimaryIdeal Φ R O) :
    IsApproxPrimeIdeal Φ R (approxRadical R O) := hO.2

/-- Property that every approximate semi-primary ideal of `R` under `Φ` is approximate primary. -/
def EveryApproxSemiPrimaryIsPrimary [Add X] [Neg X] [Mul X] (Φ : X → Y) (R : Set X) : Prop :=
  ∀ ⦃O⦄, IsApproxSemiPrimaryIdeal Φ R O → IsApproxPrimaryIdeal Φ R O

/-- Explicit unfolding characterization of `EveryApproxSemiPrimaryIsPrimary`. -/
theorem everyApproxSemiPrimaryIsPrimary_def [Add X] [Neg X] [Mul X] (Φ : X → Y) (R : Set X) :
    EveryApproxSemiPrimaryIsPrimary Φ R ↔
      ∀ ⦃O⦄, IsApproxSemiPrimaryIdeal Φ R O → IsApproxPrimaryIdeal Φ R O := Iff.rfl

@[grind =]
theorem everyApproxSemiPrimaryIsPrimary_iff [Add X] [Neg X] [Mul X] {Φ : X → Y} {R : Set X} :
    EveryApproxSemiPrimaryIsPrimary Φ R ↔
      ∀ ⦃O⦄, IsApproxSemiPrimaryIdeal Φ R O → IsApproxPrimaryIdeal Φ R O := Iff.rfl

/-- Unit element `x` of `R` relative to `1`, with left and right inverses in `R`. -/
def IsApproxUnit [One X] [Mul X] (R : Set X) (x : X) : Prop :=
  x ∈ R ∧ (∃ y ∈ R, y * x = 1) ∧ ∃ z ∈ R, x * z = 1

/-- Explicit unfolding characterization of `IsApproxUnit`. -/
theorem isApproxUnit_def [One X] [Mul X] (R : Set X) (x : X) :
    IsApproxUnit R x ↔ x ∈ R ∧ (∃ y ∈ R, y * x = 1) ∧ ∃ z ∈ R, x * z = 1 := Iff.rfl

@[grind =]
theorem isApproxUnit_iff [One X] [Mul X] {R : Set X} {x : X} :
    IsApproxUnit R x ↔ x ∈ R ∧ (∃ y ∈ R, y * x = 1) ∧ ∃ z ∈ R, x * z = 1 := Iff.rfl

/-- Every unit of `R` belongs to `R`. -/
theorem IsApproxUnit.mem [One X] [Mul X] {R : Set X} {x : X} (hx : IsApproxUnit R x) :
    x ∈ R := hx.1

/-- Positive powers of a non-unit in a multiplicatively closed subset `R` remain non-units. -/
theorem not_isApproxUnit_posPow_of_not_isApproxUnit [CommMonoid X] {R : Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R) {a : X} (ha : a ∈ R)
    (hna : ¬ IsApproxUnit R a) (n : ℕ+) : ¬ IsApproxUnit R (posPow a n) := by
  induction n using PNat.recOn with
  | one => simpa using hna
  | succ m ih =>
    rintro ⟨-, ⟨y, hy, hya⟩, -⟩
    have hya' : (y * a) * posPow a m = 1 := by
      calc (y * a) * posPow a m = y * (posPow a m * a) := by ac_rfl
      _ = y * posPow a (m + 1) := by rw [posPow_add_one]
      _ = 1 := hya
    exact ih ⟨posPow_mem_of_mul_closed hR_mul ha m, ⟨y * a, hR_mul hy ha, hya'⟩,
      ⟨y * a, hR_mul hy ha, by rw [mul_comm, hya']⟩⟩

/-- Approximate `1`-absorbing primary ideal `Q` of `R`: approximate ideal where non-units
`a, b, c ∈ R` with `a * b * c ∈ (ofFeature Φ).closure Q` satisfy `a * b ∈ Q` or
`c ∈ approxRadical R Q`. -/
def IsApproxOneAbsorbingPrimaryIdeal [One X] [Add X] [Neg X] [Mul X] (Φ : X → Y)
    (R Q : Set X) : Prop :=
  IsApproxIdeal Φ R Q ∧ ∀ ⦃a b c⦄, a ∈ R → ¬ IsApproxUnit R a → b ∈ R → ¬ IsApproxUnit R b →
    c ∈ R → ¬ IsApproxUnit R c → a * b * c ∈ (ofFeature Φ).closure Q →
      a * b ∈ Q ∨ c ∈ approxRadical R Q

/-- Explicit unfolding characterization of `IsApproxOneAbsorbingPrimaryIdeal`. -/
theorem isApproxOneAbsorbingPrimaryIdeal_def [One X] [Add X] [Neg X] [Mul X]
    (Φ : X → Y) (R Q : Set X) :
    IsApproxOneAbsorbingPrimaryIdeal Φ R Q ↔ IsApproxIdeal Φ R Q ∧
      ∀ ⦃a b c⦄, a ∈ R → ¬ IsApproxUnit R a → b ∈ R → ¬ IsApproxUnit R b →
        c ∈ R → ¬ IsApproxUnit R c → a * b * c ∈ (ofFeature Φ).closure Q →
          a * b ∈ Q ∨ c ∈ approxRadical R Q := Iff.rfl

@[grind =]
theorem isApproxOneAbsorbingPrimaryIdeal_iff [One X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R Q : Set X} :
    IsApproxOneAbsorbingPrimaryIdeal Φ R Q ↔ IsApproxIdeal Φ R Q ∧
      ∀ ⦃a b c⦄, a ∈ R → ¬ IsApproxUnit R a → b ∈ R → ¬ IsApproxUnit R b →
        c ∈ R → ¬ IsApproxUnit R c → a * b * c ∈ (ofFeature Φ).closure Q →
          a * b ∈ Q ∨ c ∈ approxRadical R Q := Iff.rfl

/-- Underlying approximate ideal of an approximate `1`-absorbing primary ideal. -/
theorem IsApproxOneAbsorbingPrimaryIdeal.isApproxIdeal [One X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R Q : Set X} (hQ : IsApproxOneAbsorbingPrimaryIdeal Φ R Q) :
    IsApproxIdeal Φ R Q := hQ.1

/-- Triple-product absorption rule for an approximate `1`-absorbing primary ideal. -/
theorem IsApproxOneAbsorbingPrimaryIdeal.mul_mem_or_mem_approxRadical
    [One X] [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ : IsApproxOneAbsorbingPrimaryIdeal Φ R Q) {a b c : X}
    (ha : a ∈ R) (hna : ¬ IsApproxUnit R a) (hb : b ∈ R) (hnb : ¬ IsApproxUnit R b)
    (hc : c ∈ R) (hnc : ¬ IsApproxUnit R c) (habc : a * b * c ∈ (ofFeature Φ).closure Q) :
    a * b ∈ Q ∨ c ∈ approxRadical R Q := hQ.2 ha hna hb hnb hc hnc habc

/-- Approximate irreducible element `x ∈ R`: a non-unit in `R` whose factorizations
`x = y * z` with `y, z ∈ R` and `y * z ∈ (ofFeature Φ).closure R` make `y` or `z` a unit. -/
def IsApproxIrreducible [One X] [Mul X] (Φ : X → Y) (R : Set X) (x : X) : Prop :=
  x ∈ R ∧ ¬ IsApproxUnit R x ∧ ∀ ⦃y z⦄, y ∈ R → z ∈ R → x = y * z →
    y * z ∈ (ofFeature Φ).closure R → IsApproxUnit R y ∨ IsApproxUnit R z

/-- Explicit unfolding characterization of `IsApproxIrreducible`. -/
theorem isApproxIrreducible_def [One X] [Mul X] (Φ : X → Y) (R : Set X) (x : X) :
    IsApproxIrreducible Φ R x ↔ x ∈ R ∧ ¬ IsApproxUnit R x ∧
      ∀ ⦃y z⦄, y ∈ R → z ∈ R → x = y * z → y * z ∈ (ofFeature Φ).closure R →
        IsApproxUnit R y ∨ IsApproxUnit R z := Iff.rfl

@[grind =]
theorem isApproxIrreducible_iff [One X] [Mul X] {Φ : X → Y} {R : Set X} {x : X} :
    IsApproxIrreducible Φ R x ↔ x ∈ R ∧ ¬ IsApproxUnit R x ∧
      ∀ ⦃y z⦄, y ∈ R → z ∈ R → x = y * z → y * z ∈ (ofFeature Φ).closure R →
        IsApproxUnit R y ∨ IsApproxUnit R z := Iff.rfl

/-- An approximate irreducible element of `R` belongs to `R`. -/
theorem IsApproxIrreducible.mem [One X] [Mul X] {Φ : X → Y} {R : Set X} {x : X}
    (hx : IsApproxIrreducible Φ R x) : x ∈ R := hx.1

/-- An approximate irreducible element of `R` is not a unit of `R`. -/
theorem IsApproxIrreducible.not_isApproxUnit [One X] [Mul X] {Φ : X → Y} {R : Set X} {x : X}
    (hx : IsApproxIrreducible Φ R x) : ¬ IsApproxUnit R x := hx.2.1

/-- Factorization elimination rule for an approximate irreducible element. -/
theorem IsApproxIrreducible.isApproxUnit_or_isApproxUnit [One X] [Mul X]
    {Φ : X → Y} {R : Set X} {x : X} (hx : IsApproxIrreducible Φ R x) {y z : X}
    (hy : y ∈ R) (hz : z ∈ R) (hxyz : x = y * z) (happrox : y * z ∈ (ofFeature Φ).closure R) :
    IsApproxUnit R y ∨ IsApproxUnit R z := hx.2.2 hy hz hxyz happrox

end ApproxIdeals

section RingHomAndQuotient

/-- If `a + -a = 0` on `R`, `(ofFeature Φ).closure W` contains `0` for any approximate ideal `W`.
-/
theorem IsApproxIdeal.zero_mem_closure_ofFeature {X Y : Type*} [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R W : Set X} (hW : IsApproxIdeal Φ R W)
    (hR_inv : ∀ ⦃a⦄, a ∈ R → a + -a = 0) : (0 : X) ∈ (ofFeature Φ).closure W := by
  rcases hW.nonempty with ⟨a, ha⟩
  have hsum : a + -a ∈ (ofFeature Φ).closure W := hW.add_mem_upperApprox ha (hW.neg_mem ha)
  rwa [hR_inv (hW.subset ha)] at hsum

/-- If `a + -a = 0` on `R`, `(ofFeature Φ).closure W` contains `0` for any approximate ideal `W`.
-/
theorem zero_mem_upperApprox_of_isApproxIdeal_of_neg_cancel {X Y : Type*}
    [Zero X] [Add X] [Neg X] [Mul X] {Φ : X → Y} {R W : Set X}
    (hR_inv : ∀ ⦃a⦄, a ∈ R → a + -a = 0) (hW : IsApproxIdeal Φ R W) :
    (0 : X) ∈ (ofFeature Φ).closure W := hW.zero_mem_closure_ofFeature hR_inv

/-- In an approximate ring `R`, `(ofFeature Φ).closure W` contains `0` for any approximate ideal
`W` of `R`. -/
theorem IsApproxRing.zero_mem_closure_of_isApproxIdeal {X Y : Type*}
    [Zero X] [Add X] [Neg X] [Mul X] {Φ : X → Y} {R W : Set X}
    (hR : IsApproxRing Φ R) (hW : IsApproxIdeal Φ R W) : (0 : X) ∈ (ofFeature Φ).closure W :=
  hW.zero_mem_closure_ofFeature fun _ ha ↦ ((isApproxRing_iff.mp hR).2.2.2.2.2.2.1 ha).1

/-- In an additive group with multiplication, `(ofFeature Φ).closure W` contains `0` for any
approximate ideal `W`. -/
theorem zero_mem_upperApprox_of_isApproxIdeal {X Y : Type*} [AddGroup X] [Mul X]
    {Φ : X → Y} {R W : Set X} (hW : IsApproxIdeal Φ R W) : (0 : X) ∈ (ofFeature Φ).closure W :=
  hW.zero_mem_closure_ofFeature fun a _ ↦ add_neg_cancel a

section RingHomClosure

variable {X Y : Type*}

/-- Under `Φ : X →+* Y`, approximate additive closure on `S` lifts to `(ofFeature Φ).closure S`.
-/
theorem upperApprox_add_mem_of_ringHom [NonAssocSemiring X] [NonAssocSemiring Y] (Φ : X →+* Y)
    {S : Set X} (hadd : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a + b ∈ (ofFeature Φ).closure S)
    {x y : X} (hx : x ∈ (ofFeature Φ).closure S) (hy : y ∈ (ofFeature Φ).closure S) :
    x + y ∈ (ofFeature Φ).closure S := by
  rcases mem_closure_ofFeature_iff_exists.mp hx with ⟨a, ha, hax⟩
  rcases mem_closure_ofFeature_iff_exists.mp hy with ⟨b, hb, hby⟩
  rcases mem_closure_ofFeature_iff_exists.mp (hadd ha hb) with ⟨c, hc, hcab⟩
  exact mem_closure_ofFeature_iff_exists.mpr ⟨c, hc, by rw [map_add, ← hax, ← hby, ← map_add, hcab]⟩

/-- Under `Φ : X →+* Y`, negation closure on `S` lifts to `(ofFeature Φ).closure S`. -/
theorem upperApprox_neg_mem_of_ringHom [NonAssocRing X] [NonAssocRing Y] (Φ : X →+* Y)
    {S : Set X} (hneg : ∀ ⦃a⦄, a ∈ S → -a ∈ S) {x : X} (hx : x ∈ (ofFeature Φ).closure S) :
    -x ∈ (ofFeature Φ).closure S := by
  rcases mem_closure_ofFeature_iff_exists.mp hx with ⟨a, ha, hax⟩
  exact mem_closure_ofFeature_iff_exists.mpr ⟨-a, hneg ha, by rw [map_neg, map_neg, hax]⟩

/-- Under `Φ : X →+* Y`, `A * B ⊆ (ofFeature Φ).closure C` lifts to `(ofFeature Φ).closure`. -/
theorem upperApprox_mul_mem_of_ringHom [NonAssocSemiring X] [NonAssocSemiring Y] (Φ : X →+* Y)
    {A B C : Set X} (hmul : ∀ ⦃a b⦄, a ∈ A → b ∈ B → a * b ∈ (ofFeature Φ).closure C)
    {x y : X} (hx : x ∈ (ofFeature Φ).closure A) (hy : y ∈ (ofFeature Φ).closure B) :
    x * y ∈ (ofFeature Φ).closure C := by
  rcases mem_closure_ofFeature_iff_exists.mp hx with ⟨a, ha, hax⟩
  rcases mem_closure_ofFeature_iff_exists.mp hy with ⟨b, hb, hby⟩
  rcases mem_closure_ofFeature_iff_exists.mp (hmul ha hb) with ⟨c, hc, hcab⟩
  exact mem_closure_ofFeature_iff_exists.mpr ⟨c, hc, by rw [map_mul, ← hax, ← hby, ← map_mul, hcab]⟩

/-- Additive closure of `(ofFeature Φ).closure R` for an approximate ring under `Φ : X →+* Y`. -/
theorem IsApproxRing.upperApprox_add_mem [NonAssocRing X] [NonAssocSemiring Y] {Φ : X →+* Y}
    {R : Set X} (hR : IsApproxRing Φ R) {x y : X} (hx : x ∈ (ofFeature Φ).closure R)
    (hy : y ∈ (ofFeature Φ).closure R) : x + y ∈ (ofFeature Φ).closure R :=
  upperApprox_add_mem_of_ringHom Φ (fun _ _ ha hb ↦ hR.add_mem_upperApprox ha hb) hx hy

/-- Negation closure of `(ofFeature Φ).closure R` for an approximate ring under `Φ : X →+* Y`. -/
theorem IsApproxRing.upperApprox_neg_mem [NonAssocRing X] [NonAssocRing Y] {Φ : X →+* Y}
    {R : Set X} (hR : IsApproxRing Φ R) {x : X} (hx : x ∈ (ofFeature Φ).closure R) :
    -x ∈ (ofFeature Φ).closure R :=
  upperApprox_neg_mem_of_ringHom Φ (fun _ ha ↦ hR.neg_mem ha) hx

/-- Multiplicative closure of `(ofFeature Φ).closure R` for an approximate ring under `Φ`. -/
theorem IsApproxRing.upperApprox_mul_mem [NonAssocRing X] [NonAssocSemiring Y] {Φ : X →+* Y}
    {R : Set X} (hR : IsApproxRing Φ R) {x y : X} (hx : x ∈ (ofFeature Φ).closure R)
    (hy : y ∈ (ofFeature Φ).closure R) : x * y ∈ (ofFeature Φ).closure R :=
  upperApprox_mul_mem_of_ringHom Φ (fun _ _ ha hb ↦ hR.mul_mem_upperApprox ha hb) hx hy

/-- Under `Φ : X →+* Y`, `(ofFeature Φ).closure R` is an approximate additive groupoid. -/
theorem IsApproxRing.upperApprox_isApproxAddGroupoid [NonAssocRing X] [NonAssocSemiring Y]
    {Φ : X →+* Y} {R : Set X} (hR : IsApproxRing Φ R) :
    IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) :=
  isApproxAddGroupoid_closure_ofFeature_iff.mpr fun _ _ hx hy ↦ hR.upperApprox_add_mem hx hy

/-- Under `Φ : X →+* Y`, `(ofFeature Φ).closure R` is an approximate multiplicative groupoid. -/
theorem IsApproxRing.upperApprox_isApproxMulGroupoid [NonAssocRing X] [NonAssocSemiring Y]
    {Φ : X →+* Y} {R : Set X} (hR : IsApproxRing Φ R) :
    IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) :=
  isApproxMulGroupoid_closure_ofFeature_iff.mpr fun _ _ hx hy ↦ hR.upperApprox_mul_mem hx hy

/-- Additive closure of `(ofFeature Φ).closure W` for an approximate ideal under `Φ : X →+* Y`. -/
theorem IsApproxIdeal.upperApprox_add_mem [NonAssocRing X] [NonAssocSemiring Y] {Φ : X →+* Y}
    {R W : Set X} (hW : IsApproxIdeal Φ R W) {x y : X} (hx : x ∈ (ofFeature Φ).closure W)
    (hy : y ∈ (ofFeature Φ).closure W) : x + y ∈ (ofFeature Φ).closure W :=
  upperApprox_add_mem_of_ringHom Φ (fun _ _ ha hb ↦ hW.add_mem_upperApprox ha hb) hx hy

/-- Negation closure of `(ofFeature Φ).closure W` for an approximate ideal under `Φ : X →+* Y`. -/
theorem IsApproxIdeal.upperApprox_neg_mem [NonAssocRing X] [NonAssocRing Y] {Φ : X →+* Y}
    {R W : Set X} (hW : IsApproxIdeal Φ R W) {x : X} (hx : x ∈ (ofFeature Φ).closure W) :
    -x ∈ (ofFeature Φ).closure W :=
  upperApprox_neg_mem_of_ringHom Φ (fun _ ha ↦ hW.neg_mem ha) hx

/-- Under `Φ : X →+* Y`, `(ofFeature Φ).closure W` absorbs left multiplication by
`(ofFeature Φ).closure R`. -/
theorem IsApproxIdeal.upperApprox_mul_mem [NonAssocRing X] [NonAssocSemiring Y] {Φ : X →+* Y}
    {R W : Set X} (hW : IsApproxIdeal Φ R W) {r w : X} (hr : r ∈ (ofFeature Φ).closure R)
    (hw : w ∈ (ofFeature Φ).closure W) : r * w ∈ (ofFeature Φ).closure W :=
  upperApprox_mul_mem_of_ringHom Φ (fun _ _ ha hb ↦ hW.mul_mem_upperApprox ha hb) hr hw

/-- Classical `Ideal X` formed by `(ofFeature Φ).closure W` when `Φ : X →+* Y` is a ring
homomorphism, `W` is an approximate ideal of `R`, and `(ofFeature Φ).closure R = Set.univ`. -/
def upperApproxIdeal [CommRing X] [Ring Y] (Φ : X →+* Y) {R W : Set X}
    (hW : IsApproxIdeal Φ R W) (hR : (ofFeature Φ).closure R = Set.univ) : Ideal X where
  carrier := (ofFeature Φ).closure W
  add_mem' hx hy := hW.upperApprox_add_mem hx hy
  zero_mem' := zero_mem_upperApprox_of_isApproxIdeal hW
  smul_mem' r _ hx := hW.upperApprox_mul_mem (hR.symm ▸ Set.mem_univ r) hx

/-- Explicit definition of the underlying carrier of `upperApproxIdeal`. -/
theorem upperApproxIdeal_def [CommRing X] [Ring Y] (Φ : X →+* Y) {R W : Set X}
    (hW : IsApproxIdeal Φ R W) (hR : (ofFeature Φ).closure R = Set.univ) :
    (upperApproxIdeal Φ hW hR : Set X) = (ofFeature Φ).closure W := by rfl

@[simp]
theorem coe_upperApproxIdeal [CommRing X] [Ring Y] (Φ : X →+* Y) {R W : Set X}
    (hW : IsApproxIdeal Φ R W) (hR : (ofFeature Φ).closure R = Set.univ) :
    (upperApproxIdeal Φ hW hR : Set X) = (ofFeature Φ).closure W := by rfl

@[simp, grind =]
theorem mem_upperApproxIdeal_iff [CommRing X] [Ring Y] (Φ : X →+* Y) {R W : Set X}
    (hW : IsApproxIdeal Φ R W) (hR : (ofFeature Φ).closure R = Set.univ) {x : X} :
    x ∈ upperApproxIdeal Φ hW hR ↔ x ∈ (ofFeature Φ).closure W := Iff.rfl

end RingHomClosure

section QuotientProbe

variable {X Y : Type*} [CommRing X]

/-- Descent of a probe map `Φ : X → Y` to `X ⧸ I` when `Φ` is constant on cosets of `I`. -/
def quotientProbe (I : Ideal X) (Φ : X → Y) (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y) : X ⧸ I → Y :=
  Quotient.lift Φ fun _ _ hab ↦ hΦ ((Submodule.quotientRel_def I).mp hab)

/-- Explicit `Quotient.lift` formula for `quotientProbe`. -/
theorem quotientProbe_def (I : Ideal X) (Φ : X → Y) (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y) :
    quotientProbe I Φ hΦ =
      Quotient.lift Φ (fun _ _ hab ↦ hΦ ((Submodule.quotientRel_def I).mp hab)) := by rfl

@[simp, grind =]
theorem quotientProbe_mk (I : Ideal X) (Φ : X → Y) (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y)
    (x : X) : quotientProbe I Φ hΦ (Ideal.Quotient.mk I x) = Φ x := by rfl

/-- Coset `Ideal.Quotient.mk I x` lies in `quotientProbe`-closure iff `x` lies in `Φ`-closure. -/
theorem mem_upperApprox_quotientProbe_mk_iff (I : Ideal X) (Φ : X → Y)
    (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y) {S : Set X} {x : X} :
    Ideal.Quotient.mk I x ∈
        (ofFeature (quotientProbe I Φ hΦ)).closure (Ideal.Quotient.mk I '' S) ↔
      x ∈ (ofFeature Φ).closure S := by
  simp only [mem_closure_ofFeature_iff_exists, Set.mem_image, exists_exists_and_eq_and,
    quotientProbe_mk]

/-- Upper approximation under `quotientProbe I Φ hΦ` commutes with `Ideal.Quotient.mk I` image.
-/
theorem upperApprox_quotientProbe_image (I : Ideal X) (Φ : X → Y)
    (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y) (S : Set X) :
    (ofFeature (quotientProbe I Φ hΦ)).closure (Ideal.Quotient.mk I '' S) =
      Ideal.Quotient.mk I '' (ofFeature Φ).closure S := by
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [mem_upperApprox_quotientProbe_mk_iff]
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  rcases mem_closure_ofFeature_iff_exists.mp hy with ⟨s, hs, hsy⟩
  exact mem_closure_ofFeature_iff_exists.mpr ⟨s, hs, hsy.trans (hΦ (Ideal.Quotient.eq.mp hyx))⟩

/-- Direct image of an approximate commutative ring along `Ideal.Quotient.mk I`. -/
theorem IsApproxCommRing.quotient_image {I : Ideal X} {Φ : X → Y}
    (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y) {R : Set X} (hR : IsApproxCommRing Φ R) :
    IsApproxCommRing (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R) := by
  refine IsApproxCommRing.of_commRing ?_ ?_ ?_ ?_
  · rw [← map_zero (Ideal.Quotient.mk I), mem_upperApprox_quotientProbe_mk_iff]
    exact hR.isApproxRing.zero_mem_upperApprox
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [← map_add, mem_upperApprox_quotientProbe_mk_iff]
    exact hR.isApproxRing.add_mem_upperApprox ha hb
  · rintro _ ⟨a, ha, rfl⟩; rw [← map_neg]; exact ⟨-a, hR.isApproxRing.neg_mem ha, rfl⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [← map_mul, mem_upperApprox_quotientProbe_mk_iff]
    exact hR.isApproxRing.mul_mem_upperApprox ha hb

/-- Direct image of an approximate unital commutative ring along `Ideal.Quotient.mk I`. -/
theorem IsApproxUnitalCommRing.quotient_image {I : Ideal X} {Φ : X → Y}
    (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y) {R : Set X} (hR : IsApproxUnitalCommRing Φ R) :
    IsApproxUnitalCommRing (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R) := by
  have hcomm := hR.isApproxCommRing.quotient_image hΦ
  refine isApproxUnitalCommRing_iff.mpr
    ⟨hcomm, isApproxUnitalRing_iff.mpr ⟨hcomm.isApproxRing, ?_, fun a _ ↦ ⟨mul_one a, one_mul a⟩⟩⟩
  rw [← map_one (Ideal.Quotient.mk I), mem_upperApprox_quotientProbe_mk_iff]
  exact hR.isApproxUnitalRing.one_mem_upperApprox

/-- Direct image of an approximate ideal along `Ideal.Quotient.mk I`. -/
theorem IsApproxIdeal.quotient_image {I : Ideal X} {Φ : X → Y}
    (hΦ : ∀ ⦃x y⦄, x - y ∈ I → Φ x = Φ y) {R W : Set X} (hW : IsApproxIdeal Φ R W) :
    IsApproxIdeal (quotientProbe I Φ hΦ) (Ideal.Quotient.mk I '' R) (Ideal.Quotient.mk I '' W) := by
  refine ⟨Set.image_mono hW.subset, hW.nonempty.image (Ideal.Quotient.mk I), ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [← map_add, mem_upperApprox_quotientProbe_mk_iff]; exact hW.add_mem_upperApprox ha hb
  · rintro _ ⟨a, ha, rfl⟩; rw [← map_neg]; exact ⟨-a, hW.neg_mem ha, rfl⟩
  · rintro _ _ ⟨r, hr, rfl⟩ ⟨a, ha, rfl⟩
    rw [← map_mul, mem_upperApprox_quotientProbe_mk_iff]; exact hW.mul_mem_upperApprox hr ha

end QuotientProbe

end RingHomAndQuotient

end Papers.arxiv_2507_09357

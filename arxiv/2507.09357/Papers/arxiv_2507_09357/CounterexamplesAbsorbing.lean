module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces", arXiv:2507.09357 (v1), https://arxiv.org/abs/2507.09357v1. Original paper copyright (c)
2025 Maram Almahariq, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2507_09357.IdealDefs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Non-Commutativity, Intersections, Colons, and 1-Absorbing Ideals

This module constructs concrete counterexamples on associative non-commutative polynomial rings,
`ℤ`, `ℚ`, `ZMod 4`, `ZMod 8`, and finite products thereof illustrating statement and proof-step
discrepancies in Sections 2.1 and 2.3 of Maram Almahariq, *"On approximately ideals: primary and
1-absorbing ideals in descriptive relator spaces"* (`arXiv:2507.09357v1`), when commutativity,
multiplicative absorption on ideals, probe-product compatibility, or relative saturation are
omitted.

## Main declarations

* `Papers.arxiv_2507_09357.not_isApproxNilpotent_zeroDivisor_noncomm_counterexample`: an exact
  associative unital non-commutative ring (`Φ = id`, `R = Set.univ`, `W = {0}`) in which `W` is
  an approximate primary ideal yet a left zero divisor `s ∈ R` (`s * l ∈ W` with `l ∈ R \ W`)
  fails to be approximately nilpotent.
* `Papers.arxiv_2507_09357.not_isApproxPPrimaryIdeal_inter_counterexample`: two approximate
  `P`-primary ideals `W₁` and `W₂` satisfying
  `(ofFeature Φ).closure (W₁ ∩ W₂) = (ofFeature Φ).closure W₁ ∩ (ofFeature Φ).closure W₂` whose
  intersection `W₁ ∩ W₂` is not an approximate primary ideal.
* `Papers.arxiv_2507_09357.not_isApproxIdeal_approxColon_counterexample`: a nonempty colon subset
  `approxColon R W s` failing approximate additive closure.
* `Papers.arxiv_2507_09357.approxColon_eq_empty_counterexample`: an approximate ideal `W` and
  element `s ∈ R` with empty colon subset `approxColon R W s = ∅`.
* `not_isApproxOneAbsorbingPrimaryIdeal_of_isApproxPrimaryIdeal_counterexample`: an approximate
  primary ideal `Q` that is not an approximate `1`-absorbing primary ideal when `R` is only
  approximately multiplicatively closed.
* `not_isApproxPrimeIdeal_approxRadical_oneAbsorbing_of_not_sat_counterexample`: even for a ring
  homomorphism `Φ : ℚ →+* ZMod 1`, `R = Set.univ`, and a proper approximate `1`-absorbing primary
  ideal `Q`, `approxRadical R Q` fails to be an approximate prime ideal when relative saturation
  `(ofFeature Φ).closure Q ∩ R ⊆ Q` fails.
* `exists_isApproxOneAbsorbingPrimary_not_primary_no_nonunit_witness_counterexample`: under
  `Φ : ZMod 4 →+* ZMod 2` with `R = Set.univ` and `W = {0}`, `W` is an approximate `1`-absorbing
  primary ideal that is not approximately primary, yet every pair `a, b ∈ R` with
  `a * b ∈ (ofFeature Φ).closure W`, `a ∉ W`, and `b ∉ approxRadical R W` has `a` or `b` a unit,
  refuting the opening claim in the proof of Theorem 8 (`main.tex` line 448) when relative
  saturation is omitted.
* `Papers.arxiv_2507_09357.not_isApproxPrimaryIdeal_of_prod_counterexample`: a product approximate
  ring `R₁ ×ˢ R₂` with
  `(ofFeature Φ).closure (R₁ ×ˢ R₂) = (ofFeature Φ₁).closure R₁ ×ˢ (ofFeature Φ₂).closure R₂` where
  `N ×ˢ R₂` is an approximate primary ideal under `Φ` while `N` is not an approximate primary ideal
  under `Φ₁`.

## Source correspondence

* Section 2.1, Theorem 2 (`main.tex` line 291, non-commutativity counterexample):
  `not_isApproxNilpotent_zeroDivisor_noncomm_counterexample`.
* Section 2.1, Theorem 4 (`main.tex` line 349): `not_isApproxPPrimaryIdeal_inter_counterexample`.
* Section 2.1, Proposition 2 (`main.tex` line 366):
  `not_isApproxIdeal_approxColon_counterexample`, `approxColon_eq_empty_counterexample`.
* Section 2.3, Theorem 6 (`main.tex` line 422):
  `not_isApproxOneAbsorbingPrimaryIdeal_of_isApproxPrimaryIdeal_counterexample`.
* Section 2.3, Theorem 7 (`main.tex` line 430):
  `not_isApproxPrimeIdeal_approxRadical_oneAbsorbing_of_not_sat_counterexample`.
* Section 2.3, Theorem 8 proof claim (`main.tex` line 448):
  `exists_isApproxOneAbsorbingPrimary_not_primary_no_nonunit_witness_counterexample`.
* Section 2.3, Theorem 9 (`main.tex` line 451):
  `not_isApproxPrimaryIdeal_of_prod_counterexample`.
-/

public section

namespace Papers.arxiv_2507_09357

open CechProximity
open scoped Papers.arxiv_2507_09357

/-! ### Private Structural Helpers -/

private lemma closure_ofFeature_eq_univ_of_surj {X Y : Type*} {Φ : X → Y} {R : Set X}
    (hsurj : ∀ y : Y, ∃ r ∈ R, Φ r = y) : (ofFeature Φ).closure R = Set.univ := by
  ext x
  simp only [mem_closure_ofFeature_iff_exists, Set.mem_univ, iff_true]
  exact hsurj (Φ x)

private lemma closure_ofFeature_eq_of_const_image {X Y : Type*} {Φ : X → Y} {W : Set X} {y₀ : Y}
    (h0 : ∃ w₀ ∈ W, Φ w₀ = y₀) (hconst : ∀ ⦃w⦄, w ∈ W → Φ w = y₀) :
    (ofFeature Φ).closure W = {x : X | Φ x = y₀} := by
  ext x
  simp only [mem_closure_ofFeature_iff_exists, Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, hw, hwx⟩
    rw [← hwx, hconst hw]
  · rcases h0 with ⟨w₀, hw₀, hw₀y⟩
    exact ⟨w₀, hw₀, hw₀y.trans hx.symm⟩

private lemma closure_ofFeature_eq_setOf_of_iff {X Y : Type*} {Φ : X → Y} {W : Set X} (y₀ : Y)
    {P : X → Prop} (h0 : ∃ w₀ ∈ W, Φ w₀ = y₀) (hconst : ∀ ⦃w⦄, w ∈ W → Φ w = y₀)
    (hiff : ∀ x, Φ x = y₀ ↔ P x) : (ofFeature Φ).closure W = {x : X | P x} := by
  rw [closure_ofFeature_eq_of_const_image h0 hconst]
  ext x; exact hiff x

private lemma unitalCommRing_and_groupoids_of_closure_univ {X Y : Type*} [CommRing X]
    {Φ : X → Y} {R : Set X} (hR_univ : (ofFeature Φ).closure R = Set.univ)
    (hneg : ∀ ⦃a⦄, a ∈ R → -a ∈ R) :
    IsApproxUnitalCommRing Φ R ∧
      IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
      IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) := by
  refine ⟨IsApproxUnitalCommRing.of_commRing (by simp [hR_univ]) (by simp [hR_univ])
    (fun _ _ _ _ ↦ by simp [hR_univ]) hneg (fun _ _ _ _ ↦ by simp [hR_univ]), ?_, ?_⟩
  · rw [isApproxAddGroupoid_closure_ofFeature_iff, hR_univ]; exact fun _ _ _ _ ↦ trivial
  · rw [isApproxMulGroupoid_closure_ofFeature_iff, hR_univ]; exact fun _ _ _ _ ↦ trivial

private lemma sq_eq_zero_of_mul_eq_zero_zmod4 :
    ∀ x y : ZMod 4, x ≠ 0 → x * y = 0 → y ^ 2 = 0 := by decide

private lemma isApproxIdeal_zero_pair_zmod8 {m : ℤ} (hm : (8 : ℤ) ∣ m) :
    IsApproxIdeal (Int.castRingHom (ZMod 8)) Set.univ ({0, m, -m} : Set ℤ) := by
  have hm_cast : ((m : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 8).mpr hm
  have hconst : ∀ ⦃w : ℤ⦄, w ∈ ({0, m, -m} : Set ℤ) → (Int.castRingHom (ZMod 8)) w = 0 := by
    rintro w (rfl | rfl | rfl)
    · simp
    · simpa using hm_cast
    · simp [hm_cast]
  have hupper :
      (ofFeature (Int.castRingHom (ZMod 8))).closure ({0, m, -m} : Set ℤ) =
        {x : ℤ | (Int.castRingHom (ZMod 8)) x = 0} :=
    closure_ofFeature_eq_of_const_image ⟨0, by simp, by simp⟩ hconst
  rw [isApproxIdeal_iff]
  refine ⟨Set.subset_univ _, ⟨0, by simp⟩, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [hupper, Set.mem_ofPred_eq, map_add, hconst ha, hconst hb, add_zero]
  · rintro a (rfl | rfl | rfl) <;> simp
  · intro r a _ ha
    rw [hupper, Set.mem_ofPred_eq, map_mul, hconst ha, mul_zero]

private lemma zmod2Prod_offDiag_setup :
    let Φ : ZMod 2 × ZMod 2 → ZMod 2 := Prod.fst
    let R : Set (ZMod 2 × ZMod 2) := {(0, 1), (1, 0)}
    let W : Set (ZMod 2 × ZMod 2) := {(0, 1)}
    IsApproxUnitalCommRing Φ R ∧
      IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
      IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
      IsApproxProperIdeal Φ R W ∧
      IsApproxPrimeIdeal Φ R W := by
  intro Φ R W
  have hR_univ : (ofFeature Φ).closure R = Set.univ := by
    refine closure_ofFeature_eq_univ_of_surj fun y ↦ ?_
    fin_cases y
    · exact ⟨(0, 1), Or.inl rfl, rfl⟩
    · exact ⟨(1, 0), Or.inr rfl, rfl⟩
  have hnegR : ∀ ⦃a : ZMod 2 × ZMod 2⦄, a ∈ R → -a ∈ R := by
    rintro a (rfl | rfl)
    · left; decide
    · right; decide
  obtain ⟨hRing, hAddGrp, hMulGrp⟩ :=
    unitalCommRing_and_groupoids_of_closure_univ hR_univ hnegR
  have hW_upper : (ofFeature Φ).closure W = {x : ZMod 2 × ZMod 2 | x.1 = 0} :=
    closure_ofFeature_eq_of_const_image ⟨(0, 1), rfl, rfl⟩ (by rintro _ rfl; rfl)
  have hIdeal : IsApproxIdeal Φ R W := by
    rw [isApproxIdeal_iff]
    refine ⟨by rintro _ rfl; exact Or.inl rfl, ⟨(0, 1), rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ rfl rfl; rw [hW_upper]; decide
    · rintro _ rfl; change (-(0 : ZMod 2), -(1 : ZMod 2)) = (0, 1); decide
    · rintro r _ (rfl | rfl) rfl <;> (rw [hW_upper]; decide)
  have hProper : IsApproxProperIdeal Φ R W := by
    rw [isApproxProperIdeal_iff]
    refine ⟨hIdeal, fun hEq ↦ ?_⟩
    have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ W := hEq ▸ Or.inr rfl
    change ((1 : ZMod 2), (0 : ZMod 2)) = (0, 1) at h10
    revert h10; decide
  have hPrime : IsApproxPrimeIdeal Φ R W := by
    rw [isApproxPrimeIdeal_iff]
    refine ⟨hIdeal, ?_⟩
    rintro a b (rfl | rfl) (rfl | rfl) hab
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [hW_upper] at hab
      revert hab; decide
  exact ⟨hRing, hAddGrp, hMulGrp, hProper, hPrime⟩

/-! ### Non-Commutative Zero-Divisor Non-Nilpotency Counterexample (Theorem 2) -/

private structure TwistedPolyPair where
  fst : Polynomial (ZMod 2)
  snd : Polynomial (ZMod 2)

@[ext]
private lemma TwistedPolyPair.ext {x y : TwistedPolyPair} (h1 : x.fst = y.fst)
    (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp only [TwistedPolyPair.mk.injEq]; exact ⟨h1, h2⟩

private noncomputable instance : Zero TwistedPolyPair := ⟨⟨0, 0⟩⟩
private noncomputable instance : One TwistedPolyPair := ⟨⟨1, 0⟩⟩
private noncomputable instance : Add TwistedPolyPair :=
  ⟨fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
private noncomputable instance : Neg TwistedPolyPair := ⟨fun a ↦ ⟨-a.fst, -a.snd⟩⟩
private noncomputable instance : Sub TwistedPolyPair :=
  ⟨fun a b ↦ ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
private noncomputable instance : Mul TwistedPolyPair :=
  ⟨fun a b ↦ ⟨a.fst * b.fst, Polynomial.eval 0 a.fst • b.snd + a.snd * b.fst⟩⟩

private lemma TwistedPolyPair.zero_def : (0 : TwistedPolyPair) = ⟨0, 0⟩ := rfl
private lemma TwistedPolyPair.one_def : (1 : TwistedPolyPair) = ⟨1, 0⟩ := rfl
private lemma TwistedPolyPair.add_def (a b : TwistedPolyPair) :
    a + b = ⟨a.fst + b.fst, a.snd + b.snd⟩ := rfl
private lemma TwistedPolyPair.neg_def (a : TwistedPolyPair) : -a = ⟨-a.fst, -a.snd⟩ := rfl
private lemma TwistedPolyPair.sub_def (a b : TwistedPolyPair) :
    a - b = ⟨a.fst - b.fst, a.snd - b.snd⟩ := rfl
private lemma TwistedPolyPair.mul_def (a b : TwistedPolyPair) :
    a * b = ⟨a.fst * b.fst, Polynomial.eval 0 a.fst • b.snd + a.snd * b.fst⟩ := rfl

private noncomputable instance : Ring TwistedPolyPair where
  add := (· + ·)
  add_assoc a b c := by
    ext <;> simp [TwistedPolyPair.add_def, add_assoc]
  zero := 0
  zero_add a := by ext <;> simp [TwistedPolyPair.zero_def, TwistedPolyPair.add_def]
  add_zero a := by ext <;> simp [TwistedPolyPair.zero_def, TwistedPolyPair.add_def]
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by
    ext <;> simp [TwistedPolyPair.sub_def, TwistedPolyPair.add_def, TwistedPolyPair.neg_def,
      sub_eq_add_neg]
  neg_add_cancel a := by
    ext <;> simp [TwistedPolyPair.zero_def, TwistedPolyPair.add_def, TwistedPolyPair.neg_def]
  add_comm a b := by ext <;> simp [TwistedPolyPair.add_def, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul := (· * ·)
  mul_assoc a b c := by
    ext
    · simp [TwistedPolyPair.mul_def, mul_assoc]
    · simp only [TwistedPolyPair.mul_def, Polynomial.eval_mul, smul_add, mul_smul,
        add_mul, mul_assoc, smul_mul_assoc, add_assoc]
  one := 1
  one_mul a := by
    ext <;> simp [TwistedPolyPair.one_def, TwistedPolyPair.mul_def]
  mul_one a := by
    ext <;> simp [TwistedPolyPair.one_def, TwistedPolyPair.mul_def]
  left_distrib a b c := by
    ext
    · simp [TwistedPolyPair.add_def, TwistedPolyPair.mul_def, mul_add]
    · simp only [TwistedPolyPair.add_def, TwistedPolyPair.mul_def, smul_add, mul_add]
      abel_nf
  right_distrib a b c := by
    ext
    · simp [TwistedPolyPair.add_def, TwistedPolyPair.mul_def, add_mul]
    · simp only [TwistedPolyPair.add_def, TwistedPolyPair.mul_def, Polynomial.eval_add, add_smul,
        add_mul]
      abel_nf
  zero_mul a := by
    ext <;> simp [TwistedPolyPair.zero_def, TwistedPolyPair.mul_def]
  mul_zero a := by
    ext <;> simp [TwistedPolyPair.zero_def, TwistedPolyPair.mul_def]

private lemma TwistedPolyPair.posPow_fst (x : TwistedPolyPair) (n : ℕ+) :
    (posPow x n).fst = x.fst ^ (n : ℕ) := by
  induction n using PNat.recOn with
  | one => simp
  | succ m ih =>
    rw [posPow_add_one, TwistedPolyPair.mul_def, ih, PNat.add_coe, PNat.val_ofNat, pow_succ]

/-- Without commutativity of `R`, Theorem 2 fails even for an exact associative unital ring
with `Φ = id`, `R = Set.univ`, and `W = {0}` (satisfying all standing groupoid hypotheses):
`W = {0}` is an approximate primary ideal of `R`, yet there exist `s ∈ R` and `l ∈ R \ W` with
`s * l ∈ W` while `posPow s m ∉ W` for all `m : ℕ+` and `s` is not approximately nilpotent. -/
theorem not_isApproxNilpotent_zeroDivisor_noncomm_counterexample :
    ∃ (X : Type) (_ : Ring X) (R W : Set X) (s l : X),
      IsApproxUnitalRing (id : X → X) R ∧
        IsApproxAddGroupoid (id : X → X) ((ofFeature (id : X → X)).closure R) ∧
        IsApproxMulGroupoid (id : X → X) ((ofFeature (id : X → X)).closure R) ∧
        W = {0} ∧
        IsApproxPrimaryIdeal (id : X → X) R W ∧
        s ∈ R ∧ l ∈ R ∧ l ∉ W ∧ s * l ∈ W ∧
        (∀ m : ℕ+, posPow s m ∉ W) ∧
        ¬ IsApproxNilpotent (id : X → X) R s := by
  have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  let R : Set TwistedPolyPair := Set.univ
  let W : Set TwistedPolyPair := {0}
  let s : TwistedPolyPair := ⟨Polynomial.X, 0⟩
  let l : TwistedPolyPair := ⟨0, 1⟩
  have hRing : IsApproxUnitalRing (id : TwistedPolyPair → TwistedPolyPair) R := by
    rw [isApproxUnitalRing_iff, isApproxRing_iff, isApproxSemigroup_iff, isApproxMulGroupoid_iff,
      closure_ofFeature_id]
    refine ⟨⟨trivial, fun _ _ _ _ ↦ trivial, fun a b c _ _ _ ↦ add_assoc a b c,
      fun a b _ _ ↦ add_comm a b, fun a _ ↦ ⟨add_zero a, zero_add a⟩, fun _ _ ↦ trivial,
      fun a _ ↦ ⟨add_neg_cancel a, neg_add_cancel a⟩,
      ⟨fun _ _ _ _ ↦ trivial, fun a b c _ _ _ ↦ mul_assoc a b c⟩,
      fun a b c _ _ _ ↦ ⟨mul_add a b c, add_mul a b c⟩⟩, trivial,
      fun a _ ↦ ⟨mul_one a, one_mul a⟩⟩
  have hAddGrp :
      IsApproxAddGroupoid (id : TwistedPolyPair → TwistedPolyPair)
        ((ofFeature (id : TwistedPolyPair → TwistedPolyPair)).closure R) := by
    rw [isApproxAddGroupoid_closure_ofFeature_iff, closure_ofFeature_id]
    exact fun _ _ _ _ ↦ trivial
  have hMulGrp :
      IsApproxMulGroupoid (id : TwistedPolyPair → TwistedPolyPair)
        ((ofFeature (id : TwistedPolyPair → TwistedPolyPair)).closure R) := by
    rw [isApproxMulGroupoid_closure_ofFeature_iff, closure_ofFeature_id]
    exact fun _ _ _ _ ↦ trivial
  have hIdeal : IsApproxIdeal (id : TwistedPolyPair → TwistedPolyPair) R W := by
    rw [isApproxIdeal_iff, closure_ofFeature_id]
    refine ⟨Set.subset_univ _, ⟨0, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ rfl rfl; simp [W]
    · rintro _ rfl; simp [W]
    · rintro r _ _ rfl; simp [W]
  have hPrim : IsApproxPrimaryIdeal (id : TwistedPolyPair → TwistedPolyPair) R W := by
    rw [isApproxPrimaryIdeal_iff, closure_ofFeature_id]
    refine ⟨hIdeal, fun a b _ _ hab ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hab
    have hfst : a.fst * b.fst = 0 := congrArg TwistedPolyPair.fst hab
    rcases mul_eq_zero.mp hfst with ha1 | hb1
    · have hsnd : Polynomial.eval 0 a.fst • b.snd + a.snd * b.fst = 0 :=
        congrArg TwistedPolyPair.snd hab
      rw [ha1, Polynomial.eval_zero, zero_smul, zero_add] at hsnd
      rcases mul_eq_zero.mp hsnd with ha2 | hb2
      · left; exact TwistedPolyPair.ext ha1 ha2
      · right; refine ⟨2, ?_⟩
        rw [Set.mem_singleton_iff, posPow_eq_pow, PNat.val_ofNat, sq]
        ext <;> simp [TwistedPolyPair.zero_def, TwistedPolyPair.mul_def, hb2]
    · right; refine ⟨2, ?_⟩
      rw [Set.mem_singleton_iff, posPow_eq_pow, PNat.val_ofNat, sq]
      ext <;> simp [TwistedPolyPair.zero_def, TwistedPolyPair.mul_def, hb1]
  have hlW : l ∉ W := by
    intro hl
    rw [Set.mem_singleton_iff] at hl
    have h10 : (1 : Polynomial (ZMod 2)) = 0 := congrArg TwistedPolyPair.snd hl
    exact one_ne_zero h10
  have hsl : s * l ∈ W := by
    rw [Set.mem_singleton_iff]
    ext <;> simp [TwistedPolyPair.zero_def, TwistedPolyPair.mul_def, s, l]
  have hNotMemW : ∀ m : ℕ+, posPow s m ∉ W := by
    intro m hm
    rw [Set.mem_singleton_iff] at hm
    have hm_fst : (posPow s m).fst = 0 := congrArg TwistedPolyPair.fst hm
    rw [TwistedPolyPair.posPow_fst] at hm_fst
    exact pow_ne_zero (m : ℕ) Polynomial.X_ne_zero hm_fst
  have hNotNil : ¬ IsApproxNilpotent (id : TwistedPolyPair → TwistedPolyPair) R s := by
    rw [isApproxNilpotent_iff]
    rintro ⟨-, m, -, hm0⟩
    exact hNotMemW m hm0
  exact ⟨TwistedPolyPair, inferInstance, R, W, s, l, hRing, hAddGrp, hMulGrp, rfl, hPrim,
    trivial, trivial, hlW, hsl, hNotMemW, hNotNil⟩

/-! ### Intersection of Approximate `P`-Primary Ideals Failing Primary Closure (Theorem 4) -/

private def pPrimaryInterProbe (x : ℤ) : Fin 2 :=
  if 8 ∣ x then 0 else 1

private def pPrimaryParitySet (p : ℕ → Prop) : Set ℤ :=
  {0} ∪ {x : ℤ | 2 ∣ x ∧ x ≠ 0 ∧ 3 ≤ x.natAbs.factorization 2 ∧
    p ((x.natAbs.factorization 2).factorization 3)}

private lemma pPrimaryParitySet_subset_eightDvd (p : ℕ → Prop) :
    pPrimaryParitySet p ⊆ {x : ℤ | 8 ∣ x} := by
  rintro x (rfl | ⟨-, _, h3, -⟩)
  · exact dvd_zero 8
  · have hdvd_nat : 8 ∣ x.natAbs :=
      dvd_trans (Nat.pow_dvd_pow 2 h3) (Nat.ordProj_dvd x.natAbs 2)
    exact Int.ofNat_dvd_left.mpr hdvd_nat

private lemma closure_pPrimaryInterProbe_zero :
    (ofFeature pPrimaryInterProbe).closure ({0} : Set ℤ) = {x : ℤ | 8 ∣ x} := by
  refine closure_ofFeature_eq_setOf_of_iff 0 ⟨0, rfl, by decide⟩ (by rintro _ rfl; decide)
    fun x ↦ ?_
  simp only [pPrimaryInterProbe]
  split_ifs with h8 <;> [exact iff_of_true rfl h8; exact iff_of_false (by decide) h8]

private lemma closure_pPrimaryParitySet (p : ℕ → Prop) :
    (ofFeature pPrimaryInterProbe).closure (pPrimaryParitySet p) = {x : ℤ | 8 ∣ x} := by
  refine closure_ofFeature_eq_setOf_of_iff 0 ⟨0, Or.inl rfl, by decide⟩ (fun w hw ↦ ?_)
    fun x ↦ ?_
  · have h8 : (8 : ℤ) ∣ w := pPrimaryParitySet_subset_eightDvd p hw
    simp [pPrimaryInterProbe, h8]
  · simp only [pPrimaryInterProbe]
    split_ifs with h8 <;> [exact iff_of_true rfl h8; exact iff_of_false (by decide) h8]

private lemma isApproxPPrimaryIdeal_pPrimaryParitySet {p : ℕ → Prop}
    (hp : ∀ e : ℕ, p (1 + e) ∨ p (2 + e))
    (hPrimeP : IsApproxPrimeIdeal pPrimaryInterProbe {x : ℤ | 2 ∣ x} {x : ℤ | 2 ∣ x}) :
    IsApproxPPrimaryIdeal pPrimaryInterProbe {x : ℤ | 2 ∣ x} {x : ℤ | 2 ∣ x}
      (pPrimaryParitySet p) := by
  let R : Set ℤ := {x : ℤ | 2 ∣ x}
  have hUpper : (ofFeature pPrimaryInterProbe).closure (pPrimaryParitySet p) = {x : ℤ | 8 ∣ x} :=
    closure_pPrimaryParitySet p
  have hSub : pPrimaryParitySet p ⊆ R := by
    rintro x (rfl | ⟨hx2, -⟩) <;> [exact dvd_zero 2; exact hx2]
  have hIdeal : IsApproxIdeal pPrimaryInterProbe R (pPrimaryParitySet p) := by
    refine isApproxIdeal_iff.mpr ⟨hSub, ⟨0, Or.inl rfl⟩, ?_, ?_, ?_⟩
    · intro _ _ ha hb; rw [hUpper]
      exact dvd_add (pPrimaryParitySet_subset_eightDvd p ha)
        (pPrimaryParitySet_subset_eightDvd p hb)
    · rintro a (rfl | ⟨ha2, ha0, h3, hp_val⟩)
      · exact Or.inl (by norm_num)
      · exact Or.inr ⟨dvd_neg.mpr ha2, neg_ne_zero.mpr ha0,
          by simpa [Int.natAbs_neg] using h3, by simpa [Int.natAbs_neg] using hp_val⟩
    · intro r _ _ ha; rw [hUpper]
      exact dvd_mul_of_dvd_right (pPrimaryParitySet_subset_eightDvd p ha) r
  have hExistsPow : ∀ ⦃b : ℤ⦄, b ∈ R → ∃ n : ℕ+, posPow b n ∈ pPrimaryParitySet p := fun b hb ↦ by
    by_cases hb0 : b = 0
    · subst hb0; exact ⟨1, by rw [posPow_one]; exact Or.inl rfl⟩
    · have hb_abs_ne : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
      have hb_dvd2 : 2 ∣ b.natAbs := Int.ofNat_dvd_left.mp hb
      have hk1 : 1 ≤ b.natAbs.factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hb_abs_ne).mp hb_dvd2
      have hk_ne : b.natAbs.factorization 2 ≠ 0 := by omega
      have hpow_mem : ∀ (m : ℕ+), 3 ≤ (m : ℕ) →
          p ((m : ℕ).factorization 3 + (b.natAbs.factorization 2).factorization 3) →
          posPow b m ∈ pPrimaryParitySet p := by
        intro m hm3 hpm
        rw [posPow_eq_pow]
        right
        refine ⟨dvd_pow hb m.ne_zero, pow_ne_zero (m : ℕ) hb0, ?_, ?_⟩
        · rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          exact Nat.le_trans hm3 (Nat.le_mul_of_pos_right (m : ℕ) hk1)
        · rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_mul m.ne_zero hk_ne, Finsupp.add_apply]
          exact hpm
      rcases hp ((b.natAbs.factorization 2).factorization 3) with hp1 | hp2
      · refine ⟨3, hpow_mem 3 (by decide) ?_⟩
        have hf3 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
        simpa [hf3] using hp1
      · refine ⟨9, hpow_mem 9 (by decide) ?_⟩
        have hf9 : (9 : ℕ).factorization 3 = 2 := by
          change ((3 : ℕ) ^ 2).factorization 3 = 2
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization_self Nat.prime_three]
        simpa [hf9] using hp2
  have hPrim : IsApproxPrimaryIdeal pPrimaryInterProbe R (pPrimaryParitySet p) :=
    isApproxPrimaryIdeal_iff.mpr ⟨hIdeal, fun _ b _ hb _ ↦ Or.inr (hExistsPow hb)⟩
  have hRad : approxRadical R (pPrimaryParitySet p) = R := by
    apply Set.Subset.antisymm (approxRadical_subset_left R _)
    intro b hb
    exact mem_approxRadical_iff.mpr ⟨hb, hExistsPow hb⟩
  exact isApproxPPrimaryIdeal_iff.mpr ⟨hPrim, hPrimeP, hRad⟩

/-- There exist a probe map `Φ : ℤ → Fin 2`, an approximate unital commutative ring `R`, an
approximate prime ideal `P` of `R`, and approximate `P`-primary ideals `W₁` and `W₂` of `R` such
that `(ofFeature Φ).closure R` forms approximate additive and multiplicative groupoids and
`(ofFeature Φ).closure (W₁ ∩ W₂) = (ofFeature Φ).closure W₁ ∩ (ofFeature Φ).closure W₂`, yet
`W₁ ∩ W₂` is neither an approximate `P`-primary ideal nor an approximate primary ideal of `R`. -/
theorem not_isApproxPPrimaryIdeal_inter_counterexample :
    ∃ (Φ : ℤ → Fin 2) (R P W₁ W₂ : Set ℤ),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxPrimeIdeal Φ R P ∧
        IsApproxPPrimaryIdeal Φ R P W₁ ∧
        IsApproxPPrimaryIdeal Φ R P W₂ ∧
        (ofFeature Φ).closure (W₁ ∩ W₂) =
          (ofFeature Φ).closure W₁ ∩ (ofFeature Φ).closure W₂ ∧
        ¬ IsApproxPPrimaryIdeal Φ R P (W₁ ∩ W₂) ∧
        ¬ IsApproxPrimaryIdeal Φ R (W₁ ∩ W₂) := by
  let R : Set ℤ := {x : ℤ | 2 ∣ x}
  let W₁ : Set ℤ := pPrimaryParitySet Odd
  let W₂ : Set ℤ := pPrimaryParitySet Even
  have hR_univ : (ofFeature pPrimaryInterProbe).closure R = Set.univ := by
    refine closure_ofFeature_eq_univ_of_surj fun y ↦ ?_
    fin_cases y
    · exact ⟨0, dvd_zero 2, by decide⟩
    · exact ⟨2, dvd_refl 2, by decide⟩
  obtain ⟨hRing, hAddGrp, hMulGrp⟩ :=
    unitalCommRing_and_groupoids_of_closure_univ hR_univ (fun _ ha ↦ dvd_neg.mpr ha)
  have hPrimeP : IsApproxPrimeIdeal pPrimaryInterProbe R R := by
    rw [isApproxPrimeIdeal_iff, isApproxIdeal_iff]
    refine ⟨⟨Set.Subset.rfl, ⟨0, dvd_zero 2⟩, ?_, fun _ ha ↦ dvd_neg.mpr ha, ?_⟩,
      fun a _ ha _ _ ↦ Or.inl ha⟩
    · intro _ _ _ _; simp [hR_univ]
    · intro _ _ _ _; simp [hR_univ]
  have hOdd_step : ∀ e : ℕ, Odd (1 + e) ∨ Odd (2 + e) := fun e ↦ by
    rcases Nat.even_or_odd (1 + e) with ⟨k, hk⟩ | hodd
    · exact Or.inr ⟨k, by omega⟩
    · exact Or.inl hodd
  have hEven_step : ∀ e : ℕ, Even (1 + e) ∨ Even (2 + e) := fun e ↦ by
    rcases Nat.even_or_odd (1 + e) with heven | ⟨k, hk⟩
    · exact Or.inl heven
    · exact Or.inr ⟨k + 1, by omega⟩
  have hW₁ : IsApproxPPrimaryIdeal pPrimaryInterProbe R R W₁ :=
    isApproxPPrimaryIdeal_pPrimaryParitySet hOdd_step hPrimeP
  have hW₂ : IsApproxPPrimaryIdeal pPrimaryInterProbe R R W₂ :=
    isApproxPPrimaryIdeal_pPrimaryParitySet hEven_step hPrimeP
  have hInter_eq : W₁ ∩ W₂ = ({0} : Set ℤ) := by
    ext x
    simp only [W₁, W₂, pPrimaryParitySet, Set.mem_inter_iff, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun hx ↦ ⟨Or.inl hx, Or.inl hx⟩⟩
    rintro ⟨hx | ⟨-, _, -, hodd⟩, hy | ⟨-, _, -, heven⟩⟩
    · exact hx
    · exact hx
    · exact hy
    · exact False.elim ((Nat.not_odd_iff_even.mpr heven) hodd)
  have hUpperInter :
      (ofFeature pPrimaryInterProbe).closure (W₁ ∩ W₂) =
        (ofFeature pPrimaryInterProbe).closure W₁ ∩
          (ofFeature pPrimaryInterProbe).closure W₂ := by
    rw [hInter_eq, closure_pPrimaryInterProbe_zero,
      closure_pPrimaryParitySet, closure_pPrimaryParitySet, Set.inter_self]
  have hNotPrim : ¬ IsApproxPrimaryIdeal pPrimaryInterProbe R (W₁ ∩ W₂) := by
    rw [isApproxPrimaryIdeal_iff]
    rintro ⟨-, hprim⟩
    have h2R : (2 : ℤ) ∈ R := dvd_refl 2
    have h4R : (4 : ℤ) ∈ R := ⟨2, rfl⟩
    have hprod : (2 : ℤ) * 4 ∈ (ofFeature pPrimaryInterProbe).closure (W₁ ∩ W₂) := by
      rw [hInter_eq, closure_pPrimaryInterProbe_zero]
      exact dvd_refl 8
    rcases hprim h2R h4R hprod with h2_mem | ⟨n, hn_mem⟩
    · rw [hInter_eq, Set.mem_singleton_iff] at h2_mem
      omega
    · rw [hInter_eq, Set.mem_singleton_iff, posPow_eq_pow] at hn_mem
      exact pow_ne_zero (n : ℕ) (by decide : (4 : ℤ) ≠ 0) hn_mem
  have hNotPPrim : ¬ IsApproxPPrimaryIdeal pPrimaryInterProbe R R (W₁ ∩ W₂) :=
    fun h ↦ hNotPrim h.isApproxPrimaryIdeal
  exact ⟨pPrimaryInterProbe, R, R, W₁, W₂, hRing, hAddGrp, hMulGrp, hPrimeP,
    hW₁, hW₂, hUpperInter, hNotPPrim, hNotPrim⟩

/-! ### Colon Set Counterexamples (Proposition 2) -/

/-- There exist a ring homomorphism `Φ : ℤ →+* ZMod 8`, an approximate unital commutative ring `R`,
an approximate ideal `W` of `R`, and an element `s ∈ R` such that `(ofFeature Φ).closure R` forms
approximate additive and multiplicative groupoids and `approxColon R W s` is nonempty, yet
`approxColon R W s` is not an approximate ideal of `R`. -/
theorem not_isApproxIdeal_approxColon_counterexample :
    ∃ (Φ : ℤ →+* ZMod 8) (R W : Set ℤ) (s : ℤ),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxIdeal Φ R W ∧
        s ∈ R ∧
        (approxColon R W s).Nonempty ∧
        ¬ IsApproxIdeal Φ R (approxColon R W s) := by
  let Φ : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  let R : Set ℤ := Set.univ
  let W : Set ℤ := {0, 8, -8}
  have hRing : IsApproxUnitalCommRing Φ R := isApproxUnitalCommRing_univ Φ
  have hIdealW : IsApproxIdeal Φ R W := isApproxIdeal_zero_pair_zmod8 ⟨1, rfl⟩
  have hColon_eq : approxColon R W 4 = ({0, 2, -2} : Set ℤ) := by
    ext l
    simp only [mem_approxColon_iff, R, Set.mem_univ, true_and, W,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hNotIdeal : ¬ IsApproxIdeal Φ R (approxColon R W 4) := fun hColIdeal ↦ by
    have h2_mem : (2 : ℤ) ∈ approxColon R W 4 := by rw [hColon_eq]; simp
    rcases mem_closure_ofFeature_iff_exists.mp
        (hColIdeal.add_mem_upperApprox h2_mem h2_mem) with
      ⟨y, hy_mem, hyΦ⟩
    rw [hColon_eq] at hy_mem
    rcases hy_mem with rfl | rfl | rfl <;> (revert hyΦ; decide)
  exact ⟨Φ, R, W, 4, hRing, hRing.isApproxRing.upperApprox_isApproxAddGroupoid,
    hRing.isApproxRing.upperApprox_isApproxMulGroupoid, hIdealW, trivial,
    by rw [hColon_eq]; exact ⟨0, by simp⟩, hNotIdeal⟩

/-- There exist a probe map `Φ : ZMod 2 × ZMod 2 → ZMod 2`, an approximate unital commutative ring
`R`, an approximate ideal `W` of `R`, and an element `s ∈ R` such that `(ofFeature Φ).closure R`
forms approximate additive and multiplicative groupoids, `approxColon R W s = ∅`, and
`approxColon R W s` is not an approximate ideal of `R`. -/
theorem approxColon_eq_empty_counterexample :
    ∃ (Φ : ZMod 2 × ZMod 2 → ZMod 2) (R W : Set (ZMod 2 × ZMod 2))
      (s : ZMod 2 × ZMod 2),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxIdeal Φ R W ∧
        s ∈ R ∧
        approxColon R W s = ∅ ∧
        ¬ IsApproxIdeal Φ R (approxColon R W s) := by
  obtain ⟨hRing, hAddGrp, hMulGrp, _, hPrime⟩ := zmod2Prod_offDiag_setup
  let R : Set (ZMod 2 × ZMod 2) := {(0, 1), (1, 0)}
  let W : Set (ZMod 2 × ZMod 2) := {(0, 1)}
  have hEmpty : approxColon R W (1, 0) = ∅ := by
    ext l; simp only [mem_approxColon_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) hmul <;>
      (change _ = ((0 : ZMod 2), (1 : ZMod 2)) at hmul; revert hmul; decide)
  refine ⟨Prod.fst, R, W, (1, 0), hRing, hAddGrp, hMulGrp, hPrime.isApproxIdeal,
    Or.inr rfl, hEmpty, fun hIdeal ↦ ?_⟩
  rcases hIdeal.nonempty with ⟨x, hx⟩; rw [hEmpty] at hx; exact hx

/-! ### 1-Absorbing Primary Counterexamples (Theorems 6 and 8) -/

private def oneAbsorbingCounterProbe (x : ZMod 8 × ZMod 2) : Fin 2 :=
  if x = (0, 0) ∨ x = (4, 0) then 0 else 1

/-- There exist a probe map `Φ : ZMod 8 × ZMod 2 → Fin 2`, an approximate unital commutative ring
`R`, and an approximate primary ideal `Q` of `R` such that `(ofFeature Φ).closure R` forms
approximate additive and multiplicative groupoids, yet `Q` is not an approximate `1`-absorbing
primary ideal of `R`. -/
theorem not_isApproxOneAbsorbingPrimaryIdeal_of_isApproxPrimaryIdeal_counterexample :
    ∃ (Φ : ZMod 8 × ZMod 2 → Fin 2) (R Q : Set (ZMod 8 × ZMod 2)),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxPrimaryIdeal Φ R Q ∧
        ¬ IsApproxOneAbsorbingPrimaryIdeal Φ R Q := by
  let excl : Set (ZMod 8 × ZMod 2) := {(0, 1), (4, 1), (2, 0), (6, 0)}
  let R : Set (ZMod 8 × ZMod 2) := Set.univ \ excl
  let Q : Set (ZMod 8 × ZMod 2) := {(0, 0), (4, 0)}
  have hNotExcl00 : ((0 : ZMod 8), (0 : ZMod 2)) ∉ excl := by
    simp only [excl, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have hNotExcl40 : ((4 : ZMod 8), (0 : ZMod 2)) ∉ excl := by
    simp only [excl, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have hNotExcl11 : ((1 : ZMod 8), (1 : ZMod 2)) ∉ excl := by
    simp only [excl, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have hR_univ : (ofFeature oneAbsorbingCounterProbe).closure R = Set.univ := by
    refine closure_ofFeature_eq_univ_of_surj fun y ↦ ?_
    fin_cases y
    · exact ⟨(0, 0), ⟨trivial, hNotExcl00⟩, by decide⟩
    · exact ⟨(1, 1), ⟨trivial, hNotExcl11⟩, by decide⟩
  have hnegR : ∀ ⦃a : ZMod 8 × ZMod 2⦄, a ∈ R → -a ∈ R := by
    have hneg_excl : ∀ a₁ : ZMod 8, ∀ a₂ : ZMod 2,
        ((-a₁, -a₂) = (0, 1) ∨ (-a₁, -a₂) = (4, 1) ∨
          (-a₁, -a₂) = (2, 0) ∨ (-a₁, -a₂) = (6, 0)) →
        ((a₁, a₂) = (0, 1) ∨ (a₁, a₂) = (4, 1) ∨
          (a₁, a₂) = (2, 0) ∨ (a₁, a₂) = (6, 0)) := by decide
    rintro ⟨a₁, a₂⟩ ⟨-, ha⟩
    refine ⟨trivial, fun hneg ↦ ha ?_⟩
    simp only [excl, Set.mem_insert_iff, Set.mem_singleton_iff] at hneg ⊢
    exact hneg_excl a₁ a₂ hneg
  obtain ⟨hRing, hAddGrp, hMulGrp⟩ :=
    unitalCommRing_and_groupoids_of_closure_univ hR_univ hnegR
  have hQ_upper : (ofFeature oneAbsorbingCounterProbe).closure Q = Q := by
    refine closure_ofFeature_eq_setOf_of_iff 0 ⟨(0, 0), Or.inl rfl, by decide⟩
      (by rintro _ (rfl | rfl) <;> decide) fun x ↦ ?_
    change oneAbsorbingCounterProbe x = 0 ↔ x = (0, 0) ∨ x = (4, 0)
    simp only [oneAbsorbingCounterProbe]
    split_ifs with hQ_mem <;>
      [exact iff_of_true rfl hQ_mem; exact iff_of_false (by decide) hQ_mem]
  have hIdealQ : IsApproxIdeal oneAbsorbingCounterProbe R Q := by
    have hmul4 : ∀ r₁ : ZMod 8, ∀ r₂ : ZMod 2,
        (r₁, r₂) * (4, 0) = (0, 0) ∨ (r₁, r₂) * (4, 0) = (4, 0) := by decide
    refine isApproxIdeal_iff.mpr ⟨?_, ⟨(0, 0), Or.inl rfl⟩, ?_, ?_, ?_⟩
    · rintro _ (rfl | rfl) <;> [exact ⟨trivial, hNotExcl00⟩; exact ⟨trivial, hNotExcl40⟩]
    · rintro _ _ (rfl | rfl) (rfl | rfl) <;>
        (rw [hQ_upper]; simp only [Q, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
    · rintro _ (rfl | rfl) <;>
        (simp only [Q, Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
    · rintro ⟨r₁, r₂⟩ _ _ (rfl | rfl)
      · change (r₁, r₂) * 0 ∈ (ofFeature oneAbsorbingCounterProbe).closure Q
        rw [mul_zero, hQ_upper]; exact Or.inl rfl
      · rw [hQ_upper]; exact hmul4 r₁ r₂
  have hPrimQ : IsApproxPrimaryIdeal oneAbsorbingCounterProbe R Q := by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h00 : ∀ a₁ b₁ : ZMod 8, a₁ ≠ 2 → a₁ ≠ 6 → b₁ ≠ 2 → b₁ ≠ 6 →
        (a₁ * b₁ = 0 ∨ a₁ * b₁ = 4) → (a₁ = 0 ∨ a₁ = 4) ∨ (b₁ = 0 ∨ b₁ = 4) := by decide
    have h01 : ∀ a₁ b₁ : ZMod 8, a₁ ≠ 2 → a₁ ≠ 6 → b₁ ≠ 0 → b₁ ≠ 4 →
        (a₁ * b₁ = 0 ∨ a₁ * b₁ = 4) → a₁ = 0 ∨ a₁ = 4 := by decide
    refine isApproxPrimaryIdeal_iff.mpr ⟨hIdealQ, ?_⟩
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨-, ha_excl⟩ ⟨-, hb_excl⟩ hab
    rw [hQ_upper] at hab
    simp only [excl, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, not_or] at ha_excl hb_excl
    simp only [Q, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_mul_mk, Prod.mk.injEq] at hab
    have hab1 : a₁ * b₁ = 0 ∨ a₁ * b₁ = 4 := hab.imp And.left And.left
    have hcases : ((a₁, a₂) = (0, 0) ∨ (a₁, a₂) = (4, 0)) ∨
        ((b₁, b₂) = (0, 0) ∨ (b₁, b₂) = (4, 0)) := by
      rcases hz2 a₂ with rfl | rfl <;> rcases hz2 b₂ with rfl | rfl
      · rcases h00 a₁ b₁ (fun h ↦ ha_excl.2.2.1 ⟨h, rfl⟩) (fun h ↦ ha_excl.2.2.2 ⟨h, rfl⟩)
            (fun h ↦ hb_excl.2.2.1 ⟨h, rfl⟩) (fun h ↦ hb_excl.2.2.2 ⟨h, rfl⟩) hab1 with
          (rfl | rfl) | (rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rcases h01 a₁ b₁ (fun h ↦ ha_excl.2.2.1 ⟨h, rfl⟩) (fun h ↦ ha_excl.2.2.2 ⟨h, rfl⟩)
            (fun h ↦ hb_excl.1 ⟨h, rfl⟩) (fun h ↦ hb_excl.2.1 ⟨h, rfl⟩) hab1 with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
      · rw [mul_comm] at hab1
        rcases h01 b₁ a₁ (fun h ↦ hb_excl.2.2.1 ⟨h, rfl⟩) (fun h ↦ hb_excl.2.2.2 ⟨h, rfl⟩)
            (fun h ↦ ha_excl.1 ⟨h, rfl⟩) (fun h ↦ ha_excl.2.1 ⟨h, rfl⟩) hab1 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have h11_ne : (1 : ZMod 2) * 1 ≠ 0 := by decide
        rcases hab with ⟨-, h10⟩ | ⟨-, h10⟩ <;> exact False.elim (h11_ne h10)
    rcases hcases with haQ | hbQ
    · exact Or.inl haQ
    · exact Or.inr ⟨1, by rw [posPow_one]; exact hbQ⟩
  have hNotOneAbs : ¬ IsApproxOneAbsorbingPrimaryIdeal oneAbsorbingCounterProbe R Q := by
    rw [isApproxOneAbsorbingPrimaryIdeal_iff]
    rintro ⟨-, habsorb⟩
    have haR : ((2 : ZMod 8), (1 : ZMod 2)) ∈ R :=
      ⟨trivial, by simp only [excl, Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩
    have hcR : ((1 : ZMod 8), (0 : ZMod 2)) ∈ R :=
      ⟨trivial, by simp only [excl, Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩
    have hna : ¬ IsApproxUnit R ((2 : ZMod 8), (1 : ZMod 2)) := by
      have hno2 : ∀ y₁ : ZMod 8, y₁ * 2 ≠ 1 := by decide
      rw [isApproxUnit_iff]
      rintro ⟨-, ⟨⟨y₁, _⟩, -, hy⟩, -⟩
      exact hno2 y₁ (congrArg Prod.fst hy)
    have hnc : ¬ IsApproxUnit R ((1 : ZMod 8), (0 : ZMod 2)) := by
      have hno0 : ∀ y₂ : ZMod 2, y₂ * 0 ≠ 1 := by decide
      rw [isApproxUnit_iff]
      rintro ⟨-, ⟨⟨_, y₂⟩, -, hy⟩, -⟩
      exact hno0 y₂ (congrArg Prod.snd hy)
    have hprod : ((2 : ZMod 8), (1 : ZMod 2)) * (2, 1) * (1, 0) ∈
        (ofFeature oneAbsorbingCounterProbe).closure Q := by
      rw [hQ_upper]
      exact Or.inr (by decide)
    rcases habsorb haR hna haR hna hcR hnc hprod with habQ | hcRad
    · simp only [Q, Set.mem_insert_iff, Set.mem_singleton_iff] at habQ
      revert habQ; decide
    · rcases (mem_approxRadical_iff.mp hcRad).2 with ⟨n, hnQ⟩
      rw [posPow_prod, posPow_eq_pow, posPow_eq_pow, one_pow, zero_pow n.ne_zero] at hnQ
      simp only [Q, Set.mem_insert_iff, Set.mem_singleton_iff] at hnQ
      revert hnQ; decide
  exact ⟨oneAbsorbingCounterProbe, R, Q, hRing, hAddGrp, hMulGrp, hPrimQ, hNotOneAbs⟩

/-- Without relative saturation `(ofFeature Φ).closure W ∩ R ⊆ W`, the opening claim in the
proof of Theorem 8 (`main.tex` line 448) fails: under `Φ : ZMod 4 →+* ZMod 2` with
`R = Set.univ` and `W = {0}`, `W` is an approximate `1`-absorbing primary ideal that is not
approximately primary, yet no non-unit pair `a, b ∈ R` satisfies `a * b ∈ (ofFeature Φ).closure W`,
`a ∉ W`, and `b ∉ approxRadical R W`. -/
theorem exists_isApproxOneAbsorbingPrimary_not_primary_no_nonunit_witness_counterexample :
    ∃ (Φ : ZMod 4 →+* ZMod 2) (R W : Set (ZMod 4)),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxOneAbsorbingPrimaryIdeal Φ R W ∧
        ¬ IsApproxPrimaryIdeal Φ R W ∧
        ¬ ∃ a ∈ R, ∃ b ∈ R, ¬ IsApproxUnit R a ∧ ¬ IsApproxUnit R b ∧
          a * b ∈ (ofFeature Φ).closure W ∧ a ∉ W ∧ b ∉ approxRadical R W := by
  let Φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  let R : Set (ZMod 4) := Set.univ
  let W : Set (ZMod 4) := {0}
  have hRing : IsApproxUnitalCommRing Φ R := isApproxUnitalCommRing_univ Φ
  have hW_upper : (ofFeature Φ).closure W = {x : ZMod 4 | Φ x = 0} :=
    closure_ofFeature_eq_of_const_image ⟨0, rfl, map_zero Φ⟩ (by rintro _ rfl; exact map_zero Φ)
  have hIdealW : IsApproxIdeal Φ R W := by
    rw [isApproxIdeal_iff]
    refine ⟨Set.subset_univ _, ⟨0, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ rfl rfl; rw [hW_upper, Set.mem_ofPred_eq, add_zero, map_zero]
    · rintro _ rfl; simp [W]
    · rintro r _ _ rfl; rw [hW_upper, Set.mem_ofPred_eq, mul_zero, map_zero]
  have hNotUnit_eq : ∀ x : ZMod 4, ¬ IsApproxUnit R x → x = 0 ∨ x = 2 := by
    intro x hnx
    have hex : ∀ z : ZMod 4, z ≠ 0 → z ≠ 2 → ∃ y : ZMod 4, y * z = 1 ∧ z * y = 1 := by decide
    by_contra h02
    rw [not_or] at h02
    rcases hex x h02.1 h02.2 with ⟨y, hy1, hy2⟩
    exact hnx (isApproxUnit_iff.mpr ⟨trivial, ⟨y, trivial, hy1⟩, ⟨y, trivial, hy2⟩⟩)
  have hOneAbs : IsApproxOneAbsorbingPrimaryIdeal Φ R W := by
    rw [isApproxOneAbsorbingPrimaryIdeal_iff]
    refine ⟨hIdealW, fun a b c _ hna _ hnb _ _ _ ↦ ?_⟩
    left
    rw [Set.mem_singleton_iff]
    rcases hNotUnit_eq a hna with rfl | rfl <;> rcases hNotUnit_eq b hnb with rfl | rfl <;> decide
  have hNotPrim : ¬ IsApproxPrimaryIdeal Φ R W := by
    rw [isApproxPrimaryIdeal_iff]
    rintro ⟨-, hprim⟩
    have hprod : (2 : ZMod 4) * 1 ∈ (ofFeature Φ).closure W := by
      rw [hW_upper, Set.mem_ofPred_eq]
      decide
    rcases hprim trivial trivial hprod with h2 | ⟨n, hn⟩
    · change (2 : ZMod 4) = 0 at h2; revert h2; decide
    · rw [Set.mem_singleton_iff, posPow_eq_pow, one_pow] at hn
      revert hn; decide
  have hNoWitness :
      ¬ ∃ a ∈ R, ∃ b ∈ R, ¬ IsApproxUnit R a ∧ ¬ IsApproxUnit R b ∧
        a * b ∈ (ofFeature Φ).closure W ∧ a ∉ W ∧ b ∉ approxRadical R W := by
    rintro ⟨a, -, b, -, hna, hnb, -, haW, hbRad⟩
    rw [Set.mem_singleton_iff] at haW
    rcases hNotUnit_eq a hna with rfl | rfl
    · exact haW rfl
    · have hb_rad : b ∈ approxRadical R W := by
        rw [mem_approxRadical_iff]
        refine ⟨trivial, 2, ?_⟩
        rw [Set.mem_singleton_iff, posPow_eq_pow]
        rcases hNotUnit_eq b hnb with rfl | rfl <;> decide
      exact hbRad hb_rad
  exact ⟨Φ, R, W, hRing, hRing.isApproxRing.upperApprox_isApproxAddGroupoid,
    hRing.isApproxRing.upperApprox_isApproxMulGroupoid, hOneAbs, hNotPrim, hNoWitness⟩

/-! ### Product Primary Ideal Under Uncoupled Factor Probes (Theorem 9) -/

/-- There exist probe maps `Φ₁ : ZMod 4 → Unit`, `Φ₂ : ZMod 2 → Unit`, and
`Φ : ZMod 4 × ZMod 2 → ZMod 4`, approximate unital commutative rings `R₁ ⊆ ZMod 4` and
`R₂ ⊆ ZMod 2`, and a subset `N ⊆ R₁` such that `R₁ ×ˢ R₂` is an approximate unital commutative ring
with
`(ofFeature Φ).closure (R₁ ×ˢ R₂) = (ofFeature Φ₁).closure R₁ ×ˢ (ofFeature Φ₂).closure R₂`
and `N ×ˢ R₂` is an approximate primary ideal of `R₁ ×ˢ R₂` under `Φ`, while `N` is not an
approximate primary ideal of `R₁` under `Φ₁`. -/
theorem not_isApproxPrimaryIdeal_of_prod_counterexample :
    ∃ (Φ₁ : ZMod 4 → Unit) (Φ₂ : ZMod 2 → Unit) (Φ : ZMod 4 × ZMod 2 → ZMod 4)
      (R₁ N : Set (ZMod 4)) (R₂ : Set (ZMod 2)),
      IsApproxUnitalCommRing Φ₁ R₁ ∧
        IsApproxUnitalCommRing Φ₂ R₂ ∧
        IsApproxUnitalCommRing Φ (R₁ ×ˢ R₂) ∧
        (ofFeature Φ).closure (R₁ ×ˢ R₂) =
          (ofFeature Φ₁).closure R₁ ×ˢ (ofFeature Φ₂).closure R₂ ∧
        IsApproxPrimaryIdeal Φ (R₁ ×ˢ R₂) (N ×ˢ R₂) ∧
        ¬ IsApproxPrimaryIdeal Φ₁ R₁ N := by
  let Φ₁ : ZMod 4 → Unit := fun _ ↦ ()
  let Φ₂ : ZMod 2 → Unit := fun _ ↦ ()
  let Φ : ZMod 4 × ZMod 2 → ZMod 4 := Prod.fst
  let R₁ : Set (ZMod 4) := Set.univ
  let N : Set (ZMod 4) := {0}
  let R₂ : Set (ZMod 2) := Set.univ
  have hProd_eq : R₁ ×ˢ R₂ = Set.univ := Set.univ_prod_univ
  have hUpperM : (ofFeature Φ).closure (N ×ˢ R₂) = {x : ZMod 4 × ZMod 2 | x.1 = 0} :=
    closure_ofFeature_eq_of_const_image ⟨(0, 0), ⟨rfl, trivial⟩, rfl⟩
      (by rintro ⟨_, _⟩ ⟨rfl, -⟩; rfl)
  have hIdealM : IsApproxIdeal Φ (R₁ ×ˢ R₂) (N ×ˢ R₂) := by
    refine isApproxIdeal_iff.mpr ⟨by rw [hProd_eq]; exact Set.subset_univ _,
      ⟨(0, 0), ⟨rfl, trivial⟩⟩, ?_, ?_, ?_⟩
    · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, -⟩ ⟨rfl, -⟩; rw [hUpperM]; simp
    · rintro ⟨_, _⟩ ⟨rfl, -⟩; exact ⟨by simp [N], trivial⟩
    · rintro ⟨_, _⟩ ⟨_, _⟩ _ ⟨rfl, -⟩; rw [hUpperM]; simp
  have hPrimM : IsApproxPrimaryIdeal Φ (R₁ ×ˢ R₂) (N ×ˢ R₂) := by
    refine isApproxPrimaryIdeal_iff.mpr ⟨hIdealM, fun ⟨a₁, _⟩ ⟨b₁, b₂⟩ _ _ hab ↦ ?_⟩
    rw [hUpperM] at hab; change a₁ * b₁ = 0 at hab
    by_cases ha₁ : a₁ = 0
    · exact Or.inl ⟨ha₁, trivial⟩
    · refine Or.inr ⟨2, ?_⟩
      rw [posPow_prod, posPow_eq_pow, posPow_eq_pow]
      exact ⟨sq_eq_zero_of_mul_eq_zero_zmod4 a₁ b₁ ha₁ hab, trivial⟩
  have hNotPrimN : ¬ IsApproxPrimaryIdeal Φ₁ R₁ N := by
    rw [isApproxPrimaryIdeal_iff]; rintro ⟨-, hprim⟩
    have h1_prod : (1 : ZMod 4) * 1 ∈ (ofFeature Φ₁).closure N :=
      mem_closure_ofFeature_iff_exists.mpr ⟨0, rfl, rfl⟩
    rcases hprim trivial trivial h1_prod with h1_zero | ⟨n, hn_zero⟩
    · change (1 : ZMod 4) = 0 at h1_zero; revert h1_zero; decide
    · rw [posPow_eq_pow, one_pow] at hn_zero
      change (1 : ZMod 4) = 0 at hn_zero; revert hn_zero; decide
  refine ⟨Φ₁, Φ₂, Φ, R₁, N, R₂, isApproxUnitalCommRing_univ Φ₁,
    isApproxUnitalCommRing_univ Φ₂, hProd_eq.symm ▸ isApproxUnitalCommRing_univ Φ, ?_,
    hPrimM, hNotPrimN⟩
  rw [hProd_eq, closure_ofFeature_univ, closure_ofFeature_univ, closure_ofFeature_univ,
    Set.univ_prod_univ]

/-! ### Theorem 7 Failing Without Relative Saturation -/

/-- Even for a ring homomorphism `Φ : ℚ →+* ZMod 1`, `R = Set.univ`, and a proper approximate
`1`-absorbing primary ideal `Q`, `approxRadical R Q` fails to be an approximate prime ideal when
relative saturation `(ofFeature Φ).closure Q ∩ R ⊆ Q` is omitted. -/
theorem not_isApproxPrimeIdeal_approxRadical_oneAbsorbing_of_not_sat_counterexample :
    ∃ (Φ : ℚ →+* ZMod 1) (R Q : Set ℚ),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        (∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R) ∧
        IsApproxProperIdeal Φ R Q ∧
        IsApproxOneAbsorbingPrimaryIdeal Φ R Q ∧
        ¬ IsApproxPrimeIdeal Φ R (approxRadical R Q) := by
  let Φ : ℚ →+* ZMod 1 :=
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let Q : Set ℚ := {0, 1, -1}
  have hQ_ideal : IsApproxIdeal Φ Set.univ Q := by
    rw [isApproxIdeal_iff]
    refine ⟨Set.subset_univ _, ⟨0, by simp [Q]⟩, ?_, ?_, ?_⟩
    · intro _ _ _ _; exact (mem_closure_ofFeature_iff_exists).mpr ⟨0, by simp [Q], rfl⟩
    · intro a ha; rcases ha with rfl | rfl | rfl <;> simp [Q]
    · intro _ _ _ _; exact (mem_closure_ofFeature_iff_exists).mpr ⟨0, by simp [Q], rfl⟩
  have hRing : IsApproxUnitalCommRing Φ Set.univ := isApproxUnitalCommRing_univ Φ
  refine ⟨Φ, Set.univ, Q, hRing, hRing.isApproxRing.upperApprox_isApproxAddGroupoid,
    hRing.isApproxRing.upperApprox_isApproxMulGroupoid, fun _ _ _ _ ↦ trivial, ?_, ?_, ?_⟩
  · rw [isApproxProperIdeal_iff]
    refine ⟨hQ_ideal, ?_⟩
    intro hEq
    have h2 : (2 : ℚ) ∈ Q := by rw [hEq]; trivial
    rcases h2 with h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rw [isApproxOneAbsorbingPrimaryIdeal_iff]
    refine ⟨hQ_ideal, ?_⟩
    intro a b c _ _ _ _ _ hnc _
    right
    have hc0 : c = 0 := by
      by_contra hc
      exact hnc ((isApproxUnit_iff).mpr
        ⟨trivial, ⟨c⁻¹, trivial, inv_mul_cancel₀ hc⟩, ⟨c⁻¹, trivial, mul_inv_cancel₀ hc⟩⟩)
    exact mem_approxRadical_iff.mpr ⟨trivial, 1, by simp [hc0, Q]⟩
  · intro hPrime
    have hcl : (2 : ℚ) * 2 ∈ (ofFeature Φ).closure (approxRadical Set.univ Q) :=
      (mem_closure_ofFeature_iff_exists).mpr
        ⟨0, mem_approxRadical_iff.mpr ⟨trivial, 1, by simp [Q]⟩, rfl⟩
    rcases hPrime.mem_or_mem trivial trivial hcl with h2 | h2
    all_goals
      rcases mem_approxRadical_iff.mp h2 with ⟨_, n, hn⟩
      rw [posPow_eq_pow] at hn
      have h1lt : (1 : ℚ) < (2 : ℚ) ^ (n : ℕ) :=
        one_lt_pow₀ one_lt_two (PNat.ne_zero n)
      rcases hn with h | h | h
      · rw [h] at h1lt; exact absurd h1lt (by decide)
      · rw [h] at h1lt; exact absurd h1lt (lt_irrefl 1)
      · rw [h] at h1lt; exact absurd h1lt (by decide)

end Papers.arxiv_2507_09357

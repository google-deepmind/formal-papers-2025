module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengen Fang, Lanqiang Li, Fuyin Tian, Li
   Liu, "Several new classes of optimal p-ary cyclic codes", arXiv:2509.09951 (v1),
   https://arxiv.org/abs/2509.09951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.NormNum.Prime

/-!
# Core Definitions and Bridges for Optimal $p$-ary Cyclic Codes

Shared definitions and foundational bridges for formalizing `arXiv:2509.09951v1`
(*Several new classes of optimal $p$-ary cyclic codes* by Mengen Fang, Lanqiang Li, Fuyin Tian,
and Li Liu):

1. `IsDistanceOptimal`: linear-code distance optimality at fixed length `n` and dimension `k`,
   together with the sphere-packing and Singleton upper bound `d ≤ 4` for parameters
   `[p^m - 1, p^m - 2m - 2, d]` (`p ≥ 5` prime, `m ≥ 1`).
2. `cyclicCodeOfZeroSet`: cyclic codes over `ZMod p` defined by a finite index set `J` of
   pairwise disjoint cyclotomic cosets with respect to a primitive `(p^m - 1)`-th root of unity,
   with exact dimension, zero-evaluation membership, and weight-`3` / weight-`2` codeword
   characterizations.
3. `quarticChar` and quadratic-character / Frobenius-power lemmas over finite fields `E` of odd
   characteristic.

## Main declarations

* `Papers.«arxiv-2509.09951».IsDistanceOptimal`
* `Papers.«arxiv-2509.09951».optimal_of_hammingMinDist_eq_four`
* `Papers.«arxiv-2509.09951».hammingMinDist_le_four_of_finrank_eq`
* `Papers.«arxiv-2509.09951».cyclicCodeOfZeroSet`
* `Papers.«arxiv-2509.09951».finrank_cyclicCodeOfZeroSet`
* `Papers.«arxiv-2509.09951».mem_cyclicCodeOfZeroSet_iff`
* `Papers.«arxiv-2509.09951».exists_weight_two_cyclicCodeOfZeroSet_iff`
* `Papers.«arxiv-2509.09951».exists_weight_three_cyclicCodeOfZeroSet_iff`
* `Papers.«arxiv-2509.09951».quarticChar`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Sections 1–2 and
  Eqs. (1) and (3) (`Fang_Mengen.tex:135, 205`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial TauCeti ZMod

/-! ### Optimality and Sphere-Packing / Singleton Upper Bounds -/

section Optimality

/-- A nonzero linear code `C` of length `n` over a finite field `F` is **distance-optimal** if
no linear code `C'` of the same length and dimension has strictly larger minimum Hamming distance.
-/
@[expose] def IsDistanceOptimal {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) : Prop :=
  C ≠ ⊥ ∧
    ∀ C' : LinearCode F (Fin n),
      Module.finrank F C' = Module.finrank F C →
        (C' : Set (Fin n → F)).hammingMinDist ≤ (C : Set (Fin n → F)).hammingMinDist

/-- Unfolding characterization of `IsDistanceOptimal`. -/
@[simp, grind =]
theorem isDistanceOptimal_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : LinearCode F (Fin n)} :
    IsDistanceOptimal C ↔
      C ≠ ⊥ ∧
        ∀ C' : LinearCode F (Fin n),
          Module.finrank F C' = Module.finrank F C →
            (C' : Set (Fin n → F)).hammingMinDist ≤ (C : Set (Fin n → F)).hammingMinDist :=
  Iff.rfl

private lemma two_add_two_mul_lt_pow {p m : ℕ} (hp : 5 ≤ p) (hm : 1 ≤ m) :
    2 * m + 2 < p ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; omega
    · have ihk := ih hk
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      calc
        2 * (k + 1) + 2 = 2 * k + 2 + 2 := by ring
        _ < p ^ k + 2 := by omega
        _ < 5 * p ^ k := by omega
        _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
        _ = p ^ (k + 1) := (pow_succ' p k).symm

private lemma hammingBallVolume_two_formula (p n : ℕ) :
    2 * hammingBallVolume p n 2 = 2 + 2 * n * (p - 1) + n * (n - 1) * (p - 1) ^ 2 := by
  rw [hammingBallVolume_succ, hammingBallVolume_succ, hammingBallVolume_zero_right]
  simp only [hammingSphereVolume_def, zero_add, pow_one]
  have hch1 : n.choose 1 = n := Nat.choose_one_right n
  have hch2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    rcases Nat.even_mul_pred_self n with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  rw [hch1]
  change 2 * (1 + n * (p - 1) + n.choose 2 * (p - 1) ^ 2) =
    2 + 2 * n * (p - 1) + n * (n - 1) * (p - 1) ^ 2
  have h1 : 2 * (1 + n * (p - 1) + n.choose 2 * (p - 1) ^ 2) =
      2 + 2 * n * (p - 1) + (2 * n.choose 2) * (p - 1) ^ 2 := by ring
  rw [h1, hch2]

private lemma card_mul_ball_gt_pow_of_ge_five {p m : ℕ} (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hnot51 : ¬ (p = 5 ∧ m = 1)) :
    p ^ (p ^ m - 2 * m - 2) * hammingBallVolume p (p ^ m - 1) 2 > p ^ (p ^ m - 1) := by
  set P := p ^ m with hP_def
  have hPm : 2 * m + 2 < P := two_add_two_mul_lt_pow hp hm
  have hm0 : m ≠ 0 := by omega
  have hP5 : 5 ≤ P := le_trans hp (Nat.le_self_pow hm0 p)
  have hk_eq : (p ^ m - 2 * m - 2) + (2 * m + 1) = P - 1 := by omega
  have hpow_eq : p ^ (P - 1) = p ^ (p ^ m - 2 * m - 2) * p ^ (2 * m + 1) := by
    rw [← pow_add, hk_eq]
  rw [hpow_eq]
  refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (by omega) _)
  have hp2m : p ^ (2 * m + 1) = p * P ^ 2 := by
    rw [pow_add, pow_one, mul_comm, hP_def, ← pow_mul, mul_comm m 2]
  rw [hp2m]
  suffices h : 2 * (p * P ^ 2) < 2 * hammingBallVolume p (P - 1) 2 by omega
  rw [hammingBallVolume_two_formula p (P - 1)]
  suffices hpos_z : 2 * ((p : ℤ) * (P : ℤ) ^ 2) <
      (2 + 2 * ((P - 1 : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) +
        ((P - 1 : ℕ) : ℤ) * ((P - 1 - 1 : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) ^ 2) by
    zify; exact hpos_z
  have hP_zCast : ((P - 1 : ℕ) : ℤ) = (P : ℤ) - 1 := by omega
  have hP2_zCast : ((P - 1 - 1 : ℕ) : ℤ) = (P : ℤ) - 2 := by omega
  have hp_zCast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [hP_zCast, hP2_zCast, hp_zCast]
  have halg :
      (2 + 2 * ((P : ℤ) - 1) * ((p : ℤ) - 1) +
        ((P : ℤ) - 1) * ((P : ℤ) - 2) * ((p : ℤ) - 1) ^ 2) - 2 * ((p : ℤ) * (P : ℤ) ^ 2) =
      (P : ℤ) * (((p : ℤ) ^ 2 - 4 * p + 1) * P - (3 * (p : ℤ) ^ 2 - 8 * p + 5)) +
        2 * ((p : ℤ) ^ 2 - 3 * p + 3) := by ring
  have hconst : (0 : ℤ) < 2 * ((p : ℤ) ^ 2 - 3 * p + 3) := by nlinarith
  have hmain : (0 : ℤ) ≤
      (P : ℤ) * (((p : ℤ) ^ 2 - 4 * p + 1) * P - (3 * (p : ℤ) ^ 2 - 8 * p + 5)) := by
    have hp_z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hp6 : 6 ≤ p := by
        by_contra hlt
        exact hnot51 ⟨by omega, rfl⟩
      have hp_ge6 : (6 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp6
      have hP_eq : (P : ℤ) = p := by simp [P]
      rw [hP_eq]
      have hfac : ((p : ℤ) ^ 2 - 4 * p + 1) * p - (3 * (p : ℤ) ^ 2 - 8 * p + 5) =
          (p - 6) * ((p : ℤ) ^ 2 - p + 1) + (2 * p + 1) := by ring
      rw [hfac]
      have hsq : (0 : ℤ) ≤ (p : ℤ) ^ 2 - p + 1 := by nlinarith
      have hmul : (0 : ℤ) ≤ (p - 6) * ((p : ℤ) ^ 2 - p + 1) := mul_nonneg (by omega) hsq
      have hbr : (0 : ℤ) ≤ (p - 6) * ((p : ℤ) ^ 2 - p + 1) + (2 * p + 1) := by omega
      exact mul_nonneg (by omega) hbr
    · have h2le : 2 ≤ m := hm2
      have hP_ge : (p : ℤ) ^ 2 ≤ (P : ℤ) := by
        have : p ^ 2 ≤ P := by rw [hP_def]; exact Nat.pow_le_pow_right (by omega) h2le
        exact_mod_cast this
      have hc1 : (0 : ℤ) < (p : ℤ) ^ 2 - 4 * p + 1 := by nlinarith
      have hc2 : 3 * (p : ℤ) ^ 2 - 8 * p + 5 ≤ ((p : ℤ) ^ 2 - 4 * p + 1) * (p : ℤ) ^ 2 := by
        have hdiff : ((p : ℤ) ^ 2 - 4 * p + 1) * (p : ℤ) ^ 2 - (3 * (p : ℤ) ^ 2 - 8 * p + 5) =
            ((p : ℤ) - 5) * ((p : ℤ) ^ 3 + (p : ℤ) ^ 2 + 3 * p + 23) + 110 := by ring
        nlinarith
      have hc3 : ((p : ℤ) ^ 2 - 4 * p + 1) * (p : ℤ) ^ 2 ≤ ((p : ℤ) ^ 2 - 4 * p + 1) * P :=
        mul_le_mul_of_nonneg_left hP_ge hc1.le
      exact mul_nonneg (by positivity) (by linarith)
  linarith [halg]

/-- Sphere-packing and Singleton upper bound: any linear code `C'` over `ZMod p` (`p ≥ 5` prime)
of length `p ^ m - 1` (`m ≥ 1`) and dimension `p ^ m - 2 * m - 2` has minimum Hamming distance
at most `4`. -/
theorem hammingMinDist_le_four_of_finrank_eq {p m : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (hm : 1 ≤ m) {C' : LinearCode (ZMod p) (Fin (p ^ m - 1))}
    (hdim : Module.finrank (ZMod p) C' = p ^ m - 2 * m - 2) :
    (C' : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist ≤ 4 := by
  by_contra hlt
  push Not at hlt
  by_cases h51 : p = 5 ∧ m = 1
  · rcases h51 with ⟨rfl, rfl⟩
    have hcard := Set.hammingMinDist_le_card (C := (C' : Set (Fin (5 ^ 1 - 1) → ZMod 5)))
    simp only [Fintype.card_fin] at hcard
    omega
  · have hsp := TauCeti.sphere_packing_bound (C := (C' : Set (Fin (p ^ m - 1) → ZMod p))) (t := 2)
      (Or.inr (by omega))
    have hcardC : Nat.card (C' : Set (Fin (p ^ m - 1) → ZMod p)) = p ^ (p ^ m - 2 * m - 2) := by
      have h1 : Nat.card C' = Nat.card (ZMod p) ^ Module.finrank (ZMod p) C' :=
        Module.natCard_eq_pow_finrank
      simpa [Nat.card_zmod, hdim] using h1
    simp only [ZMod.card, Fintype.card_fin] at hsp
    rw [hcardC] at hsp
    have hgt := card_mul_ball_gt_pow_of_ge_five hp hm h51
    omega

/-- Any linear code over `ZMod p` (`p ≥ 5` prime) with parameters
`[p ^ m - 1, p ^ m - 2 * m - 2, 4]` (`m ≥ 1`) is distance-optimal. -/
theorem optimal_of_hammingMinDist_eq_four {p m : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (hm : 1 ≤ m) {C : LinearCode (ZMod p) (Fin (p ^ m - 1))}
    (hdim : Module.finrank (ZMod p) C = p ^ m - 2 * m - 2)
    (hdist : (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 4) :
    IsDistanceOptimal C := by
  refine ⟨?_, fun C' hdim' ↦ ?_⟩
  · intro hbot
    have h0 : Module.finrank (ZMod p) C = 0 := by rw [hbot]; simp
    have hlt := two_add_two_mul_lt_pow hp hm
    omega
  · rw [hdist]
    exact hammingMinDist_le_four_of_finrank_eq hp hm (hdim'.trans hdim)

end Optimality

/-! ### Cyclic Codes Defined by Zero Sets and Weight-`2` / Weight-`3` Equations -/

section CyclicZeroSet

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Generator polynomial `∏ j ∈ J, minpoly (ZMod p) (β ^ j.val)` for a zero-index set `J`. -/
@[expose] noncomputable def zeroSetGenPoly {E : Type*} [Field E] [Algebra (ZMod p) E] {n : ℕ}
    (β : E) (J : Finset (ZMod n)) : (ZMod p)[X] :=
  ∏ j ∈ J, minpoly (ZMod p) (β ^ j.val)

/-- Unfolding identity for `zeroSetGenPoly`. -/
theorem zeroSetGenPoly_def {E : Type*} [Field E] [Algebra (ZMod p) E] {n : ℕ}
    (β : E) (J : Finset (ZMod n)) :
    zeroSetGenPoly β J = ∏ j ∈ J, minpoly (ZMod p) (β ^ j.val) := rfl

/-- The `p`-ary cyclic code `C_p(J)` generated by the minimal polynomials of `β ^ j.val` for
`j ∈ J`. -/
@[expose] noncomputable def cyclicCodeOfZeroSet {E : Type*} [Field E] [Algebra (ZMod p) E] {n : ℕ}
    (β : E) (J : Finset (ZMod n)) : LinearCode (ZMod p) (Fin n) :=
  cyclicCodeOfGenPoly n (zeroSetGenPoly (p := p) β J)

/-- Unfolding identity for `cyclicCodeOfZeroSet`. -/
theorem cyclicCodeOfZeroSet_def {E : Type*} [Field E] [Algebra (ZMod p) E] {n : ℕ}
    (β : E) (J : Finset (ZMod n)) :
    cyclicCodeOfZeroSet (p := p) β J = cyclicCodeOfGenPoly n (zeroSetGenPoly (p := p) β J) := rfl

private lemma isIntegral_pow_of_pow_eq_one {E : Type*} [Field E] [Algebra (ZMod p) E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (j : ZMod n) :
    IsIntegral (ZMod p) (β ^ j.val) := by
  refine ⟨X ^ n - 1, monic_X_pow_sub_C 1 (NeZero.ne n), ?_⟩
  rw [← aeval_def, map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm j.val n, pow_mul,
    hβ.pow_eq_one, one_pow, sub_self]

private lemma minpoly_pow_dvd_X_pow_sub_one {E : Type*} [Field E] [Algebra (ZMod p) E]
    {n : ℕ} {β : E} (hβ : IsPrimitiveRoot β n) (j : ZMod n) :
    minpoly (ZMod p) (β ^ j.val) ∣ (X ^ n - 1 : (ZMod p)[X]) := by
  apply minpoly.dvd
  rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm j.val n, pow_mul, hβ.pow_eq_one,
    one_pow, sub_self]

private lemma isCoprime_minpoly_of_not_mem_coset {E : Type*} [Field E] [Algebra (ZMod p) E]
    [Algebra.IsAlgebraic (ZMod p) E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {i j : ZMod n} (hnot : i ∉ cyclotomicCoset n p j) :
    IsCoprime (minpoly (ZMod p) (β ^ i.val)) (minpoly (ZMod p) (β ^ j.val)) := by
  have hint_i := isIntegral_pow_of_pow_eq_one (p := p) hβ i
  have hint_j := isIntegral_pow_of_pow_eq_one (p := p) hβ j
  have hirr_i := minpoly.irreducible hint_i
  have hirr_j := minpoly.irreducible hint_j
  have hmon_i := minpoly.monic hint_i
  have hmon_j := minpoly.monic hint_j
  have hne_mp : minpoly (ZMod p) (β ^ i.val) ≠ minpoly (ZMod p) (β ^ j.val) := by
    rw [ne_eq, ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset (ZMod p) hβ, ZMod.card]
    exact hnot
  refine hirr_i.coprime_iff_not_dvd.mpr fun hdvd ↦ hne_mp ?_
  exact Polynomial.eq_of_monic_of_associated hmon_i hmon_j
    (hirr_i.associated_of_dvd hirr_j hdvd)

/-- For pairwise non-conjugate zero indices `J` modulo `n = p ^ m - 1`, `zeroSetGenPoly β J`
divides `X ^ n - 1`. -/
theorem zeroSetGenPoly_dvd_X_pow_sub_one {E : Type*} [Field E] [Algebra (ZMod p) E]
    [Algebra.IsAlgebraic (ZMod p) E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (p ^ m - 1)) {J : Finset (ZMod (p ^ m - 1))}
    (hdisj : (J : Set (ZMod (p ^ m - 1))).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j) :
    zeroSetGenPoly (p := p) β J ∣ (X ^ (p ^ m - 1) - 1 : (ZMod p)[X]) := by
  have hp_gt : 1 < p := Fact.out (p := Nat.Prime p) |>.one_lt
  have hm0 : m ≠ 0 := by omega
  have hP_pos : 1 < p ^ m := Nat.one_lt_pow hm0 hp_gt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  rw [zeroSetGenPoly_def]
  exact Finset.prod_dvd_of_coprime
    (fun i hi j hj hij ↦ isCoprime_minpoly_of_not_mem_coset hβ (hdisj hi hj hij))
    (fun j _ ↦ minpoly_pow_dvd_X_pow_sub_one hβ j)

/-- Every `cyclicCodeOfZeroSet β J` (with `J` indexing distinct cyclotomic cosets) is a cyclic
linear code. -/
theorem isCyclicCode_cyclicCodeOfZeroSet {E : Type*} [Field E] [Algebra (ZMod p) E]
    [Algebra.IsAlgebraic (ZMod p) E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (p ^ m - 1)) {J : Finset (ZMod (p ^ m - 1))}
    (hdisj : (J : Set (ZMod (p ^ m - 1))).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j) :
    IsCyclicCode (cyclicCodeOfZeroSet (p := p) β J) := by
  have hp_gt : 1 < p := Fact.out (p := Nat.Prime p) |>.one_lt
  have hm0 : m ≠ 0 := by omega
  have hP_pos : 1 < p ^ m := Nat.one_lt_pow hm0 hp_gt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  exact isCyclicCode_cyclicCodeOfGenPoly (zeroSetGenPoly_dvd_X_pow_sub_one hm hβ hdisj)

/-- Dimension of `cyclicCodeOfZeroSet β J`:
`(p ^ m - 1) - ∑ j ∈ J, #(cyclotomicCoset (p ^ m - 1) p j)`. -/
theorem finrank_cyclicCodeOfZeroSet {E : Type*} [Field E] [Algebra (ZMod p) E]
    [Algebra.IsAlgebraic (ZMod p) E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (p ^ m - 1)) {J : Finset (ZMod (p ^ m - 1))}
    (hdisj : (J : Set (ZMod (p ^ m - 1))).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j) :
    Module.finrank (ZMod p) (cyclicCodeOfZeroSet (p := p) β J) =
      (p ^ m - 1) - ∑ j ∈ J, #(cyclotomicCoset (p ^ m - 1) p j) := by
  have hp_gt : 1 < p := Fact.out (p := Nat.Prime p) |>.one_lt
  have hm0 : m ≠ 0 := by omega
  have hP_pos : 1 < p ^ m := Nat.one_lt_pow hm0 hp_gt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  rw [cyclicCodeOfZeroSet_def,
    finrank_cyclicCodeOfGenPoly (zeroSetGenPoly_dvd_X_pow_sub_one hm hβ hdisj),
    zeroSetGenPoly_def,
    Polynomial.natDegree_prod _ _ fun j _ ↦
      (minpoly.monic (isIntegral_pow_of_pow_eq_one (p := p) hβ j)).ne_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [ZMod.card] using ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset (ZMod p) hβ j

/-- Specialization of `finrank_cyclicCodeOfZeroSet` to a three-zero code `C_p(0, s, t)`. -/
theorem finrank_cyclicCodeOfZeroSet_three {E : Type*} [Field E] [Algebra (ZMod p) E]
    [Algebra.IsAlgebraic (ZMod p) E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (p ^ m - 1)) {s t : ZMod (p ^ m - 1)}
    (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hts : t ∉ cyclotomicCoset (p ^ m - 1) p s) :
    Module.finrank (ZMod p) (cyclicCodeOfZeroSet (p := p) β {0, s, t}) =
      (p ^ m - 1) - (1 + #(cyclotomicCoset (p ^ m - 1) p s) +
        #(cyclotomicCoset (p ^ m - 1) p t)) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_gt : 1 < p := hp_prime.one_lt
  have hm0 : m ≠ 0 := by omega
  have hP_pos : 1 < p ^ m := Nat.one_lt_pow hm0 hp_gt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime p (p ^ m - 1) :=
    hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have hp_dvd : p ∣ p ^ m := dvd_pow_self p hm0
      have hp_dvd1 : p ∣ 1 := (Nat.dvd_sub_iff_right (by omega) hp_dvd).mp hdvd
      exact hp_prime.not_dvd_one hp_dvd1
  have h0_coset : cyclotomicCoset (p ^ m - 1) p 0 = {0} := by
    simp
  have h0s : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p s := fun h ↦ by
    have h0' := ZMod.mem_cyclotomicCoset_comm hcop |>.mp h
    rw [h0_coset, Finset.mem_singleton] at h0'
    exact hs0 h0'
  have h0t : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p t := fun h ↦ by
    have h0' := ZMod.mem_cyclotomicCoset_comm hcop |>.mp h
    rw [h0_coset, Finset.mem_singleton] at h0'
    exact ht0 h0'
  have hs0' : s ∉ cyclotomicCoset (p ^ m - 1) p 0 := by
    rw [h0_coset, Finset.mem_singleton]; exact hs0
  have ht0' : t ∉ cyclotomicCoset (p ^ m - 1) p 0 := by
    rw [h0_coset, Finset.mem_singleton]; exact ht0
  have hst : s ∉ cyclotomicCoset (p ^ m - 1) p t := fun h ↦
    hts ((ZMod.mem_cyclotomicCoset_comm hcop).mp h)
  have hts_ne : t ≠ s := fun heq ↦ hts (heq ▸ ZMod.self_mem_cyclotomicCoset (p ^ m - 1) p s)
  have hdisj : (({0, s, t} : Finset (ZMod (p ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact h0s
    · exact h0t
    · exact hs0'
    · exact absurd rfl hab
    · exact hst
    · exact ht0'
    · exact hts
    · exact absurd rfl hab
  rw [finrank_cyclicCodeOfZeroSet hm hβ hdisj]
  have hs_nmem : s ∉ ({t} : Finset _) := Finset.notMem_singleton.mpr hts_ne.symm
  have h0_nmem : (0 : ZMod (p ^ m - 1)) ∉ ({s, t} : Finset _) := by
    simp [hs0.symm, ht0.symm]
  rw [Finset.sum_insert h0_nmem, Finset.sum_insert hs_nmem, Finset.sum_singleton, h0_coset,
    Finset.card_singleton, add_assoc]

/-- Membership characterization for `cyclicCodeOfZeroSet`: a word `v` belongs to
`cyclicCodeOfZeroSet β J` if and only if `aeval (β ^ j.val) (codewordToPoly v) = 0` for all
`j ∈ J`. -/
theorem mem_cyclicCodeOfZeroSet_iff {E : Type*} [Field E] [Algebra (ZMod p) E]
    [Algebra.IsAlgebraic (ZMod p) E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (p ^ m - 1)) {J : Finset (ZMod (p ^ m - 1))}
    (hdisj : (J : Set (ZMod (p ^ m - 1))).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j)
    {v : Fin (p ^ m - 1) → ZMod p} :
    v ∈ cyclicCodeOfZeroSet (p := p) β J ↔
      ∀ j ∈ J, aeval (β ^ j.val) (codewordToPoly v) = 0 := by
  have hp_gt : 1 < p := Fact.out (p := Nat.Prime p) |>.one_lt
  have hm0 : m ≠ 0 := by omega
  have hP_pos : 1 < p ^ m := Nat.one_lt_pow hm0 hp_gt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  rw [cyclicCodeOfZeroSet_def, mem_cyclicCodeOfGenPoly, zeroSetGenPoly_def]
  constructor
  · intro h j hj
    have hdvd : minpoly (ZMod p) (β ^ j.val) ∣ codewordToPoly v :=
      dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ minpoly (ZMod p) (β ^ x.val)) hj) h
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  · intro h
    exact Finset.prod_dvd_of_coprime
      (fun i hi j hj hij ↦ isCoprime_minpoly_of_not_mem_coset hβ (hdisj hi hj hij))
      (fun j hj ↦ minpoly.dvd _ _ (h j hj))

private lemma aeval_codewordToPoly_pow_val_eq_sum {E : Type*} [Field E] [Algebra (ZMod p) E]
    {n : ℕ} (v : Fin n → ZMod p) (β : E) (j : ZMod n) :
    aeval (β ^ j.val) (codewordToPoly v) =
      ∑ i : Fin n, algebraMap (ZMod p) E (v i) * (β ^ (i : ℕ)) ^ j.val := by
  rw [aeval_codewordToPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_comm j.val (i : ℕ), pow_mul]

private lemma pow_val_injective_fin {E : Type*} [Field E] {n : ℕ} {β : E}
    (hβ : IsPrimitiveRoot β n) : Function.Injective (fun i : Fin n ↦ β ^ (i : ℕ)) :=
  fun i j hij ↦ Fin.ext (hβ.pow_inj i.2 j.2 hij)

/-- Every element of a finite extension `E` (`Fintype.card E = p ^ m`) is either `0` or `β ^ i`
for a primitive `(p ^ m - 1)`-th root of unity `β`. -/
theorem eq_zero_or_exists_pow_of_isPrimitiveRoot {E : Type*} [Field E] [Fintype E] {m : ℕ}
    (hcard : Fintype.card E = p ^ m) {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1)) (x : E) :
    x = 0 ∨ ∃ i : Fin (p ^ m - 1), β ^ (i : ℕ) = x := by
  classical
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have hp_gt : 1 < p := Fact.out (p := Nat.Prime p) |>.one_lt
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · have hc1 : Fintype.card E = 1 := by simpa using hcard
      have hsub : Subsingleton E := Fintype.card_le_one_iff_subsingleton.mp hc1.le
      exact absurd (@Subsingleton.elim E hsub x 0) hx
    have hP_pos : 1 < p ^ m := Nat.one_lt_pow hm.ne' hp_gt
    have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
    let S : Finset E := Finset.univ.image (fun i : Fin (p ^ m - 1) ↦ β ^ (i : ℕ))
    have hS_card : S.card = p ^ m - 1 := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ (pow_val_injective_fin hβ), Finset.card_fin]
    have hβ_ne0 : β ≠ 0 := hβ.ne_zero hne0.ne
    have hS_sub : S ⊆ Finset.univ.erase (0 : E) := by
      intro y hy
      dsimp only [S] at hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨pow_ne_zero _ hβ_ne0, Finset.mem_univ _⟩
    have hcard_erase : (Finset.univ.erase (0 : E)).card = p ^ m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have hS_eq : S = Finset.univ.erase (0 : E) :=
      Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, hcard_erase])
    have hx_mem : x ∈ S := hS_eq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
    dsimp only [S] at hx_mem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx_mem
    exact ⟨i, hi⟩

/-- Weight-`2` codeword characterization for `C_p(J)` (`0 ∈ J`): a codeword of Hamming weight `2`
exists iff there exist `c₁, c₂ ∈ (ZMod p)` nonzero and distinct `x₁, x₂ ∈ E` nonzero satisfying
`∑ cₖ xₖ ^ j.val = 0` for all `j ∈ J`. -/
theorem exists_weight_two_cyclicCodeOfZeroSet_iff {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod p) E] [Algebra.IsAlgebraic (ZMod p) E] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card E = p ^ m) {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1))
    {J : Finset (ZMod (p ^ m - 1))}
    (hdisj : (J : Set (ZMod (p ^ m - 1))).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j) :
    (∃ v ∈ cyclicCodeOfZeroSet (p := p) β J, hammingNorm v = 2) ↔
      ∃ (c₁ c₂ : ZMod p) (x₁ x₂ : E),
        c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₁ ≠ x₂ ∧
          ∀ j ∈ J, algebraMap (ZMod p) E c₁ * x₁ ^ j.val +
            algebraMap (ZMod p) E c₂ * x₂ ^ j.val = 0 := by
  have hp_gt : 1 < p := Fact.out (p := Nat.Prime p) |>.one_lt
  have hm0 : m ≠ 0 := by omega
  have hP_pos : 1 < p ^ m := Nat.one_lt_pow hm0 hp_gt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hβ_ne0 : β ≠ 0 := hβ.ne_zero hne0.ne
  constructor
  · rintro ⟨v, hv, hwt⟩
    have hsupp_card : (Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0).card = 2 := by
      simpa [hammingNorm] using hwt
    obtain ⟨i₁, i₂, hi₁₂, hset⟩ := Finset.card_eq_two.mp hsupp_card
    have hi₁_mem : i₁ ∈ Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0 := by
      rw [hset]; exact Finset.mem_insert_self i₁ {i₂}
    have hi₂_mem : i₂ ∈ Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0 := by
      rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
    have hv₁ : v i₁ ≠ 0 := (Finset.mem_filter.mp hi₁_mem).2
    have hv₂ : v i₂ ≠ 0 := (Finset.mem_filter.mp hi₂_mem).2
    refine ⟨v i₁, v i₂, β ^ (i₁ : ℕ), β ^ (i₂ : ℕ), hv₁, hv₂,
      pow_ne_zero _ hβ_ne0, pow_ne_zero _ hβ_ne0,
      fun heq ↦ hi₁₂ (pow_val_injective_fin hβ heq), fun j hj ↦ ?_⟩
    have hzero := (mem_cyclicCodeOfZeroSet_iff hm hβ hdisj).mp hv j hj
    rw [aeval_codewordToPoly_pow_val_eq_sum] at hzero
    have hsub : ∑ i : Fin (p ^ m - 1), algebraMap (ZMod p) E (v i) * (β ^ (i : ℕ)) ^ j.val =
        ∑ i ∈ ({i₁, i₂} : Finset _), algebraMap (ZMod p) E (v i) * (β ^ (i : ℕ)) ^ j.val := by
      rw [← hset]
      refine (Finset.sum_filter_of_ne ?_).symm
      intro i _ hne
      by_contra h0
      exact hne (by rw [h0, map_zero, zero_mul])
    rw [hsub, Finset.sum_pair hi₁₂] at hzero
    exact hzero
  · rintro ⟨c₁, c₂, x₁, x₂, hc₁, hc₂, hx₁, hx₂, hx₁₂, heq⟩
    obtain ⟨i₁, rfl⟩ := (eq_zero_or_exists_pow_of_isPrimitiveRoot hcard hβ x₁).resolve_left hx₁
    obtain ⟨i₂, rfl⟩ := (eq_zero_or_exists_pow_of_isPrimitiveRoot hcard hβ x₂).resolve_left hx₂
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hx₁₂ (congrArg (fun i : Fin (p ^ m - 1) ↦ β ^ (i : ℕ)) h)
    classical
    let v : Fin (p ^ m - 1) → ZMod p := fun i ↦ if i = i₁ then c₁ else if i = i₂ then c₂ else 0
    have hfilt : (Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0) = {i₁, i₂} := by
      ext i
      simp only [v, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases h1 : i = i₁
      · simp [h1, hc₁]
      · by_cases h2 : i = i₂
        · subst h2; simp [hi₁₂.symm, hc₂]
        · simp [h1, h2]
    refine ⟨v, (mem_cyclicCodeOfZeroSet_iff hm hβ hdisj).mpr fun j hj ↦ ?_, ?_⟩
    · rw [aeval_codewordToPoly_pow_val_eq_sum]
      have hsub : ∑ i : Fin (p ^ m - 1), algebraMap (ZMod p) E (v i) * (β ^ (i : ℕ)) ^ j.val =
          ∑ i ∈ ({i₁, i₂} : Finset _), algebraMap (ZMod p) E (v i) * (β ^ (i : ℕ)) ^ j.val := by
        rw [← hfilt]
        refine (Finset.sum_filter_of_ne ?_).symm
        intro i _ hne
        by_contra h0
        exact hne (by rw [h0, map_zero, zero_mul])
      rw [hsub, Finset.sum_pair hi₁₂]
      simpa [v, hi₁₂.symm] using heq j hj
    · change (Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0).card = 2
      rw [hfilt, Finset.card_pair hi₁₂]

/-- Weight-`3` codeword characterization for `C_p(J)`. -/
theorem exists_weight_three_cyclicCodeOfZeroSet_iff {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod p) E] [Algebra.IsAlgebraic (ZMod p) E] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card E = p ^ m) {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1))
    {J : Finset (ZMod (p ^ m - 1))}
    (hdisj : (J : Set (ZMod (p ^ m - 1))).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j) :
    (∃ v ∈ cyclicCodeOfZeroSet (p := p) β J, hammingNorm v = 3) ↔
      ∃ (c₁ c₂ c₃ : ZMod p) (x₁ x₂ x₃ : E),
        c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₃ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
          x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
          ∀ j ∈ J, algebraMap (ZMod p) E c₁ * x₁ ^ j.val +
            algebraMap (ZMod p) E c₂ * x₂ ^ j.val +
            algebraMap (ZMod p) E c₃ * x₃ ^ j.val = 0 := by
  have hp_gt : 1 < p := Fact.out (p := Nat.Prime p) |>.one_lt
  have hm0 : m ≠ 0 := by omega
  have hP_pos : 1 < p ^ m := Nat.one_lt_pow hm0 hp_gt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hβ_ne0 : β ≠ 0 := hβ.ne_zero hne0.ne
  constructor
  · rintro ⟨v, hv, hwt⟩
    have hsupp_card : (Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0).card = 3 := by
      simpa [hammingNorm] using hwt
    obtain ⟨i₁, i₂, i₃, hi₁₂, hi₁₃, hi₂₃, hset⟩ := Finset.card_eq_three.mp hsupp_card
    have hi₁_mem : i₁ ∈ Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0 := by
      rw [hset]; exact Finset.mem_insert_self i₁ {i₂, i₃}
    have hi₂_mem : i₂ ∈ Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0 := by
      rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self i₂ {i₃})
    have hi₃_mem : i₃ ∈ Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0 := by
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self i₃))
    have hv₁ : v i₁ ≠ 0 := (Finset.mem_filter.mp hi₁_mem).2
    have hv₂ : v i₂ ≠ 0 := (Finset.mem_filter.mp hi₂_mem).2
    have hv₃ : v i₃ ≠ 0 := (Finset.mem_filter.mp hi₃_mem).2
    refine ⟨v i₁, v i₂, v i₃, β ^ (i₁ : ℕ), β ^ (i₂ : ℕ), β ^ (i₃ : ℕ),
      hv₁, hv₂, hv₃, pow_ne_zero _ hβ_ne0, pow_ne_zero _ hβ_ne0, pow_ne_zero _ hβ_ne0,
      fun h ↦ hi₁₂ (pow_val_injective_fin hβ h),
      fun h ↦ hi₁₃ (pow_val_injective_fin hβ h),
      fun h ↦ hi₂₃ (pow_val_injective_fin hβ h), fun j hj ↦ ?_⟩
    have hzero := (mem_cyclicCodeOfZeroSet_iff hm hβ hdisj).mp hv j hj
    rw [aeval_codewordToPoly_pow_val_eq_sum] at hzero
    have hsub : ∑ i : Fin (p ^ m - 1), algebraMap (ZMod p) E (v i) * (β ^ (i : ℕ)) ^ j.val =
        ∑ i ∈ ({i₁, i₂, i₃} : Finset _), algebraMap (ZMod p) E (v i) * (β ^ (i : ℕ)) ^ j.val := by
      rw [← hset]
      refine (Finset.sum_filter_of_ne ?_).symm
      intro i _ hne
      by_contra h0
      exact hne (by rw [h0, map_zero, zero_mul])
    have hi₁_nmem : i₁ ∉ ({i₂, i₃} : Finset _) := by simp [hi₁₂, hi₁₃]
    rw [hsub, Finset.sum_insert hi₁_nmem, Finset.sum_pair hi₂₃, ← add_assoc] at hzero
    exact hzero
  · rintro ⟨c₁, c₂, c₃, x₁, x₂, x₃, hc₁, hc₂, hc₃, hx₁, hx₂, hx₃, hx₁₂, hx₁₃, hx₂₃, heq⟩
    obtain ⟨i₁, rfl⟩ := (eq_zero_or_exists_pow_of_isPrimitiveRoot hcard hβ x₁).resolve_left hx₁
    obtain ⟨i₂, rfl⟩ := (eq_zero_or_exists_pow_of_isPrimitiveRoot hcard hβ x₂).resolve_left hx₂
    obtain ⟨i₃, rfl⟩ := (eq_zero_or_exists_pow_of_isPrimitiveRoot hcard hβ x₃).resolve_left hx₃
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hx₁₂ (congrArg (fun i : Fin (p ^ m - 1) ↦ β ^ (i : ℕ)) h)
    have hi₁₃ : i₁ ≠ i₃ := fun h ↦ hx₁₃ (congrArg (fun i : Fin (p ^ m - 1) ↦ β ^ (i : ℕ)) h)
    have hi₂₃ : i₂ ≠ i₃ := fun h ↦ hx₂₃ (congrArg (fun i : Fin (p ^ m - 1) ↦ β ^ (i : ℕ)) h)
    classical
    let v : Fin (p ^ m - 1) → ZMod p :=
      fun i ↦ if i = i₁ then c₁ else if i = i₂ then c₂ else if i = i₃ then c₃ else 0
    have hfilt : (Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0) = {i₁, i₂, i₃} := by
      ext i
      simp only [v, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases h1 : i = i₁
      · simp [h1, hc₁]
      · by_cases h2 : i = i₂
        · subst h2; simp [hi₁₂.symm, hc₂]
        · by_cases h3 : i = i₃
          · subst h3; simp [hi₁₃.symm, hi₂₃.symm, hc₃]
          · simp [h1, h2, h3]
    have hi₁_nmem : i₁ ∉ ({i₂, i₃} : Finset _) := by simp [hi₁₂, hi₁₃]
    refine ⟨v, (mem_cyclicCodeOfZeroSet_iff hm hβ hdisj).mpr fun j hj ↦ ?_, ?_⟩
    · rw [aeval_codewordToPoly_pow_val_eq_sum]
      have hsub : ∑ i : Fin (p ^ m - 1), algebraMap (ZMod p) E (v i) * (β ^ (i : ℕ)) ^ j.val =
          ∑ i ∈ ({i₁, i₂, i₃} : Finset _), algebraMap (ZMod p) E (v i) * (β ^ (i : ℕ)) ^ j.val := by
        rw [← hfilt]
        refine (Finset.sum_filter_of_ne ?_).symm
        intro i _ hne
        by_contra h0
        exact hne (by rw [h0, map_zero, zero_mul])
      rw [hsub, Finset.sum_insert hi₁_nmem, Finset.sum_pair hi₂₃, ← add_assoc]
      simpa [v, hi₁₂.symm, hi₁₃.symm, hi₂₃.symm] using heq j hj
    · change (Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0).card = 3
      rw [hfilt, Finset.card_insert_of_notMem hi₁_nmem, Finset.card_pair hi₂₃]

end CyclicZeroSet

/-! ### Quadratic and Quartic Characters over Finite Fields -/

section Characters

/-- The quartic character `η(x) = x ^ ((|E| - 1) / 4)` on a finite field `E`. -/
@[expose] def quarticChar (E : Type*) [Field E] [Fintype E] (x : E) : E :=
  x ^ ((Fintype.card E - 1) / 4)

/-- Unfolding identity for `quarticChar`. -/
theorem quarticChar_def (E : Type*) [Field E] [Fintype E] (x : E) :
    quarticChar E x = x ^ ((Fintype.card E - 1) / 4) := rfl

/-- Evaluation of `quarticChar` at a product. -/
theorem quarticChar_mul {E : Type*} [Field E] [Fintype E] (x y : E) :
    quarticChar E (x * y) = quarticChar E x * quarticChar E y := by
  simp only [quarticChar_def, mul_pow]

/-- If `4 ∣ Fintype.card E - 1`, then `(quarticChar E x) ^ 2 = (quadraticChar E x : E)`. -/
theorem quarticChar_sq {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (hring : ringChar E ≠ 2) (hdvd4 : 4 ∣ Fintype.card E - 1) (x : E) :
    (quarticChar E x) ^ 2 = (quadraticChar E x : E) := by
  rw [quarticChar_def, ← pow_mul, quadraticChar_eq_pow_of_char_ne_two' hring x]
  have hcard_pos : 0 < Fintype.card E := Fintype.card_pos
  have hdiv_eq : (Fintype.card E - 1) / 4 * 2 = Fintype.card E / 2 := by
    rcases hdvd4 with ⟨q, hq⟩
    omega
  rw [hdiv_eq]

/-- In a finite field `E` of odd prime power order `p ^ m`,
for any `x : E`, `x ^ ((p ^ m + 1) / 2) = (quadraticChar E x : E) * x`. -/
theorem pow_add_one_div_two_eq_quadraticChar_mul {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (hring : ringChar E ≠ 2) {p m : ℕ} (hcard : Fintype.card E = p ^ m) (x : E) :
    x ^ ((p ^ m + 1) / 2) = (quadraticChar E x : E) * x := by
  have hcard_odd : Odd (Fintype.card E) := by
    obtain ⟨q, hc_char, k, hq_prime, hc⟩ := FiniteField.card' (K := E)
    have hq2 : q ≠ 2 := by
      intro hq_eq
      subst hq_eq
      have h2_zero : ((2 : ℕ) : E) = 0 := CharP.cast_eq_zero E 2
      have hrc : ringChar E = 2 := by
        have hspec := (ringChar.spec E 2).mp (by simpa using h2_zero)
        exact (Nat.dvd_prime Nat.prime_two).mp hspec |>.resolve_left
          (CharP.ringChar_ne_one (R := E))
      exact hring hrc
    have hq_odd : Odd q := Nat.odd_iff.mpr (hq_prime.eq_two_or_odd.resolve_left hq2)
    rw [hc]
    exact hq_odd.pow
  have heq : (p ^ m + 1) / 2 = Fintype.card E / 2 + 1 := by
    rw [hcard] at hcard_odd ⊢
    rcases hcard_odd with ⟨r, hr⟩
    omega
  rw [heq, pow_succ', mul_comm, ← quadraticChar_eq_pow_of_char_ne_two' hring x]

end Characters

end Papers.arxiv_2509_09951

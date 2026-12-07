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

public import PaperLib.Data.Nat.PowGcd
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Preliminaries for Optimal $p$-ary Cyclic Codes

Formalizes Section 2 (`Lemmas 2.1–2.6`) of `arXiv:2509.09951v1` (*Several new classes of optimal
$p$-ary cyclic codes* by Mengen Fang, Lanqiang Li, Fuyin Tian, and Li Liu):

* `lemma_2_1_gcd_pow_sub_one`, `lemma_2_1_gcd_pow_sub_one_pow_add_one_of_odd`,
  `lemma_2_1_gcd_pow_sub_one_pow_add_one_of_even`:
  $\gcd(p^h - 1, p^r - 1) = p^{\gcd(h, r)} - 1$ and $\gcd(p^h - 1, p^l + 1)$.
* `lemma_2_2_card_cyclotomicCoset_of_lt`, `lemma_2_2_card_cyclotomicCoset_of_not_dvd`:
  sufficient conditions for $|C_t| = m$.
* `lemma_2_3_natDegree_factor_eq`, `lemma_2_3_card_normalizedFactors_map`,
  `lemma_2_4_irreducible_map_iff`, `aeval_ne_zero_of_not_natDegree_dvd`: Lidl–Niederreiter
  splitting theorem and irreducibility preservation over finite extensions.
* `lemma_2_5_root_quadratic_pow_sq`, `lemma_2_5_root_quadratic_pow_sq_over`: quadratic roots over
  $\mathbb{F}_p$ and $\mathbb{F}_q$ satisfy $y^{p^2} = y$ and $y^{q^2} = y$, respectively.
* `lemma_2_6_pow_sub_one_div_two_eq_one`, `lemma_2_6_pow_sub_one_div_four_eq_one`: subfield power
  criteria for $\alpha^{(q^m - 1)/2} = 1$ and $\alpha^{(q^m - 1)/4} = 1$.

## Main declarations

* `Papers.«arxiv-2509.09951».lemma_2_1_gcd_pow_sub_one`
* `Papers.«arxiv-2509.09951».lemma_2_1_gcd_pow_sub_one_pow_add_one_of_odd`
* `Papers.«arxiv-2509.09951».lemma_2_1_gcd_pow_sub_one_pow_add_one_of_even`
* `Papers.«arxiv-2509.09951».lemma_2_2_card_cyclotomicCoset_of_lt`
* `Papers.«arxiv-2509.09951».lemma_2_2_card_cyclotomicCoset_of_not_dvd`
* `Papers.«arxiv-2509.09951».lemma_2_3_natDegree_factor_eq`
* `Papers.«arxiv-2509.09951».lemma_2_3_card_normalizedFactors_map`
* `Papers.«arxiv-2509.09951».lemma_2_4_irreducible_map_iff`
* `Papers.«arxiv-2509.09951».aeval_ne_zero_of_not_natDegree_dvd`
* `Papers.«arxiv-2509.09951».lemma_2_5_root_quadratic_pow_sq`
* `Papers.«arxiv-2509.09951».lemma_2_5_root_quadratic_pow_sq_over`
* `Papers.«arxiv-2509.09951».lemma_2_6_pow_sub_one_div_two_eq_one`
* `Papers.«arxiv-2509.09951».lemma_2_6_pow_sub_one_div_four_eq_one`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Section 2,
  Lemmas 2.1–2.6.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial TauCeti ZMod
open UniqueFactorizationMonoid (normalizedFactors)

/-! ### Lemma 2.1: Power GCD Identities -/

section Lemma21

/-- Lemma 2.1 (part 1): `Nat.gcd (p ^ h - 1) (p ^ r - 1) = p ^ Nat.gcd h r - 1`. -/
theorem lemma_2_1_gcd_pow_sub_one (p h r : ℕ) :
    Nat.gcd (p ^ h - 1) (p ^ r - 1) = p ^ Nat.gcd h r - 1 :=
  Nat.pow_sub_one_gcd_pow_sub_one p h r

/-- Lemma 2.1 (part 2, odd quotient case): when `p` is positive and `h / gcd h l` is odd,
`Nat.gcd (p ^ h - 1) (p ^ l + 1) = if Even p then 1 else 2`. -/
theorem lemma_2_1_gcd_pow_sub_one_pow_add_one_of_odd {p h l : ℕ} (hp : 0 < p)
    (hodd : Odd (h / Nat.gcd h l)) :
    Nat.gcd (p ^ h - 1) (p ^ l + 1) = if Even p then 1 else 2 :=
  Nat.gcd_pow_sub_one_pow_add_one_of_odd_div hp hodd

/-- Lemma 2.1 (part 2, even quotient case): when `h / gcd h l` is even,
`Nat.gcd (p ^ h - 1) (p ^ l + 1) = p ^ Nat.gcd h l + 1`. -/
theorem lemma_2_1_gcd_pow_sub_one_pow_add_one_of_even (p : ℕ) {h l : ℕ}
    (heven : Even (h / Nat.gcd h l)) :
    Nat.gcd (p ^ h - 1) (p ^ l + 1) = p ^ Nat.gcd h l + 1 :=
  Nat.gcd_pow_sub_one_pow_add_one_of_even_div p heven

end Lemma21

/-! ### Lemma 2.2: Cardinality of Cyclotomic Cosets -/

section Lemma22

private lemma coprime_prime_pow_sub_one {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    Nat.Coprime p (p ^ m - 1) :=
  hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    have hp_dvd : p ∣ p ^ m := dvd_pow_self p (by omega)
    have hp_dvd1 : p ∣ 1 := (Nat.dvd_sub_iff_right (Nat.one_le_pow m p hp.pos) hp_dvd).mp hdvd
    exact hp.not_dvd_one hp_dvd1

private lemma natCast_zmod_eq_natCast_iff_dvd_sub {n a b : ℕ} (h : b ≤ a) :
    ((a : ℕ) : ZMod n) = ((b : ℕ) : ZMod n) ↔ n ∣ a - b := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd]
  constructor
  · intro hdvd
    rcases hdvd with ⟨k, hk⟩
    have hzk : (n : ℤ) * (-k) = ((a - b : ℕ) : ℤ) := by
      have : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
      linarith
    exact Int.ofNat_dvd.mp ⟨-k, hzk.symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨-(k : ℤ), ?_⟩
    have : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
    linarith [show ((a - b : ℕ) : ℤ) = (n : ℤ) * (k : ℤ) by exact_mod_cast hk]

private lemma zmod_natCast_pow_eq_one_of_pos {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    orderOf (p : ZMod (p ^ m - 1)) = m := by
  have hP1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [← Nat.cast_pow]
    have heq : p ^ m = (p ^ m - 1) + 1 := by omega
    rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  · intro q hq hdvd hpow
    have hq_pos : 0 < q := hq.pos
    have hmq_lt : m / q < m := Nat.div_lt_self (by omega) hq.one_lt
    have hmq_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq_pos
    have hP_lt : p ^ (m / q) < p ^ m := Nat.pow_lt_pow_right hp hmq_lt
    have hP_ge1 : 1 ≤ p ^ (m / q) := Nat.one_le_pow _ p (by omega)
    have hcast : ((p ^ (m / q) : ℕ) : ZMod (p ^ m - 1)) = ((1 : ℕ) : ZMod (p ^ m - 1)) := by
      simpa [Nat.cast_pow] using hpow
    have hdvd_sub : (p ^ m - 1) ∣ p ^ (m / q) - 1 :=
      (natCast_zmod_eq_natCast_iff_dvd_sub hP_ge1).mp hcast
    have hpos_sub : 0 < p ^ (m / q) - 1 := by
      have : 1 < p ^ (m / q) := Nat.one_lt_pow hmq_pos.ne' hp
      omega
    have hle := Nat.le_of_dvd hpos_sub hdvd_sub
    omega

private lemma pow_card_coset_eq_self {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (t : ZMod (p ^ m - 1)) :
    t * (p : ZMod (p ^ m - 1)) ^ #(cyclotomicCoset (p ^ m - 1) p t) = t := by
  have hP1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hcop := coprime_prime_pow_sub_one hp hm
  set d := #(cyclotomicCoset (p ^ m - 1) p t) with hd_def
  set f : Fin d → ZMod (p ^ m - 1) := fun i ↦ t * (p : ZMod (p ^ m - 1)) ^ (i : ℕ)
  by_cases hinj : Function.Injective f
  · have himg_eq : Finset.univ.image f = cyclotomicCoset (p ^ m - 1) p t := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact ZMod.mem_cyclotomicCoset.mpr ⟨i, rfl⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hmem_new : t * (p : ZMod (p ^ m - 1)) ^ d ∈ cyclotomicCoset (p ^ m - 1) p t :=
      ZMod.mem_cyclotomicCoset.mpr ⟨d, rfl⟩
    rw [← himg_eq, Finset.mem_image] at hmem_new
    obtain ⟨j, _, hj⟩ := hmem_new
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
    · simpa [f, hj0] using hj.symm
    · have hsub : 0 < d - (j : ℕ) := by omega
      have hu : IsUnit (p : ZMod (p ^ m - 1)) := (ZMod.isUnit_iff_coprime p _).mpr hcop
      have hmul_cancel : t * (p : ZMod (p ^ m - 1)) ^ (d - (j : ℕ)) = t := by
        have hpow_add : (p : ZMod (p ^ m - 1)) ^ d =
            (p : ZMod (p ^ m - 1)) ^ (j : ℕ) * (p : ZMod (p ^ m - 1)) ^ (d - (j : ℕ)) := by
          rw [← pow_add, Nat.add_sub_cancel' j.isLt.le]
        have heq1 : (t * (p : ZMod (p ^ m - 1)) ^ (d - (j : ℕ))) *
            (p : ZMod (p ^ m - 1)) ^ (j : ℕ) =
            t * (p : ZMod (p ^ m - 1)) ^ (j : ℕ) := by
          calc
            (t * (p : ZMod (p ^ m - 1)) ^ (d - (j : ℕ))) * (p : ZMod (p ^ m - 1)) ^ (j : ℕ)
                = t * ((p : ZMod (p ^ m - 1)) ^ (j : ℕ) *
                    (p : ZMod (p ^ m - 1)) ^ (d - (j : ℕ))) := by ring
            _ = t * (p : ZMod (p ^ m - 1)) ^ d := by rw [← hpow_add]
            _ = f j := hj.symm
        exact (hu.pow _).mul_right_cancel heq1
      have hcard_le : #(cyclotomicCoset (p ^ m - 1) p t) ≤ d - (j : ℕ) := by
        have hsub_coset : cyclotomicCoset (p ^ m - 1) p t ⊆
            (Finset.range (d - (j : ℕ))).image (fun k ↦ t * (p : ZMod (p ^ m - 1)) ^ k) := by
          intro x hx
          obtain ⟨k, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hx
          refine Finset.mem_image.mpr ⟨k % (d - (j : ℕ)), Finset.mem_range.mpr
            (Nat.mod_lt _ hsub), ?_⟩
          have hpow_cyc : ∀ q : ℕ,
              t * (p : ZMod (p ^ m - 1)) ^ (q * (d - (j : ℕ)) + k % (d - (j : ℕ))) =
                t * (p : ZMod (p ^ m - 1)) ^ (k % (d - (j : ℕ))) := by
            intro q
            induction q with
            | zero => simp
            | succ q ih =>
              calc
                t * (p : ZMod (p ^ m - 1)) ^ ((q + 1) * (d - (j : ℕ)) + k % (d - (j : ℕ)))
                    = (t * (p : ZMod (p ^ m - 1)) ^ (d - (j : ℕ))) *
                        (p : ZMod (p ^ m - 1)) ^ (q * (d - (j : ℕ)) + k % (d - (j : ℕ))) := by
                        rw [show (q + 1) * (d - (j : ℕ)) + k % (d - (j : ℕ)) =
                            (d - (j : ℕ)) + (q * (d - (j : ℕ)) + k % (d - (j : ℕ))) by ring,
                          pow_add, mul_assoc]
                _ = t * (p : ZMod (p ^ m - 1)) ^ (q * (d - (j : ℕ)) + k % (d - (j : ℕ))) := by
                    rw [hmul_cancel]
                _ = t * (p : ZMod (p ^ m - 1)) ^ (k % (d - (j : ℕ))) := ih
          have hdiv := hpow_cyc (k / (d - (j : ℕ)))
          rw [Nat.div_add_mod' k (d - (j : ℕ))] at hdiv
          exact hdiv.symm
        calc
          #(cyclotomicCoset (p ^ m - 1) p t)
              ≤ #((Finset.range (d - (j : ℕ))).image
                  (fun k ↦ t * (p : ZMod (p ^ m - 1)) ^ k)) := Finset.card_le_card hsub_coset
          _ ≤ #(Finset.range (d - (j : ℕ))) := Finset.card_image_le
          _ = d - (j : ℕ) := Finset.card_range _
      omega
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    have hlt_or : (i : ℕ) < (j : ℕ) ∨ (j : ℕ) < (i : ℕ) :=
      Nat.lt_or_gt.mp (Fin.val_ne_iff.mpr hne)
    have hpair : ∀ (a b : Fin d), (a : ℕ) < (b : ℕ) → f a = f b → False := by
      intro a b hlt hab
      have hu : IsUnit (p : ZMod (p ^ m - 1)) := (ZMod.isUnit_iff_coprime p _).mpr hcop
      have hmul_cancel : t * (p : ZMod (p ^ m - 1)) ^ ((b : ℕ) - (a : ℕ)) = t := by
        have hpow_add : (p : ZMod (p ^ m - 1)) ^ (b : ℕ) =
            (p : ZMod (p ^ m - 1)) ^ (a : ℕ) *
              (p : ZMod (p ^ m - 1)) ^ ((b : ℕ) - (a : ℕ)) := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        have heq1 : (t * (p : ZMod (p ^ m - 1)) ^ ((b : ℕ) - (a : ℕ))) *
            (p : ZMod (p ^ m - 1)) ^ (a : ℕ) =
            t * (p : ZMod (p ^ m - 1)) ^ (a : ℕ) := by
          calc
            (t * (p : ZMod (p ^ m - 1)) ^ ((b : ℕ) - (a : ℕ))) * (p : ZMod (p ^ m - 1)) ^ (a : ℕ)
                = t * ((p : ZMod (p ^ m - 1)) ^ (a : ℕ) *
                    (p : ZMod (p ^ m - 1)) ^ ((b : ℕ) - (a : ℕ))) := by ring
            _ = t * (p : ZMod (p ^ m - 1)) ^ (b : ℕ) := by rw [← hpow_add]
            _ = t * (p : ZMod (p ^ m - 1)) ^ (a : ℕ) := hab.symm
        exact (hu.pow _).mul_right_cancel heq1
      have hsub : 0 < (b : ℕ) - (a : ℕ) := by omega
      have hcard_le : #(cyclotomicCoset (p ^ m - 1) p t) ≤ (b : ℕ) - (a : ℕ) := by
        have hsub_coset : cyclotomicCoset (p ^ m - 1) p t ⊆
            (Finset.range ((b : ℕ) - (a : ℕ))).image
              (fun k ↦ t * (p : ZMod (p ^ m - 1)) ^ k) := by
          intro x hx
          obtain ⟨k, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hx
          refine Finset.mem_image.mpr ⟨k % ((b : ℕ) - (a : ℕ)),
            Finset.mem_range.mpr (Nat.mod_lt _ hsub), ?_⟩
          have hpow_cyc : ∀ q : ℕ,
              t * (p : ZMod (p ^ m - 1)) ^
                  (q * ((b : ℕ) - (a : ℕ)) + k % ((b : ℕ) - (a : ℕ))) =
                t * (p : ZMod (p ^ m - 1)) ^ (k % ((b : ℕ) - (a : ℕ))) := by
            intro q
            induction q with
            | zero => simp
            | succ q ih =>
              calc
                t * (p : ZMod (p ^ m - 1)) ^
                    ((q + 1) * ((b : ℕ) - (a : ℕ)) + k % ((b : ℕ) - (a : ℕ)))
                    = (t * (p : ZMod (p ^ m - 1)) ^ ((b : ℕ) - (a : ℕ))) *
                        (p : ZMod (p ^ m - 1)) ^
                          (q * ((b : ℕ) - (a : ℕ)) + k % ((b : ℕ) - (a : ℕ))) := by
                        rw [show (q + 1) * ((b : ℕ) - (a : ℕ)) + k % ((b : ℕ) - (a : ℕ)) =
                            ((b : ℕ) - (a : ℕ)) +
                              (q * ((b : ℕ) - (a : ℕ)) + k % ((b : ℕ) - (a : ℕ))) by ring,
                          pow_add, mul_assoc]
                _ = t * (p : ZMod (p ^ m - 1)) ^
                      (q * ((b : ℕ) - (a : ℕ)) + k % ((b : ℕ) - (a : ℕ))) := by
                    rw [hmul_cancel]
                _ = t * (p : ZMod (p ^ m - 1)) ^ (k % ((b : ℕ) - (a : ℕ))) := ih
          have hdiv := hpow_cyc (k / ((b : ℕ) - (a : ℕ)))
          rw [Nat.div_add_mod' k ((b : ℕ) - (a : ℕ))] at hdiv
          exact hdiv.symm
        calc
          #(cyclotomicCoset (p ^ m - 1) p t)
              ≤ #((Finset.range ((b : ℕ) - (a : ℕ))).image
                  (fun k ↦ t * (p : ZMod (p ^ m - 1)) ^ k)) := Finset.card_le_card hsub_coset
          _ ≤ #(Finset.range ((b : ℕ) - (a : ℕ))) := Finset.card_image_le
          _ = (b : ℕ) - (a : ℕ) := Finset.card_range _
      omega
    rcases hlt_or with hlt | hlt
    · exact False.elim (hpair i j hlt hij)
    · exact False.elim (hpair j i hlt hij.symm)

private lemma card_cyclotomicCoset_eq_of_not_dvd {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (t : ℕ) (hstep : ∀ i : ℕ, 0 < i → i < m → ¬ (p ^ m - 1) ∣ t * (p ^ i - 1)) :
    #(cyclotomicCoset (p ^ m - 1) p (t : ZMod (p ^ m - 1))) = m := by
  have hP1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hcop := coprime_prime_pow_sub_one hp hm
  set d := #(cyclotomicCoset (p ^ m - 1) p (t : ZMod (p ^ m - 1))) with hd_def
  have hdvd_ord : d ∣ orderOf (p : ZMod (p ^ m - 1)) :=
    ZMod.card_cyclotomicCoset_dvd_orderOf hcop _
  rw [zmod_natCast_pow_eq_one_of_pos hp.one_lt hm] at hdvd_ord
  have hd_pos : 0 < d := by
    rw [hd_def, Finset.card_pos]
    exact ZMod.cyclotomicCoset_nonempty _ _ _
  by_contra hd_ne
  have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd_ord) hd_ne
  have hfix := pow_card_coset_eq_self hp hm (t : ZMod (p ^ m - 1))
  have hmul_sub1 : t ≤ t * p ^ d := Nat.le_mul_of_pos_right t (Nat.one_le_pow d p hp.pos)
  have hcast_eq : ((t * p ^ d : ℕ) : ZMod (p ^ m - 1)) = ((t : ℕ) : ZMod (p ^ m - 1)) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hfix
  have hdvd : (p ^ m - 1) ∣ t * (p ^ d - 1) := by
    have h1 := (natCast_zmod_eq_natCast_iff_dvd_sub (n := p ^ m - 1) hmul_sub1).mp hcast_eq
    nth_rw 2 [← Nat.mul_one t] at h1
    rwa [← Nat.mul_sub_left_distrib] at h1
  exact hstep d hd_pos hd_lt hdvd

/-- Lemma 2.2 (condition 1): if `1 ≤ t ≤ p ^ m - 2` and `0 < Nat.gcd t (p ^ m - 1) < p`, then
`#(cyclotomicCoset (p ^ m - 1) p (t : ZMod (p ^ m - 1))) = m`. -/
theorem lemma_2_2_card_cyclotomicCoset_of_lt {p m t : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (ht1 : 1 ≤ t) (_ht2 : t ≤ p ^ m - 2) (hgcd_lt : Nat.gcd t (p ^ m - 1) < p) :
    #(cyclotomicCoset (p ^ m - 1) p (t : ZMod (p ^ m - 1))) = m := by
  have hP1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hcop := coprime_prime_pow_sub_one hp hm
  set d := #(cyclotomicCoset (p ^ m - 1) p (t : ZMod (p ^ m - 1))) with hd_def
  have hdvd_ord : d ∣ orderOf (p : ZMod (p ^ m - 1)) :=
    ZMod.card_cyclotomicCoset_dvd_orderOf hcop _
  rw [zmod_natCast_pow_eq_one_of_pos hp.one_lt hm] at hdvd_ord
  have hd_pos : 0 < d := by
    rw [hd_def, Finset.card_pos]
    exact ZMod.cyclotomicCoset_nonempty _ _ _
  by_contra hd_ne
  have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd_ord) hd_ne
  have hfix := pow_card_coset_eq_self hp hm (t : ZMod (p ^ m - 1))
  have hmul_sub1 : t ≤ t * p ^ d := Nat.le_mul_of_pos_right t (Nat.one_le_pow d p hp.pos)
  have hcast_eq : ((t * p ^ d : ℕ) : ZMod (p ^ m - 1)) = ((t : ℕ) : ZMod (p ^ m - 1)) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hfix
  have hdvd : (p ^ m - 1) ∣ t * (p ^ d - 1) := by
    have h1 := (natCast_zmod_eq_natCast_iff_dvd_sub (n := p ^ m - 1) hmul_sub1).mp hcast_eq
    nth_rw 2 [← Nat.mul_one t] at h1
    rwa [← Nat.mul_sub_left_distrib] at h1
  set g := Nat.gcd t (p ^ m - 1) with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdiv_dvd : (p ^ m - 1) / g ∣ (t / g) * (p ^ d - 1) := by
    have hg1 : g ∣ t := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ p ^ m - 1 := Nat.gcd_dvd_right _ _
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : g * (t / g * (p ^ d - 1)) = g * ((p ^ m - 1) / g * k) := by
      calc
        g * (t / g * (p ^ d - 1)) = (g * (t / g)) * (p ^ d - 1) := by ring
        _ = t * (p ^ d - 1) := by rw [Nat.mul_div_cancel' hg1]
        _ = (p ^ m - 1) * k := hk
        _ = (g * ((p ^ m - 1) / g)) * k := by rw [Nat.mul_div_cancel' hg2]
        _ = g * ((p ^ m - 1) / g * k) := by ring
    exact Nat.mul_left_cancel hg_pos h1
  have hcop_div : Nat.Coprime ((p ^ m - 1) / g) (t / g) :=
    (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hdvd_pd : (p ^ m - 1) / g ∣ p ^ d - 1 := hcop_div.dvd_of_dvd_mul_left hdiv_dvd
  have hpd_pos : 0 < p ^ d - 1 := by
    have : 1 < p ^ d := Nat.one_lt_pow hd_pos.ne' hp.one_lt
    omega
  have hle_pd : (p ^ m - 1) / g ≤ p ^ d - 1 := Nat.le_of_dvd hpd_pos hdvd_pd
  have hm_ge2 : 2 ≤ m := by omega
  have hd_le_m1 : d ≤ m - 1 := by omega
  have hmul_lt : (p ^ d - 1) * g < p ^ m - 1 := by
    have h1 : p ^ d ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp.pos hd_le_m1
    have hg1 : g ≤ p - 1 := by omega
    calc
      (p ^ d - 1) * g ≤ (p ^ (m - 1) - 1) * (p - 1) := Nat.mul_le_mul (by omega) hg1
      _ < p ^ (m - 1) * p - 1 := by
        have hpm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ p hp.pos
        zify [hpm1, hp.pos, show 1 ≤ p ^ (m - 1) * p from Nat.mul_pos hpm1 hp.pos]
        nlinarith
      _ = p ^ m - 1 := by
        have hpm : m - 1 + 1 = m := by omega
        rw [← pow_succ, hpm]
  have hmul_ge : p ^ m - 1 ≤ (p ^ d - 1) * g := by
    calc
      p ^ m - 1 = g * ((p ^ m - 1) / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      _ ≤ g * (p ^ d - 1) := Nat.mul_le_mul_left g hle_pd
      _ = (p ^ d - 1) * g := mul_comm _ _
  omega

/-- Lemma 2.2 (condition 2): if `1 ≤ t ≤ p ^ m - 2` and for every `0 < i < m`,
`¬ (p ^ m - 1) ∣ Nat.gcd t (p ^ m - 1) * Nat.gcd (p ^ i - 1) (p ^ m - 1)`, then
`#(cyclotomicCoset (p ^ m - 1) p (t : ZMod (p ^ m - 1))) = m`. -/
theorem lemma_2_2_card_cyclotomicCoset_of_not_dvd {p m t : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (ht1 : 1 ≤ t) (_ht2 : t ≤ p ^ m - 2)
    (hnot : ∀ i : ℕ, 0 < i → i < m →
      ¬ (p ^ m - 1) ∣ Nat.gcd t (p ^ m - 1) * Nat.gcd (p ^ i - 1) (p ^ m - 1)) :
    #(cyclotomicCoset (p ^ m - 1) p (t : ZMod (p ^ m - 1))) = m := by
  refine card_cyclotomicCoset_eq_of_not_dvd hp hm t fun i hi him hdvd ↦ hnot i hi him ?_
  have hP1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  set n := p ^ m - 1
  set g₁ := Nat.gcd t n
  set g₂ := Nat.gcd (p ^ i - 1) n
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdvd1 : n / g₁ ∣ (t / g₁) * (p ^ i - 1) := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : g₁ * ((t / g₁) * (p ^ i - 1)) = g₁ * ((n / g₁) * k) := by
      calc
        g₁ * ((t / g₁) * (p ^ i - 1)) = (g₁ * (t / g₁)) * (p ^ i - 1) := by ring
        _ = t * (p ^ i - 1) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        _ = n * k := hk
        _ = (g₁ * (n / g₁)) * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        _ = g₁ * ((n / g₁) * k) := by ring
    exact Nat.mul_left_cancel hg₁_pos h1
  have hcop1 : Nat.Coprime (n / g₁) (t / g₁) := (Nat.coprime_div_gcd_div_gcd hg₁_pos).symm
  have hdvd2 : n / g₁ ∣ p ^ i - 1 := hcop1.dvd_of_dvd_mul_left hdvd1
  have hdvd3 : n / g₁ ∣ g₂ := Nat.dvd_gcd hdvd2 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  rcases hdvd3 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  calc
    g₁ * g₂ = g₁ * (n / g₁ * k) := by rw [hk]
    _ = (g₁ * (n / g₁)) * k := by ring
    _ = n * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

end Lemma22

/-! ### Lemmas 2.3 and 2.4: Factorization Over Finite Extensions -/

section Lemma2324

private lemma natDegree_factor_eq_of_monic {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [DecidableEq L] [Algebra K L] {f : K[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    {g : L[X]} (hg : g ∈ normalizedFactors (f.map (algebraMap K L))) :
    g.natDegree = f.natDegree / Nat.gcd f.natDegree (Module.finrank K L) := by
  set a := f.natDegree
  set b := Module.finrank K L
  set d := Nat.gcd a b
  have ha_pos : 0 < a := hf_irr.natDegree_pos
  have hb_pos : 0 < b := Module.finrank_pos
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha_pos
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hcop_ab : Nat.Coprime (a / d) (b / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hg_irr : Irreducible g :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
  have hg_dvd : g ∣ f.map (algebraMap K L) :=
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg
  have hL_card : Nat.card L = Nat.card K ^ b := Module.natCard_eq_pow_finrank
  have h1 : g.natDegree ∣ a / d := by
    rw [hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
    have hexp : Nat.card L ^ (a / d) = Nat.card K ^ (b * (a / d)) := by
      rw [hL_card, ← pow_mul]
    have ha_dvd_exp : a ∣ b * (a / d) := by
      rw [show b * (a / d) = (b / d) * a by
        calc
          b * (a / d) = (d * (b / d)) * (a / d) := by rw [Nat.mul_div_cancel' hdb]
          _ = (b / d) * (d * (a / d)) := by ring
          _ = (b / d) * a := by rw [Nat.mul_div_cancel' hda]]
      exact dvd_mul_left a (b / d)
    have hf_dvd : f ∣ X ^ Nat.card K ^ (b * (a / d)) - X :=
      hf_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp ha_dvd_exp
    have hf_map_dvd : f.map (algebraMap K L) ∣ X ^ Nat.card L ^ (a / d) - X := by
      rw [hexp]
      simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
        Polynomial.map_dvd (algebraMap K L) hf_dvd
    exact hg_dvd.trans hf_map_dvd
  have h2 : a / d ∣ g.natDegree := by
    let M := AdjoinRoot g
    have _ : Fact (Irreducible g) := ⟨hg_irr⟩
    have hM_fin_L : Module.finrank L M = g.natDegree := by
      rw [(AdjoinRoot.powerBasis hg_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    let α : M := AdjoinRoot.root g
    have hα_root_g : aeval α g = 0 := AdjoinRoot.eval₂_root g
    have hf_map_root : aeval α (f.map (algebraMap K L)) = 0 := by
      rcases hg_dvd with ⟨q, hq⟩
      rw [hq, map_mul, hα_root_g, zero_mul]
    have hf_root : Polynomial.eval₂ ((algebraMap L M).comp (algebraMap K L)) α f = 0 := by
      simpa [aeval_def, Polynomial.eval₂_map] using hf_map_root
    let instKM : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp (algebraMap K L))
    have htower : @IsScalarTower K L M _ _ instKM.toSMul :=
      @IsScalarTower.of_algebraMap_eq K L M _ _ _ _ _ instKM fun _ ↦ rfl
    have hM_fin_K : @Module.finrank K M _ _ instKM.toModule = b * g.natDegree := by
      rw [← @Module.finrank_mul_finrank K L M _ _ _ _ _ instKM.toModule _ _ _ _ _, hM_fin_L]
    have hf_root' : @aeval K M _ _ instKM α f = 0 := hf_root
    have hmin : @minpoly K M _ _ instKM α = f :=
      (@minpoly.eq_of_irreducible_of_monic K M _ _ instKM α _ f hf_irr hf_root' hf_mon).symm
    have hdvd_finrank : a ∣ @Module.finrank K M _ _ instKM.toModule := by
      rw [show a = f.natDegree from rfl, ← hmin]
      have hint : @IsIntegral K M _ _ instKM α := ⟨f, hf_mon, hf_root'⟩
      exact minpoly.degree_dvd (K := K) (L := M) hint
    rw [hM_fin_K] at hdvd_finrank
    have hdvd_mul : a / d ∣ (b / d) * g.natDegree := by
      rcases hdvd_finrank with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1' : d * ((a / d) * k) = d * ((b / d) * g.natDegree) := by
        calc
          d * ((a / d) * k) = (d * (a / d)) * k := by ring
          _ = a * k := by rw [Nat.mul_div_cancel' hda]
          _ = b * g.natDegree := hk.symm
          _ = (d * (b / d)) * g.natDegree := by rw [Nat.mul_div_cancel' hdb]
          _ = d * ((b / d) * g.natDegree) := by ring
      exact (Nat.mul_left_cancel hd_pos h1').symm
    exact hcop_ab.dvd_of_dvd_mul_left hdvd_mul
  exact Nat.dvd_antisymm h1 h2

/-- Lemma 2.3 (degree of every irreducible factor): for any finite extension `L / K` of finite
fields and any irreducible `f ∈ K[X]`, every normalized factor `g` of `f.map (algebraMap K L)`
has `g.natDegree = f.natDegree / Nat.gcd f.natDegree (Module.finrank K L)`. -/
theorem lemma_2_3_natDegree_factor_eq {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [DecidableEq L] [Algebra K L] {f : K[X]} (hf_irr : Irreducible f)
    {g : L[X]} (hg : g ∈ normalizedFactors (f.map (algebraMap K L))) :
    g.natDegree = f.natDegree / Nat.gcd f.natDegree (Module.finrank K L) := by
  have hlc0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_irr.ne_zero
  set f₀ := Polynomial.C f.leadingCoeff⁻¹ * f
  have hf₀_mon : f₀.Monic := by
    simpa [f₀, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv hf_irr.ne_zero
  have hassoc : Associated f f₀ := by
    refine ⟨Units.map (Polynomial.C : K →+* K[X]).toMonoidHom
      (Units.mk0 f.leadingCoeff⁻¹ (inv_ne_zero hlc0)), ?_⟩
    simp [f₀, mul_comm]
  have hf₀_irr : Irreducible f₀ := hassoc.irreducible_iff.mp hf_irr
  have hmap_assoc : Associated (f.map (algebraMap K L)) (f₀.map (algebraMap K L)) :=
    hassoc.map (Polynomial.mapRingHom (algebraMap K L))
  have hf_map0 : f.map (algebraMap K L) ≠ 0 := by
    simpa [Polynomial.map_eq_zero_iff (algebraMap K L).injective] using hf_irr.ne_zero
  have hf₀_map0 : f₀.map (algebraMap K L) ≠ 0 := by
    simpa [Polynomial.map_eq_zero_iff (algebraMap K L).injective] using hf₀_irr.ne_zero
  have hnf_eq : normalizedFactors (f.map (algebraMap K L)) =
      normalizedFactors (f₀.map (algebraMap K L)) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
      hf_map0 hf₀_map0).mp hmap_assoc
  have hdeg0 : f₀.natDegree = f.natDegree := natDegree_C_mul (inv_ne_zero hlc0)
  rw [hnf_eq] at hg
  simpa [hdeg0] using natDegree_factor_eq_of_monic hf₀_mon hf₀_irr hg

/-- Lemma 2.3 (factor count): over a finite field extension `L / K`, an irreducible polynomial
`f ∈ K[X]` of degree `a` splits into `Nat.gcd a (Module.finrank K L)` distinct monic irreducible
factors in `L[X]`, each of degree `a / Nat.gcd a (Module.finrank K L)`. -/
theorem lemma_2_3_card_normalizedFactors_map {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [DecidableEq L] [Algebra K L] {f : K[X]} (hf_irr : Irreducible f) :
    (normalizedFactors (f.map (algebraMap K L))).card =
        Nat.gcd f.natDegree (Module.finrank K L) ∧
      ∀ g ∈ normalizedFactors (f.map (algebraMap K L)),
        g.natDegree = f.natDegree / Nat.gcd f.natDegree (Module.finrank K L) := by
  have hdeg : ∀ g ∈ normalizedFactors (f.map (algebraMap K L)),
      g.natDegree = f.natDegree / Nat.gcd f.natDegree (Module.finrank K L) :=
    fun g hg ↦ lemma_2_3_natDegree_factor_eq hf_irr hg
  refine ⟨?_, hdeg⟩
  set s : Multiset L[X] := normalizedFactors (f.map (algebraMap K L))
  have hsum : (s.map Polynomial.natDegree).sum = f.natDegree := by
    have h1 := Polynomial.sum_natDegree_normalizedFactors (f.map (algebraMap K L))
    rwa [Polynomial.natDegree_map] at h1
  have hconst : s.map Polynomial.natDegree =
      Multiset.replicate s.card (f.natDegree / Nat.gcd f.natDegree (Module.finrank K L)) := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun d hd ↦ ?_⟩
    rcases Multiset.mem_map.mp hd with ⟨g, hg, rfl⟩
    exact hdeg g hg
  rw [hconst, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hd_pos : 0 < f.natDegree / Nat.gcd f.natDegree (Module.finrank K L) :=
    Nat.div_pos (Nat.gcd_le_left _ hf_irr.natDegree_pos)
      (Nat.gcd_pos_of_pos_left _ hf_irr.natDegree_pos)
  have hdiv : f.natDegree / Nat.gcd f.natDegree (Module.finrank K L) *
      Nat.gcd f.natDegree (Module.finrank K L) = f.natDegree :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hmul : s.card * (f.natDegree / Nat.gcd f.natDegree (Module.finrank K L)) =
      Nat.gcd f.natDegree (Module.finrank K L) *
        (f.natDegree / Nat.gcd f.natDegree (Module.finrank K L)) := by
    rw [hsum, mul_comm, hdiv]
  exact Nat.mul_right_cancel hd_pos hmul

/-- Lemma 2.4 (Lidl–Niederreiter Corollary 3.47): an irreducible polynomial `f ∈ K[X]` over a
finite field `K` remains irreducible over a finite extension `L / K` if and only if
`Nat.Coprime f.natDegree (Module.finrank K L)`. -/
theorem lemma_2_4_irreducible_map_iff {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] {f : K[X]} (hf_irr : Irreducible f) :
    Irreducible (f.map (algebraMap K L)) ↔ Nat.Coprime f.natDegree (Module.finrank K L) := by
  classical
  have hlc0 : f.leadingCoeff ≠ 0 := hf_irr.ne_zero |> fun h ↦ leadingCoeff_ne_zero.mpr h
  set f₀ := Polynomial.C f.leadingCoeff⁻¹ * f
  have hf₀_mon : f₀.Monic := by
    simpa [f₀, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv hf_irr.ne_zero
  have hassoc : Associated f f₀ := by
    refine ⟨Units.map (Polynomial.C : K →+* K[X]).toMonoidHom
      (Units.mk0 f.leadingCoeff⁻¹ (inv_ne_zero hlc0)), ?_⟩
    simp [f₀, mul_comm]
  have hf₀_irr : Irreducible f₀ := hassoc.irreducible_iff.mp hf_irr
  have hmap_assoc : Associated (f₀.map (algebraMap K L)) (f.map (algebraMap K L)) :=
    hassoc.symm.map (Polynomial.mapRingHom (algebraMap K L))
  have hdeg0 : f₀.natDegree = f.natDegree := natDegree_C_mul (inv_ne_zero hlc0)
  rw [← hmap_assoc.irreducible_iff, ← hdeg0]
  have hsplit := (lemma_2_3_card_normalizedFactors_map (L := L) hf₀_irr).1
  have hcard1 : Irreducible (f₀.map (algebraMap K L)) ↔
      (normalizedFactors (f₀.map (algebraMap K L))).card = 1 := by
    constructor
    · intro hirr
      have hnorm : normalize (f₀.map (algebraMap K L)) = f₀.map (algebraMap K L) :=
        (hf₀_mon.map _).normalize_eq_self
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, hnorm,
        Multiset.card_singleton]
    · intro h1
      obtain ⟨g, hg⟩ := Multiset.card_eq_one.mp h1
      have hg_mem : g ∈ normalizedFactors (f₀.map (algebraMap K L)) := by
        rw [hg]
        exact Multiset.mem_singleton_self g
      have hg_irr : Irreducible g :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg_mem
      have hprod : Associated (normalizedFactors (f₀.map (algebraMap K L))).prod
          (f₀.map (algebraMap K L)) :=
        UniqueFactorizationMonoid.prod_normalizedFactors (hf₀_mon.map _).ne_zero
      rw [hg, Multiset.prod_singleton] at hprod
      exact hprod.irreducible_iff.mp hg_irr
  rw [hcard1, hsplit]

/-- Root-absence corollary of Lemmas 2.3 and 2.4: if `f ∈ K[X]` is irreducible and its degree
`f.natDegree` does not divide `Module.finrank K L`, then `f` has no roots in `L`. -/
theorem aeval_ne_zero_of_not_natDegree_dvd {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] {f : K[X]} (hf_irr : Irreducible f)
    (hndvd : ¬ f.natDegree ∣ Module.finrank K L) (x : L) :
    aeval x f ≠ 0 := by
  intro hroot
  have hf_dvd_min : f ∣ minpoly K x := by
    have hmin_dvd : minpoly K x ∣ f := minpoly.dvd K x hroot
    have hmon : (f * C f.leadingCoeff⁻¹).Monic :=
      Polynomial.monic_mul_leadingCoeff_inv hf_irr.ne_zero
    have hint : IsIntegral K x :=
      ⟨f * C f.leadingCoeff⁻¹, hmon,
        by rw [Polynomial.eval₂_mul, show Polynomial.eval₂ (algebraMap K L) x f = 0
          from hroot, zero_mul]⟩
    exact Associated.dvd ((minpoly.irreducible hint).associated_of_dvd hf_irr hmin_dvd).symm
  have hx_dvd : minpoly K x ∣ X ^ Nat.card K ^ Module.finrank K L - X := by
    apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, ← Module.natCard_eq_pow_finrank (K := K) (V := L)]
    have hfin : Fintype L := Fintype.ofFinite L
    have hpow : x ^ Nat.card L = x := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card x
    rw [hpow, sub_self]
  exact hndvd (hf_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (hf_dvd_min.trans hx_dvd))

end Lemma2324

/-! ### Lemmas 2.5 and 2.6: Quadratic Roots and Subfield Powers -/

section Lemma2526

/-- Lemma 2.5 (over any finite field `K`): any root `y : E` in an algebraic extension `E / K` of a
nonzero quadratic polynomial `α Y^2 + β Y + γ ∈ K[Y]` (`α ≠ 0 ∨ β ≠ 0`) satisfies
`y ^ (Nat.card K ^ 2) = y`. -/
theorem lemma_2_5_root_quadratic_pow_sq {K E : Type*} [Field K] [Finite K] [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {α β γ : K} (hnonzero : α ≠ 0 ∨ β ≠ 0) {y : E}
    (hroot : algebraMap K E α * y ^ 2 + algebraMap K E β * y + algebraMap K E γ = 0) :
    y ^ (Nat.card K ^ 2) = y := by
  let P : K[X] := C α * X ^ 2 + C β * X + C γ
  have hP0 : P ≠ 0 := by
    intro h0
    rcases hnonzero with hα | hβ
    · have hc := congrArg (fun q : K[X] ↦ q.coeff 2) h0
      have hc' : α = 0 := by simpa [P] using hc
      exact hα hc'
    · have hc := congrArg (fun q : K[X] ↦ q.coeff 1) h0
      have hc' : β = 0 := by simpa [P] using hc
      exact hβ hc'
  have hP_deg : P.natDegree ≤ 2 := by
    refine le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_add_le _ _)
      (max_le ((natDegree_C_mul_le _ _).trans (by simp))
        ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
  have hP_root : aeval y P = 0 := by simpa [P] using hroot
  have hmin_dvd : minpoly K y ∣ P := minpoly.dvd K y hP_root
  have hmin_deg : (minpoly K y).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hmin_dvd hP0).trans hP_deg
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hmin_pos : 0 < (minpoly K y).natDegree := (minpoly.irreducible hint).natDegree_pos
  have hdvd2 : (minpoly K y).natDegree ∣ 2 := by
    rcases Nat.lt_or_eq_of_le hmin_deg with h1 | h2
    · have heq1 : (minpoly K y).natDegree = 1 := by omega
      rw [heq1]; exact one_dvd 2
    · rw [h2]
  have hmin_dvd_X : minpoly K y ∣ X ^ Nat.card K ^ 2 - X :=
    (minpoly.irreducible hint).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdvd2
  rcases hmin_dvd_X with ⟨q, hq⟩
  have hev := congrArg (aeval y) hq
  rw [map_mul, minpoly.aeval, zero_mul, map_sub, map_pow, aeval_X, sub_eq_zero] at hev
  exact hev

private lemma frobenius_iterate_apply {p : ℕ} {E : Type*} [Semiring E] (n : ℕ) (x : E) :
    (fun z : E ↦ z ^ p)^[n] x = x ^ p ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]

/-- Quadratic-root Frobenius bound over a fixed-point subfield `{x : E | x ^ (p ^ i) = x}`
(when `i ∣ m`): any root `y : E` of `α Y^2 + β Y + γ = 0` (`α ≠ 0 ∨ β ≠ 0`) with coefficients
in `E` fixed by `· ^ p ^ i` satisfies `y ^ (p ^ (2 * i)) = y`. -/
theorem lemma_2_5_root_quadratic_pow_sq_over {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (i : ℕ) {α β γ : E}
    (hα : α ^ p ^ i = α) (hβ : β ^ p ^ i = β) (hγ : γ ^ p ^ i = γ)
    (hnonzero : α ≠ 0 ∨ β ≠ 0) {y : E} (hroot : α * y ^ 2 + β * y + γ = 0) :
    y ^ (p ^ (2 * i)) = y := by
  have hpi_pos : 0 < p ^ i := Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos
  have hchar : CharP E p := ⟨fun n ↦ by
    rw [← map_natCast (algebraMap (ZMod p) E), ← map_zero (algebraMap (ZMod p) E),
      (RingHom.injective (algebraMap (ZMod p) E)).eq_iff, CharP.cast_eq_zero_iff (ZMod p) p n]⟩
  have hroot_frob : α * (y ^ p ^ i) ^ 2 + β * (y ^ p ^ i) + γ = 0 := by
    have hpow := congrArg (· ^ p ^ i) hroot
    rw [zero_pow hpi_pos.ne'] at hpow
    have hc : (α * y ^ 2 + β * y + γ) ^ p ^ i =
        α ^ p ^ i * (y ^ p ^ i) ^ 2 + β ^ p ^ i * (y ^ p ^ i) + γ ^ p ^ i := by
      rw [add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 (p ^ i),
        pow_mul]
    rw [hc, hα, hβ, hγ] at hpow
    exact hpow
  have hroot_frob2 : α * (y ^ (p ^ (2 * i))) ^ 2 + β * (y ^ (p ^ (2 * i))) + γ = 0 := by
    have hpow := congrArg (· ^ p ^ i) hroot_frob
    rw [zero_pow hpi_pos.ne'] at hpow
    have hc : (α * (y ^ p ^ i) ^ 2 + β * (y ^ p ^ i) + γ) ^ p ^ i =
        α ^ p ^ i * ((y ^ p ^ i) ^ p ^ i) ^ 2 + β ^ p ^ i * ((y ^ p ^ i) ^ p ^ i) +
          γ ^ p ^ i := by
      rw [add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 (p ^ i),
        pow_mul]
    have h2i : (y ^ p ^ i) ^ p ^ i = y ^ p ^ (2 * i) := by
      rw [← pow_mul, ← pow_add, two_mul]
    rw [hc, hα, hβ, hγ, h2i] at hpow
    exact hpow
  by_cases hα0 : α = 0
  · subst hα0
    have hβ0 : β ≠ 0 := hnonzero.resolve_left (fun h ↦ h rfl)
    simp only [zero_mul, zero_add] at hroot hroot_frob
    have hy_eq : y ^ p ^ i = y := mul_left_cancel₀ hβ0 (by linear_combination hroot_frob - hroot)
    rw [show 2 * i = i + i by ring, pow_add, pow_mul, hy_eq, hy_eq]
  · have hdiff1 : α * (y ^ p ^ i - y) * (y ^ p ^ i + y) + β * (y ^ p ^ i - y) = 0 := by
      linear_combination hroot_frob - hroot
    by_cases hy1 : y ^ p ^ i = y
    · rw [show 2 * i = i + i by ring, pow_add, pow_mul, hy1, hy1]
    · have hsum1 : α * (y ^ p ^ i + y) + β = 0 := by
        have hfac : (y ^ p ^ i - y) * (α * (y ^ p ^ i + y) + β) = 0 := by
          linear_combination hdiff1
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hy1)
      by_cases hy2 : y ^ p ^ (2 * i) = y ^ p ^ i
      · have hinj : Function.Injective (fun x : E ↦ x ^ p ^ i) := by
          have hinj1 : Function.Injective (fun x : E ↦ x ^ p) := frobenius_inj E p
          have hfun : (fun x : E ↦ x ^ p)^[i] = fun x : E ↦ x ^ p ^ i :=
            funext (frobenius_iterate_apply i)
          rw [← hfun]
          exact hinj1.iterate i
        have heq1 : y ^ p ^ (2 * i) = (y ^ p ^ i) ^ p ^ i := by
          rw [← pow_mul, ← pow_add, two_mul]
        rw [heq1] at hy2
        exact absurd (hinj hy2) hy1
      · have hdiff2 : (y ^ p ^ (2 * i) - y ^ p ^ i) *
            (α * (y ^ p ^ (2 * i) + y ^ p ^ i) + β) = 0 := by
          linear_combination hroot_frob2 - hroot_frob
        have hsum2 : α * (y ^ p ^ (2 * i) + y ^ p ^ i) + β = 0 :=
          (mul_eq_zero.mp hdiff2).resolve_left (sub_ne_zero.mpr hy2)
        have hdiff3 : α * (y ^ p ^ (2 * i) - y) = 0 := by linear_combination hsum2 - hsum1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff3).resolve_left hα0)

private lemma geom_sum_nat_mul {q : ℕ} (hq1 : 1 ≤ q) (n : ℕ) :
    (∑ j ∈ Finset.range n, q ^ j) * (q - 1) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    zify [hq1, hqk, show 1 ≤ q ^ (k + 1) from Nat.one_le_pow (k + 1) q (by omega)]
    rw [pow_succ]
    ring

/-- Lemma 2.6 (part 1): if `q` is odd, `m` is even, `1 < q`, and `α : E` satisfies `α ≠ 0` and
`α ^ q = α`, then `α ^ ((q ^ m - 1) / 2) = 1`. -/
theorem lemma_2_6_pow_sub_one_div_two_eq_one {E : Type*} [Field E] {q m : ℕ}
    (hq_odd : Odd q) (hq1 : 1 < q) (hm_even : Even m)
    {α : E} (hα0 : α ≠ 0) (hα_eq : α ^ q = α) :
    α ^ ((q ^ m - 1) / 2) = 1 := by
  rcases hm_even with ⟨k, rfl⟩
  have hpow_q1 : α ^ (q - 1) = 1 := by
    have h1 : α ^ q = α ^ (q - 1) * α := by
      rw [← pow_succ, Nat.sub_add_cancel hq1.le]
    have h2 : α ^ (q - 1) * α = 1 * α := by rw [← h1, hα_eq, one_mul]
    exact mul_right_cancel₀ hα0 h2
  have hsum : ∑ j ∈ Finset.range (k + k), q ^ j = (q ^ (k + k) - 1) / (q - 1) := by
    have hg := geom_sum_nat_mul hq1.le (k + k)
    have hq1_pos : 0 < q - 1 := by omega
    rw [← hg, Nat.mul_div_cancel _ hq1_pos]
  have hsum_even : Even (∑ j ∈ Finset.range (k + k), q ^ j) := by
    have hmod : (∑ j ∈ Finset.range (k + k), q ^ j) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have h1 : ∑ j ∈ Finset.range (k + k), q ^ j % 2 = k + k := by
        calc
          ∑ j ∈ Finset.range (k + k), q ^ j % 2
              = ∑ _ ∈ Finset.range (k + k), 1 := by
                refine Finset.sum_congr rfl fun j _ ↦ Nat.odd_iff.mp hq_odd.pow
          _ = k + k := by simp
      rw [h1]
      omega
    exact Nat.even_iff.mpr hmod
  rcases hsum_even with ⟨u, hu⟩
  have hdiv_qm : q ^ (k + k) - 1 = (q - 1) * (2 * u) := by
    have h1 : (q ^ (k + k) - 1) / (q - 1) = 2 * u := by rw [← hsum, hu]; ring
    have hdvd_q : q - 1 ∣ q ^ (k + k) - 1 := by simpa using Nat.sub_dvd_pow_sub_pow q 1 (k + k)
    calc
      q ^ (k + k) - 1 = (q - 1) * ((q ^ (k + k) - 1) / (q - 1)) :=
        (Nat.mul_div_cancel' hdvd_q).symm
      _ = (q - 1) * (2 * u) := by rw [h1]
  have hexp_eq : (q ^ (k + k) - 1) / 2 = (q - 1) * u := by
    rw [hdiv_qm, mul_left_comm, Nat.mul_div_right _ (by omega)]
  rw [hexp_eq, pow_mul, hpow_q1, one_pow]

/-- Lemma 2.6 (part 2): if `q` is odd, `4 ∣ m`, `1 < q`, and `α : E` satisfies `α ≠ 0` and
`α ^ q = α`, then `α ^ ((q ^ m - 1) / 4) = 1`. -/
theorem lemma_2_6_pow_sub_one_div_four_eq_one {E : Type*} [Field E] {q m : ℕ}
    (hq_odd : Odd q) (hq1 : 1 < q) (hm4 : 4 ∣ m)
    {α : E} (hα0 : α ≠ 0) (hα_eq : α ^ q = α) :
    α ^ ((q ^ m - 1) / 4) = 1 := by
  rcases hm4 with ⟨k, rfl⟩
  have hpow_q1 : α ^ (q - 1) = 1 := by
    have h1 : α ^ q = α ^ (q - 1) * α := by
      rw [← pow_succ, Nat.sub_add_cancel hq1.le]
    have h2 : α ^ (q - 1) * α = 1 * α := by rw [← h1, hα_eq, one_mul]
    exact mul_right_cancel₀ hα0 h2
  have hsum : ∑ j ∈ Finset.range (4 * k), q ^ j = (q ^ (4 * k) - 1) / (q - 1) := by
    have hg := geom_sum_nat_mul hq1.le (4 * k)
    have hq1_pos : 0 < q - 1 := by omega
    rw [← hg, Nat.mul_div_cancel _ hq1_pos]
  have hdvd4_sum : 4 ∣ ∑ j ∈ Finset.range (4 * k), q ^ j := by
    clear hsum
    have hgroup : ∑ j ∈ Finset.range (4 * k), q ^ j =
        (1 + q + q ^ 2 + q ^ 3) * ∑ i ∈ Finset.range k, (q ^ 4) ^ i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (n := k), mul_add]
        congr 1
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one, ← pow_mul]
        ring
    rw [hgroup]
    refine dvd_mul_of_dvd_left ?_ _
    rcases hq_odd with ⟨t, rfl⟩
    refine ⟨(t + 1) * (2 * t ^ 2 + 2 * t + 1), ?_⟩
    ring
  rcases hdvd4_sum with ⟨u, hu⟩
  have hdiv_qm : q ^ (4 * k) - 1 = (q - 1) * (4 * u) := by
    have h1 : (q ^ (4 * k) - 1) / (q - 1) = 4 * u := by rw [← hsum, hu]
    have hdvd_q : q - 1 ∣ q ^ (4 * k) - 1 := by simpa using Nat.sub_dvd_pow_sub_pow q 1 (4 * k)
    calc
      q ^ (4 * k) - 1 = (q - 1) * ((q ^ (4 * k) - 1) / (q - 1)) :=
        (Nat.mul_div_cancel' hdvd_q).symm
      _ = (q - 1) * (4 * u) := by rw [h1]
  have hexp_eq : (q ^ (4 * k) - 1) / 4 = (q - 1) * u := by
    rw [hdiv_qm, mul_left_comm, Nat.mul_div_right _ (by omega)]
  rw [hexp_eq, pow_mul, hpow_q1, one_pow]

end Lemma2526

end Papers.arxiv_2509_09951

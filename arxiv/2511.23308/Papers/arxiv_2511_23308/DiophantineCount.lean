module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Rong Ma, "On a kind of
   generalized multi-harmonic sums", arXiv:2511.23308v2, https://arxiv.org/abs/2511.23308.
   Copyright (c) 2025 Jiaqi Wang, Rong Ma, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23308.TripleLift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear Diophantine Triple Counting via Popoviciu's Identity

Elementary exact formulas for the number of nonnegative integer solutions to
$d_1 a + d_2 b + d_3 c = Q d_1 d_2 d_3 - m$ for pairwise coprime $d_1, d_2, d_3 \ge 1$ and
$1 \le m \le d_1 + d_2 + d_3 - 1$ (`two_mul_countAbcZ_sub_eq` and `countAbcZ_mul_sub_eq`), used
in `WeightedTriples` to evaluate multi-prime inclusion-exclusion intersections modulo $p_1$ for
Jiaqi Wang and Rong Ma, *On a kind of generalized multiharmonic sums* (`arXiv:2511.23308v2`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_23308.countAbc`
* `Papers.arxiv_2511_23308.countAbcZ`
* `Papers.arxiv_2511_23308.two_mul_countAbcZ_sub_eq`
* `Papers.arxiv_2511_23308.countAbcZ_mul_sub_eq`

## Source correspondence

* `main__3_.tex` Section 3 (lines 527–591): exact residue-fiber cardinality formulas underlying
  the evaluation of multi-prime divisibility intersections $d_1 \mid i, d_2 \mid j, d_3 \mid k$ in
  the inclusion-exclusion expansion of $Z(p_1^{r_1} \cdots p_n^{r_n})$.
-/

@[expose] public section

namespace Papers.arxiv_2511_23308

private def countAb (d₁ d₂ : ℕ) (n : ℤ) : ℕ :=
  if n < 0 then 0
  else ((Finset.range (n.toNat / d₁ + 1)).filter fun a ↦ (n.toNat - d₁ * a) % d₂ = 0).card

/-- Number of triples $(a, b, c) \in \mathbb{N}^3$ satisfying $d_1 a + d_2 b + d_3 c = N$. -/
def countAbc (d₁ d₂ d₃ N : ℕ) : ℕ :=
  ((Finset.range (N / d₁ + 1) ×ˢ Finset.range (N / d₂ + 1) ×ˢ Finset.range (N / d₃ + 1)).filter
    fun t ↦ d₁ * t.1 + d₂ * t.2.1 + d₃ * t.2.2 = N).card

/-- Definitional unfolding of `countAbc`. -/
theorem countAbc_def (d₁ d₂ d₃ N : ℕ) :
    countAbc d₁ d₂ d₃ N =
      ((Finset.range (N / d₁ + 1) ×ˢ Finset.range (N / d₂ + 1) ×ˢ
        Finset.range (N / d₃ + 1)).filter fun t ↦
          d₁ * t.1 + d₂ * t.2.1 + d₃ * t.2.2 = N).card := rfl

/-- Integer-indexed variant of `countAbc`, returning `0` when `n < 0`. -/
def countAbcZ (d₁ d₂ d₃ : ℕ) (n : ℤ) : ℕ :=
  if n < 0 then 0 else countAbc d₁ d₂ d₃ n.toNat

/-- Definitional unfolding of `countAbcZ`. -/
theorem countAbcZ_def (d₁ d₂ d₃ : ℕ) (n : ℤ) :
    countAbcZ d₁ d₂ d₃ n = if n < 0 then 0 else countAbc d₁ d₂ d₃ n.toNat := rfl

private lemma countAb_eq_popoviciu {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hcop : d₁.Coprime d₂) {n : ℤ} (hn : -(d₁ + d₂ : ℤ) + 1 ≤ n) :
    (countAb d₁ d₂ n : ℤ) * (d₁ * d₂ : ℤ) =
      n + (d₁ * d₂ : ℤ) - d₁ * (((n * ((d₁ : ZMod d₂)⁻¹).val : ℤ) % d₂)) -
        d₂ * (((n * ((d₂ : ZMod d₁)⁻¹).val : ℤ) % d₁)) := by
  have : NeZero d₂ := ⟨hd₂.ne'⟩
  have : NeZero d₁ := ⟨hd₁.ne'⟩
  set u₁ : ℕ := ((d₁ : ZMod d₂)⁻¹).val
  set u₂ : ℕ := ((d₂ : ZMod d₁)⁻¹).val
  set r₁ : ℕ := (n * (u₁ : ℤ) % d₂).toNat
  set r₂ : ℕ := (n * (u₂ : ℤ) % d₁).toNat
  have hr₁Lt : r₁ < d₂ := by
    have hm := Int.emod_lt_of_pos (n * (u₁ : ℤ)) (Int.natCast_pos.mpr hd₂)
    have hnn : 0 ≤ n * (u₁ : ℤ) % d₂ := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hd₂.ne')
    omega
  have hr₂Lt : r₂ < d₁ := by
    have hm := Int.emod_lt_of_pos (n * (u₂ : ℤ)) (Int.natCast_pos.mpr hd₁)
    have hnn : 0 ≤ n * (u₂ : ℤ) % d₁ := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hd₁.ne')
    omega
  have hr₁Eq : (r₁ : ℤ) = n * (u₁ : ℤ) % d₂ :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hd₂.ne'))
  have hr₂Eq : (r₂ : ℤ) = n * (u₂ : ℤ) % d₁ :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hd₁.ne'))
  have hd₁u₁ : (d₁ * u₁ : ℤ) ≡ 1 [ZMOD d₂] := by
    have hU := isUnit_zmod_of_coprime hcop
    have hZ : ((d₁ * u₁ : ℕ) : ZMod d₂) = 1 := by
      rw [Nat.cast_mul, show (u₁ : ZMod d₂) = (d₁ : ZMod d₂)⁻¹ from ZMod.natCast_zmod_val _,
        ZMod.mul_inv_of_unit _ hU]
    rw [← ZMod.intCast_eq_intCast_iff]; exact_mod_cast hZ
  have hd₂u₂ : (d₂ * u₂ : ℤ) ≡ 1 [ZMOD d₁] := by
    have hU := isUnit_zmod_of_coprime hcop.symm
    have hZ : ((d₂ * u₂ : ℕ) : ZMod d₁) = 1 := by
      rw [Nat.cast_mul, show (u₂ : ZMod d₁) = (d₂ : ZMod d₁)⁻¹ from ZMod.natCast_zmod_val _,
        ZMod.mul_inv_of_unit _ hU]
    rw [← ZMod.intCast_eq_intCast_iff]; exact_mod_cast hZ
  have hdvd2 : (d₂ : ℤ) ∣ n - d₁ * r₁ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    have hZ1 : ((d₁ * u₁ : ℕ) : ZMod d₂) = 1 := by
      rw [← ZMod.intCast_eq_intCast_iff] at hd₁u₁; exact_mod_cast hd₁u₁
    have hR : (r₁ : ZMod d₂) = (n : ZMod d₂) * (u₁ : ZMod d₂) := by
      have hMod : (r₁ : ℤ) ≡ n * (u₁ : ℤ) [ZMOD d₂] := by
        rw [hr₁Eq]; exact Int.mod_modEq _ _
      rw [← ZMod.intCast_eq_intCast_iff] at hMod
      simpa using hMod
    calc (n : ZMod d₂) - (d₁ : ZMod d₂) * (r₁ : ZMod d₂)
        = (n : ZMod d₂) * (1 - (d₁ : ZMod d₂) * (u₁ : ZMod d₂)) := by rw [hR]; ring
      _ = 0 := by rw [show (d₁ : ZMod d₂) * (u₁ : ZMod d₂) = 1 by simpa using hZ1, sub_self,
          mul_zero]
  have hdvd1 : (d₁ : ℤ) ∣ n - d₂ * r₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    have hZ2 : ((d₂ * u₂ : ℕ) : ZMod d₁) = 1 := by
      rw [← ZMod.intCast_eq_intCast_iff] at hd₂u₂; exact_mod_cast hd₂u₂
    have hR : (r₂ : ZMod d₁) = (n : ZMod d₁) * (u₂ : ZMod d₁) := by
      have hMod : (r₂ : ℤ) ≡ n * (u₂ : ℤ) [ZMOD d₁] := by
        rw [hr₂Eq]; exact Int.mod_modEq _ _
      rw [← ZMod.intCast_eq_intCast_iff] at hMod
      simpa using hMod
    calc (n : ZMod d₁) - (d₂ : ZMod d₁) * (r₂ : ZMod d₁)
        = (n : ZMod d₁) * (1 - (d₂ : ZMod d₁) * (u₂ : ZMod d₁)) := by rw [hR]; ring
      _ = 0 := by rw [show (d₂ : ZMod d₁) * (u₂ : ZMod d₁) = 1 by simpa using hZ2, sub_self,
          mul_zero]
  have hdvdProd : (d₁ * d₂ : ℤ) ∣ n - d₁ * r₁ - d₂ * r₂ := by
    refine IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop) ?_ ?_
    · rw [sub_right_comm]; exact dvd_sub hdvd1 (dvd_mul_right (d₁ : ℤ) (r₁ : ℤ))
    · exact dvd_sub hdvd2 (dvd_mul_right (d₂ : ℤ) (r₂ : ℤ))
  obtain ⟨K, hK⟩ := hdvdProd
  rw [← hr₁Eq, ← hr₂Eq]
  by_cases hneg : n < 0
  · have hCnt0 : countAb d₁ d₂ n = 0 := by simp [countAb, hneg]
    have hKneg1 : K = -1 := by
      have h1 : (d₁ * d₂ : ℤ) * K < 0 := by
        rw [← hK]; have : (0 : ℤ) ≤ d₁ * r₁ := by positivity
        have : (0 : ℤ) ≤ d₂ * r₂ := by positivity
        linarith
      have h2 : -(2 * (d₁ * d₂ : ℤ)) < (d₁ * d₂ : ℤ) * K := by
        rw [← hK]
        have hB1 : (r₁ : ℤ) ≤ d₂ - 1 := by omega
        have hB2 : (r₂ : ℤ) ≤ d₁ - 1 := by omega
        nlinarith
      have hKLt : K < 0 := by nlinarith [show (0 : ℤ) < d₁ * d₂ by positivity]
      have hKGt : -2 < K := by nlinarith [show (0 : ℤ) < d₁ * d₂ by positivity]
      omega
    rw [hCnt0, Nat.cast_zero, zero_mul]
    linear_combination -hK - (d₁ * d₂ : ℤ) * hKneg1
  · push Not at hneg
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hneg
    have hKnonneg : -1 ≤ K := by
      have h1 : -(2 * (d₁ * d₂ : ℤ)) < (d₁ * d₂ : ℤ) * K := by
        rw [← hK]
        have hB1 : (r₁ : ℤ) ≤ d₂ - 1 := by omega
        have hB2 : (r₂ : ℤ) ≤ d₁ - 1 := by omega
        nlinarith [Int.natCast_nonneg m]
      have hGt : -2 < K := by nlinarith [show (0 : ℤ) < d₁ * d₂ by positivity]
      omega
    have hBij : (Finset.range (m / d₁ + 1)).filter (fun a ↦ (m - d₁ * a) % d₂ = 0) =
        (Finset.range (K + 1).toNat).image (fun t ↦ r₁ + d₂ * t) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨haLt, hmod⟩
        have haLe : d₁ * a ≤ m := by
          have : a ≤ m / d₁ := by omega
          exact (Nat.mul_div_le m d₁).trans' (Nat.mul_le_mul_left d₁ this)
        have hdvdA : (d₂ : ℤ) ∣ (a : ℤ) - r₁ := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hSub : (d₁ : ZMod d₂) * ((a : ZMod d₂) - (r₁ : ZMod d₂)) = 0 := by
            have hm1 : ((m - d₁ * a : ℕ) : ZMod d₂) = 0 := (ZMod.natCast_eq_zero_iff _ d₂).mpr
              (Nat.dvd_of_mod_eq_zero hmod)
            rw [Nat.cast_sub haLe, Nat.cast_mul] at hm1
            have hm2 : (m : ZMod d₂) - (d₁ : ZMod d₂) * (r₁ : ZMod d₂) = 0 := by
              have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d₂).mpr hdvd2
              push_cast at hz; exact hz
            linear_combination -hm1 + hm2
          refine (isUnit_zmod_of_coprime hcop).mul_left_cancel ?_
          push_cast; rw [hSub, mul_zero]
        obtain ⟨tZ, htZ⟩ := hdvdA
        have ht0 : 0 ≤ tZ := by
          by_contra hlt; push Not at hlt
          have htLe : tZ ≤ -1 := by omega
          have h1 : (a : ℤ) ≤ (r₁ : ℤ) - d₂ := by linarith [show (d₂ : ℤ) * tZ ≤ -d₂ by nlinarith]
          omega
        obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
        have haEq : a = r₁ + d₂ * t := by omega
        have htLt : t < (K + 1).toNat := by
          have hEq : (d₁ * d₂ : ℤ) * K = m - d₁ * r₁ - d₂ * r₂ := hK.symm
          have hSub : (d₁ : ℤ) * (r₁ + d₂ * t) ≤ m := by exact_mod_cast haEq ▸ haLe
          have hB : (d₁ * d₂ : ℤ) * t ≤ m - d₁ * r₁ := by linarith
          have hB2 : (d₁ * d₂ : ℤ) * t ≤ (d₁ * d₂ : ℤ) * K + d₂ * r₂ := by linarith
          have hLt : (d₂ : ℤ) * r₂ < d₁ * d₂ := by nlinarith
          have hTLt : (t : ℤ) < K + 1 := by
            nlinarith [show (0 : ℤ) < d₁ * d₂ by positivity]
          omega
        exact ⟨t, htLt, haEq.symm⟩
      · rintro ⟨t, htLt, rfl⟩
        have htZ : (t : ℤ) ≤ K := by omega
        have hKt : ((K - t).toNat : ℤ) = K - t := by omega
        have hEq : (d₁ : ℤ) * (r₁ + d₂ * t) + d₂ * (r₂ + d₁ * (K - t).toNat) = m := by
          linear_combination -hK + (d₁ * d₂ : ℤ) * hKt
        have hLeZ : (d₁ : ℤ) * (r₁ + d₂ * t) ≤ m := by
          have : (0 : ℤ) ≤ d₂ * (r₂ + d₁ * (K - t).toNat) := by positivity
          linarith
        have hLe : d₁ * (r₁ + d₂ * t) ≤ m := by exact_mod_cast hLeZ
        refine ⟨Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le hd₁).mpr (by rw [mul_comm]; exact hLe)), ?_⟩
        apply Nat.mod_eq_zero_of_dvd
        rw [← Int.natCast_dvd_natCast, Nat.cast_sub hLe]
        refine ⟨r₂ + d₁ * (K - t).toNat, ?_⟩
        push_cast; linear_combination -hEq
    have hCnt : countAb d₁ d₂ m = (K + 1).toNat := by
      rw [countAb]; split_ifs with hlt
      · omega
      · rw [Int.toNat_natCast, hBij,
          Finset.card_image_of_injective _ fun x y hxy ↦
            Nat.eq_of_mul_eq_mul_left hd₂ (Nat.add_left_cancel hxy),
          Finset.card_range]
    rw [hCnt, Int.toNat_of_nonneg (by omega)]
    linear_combination -hK

private lemma countAbc_eq_sum_countAb (d₁ d₂ d₃ N : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) :
    countAbc d₁ d₂ d₃ N = ∑ c ∈ Finset.range (N / d₃ + 1), countAb d₁ d₂ (N - d₃ * c) := by
  have hSplit : (Finset.range (N / d₁ + 1) ×ˢ Finset.range (N / d₂ + 1) ×ˢ
      Finset.range (N / d₃ + 1)).filter (fun t ↦ d₁ * t.1 + d₂ * t.2.1 + d₃ * t.2.2 = N) =
      (Finset.range (N / d₃ + 1)).biUnion fun c ↦
        ((Finset.range ((N - d₃ * c) / d₁ + 1)).filter
          (fun a ↦ ((N - d₃ * c) - d₁ * a) % d₂ = 0)).image
            fun a ↦ (a, ((N - d₃ * c) - d₁ * a) / d₂, c) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hSum⟩
      have hcLe : d₃ * c ≤ N := by omega
      have haLe : d₁ * a ≤ N - d₃ * c := by omega
      have haLt : a < (N - d₃ * c) / d₁ + 1 :=
        Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₁).mpr (by rw [mul_comm]; exact haLe))
      have hRem : N - d₃ * c - d₁ * a = d₂ * b := by omega
      refine ⟨c, hc, a, ⟨haLt, by rw [hRem, Nat.mul_mod_right]⟩, rfl, ?_, rfl⟩
      rw [hRem, Nat.mul_div_right _ hd₂]
    · rintro ⟨c', hc', a', ⟨ha', hmod⟩, rfl, rfl, rfl⟩
      have hcLe : d₃ * c' ≤ N := (Nat.le_div_iff_mul_le hd₃).mp (Nat.lt_succ_iff.mp hc') |>.trans'
        (by rw [mul_comm])
      have haLe : d₁ * a' ≤ N - d₃ * c' :=
        (Nat.le_div_iff_mul_le hd₁).mp (Nat.lt_succ_iff.mp ha') |>.trans' (by rw [mul_comm])
      have hMul : d₂ * ((N - d₃ * c' - d₁ * a') / d₂) = N - d₃ * c' - d₁ * a' :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hbLt : (N - d₃ * c' - d₁ * a') / d₂ < N / d₂ + 1 :=
        Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₂).mpr (by rw [mul_comm, hMul]; omega))
      have haLtN : a' < N / d₁ + 1 :=
        Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₁).mpr (by rw [mul_comm]; omega))
      exact ⟨⟨haLtN, hbLt, hc'⟩, by omega⟩
  have hDisj : Set.PairwiseDisjoint (Finset.range (N / d₃ + 1) : Set ℕ) fun c ↦
      ((Finset.range ((N - d₃ * c) / d₁ + 1)).filter
        (fun a ↦ ((N - d₃ * c) - d₁ * a) % d₂ = 0)).image
          fun a ↦ (a, ((N - d₃ * c) - d₁ * a) / d₂, c) := by
    intro c₁ _ c₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp hx₂
    exact hne (congrArg (·.2.2) hEq).symm
  rw [countAbc, hSplit, Finset.card_biUnion hDisj]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcLe : d₃ * c ≤ N := by
    have : c ≤ N / d₃ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    exact (Nat.mul_div_le N d₃).trans' (Nat.mul_le_mul_left d₃ this)
  have hNonneg : ¬ ((N : ℤ) - d₃ * c < 0) := by omega
  have hToNat : ((N : ℤ) - d₃ * c).toNat = N - d₃ * c := by omega
  rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).1, countAb]
  split_ifs
  rw [hToNat]

private lemma countAbcZ_lt_D_eq_sum_countAb {d₁ d₂ d₃ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) {n : ℤ} (hn : n < d₁ * d₂ * d₃) :
    countAbcZ d₁ d₂ d₃ n = ∑ c ∈ Finset.range (d₁ * d₂), countAb d₁ d₂ (n - d₃ * c) := by
  by_cases hneg : n < 0
  · rw [countAbcZ]; split_ifs
    symm; refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hcNeg : n - (d₃ : ℤ) * c < 0 := by
      have : (0 : ℤ) ≤ d₃ * c := by positivity
      linarith
    simp [countAb, hcNeg]
  · push Not at hneg
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hneg
    rw [countAbcZ]; split_ifs
    · omega
    · rw [Int.toNat_natCast, countAbc_eq_sum_countAb d₁ d₂ d₃ N hd₁ hd₂ hd₃]
      have hSub : N / d₃ + 1 ≤ d₁ * d₂ := by
        have hLt : N < d₃ * (d₁ * d₂) := by linarith
        have : N / d₃ < d₁ * d₂ := Nat.div_lt_of_lt_mul hLt
        omega
      rw [← Finset.sum_subset (Finset.range_mono hSub)]
      intro c hc hcNot
      simp only [Finset.mem_range] at hc hcNot
      have hgt : N < d₃ * c := by
        have hLe : N / d₃ + 1 ≤ c := by omega
        have : N < d₃ * (N / d₃ + 1) := Nat.lt_mul_div_succ N hd₃
        exact lt_of_lt_of_le this (Nat.mul_le_mul_left d₃ hLe)
      have hcNeg : (N : ℤ) - d₃ * c < 0 := by omega
      simp [countAb, hcNeg]

private lemma two_mul_sum_mod_linear_range {a b d₃ : ℕ} (hb : 0 < b)
    (hCop : (d₃ * ((a : ZMod b)⁻¹).val).Coprime b) (A : ℤ) :
    (2 : ℤ) * ∑ c ∈ Finset.range (a * b), ((A - d₃ * c) * ((a : ZMod b)⁻¹).val : ℤ) % b =
      (a : ℤ) * b * (b - 1) := by
  have : NeZero b := ⟨hb.ne'⟩
  have hSplit : Finset.range (a * b) =
      (Finset.range a ×ˢ Finset.range b).image (fun p ↦ p.1 * b + p.2) := by
    ext x; simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product]
    constructor
    · intro hx; exact ⟨(x / b, x % b), ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt _ hb⟩,
        by rw [mul_comm, Nat.div_add_mod]⟩
    · rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩; nlinarith
  have hInj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * b + p.2)
      (Finset.range a ×ˢ Finset.range b : Finset (ℕ × ℕ)) := by
    rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h₁ h₂
    have hrEq : r₁ = r₂ := by
      have := congrArg (· % b) heq
      simpa [Nat.mul_add_mod_of_lt h₁.2, Nat.mul_add_mod_of_lt h₂.2] using this
    dsimp only at heq
    have hqEq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right hb (by omega)
    ext <;> assumption
  rw [hSplit, Finset.sum_image hInj, Finset.sum_product]
  set u : ℕ := ((a : ZMod b)⁻¹).val
  set z : ZMod b := (A : ZMod b) * (u : ZMod b)
  set c₃ : ZMod b := ((d₃ * u : ℕ) : ZMod b)
  have hc₃U : IsUnit c₃ := isUnit_zmod_of_coprime hCop
  have hInner : ∀ q ∈ Finset.range a,
      ∑ r ∈ Finset.range b, ((A - d₃ * (q * b + r : ℕ)) * u : ℤ) % b =
        ∑ r ∈ Finset.range b, (r : ℤ) := by
    intro q _
    refine Finset.sum_bij'
      (fun r _ ↦ (((A - d₃ * (q * b + r : ℕ)) * u : ℤ) % b).toNat)
      (fun s _ ↦ ZMod.val ((z - (s : ZMod b)) * c₃⁻¹))
      (fun r hr ↦ ?_) (fun s hs ↦ ?_) (fun r hr ↦ ?_) (fun s hs ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_range]
      have hm1 := Int.emod_lt_of_pos ((A - d₃ * (q * b + r : ℕ)) * u) (Int.natCast_pos.mpr hb)
      have hnn := Int.emod_nonneg ((A - d₃ * (q * b + r : ℕ)) * u) (Nat.cast_ne_zero.mpr hb.ne')
      omega
    · rw [Finset.mem_range]; exact ZMod.val_lt _
    · have hrLt : r < b := Finset.mem_range.mp hr
      have hS : ((((A - d₃ * (q * b + r : ℕ)) * u : ℤ) % b).toNat : ZMod b) =
          z - c₃ * (r : ZMod b) := by
        have hnn := Int.emod_nonneg ((A - d₃ * (q * b + r : ℕ)) * u) (Nat.cast_ne_zero.mpr hb.ne')
        have hToNat : ((((A - d₃ * (q * b + r : ℕ)) * u : ℤ) % b).toNat : ℤ) =
            (A - d₃ * (q * b + r : ℕ)) * u % b := Int.toNat_of_nonneg hnn
        have hModEq : ((((A - d₃ * (q * b + r : ℕ)) * u : ℤ) % b).toNat : ℤ) ≡
            (A - d₃ * (q * b + r : ℕ)) * u [ZMOD b] := by rw [hToNat]; exact Int.mod_modEq _ _
        rw [← ZMod.intCast_eq_intCast_iff] at hModEq
        push_cast at hModEq ⊢
        rw [hModEq]
        dsimp only [z, c₃]; push_cast
        simp only [ZMod.natCast_self, mul_zero, zero_add]; ring
      have hZ : ((ZMod.val ((z - (((((A - d₃ * (q * b + r : ℕ)) * u : ℤ) % b).toNat : ℕ) :
          ZMod b)) * c₃⁻¹) : ℕ) : ZMod b) = (r : ZMod b) := by
        rw [ZMod.natCast_zmod_val, hS]
        calc (z - (z - c₃ * (r : ZMod b))) * c₃⁻¹ = (r : ZMod b) * (c₃ * c₃⁻¹) := by ring
          _ = (r : ZMod b) := by rw [ZMod.mul_inv_of_unit _ hc₃U, mul_one]
      have hVal := congrArg ZMod.val hZ
      simpa [ZMod.val_natCast_of_lt hrLt] using hVal
    · have hsLt : s < b := Finset.mem_range.mp hs
      have hnn := Int.emod_nonneg
        ((A - d₃ * (q * b + ZMod.val ((z - (s : ZMod b)) * c₃⁻¹) : ℕ)) * u)
        (Nat.cast_ne_zero.mpr hb.ne')
      have hm1 := Int.emod_lt_of_pos
        ((A - d₃ * (q * b + ZMod.val ((z - (s : ZMod b)) * c₃⁻¹) : ℕ)) * u)
        (Int.natCast_pos.mpr hb)
      have hLtB : (((A - d₃ * (q * b + ZMod.val ((z - (s : ZMod b)) * c₃⁻¹) : ℕ)) * u : ℤ) %
          b).toNat < b := by omega
      have hZ : ((((A - d₃ * (q * b + ZMod.val ((z - (s : ZMod b)) * c₃⁻¹) : ℕ)) * u : ℤ) %
          b).toNat : ZMod b) = (s : ZMod b) := by
        have hToNat : ((((A - d₃ * (q * b + ZMod.val ((z - (s : ZMod b)) * c₃⁻¹) : ℕ)) * u : ℤ) %
            b).toNat : ℤ) =
            (A - d₃ * (q * b + ZMod.val ((z - (s : ZMod b)) * c₃⁻¹) : ℕ)) * u % b :=
          Int.toNat_of_nonneg hnn
        have hModEq : ((((A - d₃ * (q * b + ZMod.val ((z - (s : ZMod b)) * c₃⁻¹) : ℕ)) * u : ℤ) %
            b).toNat : ℤ) ≡
            (A - d₃ * (q * b + ZMod.val ((z - (s : ZMod b)) * c₃⁻¹) : ℕ)) * u [ZMOD b] := by
          rw [hToNat]; exact Int.mod_modEq _ _
        rw [← ZMod.intCast_eq_intCast_iff] at hModEq
        push_cast at hModEq ⊢
        rw [hModEq, ZMod.natCast_zmod_val]
        simp only [ZMod.natCast_self, mul_zero, zero_add]
        rw [show (u : ZMod b) = (a : ZMod b)⁻¹ from ZMod.natCast_zmod_val _]
        calc ((A : ZMod b) - (d₃ : ZMod b) * ((z - (s : ZMod b)) * c₃⁻¹)) * (a : ZMod b)⁻¹
            = z - (z - (s : ZMod b)) * (c₃ * c₃⁻¹) := by
                dsimp only [z, c₃]; push_cast
                rw [show (u : ZMod b) = (a : ZMod b)⁻¹ from ZMod.natCast_zmod_val _]; ring
          _ = (s : ZMod b) := by rw [ZMod.mul_inv_of_unit _ hc₃U]; ring
      have hVal := congrArg ZMod.val hZ
      rw [ZMod.val_natCast_of_lt hLtB, ZMod.val_natCast_of_lt hsLt] at hVal
      exact hVal
    · have hnn := Int.emod_nonneg ((A - d₃ * (q * b + r : ℕ)) * u) (Nat.cast_ne_zero.mpr hb.ne')
      exact (Int.toNat_of_nonneg hnn).symm
  rw [Finset.sum_congr rfl hInner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hId : (2 : ℤ) * ∑ r ∈ Finset.range b, (r : ℤ) = b * (b - 1) := by
    have hNat : 2 * ∑ r ∈ Finset.range b, r = b * (b - 1) := by
      linarith [Finset.sum_range_id_mul_two b]
    zify [hb] at hNat
    simpa [Nat.cast_sum] using hNat
  linear_combination (a : ℤ) * hId

/-- Elementary Popoviciu linear identity for `countAbcZ` at $d_1 d_2 d_3 - m$ when
$1 \le m \le d_1 + d_2 + d_3 - 1$:
$$2\,\mathrm{countAbcZ}(d_1, d_2, d_3, d_1 d_2 d_3 - m) = d_1 d_2 d_3 + (d_1 + d_2 + d_3) - 2m.$$ -/
theorem two_mul_countAbcZ_sub_eq {d₁ d₂ d₃ m : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (h12 : d₁.Coprime d₂) (h23 : d₂.Coprime d₃) (h13 : d₁.Coprime d₃)
    (hm1 : 1 ≤ m) (hmLt : m ≤ d₁ + d₂ + d₃ - 1) :
    (2 * countAbcZ d₁ d₂ d₃ ((d₁ * d₂ * d₃ : ℤ) - m) : ℤ) =
      (d₁ * d₂ * d₃ : ℤ) + (d₁ + d₂ + d₃ : ℤ) - 2 * m := by
  have : NeZero d₁ := ⟨hd₁.ne'⟩
  have : NeZero d₂ := ⟨hd₂.ne'⟩
  have hL : ((d₁ * d₂ * d₃ : ℤ) - m) < (d₁ * d₂ * d₃ : ℕ) := by push_cast; omega
  rw [countAbcZ_lt_D_eq_sum_countAb hd₁ hd₂ hd₃ hL]
  have hMulD : (2 * (d₁ * d₂ : ℤ)) * ∑ c ∈ Finset.range (d₁ * d₂),
        (countAb d₁ d₂ ((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) : ℤ) =
      (d₁ * d₂ : ℤ) * ((d₁ * d₂ * d₃ : ℤ) + (d₁ + d₂ + d₃ : ℤ) - 2 * m) := by
    have hPush : (2 * (d₁ * d₂ : ℤ)) * ∑ c ∈ Finset.range (d₁ * d₂),
          (countAb d₁ d₂ ((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) : ℤ) =
        2 * ∑ c ∈ Finset.range (d₁ * d₂),
          ((countAb d₁ d₂ ((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) : ℤ) * (d₁ * d₂ : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hPush]
    have hPop : ∀ c ∈ Finset.range (d₁ * d₂),
        ((countAb d₁ d₂ ((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) : ℤ) * (d₁ * d₂ : ℤ)) =
          ((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) + (d₁ * d₂ : ℤ) -
            d₁ * ((((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) * ((d₁ : ZMod d₂)⁻¹).val : ℤ) % d₂) -
            d₂ * ((((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) * ((d₂ : ZMod d₁)⁻¹).val : ℤ) % d₁) := by
      intro c hc
      have hcLt : c ≤ d₁ * d₂ - 1 := by have := Finset.mem_range.mp hc; omega
      have hLow : -(d₁ + d₂ : ℤ) + 1 ≤ (d₁ * d₂ * d₃ : ℤ) - m - d₃ * c := by
        zify [show 1 ≤ d₁ * d₂ by nlinarith] at hcLt
        have hcLe : (d₃ : ℤ) * c ≤ d₃ * (d₁ * d₂ - 1) := by nlinarith
        nlinarith [show (m : ℤ) ≤ d₁ + d₂ + d₃ - 1 by omega]
      exact countAb_eq_popoviciu hd₁ hd₂ h12 hLow
    rw [Finset.sum_congr rfl hPop, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hPullC : ∑ c ∈ Finset.range (d₁ * d₂), (d₃ : ℤ) * (c : ℤ) =
        (d₃ : ℤ) * ∑ c ∈ Finset.range (d₁ * d₂), (c : ℤ) := (Finset.mul_sum ..).symm
    have hPull1 : ∑ c ∈ Finset.range (d₁ * d₂),
        (d₁ : ℤ) * (((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) * ((d₁ : ZMod d₂)⁻¹).val % d₂) =
        (d₁ : ℤ) * ∑ c ∈ Finset.range (d₁ * d₂),
          (((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) * ((d₁ : ZMod d₂)⁻¹).val % d₂) :=
      (Finset.mul_sum ..).symm
    have hPull2 : ∑ c ∈ Finset.range (d₁ * d₂),
        (d₂ : ℤ) * (((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) * ((d₂ : ZMod d₁)⁻¹).val % d₁) =
        (d₂ : ℤ) * ∑ c ∈ Finset.range (d₁ * d₂),
          (((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) * ((d₂ : ZMod d₁)⁻¹).val % d₁) :=
      (Finset.mul_sum ..).symm
    have hSum3 : ∑ _c ∈ Finset.range (d₁ * d₂), (d₁ * d₂ * d₃ : ℤ) =
        (d₁ * d₂ : ℤ) * (d₁ * d₂ * d₃ : ℤ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hSumM : ∑ _c ∈ Finset.range (d₁ * d₂), (m : ℤ) = (d₁ * d₂ : ℤ) * m := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hSumC : (2 : ℤ) * ∑ c ∈ Finset.range (d₁ * d₂), (c : ℤ) =
        (d₁ * d₂ : ℤ) * ((d₁ * d₂ : ℤ) - 1) := by
      have hNat : 2 * ∑ c ∈ Finset.range (d₁ * d₂), c = d₁ * d₂ * (d₁ * d₂ - 1) := by
        linarith [Finset.sum_range_id_mul_two (d₁ * d₂)]
      zify [show 1 ≤ d₁ * d₂ by nlinarith] at hNat
      simpa [Nat.cast_sum] using hNat
    have hSumConst : ∑ _c ∈ Finset.range (d₁ * d₂), (d₁ * d₂ : ℤ) =
        (d₁ * d₂ : ℤ) * (d₁ * d₂ : ℤ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hu₁Cop : (((d₁ : ZMod d₂)⁻¹).val).Coprime d₂ := by
      have hu := isUnit_zmod_of_coprime h12
      have hInv : (d₁ : ZMod d₂)⁻¹ = ((hu.unit⁻¹ : (ZMod d₂)ˣ) : ZMod d₂) :=
        ZMod.inv_eq_of_mul_eq_one d₂ (d₁ : ZMod d₂) _ (by
          calc (d₁ : ZMod d₂) * ((hu.unit⁻¹ : (ZMod d₂)ˣ) : ZMod d₂)
              = (hu.unit : ZMod d₂) * ((hu.unit⁻¹ : (ZMod d₂)ˣ) : ZMod d₂) := by
                  rw [hu.unit_spec]
            _ = ((hu.unit * hu.unit⁻¹ : (ZMod d₂)ˣ) : ZMod d₂) := rfl
            _ = 1 := by rw [mul_inv_cancel, Units.val_one])
      rw [hInv]
      exact ZMod.val_coe_unit_coprime _
    have hu₂Cop : (((d₂ : ZMod d₁)⁻¹).val).Coprime d₁ := by
      have hu := isUnit_zmod_of_coprime h12.symm
      have hInv : (d₂ : ZMod d₁)⁻¹ = ((hu.unit⁻¹ : (ZMod d₁)ˣ) : ZMod d₁) :=
        ZMod.inv_eq_of_mul_eq_one d₁ (d₂ : ZMod d₁) _ (by
          calc (d₂ : ZMod d₁) * ((hu.unit⁻¹ : (ZMod d₁)ˣ) : ZMod d₁)
              = (hu.unit : ZMod d₁) * ((hu.unit⁻¹ : (ZMod d₁)ˣ) : ZMod d₁) := by
                  rw [hu.unit_spec]
            _ = ((hu.unit * hu.unit⁻¹ : (ZMod d₁)ˣ) : ZMod d₁) := rfl
            _ = 1 := by rw [mul_inv_cancel, Units.val_one])
      rw [hInv]
      exact ZMod.val_coe_unit_coprime _
    have hSumMod2 := two_mul_sum_mod_linear_range (a := d₁) hd₂ (h23.symm.mul_left hu₁Cop)
      ((d₁ * d₂ * d₃ : ℤ) - m)
    have hSumMod1' := two_mul_sum_mod_linear_range (a := d₂) hd₁ (h13.symm.mul_left hu₂Cop)
      ((d₁ * d₂ * d₃ : ℤ) - m)
    rw [mul_comm d₂ d₁] at hSumMod1'
    rw [hPullC, hPull1, hPull2, hSum3, hSumM, hSumConst]
    linear_combination -(d₃ : ℤ) * hSumC - (d₁ : ℤ) * hSumMod2 - (d₂ : ℤ) * hSumMod1'
  have hPos : (d₁ * d₂ : ℤ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hPos (by
    push_cast
    calc (d₁ * d₂ : ℤ) * (2 * ∑ c ∈ Finset.range (d₁ * d₂),
            (countAb d₁ d₂ ((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) : ℤ))
        = (2 * (d₁ * d₂ : ℤ)) * ∑ c ∈ Finset.range (d₁ * d₂),
            (countAb d₁ d₂ ((d₁ * d₂ * d₃ : ℤ) - m - d₃ * c) : ℤ) := by ring
      _ = (d₁ * d₂ : ℤ) * ((d₁ * d₂ * d₃ : ℤ) + (d₁ + d₂ + d₃ : ℤ) - 2 * m) := hMulD)

private lemma box_residue_card {d₁ d₂ d₃ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (h23 : d₂.Coprime d₃) (h13 : d₁.Coprime d₃) (r : ℕ) :
    ((Finset.range (d₂ * d₃) ×ˢ Finset.range (d₁ * d₃) ×ˢ Finset.range (d₁ * d₂)).filter
      fun x ↦ (d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2) % (d₁ * d₂ * d₃) = r % (d₁ * d₂ * d₃)).card =
      d₁ * d₂ * d₃ := by
  set D := d₁ * d₂ * d₃
  have h12_3 : (d₁ * d₂).Coprime d₃ := h13.mul_left h23
  set Box := Finset.range (d₂ * d₃) ×ˢ Finset.range (d₁ * d₃) ×ˢ Finset.range (d₁ * d₂)
  set B12 := (Finset.range (d₂ * d₃) ×ˢ Finset.range (d₁ * d₃)).filter fun p ↦
    (d₁ * p.1 + d₂ * p.2) % d₃ = r % d₃
  have hBij : (Box.filter fun x ↦ (d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2) % D = r % D) =
      B12.image fun p ↦ (p.1, p.2,
        ZMod.val (((r : ZMod (d₁ * d₂)) - (d₁ : ZMod (d₁ * d₂)) * (p.1 : ZMod (d₁ * d₂)) -
          (d₂ : ZMod (d₁ * d₂)) * (p.2 : ZMod (d₁ * d₂))) *
          ((d₃ : ZMod (d₁ * d₂))⁻¹))) := by
    have : NeZero (d₁ * d₂) := ⟨(mul_pos hd₁ hd₂).ne'⟩
    have hd₃U := isUnit_zmod_of_coprime h12_3.symm
    ext ⟨a₀, b₀, c₀⟩
    simp only [Box, B12, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨⟨ha₀, hb₀, hc₀⟩, hMod⟩
      have hMod3 : (d₁ * a₀ + d₂ * b₀) % d₃ = r % d₃ := by
        have hdvd3 : d₃ ∣ D := ⟨d₁ * d₂, by dsimp only [D]; ring⟩
        have h1 := Nat.ModEq.of_dvd hdvd3 hMod
        change (d₁ * a₀ + d₂ * b₀ + d₃ * c₀) % d₃ = r % d₃ at h1
        rwa [Nat.add_mul_mod_self_left] at h1
      have hMod12 : (d₁ * a₀ + d₂ * b₀ + d₃ * c₀) % (d₁ * d₂) = r % (d₁ * d₂) := by
        have hdvd12 : d₁ * d₂ ∣ D := ⟨d₃, by dsimp only [D]⟩
        exact Nat.ModEq.of_dvd hdvd12 hMod
      have hZ : (c₀ : ZMod (d₁ * d₂)) =
          ((r : ZMod (d₁ * d₂)) - (d₁ : ZMod (d₁ * d₂)) * (a₀ : ZMod (d₁ * d₂)) -
            (d₂ : ZMod (d₁ * d₂)) * (b₀ : ZMod (d₁ * d₂))) * ((d₃ : ZMod (d₁ * d₂))⁻¹) := by
        have hZ0 : (d₁ : ZMod (d₁ * d₂)) * (a₀ : ZMod (d₁ * d₂)) +
            (d₂ : ZMod (d₁ * d₂)) * (b₀ : ZMod (d₁ * d₂)) +
            (d₃ : ZMod (d₁ * d₂)) * (c₀ : ZMod (d₁ * d₂)) = (r : ZMod (d₁ * d₂)) := by
          simpa [Nat.cast_add, Nat.cast_mul] using
            (ZMod.natCast_eq_natCast_iff _ _ (d₁ * d₂)).mpr hMod12
        linear_combination (d₃ : ZMod (d₁ * d₂))⁻¹ * hZ0 -
          (c₀ : ZMod (d₁ * d₂)) * (ZMod.mul_inv_of_unit _ hd₃U)
      have hc₀Eq : ZMod.val (((r : ZMod (d₁ * d₂)) -
          (d₁ : ZMod (d₁ * d₂)) * (a₀ : ZMod (d₁ * d₂)) -
          (d₂ : ZMod (d₁ * d₂)) * (b₀ : ZMod (d₁ * d₂))) * ((d₃ : ZMod (d₁ * d₂))⁻¹)) = c₀ := by
        rw [← hZ, ZMod.val_natCast_of_lt hc₀]
      exact ⟨(a₀, b₀), ⟨⟨ha₀, hb₀⟩, hMod3⟩, rfl, rfl, hc₀Eq⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hMod3⟩, rfl, rfl, rfl⟩
      refine ⟨⟨ha, hb, ZMod.val_lt _⟩, ?_⟩
      set c₀ := ZMod.val (((r : ZMod (d₁ * d₂)) -
        (d₁ : ZMod (d₁ * d₂)) * (a : ZMod (d₁ * d₂)) -
        (d₂ : ZMod (d₁ * d₂)) * (b : ZMod (d₁ * d₂))) * ((d₃ : ZMod (d₁ * d₂))⁻¹))
      have hMod12 : (d₁ * a + d₂ * b + d₃ * c₀) % (d₁ * d₂) = r % (d₁ * d₂) := by
        change (d₁ * a + d₂ * b + d₃ * c₀) ≡ r [MOD d₁ * d₂]
        rw [← ZMod.natCast_eq_natCast_iff]; push_cast
        dsimp only [c₀]; rw [ZMod.natCast_zmod_val]
        linear_combination ((r : ZMod (d₁ * d₂)) - (d₁ : ZMod (d₁ * d₂)) * (a : ZMod (d₁ * d₂)) -
          (d₂ : ZMod (d₁ * d₂)) * (b : ZMod (d₁ * d₂))) * (ZMod.mul_inv_of_unit _ hd₃U)
      have hMod3' : (d₁ * a + d₂ * b + d₃ * c₀) % d₃ = r % d₃ := by
        rw [Nat.add_mul_mod_self_left, hMod3]
      exact (Nat.modEq_and_modEq_iff_modEq_mul h12_3).mp ⟨hMod12, hMod3'⟩
  have hInjB12 : Set.InjOn (fun p : ℕ × ℕ ↦ (p.1, p.2,
      ZMod.val (((r : ZMod (d₁ * d₂)) - (d₁ : ZMod (d₁ * d₂)) * (p.1 : ZMod (d₁ * d₂)) -
        (d₂ : ZMod (d₁ * d₂)) * (p.2 : ZMod (d₁ * d₂))) * ((d₃ : ZMod (d₁ * d₂))⁻¹))))
      (B12 : Set (ℕ × ℕ)) := fun x _ y _ hxy ↦ by
    obtain ⟨h1, h23⟩ := Prod.ext_iff.mp hxy
    obtain ⟨h2, _⟩ := Prod.ext_iff.mp h23
    exact Prod.ext h1 h2
  rw [hBij, Finset.card_image_of_injOn hInjB12]
  have hB12Split : B12 = (Finset.range (d₂ * d₃)).biUnion fun a ↦
      ((Finset.range (d₁ * d₃)).filter fun b ↦ (d₁ * a + d₂ * b) % d₃ = r % d₃).image
        fun b ↦ (a, b) := by
    ext ⟨a, b⟩
    simp [B12, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image, Prod.ext_iff]
    tauto
  have hB12Disj : Set.PairwiseDisjoint (Finset.range (d₂ * d₃) : Set ℕ) fun a ↦
      ((Finset.range (d₁ * d₃)).filter fun b ↦ (d₁ * a + d₂ * b) % d₃ = r % d₃).image
        fun b ↦ (a, b) := by
    intro a₁ _ a₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨b₂, _, hEq⟩ := Finset.mem_image.mp hx₂
    exact hne (congrArg Prod.fst hEq).symm
  rw [hB12Split, Finset.card_biUnion hB12Disj]
  have hInnerCard : ∀ a ∈ Finset.range (d₂ * d₃),
      (((Finset.range (d₁ * d₃)).filter fun b ↦ (d₁ * a + d₂ * b) % d₃ = r % d₃).image
        fun b ↦ (a, b)).card = d₁ := by
    intro a _
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2]
    have : NeZero d₃ := ⟨hd₃.ne'⟩
    have hd₂U := isUnit_zmod_of_coprime h23
    set b₀ : ℕ := ZMod.val (((r : ZMod d₃) - (d₁ : ZMod d₃) * (a : ZMod d₃)) *
      (d₂ : ZMod d₃)⁻¹)
    have hFilter : (Finset.range (d₁ * d₃)).filter (fun b ↦ (d₁ * a + d₂ * b) % d₃ = r % d₃) =
        (Finset.range d₁).image fun q ↦ q * d₃ + b₀ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hb, hMod⟩
        have hbMod : b % d₃ = b₀ := by
          have hZ : (b % d₃ : ZMod d₃) = (b₀ : ZMod d₃) := by
            rw [ZMod.natCast_mod, show (b₀ : ZMod d₃) =
              ((r : ZMod d₃) - (d₁ : ZMod d₃) * (a : ZMod d₃)) * (d₂ : ZMod d₃)⁻¹ from
                ZMod.natCast_zmod_val _]
            have hZ0 : (d₁ : ZMod d₃) * (a : ZMod d₃) + (d₂ : ZMod d₃) * (b : ZMod d₃) =
                (r : ZMod d₃) := by
              simpa [Nat.cast_add, Nat.cast_mul] using
                (ZMod.natCast_eq_natCast_iff _ _ d₃).mpr hMod
            linear_combination (d₂ : ZMod d₃)⁻¹ * hZ0 -
              (b : ZMod d₃) * (ZMod.mul_inv_of_unit _ hd₂U)
          have hVal := congrArg ZMod.val hZ
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hd₃),
            ZMod.val_natCast_of_lt (ZMod.val_lt _)] at hVal
        exact ⟨b / d₃, Nat.div_lt_of_lt_mul (by linarith),
          by rw [← hbMod, mul_comm, Nat.div_add_mod]⟩
      · rintro ⟨q, hq, rfl⟩
        have hb₀Lt : b₀ < d₃ := ZMod.val_lt _
        refine ⟨by nlinarith, ?_⟩
        change (d₁ * a + d₂ * (q * d₃ + b₀)) ≡ r [MOD d₃]
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast; rw [ZMod.natCast_zmod_val, CharP.cast_eq_zero (ZMod d₃) d₃, mul_zero, zero_add]
        linear_combination ((r : ZMod d₃) - (d₁ : ZMod d₃) * (a : ZMod d₃)) *
          (ZMod.mul_inv_of_unit _ hd₂U)
    rw [hFilter, Finset.card_image_of_injective _ fun q₁ q₂ hq ↦
        Nat.eq_of_mul_eq_mul_right hd₃ (Nat.add_right_cancel hq),
      Finset.card_range]
  rw [Finset.sum_congr rfl hInnerCard, Finset.sum_const, Finset.card_range, smul_eq_mul]
  dsimp only [D]; ring

private lemma box_sum_le {d₁ d₂ d₃ x₀ y₀ z₀ : ℕ}
    (hMem : (x₀, y₀, z₀) ∈ Finset.range (d₂ * d₃) ×ˢ Finset.range (d₁ * d₃) ×ˢ
      Finset.range (d₁ * d₂)) :
    d₁ * x₀ + d₂ * y₀ + d₃ * z₀ ≤ 3 * (d₁ * d₂ * d₃) - (d₁ + d₂ + d₃) := by
  simp only [Finset.mem_product, Finset.mem_range] at hMem
  have h1 : d₁ * x₀ + d₁ ≤ d₁ * d₂ * d₃ := by
    calc d₁ * x₀ + d₁ = d₁ * (x₀ + 1) := by ring
      _ ≤ d₁ * (d₂ * d₃) := Nat.mul_le_mul_left d₁ hMem.1
      _ = d₁ * d₂ * d₃ := by ring
  have h2 : d₂ * y₀ + d₂ ≤ d₁ * d₂ * d₃ := by
    calc d₂ * y₀ + d₂ = d₂ * (y₀ + 1) := by ring
      _ ≤ d₂ * (d₁ * d₃) := Nat.mul_le_mul_left d₂ hMem.2.1
      _ = d₁ * d₂ * d₃ := by ring
  have h3 : d₃ * z₀ + d₃ ≤ d₁ * d₂ * d₃ := by
    calc d₃ * z₀ + d₃ = d₃ * (z₀ + 1) := by ring
      _ ≤ d₃ * (d₁ * d₂) := Nat.mul_le_mul_left d₃ hMem.2.2
      _ = d₁ * d₂ * d₃ := by ring
  omega

private lemma countAbc_mul_sub_decomp {d₁ d₂ d₃ Q m : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hQ : 1 ≤ Q) (hm1 : 1 ≤ m) (hQdm : m ≤ Q * (d₁ * d₂ * d₃))
    (hmBound : m ≤ d₁ + d₂ + d₃ - 1) :
    let Box := Finset.range (d₂ * d₃) ×ˢ Finset.range (d₁ * d₃) ×ˢ Finset.range (d₁ * d₂)
    let T1 := Box.filter fun x ↦ d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = d₁ * d₂ * d₃ - m
    let T2 := Box.filter fun x ↦ d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = 2 * (d₁ * d₂ * d₃) - m
    countAbc d₁ d₂ d₃ (Q * (d₁ * d₂ * d₃) - m) =
      (if m ≤ d₁ * d₂ * d₃ then (Q + 1).choose 2 * T1.card else 0) + Q.choose 2 * T2.card := by
  set D := d₁ * d₂ * d₃
  have hDPos : 0 < D := mul_pos (mul_pos hd₁ hd₂) hd₃
  set N := Q * D - m
  set Box := Finset.range (d₂ * d₃) ×ˢ Finset.range (d₁ * d₃) ×ˢ Finset.range (d₁ * d₂)
  set T1 := Box.filter fun x ↦ d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = D - m
  set T2 := Box.filter fun x ↦ d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = 2 * D - m
  set S := (Finset.range (N / d₁ + 1) ×ˢ Finset.range (N / d₂ + 1) ×ˢ
    Finset.range (N / d₃ + 1)).filter fun t ↦ d₁ * t.1 + d₂ * t.2.1 + d₃ * t.2.2 = N
  let lift : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ := fun p ↦
    (p.1.1 * (d₂ * d₃) + p.2.1, p.1.2.1 * (d₁ * d₃) + p.2.2.1, p.1.2.2 * (d₁ * d₂) + p.2.2.2)
  let A1 : Finset (ℕ × ℕ × ℕ) :=
    if m ≤ D then (sumEqTriples (Q - 1) ×ˢ T1).image lift else ∅
  let A2 : Finset (ℕ × ℕ × ℕ) :=
    if 2 ≤ Q then (sumEqTriples (Q - 2) ×ˢ T2).image lift else ∅
  have hS_part : S = A1 ∪ A2 := by
    ext ⟨a, b, c⟩
    rw [Finset.mem_union]
    constructor
    · intro hMemS
      have hFilter := Finset.mem_filter.mp hMemS
      have hSum : d₁ * a + d₂ * b + d₃ * c = N := hFilter.2
      set a' := a / (d₂ * d₃); set a₀ := a % (d₂ * d₃)
      set b' := b / (d₁ * d₃); set b₀ := b % (d₁ * d₃)
      set c' := c / (d₁ * d₂); set c₀ := c % (d₁ * d₂)
      have ha₀ : a₀ < d₂ * d₃ := Nat.mod_lt _ (mul_pos hd₂ hd₃)
      have hb₀ : b₀ < d₁ * d₃ := Nat.mod_lt _ (mul_pos hd₁ hd₃)
      have hc₀ : c₀ < d₁ * d₂ := Nat.mod_lt _ (mul_pos hd₁ hd₂)
      have haEq : a' * (d₂ * d₃) + a₀ = a := by rw [mul_comm, Nat.div_add_mod]
      have hbEq : b' * (d₁ * d₃) + b₀ = b := by rw [mul_comm, Nat.div_add_mod]
      have hcEq : c' * (d₁ * d₂) + c₀ = c := by rw [mul_comm, Nat.div_add_mod]
      have hTot : D * (a' + b' + c') + (d₁ * a₀ + d₂ * b₀ + d₃ * c₀) = Q * D - m := by
        dsimp only [D]
        calc d₁ * d₂ * d₃ * (a' + b' + c') + (d₁ * a₀ + d₂ * b₀ + d₃ * c₀)
            = d₁ * (a' * (d₂ * d₃) + a₀) + d₂ * (b' * (d₁ * d₃) + b₀) +
              d₃ * (c' * (d₁ * d₂) + c₀) := by ring
          _ = N := by rw [haEq, hbEq, hcEq]; exact hSum
          _ = Q * (d₁ * d₂ * d₃) - m := rfl
      have hMemBox : (a₀, b₀, c₀) ∈ Box := Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ha₀, Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hb₀, Finset.mem_range.mpr hc₀⟩⟩
      have hBound0 : d₁ * a₀ + d₂ * b₀ + d₃ * c₀ ≤ 3 * D - (d₁ + d₂ + d₃) := box_sum_le hMemBox
      have hQSum : D * (a' + b' + c') + (d₁ * a₀ + d₂ * b₀ + d₃ * c₀ + m) = D * Q := by
        rw [mul_comm D Q]; omega
      have hLeMul : D * (a' + b' + c') ≤ D * Q := by omega
      have hLe : a' + b' + c' ≤ Q := Nat.le_of_mul_le_mul_left hLeMul hDPos
      have hDvd : D ∣ d₁ * a₀ + d₂ * b₀ + d₃ * c₀ + m :=
        ⟨Q - (a' + b' + c'), by rw [Nat.mul_sub_left_distrib]; omega⟩
      obtain ⟨k, hk⟩ := hDvd
      have hkPos : 1 ≤ k := by
        by_contra hlt; have : k = 0 := by omega
        subst this; omega
      have hLeSum : d₁ + d₂ + d₃ ≤ 3 * D := by
        have h1 : d₁ ≤ D := by
          dsimp only [D]; rw [mul_assoc]; exact Nat.le_mul_of_pos_right d₁ (mul_pos hd₂ hd₃)
        have h2 : d₂ ≤ D := by
          dsimp only [D]; rw [mul_right_comm, mul_comm (d₁ * d₃)]
          exact Nat.le_mul_of_pos_right d₂ (mul_pos hd₁ hd₃)
        have h3 : d₃ ≤ D := by dsimp only [D]; exact Nat.le_mul_of_pos_left d₃ (mul_pos hd₁ hd₂)
        omega
      have hkLt3 : k < 3 := by
        have h3D : d₁ * a₀ + d₂ * b₀ + d₃ * c₀ + m < D * 3 := by
          have : m ≤ d₁ + d₂ + d₃ - 1 := hmBound
          omega
        exact Nat.lt_of_mul_lt_mul_left (by omega : D * k < D * 3)
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · left
        rw [mul_one] at hk
        have hmD : m ≤ D := by omega
        have hMul : D * (a' + b' + c' + 1) = D * Q := by linarith [hk, hQSum]
        have hEq1 := Nat.eq_of_mul_eq_mul_left hDPos hMul
        have hS1 : a' + b' + c' = Q - 1 := by omega
        have hT1 : (a₀, b₀, c₀) ∈ T1 := by
          dsimp only [T1]; rw [Finset.mem_filter]; exact ⟨hMemBox, by dsimp only; omega⟩
        dsimp only [A1]; split_ifs
        rw [Finset.mem_image]
        exact ⟨((a', b', c'), (a₀, b₀, c₀)), Finset.mem_product.mpr ⟨mem_sumEqTriples.mpr hS1, hT1⟩,
          by ext <;> simp [lift, haEq, hbEq, hcEq]⟩
      · right
        rw [mul_comm D 2] at hk
        have hMul : D * (a' + b' + c' + 2) = D * Q := by linarith [hk, hQSum]
        have hEq2 : a' + b' + c' + 2 = Q := Nat.eq_of_mul_eq_mul_left hDPos hMul
        have hQ2 : 2 ≤ Q := hEq2 ▸ Nat.le_add_left 2 (a' + b' + c')
        have hS2 : a' + b' + c' = Q - 2 := by rw [← hEq2]; omega
        have hT2 : (a₀, b₀, c₀) ∈ T2 := by
          dsimp only [T2]; rw [Finset.mem_filter]; exact ⟨hMemBox, by dsimp only; omega⟩
        dsimp only [A2]; split_ifs
        rw [Finset.mem_image]
        exact ⟨((a', b', c'), (a₀, b₀, c₀)), Finset.mem_product.mpr ⟨mem_sumEqTriples.mpr hS2, hT2⟩,
          by ext <;> simp [lift, haEq, hbEq, hcEq]⟩
    · intro h
      have hSum : d₁ * a + d₂ * b + d₃ * c = N := by
        rcases h with h1 | h2
        · dsimp only [A1] at h1
          split_ifs at h1 with hmD
          · obtain ⟨⟨⟨a', b', c'⟩, ⟨a₀, b₀, c₀⟩⟩, hMem, hEq⟩ := Finset.mem_image.mp h1
            obtain ⟨hA, hT⟩ := Finset.mem_product.mp hMem
            have hS1 := mem_sumEqTriples.mp hA
            have hT1 := (Finset.mem_filter.mp hT).2
            obtain ⟨rfl, ebc⟩ := Prod.ext_iff.mp hEq
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ebc
            dsimp only [lift] at hT1 ⊢
            have hQD : (Q - 1) * D + D = Q * D := by zify [hQ]; ring
            have hAddSub : (Q - 1) * D + (D - m) = Q * D - m := by
              rw [← Nat.add_sub_assoc hmD, hQD]
            calc d₁ * (a' * (d₂ * d₃) + a₀) + d₂ * (b' * (d₁ * d₃) + b₀) +
                  d₃ * (c' * (d₁ * d₂) + c₀)
                = (a' + b' + c') * D + (d₁ * a₀ + d₂ * b₀ + d₃ * c₀) := by dsimp only [D]; ring
              _ = (Q - 1) * D + (D - m) := by rw [hS1, hT1]
              _ = N := hAddSub
          · simp at h1
        · dsimp only [A2] at h2
          split_ifs at h2 with hQ2
          · obtain ⟨⟨⟨a', b', c'⟩, ⟨a₀, b₀, c₀⟩⟩, hMem, hEq⟩ := Finset.mem_image.mp h2
            obtain ⟨hA, hT⟩ := Finset.mem_product.mp hMem
            have hS2 := mem_sumEqTriples.mp hA
            have hT2 := (Finset.mem_filter.mp hT).2
            obtain ⟨rfl, ebc⟩ := Prod.ext_iff.mp hEq
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ebc
            dsimp only [lift] at hT2 ⊢
            have hQD : (Q - 2) * D + 2 * D = Q * D := by zify [hQ2]; ring
            have hm2D : m ≤ 2 * D := by
              have h1 : (d₁ * d₂ - 1 : ℤ) * (d₃ - 1) + (d₁ - 1) * (d₂ - 1) ≥ 0 := by
                have : (1 : ℤ) ≤ d₁ * d₂ := by nlinarith
                nlinarith
              have h2 : (d₁ + d₂ + d₃ - 1 : ℤ) ≤ (d₁ * d₂ * d₃ : ℕ) + 1 := by
                push_cast; linarith
              have hmZ : (m : ℤ) ≤ d₁ + d₂ + d₃ - 1 := by
                zify [show 1 ≤ d₁ + d₂ + d₃ by omega] at hmBound; exact hmBound
              have hD1Z : (1 : ℤ) ≤ (d₁ * d₂ * d₃ : ℕ) := by exact_mod_cast hDPos
              have h3 : (m : ℤ) ≤ 2 * (d₁ * d₂ * d₃ : ℕ) := by linarith
              exact_mod_cast h3
            have hAddSub : (Q - 2) * D + (2 * D - m) = Q * D - m := by
              rw [← Nat.add_sub_assoc hm2D, hQD]
            calc d₁ * (a' * (d₂ * d₃) + a₀) + d₂ * (b' * (d₁ * d₃) + b₀) +
                  d₃ * (c' * (d₁ * d₂) + c₀)
                = (a' + b' + c') * D + (d₁ * a₀ + d₂ * b₀ + d₃ * c₀) := by dsimp only [D]; ring
              _ = (Q - 2) * D + (2 * D - m) := by rw [hS2, hT2]
              _ = N := hAddSub
          · simp at h2
      have haN : a < N / d₁ + 1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₁).mpr
        (by rw [mul_comm]; omega))
      have hbN : b < N / d₂ + 1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₂).mpr
        (by rw [mul_comm]; omega))
      have hcN : c < N / d₃ + 1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₃).mpr
        (by rw [mul_comm]; omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr haN,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hbN, Finset.mem_range.mpr hcN⟩⟩, hSum⟩
  have hDisjS : Disjoint A1 A2 := by
    dsimp only [A1, A2]
    split_ifs with hmD hQ2
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      obtain ⟨⟨a₁, x₁⟩, hx₁, hEq1⟩ := Finset.mem_image.mp ht1
      obtain ⟨⟨a₂, x₂⟩, hx₂, hEq2⟩ := Finset.mem_image.mp ht2
      rw [Finset.mem_product] at hx₁ hx₂
      dsimp only at hx₁ hx₂
      have hx₁B := (Finset.mem_filter.mp hx₁.2).1
      have hx₂B := (Finset.mem_filter.mp hx₂.2).1
      have he1 := (Finset.mem_filter.mp hx₁.2).2
      have he2 := (Finset.mem_filter.mp hx₂.2).2
      simp only [Box, Finset.mem_product, Finset.mem_range] at hx₁B hx₂B
      have h1 : t.1 % (d₂ * d₃) = x₁.1 := by
        have := congrArg (· % (d₂ * d₃)) (Prod.ext_iff.mp hEq1).1
        simpa [lift, add_comm (a₁.1 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx₁B.1]
          using this.symm
      have h2 : t.1 % (d₂ * d₃) = x₂.1 := by
        have := congrArg (· % (d₂ * d₃)) (Prod.ext_iff.mp hEq2).1
        simpa [lift, add_comm (a₂.1 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx₂B.1]
          using this.symm
      have h3 : t.2.1 % (d₁ * d₃) = x₁.2.1 := by
        have := congrArg (· % (d₁ * d₃)) (Prod.ext_iff.mp (Prod.ext_iff.mp hEq1).2).1
        simpa [lift, add_comm (a₁.2.1 * _), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hx₁B.2.1] using this.symm
      have h4 : t.2.1 % (d₁ * d₃) = x₂.2.1 := by
        have := congrArg (· % (d₁ * d₃)) (Prod.ext_iff.mp (Prod.ext_iff.mp hEq2).2).1
        simpa [lift, add_comm (a₂.2.1 * _), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hx₂B.2.1] using this.symm
      have h5 : t.2.2 % (d₁ * d₂) = x₁.2.2 := by
        have := congrArg (· % (d₁ * d₂)) (Prod.ext_iff.mp (Prod.ext_iff.mp hEq1).2).2
        simpa [lift, add_comm (a₁.2.2 * _), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hx₁B.2.2] using this.symm
      have h6 : t.2.2 % (d₁ * d₂) = x₂.2.2 := by
        have := congrArg (· % (d₁ * d₂)) (Prod.ext_iff.mp (Prod.ext_iff.mp hEq2).2).2
        simpa [lift, add_comm (a₂.2.2 * _), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hx₂B.2.2] using this.symm
      rw [h1.symm.trans h2, h3.symm.trans h4, h5.symm.trans h6] at he1; omega
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  have hInjBox : ∀ T : Finset (ℕ × ℕ × ℕ), (∀ x ∈ T, x ∈ Box) → ∀ m₀ : ℕ,
      Set.InjOn lift (sumEqTriples m₀ ×ˢ T : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) := by
    intro T hTB m₀ p₁ hp₁ p₂ hp₂ hEq
    have hp₁B := hTB _ (Finset.mem_product.mp hp₁).2
    have hp₂B := hTB _ (Finset.mem_product.mp hp₂).2
    simp only [Box, Finset.mem_product, Finset.mem_range] at hp₁B hp₂B
    obtain ⟨e1, e23⟩ := Prod.ext_iff.mp hEq
    obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e23
    have hr1 : p₁.2.1 = p₂.2.1 := by
      have := congrArg (· % (d₂ * d₃)) e1
      simpa [lift, add_comm (p₁.1.1 * _), add_comm (p₂.1.1 * _), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hp₁B.1, Nat.mod_eq_of_lt hp₂B.1] using this
    have hr2 : p₁.2.2.1 = p₂.2.2.1 := by
      have := congrArg (· % (d₁ * d₃)) e2
      simpa [lift, add_comm (p₁.1.2.1 * _), add_comm (p₂.1.2.1 * _), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hp₁B.2.1, Nat.mod_eq_of_lt hp₂B.2.1] using this
    have hr3 : p₁.2.2.2 = p₂.2.2.2 := by
      have := congrArg (· % (d₁ * d₂)) e3
      simpa [lift, add_comm (p₁.1.2.2 * _), add_comm (p₂.1.2.2 * _), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hp₁B.2.2, Nat.mod_eq_of_lt hp₂B.2.2] using this
    dsimp only [lift] at e1 e2 e3
    have hq1 : p₁.1.1 = p₂.1.1 := Nat.eq_of_mul_eq_mul_right (mul_pos hd₂ hd₃) (by omega)
    have hq2 : p₁.1.2.1 = p₂.1.2.1 := Nat.eq_of_mul_eq_mul_right (mul_pos hd₁ hd₃) (by omega)
    have hq3 : p₁.1.2.2 = p₂.1.2.2 := Nat.eq_of_mul_eq_mul_right (mul_pos hd₁ hd₂) (by omega)
    exact Prod.ext (Prod.ext hq1 (Prod.ext hq2 hq3)) (Prod.ext hr1 (Prod.ext hr2 hr3))
  have hChoose : ∀ k : ℕ, (sumEqTriples k).card = (k + 2).choose 2 := fun k ↦ by
    have h2 := two_mul_card_sumEqTriples k
    have hCh := Nat.choose_two_right (k + 2)
    rw [show k + 2 - 1 = k + 1 by omega] at hCh
    have hMul : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
      rw [hCh, mul_comm (k + 2)]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have hEq : 2 * (sumEqTriples k).card = 2 * (k + 2).choose 2 := by
      rw [h2, hMul, mul_comm (k + 1)]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hEq
  rw [countAbc, show (Finset.range (N / d₁ + 1) ×ˢ Finset.range (N / d₂ + 1) ×ˢ
      Finset.range (N / d₃ + 1)).filter (fun t ↦ d₁ * t.1 + d₂ * t.2.1 + d₃ * t.2.2 = N) =
      S from rfl, hS_part, Finset.card_union_of_disjoint hDisjS]
  congr 1
  · dsimp only [A1]; split_ifs with hmD
    · rw [Finset.card_image_of_injOn (hInjBox T1 (fun _ hx' ↦
          (Finset.mem_filter.mp hx').1) (Q - 1)),
        Finset.card_product, hChoose (Q - 1), show Q - 1 + 2 = Q + 1 by omega]
    · rfl
  · dsimp only [A2]; split_ifs with hQ2
    · rw [Finset.card_image_of_injOn (hInjBox T2 (fun _ hx' ↦
          (Finset.mem_filter.mp hx').1) (Q - 2)),
        Finset.card_product, hChoose (Q - 2), show Q - 2 + 2 = Q by omega]
    · have hQ1 : Q = 1 := by omega
      subst hQ1; simp

/-- Multiple decomposition formula for `countAbcZ` at $Q d_1 d_2 d_3 - m$ with $Q \ge 1$ and
$1 \le m \le d_1 + d_2 + d_3 - 1$:
$$\mathrm{countAbcZ}(d_1, d_2, d_3, Q d_1 d_2 d_3 - m) =
  \binom{Q}{2} d_1 d_2 d_3 + Q\,\mathrm{countAbcZ}(d_1, d_2, d_3, d_1 d_2 d_3 - m).$$ -/
theorem countAbcZ_mul_sub_eq {d₁ d₂ d₃ Q m : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (h23 : d₂.Coprime d₃) (h13 : d₁.Coprime d₃)
    (hQ : 1 ≤ Q) (hm1 : 1 ≤ m) (hmLt : m ≤ d₁ + d₂ + d₃ - 1) :
    (countAbcZ d₁ d₂ d₃ ((Q * (d₁ * d₂ * d₃) : ℤ) - m) : ℤ) =
      (Q.choose 2 : ℤ) * (d₁ * d₂ * d₃ : ℤ) +
        (Q : ℤ) * (countAbcZ d₁ d₂ d₃ ((d₁ * d₂ * d₃ : ℤ) - m) : ℤ) := by
  set D := d₁ * d₂ * d₃
  have hDPos : 0 < D := mul_pos (mul_pos hd₁ hd₂) hd₃
  have hD1 : (d₁ + d₂ + d₃ - 2 : ℤ) ≤ D := by
    have : (d₁ * d₂ - 1 : ℤ) * (d₃ - 1) + (d₁ - 1) * (d₂ - 1) ≥ 0 := by
      have : (1 : ℤ) ≤ d₁ * d₂ := by nlinarith
      nlinarith
    dsimp only [D]; push_cast; linarith
  by_cases hNegN : (Q * (D : ℤ) - m) < 0
  · have hQ1 : Q = 1 := by
      have : (m : ℤ) ≤ D + 1 := by omega
      nlinarith
    subst hQ1
    have hmEq : m = D + 1 := by omega
    rw [hmEq]
    have h1 : countAbcZ d₁ d₂ d₃ ((1 : ℕ) * (d₁ * d₂ * d₃ : ℤ) - ((d₁ * d₂ * d₃ + 1 : ℕ) : ℤ)) =
        0 := by
      rw [countAbcZ]; split_ifs with hlt
      · rfl
      · exfalso; apply hlt; push_cast; linarith
    have h2 : countAbcZ d₁ d₂ d₃ ((d₁ * d₂ * d₃ : ℤ) - ((d₁ * d₂ * d₃ + 1 : ℕ) : ℤ)) = 0 := by
      rw [countAbcZ]; split_ifs with hlt
      · rfl
      · exfalso; apply hlt; push_cast; linarith
    dsimp only [D]; rw [h1, h2]; simp
  push Not at hNegN
  have hQdmNat : m ≤ Q * D := by exact_mod_cast show (m : ℤ) ≤ Q * D by omega
  set N := Q * D - m
  have hNInt : (Q * (D : ℤ) - m) = (N : ℤ) := by omega
  rw [show (Q : ℤ) * (d₁ * d₂ * d₃ : ℤ) - m = (N : ℤ) from hNInt, countAbcZ]
  split_ifs
  · omega
  rw [Int.toNat_natCast]
  set Box := Finset.range (d₂ * d₃) ×ˢ Finset.range (d₁ * d₃) ×ˢ Finset.range (d₁ * d₂)
  set T1 := Box.filter fun x ↦ d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = D - m
  set T2 := Box.filter fun x ↦ d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = 2 * D - m
  have hModSplit : (Box.filter fun x ↦ (d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2) % D = N % D) =
      (if m ≤ D then T1 else ∅) ∪ T2 := by
    ext ⟨a₀, b₀, c₀⟩
    rw [Finset.mem_union]
    constructor
    · intro hMemMod
      obtain ⟨hMem, hMod⟩ := Finset.mem_filter.mp hMemMod
      dsimp only at hMod
      have hU := box_sum_le hMem
      have hDvd : D ∣ d₁ * a₀ + d₂ * b₀ + d₃ * c₀ + m := by
        rw [← ZMod.natCast_eq_zero_iff]
        have hZ : ((d₁ * a₀ + d₂ * b₀ + d₃ * c₀ : ℕ) : ZMod D) = (N : ZMod D) :=
          (ZMod.natCast_eq_natCast_iff _ _ D).mpr hMod
        rw [Nat.cast_add, hZ]
        have hN : (N : ZMod D) + (m : ZMod D) = ((N + m : ℕ) : ZMod D) := by push_cast; rfl
        rw [hN, show N + m = Q * D by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      obtain ⟨k, hk⟩ := hDvd
      have hkPos : 1 ≤ k := by
        by_contra hlt; have : k = 0 := by omega
        subst this; omega
      have hkLt3 : k < 3 := by
        by_contra hlt; have : 3 ≤ k := by omega
        have : D * 3 ≤ D * k := Nat.mul_le_mul_left D this
        have h3D : d₁ * a₀ + d₂ * b₀ + d₃ * c₀ + m ≤ D * 3 - 1 := by rw [mul_comm D 3]; omega
        omega
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · left; rw [mul_one] at hk
        split_ifs with hmD
        · dsimp only [T1]; rw [Finset.mem_filter]; exact ⟨hMem, by dsimp only; omega⟩
        · exfalso; omega
      · right; rw [mul_comm D 2] at hk
        dsimp only [T2]; rw [Finset.mem_filter]; exact ⟨hMem, by dsimp only; omega⟩
    · rintro (h1 | h2)
      · split_ifs at h1 with hmD
        · obtain ⟨hMem, hEq⟩ := Finset.mem_filter.mp h1
          dsimp only at hEq
          refine Finset.mem_filter.mpr ⟨hMem, ?_⟩
          rw [hEq]
          have hQD : (Q - 1) * D + D = Q * D := by zify [hQ]; ring
          have hEqN : N = (Q - 1) * D + (D - m) := by dsimp only [N]; omega
          rw [hEqN, add_comm ((Q - 1) * D), Nat.add_mul_mod_self_right]
        · simp at h1
      · obtain ⟨hMem, hEq⟩ := Finset.mem_filter.mp h2
        dsimp only at hEq
        refine Finset.mem_filter.mpr ⟨hMem, ?_⟩
        rw [hEq]
        have hEq2 : (2 * D - m) % D = N % D := by
          have hZ : ((2 * D - m : ℕ) : ZMod D) = (N : ZMod D) := by
            have hL : 2 * D - m + m = 2 * D := by omega
            have h1 := congrArg (fun x : ℕ ↦ (x : ZMod D)) hL
            have h2 := congrArg (fun x : ℕ ↦ (x : ZMod D)) (show N + m = Q * D by omega)
            push_cast at h1 h2
            rw [ZMod.natCast_self, mul_zero] at h1 h2
            linear_combination h1 - h2
          exact (ZMod.natCast_eq_natCast_iff _ _ D).mp hZ
        exact hEq2
  have hTDisj : Disjoint (if m ≤ D then T1 else ∅) T2 := by
    split_ifs
    · rw [Finset.disjoint_left]; intro x h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    · exact Finset.disjoint_empty_left _
  have hT1Card : (if m ≤ D then T1.card else 0) = countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) := by
    split_ifs with hmD
    · rw [countAbcZ, ite_eq_right (fun h ↦ absurd h (by omega)),
        show ((D : ℤ) - m).toNat = D - m by omega]
      congr 1; ext ⟨a₀, b₀, c₀⟩
      simp only [T1, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨_, hEq⟩
        have ha : a₀ ≤ (D - m) / d₁ := (Nat.le_div_iff_mul_le hd₁).mpr (by rw [mul_comm]; omega)
        have hb : b₀ ≤ (D - m) / d₂ := (Nat.le_div_iff_mul_le hd₂).mpr (by rw [mul_comm]; omega)
        have hc : c₀ ≤ (D - m) / d₃ := (Nat.le_div_iff_mul_le hd₃).mpr (by rw [mul_comm]; omega)
        exact ⟨⟨by omega, by omega, by omega⟩, hEq⟩
      · rintro ⟨_, hEq⟩
        have h1 : d₁ * a₀ < d₁ * (d₂ * d₃) := by
          have : d₁ * a₀ ≤ D - m := by omega
          dsimp only [D] at this; rw [← mul_assoc]; omega
        have h2 : d₂ * b₀ < d₂ * (d₁ * d₃) := by
          have : d₂ * b₀ ≤ D - m := by omega
          dsimp only [D] at this
          calc d₂ * b₀ ≤ d₁ * d₂ * d₃ - m := this
            _ < d₁ * d₂ * d₃ := by omega
            _ = d₂ * (d₁ * d₃) := by ring
        have h3 : d₃ * c₀ < d₃ * (d₁ * d₂) := by
          have : d₃ * c₀ ≤ D - m := by omega
          dsimp only [D] at this
          calc d₃ * c₀ ≤ d₁ * d₂ * d₃ - m := this
            _ < d₁ * d₂ * d₃ := by omega
            _ = d₃ * (d₁ * d₂) := by ring
        exact ⟨⟨Nat.lt_of_mul_lt_mul_left h1, Nat.lt_of_mul_lt_mul_left h2,
          Nat.lt_of_mul_lt_mul_left h3⟩, hEq⟩
    · rw [countAbcZ]; split_ifs
      · rfl
      · omega
  have hT12Sum : countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) + T2.card = D := by
    rw [← hT1Card]
    have hEqC : (if m ≤ D then T1.card else 0) + T2.card =
        ((if m ≤ D then T1 else ∅) ∪ T2).card := by
      rw [Finset.card_union_of_disjoint hTDisj]
      split_ifs <;> simp
    rw [hEqC, ← hModSplit, box_residue_card hd₁ hd₂ hd₃ h23 h13 N]
  have hQ2Case := countAbc_mul_sub_decomp hd₁ hd₂ hd₃ hQ hm1 hQdmNat hmLt
  change countAbc d₁ d₂ d₃ N =
    (if m ≤ D then (Q + 1).choose 2 * T1.card else 0) + Q.choose 2 * T2.card at hQ2Case
  rw [hQ2Case]; push_cast
  have hChId : ((Q + 1).choose 2 : ℤ) = (Q.choose 2 : ℤ) + Q := by
    have h := Nat.choose_succ_succ Q 1
    rw [Nat.choose_one_right, add_comm] at h
    simpa [Nat.succ_eq_add_one] using congrArg (fun x : ℕ ↦ (x : ℤ)) h
  have hQ12 : ((Q + 1).choose 2 : ℤ) * (countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) : ℤ) +
      (Q.choose 2 : ℤ) * (T2.card : ℤ) =
      (Q.choose 2 : ℤ) * D + (Q : ℤ) * (countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) : ℤ) := by
    have hT2 : (T2.card : ℤ) = D - countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) := by omega
    rw [hChId, hT2]; ring
  dsimp only [D] at hQ12; push_cast at hQ12
  rw [← hQ12]
  split_ifs with hmD
  · have hT1Eq : (T1.card : ℤ) = countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) := by
      have := congrArg (fun x : ℕ ↦ (x : ℤ)) hT1Card
      simpa [hmD] using this
    dsimp only [D] at hT1Eq; push_cast at hT1Eq; rw [hT1Eq]
  · have hZ0 : (countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) : ℤ) = 0 := by
      rw [countAbcZ]; split_ifs
      · rfl
      · omega
    dsimp only [D] at hZ0; push_cast at hZ0; rw [hZ0]; ring

end Papers.arxiv_2511_23308

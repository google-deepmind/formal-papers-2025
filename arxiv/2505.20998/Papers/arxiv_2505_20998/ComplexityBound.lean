module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Compression and
   complexity for sumset sizes in additive number theory", arXiv:2505.20998 (v2),
   https://arxiv.org/abs/2505.20998v2, DOI: https://doi.org/10.1016/j.jnt.2025.09.025. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetCompression.Threshold
public import PaperLib.Combinatorics.Additive.SumsetSize.Threshold
public import PaperLib.Combinatorics.Additive.SumsetSizes

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Section 5 Modular Freiman Lemma and Kravitz–Nathanson Complexity Bound (`arXiv:2505.20998v2`)

Formalization of Section 1's sumset-size complexity threshold characterization and small-value
evaluations together with Section 5's modular Freiman isomorphism lemma (`N:lemma`), odd-prime
modular `ℓ∞`-norm and box estimates, and the Kravitz–Nathanson upper bound
`N(h, k) < 4 * (8 * h) ^ (k - 1)` for `h, k ≥ 3` (`compression:theorem:N(h,k)`) from
*Compression and complexity for sumset sizes in additive number theory* (`arXiv:2505.20998v2`,
`Compression_of_sumsets.tex`, lines 323–346 and 1117–1348).

## Main declarations

* `Papers.arxiv_2505_20998.isLeast_sumsetSizeThreshold`,
  `Papers.arxiv_2505_20998.isLeast_sumsetSizeThreshold_eq`: least-integer and exact `[0, N - 1]`
  realization characterizations of `Finset.sumsetSizeThreshold (h : ℕ) k`.
* `Papers.arxiv_2505_20998.sumsetSizeThreshold_small_values`: small-parameter values
  `N(h, 1) = 1`, `N(1, k) = k`, `N(h, 2) = 2`, `N(2, k) ≤ 2 ^ k`,
  `Finset.sumsetSizeSet ℤ 3 3 = {7, 9, 10}`, and `N(3, 3) = 5`.
* `Papers.arxiv_2505_20998.isAddFreimanIso_mul_left_unit`,
  `Papers.arxiv_2505_20998.isAddFreimanIso_mul_left_of_prime`,
  `Papers.arxiv_2505_20998.isAddFreimanIso_intCast_of_abs_lt_div`: Section 5 modular Freiman
  `h`-isomorphism lemma (`N:lemma` parts (a) and (b)).
* `Papers.arxiv_2505_20998.valMinAbs_natAbs_le_of_odd_prime`,
  `Papers.arxiv_2505_20998.piLinfNorm_le_of_odd_prime`,
  `Papers.arxiv_2505_20998.piLinfNorm_triangle`,
  `Papers.arxiv_2505_20998.card_piLinfBox_of_odd_prime`: modular `ℓ∞` bounds and box
  cardinalities `(2 * r + 1) ^ k`.
* `Papers.arxiv_2505_20998.kravitz_nathanson_complexity_bound`:
  `Finset.sumsetSizeThreshold h k < 4 * (8 * h) ^ (k - 1)` for `3 ≤ h` and `3 ≤ k`.
* `Papers.arxiv_2505_20998.kravitz_nathanson_complexity_witness`,
  `Papers.arxiv_2505_20998.not_isAddFreimanIso_intCast_edge_sharpness`,
  `Papers.arxiv_2505_20998.not_isAddFreimanIso_mul_left_zero`,
  `Papers.arxiv_2505_20998.valMinAbs_natAbs_two_sharpness`: joint non-vacuity and sharpness.

## Source correspondence

* `Compression_of_sumsets.tex`:
  - Lines 323–341: `isLeast_sumsetSizeThreshold`, `isLeast_sumsetSizeThreshold_eq`,
    `sumsetSizeThreshold_small_values`.
  - `\label{N:lemma}` (a) (lines 1138–1141): `isAddFreimanIso_mul_left_of_prime`,
    `isAddFreimanIso_mul_left_unit`.
  - `\label{N:lemma}` (b) (lines 1143–1148): `isAddFreimanIso_intCast_of_abs_lt_div`.
  - `\eqref{compression:l-infinity}` and `\eqref{N:Br}` (lines 1197–1222):
    `valMinAbs_natAbs_le_of_odd_prime`, `piLinfNorm_le_of_odd_prime`, `piLinfNorm_triangle`,
    `card_piLinfBox_of_odd_prime`.
  - `\label{compression:theorem:N(h,k)}` (lines 342–346, 1225–1348):
    `kravitz_nathanson_complexity_bound`, `kravitz_nathanson_complexity_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_20998

open Finset
open scoped Pointwise

section ComplexityThreshold

/-- Complexity threshold characterization: `Finset.sumsetSizeThreshold (h : ℕ) k` is the least
natural number `N` such that every `t ∈ Finset.sumsetSizeSet ℤ h k` is realized by a `k`-element
subset of `Finset.Ico 0 N`, and `Finset.sumsetSizeSet ℤ h k` equals the set of `h`-fold sumset
cardinalities of `k`-element subsets of `Finset.Ico 0 (Finset.sumsetSizeThreshold (h : ℕ) k)`. -/
theorem isLeast_sumsetSizeThreshold (h : ℕ+) (k : ℕ) :
    IsLeast {N : ℕ | ∀ t ∈ sumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Ico 0 N ∧ #A = k ∧ #(pnatSumset h A) = t}
      (sumsetSizeThreshold (h : ℕ) k) ∧
      sumsetSizeSet ℤ h k = {t : ℕ | ∃ A : Finset ℤ,
        A ⊆ Finset.Ico 0 (sumsetSizeThreshold (h : ℕ) k) ∧ #A = k ∧ #(pnatSumset h A) = t} :=
  ⟨⟨sumsetSizeThreshold_spec_pnat h k, fun _ hN ↦ sumsetSizeThreshold_le_pnat (h := h) hN⟩,
    sumsetSizeSet_int_eq_Ico_sumsetSizeThreshold_pnat h k⟩

/-- Exact set-equality least-element characterization of `Finset.sumsetSizeThreshold (h : ℕ) k`:
it is the least `N : ℕ` satisfying `Finset.sumsetSizeSet ℤ h k = {t : ℕ | ∃ A : Finset ℤ,
A ⊆ Finset.Ico 0 N ∧ #A = k ∧ #(pnatSumset h A) = t}`. -/
theorem isLeast_sumsetSizeThreshold_eq (h : ℕ+) (k : ℕ) :
    IsLeast {N : ℕ | sumsetSizeSet ℤ h k = {t : ℕ | ∃ A : Finset ℤ,
      A ⊆ Finset.Ico 0 N ∧ #A = k ∧ #(pnatSumset h A) = t}}
      (sumsetSizeThreshold (h : ℕ) k) := by
  refine ⟨sumsetSizeSet_int_eq_Ico_sumsetSizeThreshold_pnat h k, fun N hN ↦ ?_⟩
  refine sumsetSizeThreshold_le_pnat (h := h) fun t ht ↦ ?_
  rw [hN] at ht
  exact ht

/-- Exact and cited small-parameter evaluations for `Finset.sumsetSizeThreshold`: for all
`h k : ℕ`, `N(h, 1) = 1`, `N(1, k) = k`, `N(h, 2) = 2`, `N(2, k) ≤ 2 ^ k`,
`Finset.sumsetSizeSet ℤ 3 3 = {7, 9, 10}`, and `N(3, 3) = 5`. -/
theorem sumsetSizeThreshold_small_values (h k : ℕ) :
    sumsetSizeThreshold h 1 = 1 ∧
      sumsetSizeThreshold 1 k = k ∧
      sumsetSizeThreshold h 2 = 2 ∧
      sumsetSizeThreshold 2 k ≤ 2 ^ k ∧
      sumsetSizeSet ℤ 3 3 = {7, 9, 10} ∧
      sumsetSizeThreshold 3 3 = 5 :=
  ⟨sumsetSizeThreshold_one_right h, sumsetSizeThreshold_one_left k,
    sumsetSizeThreshold_two_right h, sumsetSizeThreshold_two_left_le k,
    by ext x; rw [three_sumsetSizeSet_int_three]; simp; omega,
    sumsetSizeThreshold_three_three⟩

end ComplexityThreshold

section ModularFreiman

private lemma isAddFreimanIso_mul_left_of_isUnit {p : ℕ} (u : ZMod p) (hu : IsUnit u)
    (A : Finset (ZMod p)) (h : ℕ) :
    IsAddFreimanIso h (A : Set (ZMod p)) ((A.image (u * ·) : Finset (ZMod p)) : Set (ZMod p))
      (u * ·) := by
  obtain ⟨u', rfl⟩ := hu
  let e : ZMod p ≃+ ZMod p := DistribMulAction.toAddEquiv (ZMod p) u'
  have hmap (w : Multiset (ZMod p)) : (w.map (fun x ↦ (u' : ZMod p) * x)).sum = e w.sum := by
    induction w using Multiset.induction_on with
    | empty => simp
    | @cons x w ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, map_add]
      rfl
  refine ⟨⟨fun _ hx ↦ mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hx)),
    fun _ _ _ _ h12 ↦ e.injective h12, fun y hy ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact ⟨a, mem_coe.mpr ha, rfl⟩⟩, fun {s t} _ _ _ _ ↦ ?_⟩
  change (s.map (fun x ↦ (u' : ZMod p) * x)).sum = (t.map (fun x ↦ (u' : ZMod p) * x)).sum ↔
    s.sum = t.sum
  rw [hmap s, hmap t]
  exact ⟨fun h12 ↦ e.injective h12, fun h12 ↦ by rw [h12]⟩

private lemma isAddFreimanIso_intCast_of_mul_natAbs_lt {p h : ℕ} (hh : 1 ≤ h) {A : Finset ℤ}
    (hA : ∀ a ∈ A, 2 * h * a.natAbs < p) :
    IsAddFreimanIso h (A : Set ℤ)
      ((A.image Int.cast : Finset (ZMod p)) : Set (ZMod p)) Int.cast := by
  have hinjOn : Set.InjOn (Int.cast : ℤ → ZMod p) (A : Set ℤ) := fun a ha b hb hab ↦ by
    have ha_le : 2 * a.natAbs < p := lt_of_le_of_lt (by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left a.natAbs hh))
      (hA a (mem_coe.mp ha))
    have hb_le : 2 * b.natAbs < p := lt_of_le_of_lt (by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left b.natAbs hh))
      (hA b (mem_coe.mp hb))
    exact TauCeti.ZMod.eq_of_intCast_eq_of_natAbs_sub_lt
      (by have := Int.natAbs_sub_le a b; omega) hab
  refine ⟨⟨fun _ hx ↦ mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hx)), hinjOn, fun y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hy); exact ⟨a, mem_coe.mpr ha, rfl⟩⟩,
    fun {s t} hs ht hsc htc ↦ ?_⟩
  have hsum_bound (u : Multiset ℤ) (hu : ∀ x ∈ u, x ∈ (A : Set ℤ)) (huc : Multiset.card u = h) :
      2 * u.sum.natAbs < p := by
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at huc; omega
    obtain ⟨x₀, hx₀⟩ := Multiset.exists_mem_of_ne_zero hu_ne
    have hp_pos : 0 < p := Nat.zero_lt_of_lt (hA x₀ (mem_coe.mp (hu x₀ hx₀)))
    have hmul_le : ∀ v : Multiset ℤ, (∀ x ∈ v, x ∈ A) →
        2 * h * v.sum.natAbs ≤ Multiset.card v * (p - 1) := fun v hv ↦ by
      induction v using Multiset.induction_on with
      | empty => simp
      | @cons x v ihv =>
        simp only [Multiset.sum_cons, Multiset.card_cons]
        have hxv := Nat.le_sub_one_of_lt (hA x (hv x (Multiset.mem_cons_self _ _)))
        have ih := ihv fun y hy ↦ hv y (Multiset.mem_cons_of_mem hy)
        have htri := Nat.mul_le_mul_left (2 * h) (Int.natAbs_add_le x v.sum)
        rw [mul_add] at htri
        exact (htri.trans (Nat.add_le_add hxv ih)).trans_eq (by rw [Nat.add_one_mul, add_comm])
    have h1 := hmul_le u fun x hx ↦ mem_coe.mp (hu x hx)
    rw [huc] at h1
    have h2 : h * (2 * u.sum.natAbs) < h * p := lt_of_le_of_lt
      (by simpa [mul_assoc, mul_left_comm] using h1)
      (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hp_pos zero_lt_one) hh)
    exact Nat.lt_of_mul_lt_mul_left h2
  have hsb := hsum_bound s hs hsc
  have htb := hsum_bound t ht htc
  change (s.map (Int.castRingHom (ZMod p)).toAddMonoidHom).sum =
      (t.map (Int.castRingHom (ZMod p)).toAddMonoidHom).sum ↔ s.sum = t.sum
  rw [← AddMonoidHom.map_multiset_sum, ← AddMonoidHom.map_multiset_sum]
  exact ⟨fun heq ↦ TauCeti.ZMod.eq_of_intCast_eq_of_natAbs_sub_lt
    (by have := Int.natAbs_sub_le s.sum t.sum; omega) heq, fun heq ↦ by rw [heq]⟩

/-- Multiplication by any nonzero residue `lam : ZMod p` for prime `p` induces an additive
`h`-Freiman isomorphism from `A` onto `A.image (lam * ·)` for every `h : ℕ`. -/
theorem isAddFreimanIso_mul_left_of_prime {p : ℕ} (hp : Nat.Prime p) (lam : ZMod p)
    (hlam : lam ≠ 0) (A : Finset (ZMod p)) (h : ℕ) :
    IsAddFreimanIso h (A : Set (ZMod p))
      ((A.image (lam * ·) : Finset (ZMod p)) : Set (ZMod p)) (lam * ·) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlam_pos : 0 < lam.val := Nat.pos_of_ne_zero fun h0 ↦ hlam
    (by rw [← ZMod.natCast_zmod_val lam, h0, Nat.cast_zero])
  have hunit : IsUnit lam := by
    rw [← ZMod.natCast_zmod_val lam]
    exact (ZMod.isUnit_iff_coprime lam.val p).mpr
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hlam_pos (ZMod.val_lt lam))).symm)
  exact isAddFreimanIso_mul_left_of_isUnit lam hunit A h

/-- Multiplication by any unit `lam : (ZMod p)ˣ` for arbitrary modulus `p : ℕ` induces an
additive `h`-Freiman isomorphism from `A` onto `A.image ((lam : ZMod p) * ·)` for every `h : ℕ`. -/
theorem isAddFreimanIso_mul_left_unit {p : ℕ} (lam : (ZMod p)ˣ) (A : Finset (ZMod p)) (h : ℕ) :
    IsAddFreimanIso h (A : Set (ZMod p))
      ((A.image ((lam : ZMod p) * ·) : Finset (ZMod p)) : Set (ZMod p))
      ((lam : ZMod p) * ·) :=
  isAddFreimanIso_mul_left_of_isUnit (lam : ZMod p) lam.isUnit A h

/-- Reduction modulo `p` induces an additive `h`-Freiman isomorphism from any `A : Finset ℤ`
whose elements satisfy `|(a : ℝ)| < (p : ℝ) / (2 * (h : ℝ))` (`1 ≤ h`). -/
theorem isAddFreimanIso_intCast_of_abs_lt_div {p h : ℕ} (hh : 1 ≤ h) {A : Finset ℤ}
    (hA : ∀ a ∈ A, |(a : ℝ)| < (p : ℝ) / (2 * (h : ℝ))) :
    IsAddFreimanIso h (A : Set ℤ)
      ((A.image Int.cast : Finset (ZMod p)) : Set (ZMod p)) Int.cast := by
  refine isAddFreimanIso_intCast_of_mul_natAbs_lt hh fun a ha ↦ ?_
  have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have hlt : |(a : ℝ)| * (2 * (h : ℝ)) < (p : ℝ) := (lt_div_iff₀ hh_pos).mp (hA a ha)
  have habs : |(a : ℝ)| = (a.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs, mul_comm] at hlt
  exact_mod_cast hlt

/-- For any odd prime `p` (`2 < p`) and `x : ZMod p`, the minimum-absolute-value lift satisfies
`x.valMinAbs.natAbs ≤ (p - 1) / 2`. -/
theorem valMinAbs_natAbs_le_of_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (x : ZMod p) :
    x.valMinAbs.natAbs ≤ (p - 1) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2.ne'
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  exact (ZMod.natAbs_valMinAbs_le x).trans_eq hdiv

/-- For any odd prime `p` (`2 < p`) and `x : Fin k → ZMod p`, `ZMod.piLinfNorm x ≤ (p - 1) / 2`. -/
theorem piLinfNorm_le_of_odd_prime {p k : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (x : Fin k → ZMod p) : ZMod.piLinfNorm x ≤ (p - 1) / 2 := by
  rw [ZMod.piLinfNorm_def]
  exact Finset.sup_le fun i _ ↦ valMinAbs_natAbs_le_of_odd_prime hp hp2 (x i)

/-- Triangle inequality for the modular `ℓ∞` norm under addition and subtraction. -/
theorem piLinfNorm_triangle {ι : Type*} [Fintype ι] {p : ℕ} (v₁ v₂ : ι → ZMod p) :
    ZMod.piLinfNorm (v₁ + v₂) ≤ ZMod.piLinfNorm v₁ + ZMod.piLinfNorm v₂ ∧
      ZMod.piLinfNorm (v₁ - v₂) ≤ ZMod.piLinfNorm v₁ + ZMod.piLinfNorm v₂ :=
  ⟨ZMod.piLinfNorm_add_le v₁ v₂, ZMod.piLinfNorm_sub_le v₁ v₂⟩

/-- Cardinality of centered modular `ℓ∞` boxes of radius `r ≤ (p - 1) / 2` in `Fin k → ZMod p`
for an odd prime `p` (`2 < p`): `#(ZMod.piLinfBox r 0) = (2 * r + 1) ^ k` and
`#(ZMod.piLinfBox r x) = (2 * r + 1) ^ k`. -/
theorem card_piLinfBox_of_odd_prime {p k r : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hr : r ≤ (p - 1) / 2) (x : Fin k → ZMod p) :
    have : NeZero p := ⟨hp.ne_zero⟩
    #(ZMod.piLinfBox r (0 : Fin k → ZMod p)) = (2 * r + 1) ^ k ∧
      #(ZMod.piLinfBox r x) = (2 * r + 1) ^ k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2.ne'
  have hp_sub : 2 * ((p - 1) / 2) = p - 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega : (p - 1) % 2 = 0))
  have hr2 : 2 * r < p := calc
    2 * r ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_left 2 hr
    _ = p - 1 := hp_sub
    _ < p := Nat.sub_lt (lt_trans Nat.zero_lt_two hp2) Nat.one_pos
  have hcard (y : Fin k → ZMod p) : #(ZMod.piLinfBox r y) = (2 * r + 1) ^ k :=
    (ZMod.card_piLinfBox hr2 y).trans (by rw [Fintype.card_fin])
  exact ⟨hcard 0, hcard x⟩

end ModularFreiman

section KravitzNathansonBound

private lemma exists_natAbs_lt_of_nsmul {h k t : ℕ} (hh : 3 ≤ h) (hk : 3 ≤ k)
    {A₀ : Finset ℤ} (hc₀ : #A₀ = k) (hs₀ : #(h • A₀) = t) :
    ∃ A : Finset ℤ, (∀ a ∈ A, a.natAbs < 2 * (8 * h) ^ (k - 1)) ∧ #A = k ∧ #(h • A) = t := by
  let S : Set ℕ := {m : ℕ | ∃ A : Finset ℤ, (∀ a ∈ A, a.natAbs ≤ m) ∧ #A = k ∧ #(h • A) = t}
  have hS_ne : S.Nonempty := ⟨A₀.sup Int.natAbs, A₀, fun _ ha ↦ Finset.le_sup ha, hc₀, hs₀⟩
  let M : ℕ := sInf S
  obtain ⟨A, hA_abs, hA_card, hA_sum⟩ := Nat.sInf_mem hS_ne
  by_cases hsmall : M < 2 * (4 * h) ^ (k - 1)
  · have := Nat.pow_lt_pow_left (by omega : 4 * h < 8 * h) (by omega : k - 1 ≠ 0)
    exact ⟨A, fun a ha ↦ lt_of_le_of_lt (hA_abs a ha) (by omega), hA_card, hA_sum⟩
  have hM_large : 2 * (4 * h) ^ (k - 1) ≤ M := not_lt.mp hsmall
  have hM_pos : 0 < M := lt_of_lt_of_le
    (Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < 4 * h))) hM_large
  obtain ⟨p, hp_prime, hp_lb, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * h * M) (Nat.ne_of_gt (by nlinarith))
  have hp_lt : p < 4 * h * M := lt_of_le_of_ne (hp_le.trans_eq (by ring)) fun heq ↦ by
    rcases hp_prime.eq_one_or_self_of_dvd 2 ⟨2 * h * M, by rw [heq]; ring⟩ with h2 | h2 <;>
      nlinarith
  have hp_pow4h : (4 * h) ^ k < p := by
    rw [show k = (k - 1) + 1 by omega, pow_succ']
    nlinarith
  obtain ⟨p', hp_succ⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hp_eq : p = p' + 1 := hp_succ
  let r : ℕ := Nat.floor (((p : ℝ) ^ (1 - (1 : ℝ) / k) + 1) / 2)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hp_pos_nat : 0 < p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos_nat
  have hexp : (1 - (1 : ℝ) / k) * k = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, div_mul_cancel₀ _ hk_pos.ne']
  have hr_lt_rpow : (2 * r : ℝ) < 2 * (p : ℝ) ^ (1 - (1 : ℝ) / k) := by
    have hr_le : (r : ℝ) ≤ ((p : ℝ) ^ (1 - (1 : ℝ) / k) + 1) / 2 := Nat.floor_le (by positivity)
    have h1 : 1 < (p : ℝ) ^ (1 - (1 : ℝ) / k) := Real.one_lt_rpow
      (by exact_mod_cast (by omega : 1 < p))
      (by rw [sub_pos, div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k))
    linarith
  have hpow_p : p ^ k < p * (2 * r + 1) ^ k := by
    have hr_gt : (p : ℝ) ^ (1 - (1 : ℝ) / k) < 2 * (r : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (((p : ℝ) ^ (1 - (1 : ℝ) / k) + 1) / 2)
      change _ < (r : ℝ) + 1 at this
      linarith
    have h1 := pow_lt_pow_left₀ hr_gt (by positivity) (show k ≠ 0 by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, hexp, Real.rpow_natCast] at h1
    exact_mod_cast (show (p : ℝ) ^ k < (p : ℝ) * (2 * (r : ℝ) + 1) ^ k by
      rw [show (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
      exact mul_lt_mul_of_pos_left h1 hp_pos)
  have h4hr_lt : 2 * h * (2 * r) < p := by
    have hp_root : (4 * h : ℝ) < (p : ℝ) ^ ((1 : ℝ) / k) := by
      have hp_pow4h_r : (4 * (h : ℝ)) ^ k < (p : ℝ) := by exact_mod_cast hp_pow4h
      have htmp := Real.rpow_lt_rpow (by positivity) hp_pow4h_r (by positivity : (0 : ℝ) < 1 / k)
      rwa [← Real.rpow_natCast (4 * h : ℝ) k, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one] at htmp
    have h2 : (p : ℝ) ^ (1 - (1 : ℝ) / k) = (p : ℝ) / (p : ℝ) ^ ((1 : ℝ) / k) := by
      rw [Real.rpow_sub hp_pos, Real.rpow_one]
    have h3 : 2 * ((p : ℝ) / (p : ℝ) ^ ((1 : ℝ) / k)) < 2 * ((p : ℝ) / (4 * h : ℝ)) := by gcongr
    have h4 : (2 * r : ℝ) < (p : ℝ) / (2 * h : ℝ) := by
      rw [show 2 * ((p : ℝ) / (4 * h : ℝ)) = (p : ℝ) / (2 * h : ℝ) by ring] at h3
      linarith
    exact_mod_cast (show (2 * h : ℝ) * (2 * r : ℝ) < p from
      (mul_lt_mul_of_pos_left h4 (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
  have hr_lt_p : 2 * r < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) h4hr_lt
  have hr_lt_p' : 2 * r < p' + 1 := hp_eq ▸ hr_lt_p
  have h4hr_lt' : 2 * h * (2 * r) < p' + 1 := hp_eq ▸ h4hr_lt
  have hpow_p' : (p' + 1) ^ k < (p' + 1) * (2 * r + 1) ^ k := hp_eq ▸ hpow_p
  let aVec : Fin k → ZMod (p' + 1) := fun i ↦ (A.orderEmbOfFin hA_card i : ZMod (p' + 1))
  have hex_pair : ∃ lam₁ lam₂ : ZMod (p' + 1), lam₁ ≠ lam₂ ∧
      ¬ Disjoint (ZMod.piLinfBox r (lam₁ • aVec)) (ZMod.piLinfBox r (lam₂ • aVec)) := by
    by_contra hnone
    push Not at hnone
    have huniv : Fintype.card (Fin k → ZMod (p' + 1)) = (p' + 1) ^ k := by simp [ZMod.card]
    have hle := (Finset.card_le_univ (Finset.univ.biUnion fun lam : ZMod (p' + 1) ↦
      ZMod.piLinfBox r (lam • aVec))).trans_eq huniv
    rw [Finset.card_biUnion fun x _ y _ hxy ↦ hnone x y hxy] at hle
    simp only [ZMod.card_piLinfBox hr_lt_p', Finset.sum_const, Finset.card_univ,
      ZMod.card, Fintype.card_fin, smul_eq_mul] at hle
    exact absurd hle (not_le_of_gt hpow_p')
  obtain ⟨lam₁, lam₂, hne_lam, hndisj⟩ := hex_pair
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hndisj
  rw [ZMod.mem_piLinfBox_iff] at hz1 hz2
  obtain ⟨v₁, hv₁, rfl⟩ := hz1
  obtain ⟨v₂, hv₂, hzv2⟩ := hz2
  let lam : ZMod (p' + 1) := lam₁ - lam₂
  have hnorm_b : ZMod.piLinfNorm (lam • aVec) ≤ 2 * r := by
    have hlam_vec : lam • aVec = v₂ - v₁ := by
      ext i
      have hci := congr_fun hzv2 i
      simp only [lam, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply] at hci ⊢
      linear_combination -hci
    exact hlam_vec ▸ (ZMod.piLinfNorm_sub_le v₂ v₁).trans (by omega)
  let B : Finset ℤ := Finset.univ.image fun i ↦ ((lam • aVec) i).valMinAbs
  have hB_abs : ∀ b ∈ B, b.natAbs ≤ 2 * r := fun b hb ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    rw [ZMod.piLinfNorm_def] at hnorm_b
    exact le_trans (Finset.le_sup (f := fun j : Fin k ↦ ((lam • aVec) j).valMinAbs.natAbs)
      (mem_univ i)) hnorm_b
  have hlam_unit : IsUnit lam := by
    have hp_prime' : Nat.Prime (p' + 1) := hp_eq ▸ hp_prime
    have hlam_ne : lam ≠ 0 := sub_ne_zero.mpr hne_lam
    have hlam_pos : 0 < lam.val := Nat.pos_of_ne_zero fun h0 ↦ hlam_ne
      (by rw [← ZMod.natCast_zmod_val lam, h0, Nat.cast_zero])
    rw [← ZMod.natCast_zmod_val lam]
    exact (ZMod.isUnit_iff_coprime lam.val (p' + 1)).mpr ((hp_prime'.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hlam_pos (ZMod.val_lt lam))).symm)
  have hA_iso := isAddFreimanIso_intCast_of_mul_natAbs_lt (p := p' + 1) (by omega)
    fun a ha ↦ lt_of_le_of_lt (Nat.mul_le_mul_left (2 * h) (hA_abs a ha)) (hp_eq ▸ hp_lb)
  have hmul_iso := isAddFreimanIso_mul_left_of_isUnit lam hlam_unit (A.image Int.cast) h
  have hB_iso := isAddFreimanIso_intCast_of_mul_natAbs_lt (p := p' + 1) (by omega)
    fun b hb ↦ lt_of_le_of_lt (Nat.mul_le_mul_left (2 * h) (hB_abs b hb)) h4hr_lt'
  have hB_img : B.image (Int.cast : ℤ → ZMod (p' + 1)) = (A.image Int.cast).image (lam * ·) := by
    ext y
    simp only [B, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [ZMod.coe_valMinAbs]
      exact ⟨(A.orderEmbOfFin hA_card i : ZMod (p' + 1)),
        ⟨_, orderEmbOfFin_mem A hA_card i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rw [← image_orderEmbOfFin_univ A hA_card] at ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact ⟨((lam • aVec) i).valMinAbs, ⟨i, rfl⟩, by simp [aVec, ZMod.coe_valMinAbs]⟩
  have hM_le_2r : M ≤ 2 * r := Nat.sInf_le ⟨B, hB_abs,
    by rw [← Finset.card_image_of_injOn hB_iso.bijOn.injOn, hB_img,
      Finset.card_image_of_injOn hmul_iso.bijOn.injOn,
      Finset.card_image_of_injOn hA_iso.bijOn.injOn, hA_card],
    by rw [hB_iso.card_nsmul_eq, hB_img, ← hmul_iso.card_nsmul_eq, ← hA_iso.card_nsmul_eq, hA_sum]⟩
  have hM_pow : (M : ℝ) ^ k < (2 : ℝ) ^ k * (4 * (h : ℝ) * (M : ℝ)) ^ (k - 1) := by
    have hp_lt_r : (p : ℝ) < 4 * (h : ℝ) * (M : ℝ) := by exact_mod_cast hp_lt
    have h2 : (p : ℝ) ^ (1 - (1 : ℝ) / k) < (4 * (h : ℝ) * (M : ℝ)) ^ (1 - (1 : ℝ) / k) :=
      Real.rpow_lt_rpow hp_pos.le hp_lt_r
        (by rw [sub_pos, div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k))
    have h1 := pow_lt_pow_left₀ (show (M : ℝ) < 2 * (4 * (h : ℝ) * (M : ℝ)) ^ (1 - (1 : ℝ) / k) by
      have : (M : ℝ) ≤ 2 * r := by exact_mod_cast hM_le_2r
      linarith) (by positivity) (show k ≠ 0 by omega)
    rwa [mul_pow, ← Real.rpow_natCast ((4 * (h : ℝ) * (M : ℝ)) ^ (1 - (1 : ℝ) / k)) k,
      ← Real.rpow_mul (by positivity), hexp, Real.rpow_natCast] at h1
  have hM_lt_real : (M : ℝ) < 2 * (8 * (h : ℝ)) ^ (k - 1) := by
    rw [show (M : ℝ) ^ k = (M : ℝ) * (M : ℝ) ^ (k - 1) by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'],
      show (2 : ℝ) ^ k * (4 * (h : ℝ) * (M : ℝ)) ^ (k - 1) =
        (2 * (8 * (h : ℝ)) ^ (k - 1)) * (M : ℝ) ^ (k - 1) by
        rw [show (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'], mul_assoc 2,
          mul_pow (4 * (h : ℝ)) (M : ℝ), ← mul_assoc ((2 : ℝ) ^ (k - 1)),
          ← mul_pow (2 : ℝ) (4 * (h : ℝ)),
          show (2 : ℝ) * (4 * (h : ℝ)) = 8 * (h : ℝ) by ring]
        ring] at hM_pow
    exact lt_of_mul_lt_mul_right hM_pow (by positivity)
  have hM_nat : M < 2 * (8 * h) ^ (k - 1) := by exact_mod_cast hM_lt_real
  exact ⟨A, fun a ha ↦ lt_of_le_of_lt (hA_abs a ha) hM_nat, hA_card, hA_sum⟩

private lemma exists_natAbs_lt_of_mem_sumsetSizeSet {h : ℕ+} {k t : ℕ} (hh : 3 ≤ (h : ℕ))
    (hk : 3 ≤ k) (ht : t ∈ sumsetSizeSet ℤ h k) :
    ∃ A : Finset ℤ, (∀ a ∈ A, a.natAbs < 2 * (8 * (h : ℕ)) ^ (k - 1)) ∧
      #A = k ∧ #((h : ℕ) • A) = t := by
  obtain ⟨A₀, hc₀, hs₀⟩ := mem_sumsetSizeSet_iff.mp ht
  rw [pnatSumset_eq_nsmul] at hs₀
  exact exists_natAbs_lt_of_nsmul hh hk hc₀ hs₀

/-- The Kravitz–Nathanson upper bound on the sumset-size complexity threshold: for `3 ≤ h`
and `3 ≤ k`, `Finset.sumsetSizeThreshold h k < 4 * (8 * h) ^ (k - 1)`. -/
theorem kravitz_nathanson_complexity_bound {h k : ℕ} (hh : 3 ≤ h) (hk : 3 ≤ k) :
    sumsetSizeThreshold h k < 4 * (8 * h) ^ (k - 1) := by
  let h' : ℕ+ := ⟨h, by omega⟩
  set P : ℕ := (8 * h) ^ (k - 1)
  have hP_pos : 0 < P := by positivity
  refine lt_of_le_of_lt (sumsetSizeThreshold_le_pnat (h := h') fun t ht ↦ ?_)
    (by omega : 4 * P - 1 < 4 * P)
  obtain ⟨A, hA_abs, hA_card, hA_sum⟩ := exists_natAbs_lt_of_mem_sumsetSizeSet (h := h') hh hk ht
  let μ : ℤ := (2 * P : ℤ) - 1
  refine ⟨μ +ᵥ A, fun x hx ↦ ?_, (card_vadd_finset μ A).trans hA_card, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hx
    have h1 : a.natAbs < 2 * P := hA_abs a ha
    have h2 : -(a.natAbs : ℤ) ≤ a := by omega
    have h3 : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
    rw [mem_Ico]
    dsimp [μ]
    omega
  · rw [pnatSumset_eq_nsmul]
    exact (card_nsmul_vadd_finset (h' : ℕ) μ A).trans hA_sum

end KravitzNathansonBound

section Witnesses

/-- Joint intended-domain non-vacuity witness for the Kravitz–Nathanson modular compression
construction and complexity bound at `h = 3`, `k = 3`, `p = 19`, `A = {0, 1, 3}`, and
`lam = (2 : ZMod 19)`. -/
theorem kravitz_nathanson_complexity_witness :
    let A : Finset ℤ := {0, 1, 3}
    let Abar : Finset (ZMod 19) := A.image Int.cast
    let Bbar : Finset (ZMod 19) := Abar.image ((2 : ZMod 19) * ·)
    Nat.Prime 19 ∧
      2 < 19 ∧
      (∀ a ∈ A, |(a : ℝ)| < (19 : ℝ) / (2 * (3 : ℝ))) ∧
      (2 : ZMod 19) ≠ 0 ∧
      IsAddFreimanIso 3 (A : Set ℤ) (Abar : Set (ZMod 19)) Int.cast ∧
      IsAddFreimanIso 3 (Abar : Set (ZMod 19)) (Bbar : Set (ZMod 19)) ((2 : ZMod 19) * ·) ∧
      #((3 : ℕ) • A) = 9 ∧
      9 ∈ sumsetSizeSet ℤ 3 3 ∧
      #((3 : ℕ) • Bbar) = 9 ∧
      #(ZMod.piLinfBox 2 (0 : Fin 3 → ZMod 19)) = 5 ^ 3 ∧
      sumsetSizeThreshold 3 3 = 5 ∧
      sumsetSizeThreshold 3 3 < 4 * (8 * 3) ^ (3 - 1) := by
  intro A Abar Bbar
  have hp19 : Nat.Prime 19 := by decide
  have hp2 : 2 < 19 := by decide
  have hA_bound : ∀ a ∈ A, |(a : ℝ)| < (19 : ℝ) / (2 * (3 : ℝ)) := by
    intro a ha
    simp only [A, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num
  have hlam : (2 : ZMod 19) ≠ 0 := by decide
  have hiso1 : IsAddFreimanIso 3 (A : Set ℤ) (Abar : Set (ZMod 19)) Int.cast :=
    isAddFreimanIso_intCast_of_abs_lt_div (by decide) hA_bound
  have hiso2 :
      IsAddFreimanIso 3 (Abar : Set (ZMod 19)) (Bbar : Set (ZMod 19)) ((2 : ZMod 19) * ·) :=
    isAddFreimanIso_mul_left_of_prime hp19 (2 : ZMod 19) hlam Abar 3
  have h3A : #((3 : ℕ) • A) = 9 := by
    rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, add_nsmul, add_nsmul, one_nsmul]
    decide
  have h9_mem : 9 ∈ sumsetSizeSet ℤ 3 3 :=
    mem_sumsetSizeSet_iff.mpr ⟨A, by decide, by rw [pnatSumset_eq_nsmul]; exact h3A⟩
  have h3Bbar : #((3 : ℕ) • Bbar) = 9 :=
    hiso2.card_nsmul_eq.symm.trans (hiso1.card_nsmul_eq.symm.trans h3A)
  have hbox : #(ZMod.piLinfBox 2 (0 : Fin 3 → ZMod 19)) = 5 ^ 3 :=
    (card_piLinfBox_of_odd_prime hp19 hp2 (by decide : 2 ≤ (19 - 1) / 2)
      (0 : Fin 3 → ZMod 19)).1.trans (by norm_num)
  exact ⟨hp19, hp2, hA_bound, hlam, hiso1, hiso2, h3A, h9_mem, h3Bbar, hbox,
    sumsetSizeThreshold_three_three,
    kravitz_nathanson_complexity_bound (by decide) (by decide)⟩

/-- Sharpness witness for the strict inequality `|(a : ℝ)| < (p : ℝ) / (2 * (h : ℝ))` in
`isAddFreimanIso_intCast_of_abs_lt_div`: at `p = 4`, `h = 2`, and `A = {-1, 1}`, every `a ∈ A`
satisfies the non-strict bound `|(a : ℝ)| ≤ (4 : ℝ) / (2 * (2 : ℝ))` with equality, yet
`Int.cast : ℤ → ZMod 4` is not an additive `2`-Freiman isomorphism from `A` onto its image. -/
theorem not_isAddFreimanIso_intCast_edge_sharpness :
    let A : Finset ℤ := {-1, 1}
    (∀ a ∈ A, |(a : ℝ)| ≤ (4 : ℝ) / (2 * (2 : ℝ))) ∧
      ¬ IsAddFreimanIso 2 (A : Set ℤ)
        ((A.image Int.cast : Finset (ZMod 4)) : Set (ZMod 4)) Int.cast := by
  intro A
  refine ⟨fun a ha ↦ ?_, fun hiso ↦ ?_⟩
  · simp only [A, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> norm_num
  · have hcard := hiso.card_nsmul_eq
    have hZ : #((2 : ℕ) • A) = 3 := by
      rw [two_nsmul]
      decide
    have hM : #((2 : ℕ) • (A.image Int.cast : Finset (ZMod 4))) = 2 := by
      rw [two_nsmul]
      decide
    omega

/-- Sharpness witness for `lam ≠ 0` in `isAddFreimanIso_mul_left_of_prime`: for prime `p = 5`,
`lam = (0 : ZMod 5)`, and `A = {0, 1}`, multiplication by `0` fails to be an additive
`2`-Freiman isomorphism onto its image. -/
theorem not_isAddFreimanIso_mul_left_zero :
    let A : Finset (ZMod 5) := {0, 1}
    Nat.Prime 5 ∧
      ¬ IsAddFreimanIso 2 (A : Set (ZMod 5))
        ((A.image ((0 : ZMod 5) * ·) : Finset (ZMod 5)) : Set (ZMod 5)) ((0 : ZMod 5) * ·) := by
  intro A
  refine ⟨by decide, fun hiso ↦ ?_⟩
  have hcard := hiso.card_nsmul_eq
  have h1 : #((2 : ℕ) • A) = 3 := by
    rw [two_nsmul]
    decide
  have h2 : #((2 : ℕ) • (A.image ((0 : ZMod 5) * ·) : Finset (ZMod 5))) = 1 := by
    rw [two_nsmul]
    decide
  omega

/-- Sharpness witness for the oddness condition `2 < p` in `valMinAbs_natAbs_le_of_odd_prime`:
for the prime `p = 2`, `(1 : ZMod 2).valMinAbs.natAbs = 1 > 0 = (2 - 1) / 2`. -/
theorem valMinAbs_natAbs_two_sharpness :
    Nat.Prime 2 ∧ (2 - 1) / 2 < (1 : ZMod 2).valMinAbs.natAbs := by
  refine ⟨by decide, ?_⟩
  decide

end Witnesses

end Papers.arxiv_2505_20998

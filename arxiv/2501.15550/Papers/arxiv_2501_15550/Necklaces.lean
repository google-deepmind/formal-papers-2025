module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Cycle
public import PaperLib.Combinatorics.Words.Christoffel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-!
# Small-Variation Necklaces and Christoffel Parametrization

This module formalizes integral necklaces with small variation, primitivity lifted from
`List.IsPrimitive` to `Cycle ℤ`, the necklace sets `NecklaceN`, `NecklaceNPrime`, and
`NecklaceNStar`, and the Christoffel realization, uniqueness, palindromic reversal, and
bijective parametrization theorems from `arXiv:2501.15550`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

public section

open scoped BigOperators

/-! ## Cyclic block sums and small variation -/

/-- The cyclic block sum of length `s + 1` starting at index `i₀` in a list of integers,
totalized to `0` on the empty list. -/
def cyclicBlockSum (w : List ℤ) (i₀ s : ℕ) : ℤ :=
  if h : w.length = 0 then 0
  else ∑ t ∈ Finset.range (s + 1), w[(i₀ + t) % w.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))

/-- Definitional unfolding of `cyclicBlockSum`. -/
theorem cyclicBlockSum_def (w : List ℤ) (i₀ s : ℕ) :
    cyclicBlockSum w i₀ s =
      if h : w.length = 0 then 0
      else
        ∑ t ∈ Finset.range (s + 1),
          w[(i₀ + t) % w.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h)) := by
  rfl

/-- Evaluation of `cyclicBlockSum` on the empty list. -/
@[simp]
theorem cyclicBlockSum_nil (i₀ s : ℕ) : cyclicBlockSum [] i₀ s = 0 := by
  simp [cyclicBlockSum_def]

/-- Evaluation of `cyclicBlockSum` on a nonempty list. -/
theorem cyclicBlockSum_of_ne_nil {w : List ℤ} (hw : w ≠ []) (i₀ s : ℕ) :
    cyclicBlockSum w i₀ s =
      ∑ t ∈ Finset.range (s + 1),
        w[(i₀ + t) % w.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hw)) := by
  have hlen : w.length ≠ 0 := by simp [hw]
  simp [cyclicBlockSum_def, hlen]

/-- A cyclic block sum depends only on the starting index modulo `w.length`. -/
theorem cyclicBlockSum_mod (w : List ℤ) (i₀ s : ℕ) :
    cyclicBlockSum w (i₀ % w.length) s = cyclicBlockSum w i₀ s := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [cyclicBlockSum_of_ne_nil hw, cyclicBlockSum_of_ne_nil hw]
    exact Finset.sum_congr rfl fun t _ ↦ by congr 1; simp [Nat.add_mod]

/-- Cyclic block sums of a rotated list shift the starting index. -/
theorem cyclicBlockSum_rotate (w : List ℤ) (k i₀ s : ℕ) :
    cyclicBlockSum (w.rotate k) i₀ s = cyclicBlockSum w (i₀ + k) s := by
  by_cases hw : w = []
  · subst hw; simp
  · have hrot : w.rotate k ≠ [] := by simpa [List.rotate_eq_nil_iff] using hw
    rw [cyclicBlockSum_of_ne_nil hrot, cyclicBlockSum_of_ne_nil hw]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [List.getElem_rotate]
    congr 1
    rw [List.length_rotate, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega

/-- Shifting all entries of a list by a constant `c` shifts every cyclic block sum of length
`s + 1` by `(s + 1) * c`. -/
theorem cyclicBlockSum_map_add (w : List ℤ) (c : ℤ) (i₀ s : ℕ) :
    cyclicBlockSum (w.map (· + c)) i₀ s =
      if w = [] then 0 else cyclicBlockSum w i₀ s + ((s + 1 : ℕ) : ℤ) * c := by
  by_cases hw : w = []
  · subst hw; simp
  · have hmap : w.map (· + c) ≠ [] := by simpa using hw
    rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim),
      cyclicBlockSum_of_ne_nil hmap, cyclicBlockSum_of_ne_nil hw]
    have hsum :
        (∑ t ∈ Finset.range (s + 1),
          (w.map (· + c))[(i₀ + t) % (w.map (· + c)).length]'(
            Nat.mod_lt _ (List.length_pos_of_ne_nil hmap))) =
        ∑ t ∈ Finset.range (s + 1),
          (w[(i₀ + t) % w.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hw)) + c) :=
      Finset.sum_congr rfl fun t _ ↦ by simp
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A cyclic block sum of a reversed nonempty list equals a cyclic block sum of the original
list. -/
theorem cyclicBlockSum_reverse {w : List ℤ} (hw : w ≠ []) (i₀ s : ℕ) :
    cyclicBlockSum w.reverse i₀ s =
      cyclicBlockSum w ((w.length - 1 + w.length * (i₀ + s + 1)) - (i₀ + s)) s := by
  have hrev : w.reverse ≠ [] := by simpa using hw
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [cyclicBlockSum_of_ne_nil hrev, cyclicBlockSum_of_ne_nil hw, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_le : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [List.getElem_reverse]
  congr 1
  simp only [List.length_reverse, Nat.add_sub_cancel]
  have hle : (i₀ + (s - t)) % w.length < w.length := Nat.mod_lt _ hpos
  rw [← Nat.mod_eq_of_lt (show w.length - 1 - (i₀ + (s - t)) % w.length < w.length by omega)]
  have hcong :
      (w.length - 1 - (i₀ + (s - t)) % w.length + (i₀ + (s - t))) % w.length =
      (((w.length - 1 + w.length * (i₀ + s + 1)) - (i₀ + s) + t) + (i₀ + (s - t))) %
        w.length := by
    have hmul : i₀ + s ≤ w.length * (i₀ + s + 1) :=
      le_trans (by omega : i₀ + s ≤ 1 * (i₀ + s + 1)) (Nat.mul_le_mul_right _ hpos)
    have hR : ((w.length - 1 + w.length * (i₀ + s + 1)) - (i₀ + s) + t) + (i₀ + (s - t)) =
        w.length - 1 + w.length * (i₀ + s + 1) := by omega
    have hL : w.length - 1 - (i₀ + (s - t)) % w.length + (i₀ + (s - t)) =
        w.length - 1 + w.length * ((i₀ + (s - t)) / w.length) := by
      have := Nat.div_add_mod (i₀ + (s - t)) w.length; omega
    rw [hR, hL, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  exact Nat.ModEq.add_right_cancel' (i₀ + (s - t)) hcong

/-- A finite sequence of integers has small variation if it is nonempty and any two cyclic blocks
of the same size have sum difference at most `1`. -/
def HasSmallVariationList (w : List ℤ) : Prop :=
  w ≠ [] ∧ ∀ s : ℕ, ∀ i₀ j₀ : Fin w.length,
    |cyclicBlockSum w i₀.1 s - cyclicBlockSum w j₀.1 s| ≤ 1

/-- Definitional equality for `HasSmallVariationList`. -/
theorem hasSmallVariationList_def (w : List ℤ) :
    HasSmallVariationList w =
      (w ≠ [] ∧ ∀ s : ℕ, ∀ i₀ j₀ : Fin w.length,
        |cyclicBlockSum w i₀.1 s - cyclicBlockSum w j₀.1 s| ≤ 1) := by
  rfl

/-- Characterization of `HasSmallVariationList`. -/
theorem hasSmallVariationList_iff {w : List ℤ} :
    HasSmallVariationList w ↔
      w ≠ [] ∧ ∀ s : ℕ, ∀ i₀ j₀ : Fin w.length,
        |cyclicBlockSum w i₀.1 s - cyclicBlockSum w j₀.1 s| ≤ 1 := by
  rfl

/-- Small variation for arbitrary natural starting indices. -/
theorem HasSmallVariationList.abs_sub_le_one {w : List ℤ} (hw : HasSmallVariationList w)
    (s i₀ j₀ : ℕ) : |cyclicBlockSum w i₀ s - cyclicBlockSum w j₀ s| ≤ 1 := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw.1
  rw [← cyclicBlockSum_mod w i₀ s, ← cyclicBlockSum_mod w j₀ s]
  exact hw.2 s ⟨i₀ % w.length, Nat.mod_lt _ hpos⟩ ⟨j₀ % w.length, Nat.mod_lt _ hpos⟩

/-- Small variation is invariant under cyclic rotation. -/
theorem hasSmallVariationList_rotate (w : List ℤ) (k : ℕ) :
    HasSmallVariationList (w.rotate k) ↔ HasSmallVariationList w := by
  constructor
  · intro h
    have hw : w ≠ [] := by simpa [List.rotate_eq_nil_iff] using h.1
    refine ⟨hw, fun s i₀ j₀ ↦ ?_⟩
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    have h1 := h.abs_sub_le_one s (i₀.1 + w.length * k - k) (j₀.1 + w.length * k - k)
    rw [cyclicBlockSum_rotate, cyclicBlockSum_rotate] at h1
    have hk : k ≤ w.length * k := Nat.le_mul_of_pos_left k hpos
    have hshift : ∀ a : ℕ,
        cyclicBlockSum w (a + w.length * k - k + k) s = cyclicBlockSum w a s := by
      intro a
      rw [← cyclicBlockSum_mod w (a + w.length * k - k + k),
        show a + w.length * k - k + k = a + w.length * k by omega,
        Nat.add_mul_mod_self_left, cyclicBlockSum_mod]
    simpa [hshift] using h1
  · intro h
    refine ⟨by simpa [List.rotate_eq_nil_iff] using h.1, fun s i₀ j₀ ↦ ?_⟩
    rw [cyclicBlockSum_rotate, cyclicBlockSum_rotate]
    exact h.abs_sub_le_one s (i₀.1 + k) (j₀.1 + k)

/-- Small variation is invariant under cyclic rotation equivalence. -/
theorem hasSmallVariationList_of_isRotated {w w' : List ℤ} (h : w ~r w') :
    HasSmallVariationList w ↔ HasSmallVariationList w' := by
  rcases h with ⟨k, rfl⟩
  exact (hasSmallVariationList_rotate w k).symm

/-- Small variation is invariant under list reversal. -/
theorem hasSmallVariationList_reverse (w : List ℤ) :
    HasSmallVariationList w.reverse ↔ HasSmallVariationList w := by
  have imp : ∀ u : List ℤ, HasSmallVariationList u → HasSmallVariationList u.reverse := by
    intro u hu
    refine ⟨by simpa using hu.1, fun s i₀ j₀ ↦ ?_⟩
    rw [cyclicBlockSum_reverse hu.1, cyclicBlockSum_reverse hu.1]
    exact hu.abs_sub_le_one s _ _
  exact ⟨fun h ↦ by simpa using imp w.reverse h, imp w⟩

/-- Small variation is invariant under adding a constant `c` to every entry. -/
theorem hasSmallVariationList_map_add (w : List ℤ) (c : ℤ) :
    HasSmallVariationList (w.map (· + c)) ↔ HasSmallVariationList w := by
  constructor
  · intro h
    have hw : w ≠ [] := by simpa using h.1
    refine ⟨hw, fun s i₀ j₀ ↦ ?_⟩
    have h1 := h.2 s ⟨i₀.1, by simp⟩ ⟨j₀.1, by simp⟩
    rw [cyclicBlockSum_map_add, cyclicBlockSum_map_add,
      ite_eq_right_iff.mpr (fun h0 ↦ (hw h0).elim),
      ite_eq_right_iff.mpr (fun h0 ↦ (hw h0).elim)] at h1
    simpa [add_sub_add_right_eq_sub] using h1
  · intro h
    refine ⟨by simpa using h.1, fun s i₀ j₀ ↦ ?_⟩
    rw [cyclicBlockSum_map_add, cyclicBlockSum_map_add,
      ite_eq_right_iff.mpr (fun h0 ↦ (h.1 h0).elim),
      ite_eq_right_iff.mpr (fun h0 ↦ (h.1 h0).elim),
      add_sub_add_right_eq_sub]
    exact h.2 s ⟨i₀.1, by simpa using i₀.2⟩ ⟨j₀.1, by simpa using j₀.2⟩

/-- A necklace of integers has small variation if its representative list does. -/
def HasSmallVariation (ω : Cycle ℤ) : Prop :=
  Quotient.liftOn ω HasSmallVariationList
    (fun _ _ h ↦ propext (hasSmallVariationList_of_isRotated h))

/-- Definitional equality for `HasSmallVariation`. -/
theorem hasSmallVariation_def (ω : Cycle ℤ) :
    HasSmallVariation ω =
      Quotient.liftOn ω HasSmallVariationList
        (fun _ _ h ↦ propext (hasSmallVariationList_of_isRotated h)) := by
  rfl

/-- Evaluation of `HasSmallVariation` on a list representative. -/
@[simp]
theorem hasSmallVariation_ofList (w : List ℤ) :
    HasSmallVariation (w : Cycle ℤ) ↔ HasSmallVariationList w := by
  rfl

/-- Small variation of a necklace is invariant under reversal. -/
@[simp]
theorem hasSmallVariation_reverse (ω : Cycle ℤ) :
    HasSmallVariation ω.reverse ↔ HasSmallVariation ω := by
  induction ω using Quotient.inductionOn with
  | h w =>
    change HasSmallVariation (w : Cycle ℤ).reverse ↔ HasSmallVariation (w : Cycle ℤ)
    rw [Cycle.reverse_coe, hasSmallVariation_ofList, hasSmallVariation_ofList]
    exact hasSmallVariationList_reverse w

/-! ## Primitivity for lists and necklaces -/

private theorem rotate_mul_eq_self {α : Type*} {w : List α} {a : ℕ} (ha : w.rotate a = w) :
    ∀ m : ℕ, w.rotate (a * m) = w
  | 0 => by simp
  | m + 1 => by rw [Nat.mul_succ, ← List.rotate_rotate, rotate_mul_eq_self ha m, ha]

private theorem rotate_gcd_eq_self {α : Type*} {w : List α} :
    ∀ a b : ℕ, w.rotate a = w → w.rotate b = w → w.rotate (Nat.gcd a b) = w := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha hb
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simpa using hb
    · rw [Nat.gcd_rec]
      have hmod : w.rotate (b % a) = w := by
        apply List.rotate_injective (a * (b / a))
        dsimp only
        rw [List.rotate_rotate, Nat.add_comm, Nat.div_add_mod, hb,
          rotate_mul_eq_self ha (b / a)]
      exact ih (b % a) (Nat.mod_lt b ha0) a hmod ha

private theorem getElem_eq_getElem_mod_of_rotate {α : Type*} {w : List α} {g : ℕ}
    (hg0 : 0 < g) (hrot : w.rotate g = w) (hdiv : g ∣ w.length) :
    ∀ i (hi : i < w.length), w[i] = w[i % g]'(lt_of_lt_of_le (Nat.mod_lt i hg0)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) hdiv)) := by
  have step : ∀ q r (hqr : q * g + r < w.length), w[q * g + r] = w[r]'(by omega) := by
    intro q
    induction q with
    | zero => intro r _; simp
    | succ q ih =>
      intro r hqr
      have hlt : q * g + r < w.length := by
        have hstep_eq : (q + 1) * g + r = q * g + r + g := by ring
        omega
      have h1 : (w.rotate g)[q * g + r]'(by simpa [List.length_rotate] using hlt) =
          w[q * g + r] := by
        simp [hrot]
      rw [List.getElem_rotate] at h1
      have hmod : (q * g + r + g) % w.length = (q + 1) * g + r := by
        have hstep_eq : q * g + r + g = (q + 1) * g + r := by ring
        rw [hstep_eq, Nat.mod_eq_of_lt hqr]
      exact (by simpa [hmod] using h1 : w[(q + 1) * g + r] = w[q * g + r]).trans (ih r hlt)
  intro i hi
  have hEq : (i / g) * g + i % g = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i g
  simpa [hEq] using step (i / g) (i % g) (by omega)

private theorem flatten_replicate_eq_of_getElem_mod {α : Type*} (u : List α) (hu : 0 < u.length) :
    ∀ (m : ℕ) (v : List α), v.length = m * u.length →
      (∀ i (hi : i < v.length), v[i] = u[i % u.length]'(Nat.mod_lt i hu)) →
      (List.replicate m u).flatten = v := by
  intro m
  induction m with
  | zero =>
    intro v hv _
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hv
    simp [hv]
  | succ m ih =>
    intro v hv hget
    rw [List.replicate_succ, List.flatten_cons]
    have hle : u.length ≤ v.length := by rw [hv, Nat.succ_mul]; omega
    have htake : v.take u.length = u := by
      refine List.ext_getElem (by simp [hle]) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_take, hget i (lt_of_lt_of_le hi₂ hle)]
      congr 1; exact Nat.mod_eq_of_lt hi₂
    have hdrop_len : (v.drop u.length).length = m * u.length := by
      rw [List.length_drop, hv, Nat.succ_mul]; omega
    have hdrop : (List.replicate m u).flatten = v.drop u.length := by
      refine ih (v.drop u.length) hdrop_len fun i hi ↦ ?_
      rw [List.getElem_drop, hget (u.length + i) (by rw [List.length_drop] at hi; omega)]
      congr 1; rw [Nat.add_mod_left]
    rw [hdrop]
    calc u ++ v.drop u.length = v.take u.length ++ v.drop u.length := by rw [htake]
      _ = v := List.take_append_drop u.length v

/-- A list is primitive iff it is nonempty and is not a concatenation power `u^d` with `d ≥ 2`. -/
theorem isPrimitive_iff_not_concat_pow {α : Type*} {w : List α} :
    w.IsPrimitive ↔
      w ≠ [] ∧ ∀ (u : List α) (d : ℕ), 2 ≤ d → (List.replicate d u).flatten ≠ w := by
  rw [List.isPrimitive_iff]
  constructor
  · rintro ⟨hw, hrot⟩
    refine ⟨hw, fun u d hd hflat ↦ ?_⟩
    have hu : u ≠ [] := fun h0 ↦ hw (by subst h0; simpa using hflat.symm)
    have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
    have hlen : w.length = d * u.length := by
      rw [← hflat, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hlt : u.length < w.length := by
      rw [hlen]; exact lt_mul_of_one_lt_left hu_pos (by omega)
    have hwr : w.rotate u.length = w := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      calc w.rotate u.length
          = (u ++ (List.replicate d' u).flatten).rotate u.length := by
              rw [← hflat, List.replicate_succ, List.flatten_cons]
        _ = (List.replicate d' u).flatten ++ u := List.rotate_append_length_eq u _
        _ = (List.replicate d' u ++ [u]).flatten := by
              rw [List.flatten_append, List.flatten_singleton]
        _ = (List.replicate (d' + 1) u).flatten := by rw [List.replicate_succ']
        _ = w := hflat
    exact hrot u.length hu_pos hlt hwr
  · rintro ⟨hw, hpow⟩
    refine ⟨hw, fun k hk0 hk hrot ↦ ?_⟩
    set g := Nat.gcd k w.length with hg_def
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left w.length hk0
    have hgdvd : g ∣ w.length := Nat.gcd_dvd_right k w.length
    have hglt : g < w.length :=
      lt_of_le_of_lt (Nat.le_of_dvd hk0 (Nat.gcd_dvd_left k w.length)) hk
    have hrot_g : w.rotate g = w :=
      rotate_gcd_eq_self k w.length hrot (List.rotate_length w)
    set d := w.length / g with hd_def
    have hmul : d * g = w.length := Nat.div_mul_cancel hgdvd
    have hd2 : 2 ≤ d := by
      by_contra hlt2
      have : w.length ≤ g :=
        calc w.length = d * g := hmul.symm
          _ ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
          _ = g := one_mul g
      omega
    set u := w.take g with hu_def
    have hulen : u.length = g := by rw [hu_def, List.length_take, Nat.min_eq_left (le_of_lt hglt)]
    have hflat : (List.replicate d u).flatten = w := by
      refine flatten_replicate_eq_of_getElem_mod u (by omega) d w (by rw [hulen, hmul]) ?_
      intro i hi
      have hstep := getElem_eq_getElem_mod_of_rotate hg0 hrot_g hgdvd i hi
      have hmin : min g w.length = g := Nat.min_eq_left (le_of_lt hglt)
      simpa [hu_def, hmin] using hstep
    exact hpow u d hd2 hflat

/-- Primitivity of a list is invariant under cyclic rotation. -/
theorem isPrimitive_rotate {α : Type*} {w : List α} (k : ℕ) :
    (w.rotate k).IsPrimitive ↔ w.IsPrimitive := by
  simp only [List.isPrimitive_iff, List.length_rotate]
  refine and_congr (not_congr List.rotate_eq_nil_iff) ?_
  refine forall₃_congr fun d _ _ ↦ not_congr ?_
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, List.rotate_eq_rotate]

/-- Primitivity of a list is invariant under cyclic rotation equivalence. -/
theorem isPrimitive_of_isRotated {α : Type*} {w w' : List α} (h : w ~r w') :
    w.IsPrimitive ↔ w'.IsPrimitive := by
  rcases h with ⟨k, rfl⟩
  exact (isPrimitive_rotate k).symm

/-- Mapping a list by an injective function preserves and reflects primitivity. -/
theorem isPrimitive_map_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {w : List α} : (w.map f).IsPrimitive ↔ w.IsPrimitive := by
  simp only [List.isPrimitive_iff, List.length_map]
  refine and_congr (not_congr List.map_eq_nil_iff) ?_
  refine forall₃_congr fun d _ _ ↦ not_congr ?_
  rw [← List.map_rotate, (List.map_injective_iff.mpr hf).eq_iff]

/-- Adding a constant `c` to every entry preserves and reflects list primitivity. -/
theorem isPrimitive_map_add {w : List ℤ} (c : ℤ) :
    (w.map (· + c)).IsPrimitive ↔ w.IsPrimitive :=
  isPrimitive_map_of_injective (add_left_injective c)

/-- Primitivity of a list is invariant under reversal. -/
theorem isPrimitive_reverse {α : Type*} {w : List α} :
    w.reverse.IsPrimitive ↔ w.IsPrimitive := by
  simp only [List.isPrimitive_iff, List.length_reverse]
  refine and_congr (not_congr List.reverse_eq_nil_iff) ?_
  constructor
  · intro h d hd0 hd hrot
    apply h (w.length - d) (by omega) (by omega)
    rw [List.rotate_reverse, Nat.mod_eq_of_lt (by omega : w.length - d < w.length),
      show w.length - (w.length - d) = d by omega, hrot]
  · intro h d hd0 hd hrot
    rw [List.rotate_reverse, Nat.mod_eq_of_lt hd, List.reverse_inj] at hrot
    exact h (w.length - d) (by omega) (by omega) hrot

/-- A primitive list whose entries are all equal to `a` must be the singleton `[a]`. -/
theorem eq_singleton_of_isPrimitive_of_forall_eq {α : Type*} {w : List α}
    (hw : w.IsPrimitive) {a : α} (ha : ∀ x ∈ w, x = a) : w = [a] := by
  rw [List.isPrimitive_iff] at hw
  have hrep : w = List.replicate w.length a := List.eq_replicate_iff.mpr ⟨rfl, ha⟩
  have hlen : w.length = 1 := by
    by_contra hne
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw.1
    have hrot : w.rotate 1 = w := by
      conv_lhs => rw [hrep]
      rw [List.rotate_replicate, ← hrep]
    exact hw.2 1 Nat.one_pos (by omega) hrot
  rw [hrep, hlen]; rfl

/-- A singleton list is always primitive. -/
theorem isPrimitive_singleton {α : Type*} (a : α) : ([a] : List α).IsPrimitive := by
  rw [List.isPrimitive_iff]
  exact ⟨List.cons_ne_nil a [], fun d hd0 hd ↦ by simp at hd; omega⟩

/-- A necklace of integers is primitive if its representative list is primitive. -/
def IsPrimitiveNecklace (ω : Cycle ℤ) : Prop :=
  Quotient.liftOn ω List.IsPrimitive (fun _ _ h ↦ propext (isPrimitive_of_isRotated h))

/-- Definitional equality for `IsPrimitiveNecklace`. -/
theorem isPrimitiveNecklace_def (ω : Cycle ℤ) :
    IsPrimitiveNecklace ω =
      Quotient.liftOn ω List.IsPrimitive (fun _ _ h ↦ propext (isPrimitive_of_isRotated h)) := by
  rfl

/-- Evaluation of `IsPrimitiveNecklace` on a list representative. -/
@[simp]
theorem isPrimitiveNecklace_ofList (w : List ℤ) :
    IsPrimitiveNecklace (w : Cycle ℤ) ↔ w.IsPrimitive := by
  rfl

/-- Primitivity of a necklace is invariant under reversal. -/
@[simp]
theorem isPrimitiveNecklace_reverse (ω : Cycle ℤ) :
    IsPrimitiveNecklace ω.reverse ↔ IsPrimitiveNecklace ω := by
  induction ω using Quotient.inductionOn with
  | h w =>
    change IsPrimitiveNecklace (w : Cycle ℤ).reverse ↔ IsPrimitiveNecklace (w : Cycle ℤ)
    rw [Cycle.reverse_coe, isPrimitiveNecklace_ofList, isPrimitiveNecklace_ofList]
    exact isPrimitive_reverse

/-! ## Constant-shift action on necklaces -/

/-- Shifting every entry of a necklace by a constant integer `c`. -/
def mapAddCycle (c : ℤ) (ω : Cycle ℤ) : Cycle ℤ :=
  Cycle.map (· + c) ω

/-- Definitional equality for `mapAddCycle`. -/
theorem mapAddCycle_def (c : ℤ) : mapAddCycle c = Cycle.map (· + c) := by
  rfl

/-- Evaluation of `mapAddCycle` on a list representative. -/
@[simp]
theorem mapAddCycle_ofList (c : ℤ) (w : List ℤ) :
    mapAddCycle c (w : Cycle ℤ) = (w.map (· + c) : Cycle ℤ) :=
  Cycle.map_coe (· + c) w

/-- Membership in a shifted necklace. -/
@[simp]
theorem mem_mapAddCycle_iff (c : ℤ) (ω : Cycle ℤ) (y : ℤ) :
    y ∈ mapAddCycle c ω ↔ y - c ∈ ω := by
  rw [mapAddCycle_def, Cycle.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ ↦ by subst h; simpa using ha, fun h ↦ ⟨y - c, h, sub_add_cancel y c⟩⟩

/-- Composition of constant shifts on necklaces adds the shifts. -/
@[simp]
theorem mapAddCycle_mapAddCycle (c₁ c₂ : ℤ) (ω : Cycle ℤ) :
    mapAddCycle c₁ (mapAddCycle c₂ ω) = mapAddCycle (c₂ + c₁) ω := by
  induction ω using Quotient.inductionOn with
  | h w =>
    change mapAddCycle c₁ (mapAddCycle c₂ (w : Cycle ℤ)) = mapAddCycle (c₂ + c₁) (w : Cycle ℤ)
    simp only [mapAddCycle_ofList, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ ↦ add_assoc x c₂ c₁

/-- Shifting by `0` is the identity on necklaces. -/
@[simp]
theorem mapAddCycle_zero (ω : Cycle ℤ) : mapAddCycle 0 ω = ω := by
  induction ω using Quotient.inductionOn with
  | h w => change mapAddCycle 0 (w : Cycle ℤ) = (w : Cycle ℤ); simp

/-- `mapAddCycle c` is injective. -/
theorem mapAddCycle_injective (c : ℤ) : Function.Injective (mapAddCycle c) := by
  intro ω₁ ω₂ h
  simpa using congrArg (mapAddCycle (-c)) h

/-- Small variation of a necklace is invariant under constant shifts. -/
@[simp]
theorem hasSmallVariation_mapAddCycle (c : ℤ) (ω : Cycle ℤ) :
    HasSmallVariation (mapAddCycle c ω) ↔ HasSmallVariation ω := by
  induction ω using Quotient.inductionOn with
  | h w =>
    change HasSmallVariation (mapAddCycle c (w : Cycle ℤ)) ↔ HasSmallVariation (w : Cycle ℤ)
    rw [mapAddCycle_ofList, hasSmallVariation_ofList, hasSmallVariation_ofList]
    exact hasSmallVariationList_map_add w c

/-- Primitivity of a necklace is invariant under constant shifts. -/
@[simp]
theorem isPrimitiveNecklace_mapAddCycle (c : ℤ) (ω : Cycle ℤ) :
    IsPrimitiveNecklace (mapAddCycle c ω) ↔ IsPrimitiveNecklace ω := by
  induction ω using Quotient.inductionOn with
  | h w =>
    change IsPrimitiveNecklace (mapAddCycle c (w : Cycle ℤ)) ↔ IsPrimitiveNecklace (w : Cycle ℤ)
    rw [mapAddCycle_ofList, isPrimitiveNecklace_ofList, isPrimitiveNecklace_ofList]
    exact isPrimitive_map_add c

/-! ## The necklace sets `NecklaceN`, `NecklaceNPrime`, and `NecklaceNStar` -/

/-- The set `\mathcal{N}` of primitive small-variation necklaces of positive integers together
with the trivial necklace `[0]`. -/
def NecklaceN : Set (Cycle ℤ) :=
  {ω | HasSmallVariation ω ∧ IsPrimitiveNecklace ω ∧
    ((∀ x ∈ ω, (0 : ℤ) < x) ∨ ω = (([0] : List ℤ) : Cycle ℤ))}

/-- Definitional equality for `NecklaceN`. -/
theorem necklaceN_def :
    NecklaceN = {ω | HasSmallVariation ω ∧ IsPrimitiveNecklace ω ∧
      ((∀ x ∈ ω, (0 : ℤ) < x) ∨ ω = (([0] : List ℤ) : Cycle ℤ))} := by
  rfl

/-- Membership characterization for `NecklaceN`. -/
@[simp]
theorem mem_necklaceN_iff {ω : Cycle ℤ} :
    ω ∈ NecklaceN ↔ HasSmallVariation ω ∧ IsPrimitiveNecklace ω ∧
      ((∀ x ∈ ω, (0 : ℤ) < x) ∨ ω = (([0] : List ℤ) : Cycle ℤ)) := by
  rfl

/-- The set `\mathcal{N}' = \mathcal{N} \setminus \{[0], [1]\}`. -/
def NecklaceNPrime : Set (Cycle ℤ) :=
  NecklaceN \ {(([0] : List ℤ) : Cycle ℤ), (([1] : List ℤ) : Cycle ℤ)}

/-- Definitional equality for `NecklaceNPrime`. -/
theorem necklaceNPrime_def :
    NecklaceNPrime = NecklaceN \ {(([0] : List ℤ) : Cycle ℤ), (([1] : List ℤ) : Cycle ℤ)} := by
  rfl

/-- Membership characterization for `NecklaceNPrime`. -/
@[simp]
theorem mem_necklaceNPrime_iff {ω : Cycle ℤ} :
    ω ∈ NecklaceNPrime ↔
      ω ∈ NecklaceN ∧ ω ≠ (([0] : List ℤ) : Cycle ℤ) ∧ ω ≠ (([1] : List ℤ) : Cycle ℤ) := by
  simp [necklaceNPrime_def]

/-- The set `\mathcal{N}^*` of primitive small-variation necklaces with entries in `{0, 1}`
excluding `[0]` and `[1]`. -/
def NecklaceNStar : Set (Cycle ℤ) :=
  {ω | HasSmallVariation ω ∧ IsPrimitiveNecklace ω ∧
    (∀ x ∈ ω, x = 0 ∨ x = 1) ∧
    ω ≠ (([0] : List ℤ) : Cycle ℤ) ∧ ω ≠ (([1] : List ℤ) : Cycle ℤ)}

/-- Definitional equality for `NecklaceNStar`. -/
theorem necklaceNStar_def :
    NecklaceNStar = {ω | HasSmallVariation ω ∧ IsPrimitiveNecklace ω ∧
      (∀ x ∈ ω, x = 0 ∨ x = 1) ∧
      ω ≠ (([0] : List ℤ) : Cycle ℤ) ∧ ω ≠ (([1] : List ℤ) : Cycle ℤ)} := by
  rfl

/-- Membership characterization for `NecklaceNStar`. -/
@[simp]
theorem mem_necklaceNStar_iff {ω : Cycle ℤ} :
    ω ∈ NecklaceNStar ↔
      HasSmallVariation ω ∧ IsPrimitiveNecklace ω ∧
      (∀ x ∈ ω, x = 0 ∨ x = 1) ∧
      ω ≠ (([0] : List ℤ) : Cycle ℤ) ∧ ω ≠ (([1] : List ℤ) : Cycle ℤ) := by
  rfl

/-- Any singleton list `[m]` has small variation. -/
theorem hasSmallVariationList_singleton (m : ℤ) : HasSmallVariationList [m] := by
  refine ⟨List.cons_ne_nil m [], fun s i₀ j₀ ↦ ?_⟩
  have hlen : ([m] : List ℤ).length = 1 := rfl
  have hi : i₀.1 = 0 := by have := i₀.2; omega
  have hj : j₀.1 = 0 := by have := j₀.2; omega
  rw [hi, hj]
  simp

/-- `[0]` belongs to `NecklaceN`. -/
theorem zero_mem_necklaceN : (([0] : List ℤ) : Cycle ℤ) ∈ NecklaceN :=
  ⟨hasSmallVariationList_singleton 0, isPrimitive_singleton 0, Or.inr rfl⟩

/-- `[1]` belongs to `NecklaceN`. -/
theorem one_mem_necklaceN : (([1] : List ℤ) : Cycle ℤ) ∈ NecklaceN := by
  refine ⟨hasSmallVariationList_singleton 1, isPrimitive_singleton 1, Or.inl fun x hx ↦ ?_⟩
  rw [Cycle.mem_coe_iff, List.mem_singleton] at hx; omega

/-- `[2]` belongs to `NecklaceNPrime`. -/
theorem two_mem_necklaceNPrime : (([2] : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime := by
  rw [mem_necklaceNPrime_iff]
  refine ⟨⟨hasSmallVariationList_singleton 2, isPrimitive_singleton 2,
    Or.inl fun x hx ↦ by rw [Cycle.mem_coe_iff, List.mem_singleton] at hx; omega⟩, ?_, ?_⟩
  · intro h; rw [Cycle.coe_eq_coe, List.isRotated_singleton_iff] at h; simp at h
  · intro h; rw [Cycle.coe_eq_coe, List.isRotated_singleton_iff] at h; simp at h

/-- `NecklaceNPrime` is a subset of `NecklaceN`. -/
theorem necklaceNPrime_subset_necklaceN : NecklaceNPrime ⊆ NecklaceN :=
  Set.sdiff_subset

/-- Every entry of a necklace in `NecklaceN` is nonnegative. -/
theorem nonneg_of_mem_necklaceN {ω : Cycle ℤ} (hω : ω ∈ NecklaceN) {x : ℤ} (hx : x ∈ ω) :
    0 ≤ x := by
  rcases hω.2.2 with hpos | rfl
  · exact le_of_lt (hpos x hx)
  · rw [Cycle.mem_coe_iff, List.mem_singleton] at hx; omega

/-- Every entry of a necklace in `NecklaceNPrime` is strictly positive. -/
theorem pos_of_mem_necklaceNPrime {ω : Cycle ℤ} (hω : ω ∈ NecklaceNPrime) {x : ℤ} (hx : x ∈ ω) :
    0 < x := by
  rw [mem_necklaceNPrime_iff] at hω
  rcases hω.1.2.2 with hpos | hzero
  · exact hpos x hx
  · exact (hω.2.1 hzero).elim

/-- Any list representative of a necklace in `NecklaceN` is nonempty. -/
theorem ne_nil_of_mem_necklaceN {w : List ℤ} (hw : (w : Cycle ℤ) ∈ NecklaceN) : w ≠ [] :=
  hw.1.1

/-- Every necklace in `NecklaceN` lifts to a list of natural numbers. -/
theorem exists_nat_list_of_mem_necklaceN {ω : Cycle ℤ} (hω : ω ∈ NecklaceN) :
    ∃ w : List ℕ, (w.map Int.ofNat : Cycle ℤ) = ω := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep ω
  refine ⟨l.map Int.toNat, ?_⟩
  change (((l.map Int.toNat).map Int.ofNat : List ℤ) : Cycle ℤ) = (l : Cycle ℤ)
  congr 1
  rw [List.map_map]
  refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id l)
  exact Int.toNat_of_nonneg (nonneg_of_mem_necklaceN hω (Cycle.mem_coe_iff.mpr hx))

/-! ## Consecutive-integer property and shift bijections -/

/-- Every small-variation list contains at most two integers, and they are consecutive. -/
theorem exists_consecutive_of_hasSmallVariationList {w : List ℤ} (hw : HasSmallVariationList w) :
    ∃ m : ℤ, ∀ x ∈ w, x = m ∨ x = m + 1 := by
  have hne : w.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hw.1
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  set m := w.toFinset.min' hne with hm_def
  have hm_mem : m ∈ w := List.mem_toFinset.mp (Finset.min'_mem _ hne)
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := List.getElem_of_mem hm_mem
  refine ⟨m, fun x hx ↦ ?_⟩
  have hle : m ≤ x := Finset.min'_le _ x (List.mem_toFinset.mpr hx)
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.getElem_of_mem hx
  have hdiff := hw.2 0 ⟨i₀, hi₀_lt⟩ ⟨j₀, hj₀_lt⟩
  rw [cyclicBlockSum_of_ne_nil hw.1, cyclicBlockSum_of_ne_nil hw.1] at hdiff
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero,
    Nat.mod_eq_of_lt hi₀_lt, Nat.mod_eq_of_lt hj₀_lt, hi₀_eq, hj₀_eq] at hdiff
  rw [abs_le] at hdiff
  omega

/-- Every element of `NecklaceNStar` contains `0`. -/
theorem zero_mem_of_mem_necklaceNStar {ω : Cycle ℤ} (hω : ω ∈ NecklaceNStar) : (0 : ℤ) ∈ ω := by
  by_contra h0
  obtain ⟨w, rfl⟩ := Quotient.exists_rep ω
  change (0 : ℤ) ∉ (w : Cycle ℤ) at h0
  rw [Cycle.mem_coe_iff] at h0
  have hall1 : ∀ x ∈ w, x = 1 := fun x hx ↦
    (hω.2.2.1 x (Cycle.mem_coe_iff.mpr hx)).resolve_left fun hx0 ↦ h0 (hx0 ▸ hx)
  exact hω.2.2.2.2 (congrArg Cycle.ofList (eq_singleton_of_isPrimitive_of_forall_eq hω.2.1 hall1))

/-- Every element of `NecklaceNStar` contains `1`. -/
theorem one_mem_of_mem_necklaceNStar {ω : Cycle ℤ} (hω : ω ∈ NecklaceNStar) : (1 : ℤ) ∈ ω := by
  by_contra h1
  obtain ⟨w, rfl⟩ := Quotient.exists_rep ω
  change (1 : ℤ) ∉ (w : Cycle ℤ) at h1
  rw [Cycle.mem_coe_iff] at h1
  have hall0 : ∀ x ∈ w, x = 0 := fun x hx ↦
    (hω.2.2.1 x (Cycle.mem_coe_iff.mpr hx)).resolve_right fun hx1 ↦ h1 (hx1 ▸ hx)
  exact hω.2.2.2.1 (congrArg Cycle.ofList (eq_singleton_of_isPrimitive_of_forall_eq hω.2.1 hall0))

/-- `NecklaceNPrime` and `NecklaceNStar` are disjoint. -/
theorem disjoint_necklaceNPrime_necklaceNStar : Disjoint NecklaceNPrime NecklaceNStar := by
  rw [Set.disjoint_left]
  intro ω hP hS
  have := pos_of_mem_necklaceNPrime hP (zero_mem_of_mem_necklaceNStar hS)
  omega

/-- Shifting any necklace in `NecklaceNPrime ∪ NecklaceNStar` by `+1` yields a necklace in
`NecklaceNPrime`. -/
theorem shift_add_one_mem_necklaceNPrime {ω : Cycle ℤ}
    (hω : ω ∈ NecklaceNPrime ∪ NecklaceNStar) : mapAddCycle 1 ω ∈ NecklaceNPrime := by
  rw [mem_necklaceNPrime_iff, mem_necklaceN_iff]
  rcases hω with hP | hS
  · have hP' := mem_necklaceNPrime_iff.mp hP
    refine ⟨⟨by simpa using hP'.1.1, by simpa using hP'.1.2.1, Or.inl fun y hy ↦ ?_⟩, ?_, ?_⟩
    · rw [mem_mapAddCycle_iff] at hy; have := pos_of_mem_necklaceNPrime hP hy; omega
    · intro h0
      have hmem0 : (0 - 1 : ℤ) ∈ ω := (mem_mapAddCycle_iff 1 ω 0).mp (by rw [h0]; simp)
      have := pos_of_mem_necklaceNPrime hP hmem0; omega
    · intro h1
      have hmem1 : (1 - 1 : ℤ) ∈ ω := (mem_mapAddCycle_iff 1 ω 1).mp (by rw [h1]; simp)
      have := pos_of_mem_necklaceNPrime hP hmem1; omega
  · rw [mem_necklaceNStar_iff] at hS
    refine ⟨⟨by simpa using hS.1, by simpa using hS.2.1, Or.inl fun y hy ↦ ?_⟩, ?_, ?_⟩
    · rw [mem_mapAddCycle_iff] at hy; rcases hS.2.2.1 (y - 1) hy with h | h <;> omega
    · intro h0
      have hmem0 : (0 - 1 : ℤ) ∈ ω := (mem_mapAddCycle_iff 1 ω 0).mp (by rw [h0]; simp)
      rcases hS.2.2.1 (0 - 1) hmem0 with h | h <;> omega
    · intro h1; exact hS.2.2.2.1 (mapAddCycle_injective 1 (by simpa using h1))

/-- The image of `NecklaceNPrime` under `+1` is the set of necklaces in `NecklaceNPrime` with
all entries at least `2` except `[2]`. -/
theorem image_mapAddCycle_one_necklaceNPrime :
    mapAddCycle 1 '' NecklaceNPrime =
      {ω ∈ NecklaceNPrime | (∀ x ∈ ω, 2 ≤ x) ∧ ω ≠ (([2] : List ℤ) : Cycle ℤ)} := by
  ext ω
  constructor
  · rintro ⟨η, hη, rfl⟩
    refine ⟨shift_add_one_mem_necklaceNPrime (Or.inl hη), fun y hy ↦ ?_, fun h2 ↦ ?_⟩
    · rw [mem_mapAddCycle_iff] at hy; have := pos_of_mem_necklaceNPrime hη hy; omega
    · exact (mem_necklaceNPrime_iff.mp hη).2.2 (mapAddCycle_injective 1 (by simpa using h2))
  · rintro ⟨hω, hge2, hne2⟩
    refine ⟨mapAddCycle (-1) ω, ?_, by simp⟩
    have hω' := mem_necklaceNPrime_iff.mp hω
    rw [mem_necklaceNPrime_iff, mem_necklaceN_iff]
    refine ⟨⟨by simpa using hω'.1.1, by simpa using hω'.1.2.1, Or.inl fun y hy ↦ ?_⟩, ?_, ?_⟩
    · rw [mem_mapAddCycle_iff] at hy; have := hge2 (y - -1) hy; omega
    · intro h0; exact hω'.2.2 (mapAddCycle_injective (-1) (by simpa using h0))
    · intro h1; exact hne2 (mapAddCycle_injective (-1) (by simpa using h1))

/-- The image of `NecklaceNStar` under `+1` is the set of necklaces in `NecklaceNPrime`
containing `1`. -/
theorem image_mapAddCycle_one_necklaceNStar :
    mapAddCycle 1 '' NecklaceNStar = {ω ∈ NecklaceNPrime | (1 : ℤ) ∈ ω} := by
  ext ω
  constructor
  · rintro ⟨η, hη, rfl⟩
    refine ⟨shift_add_one_mem_necklaceNPrime (Or.inr hη), ?_⟩
    rw [mem_mapAddCycle_iff]
    simpa using zero_mem_of_mem_necklaceNStar hη
  · rintro ⟨hω, h1mem⟩
    refine ⟨mapAddCycle (-1) ω, ?_, by simp⟩
    have hω' := mem_necklaceNPrime_iff.mp hω
    rw [mem_necklaceNStar_iff]
    refine ⟨by simpa using hω'.1.1, by simpa using hω'.1.2.1, fun y hy ↦ ?_, ?_, ?_⟩
    · rw [mem_mapAddCycle_iff] at hy
      obtain ⟨w, hw⟩ := Quotient.exists_rep ω
      rw [← hw] at hω hω' h1mem hy
      obtain ⟨m, hm⟩ := exists_consecutive_of_hasSmallVariationList hω'.1.1
      have hypos : 0 < y - -1 := pos_of_mem_necklaceNPrime hω hy
      rcases hm 1 (Cycle.mem_coe_iff.mp h1mem) with rfl | hm1 <;>
      rcases hm (y - -1) (Cycle.mem_coe_iff.mp hy) with h | h <;> omega
    · intro h0; exact hω'.2.2 (mapAddCycle_injective (-1) (by simpa using h0))
    · intro h1
      have h2 : ω = (([2] : List ℤ) : Cycle ℤ) := mapAddCycle_injective (-1) (by simpa using h1)
      rw [h2, Cycle.mem_coe_iff, List.mem_singleton] at h1mem; omega

/-- Shifting by `+1` maps `NecklaceNPrime ∪ NecklaceNStar` bijectively onto
`NecklaceNPrime \ {[2]}`. -/
theorem bijOn_mapAddCycle_one_union :
    Set.BijOn (mapAddCycle 1) (NecklaceNPrime ∪ NecklaceNStar)
      (NecklaceNPrime \ {(([2] : List ℤ) : Cycle ℤ)}) := by
  refine ⟨?_, (mapAddCycle_injective 1).injOn, ?_⟩
  · intro ω hω
    refine ⟨shift_add_one_mem_necklaceNPrime hω, fun h2 ↦ ?_⟩
    have h1 : ω = (([1] : List ℤ) : Cycle ℤ) := mapAddCycle_injective 1 (by simpa using h2)
    rcases hω with hP | hS
    · exact (mem_necklaceNPrime_iff.mp hP).2.2 h1
    · exact (mem_necklaceNStar_iff.mp hS).2.2.2.2 h1
  · rintro ω ⟨hP, hne2⟩
    by_cases h1 : (1 : ℤ) ∈ ω
    · have hmem : ω ∈ mapAddCycle 1 '' NecklaceNStar := by
        rw [image_mapAddCycle_one_necklaceNStar]; exact ⟨hP, h1⟩
      rcases hmem with ⟨η, hη, rfl⟩
      exact ⟨η, Or.inr hη, rfl⟩
    · have hge2 : ∀ x ∈ ω, 2 ≤ x := fun x hx ↦ by
        have := pos_of_mem_necklaceNPrime hP hx
        have : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
        omega
      have hmem : ω ∈ mapAddCycle 1 '' NecklaceNPrime := by
        rw [image_mapAddCycle_one_necklaceNPrime]; exact ⟨hP, hge2, hne2⟩
      rcases hmem with ⟨η, hη, rfl⟩
      exact ⟨η, Or.inl hη, rfl⟩

/-- Shifting by `-1` maps `NecklaceNPrime` bijectively onto
`NecklaceNPrime ∪ NecklaceNStar ∪ {[1]}`. -/
theorem bijOn_mapAddCycle_neg_one_necklaceNPrime :
    Set.BijOn (mapAddCycle (-1)) NecklaceNPrime
      (NecklaceNPrime ∪ NecklaceNStar ∪ {(([1] : List ℤ) : Cycle ℤ)}) := by
  refine ⟨?_, (mapAddCycle_injective (-1)).injOn, ?_⟩
  · intro ω hω
    by_cases h2 : ω = (([2] : List ℤ) : Cycle ℤ)
    · right; rw [h2]; simp
    · left
      rcases bijOn_mapAddCycle_one_union.surjOn ⟨hω, h2⟩ with ⟨η, hη, rfl⟩
      simpa using hη
  · rintro η (hU | h1)
    · exact ⟨mapAddCycle 1 η, shift_add_one_mem_necklaceNPrime hU, by simp⟩
    · rw [Set.mem_singleton_iff] at h1; subst h1
      exact ⟨(([2] : List ℤ) : Cycle ℤ), two_mem_necklaceNPrime, by simp⟩

/-! ## Christoffel words, uniqueness, and palindromic symmetry -/

/-- The integral lower Christoffel word on `{m, m + 1}` with `x` occurrences of `m` and `y`
occurrences of `m + 1`. -/
def christoffelList (x y : ℕ) (m : ℤ) : List ℤ :=
  (List.lowerChristoffel x y).map fun b ↦ if b then m + 1 else m

/-- Definitional equality for `christoffelList`. -/
theorem christoffelList_def (x y : ℕ) (m : ℤ) :
    christoffelList x y m =
      (List.lowerChristoffel x y).map fun b ↦ if b then m + 1 else m := by
  rfl

/-- The Christoffel necklace represented by `christoffelList x y m`. -/
def christoffelNecklace (x y : ℕ) (m : ℤ) : Cycle ℤ :=
  (christoffelList x y m : Cycle ℤ)

/-- Definitional equality for `christoffelNecklace`. -/
theorem christoffelNecklace_def (x y : ℕ) (m : ℤ) :
    christoffelNecklace x y m = (christoffelList x y m : Cycle ℤ) := by
  rfl

/-- The length of `christoffelList x y m` is `x + y`. -/
@[simp]
theorem length_christoffelList (x y : ℕ) (m : ℤ) :
    (christoffelList x y m).length = x + y := by
  rw [christoffelList_def, List.length_map, List.length_lowerChristoffel]

private theorem boolToInt_injective (m : ℤ) :
    Function.Injective (fun b : Bool ↦ if b then m + 1 else m) := by
  intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp at h ⊢

/-- The number of occurrences of `m + 1` in `christoffelList x y m` is `y`. -/
@[simp]
theorem count_christoffelList_high (x y : ℕ) (m : ℤ) :
    (christoffelList x y m).count (m + 1) = y := by
  by_cases hpos : 0 < x + y
  · rw [christoffelList_def]
    have h1 := List.count_map_of_injective (List.lowerChristoffel x y)
      (fun b : Bool ↦ if b then m + 1 else m) (boolToInt_injective m) true
    simpa [← List.countTrue_def, List.countTrue_lowerChristoffel hpos] using h1
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy
    simp [christoffelList_def, List.lowerChristoffel_def]

/-- The number of occurrences of `m` in `christoffelList x y m` is `x`. -/
@[simp]
theorem count_christoffelList_low (x y : ℕ) (m : ℤ) :
    (christoffelList x y m).count m = x := by
  by_cases hpos : 0 < x + y
  · rw [christoffelList_def]
    have h1 := List.count_map_of_injective (List.lowerChristoffel x y)
      (fun b : Bool ↦ if b then m + 1 else m) (boolToInt_injective m) false
    have hsum : ∀ l : List Bool, l.count false + l.count true = l.length := fun l ↦ by
      induction l with
      | nil => simp
      | cons b tl ih => cases b <;> simp <;> omega
    have h2 := hsum (List.lowerChristoffel x y)
    rw [← List.countTrue_def, List.countTrue_lowerChristoffel hpos,
      List.length_lowerChristoffel] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    omega
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy
    simp [christoffelList_def, List.lowerChristoffel_def]

/-- Membership characterization for `christoffelList x y m`. -/
theorem mem_christoffelList_iff {x y : ℕ} {m a : ℤ} :
    a ∈ christoffelList x y m ↔ (0 < x ∧ a = m) ∨ (0 < y ∧ a = m + 1) := by
  constructor
  · intro ha
    rw [christoffelList_def, List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩
    cases b
    · left
      refine ⟨?_, rfl⟩
      have hpos : 0 < (christoffelList x y m).count m :=
        List.count_pos_iff.mpr (by rw [christoffelList_def, List.mem_map]; exact ⟨false, hb, rfl⟩)
      simpa using hpos
    · right
      refine ⟨?_, rfl⟩
      have hpos : 0 < (christoffelList x y m).count (m + 1) :=
        List.count_pos_iff.mpr (by rw [christoffelList_def, List.mem_map]; exact ⟨true, hb, rfl⟩)
      simpa using hpos
  · rintro (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact List.count_pos_iff.mp (by simpa using hx)
    · exact List.count_pos_iff.mp (by simpa using hy)

private theorem div_add_le_and_le (A B n : ℕ) (hn : 0 < n) :
    A / n + B / n ≤ (A + B) / n ∧ (A + B) / n ≤ A / n + B / n + 1 := by
  have hA := Nat.div_add_mod A n
  have hB := Nat.div_add_mod B n
  have hAm : A % n < n := Nat.mod_lt A hn
  have hBm : B % n < n := Nat.mod_lt B hn
  have hAB : A + B = n * (A / n + B / n) + (A % n + B % n) := by
    calc A + B = (n * (A / n) + A % n) + (n * (B / n) + B % n) := by rw [hA, hB]
      _ = n * (A / n + B / n) + (A % n + B % n) := by ring
  have hdiv : (A + B) / n = A / n + B / n + (A % n + B % n) / n := by
    rw [hAB, Nat.mul_add_div hn]
  have hmod : (A % n + B % n) / n ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hn]
    have hmul : 1 * n + (n - 1) = n + n - 1 := by omega
    omega
  constructor
  · rw [hdiv]; exact Nat.le_add_right _ _
  · rw [hdiv]; exact Nat.add_le_add_left hmod _

private theorem christoffel_step_mod {x y : ℕ} (hpos : 0 < x + y) (j : ℕ) :
    (((j % (x + y) + 1) * y) / (x + y) > ((j % (x + y)) * y) / (x + y)) ↔
      (((j + 1) * y) / (x + y) > (j * y) / (x + y)) := by
  set n := x + y
  have hdiv : j = (j / n) * n + j % n := by rw [Nat.mul_comm]; exact (Nat.div_add_mod j n).symm
  have h1 : (j + 1) * y = (j % n + 1) * y + n * ((j / n) * y) := by
    conv_lhs => rw [hdiv]
    ring
  have h2 : j * y = (j % n) * y + n * ((j / n) * y) := by
    conv_lhs => rw [hdiv]
    ring
  rw [h1, h2, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos]
  omega

/-- Every nonempty `christoffelList x y m` has small variation. -/
theorem hasSmallVariationList_christoffelList {x y : ℕ} (hpos : 0 < x + y) (m : ℤ) :
    HasSmallVariationList (christoffelList x y m) := by
  set n := x + y with hn_def
  have hne : christoffelList x y m ≠ [] := by
    rw [← List.length_pos_iff, length_christoffelList]; exact hpos
  have hstep : ∀ j : ℕ,
      (if decide (((j + 1) * y) / n > (j * y) / n) then (1 : ℤ) else 0) =
        ((((j + 1) * y) / n : ℕ) : ℤ) - (((j * y) / n : ℕ) : ℤ) := by
    intro j
    have hle : (j * y) / n ≤ ((j + 1) * y) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right y (Nat.le_succ j))
    have hle1 : ((j + 1) * y) / n ≤ (j * y) / n + 1 :=
      calc ((j + 1) * y) / n = (j * y + y) / n := by ring_nf
        _ ≤ (j * y + n) / n := Nat.div_le_div_right (Nat.add_le_add_left (by omega) _)
        _ = (j * y) / n + 1 := Nat.add_div_right (j * y) hpos
    split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  have hsum_eval : ∀ i₀ s : ℕ,
      cyclicBlockSum (christoffelList x y m) i₀ s =
        ((s + 1 : ℕ) : ℤ) * m +
          ((((i₀ + (s + 1)) * y) / n : ℕ) : ℤ) - (((i₀ * y) / n : ℕ) : ℤ) := by
    intro i₀ s
    rw [cyclicBlockSum_of_ne_nil hne]
    have hterm : ∀ t : ℕ,
        (christoffelList x y m)[(i₀ + t) % (christoffelList x y m).length]'(
          Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) =
        m + (if decide ((((i₀ + t) + 1) * y) / n > ((i₀ + t) * y) / n) then 1 else 0) := by
      intro t
      simp only [christoffelList_def, List.getElem_map, List.length_map,
        List.length_lowerChristoffel]
      rw [List.getElem_lowerChristoffel x y (Nat.mod_lt _ hpos)]
      have hiff := christoffel_step_mod hpos (i₀ + t)
      by_cases hgt : (((i₀ + t + 1) * y) / n > ((i₀ + t) * y) / n)
      · have hgt' := hiff.mpr hgt; simp [hgt, hgt']
      · have hgt' : ¬ ((((i₀ + t) % (x + y) + 1) * y) / (x + y) >
            (((i₀ + t) % (x + y)) * y) / (x + y)) := fun h ↦ hgt (hiff.mp h)
        simp [hgt, hgt']
    have h1 :
        (∑ t ∈ Finset.range (s + 1),
          (christoffelList x y m)[(i₀ + t) % (christoffelList x y m).length]'(
            Nat.mod_lt _ (List.length_pos_of_ne_nil hne))) =
        ∑ t ∈ Finset.range (s + 1),
          (m + (((((i₀ + (t + 1)) * y) / n : ℕ) : ℤ) - (((i₀ + t) * y) / n : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hterm t, hstep (i₀ + t), show i₀ + t + 1 = i₀ + (t + 1) by omega]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun k ↦ ((((i₀ + k) * y) / n : ℕ) : ℤ)) (s + 1)]
    simp only [add_zero]; ring
  refine ⟨hne, fun s i₀ j₀ ↦ ?_⟩
  rw [hsum_eval i₀.1 s, hsum_eval j₀.1 s]
  have hi := div_add_le_and_le (i₀.1 * y) ((s + 1) * y) n hpos
  have hj := div_add_le_and_le (j₀.1 * y) ((s + 1) * y) n hpos
  rw [show (i₀.1 + (s + 1)) * y = i₀.1 * y + (s + 1) * y by ring,
      show (j₀.1 + (s + 1)) * y = j₀.1 * y + (s + 1) * y by ring, abs_le]
  omega

/-- A nonempty `christoffelList x y m` is primitive iff `Nat.Coprime x y`. -/
theorem isPrimitive_christoffelList_iff {x y : ℕ} (hpos : 0 < x + y) (m : ℤ) :
    (christoffelList x y m).IsPrimitive ↔ Nat.Coprime x y := by
  rw [christoffelList_def, isPrimitive_map_of_injective (boolToInt_injective m)]
  constructor
  · intro hprim
    rw [List.isPrimitive_iff] at hprim
    set g := Nat.gcd x y with hg_def
    have hg0 : 0 < g := by
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp [hg_def]; omega
      · exact Nat.gcd_pos_of_pos_left y hx
    by_contra hncop
    have hg2 : 2 ≤ g := by have : g ≠ 1 := hncop; omega
    have hgx : g ∣ x := Nat.gcd_dvd_left x y
    have hgy : g ∣ y := Nat.gcd_dvd_right x y
    have hgn : g ∣ x + y := dvd_add hgx hgy
    set n' := (x + y) / g with hn'_def
    have hmul_n : g * n' = x + y := Nat.mul_div_cancel' hgn
    have hn'0 : 0 < n' := by
      rcases Nat.eq_zero_or_pos n' with h0 | hpos'
      · rw [h0, mul_zero] at hmul_n; omega
      · exact hpos'
    have hn'lt : n' < x + y := by rw [← hmul_n]; exact lt_mul_of_one_lt_left hn'0 (by omega)
    have hrot : (List.lowerChristoffel x y).rotate n' = List.lowerChristoffel x y := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_rotate]
      have hi : i < x + y := by simpa [List.length_lowerChristoffel] using hi₂
      simp only [List.length_lowerChristoffel]
      rw [List.getElem_lowerChristoffel x y (Nat.mod_lt _ hpos),
        List.getElem_lowerChristoffel x y hi, decide_eq_decide, christoffel_step_mod hpos (i + n')]
      have hy' : n' * y = (x + y) * (y / g) :=
        calc n' * y = n' * (g * (y / g)) := by rw [Nat.mul_div_cancel' hgy]
          _ = (g * n') * (y / g) := by ring
          _ = (x + y) * (y / g) := by rw [hmul_n]
      have h1 : (i + n' + 1) * y = (i + 1) * y + (x + y) * (y / g) := by
        calc (i + n' + 1) * y = (i + 1) * y + n' * y := by ring
          _ = (i + 1) * y + (x + y) * (y / g) := by rw [hy']
      have h2 : (i + n') * y = i * y + (x + y) * (y / g) := by
        calc (i + n') * y = i * y + n' * y := by ring
          _ = i * y + (x + y) * (y / g) := by rw [hy']
      rw [h1, h2, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos]
      omega
    exact hprim.2 n' hn'0 (by simpa [List.length_lowerChristoffel] using hn'lt) hrot
  · intro hcop
    have hne : List.lowerChristoffel x y ≠ [] := by
      rw [← List.length_pos_iff, List.length_lowerChristoffel]; exact hpos
    refine List.isPrimitive_of_coprime_length_countTrue hne ?_
    rw [List.length_lowerChristoffel, List.countTrue_lowerChristoffel hpos]
    exact Nat.coprime_add_self_left.mpr hcop

private theorem count_add_count_succ_eq_length {w : List ℤ} {m : ℤ}
    (hm : ∀ a ∈ w, a = m ∨ a = m + 1) :
    w.count m + w.count (m + 1) = w.length := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    have ha := hm a List.mem_cons_self
    have htl := ih fun b hb ↦ hm b (List.mem_cons_of_mem a hb)
    rcases ha with rfl | rfl
    · simp only [List.count_cons_self, List.length_cons]
      have hne : a ≠ a + 1 := by omega
      rw [List.count_cons_of_ne hne]; omega
    · simp only [List.count_cons_self, List.length_cons]
      have hne : m + 1 ≠ m := by omega
      rw [List.count_cons_of_ne hne]; omega

private theorem sum_range_shift_mod {n : ℕ} (hn : 0 < n) (g : ℕ → ℕ) (i : ℕ) :
    ∑ t ∈ Finset.range n, g ((i + t) % n) = ∑ t ∈ Finset.range n, g t := by
  refine Finset.sum_nbij (fun t ↦ (i + t) % n) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  · intro a ha b hb hab
    have hcong : a % n = b % n := Nat.ModEq.add_left_cancel' i hab
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
         Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] at hcong
  · intro r hr
    have hr' : r < n := Finset.mem_range.mp hr
    refine ⟨(r + n - i % n) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    dsimp only
    have him : i % n < n := Nat.mod_lt i hn
    have h1 : i % n + (r + n - i % n) = r + n := by omega
    calc (i + (r + n - i % n) % n) % n
        = (i % n + (r + n - i % n) % n % n) % n := by rw [Nat.add_mod]
      _ = (i % n % n + (r + n - i % n) % n) % n := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = (i % n + (r + n - i % n)) % n := by rw [← Nat.add_mod]
      _ = (r + n) % n := by rw [h1]
      _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr']

private theorem sum_indicator_eq_count {w : List ℤ} (c : ℤ) :
    (∑ t ∈ Finset.range w.length,
      if h : t < w.length then (if w[t] = c then (1 : ℕ) else 0) else 0) = w.count c := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    have hstep :
        (∑ t ∈ Finset.range (tl.length + 1),
          if h : t < (a :: tl).length then (if (a :: tl)[t] = c then (1 : ℕ) else 0) else 0) =
        (∑ t ∈ Finset.range tl.length,
          if h : t + 1 < (a :: tl).length then (if (a :: tl)[t + 1] = c then (1 : ℕ) else 0)
          else 0) +
        (if h : 0 < (a :: tl).length then (if (a :: tl)[0] = c then (1 : ℕ) else 0) else 0) :=
      Finset.sum_range_succ' _ tl.length
    change (∑ t ∈ Finset.range (tl.length + 1),
      if h : t < (a :: tl).length then (if (a :: tl)[t] = c then (1 : ℕ) else 0) else 0) =
      (a :: tl).count c
    rw [hstep]
    simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
      Nat.add_lt_add_iff_right, List.getElem_cons_succ, List.count_cons]
    rw [ih]
    by_cases h : a = c
    · subst h; simp
    · simp [h, beq_false_of_ne h]

/-- Uniqueness of small-variation necklaces: any small-variation list on `{m, m + 1}` represents
the Christoffel necklace with the same counts of `m` and `m + 1`. -/
theorem eq_christoffelNecklace_of_hasSmallVariation {w : List ℤ} (hw : HasSmallVariationList w)
    {m : ℤ} (hm : ∀ a ∈ w, a = m ∨ a = m + 1) :
    (w : Cycle ℤ) = christoffelNecklace (w.count m) (w.count (m + 1)) m := by
  set n := w.length with hn_def
  have hn : 0 < n := List.length_pos_of_ne_nil hw.1
  set x := w.count m with hx_def
  set y := w.count (m + 1) with hy_def
  have hxy : x + y = n := count_add_count_succ_eq_length hm
  let b : ℕ → ℕ := fun i ↦ if w[i % n]'(Nat.mod_lt i hn) = m + 1 then 1 else 0
  have hb_mod : ∀ i, b (i % n) = b i := fun i ↦ by simp [b]
  have hb_val : ∀ i, w[i % n]'(Nat.mod_lt i hn) = m + (b i : ℤ) := fun i ↦ by
    have hmem : w[i % n]'(Nat.mod_lt i hn) ∈ w := List.getElem_mem _
    rcases hm _ hmem with h | h <;> simp [b, h]
  let S : ℕ → ℕ → ℕ := fun i k ↦ ∑ t ∈ Finset.range k, b (i + t)
  have hS_add : ∀ i a c, S i (a + c) = S i a + S (i + a) c := fun i a c ↦ by
    simp only [S, Finset.sum_range_add, Nat.add_assoc]
  have hS_full : ∀ i, S i n = y := by
    intro i
    have h1 : S i n = ∑ t ∈ Finset.range n, b t := by
      simp only [S]
      have h2 : (∑ t ∈ Finset.range n, b (i + t)) = ∑ t ∈ Finset.range n, b ((i + t) % n) :=
        Finset.sum_congr rfl fun t _ ↦ (hb_mod (i + t)).symm
      rw [h2, sum_range_shift_mod hn b i]
    rw [h1]
    have h3 : (∑ t ∈ Finset.range n, b t) =
        ∑ t ∈ Finset.range w.length,
          if h : t < w.length then (if w[t] = m + 1 then (1 : ℕ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' : t < w.length := Finset.mem_range.mp ht
      have hmod : t % n = t := Nat.mod_eq_of_lt ht'
      simp [b, ht', hmod]
    rw [h3, sum_indicator_eq_count]
  have hS_diff : ∀ k i j, |(S i k : ℤ) - (S j k : ℤ)| ≤ 1 := by
    intro k i j
    cases k with
    | zero => simp [S]
    | succ s =>
      have hcb : ∀ p, cyclicBlockSum w p s = ((s + 1 : ℕ) : ℤ) * m + (S p (s + 1) : ℤ) := by
        intro p
        rw [cyclicBlockSum_of_ne_nil hw.1]
        have hsum :
            (∑ t ∈ Finset.range (s + 1), w[(p + t) % w.length]'(Nat.mod_lt _ hn)) =
            ∑ t ∈ Finset.range (s + 1), (m + (b (p + t) : ℤ)) :=
          Finset.sum_congr rfl fun t _ ↦ hb_val (p + t)
        rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp [S]
      have hdiff := hw.abs_sub_le_one s i j
      rw [hcb i, hcb j] at hdiff
      simpa using hdiff
  have hS_total : ∀ k, ∑ i ∈ Finset.range n, S i k = k * y := by
    intro k
    simp only [S]
    rw [Finset.sum_comm]
    have hinner : ∀ t : ℕ, ∑ i ∈ Finset.range n, b (i + t) = y := fun t ↦
      (Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]).trans (hS_full t)
    simp [hinner]
  let f : ℕ → ℤ := fun j ↦ (n : ℤ) * (S 0 j : ℤ) - (j : ℤ) * (y : ℤ)
  have hf_per : ∀ j, f (j + n) = f j := fun j ↦ by
    simp only [f, hS_add 0 j n, zero_add, hS_full j, Nat.cast_add]; ring
  have hf_mod : ∀ j, f (j % n) = f j := by
    intro j
    have hmul : ∀ q r, f (r + q * n) = f r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        rw [show r + (q + 1) * n = (r + q * n) + n by ring, hf_per, ih r]
    have hdiv := hmul (j / n) (j % n)
    have hEq : j % n + j / n * n = j := by
      rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod j n
    rw [hEq] at hdiv
    exact hdiv.symm
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
    Finset.exists_max_image (Finset.range n) f ⟨0, Finset.mem_range.mpr hn⟩
  have hf_le : ∀ j, f j ≤ f j₀ := fun j ↦ by
    rw [← hf_mod j]
    exact hj₀_max (j % n) (Finset.mem_range.mpr (Nat.mod_lt j hn))
  have hS_eq : ∀ k, S j₀ k = (k * y) / n := by
    intro k
    have hupper_z : (n : ℤ) * (S j₀ k : ℤ) ≤ (k : ℤ) * (y : ℤ) := by
      have h1 := hf_le (j₀ + k)
      simp only [f, hS_add 0 j₀ k, zero_add, Nat.cast_add] at h1
      linarith
    have hupper : S j₀ k ≤ (k * y) / n := by
      rw [Nat.le_div_iff_mul_le hn]
      have : n * S j₀ k ≤ k * y := by exact_mod_cast hupper_z
      linarith
    have hlower : (k * y) / n ≤ S j₀ k := by
      by_contra hlt
      push Not at hlt
      have hle_all : ∀ i ∈ Finset.range n, S i k ≤ (k * y) / n := fun i _ ↦ by
        have hd := hS_diff k i j₀; rw [abs_le] at hd; omega
      have hsum_lt := Finset.sum_lt_sum hle_all ⟨j₀, hj₀_mem, hlt⟩
      rw [hS_total k, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
      have hmul_le : n * ((k * y) / n) ≤ k * y := Nat.mul_div_le (k * y) n
      omega
    exact le_antisymm hupper hlower
  have hrot_eq : w.rotate j₀ = christoffelList x y m := by
    refine List.ext_getElem (by rw [List.length_rotate, length_christoffelList, hxy]) ?_
    intro k hk₁ hk₂
    have hk : k < x + y := by simpa [length_christoffelList] using hk₂
    rw [List.getElem_rotate]
    have hlhs : w[(k + j₀) % w.length]'(Nat.mod_lt _ hn) = m + (b (j₀ + k) : ℤ) := by
      have h1 := hb_val (j₀ + k)
      simpa only [Nat.add_comm k j₀] using h1
    rw [hlhs]
    have hb_eq : b (j₀ + k) = ((k + 1) * y) / n - (k * y) / n := by
      have hsucc : S j₀ (k + 1) = S j₀ k + b (j₀ + k) := by simp [S, Finset.sum_range_succ]
      rw [hS_eq (k + 1), hS_eq k] at hsucc; omega
    have hb01 : b (j₀ + k) = 0 ∨ b (j₀ + k) = 1 := by simp only [b]; split_ifs <;> simp
    simp only [christoffelList_def, List.getElem_map]
    rw [List.getElem_lowerChristoffel x y hk, hxy]
    rcases hb01 with hb0 | hb1
    · have hngt : ¬ (((k + 1) * y) / n > (k * y) / n) := by omega
      simp [hb0, hngt]
    · have hgt : ((k + 1) * y) / n > (k * y) / n := by omega
      simp [hb1, hgt]
  rw [christoffelNecklace_def, ← hrot_eq, Cycle.coe_eq_coe]
  exact (List.IsRotated.forall w j₀).symm

/-- Reversing a primitive Christoffel necklace fixes it as a cycle (via palindromicity of the
central word). -/
theorem christoffelNecklace_reverse {x y : ℕ} (hpos : 0 < x + y) (hcop : Nat.Coprime x y)
    (m : ℤ) : ((christoffelList x y m).reverse : Cycle ℤ) = christoffelNecklace x y m := by
  rw [christoffelNecklace_def, Cycle.coe_eq_coe, christoffelList_def, ← List.map_reverse]
  refine List.IsRotated.map ?_ _
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hy : y = 1 := by simpa using hcop
    subst hy
    rcases List.length_eq_one_iff.mp (List.length_lowerChristoffel 0 1) with ⟨a, ha⟩
    rw [ha]; simp
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · have hx1 : x = 1 := by simpa using hcop
      subst hx1
      rcases List.length_eq_one_iff.mp (List.length_lowerChristoffel 1 0) with ⟨a, ha⟩
      rw [ha]; simp
    · rw [← List.upperChristoffel_def,
        List.upperChristoffel_eq_true_append_central_append_false hx hy hcop]
      obtain ⟨k, hk⟩ := List.isCyclicShift_lowerChristoffel_zero_one_central hx hy hcop
      have h1 : (true :: List.centralWord x y) ++ [false] ~r
          false :: true :: List.centralWord x y :=
        List.isRotated_concat false (true :: List.centralWord x y)
      exact h1.trans (hk ▸ List.IsRotated.forall (List.lowerChristoffel x y) k)

/-- Every small-variation necklace is invariant under reversal. -/
theorem reverse_eq_self_of_hasSmallVariation {ω : Cycle ℤ} (hω : HasSmallVariation ω) :
    ω.reverse = ω := by
  obtain ⟨w, rfl⟩ := Quotient.exists_rep ω
  change (w : Cycle ℤ).reverse = (w : Cycle ℤ)
  rw [Cycle.reverse_coe]
  obtain ⟨m, hm⟩ := exists_consecutive_of_hasSmallVariationList hω
  have hrev_sv : HasSmallVariationList w.reverse := (hasSmallVariationList_reverse w).mpr hω
  have hrev_m : ∀ a ∈ w.reverse, a = m ∨ a = m + 1 := fun a ha ↦ hm a (List.mem_reverse.mp ha)
  rw [eq_christoffelNecklace_of_hasSmallVariation hrev_sv hrev_m,
    eq_christoffelNecklace_of_hasSmallVariation hω hm, List.count_reverse, List.count_reverse]

/-! ## Bijective parametrization of `NecklaceN` and parity consequence -/

/-- Parameter set for `NecklaceN`: triples `(x, y, m)` with `x, y, m > 0` and `Nat.Coprime x y`,
together with degenerate triples `(1, 0, m)` for `m ≥ 0`. -/
def ParamN : Set (ℕ × ℕ × ℕ) :=
  {p | (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ Nat.Coprime p.1 p.2.1) ∨ (p.1 = 1 ∧ p.2.1 = 0)}

/-- Definitional equality for `ParamN`. -/
theorem paramN_def :
    ParamN =
      {p : ℕ × ℕ × ℕ |
        (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ Nat.Coprime p.1 p.2.1) ∨
        (p.1 = 1 ∧ p.2.1 = 0)} := by
  rfl

/-- Membership characterization for `ParamN`. -/
@[simp]
theorem mem_paramN_iff {p : ℕ × ℕ × ℕ} :
    p ∈ ParamN ↔
      (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ Nat.Coprime p.1 p.2.1) ∨
      (p.1 = 1 ∧ p.2.1 = 0) := by
  rfl

private theorem christoffelNecklace_mem_necklaceN (p : ParamN) :
    christoffelNecklace p.1.1 p.1.2.1 (p.1.2.2 : ℤ) ∈ NecklaceN := by
  rcases p with ⟨⟨x, y, m⟩, hp⟩
  rw [mem_paramN_iff] at hp
  dsimp only at hp ⊢
  rw [mem_necklaceN_iff, christoffelNecklace_def, hasSmallVariation_ofList,
    isPrimitiveNecklace_ofList]
  rcases hp with ⟨hx, hy, hm, hcop⟩ | ⟨rfl, rfl⟩
  · have hpos : 0 < x + y := by omega
    refine ⟨hasSmallVariationList_christoffelList hpos m,
      (isPrimitive_christoffelList_iff hpos m).mpr hcop, Or.inl fun a ha ↦ ?_⟩
    rw [Cycle.mem_coe_iff, mem_christoffelList_iff] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · have hlist : christoffelList 1 0 (m : ℤ) = [(m : ℤ)] := by
      simp [christoffelList_def, List.lowerChristoffel_def]
    rw [hlist]
    refine ⟨hasSmallVariationList_singleton (m : ℤ), isPrimitive_singleton (m : ℤ), ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · right; simp
    · left; intro a ha; rw [Cycle.mem_coe_iff, List.mem_singleton] at ha; omega

private theorem paramN_to_necklaceN_bijective :
    Function.Bijective
      (fun p : ParamN ↦
        (⟨christoffelNecklace p.1.1 p.1.2.1 (p.1.2.2 : ℤ),
          christoffelNecklace_mem_necklaceN p⟩ : NecklaceN)) := by
  constructor
  · rintro ⟨⟨x₁, y₁, m₁⟩, hp₁⟩ ⟨⟨x₂, y₂, m₂⟩, hp₂⟩ hEq
    have hcyc : christoffelNecklace x₁ y₁ (m₁ : ℤ) = christoffelNecklace x₂ y₂ (m₂ : ℤ) :=
      congrArg Subtype.val hEq
    rw [christoffelNecklace_def, christoffelNecklace_def, Cycle.coe_eq_coe] at hcyc
    have hperm := hcyc.perm
    have hlen : x₁ + y₁ = x₂ + y₂ := by simpa using hperm.length_eq
    have hcnt : ∀ a : ℤ,
        (christoffelList x₁ y₁ (m₁ : ℤ)).count a = (christoffelList x₂ y₂ (m₂ : ℤ)).count a :=
      hperm.count_eq
    have hmem : ∀ a : ℤ,
        a ∈ christoffelList x₁ y₁ (m₁ : ℤ) ↔ a ∈ christoffelList x₂ y₂ (m₂ : ℤ) :=
      fun _ ↦ hperm.mem_iff
    clear hEq hcyc hperm
    apply Subtype.ext
    rw [mem_paramN_iff] at hp₁ hp₂
    dsimp only at hp₁ hp₂ ⊢
    rcases hp₁ with ⟨hx₁, hy₁, hm₁, _⟩ | ⟨rfl, rfl⟩
    · rcases hp₂ with ⟨hx₂, hy₂, hm₂, _⟩ | ⟨rfl, rfl⟩
      · have hm₁_in := mem_christoffelList_iff.mp
          ((hmem m₁).mp (mem_christoffelList_iff.mpr (Or.inl ⟨hx₁, rfl⟩)))
        have hm₁'_in := mem_christoffelList_iff.mp
          ((hmem (m₁ + 1)).mp (mem_christoffelList_iff.mpr (Or.inr ⟨hy₁, rfl⟩)))
        have hm_eq : m₁ = m₂ := by
          rcases hm₁_in with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
          rcases hm₁'_in with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        subst hm_eq
        have hx_eq : x₁ = x₂ := by simpa using hcnt m₁
        have hy_eq : y₁ = y₂ := by simpa using hcnt (m₁ + 1)
        simp [hx_eq, hy_eq]
      · omega
    · rcases hp₂ with ⟨hx₂, hy₂, hm₂, _⟩ | ⟨rfl, rfl⟩
      · omega
      · have hm₁_in := mem_christoffelList_iff.mp
          ((hmem m₁).mp (mem_christoffelList_iff.mpr (Or.inl ⟨Nat.one_pos, rfl⟩)))
        rcases hm₁_in with ⟨_, h⟩ | ⟨h0, _⟩
        · have : m₁ = m₂ := by omega
          simp [this]
        · omega
  · rintro ⟨ω, hω⟩
    obtain ⟨w, rfl⟩ := Quotient.exists_rep ω
    have hw_sv : HasSmallVariationList w := hω.1
    have hw_pr : w.IsPrimitive := hω.2.1
    have hne : w.toFinset.Nonempty := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hw_sv.1
      exact ⟨a, List.mem_toFinset.mpr ha⟩
    set m := w.toFinset.min' hne with hm_def
    have hm_mem : m ∈ w := List.mem_toFinset.mp (Finset.min'_mem _ hne)
    have hm_nonneg : 0 ≤ m := nonneg_of_mem_necklaceN hω (Cycle.mem_coe_iff.mpr hm_mem)
    obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := List.getElem_of_mem hm_mem
    have hm_cons : ∀ a ∈ w, a = m ∨ a = m + 1 := by
      intro a ha
      have hle : m ≤ a := Finset.min'_le _ a (List.mem_toFinset.mpr ha)
      obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.getElem_of_mem ha
      have hdiff := hw_sv.2 0 ⟨i₀, hi₀_lt⟩ ⟨j₀, hj₀_lt⟩
      rw [cyclicBlockSum_of_ne_nil hw_sv.1, cyclicBlockSum_of_ne_nil hw_sv.1] at hdiff
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero,
        Nat.mod_eq_of_lt hi₀_lt, Nat.mod_eq_of_lt hj₀_lt, hi₀_eq, hj₀_eq] at hdiff
      rw [abs_le] at hdiff
      omega
    set x := w.count m with hx_def
    set y := w.count (m + 1) with hy_def
    have hx_pos : 0 < x := List.count_pos_iff.mpr hm_mem
    have hpos : 0 < x + y := by omega
    have hcyc := eq_christoffelNecklace_of_hasSmallVariation hw_sv hm_cons
    have hcop : Nat.Coprime x y := by
      rw [← isPrimitive_christoffelList_iff hpos m]
      exact (isPrimitive_of_isRotated (Cycle.coe_eq_coe.mp hcyc)).mp hw_pr
    set mn := m.toNat with hmn_def
    have hmn_eq : (mn : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
    have hp : (x, y, mn) ∈ ParamN := by
      rw [mem_paramN_iff]
      rcases Nat.eq_zero_or_pos y with hy0 | hy_pos
      · right; exact ⟨by simpa [hy0] using hcop, hy0⟩
      · left
        refine ⟨hx_pos, hy_pos, ?_, hcop⟩
        by_contra hmn0
        have hmn_z : mn = 0 := Nat.eq_zero_of_not_pos hmn0
        have hm0 : m = 0 := by rw [← hmn_eq, hmn_z]; rfl
        have h0mem : (0 : ℤ) ∈ (w : Cycle ℤ) := Cycle.mem_coe_iff.mpr (hm0 ▸ hm_mem)
        rcases hω.2.2 with hpos_all | hzero
        · exact lt_irrefl 0 (hpos_all 0 h0mem)
        · have hw0 : w = [0] := List.isRotated_singleton_iff.mp (Cycle.coe_eq_coe.mp hzero)
          have hxy1 : x + y = 1 := by
            have := count_add_count_succ_eq_length hm_cons
            rw [← hx_def, ← hy_def, hw0] at this
            simpa using this
          omega
    refine ⟨⟨(x, y, mn), hp⟩, Subtype.ext ?_⟩
    simpa [hmn_eq] using hcyc.symm

/-- Bijective parametrization of `NecklaceN` by `ParamN`. -/
noncomputable def necklaceNEquivParamN : NecklaceN ≃ ParamN :=
  (Equiv.ofBijective _ paramN_to_necklaceN_bijective).symm

/-- The inverse of `necklaceNEquivParamN` maps `(x, y, m)` to `christoffelNecklace x y m`. -/
@[simp]
theorem necklaceNEquivParamN_symm_apply (p : ParamN) :
    (necklaceNEquivParamN.symm p : Cycle ℤ) =
      christoffelNecklace p.1.1 p.1.2.1 (p.1.2.2 : ℤ) := by
  rfl

private theorem countP_eq_count_of_forall_iff {α : Type*} [DecidableEq α] {w : List α}
    {p : α → Bool} {c : α} (h : ∀ a ∈ w, p a = decide (a = c)) :
    w.countP p = w.count c := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons, List.count_cons, h a List.mem_cons_self,
      ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]
    by_cases heq : a = c
    · subst heq; simp
    · simp [heq, beq_false_of_ne heq]

/-- For any natural-number list representing a necklace in `NecklaceN`, the counts of even and
odd entries are not both even. -/
theorem count_parity_not_both_even_of_mem_necklaceN {w : List ℕ}
    (hw : (w.map (Int.ofNat) : Cycle ℤ) ∈ NecklaceN) :
    ¬ (Even (w.countP fun n ↦ n % 2 = 0) ∧ Even (w.countP fun n ↦ n % 2 = 1)) := by
  set p := necklaceNEquivParamN ⟨(w.map Int.ofNat : Cycle ℤ), hw⟩ with hp_def
  have hcyc : (w.map Int.ofNat : Cycle ℤ) = christoffelNecklace p.1.1 p.1.2.1 (p.1.2.2 : ℤ) := by
    have h1 := congrArg Subtype.val
      (necklaceNEquivParamN.symm_apply_apply ⟨(w.map Int.ofNat : Cycle ℤ), hw⟩)
    rw [← hp_def, necklaceNEquivParamN_symm_apply] at h1
    exact h1.symm
  rw [christoffelNecklace_def, Cycle.coe_eq_coe] at hcyc
  have hperm := hcyc.perm
  set x := p.1.1 with hx_def
  set y := p.1.2.1 with hy_def
  set m := p.1.2.2 with hm_def
  have hcop : Nat.Coprime x y := by
    rcases p.2 with ⟨_, _, _, hc⟩ | ⟨hx1, hy0⟩
    · exact hc
    · rw [hx_def, hy_def, hx1, hy0]; exact (Nat.coprime_zero_right 1).mpr rfl
  have hmem : ∀ n ∈ w, n = m ∨ n = m + 1 := fun n hn ↦ by
    have h1 := mem_christoffelList_iff.mp (hperm.mem_iff.mp (List.mem_map.mpr ⟨n, hn, rfl⟩))
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩
    · left; exact Int.ofNat.inj h
    · right; exact Int.ofNat.inj h
  have hcm : w.count m = x := by
    have h1 := List.count_map_of_injective w Int.ofNat (fun _ _ h ↦ Int.ofNat.inj h) m
    rw [← h1, hperm.count_eq]
    exact count_christoffelList_low x y (m : ℤ)
  have hcm1 : w.count (m + 1) = y := by
    have h1 := List.count_map_of_injective w Int.ofNat (fun _ _ h ↦ Int.ofNat.inj h) (m + 1)
    rw [← h1, hperm.count_eq]
    exact count_christoffelList_high x y (m : ℤ)
  have hmod2 : ∀ a : ℕ, (a + 1) % 2 = 1 - a % 2 := fun a ↦ by omega
  rintro ⟨heven0, heven1⟩
  have hboth : Even x ∧ Even y := by
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have h0 : w.countP (fun n ↦ decide (n % 2 = 0)) = w.count m :=
        countP_eq_count_of_forall_iff fun n hn ↦ by
          rcases hmem n hn with rfl | rfl <;> simp [hm0, hmod2]
      have h1 : w.countP (fun n ↦ decide (n % 2 = 1)) = w.count (m + 1) :=
        countP_eq_count_of_forall_iff fun n hn ↦ by
          rcases hmem n hn with rfl | rfl <;> simp [hm0, hmod2]
      exact ⟨hcm ▸ h0 ▸ heven0, hcm1 ▸ h1 ▸ heven1⟩
    · have h0 : w.countP (fun n ↦ decide (n % 2 = 0)) = w.count (m + 1) :=
        countP_eq_count_of_forall_iff fun n hn ↦ by
          rcases hmem n hn with rfl | rfl <;> simp [hm1, hmod2]
      have h1 : w.countP (fun n ↦ decide (n % 2 = 1)) = w.count m :=
        countP_eq_count_of_forall_iff fun n hn ↦ by
          rcases hmem n hn with rfl | rfl <;> simp [hm1, hmod2]
      exact ⟨hcm ▸ h1 ▸ heven1, hcm1 ▸ h0 ▸ heven0⟩
  have h2g : 2 ∣ Nat.gcd x y :=
    Nat.dvd_gcd (even_iff_two_dvd.mp hboth.1) (even_iff_two_dvd.mp hboth.2)
  rw [hcop.gcd_eq_one] at h2g; omega

end

end Papers.arxiv_2501_15550

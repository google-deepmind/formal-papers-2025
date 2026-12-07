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

public import Papers.arxiv_2501_15550.MatrixWords
public import Papers.arxiv_2501_15550.Necklaces

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necklace Reduction, Balanced Christoffel Words, and Farey Parametrization

This module connects small-variation integral necklaces to `SL(2, ℤ)` word traces, establishes the
zero-one reduction bijection `Θ : NecklaceNPrime ≃ NecklaceNStar`, proves the trace-invariance
lemma on `NecklaceNStar`, characterizes balanced cyclic words `[a b^{n_1} ··· a b^{n_k}]` via
lower Christoffel stairs together with the running example `[3, 4, 4, 3, 4, 3, 4, 4, 3, 4, 3, 4]`,
and constructs the Farey rational parametrizations `NecklaceN ≃ FareyUnit` and
`NecklaceNPrime ≃ FareyOpen`.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

public section

/-! ## Natural-number lift and necklace traces -/

/-- Lifts an integer necklace to a natural-number necklace via `Int.toNat`. -/
def toNatCycle (ω : Cycle ℤ) : Cycle ℕ :=
  ω.map Int.toNat

/-- Defining equation for `toNatCycle`. -/
theorem toNatCycle_def (ω : Cycle ℤ) : toNatCycle ω = ω.map Int.toNat := by
  rw [toNatCycle]

/-- Evaluation of `toNatCycle` on a list representative. -/
@[simp]
theorem toNatCycle_ofList (w : List ℤ) :
    toNatCycle (w : Cycle ℤ) = (w.map Int.toNat : Cycle ℕ) := by
  rw [toNatCycle_def]
  exact Cycle.map_coe Int.toNat w

/-- Re-embedding a nonnegative integer necklace lifted by `toNatCycle` recovers it. -/
theorem map_ofNat_toNatCycle {ω : Cycle ℤ} (h : ∀ x ∈ ω, 0 ≤ x) :
    (toNatCycle ω).map Int.ofNat = ω := by
  induction ω using Quotient.inductionOn with
  | h w =>
    change (toNatCycle (w : Cycle ℤ)).map Int.ofNat = (w : Cycle ℤ)
    rw [toNatCycle_ofList, Cycle.map_coe, List.map_map]
    congr 1
    refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id w)
    exact Int.toNat_of_nonneg (h x (Cycle.mem_coe_iff.mpr hx))

/-- The `SL(2, ℤ)` trace associated to an integer necklace via `toNatCycle`. -/
def necklaceTrace (ω : Cycle ℤ) : ℤ :=
  cycleTraceLR (toNatCycle ω)

/-- Defining equation for `necklaceTrace`. -/
theorem necklaceTrace_def (ω : Cycle ℤ) :
    necklaceTrace ω = cycleTraceLR (toNatCycle ω) := by
  rw [necklaceTrace]

/-- Evaluation of `necklaceTrace` on a list of natural numbers coerced into `Cycle ℤ`. -/
@[simp]
theorem necklaceTrace_ofList_nat (ns : List ℕ) :
    necklaceTrace ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) = wordTraceLR ns := by
  rw [necklaceTrace_def, toNatCycle_ofList, List.map_map]
  have hid : (Int.toNat ∘ Int.ofNat) = id := by
    funext n
    rfl
  rw [hid, List.map_id, cycleTraceLR_ofList]

/-- Every necklace in `NecklaceN` has trace divisible by `3`. -/
theorem three_dvd_necklaceTrace_of_mem_necklaceN {ω : Cycle ℤ} (hω : ω ∈ NecklaceN) :
    (3 : ℤ) ∣ necklaceTrace ω := by
  obtain ⟨ns, rfl⟩ := exists_nat_list_of_mem_necklaceN hω
  rw [necklaceTrace_ofList_nat]
  exact three_dvd_wordTraceLR_of_not_both_even (count_parity_not_both_even_of_mem_necklaceN hω)

/-- Every necklace in `NecklaceN` has trace at least `3`. -/
theorem three_le_necklaceTrace_of_mem_necklaceN {ω : Cycle ℤ} (hω : ω ∈ NecklaceN) :
    3 ≤ necklaceTrace ω := by
  obtain ⟨ns, rfl⟩ := exists_nat_list_of_mem_necklaceN hω
  rw [necklaceTrace_ofList_nat]
  have hne : ns ≠ [] := fun h ↦ ne_nil_of_mem_necklaceN hω (by simp [h])
  exact three_le_wordTraceLR hne

/-- Every necklace in `NecklaceNPrime` has trace at least `15`. -/
theorem fifteen_le_necklaceTrace_of_mem_necklaceNPrime {ω : Cycle ℤ}
    (hω : ω ∈ NecklaceNPrime) : 15 ≤ necklaceTrace ω := by
  obtain ⟨ns, rfl⟩ := exists_nat_list_of_mem_necklaceN (necklaceNPrime_subset_necklaceN hω)
  rw [necklaceTrace_ofList_nat]
  have hne : ns ≠ [] := fun h ↦
    ne_nil_of_mem_necklaceN (necklaceNPrime_subset_necklaceN hω) (by simp [h])
  have hpos : ∀ n ∈ ns, 1 ≤ n := fun n hn ↦ by
    have hlt : (0 : ℤ) < (n : ℤ) :=
      pos_of_mem_necklaceNPrime hω (Cycle.mem_coe_iff.mpr (List.mem_map.mpr ⟨n, hn, rfl⟩))
    exact_mod_cast hlt
  have hne1 : ns ≠ [1] := fun h ↦
    (mem_necklaceNPrime_iff.mp hω).2.2 (by rw [h]; rfl)
  exact fifteen_le_wordTraceLR_of_pos_ne_singleton_one hne hpos hne1

/-- The trace of `[0]` is `3`. -/
theorem necklaceTrace_zero : necklaceTrace (([0] : List ℤ) : Cycle ℤ) = 3 := by
  change necklaceTrace ((([0] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) = 3
  rw [necklaceTrace_ofList_nat, wordTraceLR_singleton_zero]

/-- The trace of `[1]` is `6`. -/
theorem necklaceTrace_one : necklaceTrace (([1] : List ℤ) : Cycle ℤ) = 6 := by
  change necklaceTrace ((([1] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) = 6
  rw [necklaceTrace_ofList_nat, wordTraceLR_singleton_one]

/-- The trace of `[2]` is `15`. -/
theorem necklaceTrace_two : necklaceTrace (([2] : List ℤ) : Cycle ℤ) = 15 := by
  change necklaceTrace ((([2] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) = 15
  rw [necklaceTrace_ofList_nat, wordTraceLR_singleton_two]

/-! ## Core Christoffel expansion and reversal identities -/

private theorem div_add_ceil_div_eq {k y A : ℕ} (hk : 0 < k) (hA : A ≤ k * y) :
    (k * y - A) / k + (A + k - 1) / k = y := by
  set q := A / k with hq_def
  set r := A % k with hr_def
  have hdiv : k * q + r = A := Nat.div_add_mod A k
  have hr_lt : r < k := Nat.mod_lt A hk
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hAeq : A = k * q := by omega
    have hqy : q ≤ y := Nat.le_of_mul_le_mul_left (by omega) hk
    have h1 : (k * y - A) / k = y - q := by
      rw [hAeq, ← Nat.mul_sub, Nat.mul_div_right _ hk]
    have h2 : (A + k - 1) / k = q := by
      have hEq : A + k - 1 = (k - 1) + k * q := by omega
      rw [hEq, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega : k - 1 < k), zero_add]
    omega
  · have hqy : q + 1 ≤ y := by
      by_contra hlt
      have : y ≤ q := by omega
      have : k * y ≤ k * q := Nat.mul_le_mul_left k this
      omega
    have h1 : (k * y - A) / k = y - q - 1 := by
      have hEq : k * y - A = (k - r) + k * (y - q - 1) := by
        have hmul : k * (y - q - 1) + k * q + k = k * y := by
          have : y - q - 1 + q + 1 = y := by omega
          calc k * (y - q - 1) + k * q + k = k * (y - q - 1 + q + 1) := by ring
            _ = k * y := by rw [this]
        omega
      rw [hEq, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega : k - r < k), zero_add]
    have h2 : (A + k - 1) / k = q + 1 := by
      have hEq : A + k - 1 = (r - 1) + k * (q + 1) := by
        have : k * (q + 1) = k * q + k := by ring
        omega
      rw [hEq, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega : r - 1 < k), zero_add]
    omega

private theorem lt_ceil_div_iff {a b c : ℕ} (hc : 0 < c) :
    a < (b + c - 1) / c ↔ a * c < b := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc]
  have hmul : (a + 1) * c = a * c + c := by ring
  omega

private theorem div_eq_of_le_of_lt {A q t : ℕ} (hq : 0 < q) (hle : t * q ≤ A)
    (hlt : A < (t + 1) * q) : A / q = t := by
  have h1 : t ≤ A / q := (Nat.le_div_iff_mul_le hq).mpr hle
  have h2 : A / q < t + 1 := (Nat.div_lt_iff_lt_mul hq).mpr hlt
  omega

private theorem lowerChristoffel_reverse_not (k q : ℕ) :
    ((List.lowerChristoffel q k).reverse).map (!·) = List.lowerChristoffel k q := by
  set n := k + q with hn_def
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hk : k = 0 := by omega
    have hq : q = 0 := by omega
    subst hk; subst hq
    simp [List.lowerChristoffel_def]
  · refine List.ext_getElem (by simp [List.length_lowerChristoffel, Nat.add_comm]) ?_
    intro i hi₁ hi₂
    have hi : i < n := by simpa [List.length_lowerChristoffel, hn_def] using hi₂
    have hi_rev : n - 1 - i < q + k := by omega
    simp only [List.getElem_map, List.getElem_reverse, List.length_lowerChristoffel]
    rw [List.getElem_lowerChristoffel q k (by omega), List.getElem_lowerChristoffel k q hi]
    simp only [show q + k = n by omega, show k + q = n by omega]
    have hA1 := div_add_ceil_div_eq hn_pos (y := k) (A := i * k)
      (by exact Nat.mul_le_mul_right k (le_of_lt hi))
    have hA2 := div_add_ceil_div_eq hn_pos (y := k) (A := (i + 1) * k)
      (by exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))
    have hB1 := div_add_ceil_div_eq hn_pos (y := i) (A := i * k)
      (by calc i * k ≤ i * n := Nat.mul_le_mul_left i (by omega)
            _ = n * i := Nat.mul_comm i n)
    have hB2 := div_add_ceil_div_eq hn_pos (y := i + 1) (A := (i + 1) * k)
      (by calc (i + 1) * k ≤ (i + 1) * n := Nat.mul_le_mul_left (i + 1) (by omega)
            _ = n * (i + 1) := Nat.mul_comm (i + 1) n)
    have hsub1 : n * k - i * k = (n - i) * k := (Nat.sub_mul n i k).symm
    have hsub2 : n * k - (i + 1) * k = (n - 1 - i) * k := by
      rw [← Nat.sub_mul]; congr 1; omega
    have hsub3 : n * i - i * k = i * q := by
      have : n * i = i * k + i * q := by rw [hn_def]; ring
      omega
    have hsub4 : n * (i + 1) - (i + 1) * k = (i + 1) * q := by
      have : n * (i + 1) = (i + 1) * k + (i + 1) * q := by rw [hn_def]; ring
      omega
    rw [hsub1] at hA1
    rw [hsub2] at hA2
    rw [hsub3] at hB1
    rw [hsub4] at hB2
    have hinc : (n - 1 - i + 1) = n - i := by omega
    rw [hinc]
    have hle_q : (i * q) / n ≤ ((i + 1) * q) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right q (Nat.le_succ i))
    have hle_q1 : ((i + 1) * q) / n ≤ (i * q) / n + 1 :=
      calc ((i + 1) * q) / n = (i * q + q) / n := by ring_nf
        _ ≤ (i * q + n) / n := Nat.div_le_div_right (Nat.add_le_add_left (by omega) _)
        _ = (i * q) / n + 1 := Nat.add_div_right (i * q) hn_pos
    by_cases h : ((i + 1) * q) / n > (i * q) / n
    · have hnot : ¬ (((n - i) * k) / n > ((n - 1 - i) * k) / n) := by omega
      simp [h, hnot]
    · have hyes : ((n - i) * k) / n > ((n - 1 - i) * k) / n := by omega
      simp [h, hyes]

private theorem expandZeroOne_christoffel_reverse {x y m : ℕ} (hpos : 0 < x + y) (hm : 1 ≤ m) :
    expandZeroOne (((christoffelList x y (m : ℤ)).map Int.toNat).reverse) =
      (List.lowerChristoffel (m * x + (m + 1) * y - (x + y)) (x + y)).map
        (fun b ↦ if b then 1 else 0) := by
  set k := x + y with hk_def
  set q := m * x + (m + 1) * y with hq_def
  have hqk_eq : q = m * k + y := by rw [hq_def, hk_def]; ring
  have hk_le_q : k ≤ q := by
    calc k = 1 * k := (one_mul k).symm
      _ ≤ m * k := Nat.mul_le_mul_right k hm
      _ ≤ m * k + y := Nat.le_add_right _ _
      _ = q := hqk_eq.symm
  have hq_pos : 0 < q := lt_of_lt_of_le hpos hk_le_q
  set ns : List ℕ := ((christoffelList x y (m : ℤ)).map Int.toNat).reverse with hns_def
  set L : List ℕ := (List.lowerChristoffel (q - k) k).map (fun b ↦ if b then 1 else 0) with hL_def
  have hns_len : ns.length = k := by simp [hns_def, hk_def]
  have hL_len : L.length = q := by
    rw [hL_def, List.length_map, List.length_lowerChristoffel]; omega
  let F : ℕ → ℕ := fun s ↦ (s * q + k - 1) / k
  have hF0 : F 0 = 0 := by
    simp only [F, zero_mul, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have hFk : F k = q := by
    simp only [F]
    have hEq : k * q + k - 1 = (k - 1) + k * q := by omega
    rw [hEq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega : k - 1 < k), zero_add]
  have hF_mono : ∀ {a b : ℕ}, a ≤ b → F a ≤ F b := fun hab ↦
    Nat.div_le_div_right
      (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right q hab) _) _)
  have hF_step : ∀ r (hr : r < k),
      F r + 1 ≤ F (r + 1) ∧ ns[r]'(by omega) = F (r + 1) - F r := by
    intro r hr
    let g : ℕ → ℕ := fun s ↦ (s * y + k - 1) / k
    have hFg : ∀ s, F s = g s + s * m := fun s ↦ by
      simp only [F, g]
      have hEq : s * q + k - 1 = (s * y + k - 1) + (s * m) * k := by
        have h1 : s * q = s * y + (s * m) * k := by rw [hqk_eq]; ring
        omega
      rw [hEq, Nat.add_mul_div_right _ _ hpos]
    have hg_mono : g r ≤ g (r + 1) :=
      Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.add_le_add_right (Nat.mul_le_mul_right y (Nat.le_succ r)) _) _)
    have hg_le1 : g (r + 1) ≤ g r + 1 := by
      simp only [g]
      have hle : (r + 1) * y + k - 1 ≤ (r * y + k - 1) + k := by
        have h1 : (r + 1) * y = r * y + y := by ring
        omega
      calc ((r + 1) * y + k - 1) / k ≤ ((r * y + k - 1) + k) / k := Nat.div_le_div_right hle
        _ = (r * y + k - 1) / k + 1 := Nat.add_div_right _ hpos
    have hF_diff : F (r + 1) - F r = m + (g (r + 1) - g r) := by
      rw [hFg (r + 1), hFg r]
      have h1 : (r + 1) * m = r * m + m := by ring
      omega
    have hF_lt : F r + 1 ≤ F (r + 1) := by
      rw [hFg (r + 1), hFg r]
      have h1 : (r + 1) * m = r * m + m := by ring
      omega
    refine ⟨hF_lt, ?_⟩
    rw [hF_diff]
    simp only [hns_def, List.getElem_reverse, List.getElem_map, List.length_map,
      christoffelList_def, List.length_lowerChristoffel]
    have hidx_lt : x + y - 1 - r < x + y := by omega
    rw [List.getElem_lowerChristoffel x y hidx_lt]
    have hA1 := div_add_ceil_div_eq hpos (y := y) (A := r * y)
      (Nat.mul_le_mul_right y (le_of_lt hr))
    have hA2 := div_add_ceil_div_eq hpos (y := y) (A := (r + 1) * y)
      (Nat.mul_le_mul_right y (Nat.succ_le_of_lt hr))
    have hsub1 : k * y - r * y = (k - r) * y := (Nat.sub_mul k r y).symm
    have hsub2 : k * y - (r + 1) * y = (k - 1 - r) * y := by
      rw [← Nat.sub_mul]; congr 1; omega
    rw [hsub1] at hA1
    rw [hsub2] at hA2
    have hidx : k - 1 - r + 1 = k - r := by omega
    rw [← hk_def, hidx]
    have hg1 : g r = (r * y + k - 1) / k := rfl
    have hg2 : g (r + 1) = ((r + 1) * y + k - 1) / k := rfl
    by_cases hgt : g (r + 1) > g r
    · have hyes : ((k - r) * y) / k > ((k - 1 - r) * y) / k := by omega
      simp only [decide_eq_true hyes, ↓reduceIte]
      have hto : ((m : ℤ) + 1).toNat = m + 1 := by omega
      rw [hto]; omega
    · have hno : ¬ (((k - r) * y) / k > ((k - 1 - r) * y) / k) := by omega
      simp only [decide_eq_false hno, Bool.false_eq_true, ↓reduceIte]
      have hto : (m : ℤ).toNat = m := Int.toNat_natCast m
      rw [hto]; omega
  have htake : ∀ t, t ≤ k → expandZeroOne (ns.take t) = L.take (F t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [hF0]
    | succ t ih =>
      intro ht
      have ht_lt : t < k := by omega
      obtain ⟨hFlt, hns_t⟩ := hF_step t ht_lt
      have hFt_le_q : F (t + 1) ≤ q := hFk ▸ hF_mono ht
      rw [List.take_succ_eq_append_getElem (by omega : t < ns.length),
        expandZeroOne_append, ih (by omega), expandZeroOne_cons, expandZeroOne_nil, hns_t]
      refine List.ext_getElem ?_ ?_
      · simp only [List.length_append, List.length_take, List.length_replicate, List.length_cons,
          List.length_nil, hL_len]
        omega
      · intro i hi₁ hi₂
        have hi_lt : i < F (t + 1) := by
          simp only [List.length_take, hL_len] at hi₂; omega
        rw [List.getElem_take]
        by_cases hlt_Ft : i < F t
        · rw [List.getElem_append_left (by simp only [List.length_take, hL_len]; omega),
            List.getElem_take]
        · have hge_Ft : F t ≤ i := by omega
          rw [List.getElem_append_right (by simp only [List.length_take, hL_len]; omega)]
          have hlen_take : (L.take (F t)).length = F t := by
            rw [List.length_take, hL_len]; omega
          simp only [hlen_take]
          have hL_i : L[i]'(by omega) =
              if decide (((i + 1) * k) / q > (i * k) / q) then 1 else 0 := by
            simp only [hL_def, List.getElem_map]
            rw [List.getElem_lowerChristoffel (q - k) k (by omega)]
            simp [Nat.sub_add_cancel hk_le_q]
          rw [hL_i]
          have hlow : t * q ≤ i * k := by
            by_contra hlt_mul
            have : i < F t := (lt_ceil_div_iff hpos).mpr (by omega)
            omega
          have hhigh : i * k < (t + 1) * q := (lt_ceil_div_iff hpos).mp hi_lt
          have hdiv_i : (i * k) / q = t := div_eq_of_le_of_lt hq_pos hlow hhigh
          by_cases hlast : i + 1 < F (t + 1)
          · have hlt_rep : i - F t < (List.replicate (F (t + 1) - F t - 1) 0).length := by
              rw [List.length_replicate]; omega
            rw [List.getElem_append_left hlt_rep, List.getElem_replicate]
            have hhigh' : (i + 1) * k < (t + 1) * q := (lt_ceil_div_iff hpos).mp hlast
            have hlow' : t * q ≤ (i + 1) * k :=
              le_trans hlow (Nat.mul_le_mul_right k (Nat.le_succ i))
            have hdiv_i1 : ((i + 1) * k) / q = t := div_eq_of_le_of_lt hq_pos hlow' hhigh'
            simp [hdiv_i, hdiv_i1]
          · have hge_rep : (List.replicate (F (t + 1) - F t - 1) 0).length ≤ i - F t := by
              rw [List.length_replicate]; omega
            rw [List.getElem_append_right hge_rep]
            have hzero_idx : i - F t - (List.replicate (F (t + 1) - F t - 1) 0).length = 0 := by
              rw [List.length_replicate]; omega
            simp only [hzero_idx, List.getElem_cons_zero]
            have hlow' : (t + 1) * q ≤ (i + 1) * k := by
              by_contra hlt_mul
              have : i + 1 < F (t + 1) := (lt_ceil_div_iff hpos).mpr (by omega)
              omega
            have hdiv_ge : t + 1 ≤ ((i + 1) * k) / q := (Nat.le_div_iff_mul_le hq_pos).mpr hlow'
            have hgt_div : ((i + 1) * k) / q > (i * k) / q := by omega
            simp [hgt_div]
  have hfull := htake k le_rfl
  rw [hFk, ← hns_len, List.take_length, ← hL_len, List.take_length] at hfull
  exact hfull

/-! ## The reduction bijection `Θ : NecklaceNPrime ≃ NecklaceNStar` and Lemma `lem:eta` -/

/-- Expands a list of positive natural numbers into an integer list over `{0, 1}` by sending each
`n` to `n - 1` zeros followed by `1`. -/
def thetaList (ns : List ℕ) : List ℤ :=
  (expandZeroOne ns).map Int.ofNat

/-- Defining equation for `thetaList`. -/
theorem thetaList_def (ns : List ℕ) :
    thetaList ns = (expandZeroOne ns).map Int.ofNat := by
  rw [thetaList]

/-- Evaluation of `thetaList` on the empty list. -/
@[simp]
theorem thetaList_nil : thetaList [] = [] := by
  rw [thetaList_def, expandZeroOne_nil, List.map_nil]

/-- Concatenation compatibility of `thetaList`. -/
@[simp]
theorem thetaList_append (xs ys : List ℕ) :
    thetaList (xs ++ ys) = thetaList xs ++ thetaList ys := by
  rw [thetaList_def, thetaList_def, thetaList_def, expandZeroOne_append, List.map_append]

/-- `thetaList` preserves cyclic rotation equivalence. -/
theorem thetaList_isRotated {ns ms : List ℕ} (h : ns ~r ms) :
    thetaList ns ~r thetaList ms := by
  rcases h with ⟨k, rfl⟩
  rw [List.rotate_eq_drop_append_take_mod, thetaList_append]
  have hsplit : ns = ns.take (k % ns.length) ++ ns.drop (k % ns.length) :=
    (List.take_append_drop _ ns).symm
  conv_lhs => rw [hsplit, thetaList_append]
  exact List.isRotated_append

/-- The zero-one reduction map `Θ` on integer necklaces. -/
def thetaMap (ω : Cycle ℤ) : Cycle ℤ :=
  Quotient.liftOn (toNatCycle ω) (fun ns ↦ (thetaList ns : Cycle ℤ))
    (fun _ _ h ↦ Cycle.coe_eq_coe.mpr (thetaList_isRotated h))

/-- Defining equation for `thetaMap`. -/
theorem thetaMap_def (ω : Cycle ℤ) :
    thetaMap ω =
      Quotient.liftOn (toNatCycle ω) (fun ns ↦ (thetaList ns : Cycle ℤ))
        (fun _ _ h ↦ Cycle.coe_eq_coe.mpr (thetaList_isRotated h)) := by
  rw [thetaMap]

/-- Evaluation of `thetaMap` on a natural-number list coerced into `Cycle ℤ`. -/
@[simp]
theorem thetaMap_ofList_nat (ns : List ℕ) :
    thetaMap ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) = (thetaList ns : Cycle ℤ) := by
  rw [thetaMap_def, toNatCycle_ofList, List.map_map]
  have hid : (Int.toNat ∘ Int.ofNat) = id := by
    funext n
    rfl
  rw [hid, List.map_id]
  rfl

/-- Action of `thetaMap` on a Christoffel necklace: for `1 ≤ x + y` and `1 ≤ m`,
`Θ(christoffelNecklace x y m) = christoffelNecklace (q - k) k 0` where `k = x + y` and
`q = m * x + (m + 1) * y`. -/
theorem thetaMap_christoffelNecklace {x y m : ℕ} (hpos : 1 ≤ x + y) (hm : 1 ≤ m) :
    thetaMap (christoffelNecklace x y (m : ℤ)) =
      christoffelNecklace (m * x + (m + 1) * y - (x + y)) (x + y) 0 := by
  have hrev_cyc :
      ((christoffelList x y (m : ℤ)).reverse : Cycle ℤ) = christoffelNecklace x y (m : ℤ) := by
    have hsv : HasSmallVariation (christoffelNecklace x y (m : ℤ)) := by
      rw [christoffelNecklace_def, hasSmallVariation_ofList]
      exact hasSmallVariationList_christoffelList (by omega) (m : ℤ)
    have h := reverse_eq_self_of_hasSmallVariation hsv
    rw [christoffelNecklace_def, Cycle.reverse_coe] at h
    rwa [← christoffelNecklace_def] at h
  have hnonneg : ∀ a ∈ (christoffelList x y (m : ℤ)).reverse, 0 ≤ a := by
    intro a ha
    rw [List.mem_reverse, mem_christoffelList_iff] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  set ns : List ℕ := ((christoffelList x y (m : ℤ)).map Int.toNat).reverse with hns_def
  have hcoe_ns : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) = christoffelNecklace x y (m : ℤ) := by
    rw [← hrev_cyc]
    congr 1
    rw [hns_def, ← List.map_reverse, List.map_map]
    refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id _)
    exact Int.toNat_of_nonneg (hnonneg a ha)
  rw [← hcoe_ns, thetaMap_ofList_nat, thetaList_def,
    expandZeroOne_christoffel_reverse (by omega) hm, christoffelNecklace_def, christoffelList_def,
    List.map_map]
  congr 1
  refine List.map_congr_left fun b _ ↦ ?_
  cases b <;> rfl

private theorem christoffelNecklace_mem_necklaceNStar {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) : christoffelNecklace a b 0 ∈ NecklaceNStar := by
  have hpos : 0 < a + b := by omega
  rw [mem_necklaceNStar_iff, christoffelNecklace_def, hasSmallVariation_ofList,
    isPrimitiveNecklace_ofList]
  refine ⟨hasSmallVariationList_christoffelList hpos 0,
    (isPrimitive_christoffelList_iff hpos 0).mpr hcop, fun z hz ↦ ?_, ?_, ?_⟩
  · rw [Cycle.mem_coe_iff, mem_christoffelList_iff] at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  · intro h0
    have hlen := (Cycle.coe_eq_coe.mp h0).perm.length_eq
    simp only [length_christoffelList, List.length_singleton] at hlen
    omega
  · intro h1
    have hlen := (Cycle.coe_eq_coe.mp h1).perm.length_eq
    simp only [length_christoffelList, List.length_singleton] at hlen
    omega

/-- Every parameter triple `(x, y, m) ∈ ParamN` produces a necklace in `NecklaceN`. -/
theorem christoffelNecklace_mem_necklaceN_of_mem_paramN {x y m : ℕ}
    (hp : (x, y, m) ∈ ParamN) : christoffelNecklace x y (m : ℤ) ∈ NecklaceN := by
  have h := (necklaceNEquivParamN.symm ⟨(x, y, m), hp⟩).2
  rwa [necklaceNEquivParamN_symm_apply] at h

/-- Every parameter triple `(x, y, m) ∈ ParamN` with `1 ≤ m` and `(x, y, m) ≠ (1, 0, 1)`
produces a necklace in `NecklaceNPrime`. -/
theorem christoffelNecklace_mem_necklaceNPrime {x y m : ℕ} (hp : (x, y, m) ∈ ParamN)
    (hm : 1 ≤ m) (hne1 : ¬ (x = 1 ∧ y = 0 ∧ m = 1)) :
    christoffelNecklace x y (m : ℤ) ∈ NecklaceNPrime := by
  rw [mem_necklaceNPrime_iff]
  refine ⟨christoffelNecklace_mem_necklaceN_of_mem_paramN hp, ?_, ?_⟩
  · intro h0
    rw [christoffelNecklace_def] at h0
    have hmem : (0 : ℤ) ∈ christoffelList x y (m : ℤ) :=
      (Cycle.coe_eq_coe.mp h0).perm.mem_iff.mpr List.mem_cons_self
    rw [mem_christoffelList_iff] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · intro h1
    rw [christoffelNecklace_def] at h1
    have hperm := (Cycle.coe_eq_coe.mp h1).perm
    have hlen := hperm.length_eq
    simp only [length_christoffelList, List.length_singleton] at hlen
    have hmem : (1 : ℤ) ∈ christoffelList x y (m : ℤ) := hperm.mem_iff.mpr List.mem_cons_self
    rw [mem_christoffelList_iff] at hmem
    rw [mem_paramN_iff] at hp
    dsimp only at hp
    rcases hp with ⟨hx, hy, _, _⟩ | ⟨rfl, rfl⟩
    · omega
    · rcases hmem with ⟨_, h⟩ | ⟨h0, _⟩ <;> omega

private theorem paramN_of_mem_necklaceNPrime {ω : Cycle ℤ} (hω : ω ∈ NecklaceNPrime) :
    ∃ x y m : ℕ, (x, y, m) ∈ ParamN ∧ 1 ≤ m ∧ ¬ (x = 1 ∧ y = 0 ∧ m = 1) ∧
      ω = christoffelNecklace x y (m : ℤ) := by
  set p := necklaceNEquivParamN ⟨ω, necklaceNPrime_subset_necklaceN hω⟩ with hp_def
  have hω_eq : ω = christoffelNecklace p.1.1 p.1.2.1 (p.1.2.2 : ℤ) := by
    have h := congrArg Subtype.val
      (necklaceNEquivParamN.symm_apply_apply ⟨ω, necklaceNPrime_subset_necklaceN hω⟩)
    rw [← hp_def, necklaceNEquivParamN_symm_apply] at h
    exact h.symm
  rcases p with ⟨⟨x, y, m⟩, hp⟩
  dsimp only at hω_eq
  refine ⟨x, y, m, hp, ?_, ?_, hω_eq⟩
  · by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    rw [mem_paramN_iff] at hp
    dsimp only at hp
    rcases hp with ⟨_, _, h0, _⟩ | ⟨rfl, rfl⟩
    · omega
    · have hzero : christoffelNecklace 1 0 (0 : ℤ) = (([0] : List ℤ) : Cycle ℤ) := by
        simp [christoffelNecklace_def, christoffelList_def, List.lowerChristoffel_def]
      exact (mem_necklaceNPrime_iff.mp hω).2.1 (hω_eq.trans hzero)
  · rintro ⟨rfl, rfl, rfl⟩
    have hone : christoffelNecklace 1 0 (1 : ℤ) = (([1] : List ℤ) : Cycle ℤ) := by
      simp [christoffelNecklace_def, christoffelList_def, List.lowerChristoffel_def]
    exact (mem_necklaceNPrime_iff.mp hω).2.2 (hω_eq.trans hone)

private theorem coprime_sub_add_of_paramN {x y m : ℕ} (hp : (x, y, m) ∈ ParamN) (hm : 1 ≤ m)
    (hne1 : ¬ (x = 1 ∧ y = 0 ∧ m = 1)) :
    0 < m * x + (m + 1) * y - (x + y) ∧ 0 < x + y ∧
      Nat.Coprime (m * x + (m + 1) * y - (x + y)) (x + y) := by
  have hsub : m * x + (m + 1) * y - (x + y) = (m - 1) * (x + y) + y := by
    have h1 : m * x + (m + 1) * y = (m - 1) * (x + y) + y + (x + y) := by
      have : (m - 1) + 1 = m := by omega
      calc m * x + (m + 1) * y
          = ((m - 1) + 1) * x + (((m - 1) + 1) + 1) * y := by rw [this]
        _ = (m - 1) * (x + y) + y + (x + y) := by ring
    omega
  rw [hsub]
  rw [mem_paramN_iff] at hp
  dsimp only at hp
  rcases hp with ⟨hx, hy, _, hcop⟩ | ⟨rfl, rfl⟩
  · refine ⟨by omega, by omega, ?_⟩
    have h1 : Nat.Coprime y (x + y) := Nat.coprime_add_self_right.mpr hcop.symm
    rw [Nat.add_comm, Nat.coprime_add_mul_right_left]
    exact h1
  · have hm2 : 2 ≤ m := by omega
    refine ⟨by omega, by omega, ?_⟩
    simp

/-- `thetaMap` maps `NecklaceNPrime` into `NecklaceNStar`. -/
theorem thetaMap_mem_necklaceNStar {ω : Cycle ℤ} (hω : ω ∈ NecklaceNPrime) :
    thetaMap ω ∈ NecklaceNStar := by
  obtain ⟨x, y, m, hp, hm, hne1, rfl⟩ := paramN_of_mem_necklaceNPrime hω
  obtain ⟨ha, hb, hcop⟩ := coprime_sub_add_of_paramN hp hm hne1
  rw [thetaMap_christoffelNecklace hb hm]
  exact christoffelNecklace_mem_necklaceNStar ha hb hcop

private theorem thetaMap_bijective_on_necklaceNPrime :
    Function.Bijective
      (fun ω : NecklaceNPrime ↦
        (⟨thetaMap ω.1, thetaMap_mem_necklaceNStar ω.2⟩ : NecklaceNStar)) := by
  constructor
  · rintro ⟨ω₁, hω₁⟩ ⟨ω₂, hω₂⟩ hEq
    have hcyc : thetaMap ω₁ = thetaMap ω₂ := congrArg Subtype.val hEq
    obtain ⟨x₁, y₁, m₁, hp₁, hm₁, hne₁, rfl⟩ := paramN_of_mem_necklaceNPrime hω₁
    obtain ⟨x₂, y₂, m₂, hp₂, hm₂, hne₂, rfl⟩ := paramN_of_mem_necklaceNPrime hω₂
    obtain ⟨_, hk₁, _⟩ := coprime_sub_add_of_paramN hp₁ hm₁ hne₁
    obtain ⟨_, hk₂, _⟩ := coprime_sub_add_of_paramN hp₂ hm₂ hne₂
    rw [thetaMap_christoffelNecklace hk₁ hm₁, thetaMap_christoffelNecklace hk₂ hm₂,
      christoffelNecklace_def, christoffelNecklace_def, Cycle.coe_eq_coe] at hcyc
    have hperm := hcyc.perm
    have hcnt0 : m₁ * x₁ + (m₁ + 1) * y₁ - (x₁ + y₁) = m₂ * x₂ + (m₂ + 1) * y₂ - (x₂ + y₂) := by
      have := hperm.count_eq (0 : ℤ)
      simpa using this
    have hcnt1 : x₁ + y₁ = x₂ + y₂ := by
      have := hperm.count_eq ((0 : ℤ) + 1)
      rw [count_christoffelList_high, count_christoffelList_high] at this
      exact this
    have hsub₁ : m₁ * x₁ + (m₁ + 1) * y₁ - (x₁ + y₁) = y₁ + (x₁ + y₁) * (m₁ - 1) := by
      have h1 : (m₁ - 1) + 1 = m₁ := by omega
      have h2 : m₁ * x₁ + (m₁ + 1) * y₁ = y₁ + (x₁ + y₁) * (m₁ - 1) + (x₁ + y₁) := by
        calc m₁ * x₁ + (m₁ + 1) * y₁
            = ((m₁ - 1) + 1) * x₁ + (((m₁ - 1) + 1) + 1) * y₁ := by rw [h1]
          _ = y₁ + (x₁ + y₁) * (m₁ - 1) + (x₁ + y₁) := by ring
      omega
    have hsub₂ : m₂ * x₂ + (m₂ + 1) * y₂ - (x₂ + y₂) = y₂ + (x₂ + y₂) * (m₂ - 1) := by
      have h1 : (m₂ - 1) + 1 = m₂ := by omega
      have h2 : m₂ * x₂ + (m₂ + 1) * y₂ = y₂ + (x₂ + y₂) * (m₂ - 1) + (x₂ + y₂) := by
        calc m₂ * x₂ + (m₂ + 1) * y₂
            = ((m₂ - 1) + 1) * x₂ + (((m₂ - 1) + 1) + 1) * y₂ := by rw [h1]
          _ = y₂ + (x₂ + y₂) * (m₂ - 1) + (x₂ + y₂) := by ring
      omega
    have hy₁_lt : y₁ < x₁ + y₁ := by
      rw [mem_paramN_iff] at hp₁; dsimp only at hp₁
      rcases hp₁ with ⟨hx₁, _, _, _⟩ | ⟨rfl, rfl⟩ <;> omega
    have hy₂_lt : y₂ < x₂ + y₂ := by
      rw [mem_paramN_iff] at hp₂; dsimp only at hp₂
      rcases hp₂ with ⟨hx₂, _, _, _⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [hsub₁, hsub₂, hcnt1] at hcnt0
    have hy_eq : y₁ = y₂ := by
      have hmod := congrArg (· % (x₂ + y₂)) hcnt0
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : y₁ < x₂ + y₂), Nat.mod_eq_of_lt hy₂_lt] at hmod
      exact hmod
    have hm_eq : m₁ = m₂ := by
      have hdiv := congrArg (· / (x₂ + y₂)) hcnt0
      rw [Nat.add_mul_div_left _ _ hk₂, Nat.add_mul_div_left _ _ hk₂,
        Nat.div_eq_of_lt (by omega : y₁ < x₂ + y₂), Nat.div_eq_of_lt hy₂_lt,
        zero_add, zero_add] at hdiv
      omega
    have hx_eq : x₁ = x₂ := by omega
    apply Subtype.ext
    dsimp only
    rw [hx_eq, hy_eq, hm_eq]
  · rintro ⟨η, hη⟩
    rcases η with ⟨w⟩
    change ∃ x, _ = (⟨(w : Cycle ℤ), hη⟩ : NecklaceNStar)
    have hη' := mem_necklaceNStar_iff.mp hη
    have hw_sv : HasSmallVariationList w := (hasSmallVariation_ofList w).mp hη'.1
    have hw_pr : w.IsPrimitive := (isPrimitiveNecklace_ofList w).mp hη'.2.1
    have hw01 : ∀ z ∈ w, z = 0 ∨ z = 1 := fun z hz ↦ hη'.2.2.1 z (Cycle.mem_coe_iff.mpr hz)
    set a := w.count 0 with ha_def
    set b := w.count 1 with hb_def
    have ha_pos : 0 < a :=
      List.count_pos_iff.mpr (Cycle.mem_coe_iff.mp (zero_mem_of_mem_necklaceNStar hη))
    have hb_pos : 0 < b :=
      List.count_pos_iff.mpr (Cycle.mem_coe_iff.mp (one_mem_of_mem_necklaceNStar hη))
    have hcyc : (w : Cycle ℤ) = christoffelNecklace a b 0 :=
      eq_christoffelNecklace_of_hasSmallVariation hw_sv (m := 0) hw01
    have hcop_ab : Nat.Coprime a b := by
      rw [← isPrimitive_christoffelList_iff (by omega) 0]
      have hcyc' : (w : Cycle ℤ) = (christoffelList a b 0 : Cycle ℤ) := by
        rwa [christoffelNecklace_def] at hcyc
      exact (isPrimitive_of_isRotated (Cycle.coe_eq_coe.mp hcyc')).mp hw_pr
    set y := a % b with hy_def
    set x := b - y with hx_def
    set m := a / b + 1 with hm_def
    have hy_lt : y < b := Nat.mod_lt a hb_pos
    have hxy : x + y = b := by omega
    have hm_pos : 1 ≤ m := by rw [hm_def]; exact Nat.succ_pos _
    have hdiv_ab : b * (a / b) + y = a := Nat.div_add_mod a b
    have hp : (x, y, m) ∈ ParamN := by
      rw [mem_paramN_iff]
      rcases Nat.eq_zero_or_pos y with hy0 | hy_pos
      · right
        have hbdvd : b ∣ a := Nat.dvd_of_mod_eq_zero hy0
        have hb1 : b = 1 := by
          have := Nat.dvd_gcd hbdvd (dvd_refl b)
          rw [hcop_ab.gcd_eq_one] at this
          exact Nat.eq_one_of_dvd_one this
        exact ⟨by omega, hy0⟩
      · left
        have hcop_xy : Nat.Coprime x y := by
          have h1 : Nat.Coprime (y + (a / b) * b) b := by
            have h1' : y + (a / b) * b = a := by linarith [Nat.mul_comm b (a / b)]
            rwa [h1']
          have h2 : Nat.Coprime y b := by rwa [Nat.coprime_add_mul_right_left] at h1
          have h3 : Nat.Coprime (x + y) y := by rw [hxy]; exact h2.symm
          exact Nat.coprime_add_self_left.mp h3
        exact ⟨by omega, hy_pos, hm_pos, hcop_xy⟩
    have hne1 : ¬ (x = 1 ∧ y = 0 ∧ m = 1) := by
      rintro ⟨hx1, hy0, hm1⟩
      have hb1 : b = 1 := by omega
      have ha0 : a / b = 0 := by rw [hm_def] at hm1; omega
      rw [ha0, mul_zero, zero_add, hy0] at hdiv_ab
      omega
    have hmem : christoffelNecklace x y (m : ℤ) ∈ NecklaceNPrime :=
      christoffelNecklace_mem_necklaceNPrime hp hm_pos hne1
    refine ⟨⟨christoffelNecklace x y (m : ℤ), hmem⟩, Subtype.ext ?_⟩
    dsimp only
    rw [thetaMap_christoffelNecklace (by omega) hm_pos, hcyc]
    have hsub : m * x + (m + 1) * y - (x + y) = a := by
      have h1 : m * x + (m + 1) * y = b * (a / b) + y + b := by
        calc m * x + (m + 1) * y = (a / b + 1) * x + (a / b + 2) * y := by rw [hm_def]
          _ = (x + y) * (a / b) + y + (x + y) := by ring
          _ = b * (a / b) + y + b := by rw [hxy]
      omega
    rw [hsub, hxy]

/-- The bijection `Θ : NecklaceNPrime ≃ NecklaceNStar` (`[FL24, Lemma 2.9]`). -/
noncomputable def thetaEquiv : NecklaceNPrime ≃ NecklaceNStar :=
  Equiv.ofBijective _ thetaMap_bijective_on_necklaceNPrime

/-- Evaluation of `thetaEquiv` on the underlying `Cycle ℤ`. -/
@[simp]
theorem thetaEquiv_apply (ω : NecklaceNPrime) :
    (thetaEquiv ω : Cycle ℤ) = thetaMap ω.1 := by
  rw [thetaEquiv]
  rfl

/-- Lemma `lem:eta` (trace part): `thetaMap` preserves `necklaceTrace` on `NecklaceNPrime`. -/
theorem lemma_eta_trace {ω : Cycle ℤ} (hω : ω ∈ NecklaceNPrime) :
    necklaceTrace (thetaMap ω) = necklaceTrace ω := by
  obtain ⟨ns, rfl⟩ := exists_nat_list_of_mem_necklaceN (necklaceNPrime_subset_necklaceN hω)
  rw [thetaMap_ofList_nat, thetaList_def, necklaceTrace_ofList_nat, necklaceTrace_ofList_nat]
  refine wordTraceLR_expandZeroOne fun n hn ↦ ?_
  have hlt : (0 : ℤ) < (n : ℤ) :=
    pos_of_mem_necklaceNPrime hω (Cycle.mem_coe_iff.mpr (List.mem_map.mpr ⟨n, hn, rfl⟩))
  exact_mod_cast hlt

/-- Lemma `lem:eta`: every necklace `η ∈ NecklaceNStar` arises uniquely via `thetaMap` from a
necklace `ω ∈ NecklaceNPrime`, and both have the same trace. -/
theorem lemma_eta_of_mem_necklaceNStar {η : Cycle ℤ} (hη : η ∈ NecklaceNStar) :
    ∃! ω, ω ∈ NecklaceNPrime ∧ thetaMap ω = η ∧ necklaceTrace η = necklaceTrace ω := by
  set ω₀ := thetaEquiv.symm ⟨η, hη⟩ with hω₀_def
  have hθ : thetaMap ω₀.1 = η := by
    have h := congrArg Subtype.val (thetaEquiv.apply_symm_apply ⟨η, hη⟩)
    rw [← hω₀_def, thetaEquiv_apply] at h
    exact h
  refine ⟨ω₀.1, ⟨ω₀.2, hθ, hθ ▸ lemma_eta_trace ω₀.2⟩, ?_⟩
  rintro ω ⟨hω, hωθ, _⟩
  have hEq : thetaEquiv ⟨ω, hω⟩ = thetaEquiv ω₀ := by
    apply Subtype.ext
    rw [thetaEquiv_apply, thetaEquiv_apply, hωθ, hθ]
  exact congrArg Subtype.val (thetaEquiv.injective hEq)

/-! ## Balanced cyclic words, Christoffel stairs, and the running example -/

/-- The binary word `a b^{n_1} ··· a b^{n_k}` encoded over `Bool` with `false = a` and
`true = b`. -/
def balancedWordOfList (ns : List ℕ) : List Bool :=
  ns.flatMap fun n ↦ false :: List.replicate n true

/-- Defining equation for `balancedWordOfList`. -/
theorem balancedWordOfList_def (ns : List ℕ) :
    balancedWordOfList ns = ns.flatMap fun n ↦ false :: List.replicate n true := by
  rw [balancedWordOfList]

/-- Evaluation of `balancedWordOfList` on the empty list. -/
@[simp]
theorem balancedWordOfList_nil : balancedWordOfList [] = [] := by
  rw [balancedWordOfList_def, List.flatMap_nil]

/-- Evaluation of `balancedWordOfList` on a cons list. -/
@[simp]
theorem balancedWordOfList_cons (n : ℕ) (ns : List ℕ) :
    balancedWordOfList (n :: ns) = false :: List.replicate n true ++ balancedWordOfList ns := by
  rw [balancedWordOfList_def, List.flatMap_cons, ← balancedWordOfList_def]

/-- Concatenation compatibility of `balancedWordOfList`. -/
@[simp]
theorem balancedWordOfList_append (xs ys : List ℕ) :
    balancedWordOfList (xs ++ ys) = balancedWordOfList xs ++ balancedWordOfList ys := by
  rw [balancedWordOfList_def, balancedWordOfList_def, balancedWordOfList_def, List.flatMap_append]

/-- `balancedWordOfList` preserves cyclic rotation equivalence. -/
theorem balancedWordOfList_isRotated {xs ys : List ℕ} (h : xs ~r ys) :
    balancedWordOfList xs ~r balancedWordOfList ys := by
  rcases h with ⟨k, rfl⟩
  rw [List.rotate_eq_drop_append_take_mod, balancedWordOfList_append]
  have hsplit : xs = xs.take (k % xs.length) ++ xs.drop (k % xs.length) :=
    (List.take_append_drop _ xs).symm
  conv_lhs => rw [hsplit, balancedWordOfList_append]
  exact List.isRotated_append

private theorem balancedWordOfList_eq_expandZeroOne_reverse (ns : List ℕ) :
    balancedWordOfList ns =
      ((expandZeroOne ((ns.map (· + 1)).reverse)).reverse).map (fun d ↦ decide (d = 0)) := by
  induction ns with
  | nil =>
    simp
  | cons n ns ih =>
    rw [balancedWordOfList_cons, ih, List.map_cons, List.reverse_cons, expandZeroOne_append,
      expandZeroOne_cons, expandZeroOne_nil, List.reverse_append, List.map_append]
    congr 1
    rw [Nat.add_sub_cancel, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
      List.singleton_append, List.map_cons, List.map_replicate]
    rfl

/-- Exact Christoffel stair characterization of the balanced word `a b^{n_1} ··· a b^{n_k}`
associated to `christoffelList x y m`. -/
theorem balancedWordOfList_christoffel {x y m : ℕ} (hpos : 0 < x + y) :
    balancedWordOfList ((christoffelList x y (m : ℤ)).map Int.toNat) =
      List.lowerChristoffel (x + y) (m * x + (m + 1) * y) := by
  have hmap :
      ((christoffelList x y (m : ℤ)).map Int.toNat).map (· + 1) =
        (christoffelList x y (((m + 1 : ℕ) : ℤ))).map Int.toNat := by
    simp only [christoffelList_def, List.map_map]
    refine List.map_congr_left fun b _ ↦ ?_
    cases b <;> simp only [Function.comp_apply, ↓reduceIte, Bool.false_eq_true] <;> omega
  rw [balancedWordOfList_eq_expandZeroOne_reverse, hmap,
    expandZeroOne_christoffel_reverse hpos (Nat.succ_le_succ (Nat.zero_le m))]
  have hsub : (m + 1) * x + (m + 1 + 1) * y - (x + y) = m * x + (m + 1) * y := by
    have h1 : (m + 1) * x + (m + 1 + 1) * y = m * x + (m + 1) * y + (x + y) := by ring
    omega
  rw [hsub, ← List.map_reverse, List.map_map]
  have hfn :
      ((fun d ↦ decide (d = 0)) ∘ fun b : Bool ↦ if b then 1 else 0) = (!·) := by
    funext b
    cases b <;> rfl
  rw [hfn, lowerChristoffel_reverse_not]

/-- Cyclic rotation form of the Christoffel stair characterization for balanced words
(Remark and Figure 2 of the paper). -/
theorem balancedWordOfList_christoffel_isRotated {x y m : ℕ} (hpos : 0 < x + y) :
    balancedWordOfList ((christoffelList x y (m : ℤ)).map Int.toNat) ~r
      List.lowerChristoffel (x + y) (m * x + (m + 1) * y) := by
  rw [balancedWordOfList_christoffel hpos]

/-- Any natural-number list representing `christoffelNecklace x y m` produces a balanced word
cyclically equivalent to `List.lowerChristoffel (x + y) (m * x + (m + 1) * y)`. -/
theorem balancedWordOfList_isRotated_of_eq_christoffel {ns : List ℕ} {x y m : ℕ}
    (hpos : 0 < x + y)
    (hcyc : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) = christoffelNecklace x y (m : ℤ)) :
    balancedWordOfList ns ~r List.lowerChristoffel (x + y) (m * x + (m + 1) * y) := by
  rw [christoffelNecklace_def, Cycle.coe_eq_coe] at hcyc
  have hrot : ns ~r (christoffelList x y (m : ℤ)).map Int.toNat := by
    have h := hcyc.map Int.toNat
    rw [List.map_map] at h
    have hid : (Int.toNat ∘ Int.ofNat) = id := by funext n; rfl
    simpa [hid] using h
  exact (balancedWordOfList_isRotated hrot).trans (balancedWordOfList_christoffel_isRotated hpos)

/-- The running example necklace `[3, 4, 4, 3, 4, 3, 4, 4, 3, 4, 3, 4]` from Section 3 and
Figures 1–2. -/
def exampleNecklaceList : List ℤ :=
  [3, 4, 4, 3, 4, 3, 4, 4, 3, 4, 3, 4]

/-- Defining equation for `exampleNecklaceList`. -/
theorem exampleNecklaceList_def :
    exampleNecklaceList = [3, 4, 4, 3, 4, 3, 4, 4, 3, 4, 3, 4] := by
  rw [exampleNecklaceList]

/-- The running example necklace equals `christoffelNecklace 5 7 3` (Figure 2, left). -/
theorem exampleNecklace_eq_christoffel :
    (exampleNecklaceList : Cycle ℤ) = christoffelNecklace 5 7 3 := by
  rw [exampleNecklaceList_def, christoffelNecklace_def, Cycle.coe_eq_coe]
  refine ⟨8, ?_⟩
  rw [christoffelList_def, List.lowerChristoffel_def]
  decide

/-- The running example necklace belongs to `NecklaceNPrime`. -/
theorem exampleNecklace_mem_necklaceNPrime :
    (exampleNecklaceList : Cycle ℤ) ∈ NecklaceNPrime := by
  rw [exampleNecklace_eq_christoffel]
  refine christoffelNecklace_mem_necklaceNPrime ?_ (by decide) (by decide)
  rw [mem_paramN_iff]
  left
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- The balanced word of the running example is a cyclic rotation of
`List.lowerChristoffel 12 43` (Figure 2, right). -/
theorem exampleNecklace_balancedWord_isRotated :
    balancedWordOfList (exampleNecklaceList.map Int.toNat) ~r List.lowerChristoffel 12 43 := by
  have hcyc : (((exampleNecklaceList.map Int.toNat).map Int.ofNat : List ℤ) : Cycle ℤ) =
      christoffelNecklace 5 7 (3 : ℤ) := by
    rw [← exampleNecklace_eq_christoffel, exampleNecklaceList_def]
    rfl
  exact balancedWordOfList_isRotated_of_eq_christoffel (x := 5) (y := 7) (m := 3) (by omega) hcyc

/-- Figure 1 run-length reduction: `[3, 4, 4, 3, 4, 3, 4, 4, 3, 4, 3, 4]` is obtained from its
run-length necklace `[2, 1, 2, 1, 1]` by replacing each `r` with `3` followed by `r` copies of
`4`. -/
theorem exampleNecklace_runLength_reduction :
    ([2, 1, 2, 1, 1] : List ℕ).flatMap (fun r ↦ (3 : ℤ) :: List.replicate r 4) =
      exampleNecklaceList := by
  rw [exampleNecklaceList_def]
  decide

/-- The Figure 1 reduced necklace `[2, 1, 2, 1, 1]` belongs to `NecklaceNPrime`. -/
theorem exampleReduction_mem_necklaceNPrime :
    (([2, 1, 2, 1, 1] : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime := by
  have hcyc : (([2, 1, 2, 1, 1] : List ℤ) : Cycle ℤ) = christoffelNecklace 3 2 (1 : ℤ) := by
    rw [christoffelNecklace_def, Cycle.coe_eq_coe]
    refine ⟨3, ?_⟩
    rw [christoffelList_def, List.lowerChristoffel_def]
    decide
  rw [hcyc]
  refine christoffelNecklace_mem_necklaceNPrime ?_ (by decide) (by decide)
  rw [mem_paramN_iff]
  left
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Action of `thetaMap` on `[2, 1, 2, 1, 1]` yields `[0, 1, 1, 0, 1, 1, 1]`. -/
theorem exampleNecklace_thetaMap :
    thetaMap (([2, 1, 2, 1, 1] : List ℤ) : Cycle ℤ) =
      (([0, 1, 1, 0, 1, 1, 1] : List ℤ) : Cycle ℤ) := by
  change thetaMap ((([2, 1, 2, 1, 1] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) = _
  rw [thetaMap_ofList_nat, thetaList_def, expandZeroOne_def]
  rfl

/-! ## Farey rational parametrization (`FareyUnit` and `FareyOpen`) -/

/-- Coprime pairs `(p, q)` representing reduced rationals `p / q ∈ [0, 1]`. -/
def FareyUnit : Set (ℕ × ℕ) :=
  {pq | pq.1 ≤ pq.2 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2}

/-- Defining equation for `FareyUnit`. -/
theorem fareyUnit_def :
    FareyUnit = {pq : ℕ × ℕ | pq.1 ≤ pq.2 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2} := by
  rw [FareyUnit]

/-- Membership characterization for `FareyUnit`. -/
@[simp]
theorem mem_fareyUnit_iff {pq : ℕ × ℕ} :
    pq ∈ FareyUnit ↔ pq.1 ≤ pq.2 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 := by
  rw [fareyUnit_def, Set.mem_ofPred_eq]

/-- Coprime pairs `(p, q)` representing reduced rationals `p / q ∈ (0, 1)`. -/
def FareyOpen : Set (ℕ × ℕ) :=
  {pq | 0 < pq.1 ∧ pq.1 < pq.2 ∧ Nat.Coprime pq.1 pq.2}

/-- Defining equation for `FareyOpen`. -/
theorem fareyOpen_def :
    FareyOpen = {pq : ℕ × ℕ | 0 < pq.1 ∧ pq.1 < pq.2 ∧ Nat.Coprime pq.1 pq.2} := by
  rw [FareyOpen]

/-- Membership characterization for `FareyOpen`. -/
@[simp]
theorem mem_fareyOpen_iff {pq : ℕ × ℕ} :
    pq ∈ FareyOpen ↔ 0 < pq.1 ∧ pq.1 < pq.2 ∧ Nat.Coprime pq.1 pq.2 := by
  rw [fareyOpen_def, Set.mem_ofPred_eq]

/-- `FareyOpen` is a subset of `FareyUnit`. -/
theorem fareyOpen_subset_fareyUnit : FareyOpen ⊆ FareyUnit := by
  intro pq hpq
  rw [mem_fareyOpen_iff] at hpq
  rw [mem_fareyUnit_iff]
  exact ⟨le_of_lt hpq.2.1, lt_trans hpq.1 hpq.2.1, hpq.2.2⟩

private def paramNToFareyUnitFun (p : ParamN) : FareyUnit :=
  ⟨if p.1.2.2 = 0 then (0, 1)
    else (p.1.1 + p.1.2.1, p.1.2.2 * p.1.1 + (p.1.2.2 + 1) * p.1.2.1), by
    rcases p with ⟨⟨x, y, m⟩, hp⟩
    dsimp only
    split_ifs with hm0
    · rw [mem_fareyUnit_iff]
      exact ⟨Nat.zero_le 1, Nat.one_pos, (Nat.coprime_zero_left 1).mpr rfl⟩
    · rw [mem_fareyUnit_iff]
      rw [mem_paramN_iff] at hp
      dsimp only at hp ⊢
      have hm : 1 ≤ m := by omega
      have hq : m * x + (m + 1) * y = y + m * (x + y) := by ring
      rcases hp with ⟨hx, hy, _, hcop⟩ | ⟨rfl, rfl⟩
      · refine ⟨by nlinarith, by nlinarith, ?_⟩
        rw [hq, Nat.coprime_add_mul_right_right]
        exact Nat.coprime_add_self_left.mpr hcop
      · refine ⟨by omega, by omega, ?_⟩
        simp⟩

private def fareyUnitToParamNFun (pq : FareyUnit) : ParamN :=
  ⟨if pq.1.1 = 0 then (1, 0, 0)
    else (pq.1.1 - pq.1.2 % pq.1.1, pq.1.2 % pq.1.1, pq.1.2 / pq.1.1), by
    rcases pq with ⟨⟨p, q⟩, hpq⟩
    rw [mem_fareyUnit_iff] at hpq
    dsimp only at hpq ⊢
    split_ifs with hp0
    · rw [mem_paramN_iff]; right; exact ⟨rfl, rfl⟩
    · rw [mem_paramN_iff]
      dsimp only
      have hp_pos : 0 < p := by omega
      have hmod_lt : q % p < p := Nat.mod_lt q hp_pos
      have hdiv_ge : 1 ≤ q / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
      have hdiv_eq : p * (q / p) + q % p = q := Nat.div_add_mod q p
      rcases Nat.eq_zero_or_pos (q % p) with hmod0 | hmod_pos
      · right
        have hpdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod0
        have hp1 : p = 1 := by
          have := Nat.dvd_gcd (dvd_refl p) hpdvd
          rw [hpq.2.2.gcd_eq_one] at this
          exact Nat.eq_one_of_dvd_one this
        exact ⟨by omega, hmod0⟩
      · left
        have hcop_pq' : Nat.Coprime p (q % p) := by
          have h1 : Nat.Coprime p (q % p + (q / p) * p) := by
            have h1' : q % p + (q / p) * p = q := by linarith [Nat.mul_comm p (q / p)]
            rw [h1']
            exact hpq.2.2
          rwa [Nat.coprime_add_mul_right_right] at h1
        have hcop_xy : Nat.Coprime (p - q % p) (q % p) := by
          have hEq : p - q % p + q % p = p := by omega
          generalize hr : q % p = r at hcop_pq' hEq ⊢
          rw [← hEq] at hcop_pq'
          exact Nat.coprime_add_self_left.mp hcop_pq'
        exact ⟨by omega, hmod_pos, hdiv_ge, hcop_xy⟩⟩

private def paramNEquivFareyUnit : ParamN ≃ FareyUnit where
  toFun := paramNToFareyUnitFun
  invFun := fareyUnitToParamNFun
  left_inv := by
    rintro ⟨⟨x, y, m⟩, hp⟩
    apply Subtype.ext
    rw [mem_paramN_iff] at hp
    dsimp only at hp
    simp only [paramNToFareyUnitFun, fareyUnitToParamNFun]
    split_ifs with hm0 hsum0
    · rcases hp with ⟨_, _, hm, _⟩ | ⟨rfl, rfl⟩
      · omega
      · simp [hm0]
    · simp at hsum0
    · rcases hp with ⟨hx, _, _, _⟩ | ⟨rfl, rfl⟩ <;> omega
    · have hp_pos : 0 < x + y := by omega
      have hy_lt : y < x + y := by
        rcases hp with ⟨hx, _, _, _⟩ | ⟨rfl, rfl⟩ <;> omega
      have hq : m * x + (m + 1) * y = y + (x + y) * m := by ring
      rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy_lt,
        Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hy_lt, zero_add]
      simp
  right_inv := by
    rintro ⟨⟨p, q⟩, hpq⟩
    apply Subtype.ext
    rw [mem_fareyUnit_iff] at hpq
    dsimp only at hpq
    simp only [paramNToFareyUnitFun, fareyUnitToParamNFun]
    split_ifs with hp0 hdiv0 hdiv0'
    · have hq1 : q = 1 := by
        have h1 : Nat.Coprime 0 q := hp0 ▸ hpq.2.2
        simpa using h1
      simp [hp0, hq1]
    · simp at hdiv0
    · dsimp only at hdiv0'
      have hp_pos : 0 < p := by omega
      have hdiv_ge : 1 ≤ q / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
      omega
    · have hp_pos : 0 < p := by omega
      have hmod_lt : q % p < p := Nat.mod_lt q hp_pos
      have hsum : p - q % p + q % p = p := by omega
      have hq_eq : q / p * (p - q % p) + (q / p + 1) * (q % p) = q := by
        calc q / p * (p - q % p) + (q / p + 1) * (q % p)
            = (p - q % p + q % p) * (q / p) + q % p := by ring
          _ = p * (q / p) + q % p := by rw [hsum]
          _ = q := Nat.div_add_mod q p
      simp [hsum, hq_eq]

/-- Bijection between `NecklaceN` and `FareyUnit` mapping `[0] ↦ (0, 1)`, `[1] ↦ (1, 1)`, and
`christoffelNecklace x y m ↦ (x + y, m * x + (m + 1) * y)`. -/
noncomputable def necklaceNEquivFareyUnit : NecklaceN ≃ FareyUnit :=
  necklaceNEquivParamN.trans paramNEquivFareyUnit

/-- Inverse evaluation of `necklaceNEquivFareyUnit`. -/
@[simp]
theorem necklaceNEquivFareyUnit_symm_apply (pq : FareyUnit) :
    (necklaceNEquivFareyUnit.symm pq : Cycle ℤ) =
      if pq.1.1 = 0 then (([0] : List ℤ) : Cycle ℤ)
      else christoffelNecklace (pq.1.1 - pq.1.2 % pq.1.1) (pq.1.2 % pq.1.1)
        ((pq.1.2 / pq.1.1 : ℕ) : ℤ) := by
  rw [necklaceNEquivFareyUnit, Equiv.symm_trans_apply, necklaceNEquivParamN_symm_apply]
  change christoffelNecklace (fareyUnitToParamNFun pq).1.1 (fareyUnitToParamNFun pq).1.2.1
    ((fareyUnitToParamNFun pq).1.2.2 : ℤ) = _
  simp only [fareyUnitToParamNFun]
  split_ifs with hp0
  · simp [christoffelNecklace_def, christoffelList_def, List.lowerChristoffel_def]
  · rfl

/-- `necklaceNEquivFareyUnit` maps `[0]` to `(0, 1)`. -/
theorem necklaceNEquivFareyUnit_zero :
    (necklaceNEquivFareyUnit
      ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ : ℕ × ℕ) = (0, 1) := by
  have hmem : (0, 1) ∈ FareyUnit := by
    rw [mem_fareyUnit_iff]
    exact ⟨Nat.zero_le 1, Nat.one_pos, (Nat.coprime_zero_left 1).mpr rfl⟩
  have hsymm : necklaceNEquivFareyUnit.symm ⟨(0, 1), hmem⟩ =
      ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := by
    apply Subtype.ext
    simp
  rw [← hsymm, necklaceNEquivFareyUnit.apply_symm_apply]

/-- `necklaceNEquivFareyUnit` maps `[1]` to `(1, 1)`. -/
theorem necklaceNEquivFareyUnit_one :
    (necklaceNEquivFareyUnit ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ : ℕ × ℕ) = (1, 1) := by
  have hmem : (1, 1) ∈ FareyUnit := by
    rw [mem_fareyUnit_iff]; exact ⟨le_rfl, Nat.one_pos, Nat.coprime_one_left 1⟩
  have hsymm : necklaceNEquivFareyUnit.symm ⟨(1, 1), hmem⟩ =
      ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := by
    apply Subtype.ext
    simp [christoffelNecklace_def, christoffelList_def, List.lowerChristoffel_def]
  rw [← hsymm, necklaceNEquivFareyUnit.apply_symm_apply]

/-- Forward evaluation of `necklaceNEquivFareyUnit` on a Christoffel necklace with `1 ≤ m`. -/
theorem necklaceNEquivFareyUnit_christoffel {x y m : ℕ} (hp : (x, y, m) ∈ ParamN) (hm : 1 ≤ m) :
    (necklaceNEquivFareyUnit
      ⟨christoffelNecklace x y (m : ℤ), christoffelNecklace_mem_necklaceN_of_mem_paramN hp⟩ :
        ℕ × ℕ) = (x + y, m * x + (m + 1) * y) := by
  have hsymm : necklaceNEquivParamN.symm ⟨(x, y, m), hp⟩ =
      ⟨christoffelNecklace x y (m : ℤ), christoffelNecklace_mem_necklaceN_of_mem_paramN hp⟩ := by
    apply Subtype.ext
    exact necklaceNEquivParamN_symm_apply ⟨(x, y, m), hp⟩
  rw [necklaceNEquivFareyUnit, Equiv.trans_apply, ← hsymm, necklaceNEquivParamN.apply_symm_apply]
  change (paramNToFareyUnitFun ⟨(x, y, m), hp⟩).1 = _
  simp only [paramNToFareyUnitFun]
  rw [ite_eq_right_iff.mpr (by omega)]

private theorem fareyUnit_mem_fareyOpen_of_mem_necklaceNPrime (ω : NecklaceNPrime) :
    (necklaceNEquivFareyUnit ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩).1 ∈ FareyOpen := by
  set pq := necklaceNEquivFareyUnit ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ with hpq_def
  have hpq_unit := mem_fareyUnit_iff.mp pq.2
  rw [mem_fareyOpen_iff]
  refine ⟨?_, ?_, hpq_unit.2.2⟩
  · by_contra hp0
    have hp_eq : pq.1.1 = 0 := by omega
    have hq_eq : pq.1.2 = 1 := by
      have h1 : Nat.Coprime 0 pq.1.2 := hp_eq ▸ hpq_unit.2.2
      simpa using h1
    have hzero : ω.1 = (([0] : List ℤ) : Cycle ℤ) := by
      have h := congrArg Subtype.val
        (necklaceNEquivFareyUnit.symm_apply_apply ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩)
      rw [← hpq_def, necklaceNEquivFareyUnit_symm_apply, hp_eq] at h
      simpa using h.symm
    exact (mem_necklaceNPrime_iff.mp ω.2).2.1 hzero
  · by_contra hge
    have hpq_eq : pq.1.1 = pq.1.2 := by omega
    have hq1 : pq.1.2 = 1 := by
      have h1 : Nat.Coprime pq.1.2 pq.1.2 := hpq_eq ▸ hpq_unit.2.2
      simpa using h1
    have hp1 : pq.1.1 = 1 := by omega
    have hone : ω.1 = (([1] : List ℤ) : Cycle ℤ) := by
      have h := congrArg Subtype.val
        (necklaceNEquivFareyUnit.symm_apply_apply ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩)
      rw [← hpq_def, necklaceNEquivFareyUnit_symm_apply, hp1, hq1] at h
      simp only [one_ne_zero, ↓reduceIte, Nat.mod_self, Nat.sub_zero, Nat.div_self Nat.one_pos] at h
      have h1c : christoffelNecklace 1 0 (1 : ℤ) = (([1] : List ℤ) : Cycle ℤ) := by
        simp [christoffelNecklace_def, christoffelList_def, List.lowerChristoffel_def]
      exact h.symm.trans h1c
    exact (mem_necklaceNPrime_iff.mp ω.2).2.2 hone

private theorem necklaceNEquivFareyUnit_symm_mem_necklaceNPrime (pq : FareyOpen) :
    (necklaceNEquivFareyUnit.symm ⟨pq.1, fareyOpen_subset_fareyUnit pq.2⟩).1 ∈ NecklaceNPrime := by
  have hpq := mem_fareyOpen_iff.mp pq.2
  rw [mem_necklaceNPrime_iff]
  refine ⟨(necklaceNEquivFareyUnit.symm ⟨pq.1, fareyOpen_subset_fareyUnit pq.2⟩).2, ?_, ?_⟩
  · intro h0
    have hEq : necklaceNEquivFareyUnit.symm ⟨pq.1, fareyOpen_subset_fareyUnit pq.2⟩ =
        ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext h0
    have happ := congrArg (fun x ↦ (necklaceNEquivFareyUnit x : ℕ × ℕ)) hEq
    rw [necklaceNEquivFareyUnit.apply_symm_apply, necklaceNEquivFareyUnit_zero] at happ
    have : pq.1.1 = 0 := congrArg Prod.fst happ
    omega
  · intro h1
    have hEq : necklaceNEquivFareyUnit.symm ⟨pq.1, fareyOpen_subset_fareyUnit pq.2⟩ =
        ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext h1
    have happ := congrArg (fun x ↦ (necklaceNEquivFareyUnit x : ℕ × ℕ)) hEq
    rw [necklaceNEquivFareyUnit.apply_symm_apply, necklaceNEquivFareyUnit_one] at happ
    have h1' : pq.1.1 = 1 := congrArg Prod.fst happ
    have h2' : pq.1.2 = 1 := congrArg Prod.snd happ
    omega

/-- Bijection between `NecklaceNPrime` and `FareyOpen` obtained by restricting
`necklaceNEquivFareyUnit`. -/
noncomputable def necklaceNPrimeEquivFareyOpen : NecklaceNPrime ≃ FareyOpen where
  toFun ω :=
    ⟨(necklaceNEquivFareyUnit ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩).1,
      fareyUnit_mem_fareyOpen_of_mem_necklaceNPrime ω⟩
  invFun pq :=
    ⟨(necklaceNEquivFareyUnit.symm ⟨pq.1, fareyOpen_subset_fareyUnit pq.2⟩).1,
      necklaceNEquivFareyUnit_symm_mem_necklaceNPrime pq⟩
  left_inv ω := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      (necklaceNEquivFareyUnit.symm_apply_apply ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩)
  right_inv pq := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      (necklaceNEquivFareyUnit.apply_symm_apply ⟨pq.1, fareyOpen_subset_fareyUnit pq.2⟩)

/-- Inverse evaluation of `necklaceNPrimeEquivFareyOpen`. -/
@[simp]
theorem necklaceNPrimeEquivFareyOpen_symm_apply (pq : FareyOpen) :
    (necklaceNPrimeEquivFareyOpen.symm pq : Cycle ℤ) =
      christoffelNecklace (pq.1.1 - pq.1.2 % pq.1.1) (pq.1.2 % pq.1.1)
        ((pq.1.2 / pq.1.1 : ℕ) : ℤ) := by
  have hp_pos : 0 < pq.1.1 := (mem_fareyOpen_iff.mp pq.2).1
  change (necklaceNEquivFareyUnit.symm ⟨pq.1, fareyOpen_subset_fareyUnit pq.2⟩ : Cycle ℤ) = _
  rw [necklaceNEquivFareyUnit_symm_apply]
  exact ite_eq_right_iff.mpr (by dsimp only; omega)

/-- `necklaceNPrimeEquivFareyOpen` agrees with `necklaceNEquivFareyUnit` on `NecklaceNPrime`. -/
theorem necklaceNPrimeEquivFareyOpen_val (ω : NecklaceNPrime) :
    (necklaceNPrimeEquivFareyOpen ω : ℕ × ℕ) =
      (necklaceNEquivFareyUnit ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ : ℕ × ℕ) := by
  rfl

/-- Forward evaluation of `necklaceNPrimeEquivFareyOpen` on a Christoffel necklace in
`NecklaceNPrime`. -/
theorem necklaceNPrimeEquivFareyOpen_christoffel {x y m : ℕ} (hp : (x, y, m) ∈ ParamN)
    (hm : 1 ≤ m) (hne1 : ¬ (x = 1 ∧ y = 0 ∧ m = 1)) :
    (necklaceNPrimeEquivFareyOpen
      ⟨christoffelNecklace x y (m : ℤ), christoffelNecklace_mem_necklaceNPrime hp hm hne1⟩ :
        ℕ × ℕ) = (x + y, m * x + (m + 1) * y) := by
  rw [necklaceNPrimeEquivFareyOpen_val]
  exact necklaceNEquivFareyUnit_christoffel hp hm

/-- Action of `thetaMap` on the necklace associated to `(p, q) ∈ FareyOpen`. -/
theorem thetaMap_necklaceNPrimeEquivFareyOpen_symm (pq : FareyOpen) :
    thetaMap (necklaceNPrimeEquivFareyOpen.symm pq : Cycle ℤ) =
      christoffelNecklace (pq.1.2 - pq.1.1) pq.1.1 0 := by
  have hpq := mem_fareyOpen_iff.mp pq.2
  have hmod_lt : pq.1.2 % pq.1.1 < pq.1.1 := Nat.mod_lt pq.1.2 hpq.1
  have hsum : pq.1.1 - pq.1.2 % pq.1.1 + pq.1.2 % pq.1.1 = pq.1.1 := by omega
  have hdiv_ge : 1 ≤ pq.1.2 / pq.1.1 := (Nat.le_div_iff_mul_le hpq.1).mpr (by omega)
  have hq : pq.1.2 / pq.1.1 * (pq.1.1 - pq.1.2 % pq.1.1) +
      (pq.1.2 / pq.1.1 + 1) * (pq.1.2 % pq.1.1) = pq.1.2 := by
    calc pq.1.2 / pq.1.1 * (pq.1.1 - pq.1.2 % pq.1.1) +
          (pq.1.2 / pq.1.1 + 1) * (pq.1.2 % pq.1.1)
        = (pq.1.1 - pq.1.2 % pq.1.1 + pq.1.2 % pq.1.1) * (pq.1.2 / pq.1.1) + pq.1.2 % pq.1.1 := by
            ring
      _ = pq.1.1 * (pq.1.2 / pq.1.1) + pq.1.2 % pq.1.1 := by rw [hsum]
      _ = pq.1.2 := Nat.div_add_mod pq.1.2 pq.1.1
  rw [necklaceNPrimeEquivFareyOpen_symm_apply, thetaMap_christoffelNecklace (by omega) hdiv_ge,
    hsum, hq]

end

end Papers.arxiv_2501_15550

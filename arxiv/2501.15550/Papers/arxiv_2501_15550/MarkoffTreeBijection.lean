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

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.NumberTheory.Markoff.Conjecture
public import Papers.arxiv_2501_15550.MatrixWords
public import Papers.arxiv_2501_15550.NecklaceReduction
public import Papers.arxiv_2501_15550.Necklaces
public import Papers.arxiv_2501_15550.TraceFormula

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Markoff.Descent

/-!
# Integer Necklace Function, Cohn–Stern–Brocot Tree, and Markoff Bijection

This module defines the integer-valued necklace function `Phi : NecklaceN → ℤ`, proves its
identification with the combinatorial trace formula `phiFormulaReal`, constructs the
Stern–Brocot and Cohn matrix trees on `SL(2, ℤ)` together with the exact Christoffel
concatenation identity, establishes the bijections between `NecklaceNPrime` and
`RegularMarkoffTriple` as well as between `NecklaceN` and `OrderedMarkoffTriple` matching
`Phi` to the largest entry of each triple, and deduces the image and uniqueness-conjecture
equivalences for `Phi` and `necklaceTrace`.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

public section

/-! ## The integer-valued necklace function `Phi` -/

/-- The positive-integer-valued necklace function `Φ(ω) = tr(ω) / 3` on `NecklaceN`. -/
def Phi (ω : NecklaceN) : ℤ :=
  necklaceTrace ω.1 / 3

/-- Defining equation for `Phi`. -/
theorem Phi_def (ω : NecklaceN) : Phi ω = necklaceTrace ω.1 / 3 := by
  rw [Phi]

/-- Multiplying `Phi ω` by `3` recovers `necklaceTrace ω.1`. -/
theorem three_mul_Phi (ω : NecklaceN) : 3 * Phi ω = necklaceTrace ω.1 := by
  rw [Phi_def]
  exact Int.mul_ediv_cancel' (three_dvd_necklaceTrace_of_mem_necklaceN ω.2)

/-- `Phi` takes strictly positive integer values on `NecklaceN`. -/
theorem Phi_pos (ω : NecklaceN) : 0 < Phi ω := by
  have hmul := three_mul_Phi ω
  have hle := three_le_necklaceTrace_of_mem_necklaceN ω.2
  omega

/-- The real cast of `Phi ω` coincides with `phiRealCycle (toNatCycle ω.1)`. -/
theorem Phi_cast_real (ω : NecklaceN) : (Phi ω : ℝ) = phiRealCycle (toNatCycle ω.1) := by
  obtain ⟨ns, hns⟩ := exists_nat_list_of_mem_necklaceN ω.2
  have hne : ns ≠ [] := by
    intro h0
    apply ne_nil_of_mem_necklaceN (hns ▸ ω.2)
    simp [h0]
  have hnat : toNatCycle ω.1 = (ns : Cycle ℕ) := by
    rw [← hns, toNatCycle_ofList, List.map_map]
    have hid : (Int.toNat ∘ Int.ofNat) = id := by
      funext n
      rfl
    rw [hid, List.map_id]
  have htr : cycleTraceLR (ns : Cycle ℕ) = 3 * Phi ω := by
    rw [three_mul_Phi, necklaceTrace_def, hnat]
  rw [hnat, phiRealCycle_eq_cycleTraceLR_div_three hne, htr]
  push_cast
  ring

/-- Direct identification of `(Phi ω : ℝ)` with the combinatorial formula `phiFormulaReal`. -/
theorem Phi_eq_formula {k : ℕ} (hk : 0 < k) (ns : List ℕ)
    (hns : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN) (hlen : ns.length = k) :
    (Phi ⟨((ns.map Int.ofNat : List ℤ) : Cycle ℤ), hns⟩ : ℝ) =
      phiFormulaReal (fun i : Fin k ↦ ns[i.1]'(by omega)) := by
  rw [Phi_cast_real, toNatCycle_ofList, List.map_map]
  have hid : (Int.toNat ∘ Int.ofNat) = id := by
    funext n
    rfl
  have hne : ns ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hlen
    omega
  have hof : List.ofFn (fun i : Fin k ↦ ns[i.1]'(by omega)) = ns := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [hid, List.map_id, phiRealCycle_ofList, phiRealList_eq_wordTraceLR_div_three hne,
    phiFormulaReal_eq_wordTraceLR_div_three hk, hof]

/-- Concrete evaluation: `Phi [0] = 1`. -/
theorem Phi_zero : Phi ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ = 1 := by
  have h := three_mul_Phi ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩
  rw [necklaceTrace_zero] at h
  omega

/-- Concrete evaluation: `Phi [1] = 2`. -/
theorem Phi_one : Phi ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ = 2 := by
  have h := three_mul_Phi ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩
  rw [necklaceTrace_one] at h
  omega

/-- Concrete evaluation: `Phi [2] = 5`. -/
theorem Phi_two :
    Phi ⟨(([2] : List ℤ) : Cycle ℤ),
      necklaceNPrime_subset_necklaceN two_mem_necklaceNPrime⟩ = 5 := by
  have h := three_mul_Phi
    ⟨(([2] : List ℤ) : Cycle ℤ), necklaceNPrime_subset_necklaceN two_mem_necklaceNPrime⟩
  rw [necklaceTrace_two] at h
  omega

/-- The necklace `[1, 2]` belongs to `NecklaceNPrime`. -/
theorem pair_one_two_mem_necklaceNPrime : (([1, 2] : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime := by
  have hcyc : (([1, 2] : List ℤ) : Cycle ℤ) = christoffelNecklace 1 1 (1 : ℤ) := by
    rw [christoffelNecklace_def, Cycle.coe_eq_coe]
    refine ⟨0, ?_⟩
    rw [christoffelList_def, List.lowerChristoffel_def]
    decide
  rw [hcyc]
  refine christoffelNecklace_mem_necklaceNPrime ?_ (by decide) (by decide)
  rw [mem_paramN_iff]
  left
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Concrete evaluation: `Phi [1, 2] = 29`. -/
theorem Phi_pair_one_two :
    Phi ⟨(([1, 2] : List ℤ) : Cycle ℤ),
      necklaceNPrime_subset_necklaceN pair_one_two_mem_necklaceNPrime⟩ = 29 := by
  have h := three_mul_Phi
    ⟨(([1, 2] : List ℤ) : Cycle ℤ),
      necklaceNPrime_subset_necklaceN pair_one_two_mem_necklaceNPrime⟩
  have htr : necklaceTrace (([1, 2] : List ℤ) : Cycle ℤ) = 87 := by
    change necklaceTrace ((([1, 2] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) = 87
    rw [necklaceTrace_ofList_nat, wordTraceLR_pair_one_two]
  rw [htr] at h
  omega

/-- Every necklace in `NecklaceNPrime` satisfies `5 ≤ Phi ω`. -/
theorem five_le_Phi_of_mem_necklaceNPrime {ω : Cycle ℤ} (hω : ω ∈ NecklaceNPrime) :
    5 ≤ Phi ⟨ω, necklaceNPrime_subset_necklaceN hω⟩ := by
  have h1 := three_mul_Phi ⟨ω, necklaceNPrime_subset_necklaceN hω⟩
  dsimp only at h1
  have h2 := fifteen_le_necklaceTrace_of_mem_necklaceNPrime hω
  omega

/-! ## Ordered and regular positive Markoff triples -/

/-- Ordered positive Markoff triples `(a, b, c)` with `0 < a ≤ b ≤ c` and
`a^2 + b^2 + c^2 = 3 * a * b * c`. -/
def OrderedMarkoffTriple : Set (ℤ × ℤ × ℤ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 3 * t.1 * t.2.1 * t.2.2}

/-- Defining equation for `OrderedMarkoffTriple`. -/
theorem orderedMarkoffTriple_def :
    OrderedMarkoffTriple =
      {t : ℤ × ℤ × ℤ | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 3 * t.1 * t.2.1 * t.2.2} := by
  rw [OrderedMarkoffTriple]

/-- Membership characterization for `OrderedMarkoffTriple`. -/
@[simp]
theorem mem_orderedMarkoffTriple_iff {t : ℤ × ℤ × ℤ} :
    t ∈ OrderedMarkoffTriple ↔
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 3 * t.1 * t.2.1 * t.2.2 := by
  rw [orderedMarkoffTriple_def, Set.mem_ofPred_eq]

/-- Regular (non-singular) ordered positive Markoff triples, characterized by `5 ≤ c`. -/
def RegularMarkoffTriple : Set (ℤ × ℤ × ℤ) :=
  {t | t ∈ OrderedMarkoffTriple ∧ 5 ≤ t.2.2}

/-- Defining equation for `RegularMarkoffTriple`. -/
theorem regularMarkoffTriple_def :
    RegularMarkoffTriple = {t : ℤ × ℤ × ℤ | t ∈ OrderedMarkoffTriple ∧ 5 ≤ t.2.2} := by
  rw [RegularMarkoffTriple]

/-- Membership characterization for `RegularMarkoffTriple`. -/
@[simp]
theorem mem_regularMarkoffTriple_iff {t : ℤ × ℤ × ℤ} :
    t ∈ RegularMarkoffTriple ↔ t ∈ OrderedMarkoffTriple ∧ 5 ≤ t.2.2 := by
  rw [regularMarkoffTriple_def, Set.mem_ofPred_eq]

/-- Every regular Markoff triple is an ordered Markoff triple. -/
theorem regularMarkoffTriple_subset_ordered : RegularMarkoffTriple ⊆ OrderedMarkoffTriple :=
  fun _ ht ↦ (mem_regularMarkoffTriple_iff.mp ht).1

/-- The singular triple `(1, 1, 1)` belongs to `OrderedMarkoffTriple`. -/
theorem one_one_one_mem_orderedMarkoffTriple : ((1 : ℤ), 1, 1) ∈ OrderedMarkoffTriple := by
  rw [mem_orderedMarkoffTriple_iff]
  norm_num

/-- The singular triple `(1, 1, 2)` belongs to `OrderedMarkoffTriple`. -/
theorem one_one_two_mem_orderedMarkoffTriple : ((1 : ℤ), 1, 2) ∈ OrderedMarkoffTriple := by
  rw [mem_orderedMarkoffTriple_iff]
  norm_num

/-- The root regular triple `(1, 2, 5)` belongs to `RegularMarkoffTriple`. -/
theorem one_two_five_mem_regularMarkoffTriple : ((1 : ℤ), 2, 5) ∈ RegularMarkoffTriple := by
  rw [mem_regularMarkoffTriple_iff, mem_orderedMarkoffTriple_iff]
  norm_num

/-- An ordered Markoff triple is regular iff it is neither `(1, 1, 1)` nor `(1, 1, 2)`. -/
theorem mem_regularMarkoffTriple_iff_ne_singular {t : ℤ × ℤ × ℤ} :
    t ∈ RegularMarkoffTriple ↔
      t ∈ OrderedMarkoffTriple ∧ t ≠ ((1 : ℤ), 1, 1) ∧ t ≠ ((1 : ℤ), 1, 2) := by
  rcases t with ⟨a, b, c⟩
  simp only [mem_regularMarkoffTriple_iff, mem_orderedMarkoffTriple_iff, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hord, h5⟩
    exact ⟨hord, by omega, by omega⟩
  · rintro ⟨⟨ha, hab, hbc, heq⟩, hne1, hne2⟩
    refine ⟨⟨ha, hab, hbc, heq⟩, ?_⟩
    by_contra hlt
    have hc6 : c ≤ 6 := by omega
    rcases Markoff.ordered_markoff_eq_of_le_six ha hab hbc hc6 heq with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hne1 ⟨rfl, rfl, rfl⟩
    · exact hne2 ⟨rfl, rfl, rfl⟩
    · omega

/-- An ordered Markoff triple is regular iff its entries are strictly increasing `a < b < c`. -/
theorem mem_regularMarkoffTriple_iff_strict {t : ℤ × ℤ × ℤ} :
    t ∈ RegularMarkoffTriple ↔
      t ∈ OrderedMarkoffTriple ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  rcases t with ⟨a, b, c⟩
  dsimp only
  constructor
  · intro hreg
    rw [mem_regularMarkoffTriple_iff] at hreg
    rcases hreg with ⟨hord, h5⟩
    dsimp only at h5
    have hord' := mem_orderedMarkoffTriple_iff.mp hord
    rcases hord' with ⟨ha, hab, hbc, heq⟩
    dsimp only at ha hab hbc heq
    have hne1 : ¬ (a = 1 ∧ b = 1 ∧ c = 1) := by omega
    have hbc_lt : b < c := TauCeti.lt_of_markoff heq ha hab hbc hne1
    have hab_lt : a < b := by
      by_contra hge
      have hab_eq : a = b := by omega
      subst hab_eq
      have hpos_d : 0 < 3 * a * a - c :=
        TauCeti.three_mul_mul_sub_pos_of_markoff heq (by omega)
      have hle_d : 3 * a * a - c ≤ a :=
        TauCeti.three_mul_mul_sub_le_of_markoff heq ha le_rfl hbc hne1
      have hprod : c * (3 * a * a - c) = 2 * a * a := by linarith
      rcases eq_or_lt_of_le (show 1 ≤ a by omega) with rfl | ha2
      · nlinarith
      · have : 2 ≤ a := by omega
        nlinarith
    exact ⟨hord, hab_lt, hbc_lt⟩
  · rintro ⟨hord, hab_lt, hbc_lt⟩
    rw [mem_regularMarkoffTriple_iff_ne_singular]
    refine ⟨hord, ?_, ?_⟩ <;> intro h <;> rw [Prod.mk.injEq, Prod.mk.injEq] at h <;> omega

/-! ## Christoffel concatenation and Cohn word matrices -/

private theorem nat_div_eq_of_le_lt {x m n : ℕ} (hn : 0 < n) (hlo : m * n ≤ x)
    (hhi : x < (m + 1) * n) : x / n = m := by
  have h1 : m ≤ x / n := (Nat.le_div_iff_mul_le hn).mpr hlo
  have h2 : x / n < m + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hhi
  omega

/-- Exact Christoffel tree concatenation: when `p₁ * q₂ = p₂ * q₁ + 1`, the lower Christoffel
word of the mediant `(p₁ + p₂, q₁ + q₂)` is the concatenation of the two factor words. -/
theorem lowerChristoffel_add_of_det_one {p₁ q₁ p₂ q₂ : ℕ} (hdet : p₁ * q₂ = p₂ * q₁ + 1) :
    List.lowerChristoffel (p₁ + p₂) (q₁ + q₂) =
      List.lowerChristoffel p₁ q₁ ++ List.lowerChristoffel p₂ q₂ := by
  set n₁ := p₁ + q₁ with hn₁_def
  set n₂ := p₂ + q₂ with hn₂_def
  set n := n₁ + n₂ with hn_def
  set q := q₁ + q₂ with hq_def
  have hp₁_pos : 0 < p₁ := by
    by_contra h0
    have : p₁ = 0 := by omega
    rw [this, zero_mul] at hdet
    omega
  have hq₂_pos : 0 < q₂ := by
    by_contra h0
    have : q₂ = 0 := by omega
    rw [this, mul_zero] at hdet
    omega
  have hn₁_pos : 0 < n₁ := by omega
  have hn₂_pos : 0 < n₂ := by omega
  have hn_pos : 0 < n := by omega
  have hn_eq : (p₁ + p₂) + (q₁ + q₂) = n := by omega
  have hrel1 : n₁ * q = n * q₁ + 1 := by
    calc n₁ * q = (p₁ + q₁) * (q₁ + q₂) := rfl
      _ = p₁ * q₁ + p₁ * q₂ + q₁ * q₁ + q₁ * q₂ := by ring
      _ = p₁ * q₁ + (p₂ * q₁ + 1) + q₁ * q₁ + q₁ * q₂ := by rw [hdet]
      _ = n * q₁ + 1 := by simp only [hn_def, hn₁_def, hn₂_def]; ring
  have hrel2 : n₂ * q + 1 = n * q₂ := by
    calc n₂ * q + 1 = (p₂ + q₂) * (q₁ + q₂) + 1 := rfl
      _ = (p₂ * q₁ + 1) + p₂ * q₂ + q₂ * q₁ + q₂ * q₂ := by ring
      _ = p₁ * q₂ + p₂ * q₂ + q₂ * q₁ + q₂ * q₂ := by rw [← hdet]
      _ = n * q₂ := by simp only [hn_def, hn₁_def, hn₂_def]; ring
  have hfirst : ∀ k ≤ n₁, (k * q) / n = (k * q₁) / n₁ := by
    intro k hk
    set m := (k * q₁) / n₁ with hm_def
    have hlo1 : m * n₁ ≤ k * q₁ := Nat.div_mul_le_self (k * q₁) n₁
    have hhi1 : k * q₁ < (m + 1) * n₁ := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hn₁_pos
    have hid : n₁ * (k * q) = n * (k * q₁) + k := by
      calc n₁ * (k * q) = k * (n₁ * q) := by ring
        _ = k * (n * q₁ + 1) := by rw [hrel1]
        _ = n * (k * q₁) + k := by ring
    have hlo : m * n ≤ k * q := by
      refine Nat.le_of_mul_le_mul_left ?_ hn₁_pos
      have h1 : n₁ * (m * n) = n * (m * n₁) := by ring
      have h2 : n * (m * n₁) ≤ n * (k * q₁) := Nat.mul_le_mul_left n hlo1
      omega
    have hhi : k * q < (m + 1) * n := by
      refine Nat.lt_of_mul_lt_mul_left (a := n₁) ?_
      have h1 : n₁ * ((m + 1) * n) = n * ((m + 1) * n₁) := by ring
      have h2 : n * (k * q₁ + 1) ≤ n * ((m + 1) * n₁) := Nat.mul_le_mul_left n hhi1
      have h3 : n * (k * q₁ + 1) = n * (k * q₁) + n := by ring
      omega
    exact nat_div_eq_of_le_lt hn_pos hlo hhi
  have hsecond : ∀ j ≤ n₂, ((n₁ + j) * q) / n = q₁ + (j * q₂) / n₂ := by
    intro j hj
    set m := (j * q₂) / n₂ with hm_def
    have hlo2 : m * n₂ ≤ j * q₂ := Nat.div_mul_le_self (j * q₂) n₂
    have hhi2 : j * q₂ < (m + 1) * n₂ := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hn₂_pos
    have hid : n₂ * ((n₁ + j) * q) + j = n * (n₂ * q₁ + j * q₂) + n₂ := by
      calc n₂ * ((n₁ + j) * q) + j
          = n₂ * (n₁ * q) + j * (n₂ * q + 1) := by ring
        _ = n₂ * (n * q₁ + 1) + j * (n * q₂) := by rw [hrel1, hrel2]
        _ = n * (n₂ * q₁ + j * q₂) + n₂ := by ring
    have hlo : (q₁ + m) * n ≤ (n₁ + j) * q := by
      refine Nat.le_of_mul_le_mul_left ?_ hn₂_pos
      have h1 : n₂ * ((q₁ + m) * n) = n * (n₂ * q₁ + m * n₂) := by ring
      have h2 : n * (n₂ * q₁ + m * n₂) ≤ n * (n₂ * q₁ + j * q₂) :=
        Nat.mul_le_mul_left n (Nat.add_le_add_left hlo2 _)
      omega
    have hhi : (n₁ + j) * q < (q₁ + m + 1) * n := by
      refine Nat.lt_of_mul_lt_mul_left (a := n₂) ?_
      have h1 : n₂ * ((q₁ + m + 1) * n) = n * (n₂ * q₁ + (m + 1) * n₂) := by ring
      have h2 : n * (n₂ * q₁ + (j * q₂ + 1)) ≤ n * (n₂ * q₁ + (m + 1) * n₂) :=
        Nat.mul_le_mul_left n (Nat.add_le_add_left hhi2 _)
      have h3 : n * (n₂ * q₁ + (j * q₂ + 1)) = n * (n₂ * q₁ + j * q₂) + n := by ring
      omega
    exact nat_div_eq_of_le_lt hn_pos hlo hhi
  refine List.ext_getElem (by simp [List.length_lowerChristoffel]; omega)
    fun i hi₁ hi₂ ↦ ?_
  have hi : i < (p₁ + p₂) + (q₁ + q₂) := by simpa [List.length_lowerChristoffel] using hi₁
  rw [List.getElem_lowerChristoffel (p₁ + p₂) (q₁ + q₂) hi]
  by_cases hlt : i < n₁
  · have hlt' : i < (List.lowerChristoffel p₁ q₁).length := by
      simpa [List.length_lowerChristoffel] using hlt
    rw [List.getElem_append_left hlt', List.getElem_lowerChristoffel p₁ q₁ hlt]
    rw [hn_eq, hfirst (i + 1) (by omega), hfirst i (by omega)]
  · have hle : n₁ ≤ i := by omega
    have hle' : (List.lowerChristoffel p₁ q₁).length ≤ i := by
      simpa [List.length_lowerChristoffel] using hle
    set j := i - n₁ with hj_def
    have hj_lt : j < n₂ := by omega
    have hi_eq : i = n₁ + j := by omega
    rw [List.getElem_append_right hle']
    have hidx : i - (List.lowerChristoffel p₁ q₁).length = j := by
      simp [List.length_lowerChristoffel, hj_def, hn₁_def]
    simp only [hidx]
    rw [List.getElem_lowerChristoffel p₂ q₂ hj_lt, hn_eq, hi_eq,
      show n₁ + j + 1 = n₁ + (j + 1) by omega,
      hsecond (j + 1) (by omega), hsecond j (by omega)]
    simp only [gt_iff_lt, Nat.add_lt_add_iff_left, hn₂_def]

/-- Elementary `SL(2, ℤ)` generator assigned to a boolean letter (`false ↦ genA`,
`true ↦ genB⁻¹`). -/
def cohnMatOfBool (b : Bool) : SL(2, ℤ) :=
  if b then genB⁻¹ else genA

/-- Defining equation for `cohnMatOfBool`. -/
theorem cohnMatOfBool_def (b : Bool) : cohnMatOfBool b = if b then genB⁻¹ else genA := by
  rw [cohnMatOfBool]

/-- Evaluation of `cohnMatOfBool` on `false`. -/
@[simp]
theorem cohnMatOfBool_false : cohnMatOfBool false = genA := by
  rw [cohnMatOfBool_def]
  rfl

/-- Evaluation of `cohnMatOfBool` on `true`. -/
@[simp]
theorem cohnMatOfBool_true : cohnMatOfBool true = genB⁻¹ := by
  rw [cohnMatOfBool_def]
  rfl

/-- Matrix product in `SL(2, ℤ)` associated to a binary word via `cohnMatOfBool`. -/
def cohnWordMat (w : List Bool) : SL(2, ℤ) :=
  (w.map cohnMatOfBool).prod

/-- Defining equation for `cohnWordMat`. -/
theorem cohnWordMat_def (w : List Bool) : cohnWordMat w = (w.map cohnMatOfBool).prod := by
  rw [cohnWordMat]

/-- Evaluation of `cohnWordMat` on the empty word. -/
@[simp]
theorem cohnWordMat_nil : cohnWordMat [] = 1 := by
  rw [cohnWordMat_def, List.map_nil, List.prod_nil]

/-- Evaluation of `cohnWordMat` on a cons word. -/
@[simp]
theorem cohnWordMat_cons (b : Bool) (w : List Bool) :
    cohnWordMat (b :: w) = cohnMatOfBool b * cohnWordMat w := by
  rw [cohnWordMat_def, cohnWordMat_def, List.map_cons, List.prod_cons]

/-- Multiplicativity of `cohnWordMat` under word concatenation. -/
@[simp]
theorem cohnWordMat_append (w₁ w₂ : List Bool) :
    cohnWordMat (w₁ ++ w₂) = cohnWordMat w₁ * cohnWordMat w₂ := by
  rw [cohnWordMat_def, cohnWordMat_def, cohnWordMat_def, List.map_append, List.prod_append]

private theorem cohnWordMat_replicate_true (n : ℕ) :
    cohnWordMat (List.replicate n true) = genB⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, cohnWordMat_cons, cohnMatOfBool_true, ih, pow_succ']

/-- Conjugating `cohnWordMat (balancedWordOfList ns)` by `matR⁻¹` yields `wordMatrixLR ns`. -/
theorem conj_cohnWordMat_balancedWordOfList (ns : List ℕ) :
    matR⁻¹ * cohnWordMat (balancedWordOfList ns) * matR = wordMatrixLR ns := by
  induction ns with
  | nil =>
    rw [balancedWordOfList_nil, cohnWordMat_nil, wordMatrixLR_nil]
    group
  | cons n ns ih =>
    rw [balancedWordOfList_cons, List.cons_append, cohnWordMat_cons, cohnWordMat_append,
      cohnMatOfBool_false, cohnWordMat_replicate_true, wordMatrixLR_cons]
    calc matR⁻¹ * (genA * (genB⁻¹ ^ n * cohnWordMat (balancedWordOfList ns))) * matR
        = (matR⁻¹ * (genA * genB⁻¹ ^ n) * matR) *
            (matR⁻¹ * cohnWordMat (balancedWordOfList ns) * matR) := by group
      _ = blockLR n * wordMatrixLR ns := by
            rw [matR_mul_genA_mul_genB_inv_pow_mul_matR_inv, ih]

/-- The trace of `cohnWordMat (balancedWordOfList ns)` equals `wordTraceLR ns`. -/
theorem trace_cohnWordMat_balancedWordOfList (ns : List ℕ) :
    ((cohnWordMat (balancedWordOfList ns) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      wordTraceLR ns := by
  rw [wordTraceLR_def, ← conj_cohnWordMat_balancedWordOfList]
  simp only [SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- For every `(p, q) ∈ FareyOpen`, the trace of `cohnWordMat (List.lowerChristoffel p q)` equals
the necklace trace of the corresponding necklace in `NecklaceNPrime`. -/
theorem trace_cohnWordMat_lowerChristoffel_eq_necklaceTrace (pq : FareyOpen) :
    ((cohnWordMat (List.lowerChristoffel pq.1.1 pq.1.2) : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ).trace =
      necklaceTrace (necklaceNPrimeEquivFareyOpen.symm pq : Cycle ℤ) := by
  rcases pq with ⟨⟨p, q⟩, hpq⟩
  have hpq' := mem_fareyOpen_iff.mp hpq
  set x := p - q % p with hx_def
  set y := q % p with hy_def
  set m := q / p with hm_def
  have hmod_lt : y < p := Nat.mod_lt q hpq'.1
  have hxy : x + y = p := by omega
  have hq_eq : m * x + (m + 1) * y = q := by
    calc m * x + (m + 1) * y = (x + y) * m + y := by ring
      _ = p * (q / p) + q % p := by rw [hxy, hm_def, hy_def]
      _ = q := Nat.div_add_mod q p
  set ns := (christoffelList x y (m : ℤ)).map Int.toNat with hns_def
  have hmap : ns.map Int.ofNat = christoffelList x y (m : ℤ) := by
    rw [hns_def, List.map_map]
    refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id _)
    rcases mem_christoffelList_iff.mp ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Int.toNat_of_nonneg (Nat.cast_nonneg m)
    · exact Int.toNat_of_nonneg (Int.add_nonneg (Nat.cast_nonneg m) zero_le_one)
  have hbal : balancedWordOfList ns = List.lowerChristoffel p q := by
    rw [hns_def, balancedWordOfList_christoffel (by omega), hxy, hq_eq]
  rw [← hbal, trace_cohnWordMat_balancedWordOfList, ← necklaceTrace_ofList_nat, hmap,
    ← christoffelNecklace_def, necklaceNPrimeEquivFareyOpen_symm_apply]

/-! ## Stern–Brocot Farey tree and Cohn matrix tree -/

private def fareyStep (s : (ℕ × ℕ) × (ℕ × ℕ)) (b : Bool) : (ℕ × ℕ) × (ℕ × ℕ) :=
  match b with
  | false => (s.1, (s.1.1 + s.2.1, s.1.2 + s.2.2))
  | true  => ((s.1.1 + s.2.1, s.1.2 + s.2.2), s.2)

/-- Stern–Brocot Farey pair state along a binary path (with the most recent step at the head),
starting from `((1, 1), (0, 1))`. -/
def fareyState : List Bool → (ℕ × ℕ) × (ℕ × ℕ)
  | [] => ((1, 1), (0, 1))
  | b :: p => fareyStep (fareyState p) b

/-- Base case of `fareyState`. -/
@[simp]
theorem fareyState_nil : fareyState [] = ((1, 1), (0, 1)) := by
  rfl

/-- Left-step recursion of `fareyState`. -/
@[simp]
theorem fareyState_cons_false (p : List Bool) :
    fareyState (false :: p) =
      ((fareyState p).1,
        ((fareyState p).1.1 + (fareyState p).2.1, (fareyState p).1.2 + (fareyState p).2.2)) := by
  rfl

/-- Right-step recursion of `fareyState`. -/
@[simp]
theorem fareyState_cons_true (p : List Bool) :
    fareyState (true :: p) =
      (((fareyState p).1.1 + (fareyState p).2.1, (fareyState p).1.2 + (fareyState p).2.2),
        (fareyState p).2) := by
  rfl

/-- The mediant `(pL + pR, qL + qR)` of `fareyState p`. -/
def sbMediant (p : List Bool) : ℕ × ℕ :=
  ((fareyState p).1.1 + (fareyState p).2.1, (fareyState p).1.2 + (fareyState p).2.2)

/-- Defining equation for `sbMediant`. -/
theorem sbMediant_def (p : List Bool) :
    sbMediant p =
      ((fareyState p).1.1 + (fareyState p).2.1, (fareyState p).1.2 + (fareyState p).2.2) := by
  rw [sbMediant]

/-- Unimodular determinant invariant `pL * qR = pR * qL + 1` along the Stern–Brocot tree. -/
theorem fareyState_det (p : List Bool) :
    (fareyState p).1.1 * (fareyState p).2.2 = (fareyState p).2.1 * (fareyState p).1.2 + 1 := by
  induction p with
  | nil => decide
  | cons b p ih =>
    cases b
    · simp only [fareyState_cons_false]
      nlinarith
    · simp only [fareyState_cons_true]
      nlinarith

private def sbPair : List Bool → ℕ × ℕ
  | [] => (1, 1)
  | false :: q => let ab := sbPair q; (ab.1 + ab.2, ab.2)
  | true :: q => let ab := sbPair q; (ab.1, ab.1 + ab.2)

private theorem sbPair_pos_coprime (q : List Bool) :
    0 < (sbPair q).1 ∧ 0 < (sbPair q).2 ∧ Nat.Coprime (sbPair q).1 (sbPair q).2 := by
  induction q with
  | nil => exact ⟨Nat.one_pos, Nat.one_pos, Nat.coprime_one_left 1⟩
  | cons b q ih =>
    rcases ih with ⟨ha, hb, hcop⟩
    cases b
    · dsimp only [sbPair]
      refine ⟨by omega, hb, Nat.coprime_add_self_left.mpr hcop⟩
    · dsimp only [sbPair]
      refine ⟨ha, by omega, Nat.coprime_self_add_right.mpr hcop⟩

private theorem sbPair_injective : Function.Injective sbPair := by
  intro q₁
  induction q₁ with
  | nil =>
    intro q₂ h
    cases q₂ with
    | nil => rfl
    | cons b₂ q₂ =>
      have ⟨ha, hb, _⟩ := sbPair_pos_coprime q₂
      cases b₂ <;> simp only [sbPair, Prod.mk.injEq] at h <;> omega
  | cons b₁ q₁ ih =>
    intro q₂ h
    have ⟨ha₁, hb₁, _⟩ := sbPair_pos_coprime q₁
    cases q₂ with
    | nil =>
      cases b₁ <;> simp only [sbPair, Prod.mk.injEq] at h <;> omega
    | cons b₂ q₂ =>
      have ⟨ha₂, hb₂, _⟩ := sbPair_pos_coprime q₂
      cases b₁ <;> cases b₂
      · simp only [sbPair, Prod.mk.injEq] at h
        have hq : sbPair q₁ = sbPair q₂ := Prod.ext (by omega) h.2
        rw [ih hq]
      · simp only [sbPair, Prod.mk.injEq] at h
        omega
      · simp only [sbPair, Prod.mk.injEq] at h
        omega
      · simp only [sbPair, Prod.mk.injEq] at h
        have hq : sbPair q₁ = sbPair q₂ := Prod.ext h.1 (by omega)
        rw [ih hq]

private theorem sbPair_surjective {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ∃ q : List Bool, sbPair q = (a, b) := by
  suffices h : ∀ n a b : ℕ, a + b = n → 0 < a → 0 < b → Nat.Coprime a b →
      ∃ q : List Bool, sbPair q = (a, b) from h (a + b) a b rfl ha hb hcop
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hsum ha hb hcop
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hcop' : Nat.Coprime a (b - a) := by
        have hEq : a + (b - a) = b := by omega
        rw [← hEq] at hcop
        exact Nat.coprime_self_add_right.mp hcop
      obtain ⟨q, hq⟩ := ih (a + (b - a)) (by omega) a (b - a) rfl ha (by omega) hcop'
      refine ⟨true :: q, ?_⟩
      simp only [sbPair, hq]
      exact Prod.ext rfl (by omega)
    · have ha1 : a = 1 := by simpa using hcop
      exact ⟨[], by simp [sbPair, ha1]⟩
    · have hcop' : Nat.Coprime (a - b) b := by
        have hEq : (a - b) + b = a := by omega
        rw [← hEq] at hcop
        exact Nat.coprime_add_self_left.mp hcop
      obtain ⟨q, hq⟩ := ih ((a - b) + b) (by omega) (a - b) b rfl (by omega) hb hcop'
      refine ⟨false :: q, ?_⟩
      simp only [sbPair, hq]
      exact Prod.ext (by omega) rfl

private theorem fareyState_eq_foldl (p : List Bool) :
    fareyState p = p.reverse.foldl fareyStep ((1, 1), (0, 1)) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    rfl

private theorem mediant_foldl_fareyStep (q : List Bool) (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let t := q.foldl fareyStep s
    (t.1.1 + t.2.1, t.1.2 + t.2.2) =
      ((sbPair q).1 * s.1.1 + (sbPair q).2 * s.2.1,
        (sbPair q).1 * s.1.2 + (sbPair q).2 * s.2.2) := by
  induction q generalizing s with
  | nil =>
    simp [sbPair]
  | cons b q ih =>
    cases b
    · dsimp only [List.foldl_cons]
      rw [ih (fareyStep s false)]
      simp only [fareyStep, sbPair]
      exact Prod.ext (by ring) (by ring)
    · dsimp only [List.foldl_cons]
      rw [ih (fareyStep s true)]
      simp only [fareyStep, sbPair]
      exact Prod.ext (by ring) (by ring)

private theorem sbMediant_eq_sbPair_reverse (p : List Bool) :
    sbMediant p = ((sbPair p.reverse).1, (sbPair p.reverse).1 + (sbPair p.reverse).2) := by
  rw [sbMediant_def, fareyState_eq_foldl]
  have h := mediant_foldl_fareyStep p.reverse ((1, 1), (0, 1))
  simpa using h

/-- Every Stern–Brocot mediant lies in `FareyOpen`. -/
theorem sbMediant_mem_fareyOpen (p : List Bool) : sbMediant p ∈ FareyOpen := by
  rw [sbMediant_eq_sbPair_reverse, mem_fareyOpen_iff]
  obtain ⟨ha, hb, hcop⟩ := sbPair_pos_coprime p.reverse
  exact ⟨ha, by omega, Nat.coprime_self_add_right.mpr hcop⟩

private theorem sbMediant_bijective :
    Function.Bijective
      (fun p : List Bool ↦ (⟨sbMediant p, sbMediant_mem_fareyOpen p⟩ : FareyOpen)) := by
  constructor
  · intro p₁ p₂ h
    have hval : sbMediant p₁ = sbMediant p₂ := congrArg Subtype.val h
    rw [sbMediant_eq_sbPair_reverse, sbMediant_eq_sbPair_reverse, Prod.mk.injEq] at hval
    have hpair : sbPair p₁.reverse = sbPair p₂.reverse := Prod.ext hval.1 (by omega)
    exact List.reverse_injective (sbPair_injective hpair)
  · rintro ⟨⟨p, q⟩, hpq⟩
    have hpq' := mem_fareyOpen_iff.mp hpq
    have hcop' : Nat.Coprime p (q - p) := by
      have hEq : p + (q - p) = q := by omega
      rw [← hEq] at hpq'
      exact Nat.coprime_self_add_right.mp hpq'.2.2
    obtain ⟨r, hr⟩ := sbPair_surjective hpq'.1 (by omega) hcop'
    refine ⟨r.reverse, Subtype.ext ?_⟩
    dsimp only
    rw [sbMediant_eq_sbPair_reverse, List.reverse_reverse, hr]
    exact Prod.ext rfl (by omega)

/-- Bijection between binary Stern–Brocot paths and reduced rationals `FareyOpen` in `(0, 1)`. -/
noncomputable def sbPathEquivFareyOpen : List Bool ≃ FareyOpen :=
  Equiv.ofBijective _ sbMediant_bijective

/-- Evaluation of `sbPathEquivFareyOpen`. -/
@[simp]
theorem sbPathEquivFareyOpen_apply (p : List Bool) :
    (sbPathEquivFareyOpen p : ℕ × ℕ) = sbMediant p := by
  rw [sbPathEquivFareyOpen]
  rfl

/-- Cohn `SL(2, ℤ)` matrix pair along a binary Stern–Brocot path, starting from
`(genA * genB⁻¹, genB⁻¹)`. -/
def cohnState : List Bool → SL(2, ℤ) × SL(2, ℤ)
  | [] => (genA * genB⁻¹, genB⁻¹)
  | false :: p => let uv := cohnState p; (uv.1, uv.1 * uv.2)
  | true :: p => let uv := cohnState p; (uv.1 * uv.2, uv.2)

/-- Base case of `cohnState`. -/
@[simp]
theorem cohnState_nil : cohnState [] = (genA * genB⁻¹, genB⁻¹) := by
  rfl

/-- Left-step recursion of `cohnState`. -/
@[simp]
theorem cohnState_cons_false (p : List Bool) :
    cohnState (false :: p) = ((cohnState p).1, (cohnState p).1 * (cohnState p).2) := by
  rfl

/-- Right-step recursion of `cohnState`. -/
@[simp]
theorem cohnState_cons_true (p : List Bool) :
    cohnState (true :: p) = ((cohnState p).1 * (cohnState p).2, (cohnState p).2) := by
  rfl

/-- At every node of the Stern–Brocot tree, the Cohn matrix pair equals the `cohnWordMat`
evaluation of the two lower Christoffel words at `fareyState p`. -/
theorem cohnState_eq_cohnWordMat_lowerChristoffel (p : List Bool) :
    (cohnState p).1 =
      cohnWordMat (List.lowerChristoffel (fareyState p).1.1 (fareyState p).1.2) ∧
    (cohnState p).2 =
      cohnWordMat (List.lowerChristoffel (fareyState p).2.1 (fareyState p).2.2) := by
  induction p with
  | nil =>
    have h11 : List.lowerChristoffel 1 1 = [false, true] := by
      rw [List.lowerChristoffel_def]
      decide
    have h01 : List.lowerChristoffel 0 1 = [true] := by
      rw [List.lowerChristoffel_def]
      decide
    simp [h11, h01]
  | cons b p ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hcat := lowerChristoffel_add_of_det_one (fareyState_det p)
    cases b
    · refine ⟨ih1, ?_⟩
      simp only [cohnState_cons_false, fareyState_cons_false]
      rw [hcat, cohnWordMat_append, ih1, ih2]
    · refine ⟨?_, ih2⟩
      simp only [cohnState_cons_true, fareyState_cons_true]
      rw [hcat, cohnWordMat_append, ih1, ih2]

/-- The trace of the product matrix at node `p` of the Cohn tree equals the necklace trace of the
corresponding necklace in `NecklaceNPrime`. -/
theorem trace_cohnState_mul_eq_necklaceTrace (p : List Bool) :
    (((cohnState p).1 * (cohnState p).2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      necklaceTrace (necklaceNPrimeEquivFareyOpen.symm (sbPathEquivFareyOpen p) : Cycle ℤ) := by
  obtain ⟨h1, h2⟩ := cohnState_eq_cohnWordMat_lowerChristoffel p
  have hcat := lowerChristoffel_add_of_det_one (fareyState_det p)
  have hprod : (cohnState p).1 * (cohnState p).2 =
      cohnWordMat (List.lowerChristoffel (sbMediant p).1 (sbMediant p).2) := by
    rw [sbMediant_def, hcat, cohnWordMat_append, h1, h2]
  rw [hprod]
  exact trace_cohnWordMat_lowerChristoffel_eq_necklaceTrace (sbPathEquivFareyOpen p)

/-! ## Markoff invariants along the Cohn tree and tree bijection -/

private def sl2Trace (A : SL(2, ℤ)) : ℤ :=
  (A : Matrix (Fin 2) (Fin 2) ℤ).trace

private theorem sl2Trace_mul_left_add (U V : SL(2, ℤ)) :
    sl2Trace (U * (U * V)) + sl2Trace V = sl2Trace U * sl2Trace (U * V) := by
  have h := sl2_trace_mul_add_mul_inv (U * V) U
  have hcomm : sl2Trace ((U * V) * U) = sl2Trace (U * (U * V)) := by
    simp only [sl2Trace, SpecialLinearGroup.coe_mul]
    exact Matrix.trace_mul_comm _ _
  have hconj : sl2Trace ((U * V) * U⁻¹) = sl2Trace V := by
    simp only [sl2Trace, SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mul]
  change sl2Trace ((U * V) * U) + sl2Trace ((U * V) * U⁻¹) = sl2Trace (U * V) * sl2Trace U at h
  rw [hcomm, hconj, mul_comm] at h
  exact h

private theorem sl2Trace_mul_right_add (U V : SL(2, ℤ)) :
    sl2Trace ((U * V) * V) + sl2Trace U = sl2Trace (U * V) * sl2Trace V := by
  have h := sl2_trace_mul_add_mul_inv (U * V) V
  rw [mul_inv_cancel_right] at h
  exact h

private theorem cohnState_base_traces :
    sl2Trace (genA * genB⁻¹) = 6 ∧
    sl2Trace (genB⁻¹) = 3 ∧
    sl2Trace ((genA * genB⁻¹) * genB⁻¹) = 15 ∧
    sl2Trace ((genA * genB⁻¹) * genB⁻¹ * (genA * genB⁻¹)⁻¹ * (genB⁻¹)⁻¹) = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sl2Trace, coe_genA_mul_genB_inv, Matrix.trace_fin_two]; decide
  · rw [sl2Trace, coe_genB_inv, Matrix.trace_fin_two]; decide
  · rw [sl2Trace, SpecialLinearGroup.coe_mul, coe_genA_mul_genB_inv, coe_genB_inv,
      Matrix.trace_fin_two]
    decide
  · have hgrp :
        (genA * genB⁻¹) * genB⁻¹ * (genA * genB⁻¹)⁻¹ * (genB⁻¹)⁻¹ =
          genA * genB⁻¹ * genA⁻¹ * genB := by group
    rw [sl2Trace, hgrp]
    exact trace_comm_genA_genB_inv

private theorem sl2Trace_mul_left_child {U V : SL(2, ℤ)} {u v w : ℤ}
    (h3u : 3 * u = sl2Trace U) (h3v : 3 * v = sl2Trace V) (h3w : 3 * w = sl2Trace (U * V)) :
    sl2Trace (U * (U * V)) = 3 * (3 * u * w - v) ∧
      sl2Trace (U * (U * V)) / 3 = 3 * u * w - v := by
  have htr : sl2Trace (U * (U * V)) = 3 * (3 * u * w - v) := by
    have hadd := sl2Trace_mul_left_add U V
    rw [← h3u, ← h3v, ← h3w] at hadd
    linarith
  exact ⟨htr, by rw [htr]; exact Int.mul_ediv_cancel_left _ (by decide)⟩

private theorem sl2Trace_mul_right_child {U V : SL(2, ℤ)} {u v w : ℤ}
    (h3u : 3 * u = sl2Trace U) (h3v : 3 * v = sl2Trace V) (h3w : 3 * w = sl2Trace (U * V)) :
    sl2Trace ((U * V) * V) = 3 * (3 * v * w - u) ∧
      sl2Trace ((U * V) * V) / 3 = 3 * v * w - u := by
  have htr : sl2Trace ((U * V) * V) = 3 * (3 * v * w - u) := by
    have hadd := sl2Trace_mul_right_add U V
    rw [← h3u, ← h3v, ← h3w] at hadd
    linarith
  exact ⟨htr, by rw [htr]; exact Int.mul_ediv_cancel_left _ (by decide)⟩

private theorem cohnState_invariant (p : List Bool) :
    let U := (cohnState p).1
    let V := (cohnState p).2
    let u := sl2Trace U / 3
    let v := sl2Trace V / 3
    let w := sl2Trace (U * V) / 3
    sl2Trace (U * V * U⁻¹ * V⁻¹) = -2 ∧
    3 * u = sl2Trace U ∧ 3 * v = sl2Trace V ∧ 3 * w = sl2Trace (U * V) ∧
    0 < u ∧ 0 < v ∧ u ≠ v ∧ u < w ∧ v < w ∧ 5 ≤ w ∧
    u ^ 2 + v ^ 2 + w ^ 2 = 3 * u * v * w := by
  induction p with
  | nil =>
    obtain ⟨hU, hV, hW, hC⟩ := cohnState_base_traces
    simp only [cohnState_nil, hU, hV, hW, hC]
    norm_num
  | cons b p ih =>
    rcases ih with ⟨hC, h3u, h3v, h3w, hu, hv, huv, huw, hvw, hw5, hmq⟩
    cases b
    · simp only [cohnState_cons_false]
      set U := (cohnState p).1
      set V := (cohnState p).2
      set u := sl2Trace U / 3
      set v := sl2Trace V / 3
      set w := sl2Trace (U * V) / 3
      have hC' : sl2Trace (U * (U * V) * U⁻¹ * (U * V)⁻¹) = -2 := by
        rw [sl2Trace, sl2_trace_comm_mul_right]
        exact hC
      obtain ⟨htr, hw'⟩ := sl2Trace_mul_left_child h3u h3v h3w
      refine ⟨hC', h3u, h3w, ?_, hu, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hw', htr]
      · rw [hw']; nlinarith
      · rw [hw']; nlinarith
      · rw [hw']; nlinarith
      · rw [hw']; linear_combination hmq
    · simp only [cohnState_cons_true]
      set U := (cohnState p).1
      set V := (cohnState p).2
      set u := sl2Trace U / 3
      set v := sl2Trace V / 3
      set w := sl2Trace (U * V) / 3
      have hC' : sl2Trace ((U * V) * V * (U * V)⁻¹ * V⁻¹) = -2 := by
        rw [sl2Trace, sl2_trace_comm_mul_left]
        exact hC
      obtain ⟨htr, hw'⟩ := sl2Trace_mul_right_child h3u h3v h3w
      refine ⟨hC', h3w, h3v, ?_, by omega, hv, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hw', htr]
      · rw [hw']; nlinarith
      · rw [hw']; nlinarith
      · rw [hw']; nlinarith
      · rw [hw']; linear_combination hmq

/-- The ordered Markoff triple associated to node `p` of the Cohn tree. -/
def sbMarkoffTriple (p : List Bool) : ℤ × ℤ × ℤ :=
  let u := ((cohnState p).1 : Matrix (Fin 2) (Fin 2) ℤ).trace / 3
  let v := ((cohnState p).2 : Matrix (Fin 2) (Fin 2) ℤ).trace / 3
  let w := (((cohnState p).1 * (cohnState p).2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace / 3
  (min u v, max u v, w)

/-- Defining equation for `sbMarkoffTriple`. -/
theorem sbMarkoffTriple_def (p : List Bool) :
    sbMarkoffTriple p =
      (min (((cohnState p).1 : Matrix (Fin 2) (Fin 2) ℤ).trace / 3)
           (((cohnState p).2 : Matrix (Fin 2) (Fin 2) ℤ).trace / 3),
       max (((cohnState p).1 : Matrix (Fin 2) (Fin 2) ℤ).trace / 3)
           (((cohnState p).2 : Matrix (Fin 2) (Fin 2) ℤ).trace / 3),
       (((cohnState p).1 * (cohnState p).2 : SL(2, ℤ)) :
         Matrix (Fin 2) (Fin 2) ℤ).trace / 3) := by
  rw [sbMarkoffTriple]

/-- Every node of the Cohn tree produces a `RegularMarkoffTriple`. -/
theorem sbMarkoffTriple_mem_regularMarkoffTriple (p : List Bool) :
    sbMarkoffTriple p ∈ RegularMarkoffTriple := by
  obtain ⟨_, _, _, _, hu, hv, _, huw, hvw, hw5, hmq⟩ := cohnState_invariant p
  rw [sbMarkoffTriple_def, mem_regularMarkoffTriple_iff, mem_orderedMarkoffTriple_iff]
  set u := sl2Trace (cohnState p).1 / 3
  set v := sl2Trace (cohnState p).2 / 3
  set w := sl2Trace ((cohnState p).1 * (cohnState p).2) / 3
  change (0 < min u v ∧ min u v ≤ max u v ∧ max u v ≤ w ∧
    (min u v) ^ 2 + (max u v) ^ 2 + w ^ 2 = 3 * min u v * max u v * w) ∧ 5 ≤ w
  refine ⟨⟨lt_min hu hv, min_le_max, max_le (le_of_lt huw) (le_of_lt hvw), ?_⟩, hw5⟩
  rcases le_total u v with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    exact hmq
  · rw [min_eq_right hle, max_eq_left hle]
    linear_combination hmq

private theorem sbMarkoffTriple_nil : sbMarkoffTriple [] = (1, 2, 5) := by
  obtain ⟨hU, hV, hW, _⟩ := cohnState_base_traces
  rw [sbMarkoffTriple_def]
  change (min (sl2Trace (genA * genB⁻¹) / 3) (sl2Trace genB⁻¹ / 3),
    max (sl2Trace (genA * genB⁻¹) / 3) (sl2Trace genB⁻¹ / 3),
    sl2Trace ((genA * genB⁻¹) * genB⁻¹) / 3) = (1, 2, 5)
  rw [hU, hV, hW]
  decide

private theorem sbMarkoffTriple_cons_false (p : List Bool) :
    let u := sl2Trace (cohnState p).1 / 3
    let v := sl2Trace (cohnState p).2 / 3
    let w := sl2Trace ((cohnState p).1 * (cohnState p).2) / 3
    sbMarkoffTriple (false :: p) = (u, w, 3 * u * w - v) := by
  obtain ⟨_, h3u, h3v, h3w, _, _, _, huw, _, _, _⟩ := cohnState_invariant p
  have hw' := (sl2Trace_mul_left_child h3u h3v h3w).2
  rw [sbMarkoffTriple_def]
  change (min (sl2Trace (cohnState p).1 / 3) (sl2Trace ((cohnState p).1 * (cohnState p).2) / 3),
    max (sl2Trace (cohnState p).1 / 3) (sl2Trace ((cohnState p).1 * (cohnState p).2) / 3),
    sl2Trace ((cohnState p).1 * ((cohnState p).1 * (cohnState p).2)) / 3) = _
  rw [min_eq_left (le_of_lt huw), max_eq_right (le_of_lt huw), hw']

private theorem sbMarkoffTriple_cons_true (p : List Bool) :
    let u := sl2Trace (cohnState p).1 / 3
    let v := sl2Trace (cohnState p).2 / 3
    let w := sl2Trace ((cohnState p).1 * (cohnState p).2) / 3
    sbMarkoffTriple (true :: p) = (v, w, 3 * v * w - u) := by
  obtain ⟨_, h3u, h3v, h3w, _, _, _, _, hvw, _, _⟩ := cohnState_invariant p
  have hw' := (sl2Trace_mul_right_child h3u h3v h3w).2
  rw [sbMarkoffTriple_def]
  change (min (sl2Trace ((cohnState p).1 * (cohnState p).2) / 3) (sl2Trace (cohnState p).2 / 3),
    max (sl2Trace ((cohnState p).1 * (cohnState p).2) / 3) (sl2Trace (cohnState p).2 / 3),
    sl2Trace (((cohnState p).1 * (cohnState p).2) * (cohnState p).2) / 3) = _
  rw [min_eq_right (le_of_lt hvw), max_eq_left (le_of_lt hvw), hw']

private def vietaParent (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (min t.1 (3 * t.1 * t.2.1 - t.2.2), max t.1 (3 * t.1 * t.2.1 - t.2.2), t.2.1)

private theorem vietaParent_sbMarkoffTriple_cons (b : Bool) (p : List Bool) :
    vietaParent (sbMarkoffTriple (b :: p)) = sbMarkoffTriple p := by
  cases b
  · rw [sbMarkoffTriple_cons_false, vietaParent, sbMarkoffTriple_def]
    dsimp only
    set u := sl2Trace (cohnState p).1 / 3
    set v := sl2Trace (cohnState p).2 / 3
    set w := sl2Trace ((cohnState p).1 * (cohnState p).2) / 3
    have h : 3 * u * w - (3 * u * w - v) = v := by ring
    rw [h]
    rfl
  · rw [sbMarkoffTriple_cons_true, vietaParent, sbMarkoffTriple_def]
    dsimp only
    set u := sl2Trace (cohnState p).1 / 3
    set v := sl2Trace (cohnState p).2 / 3
    set w := sl2Trace ((cohnState p).1 * (cohnState p).2) / 3
    have h : 3 * v * w - (3 * v * w - u) = u := by ring
    rw [h, min_comm, max_comm]
    rfl

private theorem five_lt_sbMarkoffTriple_cons_max (b : Bool) (p : List Bool) :
    5 < (sbMarkoffTriple (b :: p)).2.2 := by
  obtain ⟨_, _, _, _, hu, hv, _, huw, hvw, hw5, _⟩ := cohnState_invariant p
  cases b
  · rw [sbMarkoffTriple_cons_false]
    dsimp only
    nlinarith
  · rw [sbMarkoffTriple_cons_true]
    dsimp only
    nlinarith

private theorem sbMarkoffTriple_injective : Function.Injective sbMarkoffTriple := by
  intro p₁
  induction p₁ with
  | nil =>
    intro p₂ h
    cases p₂ with
    | nil => rfl
    | cons b₂ p₂ =>
      have hgt := five_lt_sbMarkoffTriple_cons_max b₂ p₂
      rw [← h, sbMarkoffTriple_nil] at hgt
      dsimp only at hgt
      omega
  | cons b₁ p₁ ih =>
    intro p₂ h
    cases p₂ with
    | nil =>
      have hgt := five_lt_sbMarkoffTriple_cons_max b₁ p₁
      rw [h, sbMarkoffTriple_nil] at hgt
      dsimp only at hgt
      omega
    | cons b₂ p₂ =>
      have hpar := congrArg vietaParent h
      rw [vietaParent_sbMarkoffTriple_cons, vietaParent_sbMarkoffTriple_cons] at hpar
      have hp : p₁ = p₂ := ih hpar
      subst hp
      obtain ⟨_, _, _, _, _, _, huv, _, _, _, _⟩ := cohnState_invariant p₁
      cases b₁ <;> cases b₂
      · rfl
      · rw [sbMarkoffTriple_cons_false, sbMarkoffTriple_cons_true, Prod.mk.injEq] at h
        exact absurd h.1 huv
      · rw [sbMarkoffTriple_cons_true, sbMarkoffTriple_cons_false, Prod.mk.injEq] at h
        exact absurd h.1.symm huv
      · rfl

private theorem sbMarkoffTriple_surjective {t : ℤ × ℤ × ℤ} (ht : t ∈ RegularMarkoffTriple) :
    ∃ p : List Bool, sbMarkoffTriple p = t := by
  suffices h : ∀ n : ℕ, ∀ t : ℤ × ℤ × ℤ, t ∈ RegularMarkoffTriple → t.2.2.toNat = n →
      ∃ p : List Bool, sbMarkoffTriple p = t from h t.2.2.toNat t ht rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨a, b, c⟩ hreg hcn
    dsimp only at hcn
    have hstrict := mem_regularMarkoffTriple_iff_strict.mp hreg
    rcases hstrict with ⟨hord, hab, hbc⟩
    dsimp only at hab hbc
    have h5 : 5 ≤ c := (mem_regularMarkoffTriple_iff.mp hreg).2
    rcases mem_orderedMarkoffTriple_iff.mp hord with ⟨ha, hab_le, hbc_le, heq⟩
    dsimp only at ha hab_le hbc_le heq
    by_cases hc5 : c = 5
    · rcases Markoff.ordered_markoff_eq_of_le_six ha hab_le hbc_le (by omega) heq with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · omega
      · omega
      · exact ⟨[], sbMarkoffTriple_nil⟩
    · set d := 3 * a * b - c with hd_def
      have hd_pos : 0 < d := TauCeti.three_mul_mul_sub_pos_of_markoff heq (by omega)
      have hd_le : d ≤ b :=
        TauCeti.three_mul_mul_sub_le_of_markoff heq ha hab_le hbc_le (by omega)
      have hd_ne_b : d ≠ b := by
        intro hdb
        have h112 := (TauCeti.three_mul_mul_sub_eq_iff_of_markoff heq ha hab_le).mp hdb
        omega
      have hd_lt_b : d < b := lt_of_le_of_ne hd_le hd_ne_b
      have hpar_eq : a ^ 2 + d ^ 2 + b ^ 2 = 3 * a * d * b := by
        rw [hd_def]
        linear_combination heq
      have hpar_ord : (min a d, max a d, b) ∈ OrderedMarkoffTriple := by
        rw [mem_orderedMarkoffTriple_iff]
        refine ⟨lt_min ha hd_pos, min_le_max, max_le (le_of_lt hab) (le_of_lt hd_lt_b), ?_⟩
        rcases le_total a d with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          linear_combination hpar_eq
        · rw [min_eq_right hle, max_eq_left hle]
          linear_combination hpar_eq
      have hd_ne_a : d ≠ a := by
        intro hda
        have hord_aa : (a, a, b) ∈ OrderedMarkoffTriple := by
          simpa [hda] using hpar_ord
        have hnotreg : (a, a, b) ∉ RegularMarkoffTriple := by
          intro hreg_aa
          have hlt := (mem_regularMarkoffTriple_iff_strict.mp hreg_aa).2.1
          exact lt_irrefl a hlt
        have hsing : (a, a, b) = (1, 1, 1) ∨ (a, a, b) = (1, 1, 2) := by
          by_contra hneither
          push Not at hneither
          exact hnotreg
            (mem_regularMarkoffTriple_iff_ne_singular.mpr ⟨hord_aa, hneither.1, hneither.2⟩)
        rcases hsing with h1 | h2
        · rw [Prod.mk.injEq, Prod.mk.injEq] at h1; omega
        · rw [Prod.mk.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, _, rfl⟩
          omega
      have hpar_reg : (min a d, max a d, b) ∈ RegularMarkoffTriple := by
        rw [mem_regularMarkoffTriple_iff_strict]
        refine ⟨hpar_ord, ?_, max_lt hab hd_lt_b⟩
        rcases lt_or_gt_of_ne hd_ne_a with hlt | hgt
        · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]; exact hlt
        · rw [min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt)]; exact hgt
      have hbn : b.toNat < n := by omega
      obtain ⟨p, hp⟩ := ih b.toNat hbn (min a d, max a d, b) hpar_reg rfl
      set u := sl2Trace (cohnState p).1 / 3
      set v := sl2Trace (cohnState p).2 / 3
      set w := sl2Trace ((cohnState p).1 * (cohnState p).2) / 3
      rw [sbMarkoffTriple_def] at hp
      change (min u v, max u v, w) = (min a d, max a d, b) at hp
      rw [Prod.mk.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨hmin, hmax, hw_eq⟩
      have hcases : (u = a ∧ v = d) ∨ (u = d ∧ v = a) := by
        rcases le_total u v with huv | hvu <;> rcases le_total a d with had | hda
        · left
          rw [min_eq_left huv, min_eq_left had] at hmin
          rw [max_eq_right huv, max_eq_right had] at hmax
          exact ⟨hmin, hmax⟩
        · right
          rw [min_eq_left huv, min_eq_right hda] at hmin
          rw [max_eq_right huv, max_eq_left hda] at hmax
          exact ⟨hmin, hmax⟩
        · right
          rw [min_eq_right hvu, min_eq_left had] at hmin
          rw [max_eq_left hvu, max_eq_right had] at hmax
          exact ⟨hmax, hmin⟩
        · left
          rw [min_eq_right hvu, min_eq_right hda] at hmin
          rw [max_eq_left hvu, max_eq_left hda] at hmax
          exact ⟨hmax, hmin⟩
      rcases hcases with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
      · refine ⟨false :: p, ?_⟩
        rw [sbMarkoffTriple_cons_false]
        change (u, w, 3 * u * w - v) = (a, b, c)
        rw [hu_eq, hv_eq, hw_eq, hd_def]
        exact Prod.ext rfl (Prod.ext rfl (by ring))
      · refine ⟨true :: p, ?_⟩
        rw [sbMarkoffTriple_cons_true]
        change (v, w, 3 * v * w - u) = (a, b, c)
        rw [hu_eq, hv_eq, hw_eq, hd_def]
        exact Prod.ext rfl (Prod.ext rfl (by ring))

private theorem sbMarkoffTriple_bijective :
    Function.Bijective
      (fun p : List Bool ↦
        (⟨sbMarkoffTriple p, sbMarkoffTriple_mem_regularMarkoffTriple p⟩ :
          RegularMarkoffTriple)) := by
  refine ⟨fun p₁ p₂ h ↦ sbMarkoffTriple_injective (congrArg Subtype.val h), fun t ↦ ?_⟩
  obtain ⟨p, hp⟩ := sbMarkoffTriple_surjective t.2
  exact ⟨p, Subtype.ext hp⟩

/-- Bijection between binary Stern–Brocot paths and `RegularMarkoffTriple`. -/
noncomputable def sbPathEquivRegularMarkoff : List Bool ≃ RegularMarkoffTriple :=
  Equiv.ofBijective _ sbMarkoffTriple_bijective

/-- Evaluation of `sbPathEquivRegularMarkoff`. -/
@[simp]
theorem sbPathEquivRegularMarkoff_apply (p : List Bool) :
    (sbPathEquivRegularMarkoff p : ℤ × ℤ × ℤ) = sbMarkoffTriple p := by
  rw [sbPathEquivRegularMarkoff]
  rfl

/-! ## Bijections between necklaces and Markoff triples and main equivalences -/

/-- Bijection between `NecklaceNPrime` and `RegularMarkoffTriple` induced by the Stern–Brocot
and Cohn trees. -/
noncomputable def necklaceNPrimeEquivRegularMarkoff : NecklaceNPrime ≃ RegularMarkoffTriple :=
  necklaceNPrimeEquivFareyOpen.trans (sbPathEquivFareyOpen.symm.trans sbPathEquivRegularMarkoff)

/-- On `NecklaceNPrime`, the largest entry of the associated regular Markoff triple equals
`Phi`. -/
theorem necklaceNPrimeEquivRegularMarkoff_max (ω : NecklaceNPrime) :
    (necklaceNPrimeEquivRegularMarkoff ω).1.2.2 =
      Phi ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩ := by
  set p := sbPathEquivFareyOpen.symm (necklaceNPrimeEquivFareyOpen ω) with hp_def
  have hω : necklaceNPrimeEquivFareyOpen.symm (sbPathEquivFareyOpen p) = ω := by
    rw [hp_def, sbPathEquivFareyOpen.apply_symm_apply,
      necklaceNPrimeEquivFareyOpen.symm_apply_apply]
  have htr := trace_cohnState_mul_eq_necklaceTrace p
  rw [hω] at htr
  have hval : (necklaceNPrimeEquivRegularMarkoff ω).1.2.2 = (sbMarkoffTriple p).2.2 := by
    rw [necklaceNPrimeEquivRegularMarkoff, Equiv.trans_apply, Equiv.trans_apply, ← hp_def]
    rfl
  rw [hval, sbMarkoffTriple_def]
  dsimp only
  rw [htr, Phi_def]

private theorem cycle_zero_ne_one : (([0] : List ℤ) : Cycle ℤ) ≠ (([1] : List ℤ) : Cycle ℤ) := by
  intro h
  rw [Cycle.coe_eq_coe, List.isRotated_singleton_iff] at h
  simp at h

private noncomputable def necklaceNToOrderedFun (ω : NecklaceN) : OrderedMarkoffTriple := by
  classical
  exact if h0 : ω.1 = (([0] : List ℤ) : Cycle ℤ) then
    ⟨(1, 1, 1), one_one_one_mem_orderedMarkoffTriple⟩
  else if h1 : ω.1 = (([1] : List ℤ) : Cycle ℤ) then
    ⟨(1, 1, 2), one_one_two_mem_orderedMarkoffTriple⟩
  else
    let t := necklaceNPrimeEquivRegularMarkoff ⟨ω.1, mem_necklaceNPrime_iff.mpr ⟨ω.2, h0, h1⟩⟩
    ⟨t.1, regularMarkoffTriple_subset_ordered t.2⟩

private noncomputable def orderedToNecklaceNFun (t : OrderedMarkoffTriple) : NecklaceN := by
  classical
  exact if h0 : t.1 = ((1 : ℤ), 1, 1) then
    ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩
  else if h1 : t.1 = ((1 : ℤ), 1, 2) then
    ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩
  else
    let ω := necklaceNPrimeEquivRegularMarkoff.symm
      ⟨t.1, mem_regularMarkoffTriple_iff_ne_singular.mpr ⟨t.2, h0, h1⟩⟩
    ⟨ω.1, necklaceNPrime_subset_necklaceN ω.2⟩

/-- Bijection between `NecklaceN` and `OrderedMarkoffTriple` extending
`necklaceNPrimeEquivRegularMarkoff` by `[0] ↦ (1, 1, 1)` and `[1] ↦ (1, 1, 2)`. -/
noncomputable def necklaceNEquivOrderedMarkoff : NecklaceN ≃ OrderedMarkoffTriple where
  toFun := necklaceNToOrderedFun
  invFun := orderedToNecklaceNFun
  left_inv ω := by
    classical
    apply Subtype.ext
    by_cases h0 : ω.1 = (([0] : List ℤ) : Cycle ℤ)
    · simp [necklaceNToOrderedFun, orderedToNecklaceNFun, h0]
    · by_cases h1 : ω.1 = (([1] : List ℤ) : Cycle ℤ)
      · simp [necklaceNToOrderedFun, orderedToNecklaceNFun, h1]
      · set ω' : NecklaceNPrime := ⟨ω.1, mem_necklaceNPrime_iff.mpr ⟨ω.2, h0, h1⟩⟩
        have h1val : (necklaceNToOrderedFun ω).1 = (necklaceNPrimeEquivRegularMarkoff ω').1 := by
          simp [necklaceNToOrderedFun, h0, h1, ω']
        have hreg := (necklaceNPrimeEquivRegularMarkoff ω').2
        have hne := (mem_regularMarkoffTriple_iff_ne_singular.mp hreg).2
        have hne1 : (necklaceNToOrderedFun ω).1 ≠ ((1 : ℤ), 1, 1) := h1val ▸ hne.1
        have hne2 : (necklaceNToOrderedFun ω).1 ≠ ((1 : ℤ), 1, 2) := h1val ▸ hne.2
        have h2val :
            (orderedToNecklaceNFun (necklaceNToOrderedFun ω)).1 =
              (necklaceNPrimeEquivRegularMarkoff.symm
                ⟨(necklaceNToOrderedFun ω).1,
                  mem_regularMarkoffTriple_iff_ne_singular.mpr
                    ⟨(necklaceNToOrderedFun ω).2, hne1, hne2⟩⟩).1 := by
          simp [orderedToNecklaceNFun, hne1, hne2]
        have hsub :
            (⟨(necklaceNToOrderedFun ω).1,
              mem_regularMarkoffTriple_iff_ne_singular.mpr
                ⟨(necklaceNToOrderedFun ω).2, hne1, hne2⟩⟩ : RegularMarkoffTriple) =
              necklaceNPrimeEquivRegularMarkoff ω' :=
          Subtype.ext h1val
        rw [h2val, hsub, necklaceNPrimeEquivRegularMarkoff.symm_apply_apply]
  right_inv t := by
    classical
    apply Subtype.ext
    by_cases h0 : t.1 = ((1 : ℤ), 1, 1)
    · simp [necklaceNToOrderedFun, orderedToNecklaceNFun, h0]
    · by_cases h1 : t.1 = ((1 : ℤ), 1, 2)
      · simp [necklaceNToOrderedFun, orderedToNecklaceNFun, h1]
      · set t' : RegularMarkoffTriple :=
          ⟨t.1, mem_regularMarkoffTriple_iff_ne_singular.mpr ⟨t.2, h0, h1⟩⟩
        have h1val :
            (orderedToNecklaceNFun t).1 = (necklaceNPrimeEquivRegularMarkoff.symm t').1 := by
          simp [orderedToNecklaceNFun, h0, h1, t']
        have hnp := (necklaceNPrimeEquivRegularMarkoff.symm t').2
        have hne := (mem_necklaceNPrime_iff.mp hnp).2
        have hne1 : (orderedToNecklaceNFun t).1 ≠ (([0] : List ℤ) : Cycle ℤ) := h1val ▸ hne.1
        have hne2 : (orderedToNecklaceNFun t).1 ≠ (([1] : List ℤ) : Cycle ℤ) := h1val ▸ hne.2
        have h2val :
            (necklaceNToOrderedFun (orderedToNecklaceNFun t)).1 =
              (necklaceNPrimeEquivRegularMarkoff
                ⟨(orderedToNecklaceNFun t).1,
                  mem_necklaceNPrime_iff.mpr
                    ⟨(orderedToNecklaceNFun t).2, hne1, hne2⟩⟩).1 := by
          simp [necklaceNToOrderedFun, hne1, hne2]
        have hsub :
            (⟨(orderedToNecklaceNFun t).1,
              mem_necklaceNPrime_iff.mpr
                ⟨(orderedToNecklaceNFun t).2, hne1, hne2⟩⟩ : NecklaceNPrime) =
              necklaceNPrimeEquivRegularMarkoff.symm t' :=
          Subtype.ext h1val
        rw [h2val, hsub, necklaceNPrimeEquivRegularMarkoff.apply_symm_apply]

/-- `necklaceNEquivOrderedMarkoff` maps `[0]` to `(1, 1, 1)`. -/
theorem necklaceNEquivOrderedMarkoff_zero :
    (necklaceNEquivOrderedMarkoff
      ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ : ℤ × ℤ × ℤ) = (1, 1, 1) := by
  classical
  change (necklaceNToOrderedFun ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩).1 = (1, 1, 1)
  simp [necklaceNToOrderedFun]

/-- `necklaceNEquivOrderedMarkoff` maps `[1]` to `(1, 1, 2)`. -/
theorem necklaceNEquivOrderedMarkoff_one :
    (necklaceNEquivOrderedMarkoff
      ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ : ℤ × ℤ × ℤ) = (1, 1, 2) := by
  classical
  change (necklaceNToOrderedFun ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩).1 = (1, 1, 2)
  simp [necklaceNToOrderedFun, cycle_zero_ne_one.symm]

/-- On `NecklaceNPrime`, `necklaceNEquivOrderedMarkoff` agrees with
`necklaceNPrimeEquivRegularMarkoff`. -/
theorem necklaceNEquivOrderedMarkoff_of_mem_necklaceNPrime {ω : Cycle ℤ}
    (hω : ω ∈ NecklaceNPrime) :
    (necklaceNEquivOrderedMarkoff ⟨ω, necklaceNPrime_subset_necklaceN hω⟩ : ℤ × ℤ × ℤ) =
      (necklaceNPrimeEquivRegularMarkoff ⟨ω, hω⟩ : ℤ × ℤ × ℤ) := by
  classical
  have hne := (mem_necklaceNPrime_iff.mp hω).2
  change (necklaceNToOrderedFun ⟨ω, necklaceNPrime_subset_necklaceN hω⟩).1 = _
  simp [necklaceNToOrderedFun, hne.1, hne.2]

/-- For every `ω ∈ NecklaceN`, the largest coordinate of `necklaceNEquivOrderedMarkoff ω` equals
`Phi ω`. -/
theorem necklaceNEquivOrderedMarkoff_max (ω : NecklaceN) :
    (necklaceNEquivOrderedMarkoff ω).1.2.2 = Phi ω := by
  by_cases h0 : ω.1 = (([0] : List ℤ) : Cycle ℤ)
  · have hω : ω = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext h0
    rw [hω, necklaceNEquivOrderedMarkoff_zero, Phi_zero]
  · by_cases h1 : ω.1 = (([1] : List ℤ) : Cycle ℤ)
    · have hω : ω = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext h1
      rw [hω, necklaceNEquivOrderedMarkoff_one, Phi_one]
    · have hnp : ω.1 ∈ NecklaceNPrime := mem_necklaceNPrime_iff.mpr ⟨ω.2, h0, h1⟩
      have hω : ω = ⟨ω.1, necklaceNPrime_subset_necklaceN hnp⟩ := rfl
      rw [hω, necklaceNEquivOrderedMarkoff_of_mem_necklaceNPrime hnp]
      exact necklaceNPrimeEquivRegularMarkoff_max ⟨ω.1, hnp⟩

/-- The image of `Phi : NecklaceN → ℤ` is precisely the set of Markoff numbers. -/
theorem range_Phi_eq_markovNumbers : Set.range Phi = Markoff.markovNumbers := by
  ext c
  simp only [Set.mem_range, Markoff.mem_markovNumbers_iff,
    Markoff.isMarkovNumber_iff_exists_ordered]
  constructor
  · rintro ⟨ω, rfl⟩
    set t := necklaceNEquivOrderedMarkoff ω with ht_def
    have hmax : t.1.2.2 = Phi ω := necklaceNEquivOrderedMarkoff_max ω
    obtain ⟨ha, hab, hbc, heq⟩ := mem_orderedMarkoffTriple_iff.mp t.2
    exact ⟨t.1.1, t.1.2.1, ha, hab, hmax ▸ hbc, hmax ▸ heq⟩
  · rintro ⟨a, b, ha, hab, hbc, heq⟩
    set t : OrderedMarkoffTriple :=
      ⟨(a, b, c), mem_orderedMarkoffTriple_iff.mpr ⟨ha, hab, hbc, heq⟩⟩
    refine ⟨necklaceNEquivOrderedMarkoff.symm t, ?_⟩
    rw [← necklaceNEquivOrderedMarkoff_max, necklaceNEquivOrderedMarkoff.apply_symm_apply]

/-- Markoff's uniqueness conjecture is equivalent to injectivity of `Phi` on `NecklaceN`. -/
theorem markovUniquenessConjecture_iff_injective_Phi :
    Markoff.MarkovUniquenessConjecture ↔ Function.Injective Phi := by
  rw [Markoff.markovUniquenessConjecture_iff]
  constructor
  · intro h ω₁ ω₂ hPhi
    set t₁ := necklaceNEquivOrderedMarkoff ω₁
    set t₂ := necklaceNEquivOrderedMarkoff ω₂
    have hmax₁ : t₁.1.2.2 = Phi ω₁ := necklaceNEquivOrderedMarkoff_max ω₁
    have hmax₂ : t₂.1.2.2 = Phi ω₁ := (necklaceNEquivOrderedMarkoff_max ω₂).trans hPhi.symm
    obtain ⟨ha₁, hab₁, hbc₁, heq₁⟩ := mem_orderedMarkoffTriple_iff.mp t₁.2
    obtain ⟨ha₂, hab₂, hbc₂, heq₂⟩ := mem_orderedMarkoffTriple_iff.mp t₂.2
    have huniq := Markoff.isMarkovUniqueAt_iff_ordered.mp (h (Phi ω₁))
      t₁.1.1 t₁.1.2.1 t₂.1.1 t₂.1.2.1
      ha₁ hab₁ (hmax₁ ▸ hbc₁) (hmax₁ ▸ heq₁)
      ha₂ hab₂ (hmax₂ ▸ hbc₂) (hmax₂ ▸ heq₂)
    have ht_eq : t₁ = t₂ :=
      Subtype.ext (Prod.ext huniq.1 (Prod.ext huniq.2 (hmax₁.trans hmax₂.symm)))
    exact necklaceNEquivOrderedMarkoff.injective ht_eq
  · intro hinj c
    rw [Markoff.isMarkovUniqueAt_iff_ordered]
    intro a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ heq₁ ha₂ hab₂ hbc₂ heq₂
    set t₁ : OrderedMarkoffTriple :=
      ⟨(a₁, b₁, c), mem_orderedMarkoffTriple_iff.mpr ⟨ha₁, hab₁, hbc₁, heq₁⟩⟩
    set t₂ : OrderedMarkoffTriple :=
      ⟨(a₂, b₂, c), mem_orderedMarkoffTriple_iff.mpr ⟨ha₂, hab₂, hbc₂, heq₂⟩⟩
    set ω₁ := necklaceNEquivOrderedMarkoff.symm t₁
    set ω₂ := necklaceNEquivOrderedMarkoff.symm t₂
    have hPhi : Phi ω₁ = Phi ω₂ := by
      rw [← necklaceNEquivOrderedMarkoff_max, ← necklaceNEquivOrderedMarkoff_max,
        necklaceNEquivOrderedMarkoff.apply_symm_apply,
        necklaceNEquivOrderedMarkoff.apply_symm_apply]
    have hω_eq : ω₁ = ω₂ := hinj hPhi
    have ht_eq : t₁ = t₂ := by
      have happ := congrArg necklaceNEquivOrderedMarkoff hω_eq
      rwa [necklaceNEquivOrderedMarkoff.apply_symm_apply,
        necklaceNEquivOrderedMarkoff.apply_symm_apply] at happ
    have hval := congrArg Subtype.val ht_eq
    rw [Prod.mk.injEq, Prod.mk.injEq] at hval
    exact ⟨hval.1, hval.2.1⟩

/-- Markoff's uniqueness conjecture is equivalent to injectivity of `necklaceTrace` on
`NecklaceNPrime`. -/
theorem markovUniquenessConjecture_iff_injective_necklaceTrace_on_NPrime :
    Markoff.MarkovUniquenessConjecture ↔
      Function.Injective (fun ω : NecklaceNPrime ↦ necklaceTrace ω.1) := by
  rw [markovUniquenessConjecture_iff_injective_Phi]
  constructor
  · intro hinj ω₁ ω₂ htr
    dsimp only at htr
    have hPhi :
        Phi ⟨ω₁.1, necklaceNPrime_subset_necklaceN ω₁.2⟩ =
          Phi ⟨ω₂.1, necklaceNPrime_subset_necklaceN ω₂.2⟩ := by
      rw [Phi_def, Phi_def]
      exact congrArg (· / 3) htr
    exact Subtype.ext (congrArg (Subtype.val : NecklaceN → Cycle ℤ) (hinj hPhi))
  · intro hinj ω₁ ω₂ hPhi
    by_cases h10 : ω₁.1 = (([0] : List ℤ) : Cycle ℤ)
    · have hΦ₁ : Phi ω₁ = 1 := by
        have hEq : ω₁ = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext h10
        rw [hEq, Phi_zero]
      by_cases h20 : ω₂.1 = (([0] : List ℤ) : Cycle ℤ)
      · exact Subtype.ext (h10.trans h20.symm)
      · by_cases h21 : ω₂.1 = (([1] : List ℤ) : Cycle ℤ)
        · have hΦ₂ : Phi ω₂ = 2 := by
            have hEq : ω₂ = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext h21
            rw [hEq, Phi_one]
          omega
        · have h2np : ω₂.1 ∈ NecklaceNPrime := mem_necklaceNPrime_iff.mpr ⟨ω₂.2, h20, h21⟩
          have h5 := five_le_Phi_of_mem_necklaceNPrime h2np
          change 5 ≤ Phi ω₂ at h5
          omega
    · by_cases h11 : ω₁.1 = (([1] : List ℤ) : Cycle ℤ)
      · have hΦ₁ : Phi ω₁ = 2 := by
          have hEq : ω₁ = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext h11
          rw [hEq, Phi_one]
        by_cases h20 : ω₂.1 = (([0] : List ℤ) : Cycle ℤ)
        · have hΦ₂ : Phi ω₂ = 1 := by
            have hEq : ω₂ = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext h20
            rw [hEq, Phi_zero]
          omega
        · by_cases h21 : ω₂.1 = (([1] : List ℤ) : Cycle ℤ)
          · exact Subtype.ext (h11.trans h21.symm)
          · have h2np : ω₂.1 ∈ NecklaceNPrime := mem_necklaceNPrime_iff.mpr ⟨ω₂.2, h20, h21⟩
            have h5 := five_le_Phi_of_mem_necklaceNPrime h2np
            change 5 ≤ Phi ω₂ at h5
            omega
      · have h1np : ω₁.1 ∈ NecklaceNPrime := mem_necklaceNPrime_iff.mpr ⟨ω₁.2, h10, h11⟩
        have h5₁ := five_le_Phi_of_mem_necklaceNPrime h1np
        change 5 ≤ Phi ω₁ at h5₁
        have h20 : ω₂.1 ≠ (([0] : List ℤ) : Cycle ℤ) := by
          intro h
          have hEq : ω₂ = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext h
          rw [hEq, Phi_zero] at hPhi
          omega
        have h21 : ω₂.1 ≠ (([1] : List ℤ) : Cycle ℤ) := by
          intro h
          have hEq : ω₂ = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext h
          rw [hEq, Phi_one] at hPhi
          omega
        have h2np : ω₂.1 ∈ NecklaceNPrime := mem_necklaceNPrime_iff.mpr ⟨ω₂.2, h20, h21⟩
        have htr : necklaceTrace ω₁.1 = necklaceTrace ω₂.1 := by
          rw [← three_mul_Phi ω₁, ← three_mul_Phi ω₂, hPhi]
        have heq : (⟨ω₁.1, h1np⟩ : NecklaceNPrime) = ⟨ω₂.1, h2np⟩ :=
          hinj (a₁ := ⟨ω₁.1, h1np⟩) (a₂ := ⟨ω₂.1, h2np⟩) htr
        exact Subtype.ext (congrArg (Subtype.val : NecklaceNPrime → Cycle ℤ) heq)

/-- Fiber-subsingleton formulation of Markoff's uniqueness conjecture for `necklaceTrace` on
`NecklaceNPrime`. -/
theorem markovUniquenessConjecture_iff_necklaceTrace_fiber_subsingleton :
    Markoff.MarkovUniquenessConjecture ↔
      ∀ ℓ : ℝ, {ω : NecklaceNPrime | (necklaceTrace ω.1 : ℝ) = ℓ}.Subsingleton := by
  rw [markovUniquenessConjecture_iff_injective_necklaceTrace_on_NPrime]
  constructor
  · intro hinj ℓ ω₁ h₁ ω₂ h₂
    rw [Set.mem_ofPred_eq] at h₁ h₂
    have hR : (necklaceTrace ω₁.1 : ℝ) = (necklaceTrace ω₂.1 : ℝ) := h₁.trans h₂.symm
    exact hinj (by exact_mod_cast hR)
  · intro hsub ω₁ ω₂ htr
    exact hsub (necklaceTrace ω₁.1 : ℝ) (Set.mem_ofPred_eq.mpr rfl)
      (Set.mem_ofPred_eq.mpr (by exact_mod_cast htr.symm))

end

end Papers.arxiv_2501_15550

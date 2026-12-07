module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Honghu Liu, Zi Wang, "Note on
   a theorem of Birch--Erdős and m-ary partitions", arXiv:2503.11676v3,
   https://arxiv.org/abs/2503.11676. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.Restricted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Basic Definitions for Exponential-Type Representations and $m$-ary Partitions

This module sets up the core objects and open conjectures from Ding, Liu, and Wang,
*Note on a theorem of Birch--Erdős and $m$-ary partitions* (`arXiv:2503.11676v3`):

* `expPairSet p q`: the set $\{p^\alpha q^\beta : \alpha, \beta \in \mathbb{N}\}$.
* `expRepSet p q n` and `expRepCount p q n` ($f_{p,q}(n)$): the set and count of representations
  of $n$ as a sum of distinct elements of `expPairSet p q`.
* `mAryPartitionCount m n` ($b_m(n)$): the $m$-ary partition function, defined via
  `Nat.Partition.restrictedCount` over $\{m^k : k \in \mathbb{N}\}$.
* `conjecture1`, `conjecture2`, `conjecture3`, `conjecture4`: the four open conjectures stated
  in Section 1 (matching compiled Conjectures 1–4).

## Main declarations

* `Papers.«arxiv-2503.11676».expPairSet`, `Papers.«arxiv-2503.11676».expPair_inj`
* `Papers.«arxiv-2503.11676».expRepSet`, `Papers.«arxiv-2503.11676».expRepCount`
* `Papers.«arxiv-2503.11676».expRepCount_comm`, `Papers.«arxiv-2503.11676».expRepCount_zero`,
  `Papers.«arxiv-2503.11676».expRepCount_one`,
  `Papers.«arxiv-2503.11676».one_le_expRepCount_two`
* `Papers.«arxiv-2503.11676».expPairBoundFinset`,
  `Papers.«arxiv-2503.11676».expRepCount_le_two_pow_card`,
  `Papers.«arxiv-2503.11676».two_pow_card_le_expRepCount_of_disjoint_completion`
* `Papers.«arxiv-2503.11676».mAryPartitionCount`
* `Papers.«arxiv-2503.11676».conjecture1`, `Papers.«arxiv-2503.11676».conjecture2`,
  `Papers.«arxiv-2503.11676».conjecture3`, `Papers.«arxiv-2503.11676».conjecture4`

## Source correspondence

* Standing definition of $f_{p,q}(n)$ (Section 1): `expPairSet`, `expRepSet`, `expRepCount`.
* Definition 1 (`\label{def1}`): `mAryPartitionCount`.
* Conjecture 1 (`\label{conjecture1}`): `conjecture1`.
* Conjecture 2 (`\label{conjecture2}`): `conjecture2`.
* Conjecture 3 (`\label{conjecture4}`): `conjecture3`.
* Conjecture 4 (`\label{conjecture3}`): `conjecture4`.
-/

@[expose] public section

namespace Papers.arxiv_2503_11676

open scoped BigOperators

/-! ### 1. Exponential-Type Sets and Representation Counts -/

/-- The set of exponential-type integers $\{p^\alpha q^\beta : \alpha, \beta \in \mathbb{N}\}$. -/
def expPairSet (p q : ℕ) : Set ℕ :=
  {x | ∃ α β : ℕ, x = p ^ α * q ^ β}

/-- Definitional unfolding of `expPairSet`. -/
theorem expPairSet_def (p q : ℕ) :
    expPairSet p q = {x | ∃ α β : ℕ, x = p ^ α * q ^ β} := rfl

/-- Membership characterization for `expPairSet`. -/
@[simp, grind =]
theorem mem_expPairSet_iff {p q x : ℕ} :
    x ∈ expPairSet p q ↔ ∃ α β : ℕ, x = p ^ α * q ^ β := Iff.rfl

/-- Symmetry of `expPairSet` in `p` and `q`. -/
theorem expPairSet_comm (p q : ℕ) : expPairSet p q = expPairSet q p := by
  ext x
  simp only [mem_expPairSet_iff]
  exact ⟨fun ⟨α, β, h⟩ ↦ ⟨β, α, by simpa [mul_comm] using h⟩,
    fun ⟨α, β, h⟩ ↦ ⟨β, α, by simpa [mul_comm] using h⟩⟩

/-- `1` always belongs to `expPairSet p q`. -/
theorem one_mem_expPairSet (p q : ℕ) : 1 ∈ expPairSet p q :=
  ⟨0, 0, by simp⟩

/-- Any power `p ^ α * q ^ β` belongs to `expPairSet p q`. -/
theorem pow_mul_pow_mem_expPairSet (p q α β : ℕ) :
    p ^ α * q ^ β ∈ expPairSet p q :=
  ⟨α, β, rfl⟩

/-- Any power `p ^ α` belongs to `expPairSet p q`. -/
theorem pow_mem_expPairSet_left (p q α : ℕ) : p ^ α ∈ expPairSet p q :=
  ⟨α, 0, by simp⟩

/-- Any power `q ^ β` belongs to `expPairSet p q`. -/
theorem pow_mem_expPairSet_right (p q β : ℕ) : q ^ β ∈ expPairSet p q :=
  ⟨0, β, by simp⟩

/-- Every element of `expPairSet p q` is positive when `1 ≤ p` and `1 ≤ q`. -/
theorem pos_of_mem_expPairSet {p q x : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hx : x ∈ expPairSet p q) : 0 < x := by
  rcases hx with ⟨α, β, rfl⟩
  exact Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hq)

/-- If `p, q > 1` are coprime, the map `(α, β) ↦ p ^ α * q ^ β` is injective on `ℕ × ℕ`. -/
theorem expPair_inj {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    {α₁ β₁ α₂ β₂ : ℕ} (heq : p ^ α₁ * q ^ β₁ = p ^ α₂ * q ^ β₂) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hα : α₁ = α₂ := by
    have hdiv1 : p ^ α₁ ∣ p ^ α₂ := by
      have h1 : p ^ α₁ ∣ p ^ α₂ * q ^ β₂ := ⟨q ^ β₁, heq.symm⟩
      exact (hcop.pow α₁ β₂).dvd_of_dvd_mul_right h1
    have hdiv2 : p ^ α₂ ∣ p ^ α₁ := by
      have h2 : p ^ α₂ ∣ p ^ α₁ * q ^ β₁ := ⟨q ^ β₂, heq⟩
      exact (hcop.pow α₂ β₁).dvd_of_dvd_mul_right h2
    exact le_antisymm
      ((Nat.pow_dvd_pow_iff_le_right hp).mp hdiv1)
      ((Nat.pow_dvd_pow_iff_le_right hp).mp hdiv2)
  subst hα
  have hqeq : q ^ β₁ = q ^ β₂ := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp_pos) heq
  exact ⟨rfl, (Nat.pow_right_injective hq) hqeq⟩

/-- The set of representations of `n` as a sum of distinct elements of `expPairSet p q`. -/
def expRepSet (p q n : ℕ) : Set (Finset ℕ) :=
  {F : Finset ℕ | (∀ x ∈ F, x ∈ expPairSet p q) ∧ F.sum id = n}

/-- Definitional unfolding of `expRepSet`. -/
theorem expRepSet_def (p q n : ℕ) :
    expRepSet p q n = {F : Finset ℕ | (∀ x ∈ F, x ∈ expPairSet p q) ∧ F.sum id = n} := rfl

/-- Membership characterization for `expRepSet`. -/
@[simp, grind =]
theorem mem_expRepSet_iff {p q n : ℕ} {F : Finset ℕ} :
    F ∈ expRepSet p q n ↔ (∀ x ∈ F, x ∈ expPairSet p q) ∧ F.sum id = n := Iff.rfl

/-- Symmetry of `expRepSet` in `p` and `q`. -/
theorem expRepSet_comm (p q n : ℕ) : expRepSet p q n = expRepSet q p n := by
  ext F
  simp only [mem_expRepSet_iff, expPairSet_comm]

/-- For `1 ≤ p` and `1 ≤ q`, every representation in `expRepSet p q n` is a subset of
`Finset.Icc 1 n`. -/
theorem subset_Icc_of_mem_expRepSet {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {F : Finset ℕ} (hF : F ∈ expRepSet p q n) : F ⊆ Finset.Icc 1 n := by
  intro x hx
  rw [Finset.mem_Icc]
  refine ⟨pos_of_mem_expPairSet hp hq (hF.1 x hx), ?_⟩
  have hsum : F.sum id = n := hF.2
  have hle : x ≤ F.sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
  omega

/-- For `1 ≤ p` and `1 ≤ q`, `expRepSet p q n` is finite. -/
theorem expRepSet_finite {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (expRepSet p q n).Finite := by
  refine ((Finset.Icc 1 n).powerset.finite_toSet).subset ?_
  intro F hF
  rw [Finset.mem_coe, Finset.mem_powerset]
  exact subset_Icc_of_mem_expRepSet hp hq hF

/-- The representation count $f_{p,q}(n)$: number of ways to write `n` as a sum of distinct
terms of the form $p^\alpha q^\beta$. -/
noncomputable def expRepCount (p q n : ℕ) : ℕ :=
  (expRepSet p q n).ncard

/-- Definitional unfolding of `expRepCount`. -/
theorem expRepCount_def (p q n : ℕ) :
    expRepCount p q n = (expRepSet p q n).ncard := rfl

/-- Symmetry of `expRepCount` in `p` and `q`: $f_{p,q}(n) = f_{q,p}(n)$. -/
theorem expRepCount_comm (p q n : ℕ) : expRepCount p q n = expRepCount q p n := by
  rw [expRepCount_def, expRepCount_def, expRepSet_comm]

/-- Positivity characterization for `expRepCount p q n` when `1 ≤ p` and `1 ≤ q`. -/
theorem expRepCount_pos_iff {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    0 < expRepCount p q n ↔ ∃ F : Finset ℕ, F ∈ expRepSet p q n := by
  rw [expRepCount_def, Set.ncard_pos (expRepSet_finite hp hq)]
  rfl

/-- `1 ≤ expRepCount p q n` iff `n` admits an exponential-type representation. -/
theorem one_le_expRepCount_iff {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    1 ≤ expRepCount p q n ↔ ∃ F : Finset ℕ, F ∈ expRepSet p q n :=
  Nat.one_le_iff_ne_zero.trans <| Nat.pos_iff_ne_zero.symm.trans (expRepCount_pos_iff hp hq)

/-- $f_{p,q}(0) = 1$ for `1 ≤ p` and `1 ≤ q` (the empty sum). -/
@[simp]
theorem expRepCount_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    expRepCount p q 0 = 1 := by
  have hEq : expRepSet p q 0 = {∅} := by
    ext F
    simp only [mem_expRepSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hmem, hsum⟩ ↦ ?_, ?_⟩
    · by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hxpos : 0 < x := pos_of_mem_expPairSet hp hq (hmem x hx)
      have hle : x ≤ F.sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
      omega
    · rintro rfl
      simp
  rw [expRepCount_def, hEq, Set.ncard_singleton]

/-- $f_{p,q}(1) = 1$ for `1 ≤ p` and `1 ≤ q` (only the singleton `{1}`). -/
@[simp]
theorem expRepCount_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    expRepCount p q 1 = 1 := by
  have hEq : expRepSet p q 1 = {{1}} := by
    ext F
    simp only [mem_expRepSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hmem, hsum⟩ ↦ ?_, ?_⟩
    · have hsub : F ⊆ {1} := by
        intro x hx
        have hxpos : 1 ≤ x := pos_of_mem_expPairSet hp hq (hmem x hx)
        have hle : x ≤ F.sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
        rw [Finset.mem_singleton]
        omega
      rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
      · simp at hsum
      · rfl
    · rintro rfl
      exact ⟨fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact one_mem_expPairSet p q, by simp⟩
  rw [expRepCount_def, hEq, Set.ncard_singleton]

/-- For any `q ≥ 1` and `n : ℕ`, every `n` is a sum of distinct powers of `2`, so
$f_{2,q}(n) \ge 1$. -/
theorem one_le_expRepCount_two (q n : ℕ) : 1 ≤ expRepCount 2 q n := by
  have hq : 1 ≤ q ∨ q = 0 := by omega
  have hex : ∃ F : Finset ℕ, (∀ x ∈ F, ∃ α : ℕ, x = 2 ^ α) ∧ F.sum id = n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨∅, by simp, by simp⟩
      · have hhalf : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        obtain ⟨F, hFpow, hFsum⟩ := ih (n / 2) hhalf
        let F2 : Finset ℕ := F.image (2 * ·)
        have hF2pow : ∀ x ∈ F2, ∃ α : ℕ, x = 2 ^ α ∧ 1 ≤ α := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          obtain ⟨α, rfl⟩ := hFpow y hy
          exact ⟨α + 1, by ring, by omega⟩
        have h1_not_mem : 1 ∉ F2 := by
          intro h1
          obtain ⟨α, hα, hα1⟩ := hF2pow 1 h1
          have h2 : 2 ≤ 2 ^ α := Nat.le_self_pow (by omega) 2
          omega
        have hF2sum : F2.sum id = 2 * (n / 2) := by
          rw [Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
          simp only [id_eq]
          rw [← Finset.mul_sum]
          simpa using hFsum
        rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
        · refine ⟨F2, fun x hx ↦ ?_, by omega⟩
          obtain ⟨α, hxα, _⟩ := hF2pow x hx
          exact ⟨α, hxα⟩
        · refine ⟨insert 1 F2, fun x hx ↦ ?_, ?_⟩
          · rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ⟨0, rfl⟩
            · obtain ⟨α, hxα, _⟩ := hF2pow x hx'
              exact ⟨α, hxα⟩
          · rw [Finset.sum_insert h1_not_mem, id_eq, hF2sum]
            omega
  obtain ⟨F, hFpow, hFsum⟩ := hex
  have hFmem : F ∈ expRepSet 2 q n := by
    refine ⟨fun x hx ↦ ?_, hFsum⟩
    obtain ⟨α, rfl⟩ := hFpow x hx
    exact pow_mem_expPairSet_left 2 q α
  rcases eq_or_ne q 0 with rfl | hq0
  · have hfin : (expRepSet 2 0 n).Finite := by
      have hsub : expRepSet 2 0 n ⊆ (Finset.Icc 0 n).powerset := by
        intro G hG
        rw [Finset.mem_coe, Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_Icc]
        exact ⟨Nat.zero_le _, by
          have hsum : G.sum id = n := hG.2
          have hle : x ≤ G.sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
          omega⟩
      exact ((Finset.Icc 0 n).powerset.finite_toSet).subset hsub
    exact Nat.one_le_iff_ne_zero.mpr <| Nat.pos_iff_ne_zero.mp <|
      (Set.ncard_pos hfin).mpr ⟨F, hFmem⟩
  · exact (one_le_expRepCount_iff (by decide : 1 ≤ 2) (Nat.pos_of_ne_zero hq0)).mpr ⟨F, hFmem⟩

/-! ### 2. Index-Pair Cardinality Bounds for $f_{p,q}(n)$ -/

/-- The finset of exponent pairs $(\alpha, \beta) \in \mathbb{N}^2$ with
$p^\alpha q^\beta \le B$. -/
def expPairBoundFinset (p q B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (B + 1) ×ˢ Finset.range (B + 1)).filter
    (fun ab ↦ p ^ ab.1 * q ^ ab.2 ≤ B)

/-- Definitional unfolding of `expPairBoundFinset`. -/
theorem expPairBoundFinset_def (p q B : ℕ) :
    expPairBoundFinset p q B =
      (Finset.range (B + 1) ×ˢ Finset.range (B + 1)).filter
        (fun ab ↦ p ^ ab.1 * q ^ ab.2 ≤ B) := rfl

/-- Membership characterization for `expPairBoundFinset` when `1 < p` and `1 < q`. -/
theorem mem_expPairBoundFinset_iff {p q B : ℕ} (hp : 1 < p) (hq : 1 < q) (ab : ℕ × ℕ) :
    ab ∈ expPairBoundFinset p q B ↔ p ^ ab.1 * q ^ ab.2 ≤ B := by
  rw [expPairBoundFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hle ↦ ⟨⟨?_, ?_⟩, hle⟩⟩
  · have h1 : ab.1 < p ^ ab.1 := Nat.lt_pow_self hp
    have h2 : p ^ ab.1 ≤ p ^ ab.1 * q ^ ab.2 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    omega
  · have h1 : ab.2 < q ^ ab.2 := Nat.lt_pow_self hq
    have h2 : q ^ ab.2 ≤ p ^ ab.1 * q ^ ab.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    omega

/-- Upper bound: $f_{p,q}(n) \le 2^{|\mathscr{E}|}$ where
$\mathscr{E} = \{(\alpha, \beta) \in \mathbb{N}^2 : p^\alpha q^\beta \le n\}$. -/
theorem expRepCount_le_two_pow_card {p q n : ℕ} (hp : 1 < p) (hq : 1 < q) :
    expRepCount p q n ≤ 2 ^ (expPairBoundFinset p q n).card := by
  classical
  let E : Finset ℕ := (expPairBoundFinset p q n).image (fun ab ↦ p ^ ab.1 * q ^ ab.2)
  have hsub : expRepSet p q n ⊆ (E.powerset : Set (Finset ℕ)) := by
    intro F hF
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    obtain ⟨α, β, rfl⟩ := hF.1 x hx
    have hle : p ^ α * q ^ β ≤ n := by
      have hsum : F.sum id = n := hF.2
      have h1 : p ^ α * q ^ β ≤ F.sum id :=
        Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
      omega
    exact Finset.mem_image.mpr ⟨(α, β), (mem_expPairBoundFinset_iff hp hq (α, β)).mpr hle, rfl⟩
  rw [expRepCount_def]
  calc
    (expRepSet p q n).ncard
      ≤ (E.powerset : Set (Finset ℕ)).ncard := Set.ncard_le_ncard hsub (E.powerset.finite_toSet)
    _ = E.powerset.card := Set.ncard_coe_finset _
    _ = 2 ^ E.card := Finset.card_powerset E
    _ ≤ 2 ^ (expPairBoundFinset p q n).card :=
      Nat.pow_le_pow_right (by decide) Finset.card_image_le

/-- Lower bound criterion: if every element of $\mathscr{E}'$ is $\le M$ and every subset
$S \subseteq \mathscr{E}'$ has a completion $D$ in `expPairSet p q` with all elements $> M$
summing to $n - \sum_{x \in S} p^\alpha q^\beta$, then $2^{|\mathscr{E}'|} \le f_{p,q}(n)$. -/
theorem two_pow_card_le_expRepCount_of_disjoint_completion
    {p q n M : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (E' : Finset (ℕ × ℕ))
    (hE' : ∀ ab ∈ E', p ^ ab.1 * q ^ ab.2 ≤ M)
    (hcompl : ∀ S ∈ E'.powerset, ∃ D : Finset ℕ,
      (∀ x ∈ D, x ∈ expPairSet p q ∧ M < x) ∧
      (∑ ab ∈ S, p ^ ab.1 * q ^ ab.2) + D.sum id = n) :
    2 ^ E'.card ≤ expRepCount p q n := by
  classical
  have hpow_inj : Function.Injective (fun ab : ℕ × ℕ ↦ p ^ ab.1 * q ^ ab.2) := by
    rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
    obtain ⟨h1, h2⟩ := expPair_inj hp hq hcop h
    exact Prod.ext h1 h2
  choose D hDmem hDsum using fun (S : {S // S ∈ E'.powerset}) ↦ hcompl S.1 S.2
  let f : ℕ × ℕ → ℕ := fun ab ↦ p ^ ab.1 * q ^ ab.2
  let φ : {S : Finset (ℕ × ℕ) // S ∈ E'.powerset} → Finset ℕ :=
    fun S ↦ S.1.image f ∪ D S
  have hdisj : ∀ S, Disjoint (S.1.image f) (D S) := by
    intro S
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨ab, hab, rfl⟩
    have hle : f ab ≤ M := hE' ab (Finset.mem_powerset.mp S.2 hab)
    have hgt : M < f ab := (hDmem S (f ab) hx2).2
    omega
  have hφ_mem : ∀ S, φ S ∈ expRepSet p q n := by
    intro S
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨ab, _, rfl⟩
        exact pow_mul_pow_mem_expPairSet p q ab.1 ab.2
      · exact (hDmem S x hx2).1
    · rw [Finset.sum_union (hdisj S), Finset.sum_image (fun a _ b _ h ↦ hpow_inj h)]
      exact hDsum S
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ hEq
    have himg : S₁.1.image f = S₂.1.image f := by
      ext x
      have hmem1 : x ∈ S₁.1.image f ↔ x ∈ φ S₁ ∧ x ≤ M := by
        simp only [φ, Finset.mem_union]
        refine ⟨fun hx ↦ ⟨Or.inl hx, ?_⟩, fun ⟨hx, hle⟩ ↦ ?_⟩
        · rcases Finset.mem_image.mp hx with ⟨ab, hab, rfl⟩
          exact hE' ab (Finset.mem_powerset.mp S₁.2 hab)
        · rcases hx with hx | hx
          · exact hx
          · exfalso; have hgt := (hDmem S₁ x hx).2; omega
      have hmem2 : x ∈ S₂.1.image f ↔ x ∈ φ S₂ ∧ x ≤ M := by
        simp only [φ, Finset.mem_union]
        refine ⟨fun hx ↦ ⟨Or.inl hx, ?_⟩, fun ⟨hx, hle⟩ ↦ ?_⟩
        · rcases Finset.mem_image.mp hx with ⟨ab, hab, rfl⟩
          exact hE' ab (Finset.mem_powerset.mp S₂.2 hab)
        · rcases hx with hx | hx
          · exact hx
          · exfalso; have hgt := (hDmem S₂ x hx).2; omega
      rw [hmem1, hmem2, hEq]
    exact Subtype.ext ((Finset.image_injective hpow_inj) himg)
  have hsub : Set.range φ ⊆ expRepSet p q n := by
    rintro _ ⟨S, rfl⟩
    exact hφ_mem S
  rw [expRepCount_def]
  calc
    2 ^ E'.card = (E'.powerset).card := (Finset.card_powerset E').symm
    _ = Fintype.card {S : Finset (ℕ × ℕ) // S ∈ E'.powerset} := (Fintype.card_coe _).symm
    _ = Nat.card {S : Finset (ℕ × ℕ) // S ∈ E'.powerset} := Nat.card_eq_fintype_card.symm
    _ = (Set.range φ).ncard := (Set.ncard_range_of_injective hφ_inj).symm
    _ ≤ (expRepSet p q n).ncard :=
      Set.ncard_le_ncard hsub (expRepSet_finite (by omega) (by omega))

/-! ### 3. The $m$-ary Partition Function -/

/-- The $m$-ary partition function $b_m(n)$: the number of integer partitions of `n` into powers
of `m`. -/
noncomputable def mAryPartitionCount (m n : ℕ) : ℕ :=
  Nat.Partition.restrictedCount {x | ∃ k : ℕ, x = m ^ k} n

/-- Definitional unfolding of `mAryPartitionCount`. -/
theorem mAryPartitionCount_def (m n : ℕ) :
    mAryPartitionCount m n = Nat.Partition.restrictedCount {x | ∃ k : ℕ, x = m ^ k} n := rfl

/-- $b_m(0) = 1$ (the empty partition). -/
@[simp]
theorem mAryPartitionCount_zero (m : ℕ) : mAryPartitionCount m 0 = 1 :=
  Nat.Partition.restrictedCount_zero _

/-- $b_m(1) = 1$ (only $1 = m^0$). -/
@[simp]
theorem mAryPartitionCount_one (m : ℕ) : mAryPartitionCount m 1 = 1 := by
  rw [mAryPartitionCount_def, ← Nat.Partition.restrictedCount_inter_Icc _ 1]
  have hEq : ({x | ∃ k : ℕ, x = m ^ k} ∩ Set.Icc 1 1) = ({1} : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ by omega, ?_⟩
    rintro rfl
    exact ⟨⟨0, by simp⟩, le_rfl, le_rfl⟩
  rw [hEq, Nat.Partition.restrictedCount_singleton_one]

/-! ### 4. Open Conjectures -/

/-- Open conjecture that for coprime integers $q > p > 1$, integer $\ell \ge 2$, and
$\varepsilon > 0$,
$$f_{p,q}(\ell n) \ll_{p,q,\ell,\varepsilon}
  n^{\frac{\log 2 \log \ell}{\log p \log q} + \varepsilon} f_{p,q}(n).$$ -/
def conjecture1 : Prop :=
  ∀ (p q ℓ : ℕ), 1 < p → p < q → Nat.Coprime p q → 2 ≤ ℓ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (expRepCount p q (ℓ * n) : ℝ) ≤
        C * (n : ℝ) ^ (Real.log 2 * Real.log (ℓ : ℝ) / (Real.log (p : ℝ) * Real.log (q : ℝ)) + ε) *
          (expRepCount p q n : ℝ)

@[simp, grind =]
theorem conjecture1_iff :
    conjecture1 ↔
      ∀ (p q ℓ : ℕ), 1 < p → p < q → Nat.Coprime p q → 2 ≤ ℓ → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          (expRepCount p q (ℓ * n) : ℝ) ≤
            C * (n : ℝ) ^
              (Real.log 2 * Real.log (ℓ : ℝ) / (Real.log (p : ℝ) * Real.log (q : ℝ)) + ε) *
              (expRepCount p q n : ℝ) := Iff.rfl

/-- Open conjecture that the natural density of positive integers $n$ for which $f_{2,3}(n)$ is
even equals $1/2$. -/
def conjecture2 : Prop :=
  Filter.Tendsto
    (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 3 n)).card : ℝ) / x)
    Filter.atTop (nhds (1 / 2))

@[simp, grind =]
theorem conjecture2_iff :
    conjecture2 ↔
      Filter.Tendsto
        (fun x : ℝ ↦
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 3 n)).card : ℝ) / x)
        Filter.atTop (nhds (1 / 2)) := Iff.rfl

/-- Open conjecture that for coprime integers $q > p > 2$, the sign of
$f_{p,q}(n + 1) - f_{p,q}(n)$ changes infinitely often. -/
def conjecture3 : Prop :=
  ∀ (p q : ℕ), 2 < p → p < q → Nat.Coprime p q →
    {n : ℕ | expRepCount p q n < expRepCount p q (n + 1)}.Infinite ∧
    {n : ℕ | expRepCount p q (n + 1) < expRepCount p q n}.Infinite

@[simp, grind =]
theorem conjecture3_iff :
    conjecture3 ↔
      ∀ (p q : ℕ), 2 < p → p < q → Nat.Coprime p q →
        {n : ℕ | expRepCount p q n < expRepCount p q (n + 1)}.Infinite ∧
        {n : ℕ | expRepCount p q (n + 1) < expRepCount p q n}.Infinite := Iff.rfl

/-- Open conjecture that for coprime integers $q > p > 1$, $f_{p,q}(n + 1) = f_{p,q}(n)$ holds
for infinitely many $n$. -/
def conjecture4 : Prop :=
  ∀ (p q : ℕ), 1 < p → p < q → Nat.Coprime p q →
    {n : ℕ | expRepCount p q (n + 1) = expRepCount p q n}.Infinite

@[simp, grind =]
theorem conjecture4_iff :
    conjecture4 ↔
      ∀ (p q : ℕ), 1 < p → p < q → Nat.Coprime p q →
        {n : ℕ | expRepCount p q (n + 1) = expRepCount p q n}.Infinite := Iff.rfl

end Papers.arxiv_2503_11676

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2025_22.KnapsackRank
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Functional and Multilinear IPS Lower Bounds (Theorems 20, 24, and 6)

Formalizes the constant-depth functional lower bounds in characteristic `0` (Theorem 20) and
positive characteristic (Theorem 24), together with the superpolynomial (`n^ω(1)`) multilinear
constant-depth `IPS_{LIN'}` lower bound (Theorem 6), from Behera, Limaye, Ramanathan, and
Srinivasan (LIPIcs ICALP 2025, doi:10.4230/LIPIcs.ICALP.2025.22).

## Main definitions

* `balancedLength`, `balancedWord`: balanced adjustment of the LST greedy word `sqrtTwoWord`.
* `QuadIdx`, `quadZVar`, `quadXVar`, `quadHardPoly`, `quadHardPolyUnit`: the degree-4 subset-sum
  hard instances `∑_{i < j < k < l} α_{i,j,k,l} z_{i,j,k,l} x_i x_j x_k x_l - β`.

## Main results

* `isBalancedWord_balancedWord`, `card_overlapping_neg_le_two`: the adjusted greedy word is
  balanced and each positive block intersects at most two negative blocks.
* `exists_quad_embedding_of_balancedWord`: 0/1-substitution embedding of `ks_{w, α}` into
  `quadHardPoly`.
* `two_rpow_le_circuit_of_knapsack`: explicit non-asymptotic lower bound combining Lemma 22,
  Forbes's Theorem 21, and LST Claim 16 (`SPFormula.IsSetMultilinear.relRank_polynomial_le_univ`).
* `theorem_20_charZero_constant_depth_lower_bound`: Theorem 20 (characteristic `0`).
* `theorem_24_posChar_constant_depth_lower_bound`: Theorem 24 (positive characteristic,
  `|F| = p^k > 2^(C (log n)^2)`).
* `theorem_6_constant_depth_ips_lower_bound`: Theorem 6 (`n^ω(1)` multilinear constant-depth
  `IPS_{LIN'}` lower bound).
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic

/-! ### Balanced Greedy Word and Overlap Bound -/

/-- Length `d` or `d + 1` ensuring the greedy word over `{⌊k / √2⌋, -k}` ends with nonpositive
total sum `∑ wᵢ ≤ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def balancedLength (k d : ℕ) : ℕ :=
  if greedyPrefix ⌊(k : ℝ) / √2⌋ k d ≤ 0 then d else d + 1

/-- The balanced greedy word of length `balancedLength k d` over `{⌊k / √2⌋, -k}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def balancedWord (k d : ℕ) : Fin (balancedLength k d) → ℤ :=
  sqrtTwoWord k (balancedLength k d)

theorem balancedWord_apply (k d : ℕ) (i : Fin (balancedLength k d)) :
    balancedWord k d i = sqrtTwoWord k (balancedLength k d) i := rfl

/-- `1 ≤ ⌊k / √2⌋ < k` for every `k ≥ 2`. -/
private theorem floor_div_sqrt_two_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ ⌊(k : ℝ) / √2⌋ ∧ ⌊(k : ℝ) / √2⌋ < k := by
  have hsqrt_gt1 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_pos : (0 : ℝ) < √2 := by positivity
  constructor
  · rw [Int.le_floor]
    push_cast
    rw [le_div_iff₀ hsqrt_pos, one_mul]
    exact hsqrt_lt2.le.trans (by exact_mod_cast hk)
  · rw [Int.floor_lt]
    have hkpos : (0 : ℝ) < k := by positivity
    exact div_lt_self hkpos hsqrt_gt1

/-- Every prefix sum of `greedyPrefix a k` is strictly greater than `-k` when `a ≥ 0` and
`k ≥ 1`. -/
private theorem neg_lt_greedyPrefix {a k : ℤ} (ha : 0 ≤ a) (hk : 1 ≤ k) (t : ℕ) :
    -k < greedyPrefix a k t := by
  induction t with
  | zero => simp [greedyPrefix]; omega
  | succ t ih =>
    rw [greedyPrefix]
    split_ifs with h <;> omega

/-- `balancedLength k d` is either `d` or `d + 1`. -/
theorem balancedLength_bounds (k d : ℕ) : d ≤ balancedLength k d ∧ balancedLength k d ≤ d + 1 := by
  unfold balancedLength; split_ifs <;> omega

/-- For `k ≥ 2`, `balancedWord k d` is a balanced word (`IsBalancedWord`), with
`-k < ∑ wᵢ ≤ 0`. -/
theorem isBalancedWord_balancedWord {k d : ℕ} (hk : 2 ≤ k) :
    IsBalancedWord (balancedWord k d) ∧
    -(k : ℤ) < ∑ i, balancedWord k d i := by
  set a : ℤ := ⌊(k : ℝ) / √2⌋
  obtain ⟨ha1, hak⟩ := floor_div_sqrt_two_bounds hk
  set d' := balancedLength k d
  set w := balancedWord k d
  have hsum : ∑ i : Fin d', w i = greedyPrefix a k d' := by
    have h1 := sum_filter_greedyWord a k (d := d') (t := d') le_rfl
    have hfilt : (Finset.univ.filter fun i : Fin d' => i.1 < d') = Finset.univ := by
      ext i; simp
    simpa [hfilt, w, balancedWord, sqrtTwoWord] using h1
  have hgt : -(k : ℤ) < greedyPrefix a k d' := neg_lt_greedyPrefix (by omega) (by omega) d'
  have hnonpos : greedyPrefix a k d' ≤ 0 := by
    dsimp only [d', balancedLength, a]
    split_ifs with h
    · exact h
    · simp only [greedyPrefix, h, ↓reduceIte]
      have hle := (greedyPrefix_mem_Icc (a := a) (k := k) (by omega) (by omega) d).2
      dsimp only [a] at hle
      omega
  have hsum_nonpos : ∑ i : Fin d', w i ≤ 0 := hsum.symm ▸ hnonpos
  have hsum_gt : -(k : ℤ) < ∑ i : Fin d', w i := hsum.symm ▸ hgt
  have hPN_sum := sum_word_eq_pos_sub_neg w
  have hPN_le : ∑ i ∈ wordPos w, (w i).natAbs ≤ ∑ j ∈ wordNeg w, (w j).natAbs := by
    dsimp only [d'] at hsum_nonpos; omega
  have hNP_gap : ∑ j ∈ wordNeg w, (w j).natAbs - ∑ i ∈ wordPos w, (w i).natAbs < k := by
    dsimp only [d'] at hsum_gt; omega
  have hpos_val : ∀ i ∈ wordPos w, (w i).natAbs = a.natAbs := fun i hi => by
    have hw_eq : w i = sqrtTwoWord k (balancedLength k d) i := rfl
    rcases sqrtTwoWord_eq_or k i with h1 | h2
    · rw [hw_eq, h1]
    · have : 0 ≤ w i := mem_wordBlocks.1 hi
      rw [hw_eq, h2] at this; omega
  have hneg_val : ∀ j ∈ wordNeg w, (w j).natAbs = k := fun j hj => by
    have hw_eq : w j = sqrtTwoWord k (balancedLength k d) j := rfl
    rcases sqrtTwoWord_eq_or k j with h1 | h2
    · have : w j < 0 := mem_wordBlocks.1 hj
      rw [hw_eq, h1] at this; omega
    · rw [hw_eq, h2]; simp
  refine ⟨⟨?_, ?_, hsum_nonpos⟩, hsum_gt⟩
  · -- Condition 1: every `i ∈ wordPos w` has `|w i| = a ≥ 1`, so `posOffset w i ∈ A_w^(i) ∩ ⋃ B_w`.
    intro i hi
    have hlen : 0 < (w i).natAbs := by rw [hpos_val i hi]; omega
    have htA : posOffset w i ∈ posIndexSet w i := by rw [posIndexSet_eq_Ico, Finset.mem_Ico]; omega
    have htR : posOffset w i ∈ Finset.range (∑ j ∈ wordNeg w, (w j).natAbs) := by
      have h1 : posOffset w i ∈ (wordPos w).biUnion (posIndexSet w) :=
        Finset.mem_biUnion.2 ⟨i, hi, htA⟩
      rw [biUnion_posIndexSet] at h1
      exact Finset.range_mono hPN_le h1
    rw [← biUnion_negIndexSet] at htR
    obtain ⟨j, hjN, htB⟩ := Finset.mem_biUnion.1 htR
    exact ⟨j, hjN, ⟨posOffset w i, Finset.mem_inter.2 ⟨htA, htB⟩⟩⟩
  · -- Condition 2: every `j ∈ wordNeg w` has `negOffset w j + k ≤ ∑_{N_w} |w|`, so `< ∑_{P_w} |w|`.
    intro j hj
    have hlen : (w j).natAbs = k := hneg_val j hj
    have hsub_sum : negOffset w j + k ≤ ∑ j' ∈ wordNeg w, (w j').natAbs := by
      have hsub : insert j ((wordNeg w).filter (· < j)) ⊆ wordNeg w := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact hj
        · exact (Finset.mem_filter.1 hx').1
      have hle := Finset.sum_le_sum_of_subset (f := fun x => (w x).natAbs) hsub
      rw [Finset.sum_insert (by simp), hlen] at hle
      rw [negOffset_eq_sum]; omega
    have htB : negOffset w j ∈ negIndexSet w j := by
      rw [negIndexSet_eq_Ico, Finset.mem_Ico, hlen]; omega
    have htR : negOffset w j ∈ Finset.range (∑ i ∈ wordPos w, (w i).natAbs) := by
      rw [Finset.mem_range]; omega
    rw [← biUnion_posIndexSet] at htR
    obtain ⟨i, hiP, htA⟩ := Finset.mem_biUnion.1 htR
    exact ⟨i, hiP, ⟨negOffset w j, Finset.mem_inter.2 ⟨htA, htB⟩⟩⟩

/-- Every positive block of `balancedWord k d` (`k ≥ 2`) intersects at most two negative blocks. -/
theorem card_overlapping_neg_le_two {k d : ℕ} (hk : 2 ≤ k) (i : Fin (balancedLength k d))
    (hi : i ∈ wordPos (balancedWord k d)) :
    ((wordNeg (balancedWord k d)).filter fun j =>
      (posIndexSet (balancedWord k d) i ∩ negIndexSet (balancedWord k d) j).Nonempty).card ≤ 2 := by
  set w := balancedWord k d
  obtain ⟨ha1, hak⟩ := floor_div_sqrt_two_bounds hk
  have hwi_lt : (w i).natAbs < k := by
    have hw_eq : w i = sqrtTwoWord k (balancedLength k d) i := rfl
    rcases sqrtTwoWord_eq_or k i with h1 | h2
    · rw [hw_eq, h1]; omega
    · have : 0 ≤ w i := mem_wordBlocks.1 hi
      rw [hw_eq, h2] at this; omega
  have hneg_val : ∀ j ∈ wordNeg w, (w j).natAbs = k := fun j hj => by
    have hw_eq : w j = sqrtTwoWord k (balancedLength k d) j := rfl
    rcases sqrtTwoWord_eq_or k j with h1 | h2
    · have : w j < 0 := mem_wordBlocks.1 hj
      rw [hw_eq, h1] at this; omega
    · rw [hw_eq, h2]; simp
  have hneg_off : ∀ j ∈ wordNeg w, negOffset w j = ((wordNeg w).filter (· < j)).card * k := by
    intro j _
    rw [negOffset_eq_sum]
    have hcongr : ∑ j' ∈ (wordNeg w).filter (· < j), (w j').natAbs =
        ∑ _j' ∈ (wordNeg w).filter (· < j), k :=
      Finset.sum_congr rfl fun j' hj' => hneg_val j' (Finset.mem_filter.1 hj').1
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  let idxOf (j : Fin (balancedLength k d)) : ℕ := ((wordNeg w).filter (· < j)).card
  have hinj : Set.InjOn idxOf (wordNeg w : Set (Fin (balancedLength k d))) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hssub : (wordNeg w).filter (· < j₁) ⊂ (wordNeg w).filter (· < j₂) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 hx).1, lt_trans (Finset.mem_filter.1 hx).2 hlt⟩, fun h => ?_⟩
        have h1 : j₁ ∈ (wordNeg w).filter (· < j₂) := Finset.mem_filter.2 ⟨hj₁, hlt⟩
        rw [← h] at h1
        exact lt_irrefl j₁ (Finset.mem_filter.1 h1).2
      have := Finset.card_lt_card hssub
      dsimp [idxOf] at hEq; omega
    · have hssub : (wordNeg w).filter (· < j₂) ⊂ (wordNeg w).filter (· < j₁) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 hx).1, lt_trans (Finset.mem_filter.1 hx).2 hgt⟩, fun h => ?_⟩
        have h2 : j₂ ∈ (wordNeg w).filter (· < j₁) := Finset.mem_filter.2 ⟨hj₂, hgt⟩
        rw [← h] at h2
        exact lt_irrefl j₂ (Finset.mem_filter.1 h2).2
      have := Finset.card_lt_card hssub
      dsimp [idxOf] at hEq; omega
  let S := (wordNeg w).filter fun j => (posIndexSet w i ∩ negIndexSet w j).Nonempty
  have himg_sub : S.image idxOf ⊆ {posOffset w i / k, posOffset w i / k + 1} := by
    intro r hr
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨hjN, ⟨t, ht⟩⟩ := Finset.mem_filter.1 hjS
    obtain ⟨htA, htB⟩ := Finset.mem_inter.1 ht
    rw [posIndexSet_eq_Ico, Finset.mem_Ico] at htA
    rw [negIndexSet_eq_Ico, Finset.mem_Ico, hneg_off j hjN, hneg_val j hjN] at htB
    have hdiv_t : t / k = idxOf j := by
      dsimp [idxOf]
      have h1 : idxOf j * k ≤ t := htB.1
      have h2 : t < (idxOf j + 1) * k := by linarith [htB.2]
      exact Nat.div_eq_of_lt_le h1 h2
    have hdiv_lo : posOffset w i / k ≤ t / k := Nat.div_le_div_right htA.1
    have hdiv_hi : t / k ≤ posOffset w i / k + 1 := by
      have ht_lt : t < (posOffset w i / k + 2) * k := by
        have hrem : posOffset w i < (posOffset w i / k + 1) * k := by
          have := Nat.div_add_mod (posOffset w i) k
          have := Nat.mod_lt (posOffset w i) (by omega : 0 < k)
          nlinarith
        nlinarith
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ht_lt)
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard_eq : S.card = (S.image idxOf).card :=
    (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
  rw [hcard_eq]
  exact (Finset.card_le_card himg_sub).trans (Finset.card_le_two)

/-! ### Degree-4 Subset-Sum Instance and Embedding of `ks_{w, α}` -/

/-- Index type for strictly increasing 4-tuples `i < j < k < l` in `Fin n`. -/
@[nolint defsWithUnderscore]
abbrev QuadIdx (n : ℕ) : Type :=
  {q : Fin n × Fin n × Fin n × Fin n // q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2}

/-- Variable index for `z_{i,j,k,l}` in the degree-4 instance on `Fintype.card (QuadIdx n) + n`
variables. -/
@[nolint defsWithUnderscore]
noncomputable def quadZVar (n : ℕ) (q : QuadIdx n) :
    Fin (Fintype.card (QuadIdx n) + n) :=
  ⟨(Fintype.equivFin (QuadIdx n) q).1, by
    have := (Fintype.equivFin (QuadIdx n) q).2; omega⟩

/-- Variable index for `x_i` in the degree-4 instance on `Fintype.card (QuadIdx n) + n`
variables. -/
@[nolint defsWithUnderscore]
noncomputable def quadXVar (n : ℕ) (i : Fin n) :
    Fin (Fintype.card (QuadIdx n) + n) :=
  ⟨Fintype.card (QuadIdx n) + i.1, by omega⟩

/-- The weighted degree-4 subset-sum hard polynomial (`paper.md:160, 515`):
`∑_{i < j < k < l} α_{i,j,k,l} z_{i,j,k,l} x_i x_j x_k x_l - β`. -/
@[nolint defsWithUnderscore]
noncomputable def quadHardPoly {F F' : Type*} [CommRing F] [CommRing F'] [Algebra F F'] {n : ℕ}
    (α : QuadIdx n → F) (β : F') : MvPolynomial (Fin (Fintype.card (QuadIdx n) + n)) F' :=
  (∑ q : QuadIdx n, MvPolynomial.C (algebraMap F F' (α q)) *
    X (quadZVar n q) * X (quadXVar n q.1.1) * X (quadXVar n q.1.2.1) *
    X (quadXVar n q.1.2.2.1) * X (quadXVar n q.1.2.2.2)) - MvPolynomial.C β

/-- The unit-coefficient degree-4 hard polynomial for characteristic `0` (`paper.md:378`). -/
@[nolint defsWithUnderscore]
noncomputable def quadHardPolyUnit {F : Type*} [CommRing F] {n : ℕ} (β : F) :
    MvPolynomial (Fin (Fintype.card (QuadIdx n) + n)) F :=
  quadHardPoly (F := F) (F' := F) (fun _ => 1) β

/-- `quadHardPoly α β` has no Boolean solution whenever `β ∉ range (algebraMap F F')`. -/
theorem hasNoBoolSolution_quadHardPoly {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : QuadIdx n → F) {β : F'} (hβ : β ∉ Set.range (algebraMap F F')) :
    HasNoBoolSolution ![quadHardPoly α β] := by
  have hmap : quadHardPoly α β =
      MvPolynomial.map (algebraMap F F')
        (∑ q : QuadIdx n, MvPolynomial.C (α q) *
          X (quadZVar n q) * X (quadXVar n q.1.1) * X (quadXVar n q.1.2.1) *
          X (quadXVar n q.1.2.2.1) * X (quadXVar n q.1.2.2.2)) - MvPolynomial.C β := by
    simp [quadHardPoly, map_sum, map_mul, map_C, map_X]
  rw [hmap]
  exact hasNoBoolSolution_sub_of_notMem_range _ hβ

/-- Sort 4 pairwise distinct elements of `Fin n` into a strictly increasing `QuadIdx n`. -/
private def sortQuad {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 4) : QuadIdx n :=
  let e := s.orderEmbOfFin hs
  ⟨(e 0, e 1, e 2, e 3),
    ⟨e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩⟩

private theorem sortQuad_toFinset {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 4) :
    let q := sortQuad s hs
    ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin n)) = s := by
  intro q
  set e := s.orderEmbOfFin hs
  have hsub : ({e 0, e 1, e 2, e 3} : Finset (Fin n)) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem s hs _
  have hcard : ({e 0, e 1, e 2, e 3} : Finset (Fin n)).card = 4 := by
    have hne : ∀ a b : Fin 4, a < b → e a ≠ e b := fun a b h => ne_of_lt (e.strictMono h)
    rw [Finset.card_insert_of_notMem (by
          simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]),
      Finset.card_insert_of_notMem (by simp [hne 1 2 (by decide), hne 1 3 (by decide)]),
      Finset.card_insert_of_notMem (by simp [hne 2 3 (by decide)]),
      Finset.card_singleton]
  change ({e 0, e 1, e 2, e 3} : Finset (Fin n)) = s
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hs, hcard])

private theorem quadIdx_ext_of_set_eq {n : ℕ} {q₁ q₂ : QuadIdx n}
    (hEq : ({q₁.1.1, q₁.1.2.1, q₁.1.2.2.1, q₁.1.2.2.2} : Finset (Fin n)) =
      {q₂.1.1, q₂.1.2.1, q₂.1.2.2.1, q₂.1.2.2.2}) : q₁ = q₂ := by
  rcases q₁ with ⟨⟨a₁, b₁, c₁, r₁⟩, hab₁, hbc₁, hcr₁⟩
  rcases q₂ with ⟨⟨a₂, b₂, c₂, r₂⟩, hab₂, hbc₂, hcr₂⟩
  have hmem : ∀ u, u ∈ ({a₁, b₁, c₁, r₁} : Finset (Fin n)) ↔
      u ∈ ({a₂, b₂, c₂, r₂} : Finset (Fin n)) := fun u => by simpa using congrArg (u ∈ ·) hEq
  have hlt1 : a₁.1 < b₁.1 ∧ b₁.1 < c₁.1 ∧ c₁.1 < r₁.1 := ⟨hab₁, hbc₁, hcr₁⟩
  have hlt2 : a₂.1 < b₂.1 ∧ b₂.1 < c₂.1 ∧ c₂.1 < r₂.1 := ⟨hab₂, hbc₂, hcr₂⟩
  have ha : a₁ = a₂ := by
    have h1 : a₁ ∈ ({a₂, b₂, c₂, r₂} : Finset (Fin n)) := (hmem a₁).1 (by simp)
    have h2 : a₂ ∈ ({a₁, b₁, c₁, r₁} : Finset (Fin n)) := (hmem a₂).2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hv1 : a₂.1 ≤ a₁.1 := by rcases h1 with rfl | rfl | rfl | rfl <;> omega
    have hv2 : a₁.1 ≤ a₂.1 := by rcases h2 with rfl | rfl | rfl | rfl <;> omega
    exact Fin.ext (by omega)
  subst ha
  have hb : b₁ = b₂ := by
    have h1 : b₁ ∈ ({a₁, b₂, c₂, r₂} : Finset (Fin n)) := (hmem b₁).1 (by simp)
    have h2 : b₂ ∈ ({a₁, b₁, c₁, r₁} : Finset (Fin n)) := (hmem b₂).2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hv1 : b₂.1 ≤ b₁.1 := by rcases h1 with rfl | rfl | rfl | rfl <;> omega
    have hv2 : b₁.1 ≤ b₂.1 := by rcases h2 with rfl | rfl | rfl | rfl <;> omega
    exact Fin.ext (by omega)
  subst hb
  have hc : c₁ = c₂ := by
    have h1 : c₁ ∈ ({a₁, b₁, c₂, r₂} : Finset (Fin n)) := (hmem c₁).1 (by simp)
    have h2 : c₂ ∈ ({a₁, b₁, c₁, r₁} : Finset (Fin n)) := (hmem c₂).2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hv1 : c₂.1 ≤ c₁.1 := by rcases h1 with rfl | rfl | rfl | rfl <;> omega
    have hv2 : c₁.1 ≤ c₂.1 := by rcases h2 with rfl | rfl | rfl | rfl <;> omega
    exact Fin.ext (by omega)
  subst hc
  have hr : r₁ = r₂ := by
    have h1 : r₁ ∈ ({a₁, b₁, c₁, r₂} : Finset (Fin n)) := (hmem r₁).1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl <;> first | rfl | omega
  subst hr; rfl

private theorem rename_knapsackSum_expand {F F' : Type*} [CommRing F] [CommRing F']
    [Algebra F F'] {d' : ℕ} (w : Fin d' → ℤ) (α_w : Fin d' → F) :
    let e := Fintype.equivFin (WordVar w)
    let ovNeg (i : Fin d') :=
      (wordNeg w).filter fun j => (posIndexSet w i ∩ negIndexSet w j).Nonempty
    (∑ i ∈ wordPos w, MvPolynomial.C (algebraMap F F' (α_w i)) *
      ∑ σ : Fin (2 ^ (w i).natAbs),
        rename e (X ⟨i, σ⟩) * rename e (knapsackFactor w i σ)) =
    ∑ i ∈ wordPos w, ∑ σ : Fin (2 ^ (w i).natAbs),
      ∑ τ ∈ (Fintype.piFinset fun j : ovNeg i =>
        (Finset.univ : Finset (Fin (2 ^ (w j.1).natAbs))).filter
          (fun t => consistentBits w i j.1 σ t)),
        MvPolynomial.C (algebraMap F F' (α_w i)) * X (e ⟨i, σ⟩) *
          ∏ j : ovNeg i, X (e ⟨j.1, τ j⟩) := by
  classical
  intro e ovNeg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [knapsackFactor_eq_prod, map_prod, map_sum, rename_X]
  rw [← Finset.prod_coe_sort (ovNeg i), Finset.prod_univ_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => by ring

private theorem exists_quad_embedding_of_word {F F' : Type*} [CommRing F] [CommRing F']
    [Algebra F F'] {d' n : ℕ} (w : Fin d' → ℤ) (hw : IsBalancedWord w)
    (hov : ∀ i ∈ wordPos w,
      ((wordNeg w).filter fun j => (posIndexSet w i ∩ negIndexSet w j).Nonempty).card ≤ 2)
    (hn : Fintype.card (WordVar w) + 2 ≤ n)
    (α_w : Fin d' → F) (β : F') :
    let e := Fintype.equivFin (WordVar w)
    ∃ (α_q : QuadIdx n → F)
      (ρ : Fin (Fintype.card (QuadIdx n) + n) → Fin (Fintype.card (WordVar w)) ⊕ F'),
      (∀ q, α_q q = 1 ∨ ∃ i ∈ wordPos w, α_q q = α_w i) ∧
      (∀ v, (∃ u, ρ v = .inl u) ∨ ρ v = .inr 0 ∨ ρ v = .inr 1) ∧
      (∀ v₁ v₂ u, ρ v₁ = .inl u → ρ v₂ = .inl u → v₁ = v₂) ∧
      aeval (fun v => (ρ v).elim X MvPolynomial.C) (quadHardPoly α_q β) =
        rename e (knapsackPolyWeighted w (fun i => algebraMap F F' (α_w i)) β) := by
  classical
  let e := Fintype.equivFin (WordVar w)
  let M := Fintype.card (WordVar w)
  have hMn : M + 2 ≤ n := hn
  let d1 : Fin n := ⟨M, by omega⟩
  let d2 : Fin n := ⟨M + 1, by omega⟩
  let toX (v : WordVar w) : Fin n := ⟨(e v).1, by have := (e v).2; omega⟩
  have htoX_inj : Function.Injective toX := fun v₁ v₂ h =>
    e.injective (Fin.ext (by simpa [toX] using congrArg Fin.val h))
  have htoX_ne_d1 : ∀ v, toX v ≠ d1 := fun v h => by
    have h1 : (e v).1 = M := by simpa [toX, d1] using congrArg Fin.val h
    have := (e v).2; omega
  have htoX_ne_d2 : ∀ v, toX v ≠ d2 := fun v h => by
    have h1 : (e v).1 = M + 1 := by simpa [toX, d2] using congrArg Fin.val h
    have := (e v).2; omega
  have hd1_ne_d2 : d1 ≠ d2 := fun h => by
    have h1 : M = M + 1 := by simpa [d1, d2] using congrArg Fin.val h
    omega
  -- For each `q : QuadIdx n`, let `S(q) = {q.1, q.2.1, q.2.2.1, q.2.2.2}` (size 4).
  let qSet (q : QuadIdx n) : Finset (Fin n) := {q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2}
  -- Active 4-tuples correspond to monomials of `ks_{w, α}`:
  -- For each `i ∈ P_w`, its overlapping negative blocks `N(i)` have cardinality `1` or `2`.
  let ovNeg (i : Fin d') : Finset (Fin d') :=
    (wordNeg w).filter fun j => (posIndexSet w i ∩ negIndexSet w j).Nonempty
  have hov_bounds : ∀ i ∈ wordPos w, 1 ≤ (ovNeg i).card ∧ (ovNeg i).card ≤ 2 := fun i hi =>
    ⟨Finset.card_pos.2 (by
      obtain ⟨j, hjN, hne⟩ := hw.pos_witness i hi
      exact ⟨j, Finset.mem_filter.2 ⟨hjN, hne⟩⟩),
     hov i hi⟩
  -- For each `i ∈ P_w`, `σ`, and consistent assignment `τ : ovNeg i → WordVar w`, build a 4-set
  -- in `Fin n` by taking `{toX ⟨i, σ⟩} ∪ {toX (τ j) | j ∈ ovNeg i} ∪ ({d1, d2} or {d1})`!
  let isActive (q : QuadIdx n) : Prop :=
    ∃ (i : Fin d') (_hi : i ∈ wordPos w) (σ : Fin (2 ^ (w i).natAbs))
      (τ : ∀ j ∈ ovNeg i, Fin (2 ^ (w j).natAbs)),
      (∀ j (hj : j ∈ ovNeg i), consistentBits w i j σ (τ j hj)) ∧
      qSet q =
        insert (toX ⟨i, σ⟩)
          ((ovNeg i).attach.image (fun j => toX ⟨j.1, τ j.1 j.2⟩) ∪
            if (ovNeg i).card = 1 then {d1, d2} else {d1})
  -- Notice: if `q` is active, `i ∈ wordPos w` is UNIQUELY determined by `q` (it is the unique
  -- positive-block element in `qSet q`)!
  have huniq_pos : ∀ (q : QuadIdx n)
      (i₁ : Fin d') (hi₁ : i₁ ∈ wordPos w) (σ₁ : Fin (2 ^ (w i₁).natAbs))
      (τ₁ : ∀ j ∈ ovNeg i₁, Fin (2 ^ (w j).natAbs))
      (i₂ : Fin d') (hi₂ : i₂ ∈ wordPos w) (σ₂ : Fin (2 ^ (w i₂).natAbs))
      (τ₂ : ∀ j ∈ ovNeg i₂, Fin (2 ^ (w j).natAbs)),
      qSet q = insert (toX ⟨i₁, σ₁⟩)
        ((ovNeg i₁).attach.image (fun j => toX ⟨j.1, τ₁ j.1 j.2⟩) ∪
          if (ovNeg i₁).card = 1 then {d1, d2} else {d1}) →
      qSet q = insert (toX ⟨i₂, σ₂⟩)
        ((ovNeg i₂).attach.image (fun j => toX ⟨j.1, τ₂ j.1 j.2⟩) ∪
          if (ovNeg i₂).card = 1 then {d1, d2} else {d1}) →
      (⟨i₁, σ₁⟩ : WordVar w) = ⟨i₂, σ₂⟩ := by
    intro q i₁ hi₁ σ₁ τ₁ i₂ hi₂ σ₂ τ₂ h1 h2
    have hmem : toX ⟨i₁, σ₁⟩ ∈ qSet q := by rw [h1]; exact Finset.mem_insert_self _ _
    rw [h2, Finset.mem_insert] at hmem
    rcases hmem with hEq | hrest
    · exact htoX_inj hEq
    · rw [Finset.mem_union] at hrest
      rcases hrest with himg | hdum
      · obtain ⟨⟨j, hj⟩, _, hEq⟩ := Finset.mem_image.1 himg
        have hveq : (⟨j, τ₂ j hj⟩ : WordVar w) = ⟨i₁, σ₁⟩ := htoX_inj hEq
        have hjN : j ∈ wordNeg w := (Finset.mem_filter.1 hj).1
        have hji : j = i₁ := congrArg Sigma.fst hveq
        rw [hji, ← compl_wordPos, Finset.mem_compl] at hjN
        exact absurd hi₁ hjN
      · split_ifs at hdum
        · rcases Finset.mem_insert.1 hdum with h | h
          · exact absurd h (htoX_ne_d1 _)
          · exact absurd (Finset.mem_singleton.1 h) (htoX_ne_d2 _)
        · exact absurd (Finset.mem_singleton.1 hdum) (htoX_ne_d1 _)
  -- Define `α_q`: if `q` is active with unique witness `i`, set `α_q q = α_w i`; else `1`.
  let α_q : QuadIdx n → F := fun q =>
    if h : isActive q then α_w (Classical.choose h) else 1
  -- Define `ρ`: active `z_q ↦ 1`, inactive `z_q ↦ 0`; `x_{toX v} ↦ e v`; `x_{d1}, x_{d2} ↦ 1`;
  -- all other `x_r ↦ 0`.
  let ρ : Fin (Fintype.card (QuadIdx n) + n) → Fin M ⊕ F' := fun v =>
    if h1 : v.1 < Fintype.card (QuadIdx n) then
      let q := (Fintype.equivFin (QuadIdx n)).symm ⟨v.1, h1⟩
      if isActive q then .inr 1 else .inr 0
    else
      let r := v.1 - Fintype.card (QuadIdx n)
      if h2 : r < M then .inl ⟨r, h2⟩
      else if r = M ∨ r = M + 1 then .inr 1
      else .inr 0
  refine ⟨α_q, ρ, ?_, ?_, ?_, ?_⟩
  · intro q
    dsimp [α_q]
    split_ifs with h
    · exact Or.inr ⟨Classical.choose h, (Classical.choose_spec h).1, rfl⟩
    · exact Or.inl rfl
  · intro v
    dsimp [ρ]
    split_ifs <;> simp
  · intro v₁ v₂ u h₁ h₂
    dsimp only [ρ] at h₁ h₂
    split_ifs at h₁
    split_ifs at h₂
    have hval := congrArg Fin.val (Sum.inl.inj (h₁.trans h₂.symm))
    dsimp at hval
    exact Fin.ext (by omega)
  · -- Verify `aeval ... (quadHardPoly α_q β) = rename e (knapsackPolyWeighted w ... β)`.
    simp only [quadHardPoly, knapsackPolyWeighted_eq_sub, map_sub, map_sum, map_mul, aeval_C,
      algebraMap_eq, rename_C]
    congr 1
    -- Helper: evaluation of a single 4-tuple `q` under `ρ`.
    have hρZ : ∀ q : QuadIdx n,
        (ρ (quadZVar n q)).elim X MvPolynomial.C =
          if isActive q then (1 : MvPolynomial (Fin M) F') else 0 := by
      intro q
      have hlt : (quadZVar n q).1 < Fintype.card (QuadIdx n) := (Fintype.equivFin (QuadIdx n) q).2
      have hsymm : (Fintype.equivFin (QuadIdx n)).symm ⟨(quadZVar n q).1, hlt⟩ = q := by
        simp [quadZVar]
      simp only [ρ, hlt, ↓reduceDIte, hsymm]
      split_ifs <;> simp
    have hρX_toX : ∀ v : WordVar w,
        (ρ (quadXVar n (toX v))).elim X MvPolynomial.C = (X (e v) : MvPolynomial (Fin M) F') := by
      intro v
      have hge : ¬ (quadXVar n (toX v)).1 < Fintype.card (QuadIdx n) := by simp [quadXVar]
      have hsub : (quadXVar n (toX v)).1 - Fintype.card (QuadIdx n) = (e v).1 := by
        simp [quadXVar, toX]
      have hltM : (quadXVar n (toX v)).1 - Fintype.card (QuadIdx n) < M := by
        rw [hsub]; exact (e v).2
      simp only [ρ, hge, hltM, ↓reduceDIte, Sum.elim_inl]
      congr 1; apply Fin.ext; exact hsub
    have hρX_d1 : (ρ (quadXVar n d1)).elim X MvPolynomial.C = (1 : MvPolynomial (Fin M) F') := by
      have hge : ¬ (quadXVar n d1).1 < Fintype.card (QuadIdx n) := by simp [quadXVar]
      have hsub : (quadXVar n d1).1 - Fintype.card (QuadIdx n) = M := by simp [quadXVar, d1]
      simp [ρ, hge, hsub]
    have hρX_d2 : (ρ (quadXVar n d2)).elim X MvPolynomial.C = (1 : MvPolynomial (Fin M) F') := by
      have hge : ¬ (quadXVar n d2).1 < Fintype.card (QuadIdx n) := by simp [quadXVar]
      have hsub : (quadXVar n d2).1 - Fintype.card (QuadIdx n) = M + 1 := by simp [quadXVar, d2]
      simp [ρ, hge, hsub]
    -- Product of the 4 `x`-variables of `q` equals `∏ u ∈ qSet q, (ρ (quadXVar n u)).elim X C`.
    have hprod_qSet : ∀ q : QuadIdx n,
        (ρ (quadXVar n q.1.1)).elim X MvPolynomial.C *
        (ρ (quadXVar n q.1.2.1)).elim X MvPolynomial.C *
        (ρ (quadXVar n q.1.2.2.1)).elim X MvPolynomial.C *
        (ρ (quadXVar n q.1.2.2.2)).elim X MvPolynomial.C =
        ∏ u ∈ qSet q, (ρ (quadXVar n u)).elim X MvPolynomial.C := by
      intro q
      rcases q with ⟨⟨a, b, c, r⟩, hab, hbc, hcr⟩
      have hne1 : a ∉ ({b, c, r} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_lt hab, ne_of_lt (lt_trans hab hbc),
          ne_of_lt (lt_trans (lt_trans hab hbc) hcr)⟩
      have hne2 : b ∉ ({c, r} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_lt hbc, ne_of_lt (lt_trans hbc hcr)⟩
      have hne3 : c ∉ ({r} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]; exact ne_of_lt hcr
      simp only [qSet, Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_insert hne3,
        Finset.prod_singleton]
      ring
    -- Expand RHS `knapsackPolyWeighted` as a sum over all active tuples `(i, σ, τ)`!
    rw [rename_knapsackSum_expand (F := F) (F' := F') w α_w]
    -- On LHS, filter `q : QuadIdx n` to `isActive q` and biject with the triple `(i, σ, τ)`!
    have hlhs_filt : (∑ q : QuadIdx n,
        MvPolynomial.C (algebraMap F F' (α_q q)) *
          aeval (fun v => (ρ v).elim X MvPolynomial.C) (X (R := F') (quadZVar n q)) *
          aeval (fun v => (ρ v).elim X MvPolynomial.C) (X (R := F') (quadXVar n q.1.1)) *
          aeval (fun v => (ρ v).elim X MvPolynomial.C) (X (R := F') (quadXVar n q.1.2.1)) *
          aeval (fun v => (ρ v).elim X MvPolynomial.C) (X (R := F') (quadXVar n q.1.2.2.1)) *
          aeval (fun v => (ρ v).elim X MvPolynomial.C) (X (R := F') (quadXVar n q.1.2.2.2))) =
        ∑ q ∈ (Finset.univ : Finset (QuadIdx n)).filter isActive,
          MvPolynomial.C (algebraMap F F' (α_q q)) *
            ∏ u ∈ qSet q, (ρ (quadXVar n u)).elim X MvPolynomial.C := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [aeval_X, hρZ q]
      split_ifs with hact
      · rw [← hprod_qSet q]; ring
      · simp
    rw [hlhs_filt]
    -- Collapse the triple sum on RHS into a single `Finset` over sigma type `Tup`.
    let Tup := Σ (i : wordPos w) (σ : Fin (2 ^ (w i.1).natAbs)),
      ∀ j : ovNeg i.1, Fin (2 ^ (w j.1).natAbs)
    let tupSet : Finset Tup :=
      (Finset.univ : Finset (wordPos w)).sigma fun i =>
        (Finset.univ : Finset (Fin (2 ^ (w i.1).natAbs))).sigma fun σ =>
          Fintype.piFinset fun j : ovNeg i.1 =>
            (Finset.univ : Finset (Fin (2 ^ (w j.1).natAbs))).filter
              (fun t => consistentBits w i.1 j.1 σ t)
    have hrhs_sigma : (∑ i ∈ wordPos w, ∑ σ : Fin (2 ^ (w i).natAbs),
        ∑ τ ∈ (Fintype.piFinset fun j : ovNeg i =>
          (Finset.univ : Finset (Fin (2 ^ (w j.1).natAbs))).filter
            (fun t => consistentBits w i j.1 σ t)),
          MvPolynomial.C (algebraMap F F' (α_w i)) * X (e ⟨i, σ⟩) *
            ∏ j : ovNeg i, X (e ⟨j.1, τ j⟩)) =
        ∑ x ∈ tupSet,
          MvPolynomial.C (algebraMap F F' (α_w x.1.1)) * X (e ⟨x.1.1, x.2.1⟩) *
            ∏ j : ovNeg x.1.1, X (e ⟨j.1, x.2.2 j⟩) := by
      rw [Finset.sum_sigma, ← Finset.sum_coe_sort (wordPos w)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_sigma]
    rw [hrhs_sigma]
    -- Build the exact 4-element `Finset (Fin n)` for each `x ∈ tupSet`.
    let mkSet (x : Tup) : Finset (Fin n) :=
      insert (toX ⟨x.1.1, x.2.1⟩)
        ((ovNeg x.1.1).attach.image (fun j => toX ⟨j.1, x.2.2 j⟩) ∪
          if (ovNeg x.1.1).card = 1 then {d1, d2} else {d1})
    have hinj_j : ∀ x : Tup, Set.InjOn (fun j : ovNeg x.1.1 => toX ⟨j.1, x.2.2 j⟩)
        ((ovNeg x.1.1).attach : Set (ovNeg x.1.1)) := fun _ _ _ _ _ hEq =>
      Subtype.ext (congrArg Sigma.fst (htoX_inj hEq))
    have hdisj1 : ∀ x : Tup, Disjoint ((ovNeg x.1.1).attach.image (fun j => toX ⟨j.1, x.2.2 j⟩))
        (if (ovNeg x.1.1).card = 1 then ({d1, d2} : Finset (Fin n)) else {d1}) := fun x => by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hu1
      split_ifs at hu2
      · rcases Finset.mem_insert.1 hu2 with h | h
        · exact htoX_ne_d1 _ h
        · exact htoX_ne_d2 _ (Finset.mem_singleton.1 h)
      · exact htoX_ne_d1 _ (Finset.mem_singleton.1 hu2)
    have hnot_in : ∀ x : Tup, toX ⟨x.1.1, x.2.1⟩ ∉
        ((ovNeg x.1.1).attach.image (fun j => toX ⟨j.1, x.2.2 j⟩) ∪
          if (ovNeg x.1.1).card = 1 then ({d1, d2} : Finset (Fin n)) else {d1}) := fun x => by
      rw [Finset.mem_union]; rintro (himg | hdum)
      · obtain ⟨j, _, hEq⟩ := Finset.mem_image.1 himg
        have hji : j.1 = x.1.1 := congrArg Sigma.fst (htoX_inj hEq)
        have hjN : j.1 ∈ wordNeg w := (Finset.mem_filter.1 j.2).1
        rw [hji, ← compl_wordPos, Finset.mem_compl] at hjN
        exact hjN x.1.2
      · split_ifs at hdum
        · rcases Finset.mem_insert.1 hdum with h | h
          · exact htoX_ne_d1 _ h
          · exact htoX_ne_d2 _ (Finset.mem_singleton.1 h)
        · exact htoX_ne_d1 _ (Finset.mem_singleton.1 hdum)
    have hmkSet_card : ∀ x : Tup, (mkSet x).card = 4 := fun x => by
      obtain ⟨h1, h2⟩ := hov_bounds x.1.1 x.1.2
      dsimp only [mkSet]
      rw [Finset.card_insert_of_notMem (hnot_in x),
        Finset.card_union_of_disjoint (hdisj1 x),
        Finset.card_image_of_injOn (hinj_j x), Finset.card_attach]
      split_ifs with hc1
      · rw [Finset.card_pair hd1_ne_d2, hc1]
      · rw [Finset.card_singleton]; omega
    -- Biject `x ∈ tupSet` with `q ∈ univ.filter isActive` via `x ↦ sortQuad (mkSet x) (hmkSet_card
    -- x)`!
    refine (Finset.sum_bij (fun x _ => sortQuad (mkSet x) (hmkSet_card x)) ?_ ?_ ?_ ?_).symm
    · intro x hx
      refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
      obtain ⟨_, hτ⟩ := Finset.mem_sigma.1 hx
      obtain ⟨_, hτ'⟩ := Finset.mem_sigma.1 hτ
      refine ⟨x.1.1, x.1.2, x.2.1, fun j hj => x.2.2 ⟨j, hj⟩, fun j hj => ?_,
        sortQuad_toFinset (mkSet x) (hmkSet_card x)⟩
      exact (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hτ' ⟨j, hj⟩)).2
    · intro x₁ _ x₂ _ hEq
      have hset : mkSet x₁ = mkSet x₂ := by
        have := congrArg qSet hEq
        dsimp only [qSet] at this
        rwa [sortQuad_toFinset, sortQuad_toFinset] at this
      have hpos_eq : (⟨x₁.1.1, x₁.2.1⟩ : WordVar w) = ⟨x₂.1.1, x₂.2.1⟩ :=
        huniq_pos (sortQuad (mkSet x₁) (hmkSet_card x₁))
          x₁.1.1 x₁.1.2 x₁.2.1 (fun j hj => x₁.2.2 ⟨j, hj⟩)
          x₂.1.1 x₂.1.2 x₂.2.1 (fun j hj => x₂.2.2 ⟨j, hj⟩)
          (sortQuad_toFinset _ _) ((sortQuad_toFinset _ _).trans hset)
      rcases x₁ with ⟨⟨i₁, hi₁⟩, σ₁, τ₁⟩
      rcases x₂ with ⟨⟨i₂, hi₂⟩, σ₂, τ₂⟩
      dsimp at hpos_eq
      cases hpos_eq
      -- Now `i₁ = i₂` and `σ₁ = σ₂`; show `τ₁ = τ₂`!
      congr 1; congr 1
      funext j
      have hmem : toX ⟨j.1, τ₁ j⟩ ∈ mkSet ⟨⟨i₁, hi₁⟩, σ₁, τ₂⟩ := by
        rw [← hset]
        dsimp only [mkSet]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨j, Finset.mem_attach _ _, rfl⟩))
      dsimp only [mkSet] at hmem
      rw [Finset.mem_insert] at hmem
      rcases hmem with hP | hrest
      · have hji : j.1 = i₁ := congrArg Sigma.fst (htoX_inj hP)
        have hjN : j.1 ∈ wordNeg w := (Finset.mem_filter.1 j.2).1
        rw [hji, ← compl_wordPos, Finset.mem_compl] at hjN
        exact absurd hi₁ hjN
      · rw [Finset.mem_union] at hrest
        rcases hrest with himg | hdum
        · obtain ⟨j', _, hEq'⟩ := Finset.mem_image.1 himg
          have hveq : (⟨j'.1, τ₂ j'⟩ : WordVar w) = ⟨j.1, τ₁ j⟩ := htoX_inj hEq'
          have hjeq : j' = j := Subtype.ext (congrArg Sigma.fst hveq)
          subst hjeq
          exact eq_of_heq (Sigma.ext_iff.1 hveq).2.symm
        · split_ifs at hdum
          · rcases Finset.mem_insert.1 hdum with h | h
            · exact absurd h (htoX_ne_d1 _)
            · exact absurd (Finset.mem_singleton.1 h) (htoX_ne_d2 _)
          · exact absurd (Finset.mem_singleton.1 hdum) (htoX_ne_d1 _)
    · intro q hq
      obtain ⟨i, hi, σ, τ, hcons, hqS⟩ := (Finset.mem_filter.1 hq).2
      let x : Tup := ⟨⟨i, hi⟩, σ, fun j => τ j.1 j.2⟩
      refine ⟨x, ?_, ?_⟩
      · refine Finset.mem_sigma.2 ⟨mem_univ _, Finset.mem_sigma.2 ⟨mem_univ _,
          Fintype.mem_piFinset.2 fun j => Finset.mem_filter.2 ⟨mem_univ _, hcons j.1 j.2⟩⟩⟩
      · -- Two `QuadIdx n` with the same 4-element `qSet` are equal!
        exact quadIdx_ext_of_set_eq ((sortQuad_toFinset (mkSet x) (hmkSet_card x)).trans hqS.symm)
    · intro x hx
      have hact : isActive (sortQuad (mkSet x) (hmkSet_card x)) := by
        obtain ⟨_, hτ⟩ := Finset.mem_sigma.1 hx
        obtain ⟨_, hτ'⟩ := Finset.mem_sigma.1 hτ
        exact ⟨x.1.1, x.1.2, x.2.1, fun j hj => x.2.2 ⟨j, hj⟩, fun j hj =>
          (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hτ' ⟨j, hj⟩)).2,
          sortQuad_toFinset (mkSet x) (hmkSet_card x)⟩
      -- Show `α_q (sortQuad ...) = α_w x.1.1`.
      have hαeq : α_q (sortQuad (mkSet x) (hmkSet_card x)) = α_w x.1.1 := by
        simp only [α_q, hact, ↓reduceDIte]
        obtain ⟨hi', σ', τ', _, hS'⟩ := Classical.choose_spec hact
        have hv_eq := huniq_pos (sortQuad (mkSet x) (hmkSet_card x))
          (Classical.choose hact) hi' σ' τ'
          x.1.1 x.1.2 x.2.1 (fun j hj => x.2.2 ⟨j, hj⟩)
          hS' (sortQuad_toFinset _ _)
        exact congrArg α_w (congrArg Sigma.fst hv_eq)
      dsimp only [qSet]
      rw [hαeq, sortQuad_toFinset]
      have hdum1 : ∏ u ∈ (if (ovNeg x.1.1).card = 1 then ({d1, d2} : Finset (Fin n)) else {d1}),
          (ρ (quadXVar n u)).elim X MvPolynomial.C = 1 := by
        split_ifs
        · rw [Finset.prod_pair hd1_ne_d2, hρX_d1, hρX_d2, mul_one]
        · rw [Finset.prod_singleton, hρX_d1]
      dsimp only [mkSet]
      rw [Finset.prod_insert (hnot_in x), Finset.prod_union (hdisj1 x), hdum1, mul_one,
        Finset.prod_image (hinj_j x), hρX_toX]
      simp_rw [hρX_toX]
      rw [← mul_assoc]
      congr 1

/-- **0/1-substitution embedding of `ks_{w, α}` into `quadHardPoly`**:
for `k ≥ 2`, `w = balancedWord k d`, `n` with `Fintype.card (WordVar w) + 2 ≤ n`, and any
`α_w : Fin (balancedLength k d) → F`, there exist coefficients `α_q : QuadIdx n → F` (equal to `1`
everywhere if `α_w ≡ 1`) and a variable/constant substitution `ρ` taking values in
`WordVar w ⊕ {0, 1}` such that substituting `ρ` into `quadHardPoly α_q β` yields
`rename e (knapsackPolyWeighted w α_w β)`. -/
theorem exists_quad_embedding_of_balancedWord {F F' : Type*} [CommRing F] [CommRing F']
    [Algebra F F'] {k d n : ℕ} (hk : 2 ≤ k)
    (hn : Fintype.card (WordVar (balancedWord k d)) + 2 ≤ n)
    (α_w : Fin (balancedLength k d) → F) (β : F') :
    let w := balancedWord k d
    let e := Fintype.equivFin (WordVar w)
    ∃ (α_q : QuadIdx n → F)
      (ρ : Fin (Fintype.card (QuadIdx n) + n) → Fin (Fintype.card (WordVar w)) ⊕ F'),
      (∀ q, α_q q = 1 ∨ ∃ i ∈ wordPos w, α_q q = α_w i) ∧
      (∀ v, (∃ u, ρ v = .inl u) ∨ ρ v = .inr 0 ∨ ρ v = .inr 1) ∧
      (∀ v₁ v₂ u, ρ v₁ = .inl u → ρ v₂ = .inl u → v₁ = v₂) ∧
      aeval (fun v => (ρ v).elim X MvPolynomial.C) (quadHardPoly α_q β) =
        rename e (knapsackPolyWeighted w (fun i => algebraMap F F' (α_w i)) β) :=
  exists_quad_embedding_of_word (balancedWord k d) (isBalancedWord_balancedWord (d := d) hk).1
    (fun i hi => card_overlapping_neg_le_two hk i hi) hn α_w β

/-! ### Non-Asymptotic Bridge: Lemma 22 + Theorem 21 (Forbes) + LST Claim 16 -/

/-- Explicit non-asymptotic constant-depth formula lower bound for any polynomial `f` whose
restriction to `WordVar (balancedWord k d)` equals the multilinear inverse of `ks_{w, α}` with
relative rank `2 ^ (-|∑ w| / 2)`. -/
theorem two_rpow_le_formula_of_wordInv {F' : Type*} [Field F'] {k d Δ : ℕ}
    (hk : 10 * (balancedLength k d) ≤ k) (hΔ : 1 ≤ Δ)
    {Φ : SPFormula F' (Fintype.card (WordVar (balancedWord k d)))} (hΦΔ : Φ.productDepth ≤ Δ)
    (hrel : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
      relRank (fun v => ((Fintype.equivFin (WordVar (balancedWord k d))).symm v).1)
        (wordPos (balancedWord k d)) (wordNeg (balancedWord k d)) Φ.polynomial) :
    (2 : ℝ) ^ ((k : ℝ) * (((balancedLength k d : ℕ) : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      (SPFormula.smCost (balancedLength k d) : ℝ) ^ Δ * Φ.nodeCount := by
  classical
  let d' := balancedLength k d
  let w := balancedWord k d
  let e := Fintype.equivFin (WordVar w)
  let blk : Fin (Fintype.card (WordVar w)) → Fin d' := fun v => (e.symm v).1
  obtain ⟨G, hGsm, hGpoly, hGΔ, hGnodes⟩ :=
    theorem_21_forbes_setMultilinear_projection_formula blk Φ hΦΔ
  have hblk_card : ∀ i : Fin d', Fintype.card {v : Fin (Fintype.card (WordVar w)) // blk v = i} =
      2 ^ (w i).natAbs := fun i =>
    (Fintype.card_congr
      ({ toFun := fun v =>
          ⟨(e.symm v.1).2.1,
            Nat.lt_of_lt_of_eq (e.symm v.1).2.2 (congrArg (fun t => 2 ^ (w t).natAbs) v.2)⟩
         invFun := fun σ => ⟨e ⟨i, σ⟩, by simp [blk]⟩
         left_inv := fun ⟨v, hv⟩ => by
          apply Subtype.ext
          dsimp only
          apply e.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Sigma.ext hv.symm
            ((Fin.heq_ext_iff (congrArg (fun t => 2 ^ (w t).natAbs) hv.symm)).2 rfl)
         right_inv := fun σ => by
          apply Fin.ext
          dsimp only
          rw [Equiv.symm_apply_apply] } :
        {v : Fin (Fintype.card (WordVar w)) // blk v = i} ≃ Fin (2 ^ (w i).natAbs))).trans
      (Fintype.card_fin _)
  -- `relMatrix blk (wordPos w) (wordNeg w)` is unchanged by `smProj blk univ`!
  have hrel_eq : relRank blk (wordPos w) (wordNeg w) G.polynomial =
      relRank blk (wordPos w) (wordNeg w) Φ.polynomial := by
    have hmat : relMatrix blk (wordPos w) (wordNeg w) G.polynomial =
        relMatrix blk (wordPos w) (wordNeg w) Φ.polynomial := by
      rw [hGpoly]
      ext r c
      rw [relMatrix_apply, relMatrix_apply]
      have hmem : blockMonomial blk (wordPos w) r + blockMonomial blk (wordNeg w) c ∈
          Set.range (blockMonomial blk Finset.univ) := by
        rw [add_mem_range_blockMonomial_iff]
        refine ⟨wordPos w, Finset.mem_powerset.2 (Finset.subset_univ _), ⟨r, rfl⟩, ?_⟩
        have hsdiff : Finset.univ \ wordPos w = wordNeg w := by
          rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, compl_wordPos]
        rw [hsdiff]; exact ⟨c, rfl⟩
      exact coeff_smProj_of_mem hmem
    rw [relRank, relRank, hmat]
  have hup := hGsm.relRank_polynomial_le_univ hblk_card hk (sqrtTwoWord_eq_or k)
    (by omega : 1 ≤ 2 * Δ) hGΔ
  rw [hrel_eq] at hup
  have hcomb := hrel.trans hup
  have h4 : (2 : ℝ) ^ (2 * Δ) = (4 : ℝ) ^ Δ := by norm_num [pow_mul]
  rw [show (2 : ℝ) ^ (2 * Δ : ℕ) = (4 : ℝ) ^ Δ by exact_mod_cast h4] at hcomb
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (Real.rpow_pos_of_pos h2pos ((k : ℝ) * (d' : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 20)).le
  rw [← Real.rpow_add h2pos, mul_assoc, ← Real.rpow_add h2pos, neg_add_cancel, Real.rpow_zero,
    mul_one] at hmul
  have hexp : -(k : ℝ) / 2 + (k : ℝ) * (d' : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 20 =
      (k : ℝ) * ((d' : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 20 - 1 / 2) := by ring
  rw [hexp] at hmul
  exact hmul.trans (by exact_mod_cast hGnodes)

/-- Explicit non-asymptotic constant-depth formula lower bound for `quadHardPoly` from a good
word-knapsack instance. -/
private theorem two_rpow_le_formula_of_quad_good {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {k d Δ n : ℕ} (hk : 2 ≤ k) (hkd : 10 * (balancedLength k d) ≤ k) (hΔ : 1 ≤ Δ)
    (hn : Fintype.card (WordVar (balancedWord k d)) + 2 ≤ n)
    (α_w : Fin (balancedLength k d) → F) (β : F')
    (hrank_w : ∀ f : MvPolynomial (WordVar (balancedWord k d)) F', IsMultilinear f →
      (∀ x : WordVar (balancedWord k d) → Bool,
        MvPolynomial.eval (bitPoint x) f =
          (MvPolynomial.eval (bitPoint x)
            (knapsackPolyWeighted (balancedWord k d) (fun i => algebraMap F F' (α_w i)) β))⁻¹) →
      relRank (Sigma.fst : WordVar (balancedWord k d) → Fin (balancedLength k d))
        (wordPos (balancedWord k d)) (wordNeg (balancedWord k d)) f =
        (2 : ℝ) ^ (-(|∑ i, (balancedWord k d i : ℝ)| / 2))) :
    ∃ α_q : QuadIdx n → F,
      (∀ q, α_q q = 1 ∨ ∃ i ∈ wordPos (balancedWord k d), α_q q = α_w i) ∧
      ∀ Φ : SPFormula F' (Fintype.card (QuadIdx n) + n),
        Φ.productDepth ≤ Δ →
        IsMultilinear Φ.polynomial →
        (∀ x : BitString (Fintype.card (QuadIdx n) + n),
          MvPolynomial.eval (bitPoint x) Φ.polynomial =
            (MvPolynomial.eval (bitPoint x) (quadHardPoly α_q β))⁻¹) →
        (2 : ℝ) ^ ((k : ℝ) * (((balancedLength k d : ℕ) : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 -
          1 / 2)) ≤
          (SPFormula.smCost (balancedLength k d) : ℝ) ^ Δ * (Φ.nodeCount : ℝ) := by
  classical
  let d' := balancedLength k d
  let w := balancedWord k d
  let e := Fintype.equivFin (WordVar w)
  obtain ⟨α_q, ρ, hα_vals, hρ01, hρ_inj, hρ_eq⟩ :=
    exists_quad_embedding_of_balancedWord (F := F) (F' := F') hk hn α_w β
  refine ⟨α_q, hα_vals, fun Φ hΦΔ hΦml hΦinv => ?_⟩
  let Φw : SPFormula F' (Fintype.card (WordVar w)) :=
    SPFormula.substFormula (SPFormula.constInput ρ) Φ
  have hΦw_pd : Φw.productDepth ≤ Δ := by
    have h1 := SPFormula.productDepth_substFormula_le (G := SPFormula.constInput ρ) (B := 0)
      (fun v => by rcases hρv : ρ v with a | b <;> simp [SPFormula.constInput, hρv]) Φ
    exact h1.trans hΦΔ
  have hΦw_nodes : Φw.nodeCount ≤ Φ.nodeCount := by
    have h1 := SPFormula.nodeCount_substFormula_le (G := SPFormula.constInput ρ) (S := 1)
      (fun v => by rcases hρv : ρ v with a | b <;> simp [SPFormula.constInput, hρv]) le_rfl Φ
    simpa using h1
  have hΦw_poly : Φw.polynomial = aeval (fun v => (ρ v).elim X MvPolynomial.C) Φ.polynomial := by
    rw [SPFormula.polynomial_substFormula]
    simp only [SPFormula.polynomial_constInput]
  have hΦw_ml : IsMultilinear Φw.polynomial := by
    intro u
    rw [hΦw_poly, as_sum Φ.polynomial, map_sum]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    rw [aeval_monomial, algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    have hprod : (∏ v ∈ m.support,
      ((ρ v).elim X MvPolynomial.C : MvPolynomial _ F') ^ m v).degreeOf u ≤
        ∑ v ∈ m.support, (((ρ v).elim X MvPolynomial.C : MvPolynomial _ F') ^ m v).degreeOf u := by
      induction m.support using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add_left ih _)
    refine hprod.trans ?_
    have hterm_le : ∀ v ∈ m.support,
        (((ρ v).elim X MvPolynomial.C : MvPolynomial _ F') ^ m v).degreeOf u ≤
          if ρ v = .inl u then 1 else 0 := fun v _ => by
      have hmv : m v ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support v hm).trans (hΦml v)
      refine (degreeOf_pow_le _ _ _).trans ?_
      cases hρv : ρ v with
      | inl u' =>
        simp only [Sum.elim_inl, degreeOf_X, Sum.inl.injEq]
        by_cases hEq : u' = u
        · subst hEq; simp [hmv]
        · simp [hEq, Ne.symm hEq]
      | inr a => simp
    calc _ ≤ ∑ v ∈ m.support, (if ρ v = .inl u then 1 else 0) := Finset.sum_le_sum hterm_le
      _ = (m.support.filter fun v => ρ v = .inl u).card := by simp
      _ ≤ 1 := Finset.card_le_one.2 fun v₁ hv₁ v₂ hv₂ =>
          hρ_inj v₁ v₂ u (Finset.mem_filter.1 hv₁).2 (Finset.mem_filter.1 hv₂).2
  let fw : MvPolynomial (WordVar w) F' := rename e.symm Φw.polynomial
  have hfw_ml : IsMultilinear fw := isMultilinear_rename_of_injective e.symm.injective hΦw_ml
  have hfw_inv : ∀ x : WordVar w → Bool,
      MvPolynomial.eval (bitPoint x) fw =
        (MvPolynomial.eval (bitPoint x)
          (knapsackPolyWeighted w (fun i => algebraMap F F' (α_w i)) β))⁻¹ := by
    intro x
    let x' : BitString (Fintype.card (QuadIdx n) + n) := fun v =>
      match ρ v with
      | .inl u => x (e.symm u)
      | .inr a => decide (a = 1)
    have hρ_ev : ∀ v, MvPolynomial.eval (bitPoint (x ∘ e.symm)) ((ρ v).elim X MvPolynomial.C) =
        bitPoint x' v := fun v => by
      rcases hρ01 v with ⟨u, hu⟩ | h0 | h1
      · simp [hu, x', bitPoint]
      · simp [h0, x', bitPoint, bitVal]
      · simp [h1, x', bitPoint, bitVal]
    have hfw_ev : MvPolynomial.eval (bitPoint x) fw =
      MvPolynomial.eval (bitPoint x') Φ.polynomial := by
      rw [eval_rename, hΦw_poly, eval_aeval_eq]
      change eval₂ (RingHom.id F') _ _ = eval₂ (RingHom.id F') _ _
      congr 1; funext v
      simpa [Function.comp_def, bitPoint] using hρ_ev v
    have hks_ev : MvPolynomial.eval (bitPoint x)
        (knapsackPolyWeighted w (fun i => algebraMap F F' (α_w i)) β) =
        MvPolynomial.eval (bitPoint x') (quadHardPoly α_q β) := by
      have hren : MvPolynomial.eval (bitPoint (x ∘ e.symm))
          (rename e (knapsackPolyWeighted w (fun i => algebraMap F F' (α_w i)) β)) =
          MvPolynomial.eval (bitPoint x)
            (knapsackPolyWeighted w (fun i => algebraMap F F' (α_w i)) β) := by
        rw [eval_rename]
        exact congrArg (fun g => MvPolynomial.eval g _) (funext fun v => by simp [bitPoint])
      rw [← hren, ← hρ_eq, eval_aeval_eq]
      change eval₂ (RingHom.id F') _ _ = eval₂ (RingHom.id F') _ _
      congr 1; exact funext hρ_ev
    rw [hfw_ev, hks_ev, hΦinv x']
  have hrel_fw := hrank_w fw hfw_ml hfw_inv
  have hrel_Φw : relRank (fun v => (e.symm v).1) (wordPos w) (wordNeg w) Φw.polynomial =
      relRank (Sigma.fst : WordVar w → Fin d') (wordPos w) (wordNeg w) fw := by
    have h1 := relRank_rename (K := F') (blk := fun v => (e.symm v).1) (blk' := Sigma.fst)
      e.symm (fun _ => rfl) (wordPos w) (wordNeg w) Φw.polynomial
    exact h1.symm
  have hsum_le : |∑ i : Fin d', (w i : ℝ)| ≤ (k : ℝ) := by
    have h1 : (∑ i : Fin d', w i).natAbs ≤ k := natAbs_sum_sqrtTwoWord_le k d'
    have h2 : |((∑ i : Fin d', w i : ℤ) : ℝ)| = (((∑ i : Fin d', w i).natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [Int.cast_sum] at h2
    rw [h2]; exact_mod_cast h1
  have hrel_ge : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
      relRank (fun v => (e.symm v).1) (wordPos w) (wordNeg w) Φw.polynomial := by
    rw [hrel_Φw, hrel_fw]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    linarith
  have hbound := two_rpow_le_formula_of_wordInv hkd hΔ hΦw_pd hrel_ge
  refine hbound.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast hΦw_nodes

/-! ### Parameter Selection and Asymptotic Helper -/

/-- For `n` with `300 ≤ Nat.log 2 n`, setting `d = Nat.log 2 n / 30` and `k = 11 * d` satisfies all
size, LST, and field-size constraints for `balancedWord k d`. -/
private theorem word_params_valid {n : ℕ} (hn : 300 ≤ Nat.log 2 n) :
    let d := Nat.log 2 n / 30
    let k := 11 * d
    let w := balancedWord k d
    2 ≤ k ∧ 2 ≤ d ∧ 10 * balancedLength k d ≤ k ∧
    Fintype.card (WordVar w) + 2 ≤ n ∧
    (wordNeg w).card + (∑ j ∈ wordNeg w, (w j).natAbs) + (wordPos w).card ≤
      (Nat.log 2 n) ^ 2 := by
  intro d k w
  have hd10 : 10 ≤ d := by dsimp [d]; omega
  obtain ⟨hd_lo, hd_hi⟩ := balancedLength_bounds k d
  have hkd : 10 * balancedLength k d ≤ k := by have hk_eq : k = 11 * d := rfl; omega
  have hcardW : Fintype.card (WordVar w) ≤ (d + 1) * 2 ^ k := by
    rw [Fintype.card_sigma]
    calc ∑ i : Fin (balancedLength k d), Fintype.card (Fin (2 ^ (w i).natAbs))
        ≤ ∑ _i : Fin (balancedLength k d), 2 ^ k := Finset.sum_le_sum fun i _ => by
          rw [Fintype.card_fin]
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hw_eq : w i = sqrtTwoWord k (balancedLength k d) i := rfl
          rcases sqrtTwoWord_eq_or k i with h1 | h2
          · rw [hw_eq, h1]; have := (floor_div_sqrt_two_bounds (by omega : 2 ≤ k)).2
            have := (floor_div_sqrt_two_bounds (by omega : 2 ≤ k)).1
            omega
          · rw [hw_eq, h2]; simp
      _ = balancedLength k d * 2 ^ k := by simp
      _ ≤ (d + 1) * 2 ^ k := Nat.mul_le_mul_right _ hd_hi
  have hd_pow : d + 3 ≤ 2 ^ d := by
    have hpow : ∀ m, 4 ≤ m → m + 3 ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases h4 : 4 ≤ m
        · have := ih h4; rw [pow_succ]; omega
        · have : m = 3 := by omega
          subst this; norm_num
    exact hpow d (by omega)
  have hW_le_n : Fintype.card (WordVar w) + 2 ≤ n := by
    have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by
      intro h0; subst h0; simp at hn)
    have h1 : (d + 1) * 2 ^ k + 2 ≤ (d + 3) * 2 ^ k := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith
    have h2 : (d + 3) * 2 ^ k ≤ 2 ^ (12 * d) := by
      calc (d + 3) * 2 ^ k ≤ 2 ^ d * 2 ^ (11 * d) := Nat.mul_le_mul_right _ hd_pow
        _ = 2 ^ (d + 11 * d) := (pow_add 2 d (11 * d)).symm
        _ = 2 ^ (12 * d) := by ring_nf
    have h3 : 2 ^ (12 * d) ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [d]; omega)
    omega
  have hfield : (wordNeg w).card + (∑ j ∈ wordNeg w, (w j).natAbs) + (wordPos w).card ≤
      (Nat.log 2 n) ^ 2 := by
    have hPN : (wordPos w).card + (wordNeg w).card = balancedLength k d := by
      rw [← compl_wordPos, Finset.card_add_card_compl, Fintype.card_fin]
    have hNsum : ∑ j ∈ wordNeg w, (w j).natAbs ≤ balancedLength k d * k := by
      calc ∑ j ∈ wordNeg w, (w j).natAbs ≤ ∑ _j ∈ wordNeg w, k := Finset.sum_le_sum fun j hj => by
            have hw_eq : w j = sqrtTwoWord k (balancedLength k d) j := rfl
            rcases sqrtTwoWord_eq_or k j with h1 | h2
            · have hwlt : w j < 0 := mem_wordBlocks.1 hj
              have hfl1 := (floor_div_sqrt_two_bounds (by omega : 2 ≤ k)).1
              rw [hw_eq, h1] at hwlt; omega
            · rw [hw_eq, h2]; simp
        _ = (wordNeg w).card * k := by simp
        _ ≤ balancedLength k d * k := Nat.mul_le_mul_right _
            ((Finset.card_le_univ _).trans (by simp))
    have htot : (wordNeg w).card + (∑ j ∈ wordNeg w, (w j).natAbs) + (wordPos w).card ≤
        (d + 1) * (11 * d + 1) := by
      have : balancedLength k d + balancedLength k d * k = balancedLength k d * (k + 1) := by ring
      have := Nat.mul_le_mul hd_hi (show k + 1 ≤ 11 * d + 1 from le_rfl)
      omega
    have hsq : (d + 1) * (11 * d + 1) ≤ (Nat.log 2 n) ^ 2 := by
      have h30 : 30 * d ≤ Nat.log 2 n := Nat.mul_div_le _ 30
      nlinarith
    omega
  exact ⟨by omega, by omega, hkd, hW_le_n, hfield⟩

/-- Translating `2 ^ (k * (d'^(1/(4^Δ-1))/20 - 1/2)) ≤ smCost d' ^ Δ * (S + N + 1)^(2Δ+1)`
inequality into `n ^ (d'^(1/(4^Δ-1)) / (160 * (2Δ + 1))) ≤ S + N + 1` whenever `Δ` is small
enough relative to `d'` (covering `Δ ≤
  c * log log log n`), and into `n ^ c < S` for fixed `Δ, c`. -/
private theorem circuit_size_lower_of_explicit {n Δ M : ℕ} (hn : 300 ≤ Nat.log 2 n) (hΔ : 1 ≤ Δ)
    (hMpos : 1 ≤ M)
    (hbound : let d := Nat.log 2 n / 30
      let k := 11 * d
      let d' := balancedLength k d
      (2 : ℝ) ^ ((k : ℝ) * ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
        (SPFormula.smCost d' : ℝ) ^ Δ * (M : ℝ) ^ (2 * Δ + 1))
    (hsmall : let d := Nat.log 2 n / 30
      let d' := balancedLength (11 * d) d
      80 * (Δ : ℝ) * ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ) + 40 ≤
        (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ))) :
    let d := Nat.log 2 n / 30
    let d' := balancedLength (11 * d) d
    (n : ℝ) ^ ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (160 * (2 * Δ + 1 : ℝ))) ≤ (M : ℝ) := by
  intro d d'
  set k := 11 * d
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hd10 : 10 ≤ d := by dsimp [d]; omega
  obtain ⟨hd_lo, hd_hi⟩ := balancedLength_bounds (11 * d) d
  set b := Nat.log 2 (d' + 1) + 1
  have hdb : d' + 1 ≤ 2 ^ b := (Nat.lt_pow_succ_log_self (by norm_num) (d' + 1)).le
  have hsm : SPFormula.smCost d' ≤ 2 ^ ((2 * b + 1) * (d' + 1) + 2) :=
    SPFormula.smCost_le_two_pow hdb
  have hsmR : (SPFormula.smCost d' : ℝ) ^ Δ ≤
      (2 : ℝ) ^ (((Δ * ((2 * b + 1) * (d' + 1) + 2) : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast, mul_comm Δ, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hsm Δ
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsm_exp : ((Δ * ((2 * b + 1) * (d' + 1) + 2) : ℕ) : ℝ) ≤
      (k : ℝ) * ((Δ : ℝ) * ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ)) := by
    have hnat : Δ * ((2 * b + 1) * (d' + 1) + 2) ≤ k * (Δ * (Nat.log 2 (d' + 1) + 2)) := by
      have h1 : (2 * b + 1) * (d' + 1) + 2 ≤ 4 * (d' + 1) * (Nat.log 2 (d' + 1) + 2) := by
        dsimp [b]; nlinarith
      have h2 : 4 * (d' + 1) ≤ k := by have hk_eq : k = 11 * d := rfl; dsimp only [d'] at *; omega
      calc Δ * ((2 * b + 1) * (d' + 1) + 2)
          ≤ Δ * (4 * (d' + 1) * (Nat.log 2 (d' + 1) + 2)) := Nat.mul_le_mul_left _ h1
        _ = (4 * (d' + 1)) * (Δ * (Nat.log 2 (d' + 1) + 2)) := by ring
        _ ≤ k * (Δ * (Nat.log 2 (d' + 1) + 2)) := Nat.mul_le_mul_right _ h2
    exact_mod_cast hnat
  have hsmR' : (SPFormula.smCost d' : ℝ) ^ Δ ≤
      (2 : ℝ) ^ ((k : ℝ) * ((Δ : ℝ) * ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ))) :=
    hsmR.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hsm_exp)
  have hMpow : (2 : ℝ) ^ ((k : ℝ) * ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 40)) ≤
      M ^ (2 * Δ + 1 : ℕ) := by
    have h1 : (2 : ℝ) ^ ((k : ℝ) * ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
        (2 : ℝ) ^ ((k : ℝ) * ((Δ : ℝ) * ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ))) *
          M ^ (2 * Δ + 1 : ℕ) :=
      hbound.trans (mul_le_mul_of_nonneg_right hsmR' (by positivity))
    have hmul := mul_le_mul_of_nonneg_left h1
      (Real.rpow_pos_of_pos h2pos (-((k : ℝ) * ((Δ : ℝ) * ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ))))).le
    conv_lhs at hmul => rw [← Real.rpow_add h2pos]
    conv_rhs at hmul => rw [← mul_assoc, ← Real.rpow_add h2pos, neg_add_cancel, Real.rpow_zero,
      one_mul]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans hmul
    have hk_nn : (0 : ℝ) ≤ k := by positivity
    nlinarith [hsmall]
  -- Now compare `n ≤ 2 ^ (Nat.log 2 n + 1)` and `Nat.log 2 n + 1 ≤ 4 * k`!
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hlog_le_4k : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
    have hnat : Nat.log 2 n + 1 ≤ 4 * k := by dsimp [k, d]; omega
    exact_mod_cast hnat
  have hexp_nn : (0 : ℝ) ≤ (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (160 * (2 * Δ + 1 : ℝ)) := by
    positivity
  have hpow_le : ((n : ℝ) ^ ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (160 * (2 * Δ + 1 : ℝ)))) ^
      (2 * Δ + 1 : ℕ) ≤ M ^ (2 * Δ + 1 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hcancel : (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (160 * (2 * Δ + 1 : ℝ)) *
        ((2 * Δ + 1 : ℕ) : ℝ) = (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 160 := by
      have hne : (2 * (Δ : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    rw [hcancel]
    calc (n : ℝ) ^ ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 160)
        ≤ ((2 : ℝ) ^ ((Nat.log 2 n + 1 : ℕ) : ℝ)) ^ ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 160) :=
          Real.rpow_le_rpow (by positivity) hn_lt (by positivity)
      _ = (2 : ℝ) ^ (((Nat.log 2 n + 1 : ℕ) : ℝ) * ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 160)) :=
          (Real.rpow_mul h2pos.le _ _).symm
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 40)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hpos : (0 : ℝ) ≤ (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) := by positivity
          nlinarith
      _ ≤ M ^ (2 * Δ + 1 : ℕ) := hMpow
  exact le_of_pow_le_pow_left₀ (by omega) hM_pos.le hpow_le

/-- Eventually for any fixed `Δ ≥ 1` and `C₀ : ℝ`, `(d' : ℝ) ^ (1 / (4 ^ Δ - 1))` dominates
`C₀ * (Nat.log 2 (d' + 1) + 2)`. -/
private theorem eventually_rpow_dominates_log (Δ : ℕ) (hΔ : 1 ≤ Δ) (C₀ : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let d := Nat.log 2 n / 30
      let d' := balancedLength (11 * d) d
      C₀ * ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ) + 40 ≤
        (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) := by
  set q : ℕ := 4 ^ Δ - 1
  have hq_pos : 1 ≤ q := by
    have h4 : 4 ≤ 4 ^ Δ := (show 4 ^ 1 = 4 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hΔ
    omega
  have hq_cast : (q : ℝ) = (4 ^ Δ - 1 : ℝ) := by
    have h1 : 1 ≤ 4 ^ Δ := Nat.one_le_pow Δ 4 (by norm_num)
    rw [show q = 4 ^ Δ - 1 from rfl, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  obtain ⟨M, hM⟩ := exists_nat_gt ((|C₀| + 40) * ((q : ℝ) + 3))
  set R₀ : ℕ := max 4 (2 * M + 4)
  refine Filter.eventually_atTop.2 ⟨2 ^ (30 * 2 ^ (q * R₀ + 1)), fun n hn => ?_⟩
  dsimp only
  set d := Nat.log 2 n / 30
  set d' := balancedLength (11 * d) d
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hn
  have hlogn : 30 * 2 ^ (q * R₀ + 1) ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hn
  have hd_ge : 2 ^ (q * R₀ + 1) ≤ d := by dsimp [d]; omega
  have hd'_ge : 2 ^ (q * R₀ + 1) ≤ d' := hd_ge.trans (balancedLength_bounds _ _).1
  set m := Nat.log 2 (d' + 1)
  have hm_ge : q * R₀ + 1 ≤ m :=
    (Nat.le_log_iff_pow_le (by norm_num) (Nat.succ_ne_zero d')).2 (hd'_ge.trans (Nat.le_succ d'))
  set r := (m - 1) / q
  have hr_ge : R₀ ≤ r := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; omega)
  have hm_le : m + 2 ≤ q * (r + 1) + 3 := by
    have h1 : m - 1 < q * (r + 1) := by
      have hdm := Nat.div_add_mod (m - 1) q
      have hmlt := Nat.mod_lt (m - 1) (by omega : 0 < q)
      have hr_def : r = (m - 1) / q := rfl
      nlinarith
    omega
  have h2qr_le_d' : 2 ^ (q * r) ≤ d' := by
    have h1 : q * r ≤ m - 1 := Nat.mul_div_le (m - 1) q
    have h2 : 2 ^ (m - 1) ≤ d' := by
      have hpow : 2 ^ m ≤ d' + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero d')
      have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      omega
    exact (Nat.pow_le_pow_right (by norm_num) h1).trans h2
  have h2r_le_rpow : ((2 ^ r : ℕ) : ℝ) ≤ (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) := by
    rw [← hq_cast]
    have hbase : (((2 ^ r : ℕ) : ℝ) ^ q) ≤ (d' : ℝ) := by
      rw [← Nat.cast_pow, ← pow_mul, mul_comm r q]
      exact_mod_cast h2qr_le_d'
    have hpow := Real.rpow_le_rpow (by positivity) hbase (show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    have hcancel : (q : ℝ) * (1 / (q : ℝ)) = 1 := by
      have hqne : (q : ℝ) ≠ 0 := by positivity
      field_simp
    rwa [hcancel, Real.rpow_one] at hpow
  have hsq_le_pow : r ^ 2 ≤ 2 ^ r := by
    have hind : ∀ t : ℕ, 4 ≤ t → t ^ 2 ≤ 2 ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases h4 : 4 ≤ t
        · have hih := ih h4
          rw [pow_succ 2 t]; nlinarith
        · have ht3 : t = 3 := by omega
          subst ht3; norm_num
    exact hind r (le_trans (le_max_left _ _) hr_ge)
  have hlin_le_sq : C₀ * ((m + 2 : ℕ) : ℝ) + 40 ≤ ((r ^ 2 : ℕ) : ℝ) := by
    have h1 : C₀ * ((m + 2 : ℕ) : ℝ) + 40 ≤ (|C₀| + 40) * ((m + 2 : ℕ) : ℝ) := by
      have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
      nlinarith [le_abs_self C₀]
    have h2 : ((m + 2 : ℕ) : ℝ) ≤ ((q : ℝ) + 3) * (2 * (r : ℝ)) := by
      have hm_leR : ((m + 2 : ℕ) : ℝ) ≤ (q : ℝ) * ((r : ℝ) + 1) + 3 := by exact_mod_cast hm_le
      have hr4 : 4 ≤ r := le_trans (le_max_left _ _) hr_ge
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
      nlinarith
    have h3 : (|C₀| + 40) * (((q : ℝ) + 3) * (2 * (r : ℝ))) ≤ (2 * (M : ℝ)) * (r : ℝ) := by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
      nlinarith [hM]
    have h4 : (2 * (M : ℝ)) * (r : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := by
      have hMr : 2 * M ≤ r := le_trans (le_trans (by omega) (le_max_right 4 (2 * M + 4))) hr_ge
      have hMrR : (2 * (M : ℝ)) ≤ (r : ℝ) := by exact_mod_cast hMr
      rw [Nat.cast_pow]; nlinarith
    have hpos_C : (0 : ℝ) ≤ |C₀| + 40 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hpos_C]
  exact hlin_le_sq.trans ((by exact_mod_cast hsq_le_pow :
    ((r ^ 2 : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ)).trans h2r_le_rpow)

/-! ### Theorem 20 (Characteristic 0), Theorem 24 (Positive Characteristic), and Theorem 6 (IPS) -/

/-- **Theorem 20 (Constant-depth functional lower bound in char `0`, `paper.md:375-385`)**:
for any characteristic-`0` field `F`, `β ∈ F` avoiding `{0, 1, …, n}` (so the embedded knapsack
polynomial has no Boolean root), and any `Δ ≥ 1`:
1. **(Explicit non-asymptotic, covering `Δ ≤ O(log log log n)`)**: whenever `300 ≤ Nat.log 2 n` and
   `80 * Δ * (log₂(d' + 1) + 2) + 40 ≤ d' ^ (1 / (4^Δ - 1))`
   (with `d' = balancedLength (11 * (log₂ n / 30)) (log₂ n / 30)`),
   every simple product-depth-`Δ` circuit `C` computing the multilinear inverse of
   `quadHardPolyUnit β`
   satisfies `n ^ (d' ^ (1 / (4^Δ - 1)) / (160 * (2Δ + 1))) ≤ C.size + N + 1`.
2. **(Superpolynomial asymptotic `n ^ ω(1)`)**: for every fixed `Δ ≥ 1` and `c : ℕ`, eventually for
   all large `n`, every such circuit has `n ^ c < C.size`. -/
theorem theorem_20_charZero_constant_depth_lower_bound {F : Type*} [Field F] [CharZero F]
    {n Δ : ℕ} (hn : 300 ≤ Nat.log 2 n) (hΔ : 1 ≤ Δ)
    {β : F} (hβ : ∀ r ≤ n, (r : F) ≠ β)
    (hsmall : let d := Nat.log 2 n / 30
      let d' := balancedLength (11 * d) d
      80 * (Δ : ℝ) * ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ) + 40 ≤
        (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)))
    (C : SPCircuit F (Fintype.card (QuadIdx n) + n))
    (hCs : C.IsSimple) (hCΔ : C.productDepth ≤ Δ) (hCml : IsMultilinear C.polynomial)
    (hCinv : ∀ x : BitString (Fintype.card (QuadIdx n) + n),
      MvPolynomial.eval (bitPoint x) C.polynomial =
        (MvPolynomial.eval (bitPoint x) (quadHardPolyUnit β))⁻¹) :
    let d := Nat.log 2 n / 30
    let d' := balancedLength (11 * d) d
    (n : ℝ) ^ ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (160 * (2 * Δ + 1 : ℝ))) ≤
      ((C.size + (Fintype.card (QuadIdx n) + n) + 1 : ℕ) : ℝ) := by
  classical
  set d := Nat.log 2 n / 30
  set k := 11 * d
  set w := balancedWord k d
  obtain ⟨hk2, _hd2, hkd, hW_le, _⟩ := word_params_valid hn
  obtain ⟨hw, _⟩ := isBalancedWord_balancedWord (d := d) hk2
  have hP_le_n : (wordPos w).card ≤ n := by
    have h1 : (wordPos w).card ≤ Fintype.card (WordVar w) := by
      rw [Fintype.card_sigma]
      calc (wordPos w).card = ∑ _i ∈ wordPos w, 1 := by simp
        _ ≤ ∑ i ∈ wordPos w, 2 ^ (w i).natAbs := Finset.sum_le_sum fun _ _ => Nat.one_le_two_pow
        _ ≤ ∑ i : Fin (balancedLength k d), 2 ^ (w i).natAbs :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ∑ i : Fin (balancedLength k d), Fintype.card (Fin (2 ^ (w i).natAbs)) := by simp
    dsimp only [w, k, d] at h1 ⊢
    omega
  have hβ_w : ∀ r ≤ (wordPos w).card, (r : F) ≠ β := fun r hr => hβ r (hr.trans hP_le_n)
  obtain ⟨α_q', hα_vals', hbound⟩ := two_rpow_le_formula_of_quad_good (F := F) (F' := F)
    hk2 hkd hΔ hW_le (fun _ => 1) β (fun f hf_ml hf_inv =>
      (lemma_22_rank_lower_bound_charZero hw hβ_w f hf_ml hf_inv).2)
  have hα_one' : α_q' = fun _ => (1 : F) := funext fun q => by
    rcases hα_vals' q with h1 | ⟨_, _, h2⟩ <;> assumption
  rw [hα_one'] at hbound
  have hCbound : (2 : ℝ) ^ ((k : ℝ) * (((balancedLength k d : ℕ) : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 -
    1 / 2)) ≤
      (SPFormula.smCost (balancedLength k d) : ℝ) ^ Δ *
        ((C.size + (Fintype.card (QuadIdx n) + n) + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have hf := hbound C.toSPFormula ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
      (by simpa [SPCircuit.polynomial_toSPFormula] using hCml)
      (by simpa [SPCircuit.polynomial_toSPFormula, quadHardPolyUnit] using hCinv)
    refine hf.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast (SPCircuit.nodeCount_toSPFormula_le hCs).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact circuit_size_lower_of_explicit hn hΔ (by omega) hCbound hsmall

/-- **Theorem 24 (Constant-depth functional lower bound in positive characteristic,
`paper.md:512-522`)**:
for any `n` with `300 ≤ Nat.log 2 n`, any `Δ ≥ 1` satisfying the `Δ ≤ O(log log log n)` regime
`80 * Δ * (log₂(d' + 1) + 2) + 40 ≤ d' ^ (1 / (4^Δ - 1))`, any finite field `F` with
`2 ^ ((Nat.log 2 n) ^ 2) ≤ |F|`, and any extension `F' / F` with `β ∈ F' \ F`, there exists
`α : QuadIdx n → F` such that `quadHardPoly α β` has no Boolean solution and every simple
product-depth-`Δ` `SPCircuit` computing its multilinear inverse satisfies
`n ^ (d' ^ (1 / (4^Δ - 1)) / (160 * (2Δ + 1))) ≤ C.size + N + 1`. -/
theorem theorem_24_posChar_constant_depth_lower_bound {F F' : Type*} [Field F] [Field F']
    [Fintype F] [Algebra F F'] {n Δ : ℕ} (hn : 300 ≤ Nat.log 2 n) (hΔ : 1 ≤ Δ)
    {β : F'} (hβ : β ∉ Set.range (algebraMap F F'))
    (hcard : 2 ^ ((Nat.log 2 n) ^ 2) ≤ Fintype.card F)
    (hsmall : let d := Nat.log 2 n / 30
      let d' := balancedLength (11 * d) d
      80 * (Δ : ℝ) * ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ) + 40 ≤
        (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ))) :
    ∃ α : QuadIdx n → F,
      HasNoBoolSolution ![quadHardPoly α β] ∧
      ∀ C : SPCircuit F' (Fintype.card (QuadIdx n) + n),
        C.IsSimple →
        C.productDepth ≤ Δ →
        IsMultilinear C.polynomial →
        (∀ x : BitString (Fintype.card (QuadIdx n) + n),
          MvPolynomial.eval (bitPoint x) C.polynomial =
            (MvPolynomial.eval (bitPoint x) (quadHardPoly α β))⁻¹) →
        let d := Nat.log 2 n / 30
        let d' := balancedLength (11 * d) d
        (n : ℝ) ^ ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (160 * (2 * Δ + 1 : ℝ))) ≤
          ((C.size + (Fintype.card (QuadIdx n) + n) + 1 : ℕ) : ℝ) := by
  classical
  set d := Nat.log 2 n / 30
  set k := 11 * d
  set w := balancedWord k d
  obtain ⟨hk2, _hd2, hkd, hW_le, hfield⟩ := word_params_valid hn
  obtain ⟨hw, _⟩ := isBalancedWord_balancedWord (d := d) hk2
  have hcard_w : 2 ^ ((wordNeg w).card + (∑ j ∈ wordNeg w, (w j).natAbs) + (wordPos w).card) ≤
      Fintype.card F := (Nat.pow_le_pow_right (by norm_num) hfield).trans hcard
  obtain ⟨α_w, _hno_w, hrank_w⟩ := lemma_22_rank_lower_bound_posChar hw hβ hcard_w
  obtain ⟨α_q, _, hbound⟩ := two_rpow_le_formula_of_quad_good hk2 hkd hΔ hW_le α_w β
    (fun f hf_ml hf_inv => (hrank_w f hf_ml hf_inv).2)
  refine ⟨α_q, hasNoBoolSolution_quadHardPoly α_q hβ, fun C hCs hCΔ hCml hCinv => ?_⟩
  have hCbound : (2 : ℝ) ^ ((k : ℝ) * (((balancedLength k d : ℕ) : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 -
    1 / 2)) ≤
      (SPFormula.smCost (balancedLength k d) : ℝ) ^ Δ *
        ((C.size + (Fintype.card (QuadIdx n) + n) + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have hf := hbound C.toSPFormula ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
      (by simpa [SPCircuit.polynomial_toSPFormula] using hCml)
      (by simpa [SPCircuit.polynomial_toSPFormula] using hCinv)
    refine hf.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast (SPCircuit.nodeCount_toSPFormula_le hCs).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact circuit_size_lower_of_explicit hn hΔ (by omega) hCbound hsmall

/-- **Theorem 6 (Superpolynomial `n^ω(1)` lower bound for multilinear constant-depth `IPS_{LIN'}`
in positive characteristic, `paper.md:158-161`)**:
for every constant product-depth `Δ ≥ 1` and every polynomial exponent `c : ℕ`, eventually for all
large `n`, for every finite field `F` with `2 ^ ((Nat.log 2 n) ^ 2) ≤ |F|` and extension `F' / F`
with `β ∈ F' \ F`, there exists `α : QuadIdx n → F` such that:
1. `quadHardPoly α β` has no Boolean solution;
2. every simple product-depth-`Δ` multilinear `SPCircuit`-`IPS_{LIN'}` refutation `C` of
   `quadHardPoly α β` has size strictly greater than `n ^ c`. -/
theorem theorem_6_constant_depth_ips_lower_bound (Δ : ℕ) (hΔ : 1 ≤ Δ) (c : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (F F' : Type*) [Field F] [Field F'] [Fintype F] [Algebra F F']
        (β : F'), β ∉ Set.range (algebraMap F F') →
        2 ^ ((Nat.log 2 n) ^ 2) ≤ Fintype.card F →
        ∃ α : QuadIdx n → F,
          HasNoBoolSolution ![quadHardPoly α β] ∧
          ∀ C : SPCircuit F'
              ((Fintype.card (QuadIdx n) + n) + 1 + (Fintype.card (QuadIdx n) + n)),
            C.IsSimple →
            C.productDepth ≤ Δ →
            IsMultilinearIPSLinPrimeRefutation ![quadHardPoly α β] C.polynomial →
            n ^ c < C.size := by
  have hsmall_ev := eventually_rpow_dominates_log Δ hΔ (80 * (Δ : ℝ))
  have hbig_ev := eventually_rpow_dominates_log Δ hΔ (160 * (2 * Δ + 1 : ℝ) * (c + 6 : ℝ))
  have hlog300 : ∀ᶠ n : ℕ in Filter.atTop, 300 ≤ Nat.log 2 n := by
    have h : ∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop, m ≤ Nat.log 2 n := fun m => by
      refine Filter.eventually_atTop.2 ⟨2 ^ m, fun n hn => ?_⟩
      have hn_ne : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (Nat.pow_pos Nat.zero_lt_two) hn)
      exact (Nat.le_log_iff_pow_le (by norm_num) hn_ne).2 hn
    exact h 300
  filter_upwards [hsmall_ev, hbig_ev, hlog300] with n hsm hbig hn
  intro F F' _ _ _ _ β hβ hcard
  classical
  set d := Nat.log 2 n / 30
  set k := 11 * d
  set d' := balancedLength k d
  set w := balancedWord k d
  set N := Fintype.card (QuadIdx n) + n
  obtain ⟨hk2, _hd2, hkd, hW_le, hfield⟩ := word_params_valid hn
  obtain ⟨hw, _⟩ := isBalancedWord_balancedWord (d := d) hk2
  have hcard_w : 2 ^ ((wordNeg w).card + (∑ j ∈ wordNeg w, (w j).natAbs) + (wordPos w).card) ≤
      Fintype.card F := (Nat.pow_le_pow_right (by norm_num) hfield).trans hcard
  obtain ⟨α_w, _hno_w, hrank_w⟩ := lemma_22_rank_lower_bound_posChar hw hβ hcard_w
  obtain ⟨α_q, _, hbound⟩ := two_rpow_le_formula_of_quad_good hk2 hkd hΔ hW_le α_w β
    (fun f hf_ml hf_inv => (hrank_w f hf_ml hf_inv).2)
  have hno := hasNoBoolSolution_quadHardPoly α_q hβ
  refine ⟨α_q, hno, fun C hCs hCΔ hIPS => ?_⟩
  -- Substitute `y = 1, z = 0` into `C.toSPFormula` to get `ΦA` computing the multilinear inverse
  -- `A`.
  let ρ_ips : Fin (N + 1 + N) → Fin N ⊕ F' := fun v =>
    if h1 : v.1 < N then .inl ⟨v.1, h1⟩
    else if v.1 < N + 1 then .inr 1
    else .inr 0
  let ΦA : SPFormula F' N := SPFormula.substFormula (SPFormula.constInput ρ_ips) C.toSPFormula
  have hΦA_pd : ΦA.productDepth ≤ Δ := by
    have h1 := SPFormula.productDepth_substFormula_le (G := SPFormula.constInput ρ_ips) (B := 0)
      (fun v => by rcases hρv : ρ_ips v with a | b <;> simp [SPFormula.constInput, hρv])
      C.toSPFormula
    have h2 := (SPCircuit.productDepth_toSPFormula_le C).trans hCΔ
    exact h1.trans h2
  have hΦA_nodes : ΦA.nodeCount ≤ (C.size + (N + 1 + N) + 1) ^ (2 * Δ + 1) := by
    have h1 := SPFormula.nodeCount_substFormula_le (G := SPFormula.constInput ρ_ips) (S := 1)
      (fun v => by rcases hρv : ρ_ips v with a | b <;> simp [SPFormula.constInput, hρv])
      le_rfl C.toSPFormula
    rw [mul_one] at h1
    exact h1.trans ((SPCircuit.nodeCount_toSPFormula_le hCs).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hΦA_eq : ΦA.polynomial = ipsReciprocalPoly C.polynomial := by
    rw [SPFormula.polynomial_substFormula, SPCircuit.polynomial_toSPFormula,
      ipsReciprocalPoly_eq_aeval]
    simp only [SPFormula.polynomial_constInput]
    have hfun : (fun v => (ρ_ips v).elim X MvPolynomial.C) = ipsOneZeroSubst N F' := by
      funext v
      dsimp [ρ_ips]
      by_cases h1 : v.1 < N
      · simp [h1, ipsOneZeroSubst_of_lt h1]
      · by_cases h2 : v.1 < N + 1
        · have hv : v.1 = N := by omega
          simp [h1, h2, ipsOneZeroSubst_of_eq hv]
        · have hv : v.1 ≠ N := by omega
          simp [h1, h2, ipsOneZeroSubst_of_gt h1 hv]
    rw [hfun]
  have hA_ml : IsMultilinear (ipsReciprocalPoly C.polynomial) := hIPS.isMultilinear_reciprocal
  have hA_inv : ∀ x : BitString N,
      MvPolynomial.eval (bitPoint x) (ipsReciprocalPoly C.polynomial) =
        (MvPolynomial.eval (bitPoint x) (quadHardPoly α_q β))⁻¹ := fun x => by
    rw [hIPS.reciprocal_eq_multilinearExtension, eval_multilinearExtension]
  have hCbound : (2 : ℝ) ^ ((k : ℝ) * ((d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      (SPFormula.smCost d' : ℝ) ^ Δ *
        ((C.size + (N + 1 + N) + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have hf := hbound ΦA hΦA_pd (hΦA_eq ▸ hA_ml) (by simpa [hΦA_eq] using hA_inv)
    refine hf.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast hΦA_nodes
  have hM := circuit_size_lower_of_explicit (M := C.size + (N + 1 + N) + 1) hn hΔ (by omega)
    hCbound hsm
  -- From `hbig`, the exponent of `n` is at least `c + 6`, whereas `2 * N + 2 ≤ 3 * n^4 < n^5`.
  have hexp_ge : (c + 6 : ℝ) ≤ (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / (160 * (2 * Δ + 1 : ℝ)) := by
    have hden : (0 : ℝ) < 160 * (2 * Δ + 1 : ℝ) := by positivity
    rw [le_div_iff₀ hden]
    have hlog1 : (1 : ℝ) ≤ ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ _)
    have hbig' : 160 * (2 * (Δ : ℝ) + 1) * ((c : ℝ) + 6) *
        ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ) + 40 ≤ (d' : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) := hbig
    have hmul : ((c : ℝ) + 6) * (160 * (2 * (Δ : ℝ) + 1)) ≤
        160 * (2 * (Δ : ℝ) + 1) * ((c : ℝ) + 6) * ((Nat.log 2 (d' + 1) + 2 : ℕ) : ℝ) := by
      rw [mul_comm ((c : ℝ) + 6)]
      exact le_mul_of_one_le_right (by positivity) hlog1
    linarith [hmul, hbig']
  have hn_ge10 : 10 ≤ n := by
    have hlog_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by intro h0; subst h0; simp at hn)
    have h4 : 2 ^ 4 ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h10 : 10 ≤ 2 ^ 4 := by norm_num
    omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hpow_le : ((n ^ (c + 6) : ℕ) : ℝ) ≤ ((C.size + (N + 1 + N) + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hexp_ge)).trans hM
  have hpow_nat : n ^ (c + 6) ≤ C.size + (N + 1 + N) + 1 := by exact_mod_cast hpow_le
  have hQuad_le : Fintype.card (QuadIdx n) ≤ n ^ 4 := by
    calc Fintype.card (QuadIdx n)
        ≤ Fintype.card (Fin n × Fin n × Fin n × Fin n) := Fintype.card_subtype_le _
      _ = n ^ 4 := by simp [Fintype.card_prod]; ring
  have hN_le : N + 1 + N + 1 < n ^ 5 := by
    have h1 : N ≤ n ^ 4 + n := by dsimp [N]; omega
    have h5 : n ^ 5 = n * n ^ 4 := by ring
    have h4 : n ≤ n ^ 4 := le_self_pow₀ (by omega) (by norm_num)
    have h14 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    have h10 : 10 * n ^ 4 ≤ n ^ 5 := by rw [h5]; exact Nat.mul_le_mul_right _ hn_ge10
    omega
  have hsplit : n ^ (c + 6) = n ^ c * n ^ 6 := pow_add n c 6
  have hgt : n ^ c + (N + 1 + N + 1) < n ^ (c + 6) := by
    rw [hsplit]
    have hnc : 1 ≤ n ^ c := Nat.one_le_pow c n (by omega)
    have hn5 : n ^ 5 ≤ n ^ c * n ^ 5 := Nat.le_mul_of_pos_left _ hnc
    have hnc5 : n ^ c ≤ n ^ c * n ^ 5 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have h6 : n ^ c * n ^ 6 = n ^ c * n ^ 5 * n := by ring
    have h2 : 2 * (n ^ c * n ^ 5) ≤ n ^ c * n ^ 6 := by
      rw [h6, mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  omega

end Papers.lipics_icalp_2025_22


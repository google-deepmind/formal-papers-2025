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

public import CslibFrontier.Computability.Circuit.Arithmetic.CircuitLowerBound
public import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRankUpper
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearLowerBound
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearize
public import Papers.lipics_icalp_2025_22.DegreeLowerBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Functional and IPS Lower Bounds (Section 2.2 & Theorem 6)

Formalizes Section 2.2 and Theorem 6 of Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs ICALP
2025, doi:10.4230/LIPIcs.ICALP.2025.22), reusing Forbes's set-multilinearization
(`CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearize`) and the
Limaye–Srinivasan–Tavenas relative-rank upper bound
(`CslibFrontier.Computability.Circuit.Arithmetic.RelativeRankUpper`).

## Main definitions

* `posIndexSet`, `negIndexSet`, `IsBalancedWord`, `coveredPos`: positive and negative word indexing
  sets and balanced words.
* `knapsackFactor`, `knapsackPoly`, `knapsackPolyWeighted`: the knapsack polynomials `ks_w` and
  `ks_{w, α}` on `WordVar w`.
* `QuadIdx`, `quadHardPoly`, `quadHardPolyUnit`: the degree-4 subset-sum instances
  `∑_{i < j < k < l} α_{i,j,k,l} z_{i,j,k,l} x_i x_j x_k x_l - β` (and its unit-coefficient
  version).

## Main results

* `theorem_21_forbes_setMultilinear_projection_formula`,
  `theorem_21_forbes_setMultilinear_projection_circuit`: Forbes's set-multilinearization over
  arbitrary fields (Theorem 21 / Forbes Cor. 27, recalled from `CslibFrontier`).
* `lemma_23_knapsack_random_restrictions`: union bound over `(T, m_T)` for positive-characteristic
  restrictions of `ks_{w, α}` (Lemma 23).
* `lemma_22_rank_lower_bound_weighted`, `lemma_22_rank_lower_bound_charZero`: full row rank and
  relative-rank lower bound for `M_w(f)` (Lemma 22, both positive characteristic and char 0).
* `theorem_20_charZero_constant_depth_lower_bound`: constant-depth functional lower bound over
  characteristic `0` (Theorem 20).
* `theorem_24_posChar_constant_depth_lower_bound`: constant-depth functional lower bound over
  finite fields of size `p^(2K)` with `p^K > 2^(C (log n)^2)` (Theorem 24).
* `theorem_6_constant_depth_ips_lower_bound`: superpolynomial (`n^ω(1)`) multilinear
  constant-depth `IPS_{LIN'}` lower bound over positive characteristic (Theorem 6).
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic

/-! ### Theorem 21 (Forbes Corollary 27): Set-Multilinearization over Arbitrary Fields -/

/-- **Theorem 21 (Forbes 2024, Corollary 27 — formula form, `paper.md:394`)**:
over an arbitrary field `K`, for any partition `blk : Fin N → Fin d` and any `SPFormula K N` of
product-depth `≤ Δ`, the set-multilinear projection `smProj blk univ Φ.polynomial` is computed by
a syntactically set-multilinear `SPFormula` of product-depth `≤ 2 * Δ` and node count
`≤ smCost d ^ Δ * Φ.nodeCount`. -/
theorem theorem_21_forbes_setMultilinear_projection_formula {K : Type*} [Field K] {N d Δ : ℕ}
    (blk : Fin N → Fin d) (Φ : SPFormula K N) (hΔ : Φ.productDepth ≤ Δ) :
    ∃ G : SPFormula K N,
      G.IsSetMultilinear blk Finset.univ ∧
      G.polynomial = smProj blk Finset.univ Φ.polynomial ∧
      G.productDepth ≤ 2 * Δ ∧
      G.nodeCount ≤ SPFormula.smCost d ^ Δ * Φ.nodeCount := by
  classical
  refine ⟨SPFormula.smPart blk Finset.univ Φ,
    SPFormula.isSetMultilinear_smPart Finset.univ Φ,
    SPFormula.polynomial_smPart Finset.univ Φ,
    (SPFormula.productDepth_smPart_le Finset.univ Φ).trans (Nat.mul_le_mul_left 2 hΔ),
    (SPFormula.nodeCount_smPart_le Finset.univ Φ).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (SPFormula.one_le_smCost d) hΔ))⟩

/-- **Theorem 21 (Forbes 2024, Corollary 27 — circuit form, `paper.md:394`)**:
for any simple `SPCircuit K N` of product-depth `≤ Δ` over an arbitrary field `K`, its
set-multilinear projection is computed by a syntactically set-multilinear `SPFormula` of
product-depth `≤ 2 * Δ` and node count `≤ smCost d ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1)`. -/
theorem theorem_21_forbes_setMultilinear_projection_circuit {K : Type*} [Field K] {N d Δ : ℕ}
    (blk : Fin N → Fin d) (C : SPCircuit K N) (hC : C.IsSimple) (hΔ : C.productDepth ≤ Δ) :
    ∃ G : SPFormula K N,
      G.IsSetMultilinear blk Finset.univ ∧
      G.polynomial = smProj blk Finset.univ C.polynomial ∧
      G.productDepth ≤ 2 * Δ ∧
      G.nodeCount ≤ SPFormula.smCost d ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1) := by
  have hpd : C.toSPFormula.productDepth ≤ Δ := (SPCircuit.productDepth_toSPFormula_le C).trans hΔ
  obtain ⟨G, hGsm, hGpoly, hGpd, hGnodes⟩ :=
    theorem_21_forbes_setMultilinear_projection_formula blk C.toSPFormula hpd
  refine ⟨G, hGsm, ?_, hGpd, hGnodes.trans ?_⟩
  · simpa [SPCircuit.polynomial_toSPFormula] using hGpoly
  · refine Nat.mul_le_mul_left _ ((SPCircuit.nodeCount_toSPFormula_le hC).trans ?_)
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Positive and Negative Word Indexing Sets and Balanced Words -/

/-- Starting offset of the `i`-th positive indexing interval `A_w^(i)`. -/
@[expose, nolint defsWithUnderscore]
def posOffset {d : ℕ} (w : Fin d → ℤ) (i : Fin d) : ℕ :=
  ∑ i' ∈ (wordPos w).filter (· < i), (w i').natAbs

/-- The `i`-th positive indexing set `A_w^(i) = [offset, offset + |w_i|)` (`paper.md:421`). -/
@[expose, nolint defsWithUnderscore]
def posIndexSet {d : ℕ} (w : Fin d → ℤ) (i : Fin d) : Finset ℕ :=
  Finset.Ico (posOffset w i) (posOffset w i + (w i).natAbs)

/-- Starting offset of the `j`-th negative indexing interval `B_w^(j)`. -/
@[expose, nolint defsWithUnderscore]
def negOffset {d : ℕ} (w : Fin d → ℤ) (j : Fin d) : ℕ :=
  ∑ j' ∈ (wordNeg w).filter (· < j), (w j').natAbs

/-- The `j`-th negative indexing set `B_w^(j) = [offset, offset + |w_j|)` (`paper.md:425`). -/
@[expose, nolint defsWithUnderscore]
def negIndexSet {d : ℕ} (w : Fin d → ℤ) (j : Fin d) : Finset ℕ :=
  Finset.Ico (negOffset w j) (negOffset w j + (w j).natAbs)

theorem posIndexSet_eq_Ico {d : ℕ} (w : Fin d → ℤ) (i : Fin d) :
    posIndexSet w i = Finset.Ico (posOffset w i) (posOffset w i + (w i).natAbs) := rfl

theorem negOffset_eq_sum {d : ℕ} (w : Fin d → ℤ) (j : Fin d) :
    negOffset w j = ∑ j' ∈ (wordNeg w).filter (· < j), (w j').natAbs := rfl

theorem negIndexSet_eq_Ico {d : ℕ} (w : Fin d → ℤ) (j : Fin d) :
    negIndexSet w j = Finset.Ico (negOffset w j) (negOffset w j + (w j).natAbs) := rfl

/-- Helper: contiguous half-open intervals `[∑_{x ∈ S, x < i} len x, ...)` are pairwise disjoint
and partition `range (∑_{x ∈ S} len x)`. -/
private theorem pairwiseDisjoint_ico_of_prefixSum {d : ℕ} (S : Finset (Fin d)) (len : Fin d → ℕ) :
    (S : Set (Fin d)).PairwiseDisjoint
      (fun i => Finset.Ico (∑ x ∈ S.filter (· < i), len x)
        ((∑ x ∈ S.filter (· < i), len x) + len i)) := by
  intro i₁ hi₁ i₂ hi₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [Finset.mem_Ico] at ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : insert i₁ (S.filter (· < i₁)) ⊆ S.filter (· < i₂) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Finset.mem_filter.2 ⟨hi₁, hlt⟩
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx').1,
          lt_trans (Finset.mem_filter.1 hx').2 hlt⟩
    have hle := Finset.sum_le_sum_of_subset hsub (f := len)
    rw [Finset.sum_insert (by simp)] at hle
    omega
  · have hsub : insert i₂ (S.filter (· < i₂)) ⊆ S.filter (· < i₁) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Finset.mem_filter.2 ⟨hi₂, hgt⟩
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx').1,
          lt_trans (Finset.mem_filter.1 hx').2 hgt⟩
    have hle := Finset.sum_le_sum_of_subset hsub (f := len)
    rw [Finset.sum_insert (by simp)] at hle
    omega

private theorem biUnion_ico_of_prefixSum {d : ℕ} (S : Finset (Fin d)) (len : Fin d → ℕ) :
    S.biUnion (fun i => Finset.Ico (∑ x ∈ S.filter (· < i), len x)
      ((∑ x ∈ S.filter (· < i), len x) + len i)) =
    Finset.range (∑ x ∈ S, len x) := by
  have hprefix : ∀ k ≤ d,
      (S.filter (fun x : Fin d => x.1 < k)).biUnion
        (fun i => Finset.Ico (∑ x ∈ S.filter (· < i), len x)
          ((∑ x ∈ S.filter (· < i), len x) + len i)) =
      Finset.range (∑ x ∈ S.filter (fun x : Fin d => x.1 < k), len x) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      let j : Fin d := ⟨k, hk⟩
      by_cases hj : j ∈ S
      · have hfilt : S.filter (fun x : Fin d => x.1 < k + 1) =
            insert j (S.filter (fun x : Fin d => x.1 < k)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, hxk⟩
            by_cases hEq : x.1 = k
            · exact Or.inl (Fin.ext hEq)
            · exact Or.inr ⟨hxS, by omega⟩
          · rintro (rfl | ⟨hxS, hxk⟩)
            · exact ⟨hj, by simp [j]⟩
            · exact ⟨hxS, by omega⟩
        have hnot : j ∉ S.filter (fun x : Fin d => x.1 < k) := by simp [j]
        have hlt_eq : S.filter (· < j) = S.filter (fun x : Fin d => x.1 < k) := by
          ext x; simp [Fin.lt_def, j]
        rw [hfilt, Finset.biUnion_insert, ih (by omega), Finset.sum_insert hnot, ← hlt_eq,
          add_comm (len j)]
        ext t
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
        omega
      · have hfilt : S.filter (fun x : Fin d => x.1 < k + 1) =
            S.filter (fun x : Fin d => x.1 < k) := by
          ext x; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxS, hxk⟩
            refine ⟨hxS, ?_⟩
            by_contra hge
            have hjx : j = x := Fin.ext (by dsimp [j]; omega)
            exact hj (hjx ▸ hxS)
          · rintro ⟨hxS, hxk⟩; exact ⟨hxS, by omega⟩
        rw [hfilt, ih (by omega)]
  have hall : S.filter (fun x : Fin d => x.1 < d) = S := by ext x; simp
  simpa [hall] using hprefix d le_rfl

/-- Positive indexing sets `A_w^(i)` are pairwise disjoint over `i ∈ wordPos w`. -/
theorem pairwiseDisjoint_posIndexSet {d : ℕ} (w : Fin d → ℤ) :
    ((wordPos w : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (posIndexSet w) :=
  pairwiseDisjoint_ico_of_prefixSum (wordPos w) (fun i => (w i).natAbs)

/-- Negative indexing sets `B_w^(j)` are pairwise disjoint over `j ∈ wordNeg w`. -/
theorem pairwiseDisjoint_negIndexSet {d : ℕ} (w : Fin d → ℤ) :
    ((wordNeg w : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (negIndexSet w) :=
  pairwiseDisjoint_ico_of_prefixSum (wordNeg w) (fun j => (w j).natAbs)

/-- Union of all positive indexing sets equals `range (∑_{i ∈ P_w} |w_i|)`. -/
theorem biUnion_posIndexSet {d : ℕ} (w : Fin d → ℤ) :
    (wordPos w).biUnion (posIndexSet w) = Finset.range (∑ i ∈ wordPos w, (w i).natAbs) :=
  biUnion_ico_of_prefixSum (wordPos w) (fun i => (w i).natAbs)

/-- Union of all negative indexing sets equals `range (∑_{j ∈ N_w} |w_j|)`. -/
theorem biUnion_negIndexSet {d : ℕ} (w : Fin d → ℤ) :
    (wordNeg w).biUnion (negIndexSet w) = Finset.range (∑ j ∈ wordNeg w, (w j).natAbs) :=
  biUnion_ico_of_prefixSum (wordNeg w) (fun j => (w j).natAbs)

/-- A word `w : Fin d → ℤ` is **balanced** (`paper.md:426-429`, together with the total-sum
condition `∑ i, w i ≤ 0` ensuring `⋃_{i ∈ P_w} A_w^(i) ⊆ ⋃_{j ∈ N_w} B_w^(j)` so that
`U_{N_w} = P_w`). -/
structure IsBalancedWord {d : ℕ} (w : Fin d → ℤ) : Prop where
  pos_witness : ∀ i ∈ wordPos w, ∃ j ∈ wordNeg w, (posIndexSet w i ∩ negIndexSet w j).Nonempty
  neg_witness : ∀ j ∈ wordNeg w, ∃ i ∈ wordPos w, (posIndexSet w i ∩ negIndexSet w j).Nonempty
  sum_nonpos : ∑ i : Fin d, w i ≤ 0

/-- The set `U_T = {i ∈ P_w : A_w^(i) ⊆ ⋃_{j ∈ T} B_w^(j)}` (`paper.md:472`). -/
@[expose, nolint defsWithUnderscore]
def coveredPos {d : ℕ} (w : Fin d → ℤ) (T : Finset (Fin d)) : Finset (Fin d) :=
  (wordPos w).filter fun i => posIndexSet w i ⊆ T.biUnion (negIndexSet w)

/-- Witness showing that Conditions 1 and 2 of `paper.md:428-429` alone do not guarantee
`coveredPos w (wordNeg w) = wordPos w`: for `w = ![2, -1]`, both witness conditions hold yet
`coveredPos w (wordNeg w) = ∅ ≠ {0} = wordPos w`. -/
theorem balancedWord_sum_le_zero_necessary :
    let w : Fin 2 → ℤ := ![2, -1]
    (∀ i ∈ wordPos w, ∃ j ∈ wordNeg w, (posIndexSet w i ∩ negIndexSet w j).Nonempty) ∧
    (∀ j ∈ wordNeg w, ∃ i ∈ wordPos w, (posIndexSet w i ∩ negIndexSet w j).Nonempty) ∧
    coveredPos w (wordNeg w) ≠ wordPos w := by
  intro w
  have hP : wordPos w = {0} := by ext i; fin_cases i <;> simp [w]
  have hN : wordNeg w = {1} := by ext i; fin_cases i <;> simp [w]
  have hA0 : posIndexSet w 0 = {0, 1} := by
    have : posOffset w 0 = 0 := by simp [posOffset]
    ext t; simp only [posIndexSet, this, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton,
      w, Matrix.cons_val_zero]; omega
  have hB1 : negIndexSet w 1 = {0} := by
    have : negOffset w 1 = 0 := by
      simp only [negOffset, hN, Finset.filter_singleton]
      simp
    ext t; simp only [negIndexSet, this, Finset.mem_Ico, Finset.mem_singleton, w,
      Matrix.cons_val_one, Matrix.cons_val_zero]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [hP, Finset.mem_singleton] at hi; subst hi
    exact ⟨1, by simp [hN], ⟨0, by simp [hA0, hB1]⟩⟩
  · intro j hj
    rw [hN, Finset.mem_singleton] at hj; subst hj
    exact ⟨0, by simp [hP], ⟨0, by simp [hA0, hB1]⟩⟩
  · intro hEq
    have h0 : (0 : Fin 2) ∈ coveredPos w (wordNeg w) := by rw [hEq, hP]; simp
    have hsub := (Finset.mem_filter.1 h0).2
    have h1 : (1 : ℕ) ∈ (wordNeg w).biUnion (negIndexSet w) := hsub (by simp [hA0])
    simp [hN, hB1] at h1

/-- Total signed sum equals `∑_{P_w} |w_i| - ∑_{N_w} |w_j|`. -/
theorem sum_word_eq_pos_sub_neg {d : ℕ} (w : Fin d → ℤ) :
    (∑ i : Fin d, w i) =
      ((∑ i ∈ wordPos w, (w i).natAbs : ℕ) : ℤ) - ((∑ j ∈ wordNeg w, (w j).natAbs : ℕ) : ℤ) := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
    (fun i => 0 ≤ w i) w
  have hneg : (Finset.univ.filter fun i : Fin d => ¬ 0 ≤ w i) = wordNeg w := by
    ext i; simp [wordNeg, wordBlocks]
  rw [hneg] at hpart
  have hpos : ∑ i ∈ wordPos w, w i = ∑ i ∈ wordPos w, ((w i).natAbs : ℤ) :=
    Finset.sum_congr rfl fun i hi => by
      have : 0 ≤ w i := (mem_wordBlocks.1 hi)
      omega
  have hneg_sum : ∑ j ∈ wordNeg w, w j = - ∑ j ∈ wordNeg w, ((w j).natAbs : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : w j < 0 := mem_wordBlocks.1 hj
    omega
  change ∑ i ∈ wordPos w, w i + ∑ j ∈ wordNeg w, w j = ∑ i : Fin d, w i at hpart
  rw [← hpart, hpos, hneg_sum, Nat.cast_sum, Nat.cast_sum]
  ring

/-- For a balanced word, `U_{N_w} = P_w`. -/
theorem coveredPos_wordNeg_eq {d : ℕ} {w : Fin d → ℤ} (hw : IsBalancedWord w) :
    coveredPos w (wordNeg w) = wordPos w := by
  have hle : ∑ i ∈ wordPos w, (w i).natAbs ≤ ∑ j ∈ wordNeg w, (w j).natAbs := by
    have hsum := sum_word_eq_pos_sub_neg w
    have hnp := hw.sum_nonpos
    omega
  ext i
  simp only [coveredPos, Finset.mem_filter, and_iff_left_iff_imp]
  intro hi
  rw [biUnion_negIndexSet]
  have hsub : posIndexSet w i ⊆ (wordPos w).biUnion (posIndexSet w) :=
    Finset.subset_biUnion_of_mem _ hi
  rw [biUnion_posIndexSet] at hsub
  exact hsub.trans (Finset.range_mono hle)

/-- For a balanced word and any proper subset `T ⊂ N_w`, `U_T ⊂ P_w` (strictly fewer elements). -/
theorem card_coveredPos_lt_of_ssubset {d : ℕ} {w : Fin d → ℤ} (hw : IsBalancedWord w)
    {T : Finset (Fin d)} (hT : T ⊂ wordNeg w) :
    (coveredPos w T).card < (wordPos w).card := by
  obtain ⟨j₀, hj₀N, hj₀T⟩ := Finset.exists_of_ssubset hT
  obtain ⟨i₀, hi₀P, ⟨t, ht⟩⟩ := hw.neg_witness j₀ hj₀N
  obtain ⟨htA, htB⟩ := Finset.mem_inter.1 ht
  have hi₀_not : i₀ ∉ coveredPos w T := by
    intro hmem
    have htU : t ∈ T.biUnion (negIndexSet w) := (Finset.mem_filter.1 hmem).2 htA
    obtain ⟨j₁, hj₁T, htB₁⟩ := Finset.mem_biUnion.1 htU
    have hj₁N : j₁ ∈ wordNeg w := hT.1 hj₁T
    have hne : j₁ ≠ j₀ := fun h => hj₀T (h ▸ hj₁T)
    exact Finset.disjoint_left.1 (pairwiseDisjoint_negIndexSet w hj₁N hj₀N hne) htB₁ htB
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _,
    fun hEq => ?_⟩)
  exact hi₀_not (hEq.symm ▸ hi₀P)

/-! ### Bit-Consistency, Knapsack Polynomials `ks_w`, `ks_{w, α}`, and Restriction `τ_{m_T}` -/

/-- Bitwise consistency of `σ : Fin (2 ^ |w_i|)` and `τ : Fin (2 ^ |w_j|)` on
`A_w^(i) ∩ B_w^(j)`. -/
@[nolint defsWithUnderscore]
def consistentBits {d : ℕ} (w : Fin d → ℤ) (i j : Fin d)
    (σ : Fin (2 ^ (w i).natAbs)) (τ : Fin (2 ^ (w j).natAbs)) : Prop :=
  ∀ t ∈ posIndexSet w i ∩ negIndexSet w j,
    Nat.testBit σ.1 (t - posOffset w i) = Nat.testBit τ.1 (t - negOffset w j)

@[nolint defsWithUnderscore]
instance instDecidableConsistentBits {d : ℕ} (w : Fin d → ℤ) (i j : Fin d)
    (σ : Fin (2 ^ (w i).natAbs)) (τ : Fin (2 ^ (w j).natAbs)) :
    Decidable (consistentBits w i j σ τ) :=
  inferInstanceAs (Decidable (∀ t ∈ posIndexSet w i ∩ negIndexSet w j,
    Nat.testBit σ.1 (t - posOffset w i) = Nat.testBit τ.1 (t - negOffset w j)))

/-- Binary reconstruction from `L` bits `b : ℕ → Bool` as a natural number `< 2 ^ L`. -/
@[nolint defsWithUnderscore]
def bitsToNat (L : ℕ) (b : ℕ → Bool) : ℕ :=
  ∑ r ∈ Finset.range L, if b r then 2 ^ r else 0

theorem bitsToNat_lt (L : ℕ) (b : ℕ → Bool) : bitsToNat L b < 2 ^ L := by
  induction L with
  | zero => simp [bitsToNat]
  | succ L ih =>
    rw [bitsToNat, Finset.sum_range_succ, pow_succ]
    change bitsToNat L b + (if b L then 2 ^ L else 0) < 2 ^ L * 2
    split_ifs <;> omega

theorem testBit_bitsToNat (L : ℕ) (b : ℕ → Bool) (r : ℕ) (hr : r < L) :
    Nat.testBit (bitsToNat L b) r = b r := by
  induction L generalizing r with
  | zero => omega
  | succ L ih =>
    rw [bitsToNat, Finset.sum_range_succ]
    change Nat.testBit (bitsToNat L b + if b L then 2 ^ L else 0) r = b r
    have hlt := bitsToNat_lt L b
    by_cases hrL : r = L
    · subst hrL
      have hdiv0 : bitsToNat r b / 2 ^ r = 0 := Nat.div_eq_of_lt hlt
      split_ifs with hb
      · rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity), hdiv0,
          zero_add, hb]; rfl
      · have hbf : b r = false := Bool.eq_false_iff.2 hb
        rw [add_zero, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0, hbf]; rfl
    · have hr' : r < L := by omega
      split_ifs with hb
      · have h2 : 2 ^ L = 2 ^ r * 2 ^ (L - r) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hpos : 0 < L - r := by omega
        have heven : 2 ∣ 2 ^ (L - r) := dvd_pow_self 2 (by omega)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h2, Nat.add_mul_div_left _ _ (by positivity)]
        obtain ⟨q, hq⟩ := heven
        rw [hq, Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mul_mod_self_left, ← Nat.and_one_is_mod,
          Nat.and_comm _ 1, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
        exact ih r hr'
      · rw [add_zero]; exact ih r hr'

theorem eq_of_testBit_eq_lt {L a b : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (h : ∀ r < L, Nat.testBit a r = Nat.testBit b r) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < L
  · exact h r hr
  · have ha0 : Nat.testBit a r = false :=
      Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hb0 : Nat.testBit b r = false :=
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [ha0, hb0]

/-- The factor `f_σ^(i)` of `ks_w` (`paper.md:434`): product over negative blocks `j` overlapping
`A_w^(i)` of the sum of `y_τ^(j)` over all `τ` consistent with `σ` on `A_w^(i) ∩ B_w^(j)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def knapsackFactor {d : ℕ} {R : Type*} [CommSemiring R] (w : Fin d → ℤ)
    (i : Fin d) (σ : Fin (2 ^ (w i).natAbs)) : MvPolynomial (WordVar w) R :=
  ∏ j ∈ (wordNeg w).filter (fun j => (posIndexSet w i ∩ negIndexSet w j).Nonempty),
    ∑ τ : Fin (2 ^ (w j).natAbs) with consistentBits w i j σ τ, X ⟨j, τ⟩

/-- Weighted knapsack polynomial `ks_{w, α}` (`paper.md:450`):
`ks_{w, α} = (∑_{i ∈ P_w} α_i ∑_σ x_σ^(i) f_σ^(i)) - β`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def knapsackPolyWeighted {d : ℕ} {R : Type*} [CommRing R] (w : Fin d → ℤ)
    (α : Fin d → R) (β : R) : MvPolynomial (WordVar w) R :=
  (∑ i ∈ wordPos w, MvPolynomial.C (α i) *
    ∑ σ : Fin (2 ^ (w i).natAbs), X ⟨i, σ⟩ * knapsackFactor w i σ) - MvPolynomial.C β

theorem knapsackFactor_eq_prod {d : ℕ} {R : Type*} [CommSemiring R] (w : Fin d → ℤ)
    (i : Fin d) (σ : Fin (2 ^ (w i).natAbs)) :
    knapsackFactor (R := R) w i σ =
      ∏ j ∈ (wordNeg w).filter (fun j => (posIndexSet w i ∩ negIndexSet w j).Nonempty),
        ∑ τ : Fin (2 ^ (w j).natAbs) with consistentBits w i j σ τ, X ⟨j, τ⟩ := rfl

theorem knapsackPolyWeighted_eq_sub {d : ℕ} {R : Type*} [CommRing R] (w : Fin d → ℤ)
    (α : Fin d → R) (β : R) :
    knapsackPolyWeighted w α β =
      (∑ i ∈ wordPos w, MvPolynomial.C (α i) *
        ∑ σ : Fin (2 ^ (w i).natAbs), X ⟨i, σ⟩ * knapsackFactor w i σ) - MvPolynomial.C β := rfl

theorem knapsackPolyWeighted_map {d : ℕ} {F F' : Type*} [CommRing F] [CommRing F']
    [Algebra F F'] (w : Fin d → ℤ) (α : Fin d → F) (β : F') :
    knapsackPolyWeighted w (fun i => algebraMap F F' (α i)) β =
      MvPolynomial.map (algebraMap F F')
        (∑ i ∈ wordPos w, MvPolynomial.C (α i) *
          ∑ σ : Fin (2 ^ (w i).natAbs), X ⟨i, σ⟩ * knapsackFactor w i σ) - MvPolynomial.C β := by
  simp only [knapsackPolyWeighted, knapsackFactor, map_sum, map_mul, map_prod, map_C, map_X]

/-- Unweighted knapsack polynomial `ks_w` (`paper.md:442`, `α ≡ 1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def knapsackPoly {d : ℕ} {R : Type*} [CommRing R] (w : Fin d → ℤ) (β : R) :
    MvPolynomial (WordVar w) R :=
  knapsackPolyWeighted w (fun _ => 1) β

/-- Given `T ⊆ N_w`, a negative-block choice `m : BlockChoice Sigma.fst T`, and `i ∈ U_T`, the
unique positive-block string `σ*(m, i) : Fin (2 ^ |w_i|)` consistent with `m` on every
overlapping `j ∈ T`. -/
@[nolint defsWithUnderscore]
noncomputable def consistentPosIndex {d : ℕ} (w : Fin d → ℤ) {T : Finset (Fin d)}
    (m : BlockChoice (Sigma.fst : WordVar w → Fin d) T) (i : Fin d) :
    Fin (2 ^ (w i).natAbs) := by
  classical
  refine ⟨bitsToNat (w i).natAbs (fun r =>
    if h : ∃ j : T, posOffset w i + r ∈ negIndexSet w j.1 then
      let j := Classical.choose h
      Nat.testBit (m j).1.2.1 (posOffset w i + r - negOffset w j.1)
    else false), bitsToNat_lt _ _⟩

/-- For `i ∈ U_T`, `consistentPosIndex w m i` is the unique `σ` consistent with every `j ∈ T`
overlapping `A_w^(i)`. -/
theorem consistentPosIndex_iff {d : ℕ} {w : Fin d → ℤ} {T : Finset (Fin d)} (hTN : T ⊆ wordNeg w)
    (m : BlockChoice (Sigma.fst : WordVar w → Fin d) T) {i : Fin d} (hi : i ∈ coveredPos w T)
    (σ : Fin (2 ^ (w i).natAbs)) :
    (∀ (j : T), ∀ t ∈ posIndexSet w i ∩ negIndexSet w j.1,
      Nat.testBit σ.1 (t - posOffset w i) = Nat.testBit (m j).1.2.1 (t - negOffset w j.1)) ↔
    σ = consistentPosIndex w m i := by
  classical
  have hcov : posIndexSet w i ⊆ T.biUnion (negIndexSet w) := (Finset.mem_filter.1 hi).2
  constructor
  · intro hcons
    apply Fin.ext
    refine eq_of_testBit_eq_lt σ.2 (consistentPosIndex w m i).2 fun r hr => ?_
    simp only [consistentPosIndex, testBit_bitsToNat _ _ r hr]
    have htA : posOffset w i + r ∈ posIndexSet w i := by
      simp only [posIndexSet, Finset.mem_Ico]; omega
    obtain ⟨j, hjT, htB⟩ := Finset.mem_biUnion.1 (hcov htA)
    have hex : ∃ j' : T, posOffset w i + r ∈ negIndexSet w j'.1 := ⟨⟨j, hjT⟩, htB⟩
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have h1 := hcons (Classical.choose hex) (posOffset w i + r) (Finset.mem_inter.2 ⟨htA, hch⟩)
    simpa [Nat.add_sub_cancel_left] using h1
  · rintro rfl j t ht
    obtain ⟨htA, htB⟩ := Finset.mem_inter.1 ht
    have hbounds := Finset.mem_Ico.1 htA
    have hr : t - posOffset w i < (w i).natAbs := by omega
    simp only [consistentPosIndex, testBit_bitsToNat _ _ _ hr]
    have hadd : posOffset w i + (t - posOffset w i) = t := by omega
    have hex : ∃ j' : T, posOffset w i + (t - posOffset w i) ∈ negIndexSet w j'.1 :=
      ⟨j, hadd.symm ▸ htB⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = j := by
      set j' : T := Classical.choose hex
      have hspec : posOffset w i + (t - posOffset w i) ∈ negIndexSet w j'.1 :=
        Classical.choose_spec hex
      have htB' : t ∈ negIndexSet w j'.1 := hadd ▸ hspec
      by_contra hne
      have hne' : j'.1 ≠ j.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.1
        (pairwiseDisjoint_negIndexSet w (hTN j'.2) (hTN j.2) hne') htB' htB
    rw [hch, hadd]

/-- The restriction map `τ_{m_T}` (`paper.md:464`): keeps positive-block variables unchanged, sets
the chosen negative-block variables `m j` (`j ∈ T`) to `1`, and sets all other negative-block
variables to `0`. -/
@[nolint defsWithUnderscore]
noncomputable def tauSubst {d : ℕ} {R : Type*} [CommSemiring R] (w : Fin d → ℤ)
    (T : Finset (Fin d)) (m : BlockChoice (Sigma.fst : WordVar w → Fin d) T) :
    WordVar w → MvPolynomial (WordVar w) R := fun v =>
  by
    classical
    exact if v.1 ∈ wordPos w then X v
    else if h : v.1 ∈ T then if (m ⟨v.1, h⟩).1 = v then 1 else 0
    else 0

theorem tauSubst_apply {d : ℕ} {R : Type*} [CommSemiring R] (w : Fin d → ℤ)
    (T : Finset (Fin d)) (m : BlockChoice (Sigma.fst : WordVar w → Fin d) T) (v : WordVar w) :
    tauSubst (R := R) w T m v =
      if v.1 ∈ wordPos w then X v
      else if h : v.1 ∈ T then if (m ⟨v.1, h⟩).1 = v then 1 else 0
      else 0 := by
  classical
  simp [tauSubst]

/-- Under `τ_{m_T}`, `ks_{w, α}` restricts identically to `(∑_{i ∈ U_T} α_i x_{σ*(m,i)}^(i)) - β`
(`paper.md:469, 488`). -/
theorem aeval_tauSubst_knapsackPolyWeighted {d : ℕ} {R : Type*} [CommRing R] {w : Fin d → ℤ}
    (hw : IsBalancedWord w) {T : Finset (Fin d)} (hTN : T ⊆ wordNeg w)
    (m : BlockChoice (Sigma.fst : WordVar w → Fin d) T) (α : Fin d → R) (β : R) :
    aeval (tauSubst (R := R) w T m) (knapsackPolyWeighted w α β) =
      (∑ i ∈ coveredPos w T,
        MvPolynomial.C (α i) * X ⟨i, consistentPosIndex w m i⟩) - MvPolynomial.C β := by
  classical
  simp only [knapsackPolyWeighted, map_sub, aeval_C, algebraMap_eq, map_sum, map_mul]
  congr 1
  -- Evaluate `aeval (tauSubst w T m) (knapsackFactor w i σ)` for each `i ∈ P_w, σ`.
  have hfac : ∀ i ∈ wordPos w, ∀ σ : Fin (2 ^ (w i).natAbs),
      aeval (tauSubst (R := R) w T m) (knapsackFactor (R := R) w i σ) =
        if i ∈ coveredPos w T ∧ σ = consistentPosIndex w m i then 1 else 0 := by
    intro i hi σ
    simp only [knapsackFactor, map_prod, map_sum, aeval_X]
    -- Every overlapping `j ∈ N_w` must belong to `T` iff `i ∈ coveredPos w T`.
    have hcov_iff : i ∈ coveredPos w T ↔
        ∀ j ∈ wordNeg w, (posIndexSet w i ∩ negIndexSet w j).Nonempty → j ∈ T := by
      simp only [coveredPos, Finset.mem_filter, hi, true_and]
      constructor
      · intro hsub j hjN ⟨t, ht⟩
        obtain ⟨htA, htB⟩ := Finset.mem_inter.1 ht
        obtain ⟨j', hj'T, htB'⟩ := Finset.mem_biUnion.1 (hsub htA)
        by_contra hjT
        have hne : j' ≠ j := fun h => hjT (h ▸ hj'T)
        exact Finset.disjoint_left.1 (pairwiseDisjoint_negIndexSet w (hTN hj'T) hjN hne) htB' htB
      · intro hall t htA
        have htN : t ∈ (wordNeg w).biUnion (negIndexSet w) := by
          have h1 : i ∈ coveredPos w (wordNeg w) := coveredPos_wordNeg_eq hw ▸ hi
          exact (Finset.mem_filter.1 h1).2 htA
        obtain ⟨j, hjN, htB⟩ := Finset.mem_biUnion.1 htN
        exact Finset.mem_biUnion.2 ⟨j, hall j hjN ⟨t, Finset.mem_inter.2 ⟨htA, htB⟩⟩, htB⟩
    by_cases hiU : i ∈ coveredPos w T
    · have hallT := hcov_iff.1 hiU
      -- For each overlapping `j`, the inner sum evaluates to `1` if `consistentBits` holds at `m
      -- j`, else `0`.
      have hterm : ∀ j ∈ (wordNeg w).filter
          (fun j => (posIndexSet w i ∩ negIndexSet w j).Nonempty),
          (∑ τ : Fin (2 ^ (w j).natAbs) with consistentBits w i j σ τ,
            tauSubst (R := R) w T m ⟨j, τ⟩) =
          if hT : j ∈ T then
            if ∀ t ∈ posIndexSet w i ∩ negIndexSet w j,
              Nat.testBit σ.1 (t - posOffset w i) =
                Nat.testBit (m ⟨j, hT⟩).1.2.1 (t - negOffset w j)
            then 1 else 0
          else 0 := by
        intro j hj
        obtain ⟨hjN, hjne⟩ := Finset.mem_filter.1 hj
        have hjT : j ∈ T := hallT j hjN hjne
        have hjnotP : j ∉ wordPos w := by
          rw [← Finset.mem_compl, compl_wordPos]; exact hjN
        let mj := m ⟨j, hjT⟩
        let τ0 : Fin (2 ^ (w j).natAbs) :=
          ⟨mj.1.2.1, Nat.lt_of_lt_of_eq mj.1.2.2 (congrArg (fun x => 2 ^ (w x).natAbs) mj.2)⟩
        have hmjeq : ∀ τ : Fin (2 ^ (w j).natAbs), (mj.1 = ⟨j, τ⟩) ↔ τ = τ0 := fun τ => by
          constructor
          · intro h; apply Fin.ext; exact congrArg (fun v : WordVar w => v.2.1) h.symm
          · rintro rfl
            rcases mj with ⟨⟨j', a⟩, hj'⟩
            dsimp at hj'
            subst hj'
            rfl
        have hsum_eq : (∑ τ : Fin (2 ^ (w j).natAbs) with consistentBits w i j σ τ,
            tauSubst (R := R) w T m ⟨j, τ⟩) =
            ∑ τ : Fin (2 ^ (w j).natAbs) with consistentBits w i j σ τ,
              if τ = τ0 then (1 : MvPolynomial (WordVar w) R) else 0 := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [tauSubst, hjnotP, ↓reduceIte, hjT, ↓reduceDIte, mj, hmjeq]
        rw [hsum_eq, Finset.sum_ite_eq']
        simp only [hjT, ↓reduceDIte]
        simp [τ0, mj, consistentBits]
      rw [Finset.prod_congr rfl hterm]
      by_cases hσ : σ = consistentPosIndex w m i
      · simp only [hiU, hσ, and_self, ↓reduceIte]
        refine Finset.prod_eq_one fun j hj => ?_
        have hjT : j ∈ T := hallT j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2
        have hcons := (consistentPosIndex_iff hTN m hiU σ).2 hσ ⟨j, hjT⟩
        dsimp only at hcons
        rw [hσ] at hcons
        simp only [hjT, ↓reduceDIte]
        split_ifs with h
        · rfl
        · exact absurd hcons h
      · have hnot : ¬ (i ∈ coveredPos w T ∧ σ = consistentPosIndex w m i) := fun h => hσ h.2
        simp only [hnot, ↓reduceIte]
        have hnotall := mt (consistentPosIndex_iff hTN m hiU σ).1 hσ
        push Not at hnotall
        obtain ⟨j, t, ht, hne⟩ := hnotall
        have hjmem : j.1 ∈ (wordNeg w).filter
            (fun j' => (posIndexSet w i ∩ negIndexSet w j').Nonempty) :=
          Finset.mem_filter.2 ⟨hTN j.2, ⟨t, ht⟩⟩
        refine Finset.prod_eq_zero hjmem ?_
        have hnot_j : ¬ ∀ t' ∈ posIndexSet w i ∩ negIndexSet w j.1,
            Nat.testBit σ.1 (t' - posOffset w i) =
              Nat.testBit (m j).1.2.1 (t' - negOffset w j.1) :=
          fun h => hne (h t ht)
        simp only [j.2, ↓reduceDIte, hnot_j, ↓reduceIte]
    · have hnot : ¬ (i ∈ coveredPos w T ∧ σ = consistentPosIndex w m i) := fun h => hiU h.1
      simp only [hnot, ↓reduceIte]
      have hnotall := mt hcov_iff.2 hiU
      push Not at hnotall
      obtain ⟨j, hjN, hjne, hjnotT⟩ := hnotall
      have hjnotP : j ∉ wordPos w := by rw [← Finset.mem_compl, compl_wordPos]; exact hjN
      refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hjN, hjne⟩) ?_
      refine Finset.sum_eq_zero fun τ _ => ?_
      simp [tauSubst, hjnotP, hjnotT]
  -- Now simplify the outer sum over `i ∈ wordPos w`.
  have houter : ∀ i ∈ wordPos w,
      MvPolynomial.C (α i) * ∑ σ : Fin (2 ^ (w i).natAbs),
        aeval (tauSubst (R := R) w T m) (X (R := R) (⟨i, σ⟩ : WordVar w)) *
          aeval (tauSubst (R := R) w T m) (knapsackFactor (R := R) w i σ) =
      if i ∈ coveredPos w T then MvPolynomial.C (α i) * X ⟨i, consistentPosIndex w m i⟩ else 0 := by
    intro i hi
    simp_rw [hfac i hi]
    by_cases hiU : i ∈ coveredPos w T
    · simp only [hiU, ↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single (consistentPosIndex w m i)]
      · simp [tauSubst, hi]
      · intro σ _ hne; simp [hne]
      · intro hnot; exact absurd (mem_univ _) hnot
    · simp [hiU]
  rw [Finset.sum_congr rfl houter, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, coveredPos, and_iff_right_iff_imp]
  intro h; exact h.1

/-! ### Lemma 23: Random Restrictions of `ks_{w, α}` over Positive Characteristic -/

/-- The multilinear polynomial `f_{α, T, m_T}` agreeing with `1 / τ_{m_T}(ks_{w, α})` on `{0, 1}`
(`paper.md:488`). -/
@[nolint defsWithUnderscore]
noncomputable def restrictedKnapsackInv {d : ℕ} {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    (w : Fin d → ℤ) (T : Finset (Fin d)) (m : BlockChoice (Sigma.fst : WordVar w → Fin d) T)
    (α : Fin d → F) (β : F') : MvPolynomial (WordVar w) F' :=
  multilinearExtension fun x : WordVar w → Bool =>
    ((∑ i ∈ coveredPos w T,
        algebraMap F F' (α i) * bitVal F' (x ⟨i, consistentPosIndex w m i⟩)) - β)⁻¹

/-- Renaming variables by an injective function preserves multilinearity. -/
theorem isMultilinear_rename_of_injective {σ τ R : Type*} [CommSemiring R]
    {f : σ → τ} (hf : Function.Injective f) {p : MvPolynomial σ R} (hp : IsMultilinear p) :
    IsMultilinear (rename f p) := by
  classical
  intro j
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun d hd => ?_
  have hex : ∃ m ∈ p.support, m.mapDomain f = d := by
    by_contra h
    push Not at h
    have h0 : (rename f p).coeff d = 0 := coeff_rename_eq_zero _ _ _ fun m hm =>
      Finsupp.notMem_support_iff.1 fun hmem => h m hmem hm
    exact (mem_support_iff.1 hd) h0
  obtain ⟨m, hm, rfl⟩ := hex
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [Finsupp.mapDomain_apply_of_injective hf]
    exact (MvPolynomial.degreeOf_eq_sup i p ▸
      Finset.le_sup (f := fun s : σ →₀ ℕ => s i) hm).trans (hp i)
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hj]; omega

/-- `restrictedKnapsackInv` equals the variable-renamed `restrictedLinearInversePoly` on
`coveredPos w T`. -/
theorem restrictedKnapsackInv_eq_rename {d : ℕ} {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    (w : Fin d → ℤ) (T : Finset (Fin d)) (m : BlockChoice (Sigma.fst : WordVar w → Fin d) T)
    (α : Fin d → F) (β : F') :
    restrictedKnapsackInv w T m α β =
      rename (fun i : Fin d => (⟨i, consistentPosIndex w m i⟩ : WordVar w))
        (restrictedLinearInversePoly α β (coveredPos w T)) := by
  classical
  have hinj : Function.Injective (fun i : Fin d => (⟨i, consistentPosIndex w m i⟩ : WordVar w)) :=
    fun i₁ i₂ h => congrArg Sigma.fst h
  refine eq_of_isMultilinear_of_eval_bitPoint_eq ?_ ?_ fun x => ?_
  · exact (isMultilinear_iff_mem_restrictDegree _).2 (multilinearExtension_mem_restrictDegree _)
  · exact isMultilinear_rename_of_injective hinj
      (isMultilinear_restrictedLinearInversePoly α β (coveredPos w T))
  · rw [restrictedKnapsackInv, eval_multilinearExtension, eval_rename]
    have hcomp : bitPoint (R := F') x ∘
          (fun i : Fin d => (⟨i, consistentPosIndex w m i⟩ : WordVar w)) =
        bitPoint (R := F') (fun i : Fin d => x ⟨i, consistentPosIndex w m i⟩) := by
      funext i; rfl
    rw [hcomp, eval_bitPoint_restrictedLinearInversePoly]

/-- **Lemma 23 (`paper.md:485-508`)**: for any word `w : Fin d → ℤ` (in particular any balanced
word), any finite set `S ⊆ F`, and `β ∈ F' \ range (algebraMap F F')`, letting `m = |P_w|` and
`γ = |N_w| + ∑_{j ∈ N_w} |w_j|`, the number of coefficient vectors `α ∈ S^{P_w}` for which *some*
`T ⊆ N_w` and *some* set-multilinear monomial `m_T` on `w|_T` has
`(restrictedKnapsackInv w T m_T α β).totalDegree < |U_T|` is strictly less than
`2 ^ (γ + m) * |S|^(m - 1)` (i.e. probability `< 2 ^ (γ + m) / |S|` when `S.Nonempty`). -/
theorem lemma_23_knapsack_random_restrictions {d : ℕ} {F F' : Type*} [Field F] [Field F']
    [Algebra F F'] {w : Fin d → ℤ}
    {β : F'} (hβ : β ∉ Set.range (algebraMap F F'))
    (S : Finset F) (hS : S.Nonempty) :
    let m := (wordPos w).card
    let γ := (wordNeg w).card + ∑ j ∈ wordNeg w, (w j).natAbs
    ((Fintype.piFinset fun _ : wordPos w => S).filter fun α : wordPos w → F =>
      ∃ (T : Finset (Fin d)) (_hT : T ⊆ wordNeg w)
        (mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T),
        (restrictedKnapsackInv w T mT
          (fun i => if hi : i ∈ wordPos w then α ⟨i, hi⟩ else 0) β).totalDegree <
          (coveredPos w T).card).card * S.card <
      2 ^ (γ + m) * S.card ^ m := by
  classical
  dsimp only
  set m := (wordPos w).card
  set γ := (wordNeg w).card + ∑ j ∈ wordNeg w, (w j).natAbs
  let extendα (α : wordPos w → F) : Fin d → F := fun i =>
    if hi : i ∈ wordPos w then α ⟨i, hi⟩ else 0
  let badPair (T : Finset (Fin d)) (mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T) :
      Finset (wordPos w → F) :=
    (Fintype.piFinset fun _ : wordPos w => S).filter fun α =>
      (restrictedKnapsackInv w T mT (extendα α) β).totalDegree < (coveredPos w T).card
  -- For each fixed `(T, mT)` with `T ⊆ wordNeg w`, `(badPair T mT).card * S.card < 2^m * S.card^m`.
  have hsingle : ∀ (T : Finset (Fin d)) (hT : T ⊆ wordNeg w)
      (mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T),
      (badPair T mT).card * S.card < 2 ^ m * S.card ^ m := by
    intro T hT mT
    have hUT_sub : coveredPos w T ⊆ wordPos w := Finset.filter_subset _ _
    let eP : Fin m ≃ wordPos w := (Fintype.equivFinOfCardEq (Fintype.card_coe (wordPos w))).symm
    let U' : Finset (Fin m) := (coveredPos w T).preimage (fun r => (eP r).1)
      (fun r₁ _ r₂ _ h => eP.injective (Subtype.ext h))
    have hU'_card : U'.card = (coveredPos w T).card := by
      refine Finset.card_bij (fun r _ => (eP r).1)
        (fun r hr => Finset.mem_preimage (f := fun r => (eP r).1).1 hr)
        (fun r₁ _ r₂ _ h => eP.injective (Subtype.ext h)) ?_
      intro i hi
      refine ⟨eP.symm ⟨i, hUT_sub hi⟩, ?_, by simp⟩
      exact Finset.mem_preimage.2 (by simpa using hi)
    -- `totalDegree (restrictedKnapsackInv ...)` equals `totalDegree (restrictedLinearInversePoly
    -- ...)`!
    have hdeg_eq : ∀ α : wordPos w → F,
        (restrictedKnapsackInv w T mT (extendα α) β).totalDegree =
        (restrictedLinearInversePoly (fun r : Fin m => α (eP r)) β U').totalDegree := by
      intro α
      rw [restrictedKnapsackInv_eq_rename]
      have hinj1 : Function.Injective
          (fun i : Fin d => (⟨i, consistentPosIndex w mT i⟩ : WordVar w)) :=
        fun i₁ i₂ h => congrArg Sigma.fst h
      rw [totalDegree_rename_of_injective hinj1]
      let eU : U' ≃ coveredPos w T :=
        { toFun := fun r =>
            ⟨(eP r.1).1, Finset.mem_preimage (f := fun r => (eP r).1).1 r.2⟩
          invFun := fun i => ⟨eP.symm ⟨i.1, hUT_sub i.2⟩,
            Finset.mem_preimage.2 (by simp [i.2])⟩
          left_inv := fun r => by ext; simp
          right_inv := fun i => by ext; simp }
      let e1 : Fin (coveredPos w T).card ≃ coveredPos w T :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
      let eCast : Fin U'.card ≃ Fin (coveredPos w T).card := (Fin.castOrderIso hU'_card).toEquiv
      let e2 : Fin U'.card ≃ U' := eCast.trans (e1.trans eU.symm)
      rw [totalDegree_restrictedLinearInversePoly _ β (coveredPos w T) e1,
        totalDegree_restrictedLinearInversePoly _ β U' e2]
      have hlin : rename eCast (linearInversePoly (fun j => α (eP (e2 j).1)) β) =
          linearInversePoly (fun j => extendα α (e1 j).1) β := by
        refine eq_of_isMultilinear_of_eval_bitPoint_eq
          (isMultilinear_rename_of_injective eCast.injective
            (isMultilinear_linearInversePoly _ _))
          (isMultilinear_linearInversePoly _ _) fun x => ?_
        rw [eval_rename]
        have hcomp : bitPoint (R := F') x ∘ eCast = bitPoint (R := F') (fun j => x (eCast j)) := by
          funext j; rfl
        rw [hcomp, eval_bitPoint_linearInversePoly, eval_bitPoint_linearInversePoly]
        congr 2
        refine Fintype.sum_equiv eCast _ _ fun j => ?_
        have hval : (eP (e2 j).1).1 = (e1 (eCast j)).1 := by
          simp [e2, eCast, eU]
        have hmem : (e1 (eCast j)).1 ∈ wordPos w := hUT_sub (e1 (eCast j)).2
        have hαeq : extendα α (e1 (eCast j)).1 = α (eP (e2 j).1) := by
          simp only [extendα, hmem, ↓reduceDIte]
          congr 1
          exact Subtype.ext hval.symm
        rw [hαeq]
      rw [← hlin, totalDegree_rename_of_injective eCast.injective]
    -- Apply `lemma_17_random_linear_inverse_degree_lt` on the `U'.card` coordinates of `U'`,
    -- and sum over the remaining `m - U'.card` free coordinates in `S`!
    let Ucard := U'.card
    have hcard_bad : (badPair T mT).card =
        ((Fintype.piFinset fun _ : Fin m => S).filter fun v : Fin m → F =>
          (restrictedLinearInversePoly v β U').totalDegree < U'.card).card := by
      refine Finset.card_bij (fun α _ => fun r => α (eP r)) ?_ ?_ ?_
      · intro α hα
        obtain ⟨hαS, hlt⟩ := Finset.mem_filter.1 hα
        refine Finset.mem_filter.2
          ⟨Fintype.mem_piFinset.2 fun r => Fintype.mem_piFinset.1 hαS (eP r), ?_⟩
        rw [← hdeg_eq α, hU'_card]; exact hlt
      · intro α₁ _ α₂ _ hEq
        funext i
        have := congrFun hEq (eP.symm i)
        simpa using this
      · intro v hv
        obtain ⟨hvS, hlt⟩ := Finset.mem_filter.1 hv
        refine ⟨fun i => v (eP.symm i), Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
          Fintype.mem_piFinset.1 hvS (eP.symm i), ?_⟩, by funext r; simp⟩
        rw [hdeg_eq (fun i => v (eP.symm i)), ← hU'_card]
        simpa using hlt
    rw [hcard_bad]
    -- Split `Fin m → F` into `U' → F` and `{r // r ∉ U'} → F`.
    let eUfin : Fin Ucard ≃ U' := (Fintype.equivFinOfCardEq (Fintype.card_coe U')).symm
    let badU : Finset (Fin Ucard → F) :=
      (Fintype.piFinset fun _ : Fin Ucard => S).filter fun a =>
        (linearInversePoly a β).totalDegree < Ucard
    have hprod_card : ((Fintype.piFinset fun _ : Fin m => S).filter fun v : Fin m → F =>
        (restrictedLinearInversePoly v β U').totalDegree < U'.card).card =
        badU.card * S.card ^ (m - Ucard) := by
      have hcompl_card : Fintype.card {r : Fin m // r ∉ U'} = m - Ucard := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      have hcard_rest : (Fintype.piFinset fun _ : {r : Fin m // r ∉ U'} => S).card =
          S.card ^ (m - Ucard) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcompl_card]
      rw [← hcard_rest, ← Finset.card_product]
      refine Finset.card_bij
        (fun v _ => (fun k => v (eUfin k).1, fun r => v r.1)) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvS, hlt⟩ := Finset.mem_filter.1 hv
        refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k =>
          Fintype.mem_piFinset.1 hvS _, ?_⟩, Fintype.mem_piFinset.2 fun r =>
          Fintype.mem_piFinset.1 hvS _⟩
        rw [totalDegree_restrictedLinearInversePoly v β U' eUfin] at hlt
        exact hlt
      · intro v₁ _ v₂ _ hEq
        funext r
        by_cases hr : r ∈ U'
        · have := congrFun (congrArg Prod.fst hEq) (eUfin.symm ⟨r, hr⟩)
          simpa using this
        · exact congrFun (congrArg Prod.snd hEq) ⟨r, hr⟩
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
        obtain ⟨hp1S, hlt⟩ := Finset.mem_filter.1 hp1
        let v : Fin m → F := fun r =>
          if hr : r ∈ U' then p.1 (eUfin.symm ⟨r, hr⟩) else p.2 ⟨r, hr⟩
        refine ⟨v, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun r => ?_, ?_⟩, ?_⟩
        · dsimp [v]; split_ifs
          · exact Fintype.mem_piFinset.1 hp1S _
          · exact Fintype.mem_piFinset.1 hp2 _
        · rw [totalDegree_restrictedLinearInversePoly v β U' eUfin]
          have hfun : (fun k : Fin Ucard => v (eUfin k).1) = p.1 := by
            funext k; simp [v, (eUfin k).2]
          rw [hfun]
          exact hlt
        · ext k
          · simp [v, (eUfin k).2]
          · simp [v, k.2]
    rw [hprod_card]
    have hUle : Ucard ≤ m := (Finset.card_le_univ U').trans (by simp)
    have h17q := lemma_17_random_linear_inverse_degree_lt (n := Ucard) hβ S
    have hSpos : 0 < S.card := Finset.card_pos.2 hS
    have hSq : (0 : ℚ≥0) < (S.card : ℚ≥0) := Nat.cast_pos.2 hSpos
    have hSpowq : (0 : ℚ≥0) < (S.card ^ Ucard : ℚ≥0) := pow_pos hSq _
    rw [div_le_div_iff₀ hSpowq hSq] at h17q
    have h17nat : badU.card * S.card ≤ (2 ^ Ucard - 1) * S.card ^ Ucard := by
      exact_mod_cast h17q
    have h17 : badU.card * S.card < 2 ^ Ucard * S.card ^ Ucard := by
      have h2pos : 1 ≤ 2 ^ Ucard := Nat.one_le_two_pow
      have hSpow_pos : 0 < S.card ^ Ucard := pow_pos hSpos _
      have hlt_pow : (2 ^ Ucard - 1) * S.card ^ Ucard < 2 ^ Ucard * S.card ^ Ucard :=
        Nat.mul_lt_mul_of_pos_right (by omega) hSpow_pos
      omega
    have hpow_split : S.card ^ m = S.card ^ Ucard * S.card ^ (m - Ucard) := by
      rw [← pow_add, Nat.add_sub_of_le hUle]
    have h2le : 2 ^ Ucard ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hUle
    calc badU.card * S.card ^ (m - Ucard) * S.card
        = (badU.card * S.card) * S.card ^ (m - Ucard) := by ring
      _ < (2 ^ Ucard * S.card ^ Ucard) * S.card ^ (m - Ucard) :=
          Nat.mul_lt_mul_of_pos_right h17 (by positivity)
      _ = 2 ^ Ucard * (S.card ^ Ucard * S.card ^ (m - Ucard)) := by ring
      _ = 2 ^ Ucard * S.card ^ m := by rw [hpow_split]
      _ ≤ 2 ^ m * S.card ^ m := Nat.mul_le_mul_right _ h2le
  -- Union bound over `T ∈ (wordNeg w).powerset` and `mT : BlockChoice Sigma.fst T`.
  have hsub_union : ((Fintype.piFinset fun _ : wordPos w => S).filter fun α : wordPos w → F =>
      ∃ (T : Finset (Fin d)) (_hT : T ⊆ wordNeg w)
        (mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T),
        (restrictedKnapsackInv w T mT (extendα α) β).totalDegree < (coveredPos w T).card) ⊆
      (wordNeg w).powerset.biUnion fun T =>
        (Finset.univ : Finset (BlockChoice (Sigma.fst : WordVar w → Fin d) T)).biUnion
          fun mT => badPair T mT := by
    intro α hα
    obtain ⟨hαS, T, hT, mT, hlt⟩ := Finset.mem_filter.1 hα
    exact Finset.mem_biUnion.2 ⟨T, Finset.mem_powerset.2 hT,
      Finset.mem_biUnion.2 ⟨mT, mem_univ mT, Finset.mem_filter.2 ⟨hαS, hlt⟩⟩⟩
  have hcard_choice : ∀ T ∈ (wordNeg w).powerset,
      Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) T) ≤
        2 ^ (∑ j ∈ wordNeg w, (w j).natAbs) := fun T hT => by
    rw [MvPolynomial.card_blockChoice]
    have hfib : ∀ j : Fin d, Fintype.card {x : WordVar w // x.1 = j} = 2 ^ (w j).natAbs :=
      fun j => by
      have heq : Fintype.card {x : WordVar w // x.1 = j} = Fintype.card (Fin (2 ^ (w j).natAbs)) :=
        Fintype.card_congr
          { toFun := fun x =>
              ⟨x.1.2.1, Nat.lt_of_lt_of_eq x.1.2.2 (congrArg (fun t => 2 ^ (w t).natAbs) x.2)⟩
            invFun := fun σ => ⟨⟨j, σ⟩, rfl⟩
            left_inv := fun ⟨⟨j', σ⟩, hj⟩ => by dsimp at hj; subst hj; rfl
            right_inv := fun _ => rfl }
      simpa using heq
    simp_rw [hfib, Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (by norm_num)
      (Finset.sum_le_sum_of_subset (Finset.mem_powerset.1 hT))
  have hne_pow : ((wordNeg w).powerset).Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hne_ch : ∀ T : Finset (Fin d),
      (Finset.univ : Finset (BlockChoice (Sigma.fst : WordVar w → Fin d) T)).Nonempty := fun T => by
    have hne : Nonempty (BlockChoice (Sigma.fst : WordVar w → Fin d) T) :=
      ⟨fun j => ⟨⟨j.1, ⟨0, by positivity⟩⟩, rfl⟩⟩
    exact @Finset.univ_nonempty _ _ hne
  calc _ ≤ ((wordNeg w).powerset.biUnion fun T =>
          (Finset.univ : Finset (BlockChoice (Sigma.fst : WordVar w → Fin d) T)).biUnion
            fun mT => badPair T mT).card * S.card :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub_union)
    _ ≤ (∑ T ∈ (wordNeg w).powerset,
          ∑ mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T, (badPair T mT).card) * S.card := by
        refine Nat.mul_le_mul_right _ ((Finset.card_biUnion_le).trans ?_)
        exact Finset.sum_le_sum fun T _ => Finset.card_biUnion_le
    _ = ∑ T ∈ (wordNeg w).powerset,
          ∑ mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T,
            (badPair T mT).card * S.card := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_mul _ _ _
    _ < ∑ T ∈ (wordNeg w).powerset,
          ∑ _mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T,
            (2 ^ m * S.card ^ m) := by
        refine Finset.sum_lt_sum_of_nonempty hne_pow fun T hT => ?_
        exact Finset.sum_lt_sum_of_nonempty (hne_ch T) fun mT _ =>
          hsingle T (Finset.mem_powerset.1 hT) mT
    _ ≤ ∑ _T ∈ (wordNeg w).powerset,
          (2 ^ (∑ j ∈ wordNeg w, (w j).natAbs) * (2 ^ m * S.card ^ m)) := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hcard_choice T hT)
    _ = 2 ^ (γ + m) * S.card ^ m := by
        rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
        simp only [γ, pow_add]
        ring

end Papers.lipics_icalp_2025_22

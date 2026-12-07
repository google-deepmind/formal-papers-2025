module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2510_15923.PLRS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summand Minimality for Positive Linear Recurrence Sequences

This module formalizes summand minimality of generalized Zeckendorf decompositions for
Positive Linear Recurrence Sequences (PLRSs) with weakly decreasing signatures and its
specialization to the `k`-bonacci PLRS in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2510.15923».IsSummandMinimalPLRS`,
  `Papers.«arxiv-2510.15923».isSummandMinimalPLRS_iff`: definition and characterization of
  summand minimality for a PLRS signature.
* `Papers.«arxiv-2510.15923».isSummandMinimalPLRS_of_antitone`: sufficiency direction of
  Theorem 3.14 (Cordwell et al.): every non-degenerate PLRS with weakly decreasing signature
  `c₁ ≥ c₂ ≥ ⋯ ≥ c_L` is summand minimal.
* `Papers.«arxiv-2510.15923».isSummandMinimalPLRS_kbonacciSignature`,
  `Papers.«arxiv-2510.15923».kbonacci_zeckendorf_summand_minimal`,
  `Papers.«arxiv-2510.15923».kbonacci_zeckendorf_summand_minimal_with_x1`: Corollary 3.15
  establishing summand minimality for the `k`-bonacci Zeckendorf decomposition.

## Source correspondence

* Definition 3.13 & Section 3.4 (line 912): `IsSummandMinimalPLRS`, `isSummandMinimalPLRS_iff`.
* Theorem 3.14, sufficiency direction: `isSummandMinimalPLRS_of_antitone` (see
  `PLRSCounterexamples.lean` for the converse counterexample `σ = (1, 2)` and sharpness witness
  `σ = (1, 3)`).
* Corollary 3.15: `isSummandMinimalPLRS_kbonacciSignature`, `kbonacci_zeckendorf_summand_minimal`,
  `kbonacci_zeckendorf_summand_minimal_with_x1`.

## Formalization notes

* Theorem 3.14 (`arXiv:2510.15923v2`, lines 914–916) quotes Cordwell et al. (2018, Theorem 1.1)
  as stating that a PLRS with signature `σ = (c₁, …, c_L)` is summand minimal if and only if
  `c₁ ≥ c₂ ≥ ⋯ ≥ c_L`. Weak decrease is sufficient (`isSummandMinimalPLRS_of_antitone`) but not
  necessary; the counterexample `σ = (1, 2)` is formalized in `PLRSCounterexamples.lean`. Only
  the sufficiency direction is used in the paper to deduce Corollary 3.15 for `σ = (1, …, 1)`.
-/

public section

namespace Papers.arxiv_2510_15923

/-! ### Section 1: Summand Minimality Definition -/

/-- A PLRS signature `σ` is summand minimal if `σ` is non-degenerate (so every `N` admits a unique
generalized Zeckendorf decomposition `plrsGreedy σ N`) and for every positive integer `N` and every
nonnegative integer combination `d : ℕ →₀ ℕ` of `{H_i}_{i ≥ 1}` summing to `N`, the generalized
Zeckendorf summand count `(plrsGreedy σ N).sum` is at most `∑ i ∈ d.support, d i`. -/
def IsSummandMinimalPLRS (σ : PLRSSignature) : Prop :=
  σ.IsNonDegenerate ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ (d : ℕ →₀ ℕ),
      (∀ i ∈ d.support, 1 ≤ i) →
      (∑ i ∈ d.support, d i * plrsSeq σ i = N) →
      (plrsGreedy σ N).sum ≤ ∑ i ∈ d.support, d i

@[grind =]
theorem isSummandMinimalPLRS_iff (σ : PLRSSignature) :
    IsSummandMinimalPLRS σ ↔
      σ.IsNonDegenerate ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ (d : ℕ →₀ ℕ),
          (∀ i ∈ d.support, 1 ≤ i) →
          (∑ i ∈ d.support, d i * plrsSeq σ i = N) →
          (plrsGreedy σ N).sum ≤ ∑ i ∈ d.support, d i :=
  Iff.rfl

/-! ### Section 2: Sufficiency Theorem (`Antitone σ.coeffs → IsSummandMinimalPLRS σ`) -/

private theorem plrsWordVal_block_eq (σ : PLRSSignature) (s : ℕ) (hs : s < σ.length)
    (q ℓ : ℕ) (b : List ℕ) :
    plrsWordVal σ
      ((List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩) ++
        [q] ++ List.replicate ℓ 0 ++ b) =
      (∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (s + 1 + ℓ + b.length - i)) +
        q * plrsSeq σ (ℓ + b.length + 1) + plrsWordVal σ b := by
  let pref := List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs⟩
  let rest := [q] ++ List.replicate ℓ 0 ++ b
  have h1 : pref ++ [q] ++ List.replicate ℓ 0 ++ b = pref ++ rest := by simp [pref, rest]
  rw [h1, plrsWordVal_append]
  have hrest_len : rest.length = 1 + ℓ + b.length := by simp [rest]; omega
  have hrest_val : plrsWordVal σ rest = q * plrsSeq σ (ℓ + b.length + 1) + plrsWordVal σ b := by
    simp [rest, plrsWordVal_cons, plrsWordVal_replicate_zero_append]
  rw [hrest_val]
  have hpref_len : pref.length = s := List.length_ofFn
  rw [hpref_len, hrest_len]
  have hsum : ∑ i ∈ Finset.range s, pref[i]?.getD 0 * plrsSeq σ (s + (1 + ℓ + b.length) - i) =
      ∑ i ∈ Finset.range s, coeffAt σ i * plrsSeq σ (s + 1 + ℓ + b.length - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hget : pref[i]?.getD 0 = coeffAt σ i := by
      rw [List.getElem?_eq_getElem (by simpa [pref] using hi), Option.getD_some]
      simp [pref, coeffAt_of_lt σ (Nat.lt_trans hi hs)]
    rw [hget]
    congr 2
    omega
  rw [hsum]
  ring

/-- Valid nonnegative integer representations `f : ℕ → ℕ` of `N` supported on `{1, …, N}` with
respect to `plrsSeq σ`. -/
private def IsValidRep (σ : PLRSSignature) (N : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ (∀ i, N < i → f i = 0) ∧ ∑ i ∈ Finset.Icc 1 N, f i * plrsSeq σ i = N

private def repSummands (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 N, f i

private def repPotential (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, f (j + 1) * (N + 1) ^ j

private theorem coeff_le_of_isValidRep {σ : PLRSSignature} {N : ℕ} {f : ℕ → ℕ}
    (hf : IsValidRep σ N f) (i : ℕ) : f i ≤ N := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [hf.1]; exact Nat.zero_le N
  · by_cases hiN : i ≤ N
    · have hmem : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hi_pos, hiN⟩
      have h1 : f i * plrsSeq σ i ≤ ∑ j ∈ Finset.Icc 1 N, f j * plrsSeq σ j :=
        Finset.single_le_sum (f := fun j ↦ f j * plrsSeq σ j) (fun _ _ ↦ Nat.zero_le _) hmem
      have hpos : 0 < plrsSeq σ i := plrsSeq_pos σ hi_pos
      have h2 : f i ≤ f i * plrsSeq σ i := Nat.le_mul_of_pos_right _ hpos
      have h3 := hf.2.2
      omega
    · rw [hf.2.1 i (by omega)]; exact Nat.zero_le N

private theorem geom_bound_base (B k : ℕ) (hB : 1 ≤ B) :
    ∑ j ∈ Finset.range k, (B - 1) * B ^ j < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 : (B - 1) * B ^ k + B ^ k = B * B ^ k := by
      cases B with
      | zero => omega
      | succ b => simp [Nat.succ_mul]
    omega

private theorem repPotential_lt {σ : PLRSSignature} {N : ℕ} {f : ℕ → ℕ}
    (hf : IsValidRep σ N f) : repPotential N f < (N + 1) ^ N := by
  have hle : repPotential N f ≤ ∑ j ∈ Finset.range N, N * (N + 1) ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (coeff_le_of_isValidRep hf (j + 1))
  exact lt_of_le_of_lt hle (by simpa using geom_bound_base (N + 1) N (by omega))

private theorem repPotential_strict_increase {σ : PLRSSignature} {N : ℕ} {f g : ℕ → ℕ}
    (hf : IsValidRep σ N f) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hgt : f k < g k) (heq : ∀ i, k < i → i ≤ N → g i = f i) :
    repPotential N f < repPotential N g := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
  have hsplit : ∀ h : ℕ → ℕ, repPotential N h =
      (∑ j ∈ Finset.range k₀, h (j + 1) * (N + 1) ^ j) +
        h (k₀ + 1) * (N + 1) ^ k₀ +
        ∑ j ∈ Finset.Ico (k₀ + 1) N, h (j + 1) * (N + 1) ^ j := by
    intro h
    unfold repPotential
    rw [Finset.range_eq_Ico]
    have u1 : Finset.Ico 0 N = Finset.Ico 0 (k₀ + 1) ∪ Finset.Ico (k₀ + 1) N :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hkN).symm
    have d1 : Disjoint (Finset.Ico 0 (k₀ + 1)) (Finset.Ico (k₀ + 1) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Ico] at hx1 hx2; omega
    rw [u1, Finset.sum_union d1, ← Finset.range_eq_Ico, Finset.sum_range_succ]
  rw [hsplit f, hsplit g]
  have htail : ∑ j ∈ Finset.Ico (k₀ + 1) N, g (j + 1) * (N + 1) ^ j =
      ∑ j ∈ Finset.Ico (k₀ + 1) N, f (j + 1) * (N + 1) ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [heq (j + 1) (by omega) (by omega)]
  have hlow : ∑ j ∈ Finset.range k₀, f (j + 1) * (N + 1) ^ j < (N + 1) ^ k₀ := by
    have hle : ∑ j ∈ Finset.range k₀, f (j + 1) * (N + 1) ^ j ≤
        ∑ j ∈ Finset.range k₀, N * (N + 1) ^ j :=
      Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (coeff_le_of_isValidRep hf (j + 1))
    exact lt_of_le_of_lt hle (by simpa using geom_bound_base (N + 1) k₀ (by omega))
  have hmid : (f (k₀ + 1) + 1) * (N + 1) ^ k₀ ≤ g (k₀ + 1) * (N + 1) ^ k₀ :=
    Nat.mul_le_mul_right _ hgt
  rw [htail]
  have hstep : f (k₀ + 1) * (N + 1) ^ k₀ + (N + 1) ^ k₀ ≤ g (k₀ + 1) * (N + 1) ^ k₀ := by
    simpa [add_mul] using hmid
  omega

private theorem sum_Icc_eq_of_above {a b : ℕ} (w : ℕ → ℕ)
    (h1 : ∀ i, a < i → w i = 0) (h2 : ∀ i, b < i → w i = 0) :
    ∑ i ∈ Finset.Icc 1 a, w i = ∑ i ∈ Finset.Icc 1 b, w i := by
  rcases le_total a b with hab | hba
  · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hab) fun i hib hia ↦ ?_
    rw [Finset.mem_Icc] at hib hia
    exact h1 i (by omega)
  · symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hba) fun i hia hib ↦ ?_
    rw [Finset.mem_Icc] at hia hib
    exact h2 i (by omega)

private theorem isValidRep_of_bounded_sum {σ : PLRSSignature} (hnd : σ.IsNonDegenerate)
    {N M : ℕ} {g : ℕ → ℕ} (hg0 : g 0 = 0) (hgM : ∀ i, M < i → g i = 0)
    (hsum : ∑ i ∈ Finset.Icc 1 M, g i * plrsSeq σ i = N) :
    IsValidRep σ N g ∧ repSummands N g = ∑ i ∈ Finset.Icc 1 M, g i := by
  have hgN : ∀ i, N < i → g i = 0 := by
    intro i hiN
    by_cases hiM : M < i
    · exact hgM i hiM
    · by_contra hgi
      have hi1 : 1 ≤ i := by omega
      have hmem : i ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hi1, by omega⟩
      have h1 : g i * plrsSeq σ i ≤ ∑ j ∈ Finset.Icc 1 M, g j * plrsSeq σ j :=
        Finset.single_le_sum (f := fun j ↦ g j * plrsSeq σ j) (fun _ _ ↦ Nat.zero_le _) hmem
      have hseq : i ≤ plrsSeq σ i := le_plrsSeq_of_isNonDegenerate hnd hi1
      have h2 : i ≤ g i * plrsSeq σ i :=
        le_trans hseq (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hgi))
      omega
  have hval_eq : ∑ i ∈ Finset.Icc 1 N, g i * plrsSeq σ i =
      ∑ i ∈ Finset.Icc 1 M, g i * plrsSeq σ i :=
    sum_Icc_eq_of_above (fun i ↦ g i * plrsSeq σ i)
      (fun i hi ↦ by rw [hgN i hi, zero_mul]) (fun i hi ↦ by rw [hgM i hi, zero_mul])
  have hsum_eq : ∑ i ∈ Finset.Icc 1 N, g i = ∑ i ∈ Finset.Icc 1 M, g i :=
    sum_Icc_eq_of_above g hgN hgM
  exact ⟨⟨hg0, hgN, hval_eq.trans hsum⟩, hsum_eq⟩

private def ptCoeff (idx val i : ℕ) : ℕ :=
  if i = idx then val else 0

private theorem sum_Icc_ptCoeff {M idx val : ℕ} (h1 : 1 ≤ idx) (hM : idx ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, ptCoeff idx val i = val := by
  have hmem : idx ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨h1, hM⟩
  rw [Finset.sum_eq_single idx]
  · simp [ptCoeff]
  · intro b _ hb; simp [ptCoeff, hb]
  · intro h; exact absurd hmem h

private theorem sum_Icc_ptCoeff_mul {M idx val : ℕ} (h1 : 1 ≤ idx) (hM : idx ≤ M)
    (w : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 M, ptCoeff idx val i * w i = val * w idx := by
  have hmem : idx ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨h1, hM⟩
  rw [Finset.sum_eq_single idx]
  · simp [ptCoeff]
  · intro b _ hb; simp [ptCoeff, hb]
  · intro h; exact absurd hmem h

private theorem sum_range_add_Ico {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℕ) :
    (∑ j ∈ Finset.range a, w j) + ∑ j ∈ Finset.Ico a b, w j = ∑ j ∈ Finset.range b, w j := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  have hu : Finset.Ico 0 a ∪ Finset.Ico a b = Finset.Ico 0 b :=
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab
  have hd : Disjoint (Finset.Ico 0 a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Ico] at hx1 hx2; omega
  rw [← Finset.sum_union hd, hu]

private theorem max_support_of_isValidRep {σ : PLRSSignature} {N : ℕ} (hN : 1 ≤ N) {f : ℕ → ℕ}
    (hf : IsValidRep σ N f) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ 0 < f m ∧ ∀ i, m < i → f i = 0 := by
  let S := (Finset.Icc 1 N).filter (fun i ↦ 0 < f i)
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ i ∈ Finset.Icc 1 N, f i * plrsSeq σ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : i ∉ S := by rw [hempty]; simp
      have hfi : f i = 0 := by
        simp only [S, Finset.mem_filter, hi, true_and, not_lt, Nat.le_zero] at hnot
        exact hnot
      rw [hfi, zero_mul]
    rw [hf.2.2] at h0
    omega
  let m := S.max' hS_ne
  have hmS : m ∈ S := Finset.max'_mem S hS_ne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hmS
  refine ⟨m, hmS.1.1, hmS.1.2, hmS.2, fun i hi ↦ ?_⟩
  by_cases hiN : i ≤ N
  · by_contra hfi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hiN⟩,
      Nat.pos_of_ne_zero hfi⟩
    have hle : i ≤ m := Finset.le_max' S i hiS
    omega
  · exact hf.2.1 i (by omega)

/-- Carry step 1: when `m ≥ L` and `f (m - j) ≥ c_{j+1}` for all `0 ≤ j < L`, replacing the full
recurrence window by `1 * H_{m+1}` preserves the represented value, does not increase the summand
count, and strictly increases `repPotential`. -/
private theorem carry_full_window {σ : PLRSSignature} (hnd : σ.IsNonDegenerate)
    {N m : ℕ} {f : ℕ → ℕ} (hf : IsValidRep σ N f) (hm1 : 1 ≤ m)
    (hsupp : ∀ i, m < i → f i = 0) (hm_ge : σ.length ≤ m)
    (hge : ∀ j ∈ Finset.range σ.length, coeffAt σ j ≤ f (m - j)) :
    ∃ g : ℕ → ℕ, IsValidRep σ N g ∧ repSummands N g ≤ repSummands N f ∧
      repPotential N f < repPotential N g := by
  let base : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range σ.length, ptCoeff (m - j) (coeffAt σ j) i
  let repl : ℕ → ℕ := ptCoeff (m + 1) 1
  have hbase_le : ∀ i, base i ≤ f i := by
    intro i
    by_cases hrange : m + 1 - σ.length ≤ i ∧ i ≤ m
    · obtain ⟨j, hj, rfl⟩ : ∃ j < σ.length, i = m - j := ⟨m - i, by omega, by omega⟩
      have hsingle : base (m - j) = coeffAt σ j := by
        change (∑ r ∈ Finset.range σ.length, ptCoeff (m - r) (coeffAt σ r) (m - j)) = coeffAt σ j
        rw [Finset.sum_eq_single j]
        · simp [ptCoeff]
        · intro b hb hne
          rw [Finset.mem_range] at hb
          simp [ptCoeff, show m - j ≠ m - b by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      rw [hsingle]
      exact hge j (Finset.mem_range.mpr hj)
    · have h0 : base i = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp [ptCoeff, show i ≠ m - j by omega]
      rw [h0]
      exact Nat.zero_le _
  let g : ℕ → ℕ := fun i ↦ f i - base i + repl i
  have hg0 : g 0 = 0 := by
    have hb0 : base 0 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [ptCoeff, show 0 ≠ m - j by omega]
    simp [g, hf.1, hb0, repl, ptCoeff]
  have hg_above : ∀ i, m + 1 < i → g i = 0 := by
    intro i hi
    have hb0 : base i = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [ptCoeff, show i ≠ m - j by omega]
    simp [g, hsupp i (by omega), hb0, repl, ptCoeff, show i ≠ m + 1 by omega]
  have hbase_val : ∑ i ∈ Finset.Icc 1 (m + 1), base i * plrsSeq σ i = plrsSeq σ (m + 1) := by
    calc
      ∑ i ∈ Finset.Icc 1 (m + 1), base i * plrsSeq σ i
        = ∑ i ∈ Finset.Icc 1 (m + 1),
            ∑ j ∈ Finset.range σ.length, ptCoeff (m - j) (coeffAt σ j) i * plrsSeq σ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ j ∈ Finset.range σ.length,
            ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (m - j) (coeffAt σ j) i * plrsSeq σ i :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range σ.length, coeffAt σ j * plrsSeq σ (m - j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact sum_Icc_ptCoeff_mul (by omega) (by omega) _
      _ = plrsSeq σ (m + 1) := (plrsSeq_succ_range_of_le σ hm_ge).symm
  have hrepl_val : ∑ i ∈ Finset.Icc 1 (m + 1), repl i * plrsSeq σ i = plrsSeq σ (m + 1) := by
    simpa [repl] using sum_Icc_ptCoeff_mul (M := m + 1) (idx := m + 1) (val := 1)
      (by omega) le_rfl (plrsSeq σ)
  have hf_val_M : ∑ i ∈ Finset.Icc 1 (m + 1), f i * plrsSeq σ i = N := by
    have heq := sum_Icc_eq_of_above (fun i ↦ f i * plrsSeq σ i)
      (fun i hi ↦ by rw [hsupp i (by omega), zero_mul])
      (fun i hi ↦ by rw [hf.2.1 i hi, zero_mul])
      (a := m + 1) (b := N)
    exact heq.trans hf.2.2
  have hg_val_M : ∑ i ∈ Finset.Icc 1 (m + 1), g i * plrsSeq σ i = N := by
    have hpoint : ∀ i ∈ Finset.Icc 1 (m + 1),
        g i * plrsSeq σ i + base i * plrsSeq σ i =
          f i * plrsSeq σ i + repl i * plrsSeq σ i := by
      intro i _
      have hbi := hbase_le i
      have : g i + base i = f i + repl i := by simp [g]; omega
      calc
        g i * plrsSeq σ i + base i * plrsSeq σ i = (g i + base i) * plrsSeq σ i := by ring
        _ = (f i + repl i) * plrsSeq σ i := by rw [this]
        _ = f i * plrsSeq σ i + repl i * plrsSeq σ i := by ring
    have hsum_eq := Finset.sum_congr rfl hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hbase_val, hrepl_val, hf_val_M] at hsum_eq
    omega
  obtain ⟨hg_valid, hg_sum⟩ := isValidRep_of_bounded_sum hnd hg0 hg_above hg_val_M
  have hf_sum_M : repSummands N f = ∑ i ∈ Finset.Icc 1 (m + 1), f i :=
    sum_Icc_eq_of_above f hf.2.1 (fun i hi ↦ hsupp i (by omega))
  have hbase_sum : ∑ i ∈ Finset.Icc 1 (m + 1), base i =
      ∑ j ∈ Finset.range σ.length, coeffAt σ j := by
    calc
      ∑ i ∈ Finset.Icc 1 (m + 1), base i
        = ∑ j ∈ Finset.range σ.length,
            ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (m - j) (coeffAt σ j) i :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range σ.length, coeffAt σ j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact sum_Icc_ptCoeff (by omega) (by omega)
  have hrepl_sum : ∑ i ∈ Finset.Icc 1 (m + 1), repl i = 1 :=
    sum_Icc_ptCoeff (M := m + 1) (idx := m + 1) (val := 1) (by omega) le_rfl
  have h1_le_base : 1 ≤ ∑ j ∈ Finset.range σ.length, coeffAt σ j := by
    have h0_mem : 0 ∈ Finset.range σ.length := Finset.mem_range.mpr σ.length_pos
    have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem (f := coeffAt σ)
    rw [coeffAt_of_lt σ σ.length_pos] at hle
    exact le_trans σ.head_pos hle
  have hg_le_f : repSummands N g ≤ repSummands N f := by
    rw [hg_sum, hf_sum_M]
    have hpoint : ∀ i ∈ Finset.Icc 1 (m + 1), g i + base i = f i + repl i := by
      intro i _; have := hbase_le i; simp [g]; omega
    have hsum_eq : (∑ i ∈ Finset.Icc 1 (m + 1), g i) +
        ∑ i ∈ Finset.Icc 1 (m + 1), base i =
        (∑ i ∈ Finset.Icc 1 (m + 1), f i) +
        ∑ i ∈ Finset.Icc 1 (m + 1), repl i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpoint
    rw [hbase_sum, hrepl_sum] at hsum_eq
    omega
  have hgm1_pos : 1 ≤ g (m + 1) := by
    have hb0 : base (m + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [ptCoeff, show m + 1 ≠ m - j by omega]
    simp [g, hb0, repl, ptCoeff]
  have hm1_le_N : m + 1 ≤ N := by
    by_contra hgt
    have := hg_valid.2.1 (m + 1) (by omega)
    omega
  have hpot : repPotential N f < repPotential N g := by
    refine repPotential_strict_increase hf (k := m + 1) (by omega) hm1_le_N ?_ ?_
    · rw [hsupp (m + 1) (by omega)]; omega
    · intro i hi _; rw [hg_above i hi, hsupp i (by omega)]
  exact ⟨g, hg_valid, hg_le_f, hpot⟩

/-- Carry step 2: when `s < min L m`, `s + 1 < L`, `f (m - j) = c_{j+1}` for `j < s`, and
`f (m - s) ≥ c_{s+1} + 1`, expanding one copy of `H_{m-s}` and telescoping via `Antitone σ.coeffs`
produces `1 * H_{m+1}` without increasing the summand count while strictly increasing
`repPotential`. -/
private theorem carry_overflow_block {σ : PLRSSignature} (hnd : σ.IsNonDegenerate)
    (hanti : Antitone σ.coeffs) {N m s : ℕ} {f : ℕ → ℕ} (hf : IsValidRep σ N f)
    (hm1 : 1 ≤ m) (hsupp : ∀ i, m < i → f i = 0)
    (hs_m : s < m) (hs1_lt : s + 1 < σ.length)
    (hpre : ∀ j < s, f (m - j) = coeffAt σ j)
    (hover : coeffAt σ s + 1 ≤ f (m - s)) :
    ∃ g : ℕ → ℕ, IsValidRep σ N g ∧ repSummands N g ≤ repSummands N f ∧
      repPotential N f < repPotential N g := by
  let s1 := s + 1
  have hs_σ : s < σ.length := by omega
  let base : ℕ → ℕ := fun i ↦
    (∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) i) +
      ptCoeff (m - s) (coeffAt σ s + 1) i
  have hbase_le : ∀ i, base i ≤ f i := by
    intro i
    by_cases hi_pre : m - s < i ∧ i ≤ m
    · obtain ⟨j, hj, rfl⟩ : ∃ j < s, i = m - j := ⟨m - i, by omega, by omega⟩
      have h1 : (∑ r ∈ Finset.range s, ptCoeff (m - r) (coeffAt σ r) (m - j)) = coeffAt σ j := by
        rw [Finset.sum_eq_single j]
        · simp [ptCoeff]
        · intro r hr hne; rw [Finset.mem_range] at hr; simp [ptCoeff, show m - j ≠ m - r by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      have h2 : ptCoeff (m - s) (coeffAt σ s + 1) (m - j) = 0 := by
        simp [ptCoeff, show m - j ≠ m - s by omega]
      simp only [base, h1, h2, add_zero, hpre j hj, le_rfl]
    · by_cases hi_s : i = m - s
      · subst hi_s
        have h1 : (∑ r ∈ Finset.range s, ptCoeff (m - r) (coeffAt σ r) (m - s)) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          simp [ptCoeff, show m - s ≠ m - r by omega]
        have h2 : ptCoeff (m - s) (coeffAt σ s + 1) (m - s) = coeffAt σ s + 1 := by
          simp [ptCoeff]
        change (∑ r ∈ Finset.range s, ptCoeff (m - r) (coeffAt σ r) (m - s)) +
            ptCoeff (m - s) (coeffAt σ s + 1) (m - s) ≤ f (m - s)
        rw [h1, h2, zero_add]
        exact hover
      · have h1 : (∑ r ∈ Finset.range s, ptCoeff (m - r) (coeffAt σ r) i) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          simp [ptCoeff, show i ≠ m - r by omega]
        have h2 : ptCoeff (m - s) (coeffAt σ s + 1) i = 0 := by simp [ptCoeff, hi_s]
        simp [base, h1, h2]
  have hbase_val : ∑ i ∈ Finset.Icc 1 (m + 1), base i * plrsSeq σ i =
      (∑ j ∈ Finset.range s1, coeffAt σ j * plrsSeq σ (m - j)) + plrsSeq σ (m - s) := by
    have hsum1 : ∑ i ∈ Finset.Icc 1 (m + 1),
        (∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) i) * plrsSeq σ i =
        ∑ j ∈ Finset.range s, coeffAt σ j * plrsSeq σ (m - j) := by
      calc
        ∑ i ∈ Finset.Icc 1 (m + 1),
            (∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) i) * plrsSeq σ i
          = ∑ j ∈ Finset.range s,
              ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (m - j) (coeffAt σ j) i * plrsSeq σ i := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ = ∑ j ∈ Finset.range s, coeffAt σ j * plrsSeq σ (m - j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact sum_Icc_ptCoeff_mul (by omega) (by omega) _
    have hsum2 : ∑ i ∈ Finset.Icc 1 (m + 1),
        ptCoeff (m - s) (coeffAt σ s + 1) i * plrsSeq σ i =
        (coeffAt σ s + 1) * plrsSeq σ (m - s) :=
      sum_Icc_ptCoeff_mul (by omega) (by omega) _
    have hdist : ∑ i ∈ Finset.Icc 1 (m + 1), base i * plrsSeq σ i =
        (∑ i ∈ Finset.Icc 1 (m + 1),
          (∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) i) * plrsSeq σ i) +
        ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (m - s) (coeffAt σ s + 1) i * plrsSeq σ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [base, add_mul]
    rw [hdist, hsum1, hsum2, Finset.sum_range_succ]
    ring
  have hbase_sum : ∑ i ∈ Finset.Icc 1 (m + 1), base i =
      (∑ j ∈ Finset.range s1, coeffAt σ j) + 1 := by
    have hsum1 : ∑ i ∈ Finset.Icc 1 (m + 1),
        ∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) i =
        ∑ j ∈ Finset.range s, coeffAt σ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact sum_Icc_ptCoeff (by omega) (by omega)
    have hsum2 : ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (m - s) (coeffAt σ s + 1) i =
        coeffAt σ s + 1 := sum_Icc_ptCoeff (by omega) (by omega)
    simp only [base, Finset.sum_add_distrib, hsum1, hsum2, Finset.sum_range_succ, s1]
    ring
  have hrepl_exists : ∃ repl : ℕ → ℕ,
      repl 0 = 0 ∧ (∀ i, m + 1 < i → repl i = 0) ∧ 1 ≤ repl (m + 1) ∧
      ∑ i ∈ Finset.Icc 1 (m + 1), repl i * plrsSeq σ i =
        (∑ j ∈ Finset.range s1, coeffAt σ j * plrsSeq σ (m - j)) + plrsSeq σ (m - s) ∧
      ∑ i ∈ Finset.Icc 1 (m + 1), repl i ≤ (∑ j ∈ Finset.range s1, coeffAt σ j) + 1 := by
    by_cases hm_lt : m < σ.length
    · by_cases hms1 : m - s = 1
      · let repl := ptCoeff (m + 1) 1
        have hs1_eq : s1 = m := by omega
        refine ⟨repl, by simp [repl, ptCoeff],
          fun i hi ↦ by simp [repl, ptCoeff, show i ≠ m + 1 by omega],
          by simp [repl, ptCoeff], ?_, ?_⟩
        · rw [sum_Icc_ptCoeff_mul (M := m + 1) (idx := m + 1) (val := 1) (by omega) le_rfl,
            one_mul, plrsSeq_succ_range_of_lt σ hm1 hm_lt, hs1_eq, hms1, plrsSeq_one]
        · rw [sum_Icc_ptCoeff (M := m + 1) (idx := m + 1) (val := 1) (by omega) le_rfl]
          omega
      · let K := m - s1
        have hK1 : 1 ≤ K := by omega
        have hK_lt : K < σ.length := by omega
        let repl : ℕ → ℕ := fun i ↦
          ptCoeff (m + 1) 1 i +
            ∑ j ∈ Finset.range K, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i
        refine ⟨repl, ?_, ?_, ?_, ?_, ?_⟩
        · have h0 : ∑ j ∈ Finset.range K,
              ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) 0 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_range] at hj; simp [ptCoeff, show 0 ≠ K - j by omega]
          have hm0 : ptCoeff (m + 1) 1 0 = 0 := by simp [ptCoeff]
          change ptCoeff (m + 1) 1 0 +
              ∑ j ∈ Finset.range K, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) 0 = 0
          rw [hm0, h0]
        · intro i hi
          have h0 : ∑ j ∈ Finset.range K, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i =
              0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_range] at hj; simp [ptCoeff, show i ≠ K - j by omega]
          have hm0 : ptCoeff (m + 1) 1 i = 0 := by simp [ptCoeff, show i ≠ m + 1 by omega]
          change ptCoeff (m + 1) 1 i +
              ∑ j ∈ Finset.range K, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i = 0
          rw [hm0, h0]
        · simp [repl, ptCoeff]
        · have hv1 : ∑ i ∈ Finset.Icc 1 (m + 1),
              (ptCoeff (m + 1) 1 i +
                ∑ j ∈ Finset.range K, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i) *
                plrsSeq σ i =
              plrsSeq σ (m + 1) +
                ∑ j ∈ Finset.range K, (coeffAt σ j - coeffAt σ (s1 + j)) * plrsSeq σ (K - j) := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
            rw [sum_Icc_ptCoeff_mul (M := m + 1) (idx := m + 1) (val := 1) (by omega) le_rfl,
              one_mul, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact sum_Icc_ptCoeff_mul (by omega) (by omega) _
          rw [hv1, plrsSeq_succ_range_of_lt σ hm1 hm_lt]
          have hm_eq : m = s1 + K := by omega
          have hms_eq : m - s = K + 1 := by omega
          rw [hms_eq, plrsSeq_succ_range_of_lt σ hK1 hK_lt]
          conv_lhs => rw [hm_eq, Finset.sum_range_add]
          have htail_match :
              ∑ j ∈ Finset.range K, coeffAt σ (s1 + j) * plrsSeq σ (s1 + K - (s1 + j)) +
              ∑ j ∈ Finset.range K, (coeffAt σ j - coeffAt σ (s1 + j)) * plrsSeq σ (K - j) =
              ∑ j ∈ Finset.range K, coeffAt σ j * plrsSeq σ (K - j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hle_c : coeffAt σ (s1 + j) ≤ coeffAt σ j :=
              coeffAt_anti hanti (by omega) (by omega)
            have hsub_idx : s1 + K - (s1 + j) = K - j := by omega
            rw [hsub_idx, ← add_mul, Nat.add_sub_of_le hle_c]
          have hfront : ∑ x ∈ Finset.range s1, coeffAt σ x * plrsSeq σ (s1 + K - x) =
              ∑ x ∈ Finset.range s1, coeffAt σ x * plrsSeq σ (m - x) := by
            rw [← hm_eq]
          omega
        · simp_rw [repl, Finset.sum_add_distrib]
          rw [sum_Icc_ptCoeff (M := m + 1) (idx := m + 1) (val := 1) (by omega) le_rfl,
            Finset.sum_comm]
          have hs_diff : ∑ j ∈ Finset.range K,
              ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i =
              ∑ j ∈ Finset.range K, (coeffAt σ j - coeffAt σ (s1 + j)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact sum_Icc_ptCoeff (by omega) (by omega)
          rw [hs_diff]
          have hadd_le : (∑ j ∈ Finset.range K, (coeffAt σ j - coeffAt σ (s1 + j))) +
              ∑ j ∈ Finset.range K, coeffAt σ (s1 + j) =
              ∑ j ∈ Finset.range K, coeffAt σ j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact Nat.sub_add_cancel (coeffAt_anti hanti (by omega) (by omega))
          have hm_eq : s1 + K = m := by omega
          have htot : (∑ j ∈ Finset.range s1, coeffAt σ j) +
              ∑ j ∈ Finset.range K, coeffAt σ (s1 + j) =
              ∑ j ∈ Finset.range m, coeffAt σ j := by
            conv_rhs => rw [← hm_eq, Finset.sum_range_add]
          have hsub_m : ∑ j ∈ Finset.range K, coeffAt σ j ≤ ∑ j ∈ Finset.range m, coeffAt σ j :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          omega
    · have hm_ge : σ.length ≤ m := Nat.not_lt.mp hm_lt
      let K := m - s1
      let R := σ.length - s1
      have hR_le_K : R ≤ K := by omega
      by_cases hK_ge : σ.length ≤ K
      · let repl : ℕ → ℕ := fun i ↦
          ptCoeff (m + 1) 1 i +
            (∑ j ∈ Finset.range R, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i) +
            ∑ j ∈ Finset.Ico R σ.length, ptCoeff (K - j) (coeffAt σ j) i
        refine ⟨repl, ?_, ?_, ?_, ?_, ?_⟩
        · have h0a : ∑ j ∈ Finset.range R,
              ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) 0 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_range] at hj; simp [ptCoeff, show 0 ≠ K - j by omega]
          have h0b : ∑ j ∈ Finset.Ico R σ.length, ptCoeff (K - j) (coeffAt σ j) 0 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_Ico] at hj; simp [ptCoeff, show 0 ≠ K - j by omega]
          have hm0 : ptCoeff (m + 1) 1 0 = 0 := by simp [ptCoeff]
          change ptCoeff (m + 1) 1 0 +
              (∑ j ∈ Finset.range R, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) 0) +
              ∑ j ∈ Finset.Ico R σ.length, ptCoeff (K - j) (coeffAt σ j) 0 = 0
          rw [hm0, h0a, h0b]
        · intro i hi
          have h0a : ∑ j ∈ Finset.range R,
              ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_range] at hj; simp [ptCoeff, show i ≠ K - j by omega]
          have h0b : ∑ j ∈ Finset.Ico R σ.length, ptCoeff (K - j) (coeffAt σ j) i = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_Ico] at hj; simp [ptCoeff, show i ≠ K - j by omega]
          have hm0 : ptCoeff (m + 1) 1 i = 0 := by simp [ptCoeff, show i ≠ m + 1 by omega]
          change ptCoeff (m + 1) 1 i +
              (∑ j ∈ Finset.range R, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i) +
              ∑ j ∈ Finset.Ico R σ.length, ptCoeff (K - j) (coeffAt σ j) i = 0
          rw [hm0, h0a, h0b]
        · simp [repl, ptCoeff]; omega
        · simp_rw [repl, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          rw [sum_Icc_ptCoeff_mul (M := m + 1) (idx := m + 1) (val := 1) (by omega) le_rfl,
            one_mul, Finset.sum_comm, Finset.sum_comm (t := Finset.Ico R σ.length)]
          have hv_a : ∑ j ∈ Finset.range R,
              ∑ i ∈ Finset.Icc 1 (m + 1),
                ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i * plrsSeq σ i =
              ∑ j ∈ Finset.range R, (coeffAt σ j - coeffAt σ (s1 + j)) * plrsSeq σ (K - j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_range] at hj; exact sum_Icc_ptCoeff_mul (by omega) (by omega) _
          have hv_b : ∑ j ∈ Finset.Ico R σ.length,
              ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (K - j) (coeffAt σ j) i * plrsSeq σ i =
              ∑ j ∈ Finset.Ico R σ.length, coeffAt σ j * plrsSeq σ (K - j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_Ico] at hj; exact sum_Icc_ptCoeff_mul (by omega) (by omega) _
          rw [hv_a, hv_b, plrsSeq_succ_range_of_le σ hm_ge]
          have hms_eq : m - s = K + 1 := by omega
          rw [hms_eq, plrsSeq_succ_range_of_le σ hK_ge]
          have hL_split : σ.length = s1 + R := by omega
          have hK_split := sum_range_add_Ico (a := R) (b := σ.length) (by omega)
            (fun j ↦ coeffAt σ j * plrsSeq σ (K - j))
          have hsum_L : ∑ x ∈ Finset.range σ.length, coeffAt σ x * plrsSeq σ (m - x) =
              (∑ x ∈ Finset.range s1, coeffAt σ x * plrsSeq σ (m - x)) +
                ∑ j ∈ Finset.range R, coeffAt σ (s1 + j) * plrsSeq σ (m - (s1 + j)) := by
            conv_lhs => rw [hL_split, Finset.sum_range_add]
          rw [hsum_L]
          have hcomb1 : ∑ j ∈ Finset.range R, coeffAt σ (s1 + j) * plrsSeq σ (m - (s1 + j)) +
              ∑ j ∈ Finset.range R, (coeffAt σ j - coeffAt σ (s1 + j)) * plrsSeq σ (K - j) =
              ∑ j ∈ Finset.range R, coeffAt σ j * plrsSeq σ (K - j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hle_c := coeffAt_anti hanti (i := j) (j := s1 + j) (by omega) (by omega)
            have hidx : m - (s1 + j) = K - j := by omega
            rw [hidx, ← add_mul, Nat.add_sub_of_le hle_c]
          omega
        · simp_rw [repl, Finset.sum_add_distrib]
          rw [sum_Icc_ptCoeff (M := m + 1) (idx := m + 1) (val := 1) (by omega) le_rfl,
            Finset.sum_comm, Finset.sum_comm (t := Finset.Ico R σ.length)]
          have hs_a : ∑ j ∈ Finset.range R,
              ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i =
              ∑ j ∈ Finset.range R, (coeffAt σ j - coeffAt σ (s1 + j)) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_range] at hj; exact sum_Icc_ptCoeff (by omega) (by omega)
          have hs_b : ∑ j ∈ Finset.Ico R σ.length,
              ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (K - j) (coeffAt σ j) i =
              ∑ j ∈ Finset.Ico R σ.length, coeffAt σ j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_Ico] at hj; exact sum_Icc_ptCoeff (by omega) (by omega)
          rw [hs_a, hs_b]
          have h1 : (∑ j ∈ Finset.range R, (coeffAt σ j - coeffAt σ (s1 + j))) +
              ∑ j ∈ Finset.range R, coeffAt σ (s1 + j) =
              ∑ j ∈ Finset.range R, coeffAt σ j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact Nat.sub_add_cancel (coeffAt_anti hanti (by omega) (by omega))
          have h2 := sum_range_add_Ico (a := R) (b := σ.length) (by omega) (coeffAt σ)
          have hL_split : σ.length = s1 + R := by omega
          have h3 : (∑ j ∈ Finset.range s1, coeffAt σ j) +
              ∑ j ∈ Finset.range R, coeffAt σ (s1 + j) =
              ∑ j ∈ Finset.range σ.length, coeffAt σ j := by
            conv_rhs => rw [hL_split, Finset.sum_range_add]
          omega
      · have hK_lt : K < σ.length := Nat.not_le.mp hK_ge
        have hK1 : 1 ≤ K := by omega
        let repl : ℕ → ℕ := fun i ↦
          ptCoeff (m + 1) 1 i +
            (∑ j ∈ Finset.range R, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i) +
            (∑ j ∈ Finset.Ico R K, ptCoeff (K - j) (coeffAt σ j) i) +
            ptCoeff 1 1 i
        refine ⟨repl, ?_, ?_, ?_, ?_, ?_⟩
        · have h0a : ∑ j ∈ Finset.range R,
              ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) 0 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_range] at hj; simp [ptCoeff, show 0 ≠ K - j by omega]
          have h0b : ∑ j ∈ Finset.Ico R K, ptCoeff (K - j) (coeffAt σ j) 0 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_Ico] at hj; simp [ptCoeff, show 0 ≠ K - j by omega]
          have hm0 : ptCoeff (m + 1) 1 0 = 0 := by simp [ptCoeff]
          have h10 : ptCoeff 1 1 0 = 0 := by simp [ptCoeff]
          change ptCoeff (m + 1) 1 0 +
              (∑ j ∈ Finset.range R, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) 0) +
              (∑ j ∈ Finset.Ico R K, ptCoeff (K - j) (coeffAt σ j) 0) + ptCoeff 1 1 0 = 0
          rw [hm0, h0a, h0b, h10]
        · intro i hi
          have h0a : ∑ j ∈ Finset.range R,
              ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_range] at hj; simp [ptCoeff, show i ≠ K - j by omega]
          have h0b : ∑ j ∈ Finset.Ico R K, ptCoeff (K - j) (coeffAt σ j) i = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_Ico] at hj; simp [ptCoeff, show i ≠ K - j by omega]
          have hm0 : ptCoeff (m + 1) 1 i = 0 := by simp [ptCoeff, show i ≠ m + 1 by omega]
          have h10 : ptCoeff 1 1 i = 0 := by simp [ptCoeff, show i ≠ 1 by omega]
          change ptCoeff (m + 1) 1 i +
              (∑ j ∈ Finset.range R, ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i) +
              (∑ j ∈ Finset.Ico R K, ptCoeff (K - j) (coeffAt σ j) i) + ptCoeff 1 1 i = 0
          rw [hm0, h0a, h0b, h10]
        · simp [repl, ptCoeff]; omega
        · simp_rw [repl, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          rw [sum_Icc_ptCoeff_mul (M := m + 1) (idx := m + 1) (val := 1) (by omega) le_rfl,
            sum_Icc_ptCoeff_mul (M := m + 1) (idx := 1) (val := 1) le_rfl (by omega),
            one_mul, one_mul, plrsSeq_one, Finset.sum_comm,
            Finset.sum_comm (t := Finset.Ico R K)]
          have hv_a : ∑ j ∈ Finset.range R,
              ∑ i ∈ Finset.Icc 1 (m + 1),
                ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i * plrsSeq σ i =
              ∑ j ∈ Finset.range R, (coeffAt σ j - coeffAt σ (s1 + j)) * plrsSeq σ (K - j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_range] at hj; exact sum_Icc_ptCoeff_mul (by omega) (by omega) _
          have hv_b : ∑ j ∈ Finset.Ico R K,
              ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (K - j) (coeffAt σ j) i * plrsSeq σ i =
              ∑ j ∈ Finset.Ico R K, coeffAt σ j * plrsSeq σ (K - j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_Ico] at hj; exact sum_Icc_ptCoeff_mul (by omega) (by omega) _
          rw [hv_a, hv_b, plrsSeq_succ_range_of_le σ hm_ge]
          have hms_eq : m - s = K + 1 := by omega
          rw [hms_eq, plrsSeq_succ_range_of_lt σ hK1 hK_lt]
          have hL_split : σ.length = s1 + R := by omega
          conv_lhs => rw [hL_split, Finset.sum_range_add]
          have hcomb1 : ∑ j ∈ Finset.range R, coeffAt σ (s1 + j) * plrsSeq σ (m - (s1 + j)) +
              ∑ j ∈ Finset.range R, (coeffAt σ j - coeffAt σ (s1 + j)) * plrsSeq σ (K - j) =
              ∑ j ∈ Finset.range R, coeffAt σ j * plrsSeq σ (K - j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hle_c := coeffAt_anti hanti (i := j) (j := s1 + j) (by omega) (by omega)
            have hidx : m - (s1 + j) = K - j := by omega
            rw [hidx, ← add_mul, Nat.add_sub_of_le hle_c]
          have hK_split := sum_range_add_Ico hR_le_K (fun j ↦ coeffAt σ j * plrsSeq σ (K - j))
          omega
        · simp_rw [repl, Finset.sum_add_distrib]
          rw [sum_Icc_ptCoeff (M := m + 1) (idx := m + 1) (val := 1) (by omega) le_rfl,
            sum_Icc_ptCoeff (M := m + 1) (idx := 1) (val := 1) le_rfl (by omega),
            Finset.sum_comm, Finset.sum_comm (t := Finset.Ico R K)]
          have hs_a : ∑ j ∈ Finset.range R,
              ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (K - j) (coeffAt σ j - coeffAt σ (s1 + j)) i =
              ∑ j ∈ Finset.range R, (coeffAt σ j - coeffAt σ (s1 + j)) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_range] at hj; exact sum_Icc_ptCoeff (by omega) (by omega)
          have hs_b : ∑ j ∈ Finset.Ico R K,
              ∑ i ∈ Finset.Icc 1 (m + 1), ptCoeff (K - j) (coeffAt σ j) i =
              ∑ j ∈ Finset.Ico R K, coeffAt σ j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_Ico] at hj; exact sum_Icc_ptCoeff (by omega) (by omega)
          rw [hs_a, hs_b]
          have h1 : (∑ j ∈ Finset.range R, (coeffAt σ j - coeffAt σ (s1 + j))) +
              ∑ j ∈ Finset.range R, coeffAt σ (s1 + j) =
              ∑ j ∈ Finset.range R, coeffAt σ j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact Nat.sub_add_cancel (coeffAt_anti hanti (by omega) (by omega))
          have h2 := sum_range_add_Ico hR_le_K (coeffAt σ)
          have hL_split : σ.length = s1 + R := by omega
          have h3 : (∑ j ∈ Finset.range s1, coeffAt σ j) +
              ∑ j ∈ Finset.range R, coeffAt σ (s1 + j) =
              ∑ j ∈ Finset.range σ.length, coeffAt σ j := by
            conv_rhs => rw [hL_split, Finset.sum_range_add]
          have hlast_mem : σ.length - 1 ∈ Finset.Ico K σ.length := by
            rw [Finset.mem_Ico]; omega
          have htail_pos : 1 ≤ ∑ j ∈ Finset.Ico K σ.length, coeffAt σ j := by
            have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hlast_mem (f := coeffAt σ)
            rw [coeffAt_of_lt σ (Nat.sub_lt σ.length_pos Nat.one_pos)] at hle
            exact le_trans σ.last_pos hle
          have h4 := sum_range_add_Ico (le_of_lt hK_lt) (coeffAt σ)
          omega
  obtain ⟨repl, hrepl0, hrepl_above, hrepl_m1, hrepl_val, hrepl_sum⟩ := hrepl_exists
  let g : ℕ → ℕ := fun i ↦ f i - base i + repl i
  have hg0 : g 0 = 0 := by
    have h1 : (∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; simp [ptCoeff, show 0 ≠ m - j by omega]
    have h2 : ptCoeff (m - s) (coeffAt σ s + 1) 0 = 0 := by
      simp [ptCoeff, show 0 ≠ m - s by omega]
    change f 0 - ((∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) 0) +
        ptCoeff (m - s) (coeffAt σ s + 1) 0) + repl 0 = 0
    rw [h1, h2, hf.1, hrepl0]
  have hg_above : ∀ i, m + 1 < i → g i = 0 := by
    intro i hi
    have hb0 : base i = 0 := by
      have h1 : (∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) i) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; simp [ptCoeff, show i ≠ m - j by omega]
      have h2 : ptCoeff (m - s) (coeffAt σ s + 1) i = 0 := by
        simp [ptCoeff, show i ≠ m - s by omega]
      change (∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) i) +
          ptCoeff (m - s) (coeffAt σ s + 1) i = 0
      rw [h1, h2]
    simp [g, hsupp i (by omega), hb0, hrepl_above i hi]
  have hf_val_M : ∑ i ∈ Finset.Icc 1 (m + 1), f i * plrsSeq σ i = N := by
    have heq := sum_Icc_eq_of_above (fun i ↦ f i * plrsSeq σ i)
      (fun i hi ↦ by rw [hsupp i (by omega), zero_mul])
      (fun i hi ↦ by rw [hf.2.1 i hi, zero_mul])
      (a := m + 1) (b := N)
    exact heq.trans hf.2.2
  have hg_val_M : ∑ i ∈ Finset.Icc 1 (m + 1), g i * plrsSeq σ i = N := by
    have hpoint : ∀ i ∈ Finset.Icc 1 (m + 1),
        g i * plrsSeq σ i + base i * plrsSeq σ i =
          f i * plrsSeq σ i + repl i * plrsSeq σ i := by
      intro i _
      have hbi := hbase_le i
      have : g i + base i = f i + repl i := by simp [g]; omega
      calc
        g i * plrsSeq σ i + base i * plrsSeq σ i = (g i + base i) * plrsSeq σ i := by ring
        _ = (f i + repl i) * plrsSeq σ i := by rw [this]
        _ = f i * plrsSeq σ i + repl i * plrsSeq σ i := by ring
    have hsum_eq := Finset.sum_congr rfl hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hbase_val, hrepl_val, hf_val_M] at hsum_eq
    omega
  obtain ⟨hg_valid, hg_sum⟩ := isValidRep_of_bounded_sum hnd hg0 hg_above hg_val_M
  have hf_sum_M : repSummands N f = ∑ i ∈ Finset.Icc 1 (m + 1), f i :=
    sum_Icc_eq_of_above f hf.2.1 (fun i hi ↦ hsupp i (by omega))
  have hg_le_f : repSummands N g ≤ repSummands N f := by
    rw [hg_sum, hf_sum_M]
    have hpoint : ∀ i ∈ Finset.Icc 1 (m + 1), g i + base i = f i + repl i := by
      intro i _; have := hbase_le i; simp [g]; omega
    have hsum_eq : (∑ i ∈ Finset.Icc 1 (m + 1), g i) +
        ∑ i ∈ Finset.Icc 1 (m + 1), base i =
        (∑ i ∈ Finset.Icc 1 (m + 1), f i) +
        ∑ i ∈ Finset.Icc 1 (m + 1), repl i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpoint
    rw [hbase_sum] at hsum_eq
    omega
  have hgm1_pos : 1 ≤ g (m + 1) := by
    have hb0 : base (m + 1) = 0 := by
      have h1 : (∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) (m + 1)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; simp [ptCoeff, show m + 1 ≠ m - j by omega]
      have h2 : ptCoeff (m - s) (coeffAt σ s + 1) (m + 1) = 0 := by
        simp [ptCoeff, show m + 1 ≠ m - s by omega]
      change (∑ j ∈ Finset.range s, ptCoeff (m - j) (coeffAt σ j) (m + 1)) +
          ptCoeff (m - s) (coeffAt σ s + 1) (m + 1) = 0
      rw [h1, h2]
    simp only [g, hb0, Nat.sub_zero]
    omega
  have hm1_le_N : m + 1 ≤ N := by
    by_contra hgt
    have := hg_valid.2.1 (m + 1) (by omega)
    omega
  have hpot : repPotential N f < repPotential N g := by
    refine repPotential_strict_increase hf (k := m + 1) (by omega) hm1_le_N ?_ ?_
    · rw [hsupp (m + 1) (by omega)]; omega
    · intro i hi _; rw [hg_above i hi, hsupp i (by omega)]
  exact ⟨g, hg_valid, hg_le_f, hpot⟩

private theorem find_prefix_mismatch (σ : PLRSSignature) (m : ℕ) (f : ℕ → ℕ) :
    (∀ j < min σ.length m, f (m - j) = coeffAt σ j) ∨
      ∃ s < min σ.length m,
        (∀ j < s, f (m - j) = coeffAt σ j) ∧ f (m - s) ≠ coeffAt σ s := by
  let K := min σ.length m
  suffices h : ∀ k ≤ K,
      (∀ j < k, f (m - j) = coeffAt σ j) ∨
        ∃ s < k, (∀ j < s, f (m - j) = coeffAt σ j) ∧ f (m - s) ≠ coeffAt σ s from
    h K le_rfl
  intro k hk
  induction k with
  | zero => exact Or.inl fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    rcases ih (by omega) with hall | ⟨s, hs, hpre, hne⟩
    · by_cases heq : f (m - k) = coeffAt σ k
      · left
        intro j hj
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · exact heq
        · exact hall j hlt
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hall, heq⟩
    · exact Or.inr ⟨s, Nat.lt_succ_of_lt hs, hpre, hne⟩

private def wordToCoeff (b : List ℕ) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ b.length then b[b.length - i]'(by omega) else 0

private theorem sum_wordToCoeff_mul (σ : PLRSSignature) (b : List ℕ) (M : ℕ)
    (hM : b.length ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, wordToCoeff b i * plrsSeq σ i = plrsWordVal σ b := by
  have hsub := sum_Icc_eq_of_above (fun i ↦ wordToCoeff b i * plrsSeq σ i)
    (fun i hi ↦ by rw [wordToCoeff, dite_eq_right (by omega), zero_mul])
    (fun i hi ↦ by rw [wordToCoeff, dite_eq_right (by omega), zero_mul])
    (a := M) (b := b.length)
  rw [hsub, plrsWordVal_eq_sum_range]
  refine Finset.sum_bij (fun i _ ↦ b.length - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨b.length - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hw : wordToCoeff b i = b[b.length - i]'(by omega) := dite_eq_left hi
    have hidx : b.length - (b.length - i) = i := by omega
    rw [hw, List.getElem?_eq_getElem (by omega), Option.getD_some, hidx]

private theorem sum_wordToCoeff (b : List ℕ) (M : ℕ) (hM : b.length ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, wordToCoeff b i = b.sum := by
  have hsub := sum_Icc_eq_of_above (wordToCoeff b)
    (fun i hi ↦ by rw [wordToCoeff, dite_eq_right (by omega)])
    (fun i hi ↦ by rw [wordToCoeff, dite_eq_right (by omega)])
    (a := M) (b := b.length)
  rw [hsub]
  have hb_sum : b.sum = ∑ j ∈ Finset.range b.length, b[j]?.getD 0 := by
    clear hM hsub M
    induction b with
    | nil => simp
    | cons x xs ih =>
      rw [List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
      simp [add_comm]
  rw [hb_sum]
  refine Finset.sum_bij (fun i _ ↦ b.length - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨b.length - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [wordToCoeff, dite_eq_left hi, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Sufficiency of weak decrease for PLRS summand minimality (Cordwell et al.): every
non-degenerate PLRS whose signature `σ = (c₁, …, c_L)` is weakly decreasing (`Antitone σ.coeffs`)
is summand minimal. -/
theorem isSummandMinimalPLRS_of_antitone {σ : PLRSSignature} (hnd : σ.IsNonDegenerate)
    (hanti : Antitone σ.coeffs) : IsSummandMinimalPLRS σ := by
  refine ⟨hnd, ?_⟩
  have hmain : ∀ N : ℕ, 1 ≤ N → ∀ f : ℕ → ℕ, IsValidRep σ N f →
      (plrsGreedy σ N).sum ≤ repSummands N f := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ihN =>
      intro hN f hf
      suffices hinner : ∀ (rem : ℕ) (f : ℕ → ℕ), IsValidRep σ N f →
          (N + 1) ^ N - repPotential N f ≤ rem →
          (plrsGreedy σ N).sum ≤ repSummands N f from
        hinner ((N + 1) ^ N - repPotential N f) f hf le_rfl
      intro rem
      induction rem with
      | zero =>
        intro f hf hrem
        exfalso
        have hlt := repPotential_lt hf
        omega
      | succ rem ih_pot =>
        intro f hf hrem
        obtain ⟨m, hm1, hmN, hfm_pos, hsupp⟩ := max_support_of_isValidRep hN hf
        by_cases hfull_win : σ.length ≤ m ∧
            ∀ j ∈ Finset.range σ.length, coeffAt σ j ≤ f (m - j)
        · obtain ⟨g, hg, hg_sum, hg_pot⟩ :=
            carry_full_window hnd hf hm1 hsupp hfull_win.1 hfull_win.2
          have hlt_pot := repPotential_lt hf
          exact le_trans (ih_pot g hg (by omega)) hg_sum
        · rcases find_prefix_mismatch σ m f with hall | ⟨s, hs_min, hpre, hne⟩
          · have hm_lt : m < σ.length := by
              by_contra hge
              have hm_ge : σ.length ≤ m := Nat.not_lt.mp hge
              refine hfull_win ⟨hm_ge, fun j hj ↦ ?_⟩
              rw [Finset.mem_range] at hj
              rw [hall j (lt_min hj (lt_of_lt_of_le hj hm_ge))]
            let w := List.ofFn fun i : Fin m ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hm_lt⟩
            have hw_leg : IsLegalPLRSWord σ w := IsLegalPLRSWord.full m hm1 hm_lt
            have hw_val : plrsWordVal σ w = N := by
              rw [plrsWordVal_eq_sum_range, ← hf.2.2]
              have hsub := sum_Icc_eq_of_above (fun i ↦ f i * plrsSeq σ i)
                (fun i hi ↦ by rw [hf.2.1 i hi, zero_mul])
                (fun i hi ↦ by rw [hsupp i hi, zero_mul])
                (a := N) (b := m)
              rw [hsub, show w.length = m from List.length_ofFn]
              have hrange : ∑ j ∈ Finset.range m, w[j]?.getD 0 * plrsSeq σ (m - j) =
                  ∑ j ∈ Finset.range m, f (m - j) * plrsSeq σ (m - j) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [Finset.mem_range] at hj
                have hget : w[j]?.getD 0 = σ.coeffs ⟨j, Nat.lt_trans hj hm_lt⟩ := by
                  rw [List.getElem?_eq_getElem (by simpa [w] using hj), Option.getD_some]
                  simp [w]
                have hfj : f (m - j) = σ.coeffs ⟨j, Nat.lt_trans hj hm_lt⟩ := by
                  rw [hall j (lt_min (Nat.lt_trans hj hm_lt) hj),
                    coeffAt_of_lt σ (Nat.lt_trans hj hm_lt)]
                rw [hget, hfj]
              rw [hrange]
              refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
              · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
              · intro i hi; rw [Finset.mem_Icc] at hi
                exact ⟨m - i, Finset.mem_range.mpr (by omega), by omega⟩
              · intros; rfl
            have hw_eq : w = plrsGreedy σ N :=
              (isLegalPLRSWord_and_plrsWordVal_eq_iff hnd).mp ⟨hw_leg, hw_val⟩
            rw [← hw_eq]
            have hw_sum : w.sum = ∑ j ∈ Finset.range m, f (m - j) := by
              have h1 : w.sum = ∑ i : Fin m, σ.coeffs ⟨i.1, Nat.lt_trans i.2 hm_lt⟩ := by
                simp [w, List.sum_ofFn]
              rw [h1]
              refine sum_fin_eq_sum_range _ _ fun i ↦ ?_
              rw [hall i.1 (lt_min (Nat.lt_trans i.2 hm_lt) i.2),
                coeffAt_of_lt σ (Nat.lt_trans i.2 hm_lt)]
            have hbij : ∑ j ∈ Finset.range m, f (m - j) = ∑ i ∈ Finset.Icc 1 m, f i := by
              refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
              · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
              · intro i hi; rw [Finset.mem_Icc] at hi
                exact ⟨m - i, Finset.mem_range.mpr (by omega), by omega⟩
              · intros; rfl
            rw [hw_sum, hbij]
            exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hmN)
          · have hs_σ : s < σ.length := lt_of_lt_of_le hs_min (Nat.min_le_left _ _)
            have hs_m : s < m := lt_of_lt_of_le hs_min (Nat.min_le_right _ _)
            rcases lt_or_gt_of_ne hne with hlt_c | hgt_c
            · let f_top : ℕ → ℕ := fun i ↦ if m - s ≤ i then f i else 0
              let f_bot : ℕ → ℕ := fun i ↦ if i < m - s then f i else 0
              have hf_split : ∀ i, f i = f_top i + f_bot i := by
                intro i; simp only [f_top, f_bot]; split_ifs <;> omega
              let N_top := ∑ i ∈ Finset.Icc 1 N, f_top i * plrsSeq σ i
              let N_bot := ∑ i ∈ Finset.Icc 1 N, f_bot i * plrsSeq σ i
              have hN_split : N_top + N_bot = N := by
                have hadd : N_top + N_bot =
                    ∑ i ∈ Finset.Icc 1 N, (f_top i + f_bot i) * plrsSeq σ i := by
                  simp_rw [add_mul, Finset.sum_add_distrib, N_top, N_bot]
                rw [hadd]
                simp_rw [← hf_split]
                exact hf.2.2
              have hN_top_pos : 0 < N_top := by
                have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmN⟩
                have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm_mem
                  (f := fun i ↦ f_top i * plrsSeq σ i)
                have hft_m : f_top m = f m := ite_eq_left (by omega)
                have hpos : 0 < f m * plrsSeq σ m := Nat.mul_pos hfm_pos (plrsSeq_pos σ hm1)
                rw [hft_m] at hle
                exact lt_of_lt_of_le hpos hle
              have hN_bot_lt : N_bot < N := by omega
              have htop_val_formula : N_top =
                  (∑ j ∈ Finset.range s, coeffAt σ j * plrsSeq σ (m - j)) +
                    f (m - s) * plrsSeq σ (m - s) := by
                have hsub : N_top = ∑ i ∈ Finset.Icc (m - s) m, f i * plrsSeq σ i := by
                  have h1 : N_top = ∑ i ∈ Finset.Icc (m - s) N, f_top i * plrsSeq σ i := by
                    unfold N_top
                    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ m - s))]
                    intro i hi1 hims
                    rw [Finset.mem_Icc] at hi1 hims
                    have : f_top i = 0 := ite_eq_right (by omega)
                    rw [this, zero_mul]
                  have h2 : ∑ i ∈ Finset.Icc (m - s) N, f_top i * plrsSeq σ i =
                      ∑ i ∈ Finset.Icc (m - s) m, f_top i * plrsSeq σ i := by
                    symm
                    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmN) fun i hiN him ↦ ?_
                    rw [Finset.mem_Icc] at hiN him
                    have : f_top i = 0 := by simp [f_top, hsupp i (by omega)]
                    rw [this, zero_mul]
                  rw [h1, h2]
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  rw [Finset.mem_Icc] at hi
                  rw [show f_top i = f i from ite_eq_left hi.1]
                rw [hsub]
                have hbij : ∑ i ∈ Finset.Icc (m - s) m, f i * plrsSeq σ i =
                    ∑ j ∈ Finset.range (s + 1), f (m - j) * plrsSeq σ (m - j) := by
                  refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
                  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
                  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
                  · intro j hj; rw [Finset.mem_range] at hj
                    exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro i hi; rw [Finset.mem_Icc] at hi
                    rw [show m - (m - i) = i by omega]
                rw [hbij, Finset.sum_range_succ]
                congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [Finset.mem_range] at hj
                rw [hpre j hj]
              have htop_sum_formula : ∑ i ∈ Finset.Icc 1 N, f_top i =
                  (∑ j ∈ Finset.range s, coeffAt σ j) + f (m - s) := by
                have h1 : ∑ i ∈ Finset.Icc 1 N, f_top i = ∑ i ∈ Finset.Icc (m - s) m, f i := by
                  have ha : ∑ i ∈ Finset.Icc 1 N, f_top i =
                      ∑ i ∈ Finset.Icc (m - s) N, f_top i := by
                    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ m - s))]
                    intro i hi1 hims; rw [Finset.mem_Icc] at hi1 hims
                    exact ite_eq_right (by omega)
                  have hb : ∑ i ∈ Finset.Icc (m - s) N, f_top i =
                      ∑ i ∈ Finset.Icc (m - s) m, f_top i := by
                    symm
                    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmN) fun i hiN him ↦ ?_
                    rw [Finset.mem_Icc] at hiN him
                    simp [f_top, hsupp i (by omega)]
                  rw [ha, hb]
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  rw [Finset.mem_Icc] at hi
                  exact ite_eq_left hi.1
                rw [h1]
                have hbij : ∑ i ∈ Finset.Icc (m - s) m, f i =
                    ∑ j ∈ Finset.range (s + 1), f (m - j) := by
                  refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
                  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
                  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
                  · intro j hj; rw [Finset.mem_range] at hj
                    exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro i hi; rw [Finset.mem_Icc] at hi
                    rw [show m - (m - i) = i by omega]
                rw [hbij, Finset.sum_range_succ]
                congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [Finset.mem_range] at hj
                exact hpre j hj
              have hf_sum_split : repSummands N f =
                  (∑ i ∈ Finset.Icc 1 N, f_top i) + ∑ i ∈ Finset.Icc 1 N, f_bot i := by
                unfold repSummands
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ hf_split i
              rcases Nat.eq_zero_or_pos N_bot with hNb0 | hNb_pos
              · let ℓ := m - s - 1
                let w := (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs_σ⟩) ++
                  [f (m - s)] ++ List.replicate ℓ 0 ++ []
                have hq_lt : f (m - s) < σ.coeffs ⟨s, hs_σ⟩ := by
                  rwa [coeffAt_of_lt σ hs_σ] at hlt_c
                have hq_pos : s = 0 → 0 < f (m - s) := by rintro rfl; simpa using hfm_pos
                have hw_leg : IsLegalPLRSWord σ w :=
                  IsLegalPLRSWord.block s hs_σ (f (m - s)) hq_lt hq_pos ℓ IsLegalPLRSWord.nil
                have hw_val : plrsWordVal σ w = N := by
                  rw [plrsWordVal_block_eq σ s hs_σ]
                  simp only [List.length_nil, plrsWordVal_nil, add_zero]
                  have h1 : s + 1 + ℓ = m := by omega
                  have h2 : ℓ + 1 = m - s := by omega
                  rw [h1, h2, ← htop_val_formula]
                  omega
                have hw_eq : w = plrsGreedy σ N :=
                  (isLegalPLRSWord_and_plrsWordVal_eq_iff hnd).mp ⟨hw_leg, hw_val⟩
                rw [← hw_eq, hf_sum_split, htop_sum_formula]
                have hw_sum : w.sum = (∑ j ∈ Finset.range s, coeffAt σ j) + f (m - s) := by
                  simp only [w, List.sum_append, List.sum_singleton, List.sum_replicate,
                    nsmul_zero, List.sum_nil, add_zero, List.sum_ofFn]
                  congr 1
                  exact sum_fin_eq_sum_range _ _ fun i ↦
                    (coeffAt_of_lt σ (Nat.lt_trans i.2 hs_σ)).symm
                rw [hw_sum]
                omega
              · have hf_bot_above : ∀ i, m - s - 1 < i → f_bot i = 0 := by
                  intro i hi; simp [f_bot, show ¬ i < m - s by omega]
                have hbot_eq : ∑ i ∈ Finset.Icc 1 (m - s - 1), f_bot i * plrsSeq σ i = N_bot :=
                  sum_Icc_eq_of_above (fun i ↦ f_bot i * plrsSeq σ i)
                    (fun i hi ↦ by rw [hf_bot_above i hi, zero_mul])
                    (fun i hi ↦ by simp [f_bot, hf.2.1 i hi])
                obtain ⟨hfb_valid, hfb_sum⟩ := isValidRep_of_bounded_sum hnd
                  (by simp [f_bot, hf.1]) hf_bot_above hbot_eq
                have hfb_sum_N : repSummands N_bot f_bot = ∑ i ∈ Finset.Icc 1 N, f_bot i := by
                  rw [hfb_sum]
                  exact sum_Icc_eq_of_above f_bot hf_bot_above
                    (fun i hi ↦ by simp [f_bot, hf.2.1 i hi])
                have hb_min : (plrsGreedy σ N_bot).sum ≤ ∑ i ∈ Finset.Icc 1 N, f_bot i := by
                  rw [← hfb_sum_N]
                  exact ihN N_bot hN_bot_lt hNb_pos f_bot hfb_valid
                let b := plrsGreedy σ N_bot
                have hb_leg : IsLegalPLRSWord σ b := isLegalPLRSWord_plrsGreedy hnd N_bot
                have hb_val : plrsWordVal σ b = N_bot := plrsWordVal_plrsGreedy hnd N_bot
                by_cases hb_len : b.length < m - s
                · let ℓ := (m - s - 1) - b.length
                  let w := (List.ofFn fun i : Fin s ↦ σ.coeffs ⟨i.1, Nat.lt_trans i.2 hs_σ⟩) ++
                    [f (m - s)] ++ List.replicate ℓ 0 ++ b
                  have hq_lt : f (m - s) < σ.coeffs ⟨s, hs_σ⟩ := by
                    rwa [coeffAt_of_lt σ hs_σ] at hlt_c
                  have hq_pos : s = 0 → 0 < f (m - s) := by rintro rfl; simpa using hfm_pos
                  have hw_leg : IsLegalPLRSWord σ w :=
                    IsLegalPLRSWord.block s hs_σ (f (m - s)) hq_lt hq_pos ℓ hb_leg
                  have hw_val : plrsWordVal σ w = N := by
                    rw [plrsWordVal_block_eq σ s hs_σ, hb_val]
                    have h1 : s + 1 + ℓ + b.length = m := by omega
                    have h2 : ℓ + b.length + 1 = m - s := by omega
                    rw [h1, h2, ← htop_val_formula, hN_split]
                  have hw_eq : w = plrsGreedy σ N :=
                    (isLegalPLRSWord_and_plrsWordVal_eq_iff hnd).mp ⟨hw_leg, hw_val⟩
                  rw [← hw_eq, hf_sum_split, htop_sum_formula]
                  have hw_sum : w.sum =
                      (∑ j ∈ Finset.range s, coeffAt σ j) + f (m - s) + b.sum := by
                    simp only [w, List.sum_append, List.sum_singleton, List.sum_replicate,
                      nsmul_zero, add_zero, List.sum_ofFn]
                    congr 2
                    exact sum_fin_eq_sum_range _ _ fun i ↦
                      (coeffAt_of_lt σ (Nat.lt_trans i.2 hs_σ)).symm
                  have hb_sum_le : b.sum ≤ ∑ i ∈ Finset.Icc 1 N, f_bot i := hb_min
                  rw [hw_sum]
                  omega
                · have hb_ge : m - s ≤ b.length := Nat.not_lt.mp hb_len
                  have hb_ne : b ≠ [] := List.length_pos_iff.mp (by omega)
                  let M := max m b.length
                  let g : ℕ → ℕ := fun i ↦ f_top i + wordToCoeff b i
                  have hg0 : g 0 = 0 := by simp [g, f_top, hf.1, wordToCoeff]
                  have hg_above : ∀ i, M < i → g i = 0 := by
                    intro i hi
                    have h1 : f_top i = 0 := by simp [f_top, hsupp i (by omega)]
                    have h2 : wordToCoeff b i = 0 := by
                      rw [wordToCoeff, dite_eq_right (by omega)]
                    simp [g, h1, h2]
                  have hg_val_M : ∑ i ∈ Finset.Icc 1 M, g i * plrsSeq σ i = N := by
                    simp_rw [g, add_mul, Finset.sum_add_distrib]
                    rw [sum_wordToCoeff_mul σ b M (le_max_right _ _), hb_val]
                    have hft_M : ∑ i ∈ Finset.Icc 1 M, f_top i * plrsSeq σ i = N_top :=
                      sum_Icc_eq_of_above (fun i ↦ f_top i * plrsSeq σ i)
                        (fun i hi ↦ by simp [f_top, hsupp i (by omega)])
                        (fun i hi ↦ by simp [f_top, hf.2.1 i hi])
                    rw [hft_M, hN_split]
                  obtain ⟨hg_valid, hg_sum⟩ := isValidRep_of_bounded_sum hnd hg0 hg_above hg_val_M
                  have hg_le_f : repSummands N g ≤ repSummands N f := by
                    rw [hg_sum, hf_sum_split]
                    simp_rw [g, Finset.sum_add_distrib]
                    rw [sum_wordToCoeff b M (le_max_right _ _)]
                    have hft_M : ∑ i ∈ Finset.Icc 1 M, f_top i = ∑ i ∈ Finset.Icc 1 N, f_top i :=
                      sum_Icc_eq_of_above f_top
                        (fun i hi ↦ by simp [f_top, hsupp i (by omega)])
                        (fun i hi ↦ by simp [f_top, hf.2.1 i hi])
                    rw [hft_M]
                    exact Nat.add_le_add_left hb_min _
                  have hb_top_pos : 0 < wordToCoeff b b.length := by
                    rw [wordToCoeff, dite_eq_left ⟨by omega, le_rfl⟩]
                    simpa using hb_leg.head_pos hb_ne
                  have hblen_le_N : b.length ≤ N := by
                    by_contra hgt
                    have := hg_valid.2.1 b.length (by omega)
                    have : 0 < g b.length := by simp only [g]; omega
                    omega
                  have hpot : repPotential N f < repPotential N g := by
                    refine repPotential_strict_increase hf (k := b.length) (by omega)
                      hblen_le_N ?_ ?_
                    · have hfb0 : f_bot b.length = 0 := ite_eq_right (by omega)
                      rw [hf_split b.length, hfb0, add_zero]
                      simp only [g]
                      omega
                    · intro i hi _
                      have hfb0 : f_bot i = 0 := ite_eq_right (by omega)
                      have hwb0 : wordToCoeff b i = 0 := by
                        rw [wordToCoeff, dite_eq_right (by omega)]
                      rw [hf_split i, hfb0, add_zero]
                      simp [g, hwb0]
                  have hlt_pot := repPotential_lt hf
                  exact le_trans (ih_pot g hg_valid (by omega)) hg_le_f
            · have hs1_lt : s + 1 < σ.length := by
                by_contra hge
                have hs1_eq : s + 1 = σ.length := by omega
                have hm_ge : σ.length ≤ m := by omega
                refine hfull_win ⟨hm_ge, fun j hj ↦ ?_⟩
                rw [Finset.mem_range] at hj
                rcases eq_or_lt_of_le (show j ≤ s by omega) with rfl | hlt_s
                · omega
                · rw [hpre j hlt_s]
              obtain ⟨g, hg_valid, hg_sum, hg_pot⟩ :=
                carry_overflow_block hnd hanti hf hm1 hsupp hs_m hs1_lt hpre hgt_c
              have hlt_pot := repPotential_lt hf
              exact le_trans (ih_pot g hg_valid (by omega)) hg_sum
  intro N hN d hd_pos hd_val
  let M := d.support.sup id
  have hd_above : ∀ i, M < i → d i = 0 := by
    intro i hi
    by_contra hne
    have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hne
    have hle : i ≤ M := Finset.le_sup (f := id) hmem
    omega
  have hd_zero : d 0 = 0 := by
    by_contra hne
    have := hd_pos 0 (Finsupp.mem_support_iff.mpr hne)
    omega
  have hd_sum_M : ∑ i ∈ Finset.Icc 1 M, d i * plrsSeq σ i = N := by
    rw [← hd_val]
    symm
    refine Finset.sum_subset ?_ fun i hiM hisupp ↦ ?_
    · intro i hi
      exact Finset.mem_Icc.mpr ⟨hd_pos i hi, Finset.le_sup (f := id) hi⟩
    · rw [Finsupp.notMem_support_iff.mp hisupp, zero_mul]
  obtain ⟨hd_valid, hd_rep_sum⟩ := isValidRep_of_bounded_sum hnd hd_zero hd_above hd_sum_M
  have hd_tot : ∑ i ∈ Finset.Icc 1 M, d i = ∑ i ∈ d.support, d i := by
    symm
    refine Finset.sum_subset ?_ fun i _ hisupp ↦ Finsupp.notMem_support_iff.mp hisupp
    intro i hi
    exact Finset.mem_Icc.mpr ⟨hd_pos i hi, Finset.le_sup (f := id) hi⟩
  rw [← hd_tot, ← hd_rep_sum]
  exact hmain N hN d hd_valid

/-! ### Section 3: Corollary 3.15 (`k`-bonacci Summand Minimality) -/

/-- For every `k ≥ 2`, the `k`-bonacci PLRS `kbonacciSignature k` is summand minimal. -/
theorem isSummandMinimalPLRS_kbonacciSignature {k : ℕ} (hk : 2 ≤ k) :
    IsSummandMinimalPLRS (kbonacciSignature k (by omega)) :=
  isSummandMinimalPLRS_of_antitone (isNonDegenerate_kbonacciSignature hk)
    (antitone_kbonacciSignature k (by omega))

/-- Summand minimality on `{x_{n+1}}_{n ≥ 1}`: for `k ≥ 2`, if `a` is any legal `k`-bonacci word
(`[]` or starting with `1`, entries in `{0, 1}`, and no `k` consecutive `1`s) and `d : ℕ →₀ ℕ` is
any nonnegative integer combination of `{H_i}_{i ≥ 1}` with the same represented value, then
`a.sum ≤ ∑ i ∈ d.support, d i`. -/
theorem kbonacci_zeckendorf_summand_minimal {k : ℕ} (hk : 2 ≤ k) {a : List ℕ}
    (ha : IsLegalPLRSWord (kbonacciSignature k (by omega)) a) (d : ℕ →₀ ℕ)
    (hd_pos : ∀ i ∈ d.support, 1 ≤ i)
    (hval : ∑ i ∈ d.support, d i * plrsSeq (kbonacciSignature k (by omega)) i =
      plrsWordVal (kbonacciSignature k (by omega)) a) :
    a.sum ≤ ∑ i ∈ d.support, d i := by
  let σ := kbonacciSignature k (by omega)
  have hnd : σ.IsNonDegenerate := isNonDegenerate_kbonacciSignature hk
  rcases eq_or_ne a [] with rfl | hne
  · simp
  · have hpos : 1 ≤ plrsWordVal σ a := by
      have h1 : 1 ≤ plrsSeq σ a.length :=
        plrsSeq_pos σ (List.length_pos_iff.mpr hne)
      exact le_trans h1 (ha.plrsSeq_le_plrsWordVal hne)
    have ha_eq : a = plrsGreedy σ (plrsWordVal σ a) :=
      (isLegalPLRSWord_and_plrsWordVal_eq_iff hnd).mp ⟨ha, rfl⟩
    rw [ha_eq]
    exact (isSummandMinimalPLRS_kbonacciSignature hk).2 (plrsWordVal σ a) hpos d hd_pos hval

/-- Summand minimality including `x₁ = 1` alongside `{x_i}_{i ≥ 2}`: because `x₁ = x₂ = 1`,
allowing a nonnegative coefficient `d₀` on `x₁ = 1` in addition to `d : ℕ →₀ ℕ` on
`{x_{i+1}}_{i ≥ 1}` still uses at least `a.sum` summands (`a.sum ≤ d₀ + ∑ i ∈ d.support, d i`). -/
theorem kbonacci_zeckendorf_summand_minimal_with_x1 {k : ℕ} (hk : 2 ≤ k) {a : List ℕ}
    (ha : IsLegalPLRSWord (kbonacciSignature k (by omega)) a) (d₀ : ℕ) (d : ℕ →₀ ℕ)
    (hd_pos : ∀ i ∈ d.support, 1 ≤ i)
    (hval : d₀ + ∑ i ∈ d.support, d i * plrsSeq (kbonacciSignature k (by omega)) i =
      plrsWordVal (kbonacciSignature k (by omega)) a) :
    a.sum ≤ d₀ + ∑ i ∈ d.support, d i := by
  let σ := kbonacciSignature k (by omega)
  let d' : ℕ →₀ ℕ := d + Finsupp.single 1 d₀
  have hd'_pos : ∀ i ∈ d'.support, 1 ≤ i := by
    intro i hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hid | hi1
    · exact hd_pos i hid
    · have : i = 1 := ((Finsupp.mem_support_single i 1 d₀).mp hi1).1
      omega
  have hsum_add : ∑ i ∈ d'.support, d' i = (∑ i ∈ d.support, d i) + d₀ := by
    have h1 : d'.sum (fun _ v ↦ v) = d.sum (fun _ v ↦ v) +
        (Finsupp.single 1 d₀).sum (fun _ v ↦ v) :=
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [Finsupp.sum_single_index rfl] at h1
    simpa [Finsupp.sum] using h1
  have hval_add : ∑ i ∈ d'.support, d' i * plrsSeq σ i =
      (∑ i ∈ d.support, d i * plrsSeq σ i) + d₀ := by
    have h1 : d'.sum (fun i v ↦ v * plrsSeq σ i) =
        d.sum (fun i v ↦ v * plrsSeq σ i) +
          (Finsupp.single 1 d₀).sum (fun i v ↦ v * plrsSeq σ i) :=
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
    rw [Finsupp.sum_single_index (by simp)] at h1
    simpa [Finsupp.sum, plrsSeq_one] using h1
  have hval' : ∑ i ∈ d'.support, d' i * plrsSeq (kbonacciSignature k (by omega)) i =
      plrsWordVal (kbonacciSignature k (by omega)) a := by
    change ∑ i ∈ d'.support, d' i * plrsSeq σ i = plrsWordVal σ a
    change d₀ + ∑ i ∈ d.support, d i * plrsSeq σ i = plrsWordVal σ a at hval
    rw [hval_add]
    omega
  have hmin := kbonacci_zeckendorf_summand_minimal hk ha d' hd'_pos hval'
  omega

end Papers.arxiv_2510_15923

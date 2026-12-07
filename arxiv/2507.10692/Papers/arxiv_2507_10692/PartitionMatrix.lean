module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwar Al Ghabra, Benjamin Piché, Vasilisa
   Shramchenko, "Triangular isomonodromic solutions to a Fuchsian system from superelliptic
   curves", arXiv:2507.10692 (v3), https://arxiv.org/abs/2507.10692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Upper-Triangular Partition Matrices and Matrix Calculus (`arXiv:2507.10692v3`)

Algebraic, combinatorial, and differential identities for the upper-triangular
partition-exponential matrix `M` and diagonal matrix `D` used in
Anwar Al Ghabra, Benjamin Piché, and Vasilisa Shramchenko,
*Triangular isomonodromic solutions to a Fuchsian system from superelliptic curves*,
`arXiv:2507.10692v3`.

## Main declarations

* `partitionWeight`: partition-weighted exponential sum `∑ q ⊢ d, ∏ j, κ j ^ σ_q(j) / σ_q(j)!`.
* `sum_partitionWeight_mul`, `sum_partitionWeight_mul_neg`: convolution and inverse identities.
* `upperTriangularM`: upper-triangular unipotent Toeplitz matrix `M` with entries from
  `partitionWeight`, multiplication law `upperTriangularM_mul`, and inverse `upperTriangularM_inv`.
* `exponent`, `diagonalD`, `diagonalDInv`, `diagonalDDeriv`: exponents `β_k^{(i)}` and diagonal
  matrix `D` with derivative `hasDerivAt_diagonalD_apply` and inverse `diagonalD_inv_eq`.
* `partitionWeightDeriv`, `upperTriangularMDeriv`, `hasDerivAt_upperTriangularM_apply`:
  uncancelled and logarithmic-derivative formulas for `M_z`.
* `partitionContrib`, `partitionContrib_eq`: alternating binomial sum `C(q, t)` and collapse to
  indiscrete partitions.
* `upperTriangularMDeriv_mul_inv`, `sum_mul_partitionWeight_mul_neg`,
  `upperTriangularM_conj_diagonalDDeriv_mul_inv`: key log-derivative identities for `M_z M⁻¹` and
  `M D_z D⁻¹ M⁻¹`.

## Source correspondence

* Eq. `\label{M}`, `\label{D}`, Example 5 (`\label{bj5x5}`): `upperTriangularM`, `diagonalD`,
  `partitionWeight_one`–`partitionWeight_four`, `upperTriangularM_five_eq`.
* Lemma 7 (`\label{prop1}`), Eqs. `\label{M-1}`, `\label{prod-sum}`, `\label{temp}`:
  `hasDerivAt_diagonalD_apply`, `hasDerivAt_upperTriangularM_apply`, `diagonalD_inv_eq`,
  `sum_partitionWeight_mul`, `upperTriangularM_inv`.
* Proof of Theorem 4 (`\label{cjtpiche}`), Eqs. `\label{Cqt}`, `\label{rtemp}`:
  `partitionContrib`, `partitionContrib_eq`, `upperTriangularMDeriv_mul_inv`,
  `sum_mul_partitionWeight_mul_neg`, `upperTriangularM_conj_diagonalDDeriv_mul_inv`.
* Proof of Theorem 9 (`\label{thm_monodromy}`): `partitionWeight_scale`, `upperTriangularM_mul`.
-/

public section

namespace Papers.arxiv_2507_10692

open Finset

/-! ### Partition weights and small-degree expansions -/

/-- The partition weight `∑ q ⊢ d, ∏ j ∈ Icc 1 d, κ j ^ σ_q(j) / σ_q(j)!`, where `σ_q(j)` is
the multiplicity of `j` in the partition `q`. -/
noncomputable def partitionWeight (κ : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ q : Nat.Partition d,
    ∏ j ∈ Icc 1 d, κ j ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ)

/-- Unfolding lemma for `partitionWeight`. -/
theorem partitionWeight_def (κ : ℕ → ℂ) (d : ℕ) :
    partitionWeight κ d =
      ∑ q : Nat.Partition d,
        ∏ j ∈ Icc 1 d, κ j ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ) := by
  unfold partitionWeight; rfl

@[simp]
theorem partitionWeight_zero (κ : ℕ → ℂ) : partitionWeight κ 0 = 1 := by
  simp [partitionWeight_def]

/-- Partition weight at `d = 1` (Example 5, `ψ₁`). -/
theorem partitionWeight_one (κ : ℕ → ℂ) : partitionWeight κ 1 = κ 1 := by
  simp [partitionWeight_def]

private def mkPart (d : ℕ) (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) (hs : l.sum = d) :
    Nat.Partition d :=
  ⟨l, fun h ↦ hp _ (Multiset.mem_coe.mp h), by simpa using hs⟩

private lemma partition_eq_mkPart {d : ℕ} {q : Nat.Partition d} {l : List ℕ}
    (hl : q.parts.sort (· ≥ ·) = l) (hp : ∀ x ∈ l, 0 < x) (hs : l.sum = d) :
    q = mkPart d l hp hs :=
  Nat.Partition.ext ((Multiset.sort_eq q.parts (· ≥ ·)).symm.trans (hl ▸ rfl))

private lemma length_le_sum_of_pos {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha : 1 ≤ a := hl a List.mem_cons_self
    have ht : t.length ≤ t.sum := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    omega

private lemma partition_sort_props {d : ℕ} (q : Nat.Partition d) :
    let l := q.parts.sort (· ≥ ·)
    l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = d ∧ l.length ≤ d := by
  intro l
  have hl_eq : (l : Multiset ℕ) = q.parts := Multiset.sort_eq q.parts (· ≥ ·)
  have hl_pos : ∀ x ∈ l, 0 < x := fun x hx ↦ q.parts_pos (hl_eq ▸ Multiset.mem_coe.mpr hx)
  have hl_sum : l.sum = d := by simpa [q.parts_sum] using congrArg Multiset.sum hl_eq
  exact ⟨Multiset.pairwise_sort q.parts (· ≥ ·), hl_pos, hl_sum,
    hl_sum ▸ length_le_sum_of_pos hl_pos⟩

private lemma sum_partition_eq_list {d : ℕ} (l : List (Nat.Partition d))
    (hl_mem : ∀ q : Nat.Partition d, q ∈ l) (hl_nodup : l.Nodup)
    (f : Nat.Partition d → ℂ) :
    (∑ q : Nat.Partition d, f q) = (l.map f).sum := by
  have huniv : (Finset.univ : Finset (Nat.Partition d)) = l.toFinset := by
    ext q; simp [hl_mem q]
  rw [huniv, List.sum_toFinset f hl_nodup]

/-- Partition weight at `d = 2` (Example 5, `ψ₂ = κ₂ + (1/2) κ₁²`). -/
theorem partitionWeight_two (κ : ℕ → ℂ) :
    partitionWeight κ 2 = κ 2 + 1 / 2 * κ 1 ^ 2 := by
  let p₁ := mkPart 2 [2] (by simp) rfl
  let p₂ := mkPart 2 [1, 1] (by simp) rfl
  have hmem : ∀ q : Nat.Partition 2, q ∈ [p₁, p₂] := fun q ↦ by
    obtain ⟨hl_s, hl_p, hl_sum, hl_len⟩ := partition_sort_props q
    rcases h_l : q.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp [h_l] at hl_sum
    · have ha : a = 2 := by simpa [h_l] using hl_sum
      subst ha; simp [partition_eq_mkPart h_l, p₁]
    · rw [h_l] at hl_sum hl_s hl_p
      simp only [List.sum_cons, List.sum_nil, add_zero] at hl_sum
      have hab : b ≤ a := (List.pairwise_cons.mp hl_s).1 b List.mem_cons_self
      have hb : 0 < b := hl_p b (by simp)
      rcases (by omega : a = 1 ∧ b = 1) with ⟨rfl, rfl⟩
      simp [partition_eq_mkPart h_l, p₂]
    · simp [h_l] at hl_len
  have hnodup : ([p₁, p₂] : List (Nat.Partition 2)).Nodup :=
    List.Nodup.of_map (fun p : Nat.Partition 2 ↦ p.parts.count 2)
      (by simp [p₁, p₂, mkPart])
  rw [partitionWeight_def, sum_partition_eq_list [p₁, p₂] hmem hnodup]
  have hprod (xs : List ℕ) :
      (∏ j ∈ Icc 1 2, κ j ^ (Multiset.count j (xs : Multiset ℕ)) /
        ((Multiset.count j (xs : Multiset ℕ)).factorial : ℂ)) =
        (κ 1 ^ (xs.count 1) / ((xs.count 1).factorial : ℂ)) *
        (κ 2 ^ (xs.count 2) / ((xs.count 2).factorial : ℂ)) := by
    rw [prod_Icc_succ_top (by decide), Icc_self, prod_singleton]; simp [Multiset.coe_count]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    p₁, p₂, mkPart, hprod]
  norm_num [List.count_cons]; ring

/-- Partition weight at `d = 3` (Example 5, `ψ₃ = κ₃ + κ₁ κ₂ + (1/6) κ₁³`). -/
theorem partitionWeight_three (κ : ℕ → ℂ) :
    partitionWeight κ 3 = κ 3 + κ 1 * κ 2 + 1 / 6 * κ 1 ^ 3 := by
  let p₁ := mkPart 3 [3] (by simp) rfl
  let p₂ := mkPart 3 [2, 1] (by simp) rfl
  let p₃ := mkPart 3 [1, 1, 1] (by simp) rfl
  have hmem : ∀ q : Nat.Partition 3, q ∈ [p₁, p₂, p₃] := fun q ↦ by
    obtain ⟨hl_s, hl_p, hl_sum, hl_len⟩ := partition_sort_props q
    rcases h_l : q.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp [h_l] at hl_sum
    · have ha : a = 3 := by simpa [h_l] using hl_sum
      subst ha; simp [partition_eq_mkPart h_l, p₁]
    · rw [h_l] at hl_sum hl_s hl_p
      simp only [List.sum_cons, List.sum_nil, add_zero] at hl_sum
      have hab : b ≤ a := (List.pairwise_cons.mp hl_s).1 b List.mem_cons_self
      have hb : 0 < b := hl_p b (by simp)
      rcases (by omega : a = 2 ∧ b = 1) with ⟨rfl, rfl⟩
      simp [partition_eq_mkPart h_l, p₂]
    · rw [h_l] at hl_sum hl_s hl_p
      simp only [List.sum_cons, List.sum_nil, add_zero] at hl_sum
      have hab : b ≤ a := (List.pairwise_cons.mp hl_s).1 b (by simp)
      have hbc : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hl_s).2).1 c (by simp)
      have hc : 0 < c := hl_p c (by simp)
      rcases (by omega : a = 1 ∧ b = 1 ∧ c = 1) with ⟨rfl, rfl, rfl⟩
      simp [partition_eq_mkPart h_l, p₃]
    · simp [h_l] at hl_len; omega
  have hnodup : ([p₁, p₂, p₃] : List (Nat.Partition 3)).Nodup :=
    List.Nodup.of_map (fun p : Nat.Partition 3 ↦ (p.parts.count 3, p.parts.count 2))
      (by simp [p₁, p₂, p₃, mkPart])
  rw [partitionWeight_def, sum_partition_eq_list [p₁, p₂, p₃] hmem hnodup]
  have hprod (xs : List ℕ) :
      (∏ j ∈ Icc 1 3, κ j ^ (Multiset.count j (xs : Multiset ℕ)) /
        ((Multiset.count j (xs : Multiset ℕ)).factorial : ℂ)) =
        (κ 1 ^ (xs.count 1) / ((xs.count 1).factorial : ℂ)) *
        (κ 2 ^ (xs.count 2) / ((xs.count 2).factorial : ℂ)) *
        (κ 3 ^ (xs.count 3) / ((xs.count 3).factorial : ℂ)) := by
    rw [prod_Icc_succ_top (by decide), prod_Icc_succ_top (by decide), Icc_self, prod_singleton]
    simp [Multiset.coe_count]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    p₁, p₂, p₃, mkPart, hprod]
  norm_num [List.count_cons]; ring

/-- Partition weight at `d = 4`
(Example 5, `ψ₄ = κ₄ + κ₁ κ₃ + (1/2) κ₂² + (1/2) κ₁² κ₂ + (1/24) κ₁⁴`). -/
theorem partitionWeight_four (κ : ℕ → ℂ) :
    partitionWeight κ 4 =
      κ 4 + κ 1 * κ 3 + 1 / 2 * κ 2 ^ 2 + 1 / 2 * κ 1 ^ 2 * κ 2 + 1 / 24 * κ 1 ^ 4 := by
  let p₁ := mkPart 4 [4] (by simp) rfl
  let p₂ := mkPart 4 [3, 1] (by simp) rfl
  let p₃ := mkPart 4 [2, 2] (by simp) rfl
  let p₄ := mkPart 4 [2, 1, 1] (by simp) rfl
  let p₅ := mkPart 4 [1, 1, 1, 1] (by simp) rfl
  have hmem : ∀ q : Nat.Partition 4, q ∈ [p₁, p₂, p₃, p₄, p₅] := fun q ↦ by
    obtain ⟨hl_s, hl_p, hl_sum, hl_len⟩ := partition_sort_props q
    rcases h_l : q.parts.sort (· ≥ ·) with
      _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
    · simp [h_l] at hl_sum
    · have ha : a = 4 := by simpa [h_l] using hl_sum
      subst ha; simp [partition_eq_mkPart h_l, p₁]
    · rw [h_l] at hl_sum hl_s hl_p
      simp only [List.sum_cons, List.sum_nil, add_zero] at hl_sum
      have hab : b ≤ a := (List.pairwise_cons.mp hl_s).1 b List.mem_cons_self
      have hb : 0 < b := hl_p b (by simp)
      rcases (by omega : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [partition_eq_mkPart h_l, p₂, p₃]
    · rw [h_l] at hl_sum hl_s hl_p
      simp only [List.sum_cons, List.sum_nil, add_zero] at hl_sum
      have hab : b ≤ a := (List.pairwise_cons.mp hl_s).1 b (by simp)
      have hbc : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hl_s).2).1 c (by simp)
      have hc : 0 < c := hl_p c (by simp)
      rcases (by omega : a = 2 ∧ b = 1 ∧ c = 1) with ⟨rfl, rfl, rfl⟩
      simp [partition_eq_mkPart h_l, p₄]
    · rw [h_l] at hl_sum hl_s hl_p
      simp only [List.sum_cons, List.sum_nil, add_zero] at hl_sum
      have hs2 := (List.pairwise_cons.mp hl_s).2
      have hab : b ≤ a := (List.pairwise_cons.mp hl_s).1 b (by simp)
      have hbc : c ≤ b := (List.pairwise_cons.mp hs2).1 c (by simp)
      have hcd : d ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hs2).2).1 d (by simp)
      have hd : 0 < d := hl_p d (by simp)
      rcases (by omega : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) with ⟨rfl, rfl, rfl, rfl⟩
      simp [partition_eq_mkPart h_l, p₅]
    · simp [h_l] at hl_len; omega
  have hnodup : ([p₁, p₂, p₃, p₄, p₅] : List (Nat.Partition 4)).Nodup :=
    List.Nodup.of_map
      (fun p : Nat.Partition 4 ↦ (p.parts.count 4, p.parts.count 3, p.parts.count 2))
      (by simp [p₁, p₂, p₃, p₄, p₅, mkPart])
  rw [partitionWeight_def, sum_partition_eq_list [p₁, p₂, p₃, p₄, p₅] hmem hnodup]
  have hprod (xs : List ℕ) :
      (∏ j ∈ Icc 1 4, κ j ^ (Multiset.count j (xs : Multiset ℕ)) /
        ((Multiset.count j (xs : Multiset ℕ)).factorial : ℂ)) =
        (κ 1 ^ (xs.count 1) / ((xs.count 1).factorial : ℂ)) *
        (κ 2 ^ (xs.count 2) / ((xs.count 2).factorial : ℂ)) *
        (κ 3 ^ (xs.count 3) / ((xs.count 3).factorial : ℂ)) *
        (κ 4 ^ (xs.count 4) / ((xs.count 4).factorial : ℂ)) := by
    rw [prod_Icc_succ_top (by decide), prod_Icc_succ_top (by decide),
      prod_Icc_succ_top (by decide), Icc_self, prod_singleton]
    simp [Multiset.coe_count]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    p₁, p₂, p₃, p₄, p₅, mkPart, hprod]
  norm_num [List.count_cons]; ring

@[simp]
theorem partitionWeight_zero_fun (d : ℕ) :
    partitionWeight 0 d = if d = 0 then 1 else 0 := by
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte, partitionWeight_def]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : q.parts ≠ 0 := fun h0 ↦ hd (by simpa [h0] using q.parts_sum.symm)
    obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hne
    refine Finset.prod_eq_zero (mem_Icc.mpr ⟨q.parts_pos hj, q.le_of_mem_parts hj⟩) ?_
    simp [(Multiset.count_pos.mpr hj).ne']

private lemma sum_mul_count_parts_eq {d : ℕ} (q : Nat.Partition d) :
    ∑ j ∈ Icc 1 d, j * q.parts.count j = d := by
  have hsub : q.parts.toFinset ⊆ Icc 1 d := fun j hj ↦
    mem_Icc.mpr ⟨q.parts_pos (Multiset.mem_toFinset.mp hj),
      q.le_of_mem_parts (Multiset.mem_toFinset.mp hj)⟩
  rw [← Finset.sum_subset hsub fun j _ hj ↦ by
    rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hj), mul_zero]]
  have hmul : ∑ j ∈ q.parts.toFinset, j * q.parts.count j =
      ∑ j ∈ q.parts.toFinset, q.parts.count j • j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hmul, ← Finset.sum_multiset_count, q.parts_sum]

/-- Scaling identity `κ j ↦ c j * s ^ j` transforms `partitionWeight` by `s ^ d`. -/
theorem partitionWeight_scale (c : ℕ → ℂ) (s : ℂ) (d : ℕ) :
    partitionWeight (fun j ↦ c j * s ^ j) d = partitionWeight c d * s ^ d := by
  simp only [partitionWeight_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  calc
    ∏ j ∈ Icc 1 d, (c j * s ^ j) ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ)
        = ∏ j ∈ Icc 1 d,
            ((c j ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ)) *
              s ^ (j * q.parts.count j)) :=
          Finset.prod_congr rfl fun j _ ↦ by rw [mul_pow, ← pow_mul, div_mul_eq_mul_div]
    _ = (∏ j ∈ Icc 1 d, c j ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ)) *
          ∏ j ∈ Icc 1 d, s ^ (j * q.parts.count j) := Finset.prod_mul_distrib
    _ = (∏ j ∈ Icc 1 d, c j ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ)) * s ^ d := by
          rw [Finset.prod_pow_eq_pow_sum, sum_mul_count_parts_eq]

/-! ### Partition splitting combinatorics and convolution -/

private lemma sum_replicate_count_parts {d : ℕ} (p : Nat.Partition d) :
    (∑ j : Icc 1 d, Multiset.replicate (p.parts.count j.1) j.1) = p.parts := by
  ext m; rw [Multiset.count_sum']; simp only [Multiset.count_replicate]
  by_cases hm : m ∈ Icc 1 d
  · simpa [Subtype.ext_iff, eq_comm] using
      Fintype.sum_ite_eq (⟨m, hm⟩ : Icc 1 d) (fun j ↦ p.parts.count j.1)
  · have hm' : m ∉ p.parts := fun h ↦ hm (mem_Icc.mpr ⟨p.parts_pos h, p.le_of_mem_parts h⟩)
    rw [Multiset.count_eq_zero.mpr hm']
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with heq
    · exact (hm (by simpa [heq] using j.2)).elim
    · rfl

private lemma count_sum_replicate {d : ℕ} (f : Icc 1 d → ℕ) (m : ℕ) :
    (∑ j : Icc 1 d, Multiset.replicate (f j) j.1).count m =
      if hm : m ∈ Icc 1 d then f ⟨m, hm⟩ else 0 := by
  rw [Multiset.count_sum']; simp only [Multiset.count_replicate]
  by_cases hm : m ∈ Icc 1 d
  · simp only [hm, ↓reduceDIte]
    simpa [Subtype.ext_iff, eq_comm] using Fintype.sum_ite_eq (⟨m, hm⟩ : Icc 1 d) f
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with heq
    · exact (hm (by simpa [heq] using j.2)).elim
    · rfl

private lemma mem_sum_replicate_pos {d : ℕ} (f : Icc 1 d → ℕ) {i : ℕ}
    (hi : i ∈ ∑ j : Icc 1 d, Multiset.replicate (f j) j.1) : 0 < i := by
  obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hi
  rw [Multiset.mem_replicate] at hj; rw [hj.2]; exact (mem_Icc.mp j.2).1

private lemma partitionPair_heq {T K₁ K₂ : ℕ} (hK : K₁ = K₂)
    {a₁ : Nat.Partition K₁} {a₂ : Nat.Partition K₂}
    {b₁ : Nat.Partition (T - K₁)} {b₂ : Nat.Partition (T - K₂)}
    (ha : a₁.parts = a₂.parts) (hb : b₁.parts = b₂.parts) : HEq (a₁, b₁) (a₂, b₂) := by
  subst hK; exact heq_of_eq (Prod.ext (Nat.Partition.ext ha) (Nat.Partition.ext hb))

private lemma partitionChoice_heq {T : ℕ} {q₁ q₂ : Nat.Partition T} (hq : q₁ = q₂)
    {l₁ : Π j : Icc 1 T, Fin (q₁.parts.count j.1 + 1)}
    {l₂ : Π j : Icc 1 T, Fin (q₂.parts.count j.1 + 1)}
    (hl : ∀ j : Icc 1 T, (l₁ j).1 = (l₂ j).1) : HEq l₁ l₂ := by
  subst hq; exact heq_of_eq (funext fun j ↦ Fin.ext (hl j))

private def partitionAddEquiv (T : ℕ) :
    (Σ K : range (T + 1), Nat.Partition K.1 × Nat.Partition (T - K.1)) ≃
      (Σ q : Nat.Partition T, Π j : Icc 1 T, Fin (q.parts.count j.1 + 1)) where
  toFun x :=
    let hKT : x.1.1 ≤ T := Nat.lt_succ_iff.mp (mem_range.mp x.1.2)
    let r₁ := x.2.1
    let r₂ := x.2.2
    let q : Nat.Partition T :=
      ⟨r₁.parts + r₂.parts,
        fun hi ↦ (Multiset.mem_add.mp hi).elim (fun h ↦ r₁.parts_pos h) (fun h ↦ r₂.parts_pos h),
        by rw [Multiset.sum_add, r₁.parts_sum, r₂.parts_sum, Nat.add_sub_cancel' hKT]⟩
    ⟨q, fun j ↦ ⟨r₁.parts.count j.1, Nat.lt_succ_of_le (by simp [q, Multiset.count_add])⟩⟩
  invFun y :=
    let q := y.1; let l := y.2
    let parts₁ : Multiset ℕ := ∑ j : Icc 1 T, Multiset.replicate (l j).1 j.1
    let parts₂ : Multiset ℕ := ∑ j : Icc 1 T, Multiset.replicate (q.parts.count j.1 - (l j).1) j.1
    have hadd : parts₁ + parts₂ = q.parts := by
      rw [← Finset.sum_add_distrib]
      have hrep : ∀ j : Icc 1 T,
          Multiset.replicate (l j).1 j.1 + Multiset.replicate (q.parts.count j.1 - (l j).1) j.1 =
            Multiset.replicate (q.parts.count j.1) j.1 := fun j ↦ by
        rw [← Multiset.replicate_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (l j).2)]
      simp_rw [hrep]; exact sum_replicate_count_parts q
    have hsum_eq : parts₁.sum + parts₂.sum = T := by
      rw [← Multiset.sum_add, hadd, q.parts_sum]
    have hK_le : parts₁.sum ≤ T := by omega
    let r₁ : Nat.Partition parts₁.sum :=
      ⟨parts₁, fun hi ↦ mem_sum_replicate_pos (fun j ↦ (l j).1) hi, rfl⟩
    let r₂ : Nat.Partition (T - parts₁.sum) :=
      ⟨parts₂, fun hi ↦ mem_sum_replicate_pos (fun j ↦ q.parts.count j.1 - (l j).1) hi, by omega⟩
    ⟨⟨parts₁.sum, mem_range.mpr (Nat.lt_succ_of_le hK_le)⟩, (r₁, r₂)⟩
  left_inv x := by
    rcases x with ⟨⟨K, hK⟩, ⟨r₁, r₂⟩⟩
    have hKT : K ≤ T := Nat.lt_succ_iff.mp (mem_range.mp hK)
    have hp₁ : (∑ j : Icc 1 T, Multiset.replicate (r₁.parts.count j.1) j.1) = r₁.parts := by
      ext m; rw [count_sum_replicate]; split_ifs with hm
      · rfl
      · exact (Multiset.count_eq_zero.mpr fun h ↦
          hm (mem_Icc.mpr ⟨r₁.parts_pos h, (r₁.le_of_mem_parts h).trans hKT⟩)).symm
    have hK_eq : (∑ j : Icc 1 T, Multiset.replicate (r₁.parts.count j.1) j.1).sum = K := by
      rw [hp₁, r₁.parts_sum]
    have hp₂ : (∑ j : Icc 1 T,
        Multiset.replicate ((r₁.parts + r₂.parts).count j.1 - r₁.parts.count j.1) j.1) =
        r₂.parts := by
      simp_rw [Multiset.count_add, Nat.add_sub_cancel_left]
      ext m; rw [count_sum_replicate]; split_ifs with hm
      · rfl
      · exact (Multiset.count_eq_zero.mpr fun h ↦
          hm (mem_Icc.mpr ⟨r₂.parts_pos h, (r₂.le_of_mem_parts h).trans (Nat.sub_le T K)⟩)).symm
    exact Sigma.ext (Subtype.ext hK_eq) (partitionPair_heq hK_eq hp₁ hp₂)
  right_inv := fun ⟨q, l⟩ ↦ by
    dsimp only
    have hadd : (∑ j : Icc 1 T, Multiset.replicate (l j).1 j.1) +
        (∑ j : Icc 1 T, Multiset.replicate (q.parts.count j.1 - (l j).1) j.1) = q.parts := by
      rw [← Finset.sum_add_distrib]
      have hrep : ∀ j : Icc 1 T,
          Multiset.replicate (l j).1 j.1 + Multiset.replicate (q.parts.count j.1 - (l j).1) j.1 =
            Multiset.replicate (q.parts.count j.1) j.1 := fun j ↦ by
        rw [← Multiset.replicate_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (l j).2)]
      simp_rw [hrep]; exact sum_replicate_count_parts q
    refine Sigma.ext (Nat.Partition.ext hadd)
      (partitionChoice_heq (Nat.Partition.ext hadd) fun j ↦ ?_)
    dsimp only; rw [count_sum_replicate]; simp [j.2]

private lemma partitionAddEquiv_parts_add {T : ℕ}
    (x : Σ K : range (T + 1), Nat.Partition K.1 × Nat.Partition (T - K.1)) :
    (partitionAddEquiv T x).1.parts = x.2.1.parts + x.2.2.parts := rfl

private lemma partitionAddEquiv_count_fst {T : ℕ}
    (x : Σ K : range (T + 1), Nat.Partition K.1 × Nat.Partition (T - K.1)) (j : Icc 1 T) :
    ((partitionAddEquiv T x).2 j).1 = x.2.1.parts.count j.1 := rfl

private lemma partitionAddEquiv_count_snd {T : ℕ}
    (x : Σ K : range (T + 1), Nat.Partition K.1 × Nat.Partition (T - K.1)) (j : Icc 1 T) :
    (partitionAddEquiv T x).1.parts.count j.1 - ((partitionAddEquiv T x).2 j).1 =
      x.2.2.parts.count j.1 := by
  rw [partitionAddEquiv_count_fst, partitionAddEquiv_parts_add,
    Multiset.count_add, Nat.add_sub_cancel_left]

private lemma prod_Icc_partition_eq_of_le {K T : ℕ} (hKT : K ≤ T) (r : Nat.Partition K)
    {f : ℕ → ℕ → ℂ} (hf0 : ∀ j, f j 0 = 1) :
    (∏ j ∈ Icc 1 K, f j (r.parts.count j)) = ∏ j ∈ Icc 1 T, f j (r.parts.count j) := by
  refine Finset.prod_subset (Icc_subset_Icc_right hKT) fun j _ hjK ↦ ?_
  have hnot : j ∉ r.parts := fun h ↦ hjK (mem_Icc.mpr ⟨r.parts_pos h, r.le_of_mem_parts h⟩)
  rw [Multiset.count_eq_zero.mpr hnot, hf0]

private lemma sum_partitionWeight_mul_aux (κ μ : ℕ → ℂ) (T : ℕ) :
    ∑ K ∈ range (T + 1), partitionWeight κ K * partitionWeight μ (T - K) =
      ∑ q : Nat.Partition T, ∏ j : Icc 1 T,
        ∑ x : Fin (q.parts.count j.1 + 1),
          (κ j.1 ^ x.1 / (x.1.factorial : ℂ)) *
            (μ j.1 ^ (q.parts.count j.1 - x.1) / ((q.parts.count j.1 - x.1).factorial : ℂ)) := by
  have h0 : ∀ g : ℕ → ℂ, ∀ j, g j ^ 0 / ((0 : ℕ).factorial : ℂ) = 1 := fun _ _ ↦ by simp
  have h_lhs :
      ∑ K ∈ range (T + 1), partitionWeight κ K * partitionWeight μ (T - K) =
        ∑ x : Σ K : range (T + 1), Nat.Partition K.1 × Nat.Partition (T - K.1),
          ∏ j : Icc 1 T,
            (κ j.1 ^ (x.2.1.parts.count j.1) / ((x.2.1.parts.count j.1).factorial : ℂ)) *
              (μ j.1 ^ (x.2.2.parts.count j.1) / ((x.2.2.parts.count j.1).factorial : ℂ)) := by
    symm; rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (range (T + 1))]
    refine Fintype.sum_congr _ _ fun ⟨K, hK⟩ ↦ ?_
    have hKT : K ≤ T := Nat.lt_succ_iff.mp (mem_range.mp hK)
    rw [Fintype.sum_prod_type, partitionWeight_def, partitionWeight_def, Finset.sum_mul_sum]
    refine Fintype.sum_congr _ _ fun r₁ ↦ Fintype.sum_congr _ _ fun r₂ ↦ ?_
    dsimp only
    rw [prod_Icc_partition_eq_of_le hKT r₁ (f := fun j c ↦ κ j ^ c / (c.factorial : ℂ)) (h0 κ),
      prod_Icc_partition_eq_of_le (Nat.sub_le T K) r₂
        (f := fun j c ↦ μ j ^ c / (c.factorial : ℂ)) (h0 μ),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_coe_sort (Icc 1 T) (fun j ↦
      (κ j ^ (r₁.parts.count j) / ((r₁.parts.count j).factorial : ℂ)) *
        (μ j ^ (r₂.parts.count j) / ((r₂.parts.count j).factorial : ℂ)))
  rw [h_lhs, Fintype.sum_equiv (partitionAddEquiv T) _
    (fun y ↦ ∏ j : Icc 1 T,
      (κ j.1 ^ (y.2 j).1 / ((y.2 j).1.factorial : ℂ)) *
        (μ j.1 ^ (y.1.parts.count j.1 - (y.2 j).1) /
          ((y.1.parts.count j.1 - (y.2 j).1).factorial : ℂ)))]
  · rw [Fintype.sum_sigma]
    refine Fintype.sum_congr _ _ fun q ↦ ?_; dsimp only
    exact (Fintype.prod_sum fun (j : Icc 1 T) (x : Fin (q.parts.count j.1 + 1)) ↦
      (κ j.1 ^ x.1 / (x.1.factorial : ℂ)) *
        (μ j.1 ^ (q.parts.count j.1 - x.1) / ((q.parts.count j.1 - x.1).factorial : ℂ))).symm
  · intro x
    refine Fintype.prod_congr _ _ fun j ↦ ?_
    rw [partitionAddEquiv_count_snd, partitionAddEquiv_count_fst]

/-- Partition convolution identity (Eqs. `\label{prod-sum}`, `\label{temp}`
generalized to `κ, μ`). -/
theorem sum_partitionWeight_mul (κ μ : ℕ → ℂ) (T : ℕ) :
    ∑ K ∈ range (T + 1), partitionWeight κ K * partitionWeight μ (T - K) =
      partitionWeight (fun j ↦ κ j + μ j) T := by
  rw [sum_partitionWeight_mul_aux, partitionWeight_def]
  refine Fintype.sum_congr _ _ fun q ↦ ?_
  rw [← Finset.prod_coe_sort (Icc 1 T)]
  refine Fintype.prod_congr _ _ fun j ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun x ↦
    (κ j.1 ^ x / (x.factorial : ℂ)) *
      (μ j.1 ^ (q.parts.count j.1 - x) / ((q.parts.count j.1 - x).factorial : ℂ)))]
  set n := q.parts.count j.1
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    ∑ x ∈ range (n + 1),
        (κ j.1 ^ x / (x.factorial : ℂ)) * (μ j.1 ^ (n - x) / ((n - x).factorial : ℂ))
        = ∑ x ∈ range (n + 1),
            (κ j.1 ^ x * μ j.1 ^ (n - x) * (n.choose x : ℂ)) / (n.factorial : ℂ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxn : x ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hx)
          have hx_ne : (x.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)
          have hnx_ne : ((n - x).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - x))
          have hchoose : (n.choose x : ℂ) * (x.factorial : ℂ) * ((n - x).factorial : ℂ) =
              (n.factorial : ℂ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hxn
          field_simp [hx_ne, hnx_ne, hfac]; rw [← hchoose]; ring
    _ = (∑ x ∈ range (n + 1), κ j.1 ^ x * μ j.1 ^ (n - x) * (n.choose x : ℂ)) /
          (n.factorial : ℂ) := by
          simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    _ = (κ j.1 + μ j.1) ^ n / (n.factorial : ℂ) := by rw [← add_pow (κ j.1) (μ j.1) n]

/-- Partition convolution with `-κ` collapses to the Kronecker delta at `T = 0`. -/
theorem sum_partitionWeight_mul_neg (κ : ℕ → ℂ) (T : ℕ) :
    ∑ K ∈ range (T + 1), partitionWeight κ K * partitionWeight (-κ) (T - K) =
      if T = 0 then 1 else 0 := by
  rw [sum_partitionWeight_mul]
  have h0 : (fun j ↦ κ j + (-κ) j) = 0 := funext fun j ↦ add_neg_cancel (κ j)
  rw [h0, partitionWeight_zero_fun]

/-! ### Upper-triangular partition matrix `M` -/

private lemma sum_fin_eq_sum_filter_between {p : ℕ} (k l : Fin p) (f : Fin p → ℂ)
    (hlt : ∀ m, m < k → f m = 0) (hgt : ∀ m, l < m → f m = 0) :
    (∑ m : Fin p, f m) = ∑ m ∈ univ.filter (fun m : Fin p ↦ k ≤ m ∧ m ≤ l), f m := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun m : Fin p ↦ k ≤ m ∧ m ≤ l)]
  have hzero : ∑ m ∈ univ.filter (fun m : Fin p ↦ ¬(k ≤ m ∧ m ≤ l)), f m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hnot : ¬(k ≤ m ∧ m ≤ l) := (mem_filter.mp hm).2
    rcases lt_or_ge m k with hmk | hkm
    · exact hlt m hmk
    · exact hgt m (lt_of_not_ge fun hml ↦ hnot ⟨hkm, hml⟩)
  rw [hzero, add_zero]

private lemma sum_filter_Icc_fin {p : ℕ} {k l : Fin p} (hkl : k ≤ l)
    (f : Fin p → ℂ) (g : ℕ → ℂ)
    (hfg : ∀ m : Fin p, k ≤ m → m ≤ l → f m = g ((m : ℕ) - (k : ℕ))) :
    (∑ m ∈ univ.filter (fun m : Fin p ↦ k ≤ m ∧ m ≤ l), f m) =
      ∑ K ∈ range ((l : ℕ) - (k : ℕ) + 1), g K := by
  refine Finset.sum_bij (fun m _ ↦ (m : ℕ) - (k : ℕ))
    (fun m hm ↦ mem_range.mpr (by have : (m : ℕ) ≤ (l : ℕ) := (mem_filter.mp hm).2.2; omega))
    (fun m₁ hm₁ m₂ hm₂ heq ↦ Fin.ext (by
      have h1 : (k : ℕ) ≤ (m₁ : ℕ) := (mem_filter.mp hm₁).2.1
      have h2 : (k : ℕ) ≤ (m₂ : ℕ) := (mem_filter.mp hm₂).2.1
      omega))
    (fun K hK ↦ by
      have hK_le : K ≤ (l : ℕ) - (k : ℕ) := Nat.lt_succ_iff.mp (mem_range.mp hK)
      have hkl' : (k : ℕ) ≤ (l : ℕ) := hkl
      refine ⟨⟨(k : ℕ) + K, lt_of_le_of_lt (by omega) l.isLt⟩,
        mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr (by dsimp; omega),
          Fin.le_def.mpr (by dsimp; omega)⟩, by simp⟩)
    (fun m hm ↦ hfg m (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2)

/-- Upper-triangular unipotent Toeplitz matrix `M` (Eq. `\label{M}`), with `(k, l)` entry
`partitionWeight κ (l - k)` for `k ≤ l` and `0` for `l < k`. -/
noncomputable def upperTriangularM (p : ℕ) (κ : ℕ → ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun k l ↦
    if (k : ℕ) ≤ (l : ℕ) then partitionWeight κ ((l : ℕ) - (k : ℕ)) else 0

/-- Entrywise unfolding formula for `upperTriangularM`. -/
theorem upperTriangularM_apply (p : ℕ) (κ : ℕ → ℂ) (k l : Fin p) :
    upperTriangularM p κ k l =
      if (k : ℕ) ≤ (l : ℕ) then partitionWeight κ ((l : ℕ) - (k : ℕ)) else 0 := by
  unfold upperTriangularM; rfl

@[simp]
theorem upperTriangularM_apply_of_lt (p : ℕ) (κ : ℕ → ℂ) {k l : Fin p} (h : l < k) :
    upperTriangularM p κ k l = 0 := by
  rw [upperTriangularM_apply]; simp [not_le.mpr (Fin.lt_def.mp h)]

@[simp]
theorem upperTriangularM_apply_diag (p : ℕ) (κ : ℕ → ℂ) {k l : Fin p} (h : k = l) :
    upperTriangularM p κ k l = 1 := by
  subst h; simp [upperTriangularM_apply]

@[simp]
theorem upperTriangularM_apply_of_gt (p : ℕ) (κ : ℕ → ℂ) {k l : Fin p} (h : k < l) :
    upperTriangularM p κ k l = partitionWeight κ ((l : ℕ) - (k : ℕ)) := by
  rw [upperTriangularM_apply]; simp [Fin.le_def.mp h.le]

@[simp]
theorem upperTriangularM_zero (p : ℕ) : upperTriangularM p 0 = 1 := by
  ext k l; rw [upperTriangularM_apply, Matrix.one_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · simp [Fin.le_def.mp hkl.le, ne_of_lt hkl, show (l : ℕ) - (k : ℕ) ≠ 0 by omega]
  · simp
  · simp [not_le.mpr (Fin.lt_def.mp hlk), ne_of_gt hlk]

/-- Multiplication law for `upperTriangularM` (used in Theorem 9, `\label{thm_monodromy}`). -/
theorem upperTriangularM_mul (p : ℕ) (κ μ : ℕ → ℂ) :
    upperTriangularM p κ * upperTriangularM p μ = upperTriangularM p (fun j ↦ κ j + μ j) := by
  ext k l; rw [Matrix.mul_apply, upperTriangularM_apply]
  rcases lt_or_ge l k with hlk | hkl
  · simp only [not_le.mpr (Fin.lt_def.mp hlk), ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases lt_or_ge m k with hmk | hkm
    · rw [upperTriangularM_apply_of_lt p κ hmk, zero_mul]
    · rw [upperTriangularM_apply_of_lt p μ (lt_of_lt_of_le hlk hkm), mul_zero]
  · simp only [Fin.le_def.mp hkl, ↓reduceIte]
    rw [sum_fin_eq_sum_filter_between k l _
      (fun m hmk ↦ by rw [upperTriangularM_apply_of_lt p κ hmk, zero_mul])
      (fun m hlm ↦ by rw [upperTriangularM_apply_of_lt p μ hlm, mul_zero])]
    rw [sum_filter_Icc_fin hkl _
      (fun K ↦ partitionWeight κ K * partitionWeight μ (((l : ℕ) - (k : ℕ)) - K))
      (fun m hkm hml ↦ by
        have hk' : (k : ℕ) ≤ (m : ℕ) := hkm; have hm' : (m : ℕ) ≤ (l : ℕ) := hml
        simp only [upperTriangularM_apply, hk', hm', ↓reduceIte,
          show (l : ℕ) - (k : ℕ) - ((m : ℕ) - (k : ℕ)) = (l : ℕ) - (m : ℕ) by omega])]
    exact sum_partitionWeight_mul κ μ ((l : ℕ) - (k : ℕ))

/-- Right inverse of `upperTriangularM` (Lemma 7(4), Eq. `\label{M-1}`). -/
theorem upperTriangularM_mul_neg (p : ℕ) (κ : ℕ → ℂ) :
    upperTriangularM p κ * upperTriangularM p (-κ) = 1 := by
  rw [upperTriangularM_mul]
  have h0 : (fun j ↦ κ j + (-κ) j) = 0 := funext fun j ↦ add_neg_cancel (κ j)
  rw [h0, upperTriangularM_zero]

/-- Left inverse of `upperTriangularM` (Lemma 7(4), Eq. `\label{M-1}`). -/
theorem upperTriangularM_neg_mul (p : ℕ) (κ : ℕ → ℂ) :
    upperTriangularM p (-κ) * upperTriangularM p κ = 1 := by
  rw [upperTriangularM_mul]
  have h0 : (fun j ↦ (-κ) j + κ j) = 0 := funext fun j ↦ neg_add_cancel (κ j)
  rw [h0, upperTriangularM_zero]

/-- `upperTriangularM p κ` is a unit in `Matrix (Fin p) (Fin p) ℂ`. -/
theorem isUnit_upperTriangularM (p : ℕ) (κ : ℕ → ℂ) : IsUnit (upperTriangularM p κ) :=
  ⟨⟨upperTriangularM p κ, upperTriangularM p (-κ),
    upperTriangularM_mul_neg p κ, upperTriangularM_neg_mul p κ⟩, rfl⟩

/-- Explicit matrix inverse of `upperTriangularM p κ` (Lemma 7(4), Eq. `\label{M-1}`). -/
theorem upperTriangularM_inv (p : ℕ) (κ : ℕ → ℂ) :
    (upperTriangularM p κ)⁻¹ = upperTriangularM p (-κ) :=
  Matrix.inv_eq_right_inv (upperTriangularM_mul_neg p κ)

/-- Explicit `5 × 5` matrix formula for `upperTriangularM 5 κ` (Example 5, `\label{bj5x5}`). -/
theorem upperTriangularM_five_eq (κ : ℕ → ℂ) :
    upperTriangularM 5 κ = Matrix.of fun k l : Fin 5 ↦
      if (l : ℕ) < (k : ℕ) then 0
      else match (l : ℕ) - (k : ℕ) with
      | 0 => 1
      | 1 => κ 1
      | 2 => κ 2 + 1 / 2 * κ 1 ^ 2
      | 3 => κ 3 + κ 1 * κ 2 + 1 / 6 * κ 1 ^ 3
      | _ => κ 4 + κ 1 * κ 3 + 1 / 2 * κ 2 ^ 2 + 1 / 2 * κ 1 ^ 2 * κ 2 + 1 / 24 * κ 1 ^ 4 := by
  ext k l; rw [upperTriangularM_apply, Matrix.of_apply]
  rcases lt_or_ge (l : ℕ) (k : ℕ) with hlk | hkl
  · simp [hlk, not_le.mpr hlk]
  · simp only [not_lt.mpr hkl, ↓reduceIte, hkl]
    have hcases : (l : ℕ) - (k : ℕ) = 0 ∨ (l : ℕ) - (k : ℕ) = 1 ∨
        (l : ℕ) - (k : ℕ) = 2 ∨ (l : ℕ) - (k : ℕ) = 3 ∨ (l : ℕ) - (k : ℕ) = 4 := by omega
    rcases hcases with h | h | h | h | h <;> rw [h]
    · simp
    · exact partitionWeight_one κ
    · exact partitionWeight_two κ
    · exact partitionWeight_three κ
    · exact partitionWeight_four κ

/-! ### Diagonal matrix `D` and exponents `β_k^{(i)}` -/

/-- Exponent `β_k^{(i)} = θ_i - k * n / m` (0-indexed `k : Fin p` matches `k + 1` in the
source paper). -/
noncomputable def exponent {N p : ℕ} (θ : Fin N → ℂ) (n : ℤ) (m : ℕ) (k : Fin p)
    (i : Fin N) : ℂ := θ i - ((k : ℕ) : ℂ) * n / m

/-- Unfolding lemma for `exponent`. -/
theorem exponent_def {N p : ℕ} (θ : Fin N → ℂ) (n : ℤ) (m : ℕ) (k : Fin p) (i : Fin N) :
    exponent θ n m k i = θ i - ((k : ℕ) : ℂ) * n / m := by unfold exponent; rfl

/-- Difference of exponents `β_k^{(i)} - β_l^{(i)} = (l - k) * n / m`. -/
theorem exponent_sub_succ {N p : ℕ} (θ : Fin N → ℂ) (n : ℤ) (m : ℕ) (k l : Fin p)
    (i : Fin N) :
    exponent θ n m k i - exponent θ n m l i = (((l : ℕ) : ℂ) - ((k : ℕ) : ℂ)) * n / m := by
  simp only [exponent_def]; ring

/-- Diagonal matrix `D` (Eq. `\label{D}`) with `(k, k)` entry `∏ i, exp (β_k^{(i)} * L i z)`. -/
noncomputable def diagonalD {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun k ↦ ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z)

/-- Unfolding lemma for `diagonalD`. -/
theorem diagonalD_def {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) : diagonalD L θ n m p z =
      Matrix.diagonal fun k ↦ ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z) := by
  unfold diagonalD; rfl

/-- Entrywise unfolding formula for `diagonalD`. -/
theorem diagonalD_apply {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) (k l : Fin p) :
    diagonalD L θ n m p z k l =
      if k = l then ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z) else 0 := by
  rw [diagonalD_def, Matrix.diagonal_apply]

@[simp]
theorem diagonalD_apply_eq {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) (k : Fin p) :
    diagonalD L θ n m p z k k = ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z) := by
  rw [diagonalD_def, Matrix.diagonal_apply_eq]

@[simp]
theorem diagonalD_apply_ne {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) {k l : Fin p} (h : k ≠ l) : diagonalD L θ n m p z k l = 0 := by
  rw [diagonalD_def, Matrix.diagonal_apply_ne _ h]

/-- Explicit inverse diagonal matrix `D⁻¹` (Lemma 7(3)). -/
noncomputable def diagonalDInv {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun k ↦ ∏ i : Fin N, Complex.exp (-exponent θ n m k i * L i z)

/-- Unfolding lemma for `diagonalDInv`. -/
theorem diagonalDInv_def {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) : diagonalDInv L θ n m p z =
      Matrix.diagonal fun k ↦ ∏ i : Fin N, Complex.exp (-exponent θ n m k i * L i z) := by
  unfold diagonalDInv; rfl

/-- Entrywise unfolding formula for `diagonalDInv`. -/
theorem diagonalDInv_apply {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) (k l : Fin p) :
    diagonalDInv L θ n m p z k l =
      if k = l then ∏ i : Fin N, Complex.exp (-exponent θ n m k i * L i z) else 0 := by
  rw [diagonalDInv_def, Matrix.diagonal_apply]

@[simp]
theorem diagonalDInv_apply_eq {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) (k : Fin p) :
    diagonalDInv L θ n m p z k k = ∏ i : Fin N, Complex.exp (-exponent θ n m k i * L i z) := by
  rw [diagonalDInv_def, Matrix.diagonal_apply_eq]

@[simp]
theorem diagonalDInv_apply_ne {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) {k l : Fin p} (h : k ≠ l) : diagonalDInv L θ n m p z k l = 0 := by
  rw [diagonalDInv_def, Matrix.diagonal_apply_ne _ h]

private lemma prod_exp_mul_neg_exp {N p : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m : ℕ) (z : ℂ) (k : Fin p) :
    (∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z)) *
      (∏ i : Fin N, Complex.exp (-exponent θ n m k i * L i z)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]

/-- Right inverse identity `D * D⁻¹ = 1` (Lemma 7(3)). -/
theorem diagonalD_mul_inv {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) : diagonalD L θ n m p z * diagonalDInv L θ n m p z = 1 := by
  rw [diagonalD_def, diagonalDInv_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext k; exact prod_exp_mul_neg_exp L θ n m z k

/-- Left inverse identity `D⁻¹ * D = 1` (Lemma 7(3)). -/
theorem diagonalD_inv_mul {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) : diagonalDInv L θ n m p z * diagonalD L θ n m p z = 1 := by
  rw [diagonalD_def, diagonalDInv_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext k; rw [mul_comm]; exact prod_exp_mul_neg_exp L θ n m z k

/-- `diagonalD` is a unit in `Matrix (Fin p) (Fin p) ℂ` (Lemma 7(3)). -/
theorem isUnit_diagonalD {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) : IsUnit (diagonalD L θ n m p z) :=
  ⟨⟨diagonalD L θ n m p z, diagonalDInv L θ n m p z,
    diagonalD_mul_inv L θ n m p z, diagonalD_inv_mul L θ n m p z⟩, rfl⟩

/-- Matrix inverse of `diagonalD` equals `diagonalDInv` (Lemma 7(3)). -/
theorem diagonalD_inv_eq {N : ℕ} (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ)
    (m p : ℕ) (z : ℂ) : (diagonalD L θ n m p z)⁻¹ = diagonalDInv L θ n m p z :=
  Matrix.inv_eq_right_inv (diagonalD_mul_inv L θ n m p z)

/-- Derivative matrix `D_z` (Lemma 7(1)). -/
noncomputable def diagonalDDeriv {N : ℕ} (a : Fin N → ℂ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ)
    (n : ℤ) (m p : ℕ) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun k ↦
    (∑ i : Fin N, exponent θ n m k i / (z - a i)) *
      ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z)

/-- Unfolding lemma for `diagonalDDeriv`. -/
theorem diagonalDDeriv_def {N : ℕ} (a : Fin N → ℂ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ)
    (n : ℤ) (m p : ℕ) (z : ℂ) :
    diagonalDDeriv a L θ n m p z = Matrix.diagonal fun k ↦
      (∑ i : Fin N, exponent θ n m k i / (z - a i)) *
        ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z) := by
  unfold diagonalDDeriv; rfl

/-- Entrywise unfolding formula for `diagonalDDeriv`. -/
theorem diagonalDDeriv_apply {N : ℕ} (a : Fin N → ℂ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ)
    (n : ℤ) (m p : ℕ) (z : ℂ) (k l : Fin p) :
    diagonalDDeriv a L θ n m p z k l =
      if k = l then (∑ i : Fin N, exponent θ n m k i / (z - a i)) *
          ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z) else 0 := by
  rw [diagonalDDeriv_def, Matrix.diagonal_apply]

@[simp]
theorem diagonalDDeriv_apply_eq {N : ℕ} (a : Fin N → ℂ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ)
    (n : ℤ) (m p : ℕ) (z : ℂ) (k : Fin p) :
    diagonalDDeriv a L θ n m p z k k = (∑ i : Fin N, exponent θ n m k i / (z - a i)) *
        ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z) := by
  rw [diagonalDDeriv_def, Matrix.diagonal_apply_eq]

@[simp]
theorem diagonalDDeriv_apply_ne {N : ℕ} (a : Fin N → ℂ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ)
    (n : ℤ) (m p : ℕ) (z : ℂ) {k l : Fin p} (h : k ≠ l) : diagonalDDeriv a L θ n m p z k l = 0 := by
  rw [diagonalDDeriv_def, Matrix.diagonal_apply_ne _ h]

/-- Logarithmic derivative `D_z * D⁻¹` (used in Theorem 4). -/
theorem diagonalDDeriv_mul_inv {N : ℕ} (a : Fin N → ℂ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ)
    (n : ℤ) (m p : ℕ) (z : ℂ) :
    diagonalDDeriv a L θ n m p z * diagonalDInv L θ n m p z =
      Matrix.diagonal fun k ↦ ∑ i : Fin N, exponent θ n m k i / (z - a i) := by
  rw [diagonalDDeriv_def, diagonalDInv_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext k; rw [mul_assoc, prod_exp_mul_neg_exp L θ n m z k, mul_one]

/-- Entrywise derivative of `diagonalD` when each `L i` is a local branch of `log (z - a i)`
(Lemma 7(1)). -/
theorem hasDerivAt_diagonalD_apply {N : ℕ} (a : Fin N → ℂ) (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ)
    (n : ℤ) (m p : ℕ) (z : ℂ) (hL : ∀ i : Fin N, HasDerivAt (L i) (z - a i)⁻¹ z)
    (k l : Fin p) :
    HasDerivAt (fun w ↦ diagonalD L θ n m p w k l)
      (if k = l then (∑ i : Fin N, exponent θ n m k i / (z - a i)) *
          ∏ i : Fin N, Complex.exp (exponent θ n m k i * L i z) else 0) z := by
  simp_rw [diagonalD_apply]
  split_ifs with hkl
  · have hcomp : ∀ i ∈ (univ : Finset (Fin N)),
        HasDerivAt (fun w ↦ Complex.exp (exponent θ n m k i * L i w))
          (Complex.exp (exponent θ n m k i * L i z) * (exponent θ n m k i / (z - a i))) z := by
      intro i _
      convert ((hL i).const_mul (exponent θ n m k i)).cexp using 1
      rw [div_eq_mul_inv]
    convert HasDerivAt.fun_finsetProd hcomp using 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_eq_mul]
    have hperm := Finset.prod_erase_mul univ
      (fun j : Fin N ↦ Complex.exp (exponent θ n m k j * L j z)) (mem_univ i)
    rw [← mul_assoc, hperm, mul_comm]
  · exact hasDerivAt_const z 0

/-! ### Derivative of `partitionWeight` and `M_z` (Lemma 7(2)) -/

/-- Uncancelled formal derivative of `partitionWeight κ d` with respect to `κ'` (Lemma 7(2)). -/
noncomputable def partitionWeightDeriv (κ κ' : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ q : Nat.Partition d, ∑ r ∈ Icc 1 d,
    if 0 < q.parts.count r then
      κ' r * (κ r ^ (q.parts.count r - 1) / ((q.parts.count r - 1).factorial : ℂ)) *
        ∏ j ∈ (Icc 1 d).erase r, (κ j ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ))
    else 0

/-- Unfolding lemma for `partitionWeightDeriv`. -/
theorem partitionWeightDeriv_def (κ κ' : ℕ → ℂ) (d : ℕ) :
    partitionWeightDeriv κ κ' d =
      ∑ q : Nat.Partition d, ∑ r ∈ Icc 1 d,
        if 0 < q.parts.count r then
          κ' r * (κ r ^ (q.parts.count r - 1) / ((q.parts.count r - 1).factorial : ℂ)) *
            ∏ j ∈ (Icc 1 d).erase r, (κ j ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ))
        else 0 := by
  unfold partitionWeightDeriv; rfl

@[simp]
theorem partitionWeightDeriv_zero (κ κ' : ℕ → ℂ) : partitionWeightDeriv κ κ' 0 = 0 := by
  simp [partitionWeightDeriv_def]

/-- Partition-weight derivative at `d = 1`. -/
theorem partitionWeightDeriv_one (κ κ' : ℕ → ℂ) : partitionWeightDeriv κ κ' 1 = κ' 1 := by
  simp [partitionWeightDeriv_def]

/-- Derivative matrix `M_z` (Lemma 7(2)). -/
noncomputable def upperTriangularMDeriv (p : ℕ) (κ κ' : ℕ → ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun k l ↦
    if (k : ℕ) < (l : ℕ) then partitionWeightDeriv κ κ' ((l : ℕ) - (k : ℕ)) else 0

/-- Entrywise unfolding formula for `upperTriangularMDeriv`. -/
theorem upperTriangularMDeriv_apply (p : ℕ) (κ κ' : ℕ → ℂ) (k l : Fin p) :
    upperTriangularMDeriv p κ κ' k l =
      if (k : ℕ) < (l : ℕ) then partitionWeightDeriv κ κ' ((l : ℕ) - (k : ℕ)) else 0 := by
  unfold upperTriangularMDeriv; rfl

@[simp]
theorem upperTriangularMDeriv_apply_of_le (p : ℕ) (κ κ' : ℕ → ℂ) {k l : Fin p} (h : l ≤ k) :
    upperTriangularMDeriv p κ κ' k l = 0 := by
  rw [upperTriangularMDeriv_apply]; simp [not_lt.mpr (Fin.le_def.mp h)]

@[simp]
theorem upperTriangularMDeriv_apply_of_lt (p : ℕ) (κ κ' : ℕ → ℂ) {k l : Fin p} (h : k < l) :
    upperTriangularMDeriv p κ κ' k l = partitionWeightDeriv κ κ' ((l : ℕ) - (k : ℕ)) := by
  rw [upperTriangularMDeriv_apply]; simp [Fin.lt_def.mp h]

/-- Derivative of `partitionWeight (fun j ↦ κ j w) d` at `z` (Lemma 7(2)). -/
theorem hasDerivAt_partitionWeight (κ : ℕ → ℂ → ℂ) (κ' : ℕ → ℂ) (d : ℕ) (z : ℂ)
    (hκ : ∀ j ∈ Icc 1 d, HasDerivAt (κ j) (κ' j) z) :
    HasDerivAt (fun w ↦ partitionWeight (fun j ↦ κ j w) d)
      (partitionWeightDeriv (fun j ↦ κ j z) κ' d) z := by
  simp_rw [partitionWeight_def]; rw [partitionWeightDeriv_def]
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  have hterm : ∀ j ∈ Icc 1 d,
      HasDerivAt (fun w ↦ κ j w ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ))
        ((q.parts.count j : ℂ) * κ j z ^ (q.parts.count j - 1) * κ' j /
          ((q.parts.count j).factorial : ℂ)) z := fun j hj ↦
    ((hκ j hj).pow (q.parts.count j)).div_const _
  convert HasDerivAt.fun_finsetProd hterm using 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [smul_eq_mul]
  rcases Nat.eq_zero_or_pos (q.parts.count r) with hr0 | hrpos
  · simp [hr0]
  · simp only [hrpos, ↓reduceIte]
    have hfac : ((q.parts.count r).factorial : ℂ) =
        (q.parts.count r : ℂ) * ((q.parts.count r - 1).factorial : ℂ) := by
      exact_mod_cast (Nat.mul_factorial_pred hrpos.ne').symm
    have hne : (q.parts.count r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
    have hfac1 : ((q.parts.count r - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]; field_simp [hne, hfac1]

/-- Entrywise derivative of `upperTriangularM` (Lemma 7(2)). -/
theorem hasDerivAt_upperTriangularM_apply (p : ℕ) (κ : ℕ → ℂ → ℂ) (κ' : ℕ → ℂ) (z : ℂ)
    (hκ : ∀ j ∈ Icc 1 (p - 1), HasDerivAt (κ j) (κ' j) z) (k l : Fin p) :
    HasDerivAt (fun w ↦ upperTriangularM p (fun j ↦ κ j w) k l)
      (upperTriangularMDeriv p (fun j ↦ κ j z) κ' k l) z := by
  simp_rw [upperTriangularM_apply]; rw [upperTriangularMDeriv_apply]
  by_cases hkl : (k : ℕ) < (l : ℕ)
  · simp only [le_of_lt hkl, ↓reduceIte, hkl]
    refine hasDerivAt_partitionWeight κ κ' ((l : ℕ) - (k : ℕ)) z fun j hj ↦ ?_
    apply hκ j; rw [mem_Icc] at hj ⊢
    have hlp : (l : ℕ) ≤ p - 1 := Nat.le_pred_of_lt l.isLt
    exact ⟨hj.1, hj.2.trans (by omega)⟩
  · have h_const : ∀ w,
        (if (k : ℕ) ≤ (l : ℕ) then partitionWeight (fun j ↦ κ j w) ((l : ℕ) - (k : ℕ)) else 0) =
          if (k : ℕ) = (l : ℕ) then 1 else 0 := fun w ↦ by
      rcases Nat.eq_or_lt_of_le (not_lt.mp hkl) with heq | hlk
      · simp [heq]
      · simp [not_le.mpr hlk, hlk.ne']
    simp_rw [h_const]; simp only [hkl, ↓reduceIte]; exact hasDerivAt_const z _

/-- Logarithmic-derivative expression for `partitionWeightDeriv` when all `κ r ≠ 0`
(Lemma 7(2)). -/
theorem partitionWeightDeriv_eq_div_form (κ κ' : ℕ → ℂ) (d : ℕ)
    (hκ : ∀ r ∈ Icc 1 d, κ r ≠ 0) :
    partitionWeightDeriv κ κ' d =
      ∑ q : Nat.Partition d, ∑ r ∈ Icc 1 d,
        (κ' r / κ r) * (q.parts.count r : ℂ) *
          ∏ j ∈ Icc 1 d, κ j ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ) := by
  rw [partitionWeightDeriv_def]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  rcases Nat.eq_zero_or_pos (q.parts.count r) with hr0 | hrpos
  · simp [hr0]
  · simp only [hrpos, ↓reduceIte]
    rw [← Finset.mul_prod_erase (Icc 1 d)
      (fun j ↦ κ j ^ (q.parts.count j) / ((q.parts.count j).factorial : ℂ)) hr]
    have hpow : κ r ^ (q.parts.count r) = κ r * κ r ^ (q.parts.count r - 1) := by
      have : q.parts.count r = q.parts.count r - 1 + 1 := (Nat.sub_add_cancel hrpos).symm
      conv_lhs => rw [this, pow_succ']
    have hfac : ((q.parts.count r).factorial : ℂ) =
        (q.parts.count r : ℂ) * ((q.parts.count r - 1).factorial : ℂ) := by
      exact_mod_cast (Nat.mul_factorial_pred hrpos.ne').symm
    have hne : (q.parts.count r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
    have hfac1 : ((q.parts.count r - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hκr : κ r ≠ 0 := hκ r hr
    rw [hpow, hfac]; field_simp [hne, hfac1, hκr]

/-! ### Alternating binomial partition sums `C(q, t)` and Theorem 4 identities -/

/-- Alternating binomial partition weight `C(q, t)` from Eq. `\label{Cqt}` in the proof of
Theorem 4 (`\label{cjtpiche}`). -/
noncomputable def partitionContrib (j : ℕ) (q : Nat.Partition j) (t : ℕ) : ℂ :=
  if t ∈ Icc 1 j then
    (∑ x ∈ range (q.parts.count t + 1),
      (x : ℂ) * ((q.parts.count t).choose x : ℂ) * (-1 : ℂ) ^ (q.parts.count t - x)) *
    ∏ i ∈ (Icc 1 j).erase t,
      ∑ x ∈ range (q.parts.count i + 1),
        ((q.parts.count i).choose x : ℂ) * (-1 : ℂ) ^ (q.parts.count i - x)
  else 0

/-- Unfolding lemma for `partitionContrib`. -/
theorem partitionContrib_def (j : ℕ) (q : Nat.Partition j) (t : ℕ) :
    partitionContrib j q t =
      if t ∈ Icc 1 j then
        (∑ x ∈ range (q.parts.count t + 1),
          (x : ℂ) * ((q.parts.count t).choose x : ℂ) * (-1 : ℂ) ^ (q.parts.count t - x)) *
        ∏ i ∈ (Icc 1 j).erase t,
          ∑ x ∈ range (q.parts.count i + 1),
            ((q.parts.count i).choose x : ℂ) * (-1 : ℂ) ^ (q.parts.count i - x)
      else 0 := by
  unfold partitionContrib; rfl

/-- Partition-splitting decomposition of `C(q, t)` over all `(q₁, q₂)` with
`q₁.parts + q₂.parts = q.parts` (Eq. `\label{Cqt}`). -/
theorem partitionContrib_eq_sum_add (j : ℕ) (q : Nat.Partition j) {t : ℕ}
    (ht : t ∈ Icc 1 j) :
    partitionContrib j q t =
      ∑ K ∈ range (j + 1), ∑ q₁ : Nat.Partition K, ∑ q₂ : Nat.Partition (j - K),
        if q₁.parts + q₂.parts = q.parts then
          (q₁.parts.count t : ℂ) *
            ∏ i ∈ Icc 1 j,
              (-1 : ℂ) ^ (q₂.parts.count i) *
                ((q.parts.count i).choose (q₁.parts.count i) : ℂ)
        else 0 := by
  simp only [partitionContrib_def, ht, ↓reduceIte]
  have hrhs :
      (∑ K ∈ range (j + 1), ∑ q₁ : Nat.Partition K, ∑ q₂ : Nat.Partition (j - K),
        if q₁.parts + q₂.parts = q.parts then
          (q₁.parts.count t : ℂ) *
            ∏ i ∈ Icc 1 j,
              (-1 : ℂ) ^ (q₂.parts.count i) *
                ((q.parts.count i).choose (q₁.parts.count i) : ℂ)
        else 0) =
      ∑ x : Σ K : range (j + 1), Nat.Partition K.1 × Nat.Partition (j - K.1),
        if x.2.1.parts + x.2.2.parts = q.parts then
          (x.2.1.parts.count t : ℂ) *
            ∏ i : Icc 1 j,
              (-1 : ℂ) ^ (x.2.2.parts.count i.1) *
                ((q.parts.count i.1).choose (x.2.1.parts.count i.1) : ℂ)
        else 0 := by
    symm; rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (range (j + 1))]
    refine Fintype.sum_congr _ _ fun ⟨K, _⟩ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun q₁ ↦ Fintype.sum_congr _ _ fun q₂ ↦ ?_
    dsimp only; congr 2
    exact Finset.prod_coe_sort (Icc 1 j) (fun i ↦
      (-1 : ℂ) ^ (q₂.parts.count i) * ((q.parts.count i).choose (q₁.parts.count i) : ℂ))
  rw [hrhs, Fintype.sum_equiv (partitionAddEquiv j) _
    (fun y ↦ if y.1 = q then
      ((y.2 ⟨t, ht⟩).1 : ℂ) *
        ∏ i : Icc 1 j,
          (-1 : ℂ) ^ (q.parts.count i.1 - (y.2 i).1) *
            ((q.parts.count i.1).choose (y.2 i).1 : ℂ)
    else 0)]
  · rw [Fintype.sum_sigma]
    rw [Fintype.sum_eq_single q (fun q' hne ↦ by simp [hne])]
    simp only [↓reduceIte]
    let t₀ : Icc 1 j := ⟨t, ht⟩
    have hfactor : ∀ l : Π i : Icc 1 j, Fin (q.parts.count i.1 + 1),
        ((l t₀).1 : ℂ) *
          ∏ i : Icc 1 j,
            (-1 : ℂ) ^ (q.parts.count i.1 - (l i).1) * ((q.parts.count i.1).choose (l i).1 : ℂ) =
        ∏ i : Icc 1 j,
          (if i = t₀ then ((l i).1 : ℂ) else 1) *
            ((q.parts.count i.1).choose (l i).1 : ℂ) *
              (-1 : ℂ) ^ (q.parts.count i.1 - (l i).1) := fun l ↦ by
      have hite : ∏ i : Icc 1 j, (if i = t₀ then ((l i).1 : ℂ) else 1) = ((l t₀).1 : ℂ) := by
        simp
      rw [← hite, ← Finset.prod_mul_distrib]
      refine Fintype.prod_congr _ _ fun i ↦ by ring
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun (i : Icc 1 j) (x : Fin (q.parts.count i.1 + 1)) ↦
      (if i = t₀ then (x.1 : ℂ) else 1) *
        ((q.parts.count i.1).choose x.1 : ℂ) * (-1 : ℂ) ^ (q.parts.count i.1 - x.1))]
    rw [← Finset.mul_prod_erase (univ : Finset (Icc 1 j)) _ (mem_univ t₀)]
    congr 1
    · rw [Fin.sum_univ_eq_sum_range (fun x ↦
        (if t₀ = t₀ then (x : ℂ) else 1) *
          ((q.parts.count t₀.1).choose x : ℂ) * (-1 : ℂ) ^ (q.parts.count t₀.1 - x))]
      simp [t₀]
    · have him : (univ.erase t₀ : Finset (Icc 1 j)).map ⟨Subtype.val, Subtype.val_injective⟩ =
          (Icc 1 j).erase t := by
        ext a
        simp only [mem_map, mem_erase, mem_univ, ne_eq, Function.Embedding.coeFn_mk,
          and_true, Subtype.exists, exists_and_right, exists_eq_right, t₀]
        exact ⟨fun ⟨ha, hne⟩ ↦ ⟨fun h ↦ hne (Subtype.ext h), ha⟩,
          fun ⟨hne, ha⟩ ↦ ⟨ha, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
      rw [← him, Finset.prod_map]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ t₀ := (mem_erase.mp hi).1
      simp only [hne, ↓reduceIte, one_mul, Function.Embedding.coeFn_mk]
      rw [Fin.sum_univ_eq_sum_range (fun x ↦
        ((q.parts.count i.1).choose x : ℂ) * (-1 : ℂ) ^ (q.parts.count i.1 - x))]
  · intro x
    have hq_iff : x.2.1.parts + x.2.2.parts = q.parts ↔ (partitionAddEquiv j x).1 = q := by
      rw [Nat.Partition.ext_iff, partitionAddEquiv_parts_add]
    by_cases hq : x.2.1.parts + x.2.2.parts = q.parts
    · have hq' : (partitionAddEquiv j x).1 = q := hq_iff.mp hq
      simp only [hq, ↓reduceIte, hq']
      rw [partitionAddEquiv_count_fst]; congr 1
      refine Fintype.prod_congr _ _ fun i ↦ ?_
      rw [partitionAddEquiv_count_fst]
      have hsub : x.2.2.parts.count i.1 = q.parts.count i.1 - x.2.1.parts.count i.1 := by
        rw [← hq, Multiset.count_add, Nat.add_sub_cancel_left]
      rw [hsub]
    · simp [hq, hq_iff.not.mp hq]

private lemma alt_sum_choose (n : ℕ) :
    (∑ x ∈ range (n + 1), (n.choose x : ℂ) * (-1 : ℂ) ^ (n - x)) = if n = 0 then 1 else 0 := by
  have h := add_pow (1 : ℂ) (-1 : ℂ) n
  simp only [add_neg_cancel, one_pow, one_mul] at h
  have hrhs : ∑ m ∈ range (n + 1), (-1 : ℂ) ^ (n - m) * (n.choose m : ℂ) =
      ∑ x ∈ range (n + 1), (n.choose x : ℂ) * (-1 : ℂ) ^ (n - x) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [← hrhs, ← h]; cases n <;> simp

private lemma alt_sum_mul_choose (n : ℕ) :
    (∑ x ∈ range (n + 1), (x : ℂ) * (n.choose x : ℂ) * (-1 : ℂ) ^ (n - x)) =
      if n = 1 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ x ∈ range (m + 1),
        ((x + 1 : ℕ) : ℂ) * ((m + 1).choose (x + 1) : ℂ) * (-1 : ℂ) ^ (m + 1 - (x + 1)) =
          ((m + 1 : ℕ) : ℂ) * ((m.choose x : ℂ) * (-1 : ℂ) ^ (m - x)) := fun x _ ↦ by
      have hch : ((m + 1 : ℕ) : ℂ) * (m.choose x : ℂ) =
          ((m + 1).choose (x + 1) : ℂ) * ((x + 1 : ℕ) : ℂ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m x
      rw [Nat.succ_sub_succ]
      calc
        ((x + 1 : ℕ) : ℂ) * ((m + 1).choose (x + 1) : ℂ) * (-1 : ℂ) ^ (m - x)
            = (((m + 1).choose (x + 1) : ℂ) * ((x + 1 : ℕ) : ℂ)) * (-1 : ℂ) ^ (m - x) := by ring
        _ = (((m + 1 : ℕ) : ℂ) * (m.choose x : ℂ)) * (-1 : ℂ) ^ (m - x) := by rw [← hch]
        _ = ((m + 1 : ℕ) : ℂ) * ((m.choose x : ℂ) * (-1 : ℂ) ^ (m - x)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alt_sum_choose]
    cases m <;> simp

/-- Exact evaluation of `partitionContrib j q t` (collapse to the indiscrete partition of `j`
with `t = j`). -/
theorem partitionContrib_eq (j : ℕ) (q : Nat.Partition j) (t : ℕ) :
    partitionContrib j q t = if q = Nat.Partition.indiscrete j ∧ t = j ∧ 0 < j then 1 else 0 := by
  rw [partitionContrib_def]
  by_cases ht : t ∈ Icc 1 j
  · have hj0 : 0 < j := lt_of_lt_of_le (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
    simp only [ht, ↓reduceIte, alt_sum_mul_choose, alt_sum_choose]
    by_cases hres : q = Nat.Partition.indiscrete j ∧ t = j ∧ 0 < j
    · rcases hres with ⟨hq, htj, _⟩; subst hq; rw [htj]
      simp only [Nat.Partition.indiscrete_parts hj0.ne', Multiset.count_singleton, ↓reduceIte,
        hj0, and_true]
      rw [Finset.prod_eq_one (fun i hi ↦ by simp [(mem_erase.mp hi).1]), mul_one]
    · simp only [hres, ↓reduceIte]
      by_cases hcnt : q.parts.count t = 1
      · by_cases hrest : ∀ i ∈ (Icc 1 j).erase t, q.parts.count i = 0
        · exfalso
          have hparts : q.parts = {t} := by
            rw [← sum_replicate_count_parts q]
            have hsum_t : (∑ i : Icc 1 j, Multiset.replicate (q.parts.count i.1) i.1) =
                Multiset.replicate (q.parts.count t) t := by
              refine Fintype.sum_eq_single (⟨t, ht⟩ : Icc 1 j) fun i hi ↦ ?_
              have hne : i.1 ≠ t := fun heq ↦ hi (Subtype.ext heq)
              rw [hrest i.1 (mem_erase.mpr ⟨hne, i.2⟩), Multiset.replicate_zero]
            rw [hsum_t, hcnt, Multiset.replicate_one]
          have hjt : j = t := by simpa [hparts] using q.parts_sum.symm
          apply hres; refine ⟨Nat.Partition.ext ?_, hjt.symm, hj0⟩
          rw [hparts, Nat.Partition.indiscrete_parts hj0.ne', hjt]
        · push Not at hrest; obtain ⟨i, hi_mem, hi_ne⟩ := hrest
          rw [Finset.prod_eq_zero hi_mem (by simp [hi_ne]), mul_zero]
      · simp [hcnt]
  · simp only [ht, ↓reduceIte]; symm; simp only [ite_eq_right_iff]
    rintro ⟨_, htj, hj0⟩
    exact (ht (mem_Icc.mpr ⟨by omega, by omega⟩)).elim

private lemma sum_partitions_comm {α : Type*} (j : ℕ) (s : Finset α)
    (f : (K : ℕ) → Nat.Partition K → Nat.Partition (j - K) → α → ℂ) :
    (∑ K ∈ range (j + 1), ∑ q₁ : Nat.Partition K, ∑ q₂ : Nat.Partition (j - K),
        ∑ a ∈ s, f K q₁ q₂ a) =
      ∑ a ∈ s, ∑ K ∈ range (j + 1), ∑ q₁ : Nat.Partition K,
        ∑ q₂ : Nat.Partition (j - K), f K q₁ q₂ a := by
  calc
    _ = ∑ K ∈ range (j + 1), ∑ q₁ : Nat.Partition K, ∑ a ∈ s,
          ∑ q₂ : Nat.Partition (j - K), f K q₁ q₂ a :=
        Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_congr _ _ fun _ ↦ Finset.sum_comm
    _ = ∑ K ∈ range (j + 1), ∑ a ∈ s, ∑ q₁ : Nat.Partition K,
          ∑ q₂ : Nat.Partition (j - K), f K q₁ q₂ a :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma weighted_partition_mul_neg_eq (j : ℕ) (κ : ℕ → ℂ)
    (g : ℕ → ℕ → ℂ) (h : ℕ → ℕ → ℂ) (hg0 : ∀ t, g t 0 = 0)
    (hrel : ∀ t ∈ Icc 1 j, ∀ n x y : ℕ, x + y = n →
      g t x * ((-κ t) ^ y / (y.factorial : ℂ)) =
        h t n * ((x : ℂ) * (n.choose x : ℂ) * (-1 : ℂ) ^ y)) :
    ∑ K ∈ range (j + 1),
      (∑ q₁ : Nat.Partition K, ∑ t ∈ Icc 1 K, g t (q₁.parts.count t) *
        ∏ i ∈ (Icc 1 K).erase t, (κ i ^ (q₁.parts.count i) / ((q₁.parts.count i).factorial : ℂ))) *
        partitionWeight (-κ) (j - K) = if 0 < j then h j 1 else 0 := by
  let pTerm (κ' : ℕ → ℂ) (q : Multiset ℕ) (i : ℕ) : ℂ :=
    κ' i ^ (q.count i) / ((q.count i).factorial : ℂ)
  have h0 : ∀ κ' : ℕ → ℂ, ∀ i, κ' i ^ 0 / ((0 : ℕ).factorial : ℂ) = 1 := fun _ _ ↦ by simp
  have hsum_ext : ∀ K ≤ j, ∀ q₁ : Nat.Partition K,
      (∑ t ∈ Icc 1 K, g t (q₁.parts.count t) * ∏ i ∈ (Icc 1 K).erase t, pTerm κ q₁.parts i) =
      ∑ t ∈ Icc 1 j, g t (q₁.parts.count t) * ∏ i ∈ (Icc 1 j).erase t, pTerm κ q₁.parts i := by
    intro K hKj q₁
    rw [← Finset.sum_subset (Icc_subset_Icc_right hKj)]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1
      refine Finset.prod_subset (Finset.erase_subset_erase t (Icc_subset_Icc_right hKj))
        fun i hi hiK ↦ ?_
      have hi' : i ∉ Icc 1 K := fun h' ↦ hiK (mem_erase.mpr ⟨(mem_erase.mp hi).1, h'⟩)
      have hnot : i ∉ q₁.parts :=
        fun h' ↦ hi' (mem_Icc.mpr ⟨q₁.parts_pos h', q₁.le_of_mem_parts h'⟩)
      simp [pTerm, Multiset.count_eq_zero.mpr hnot]
    · intro t _ htK
      have hnot : t ∉ q₁.parts :=
        fun h' ↦ htK (mem_Icc.mpr ⟨q₁.parts_pos h', q₁.le_of_mem_parts h'⟩)
      rw [Multiset.count_eq_zero.mpr hnot, hg0 t, zero_mul]
  let A (q : Nat.Partition j) (t : ℕ) : ℂ :=
    h t (q.parts.count t) * ∏ i ∈ (Icc 1 j).erase t, pTerm κ q.parts i
  let B (t K : ℕ) (q₁ : Nat.Partition K) (q₂ : Nat.Partition (j - K)) (q : Nat.Partition j) : ℂ :=
    if q₁.parts + q₂.parts = q.parts then
      A q t * ((q₁.parts.count t : ℂ) *
        ∏ i ∈ Icc 1 j, (-1 : ℂ) ^ (q₂.parts.count i) *
          ((q.parts.count i).choose (q₁.parts.count i) : ℂ))
    else 0
  have hterm :
      ∑ K ∈ range (j + 1),
        (∑ q₁ : Nat.Partition K, ∑ t ∈ Icc 1 K,
          g t (q₁.parts.count t) * ∏ i ∈ (Icc 1 K).erase t, pTerm κ q₁.parts i) *
          partitionWeight (-κ) (j - K) =
      ∑ K ∈ range (j + 1), ∑ q₁ : Nat.Partition K, ∑ q₂ : Nat.Partition (j - K), ∑ t ∈ Icc 1 j,
        (g t (q₁.parts.count t) * pTerm (fun i ↦ -κ i) q₂.parts t) *
          ∏ i ∈ (Icc 1 j).erase t, pTerm κ q₁.parts i * pTerm (fun i ↦ -κ i) q₂.parts i := by
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKj : K ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hK)
    rw [partitionWeight_def, Finset.sum_mul_sum]
    refine Fintype.sum_congr _ _ fun q₁ ↦ Fintype.sum_congr _ _ fun q₂ ↦ ?_
    rw [hsum_ext K hKj q₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [Pi.neg_apply]
    rw [prod_Icc_partition_eq_of_le (Nat.sub_le j K) q₂
      (f := fun i c ↦ (-κ i) ^ c / (c.factorial : ℂ)) (h0 (fun i ↦ -κ i)),
      ← Finset.mul_prod_erase (Icc 1 j) (pTerm (fun i ↦ -κ i) q₂.parts) ht,
      Finset.prod_mul_distrib]
    dsimp only [pTerm]; ring
  rw [hterm, sum_partitions_comm j (Icc 1 j)]
  have houter :
      (∑ t ∈ Icc 1 j, ∑ K ∈ range (j + 1), ∑ q₁ : Nat.Partition K, ∑ q₂ : Nat.Partition (j - K),
        (g t (q₁.parts.count t) * pTerm (fun i ↦ -κ i) q₂.parts t) *
          ∏ i ∈ (Icc 1 j).erase t, pTerm κ q₁.parts i * pTerm (fun i ↦ -κ i) q₂.parts i) =
      ∑ t ∈ Icc 1 j, ∑ q : Nat.Partition j, A q t * partitionContrib j q t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hswap : ∀ K ∈ range (j + 1), ∀ q₁ : Nat.Partition K, ∀ q₂ : Nat.Partition (j - K),
        (g t (q₁.parts.count t) * pTerm (fun i ↦ -κ i) q₂.parts t) *
          ∏ i ∈ (Icc 1 j).erase t, pTerm κ q₁.parts i * pTerm (fun i ↦ -κ i) q₂.parts i =
          ∑ q : Nat.Partition j, B t K q₁ q₂ q := by
      intro K hK q₁ q₂
      have hKj : K ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hK)
      let q0 : Nat.Partition j :=
        ⟨q₁.parts + q₂.parts,
          fun hi ↦ (Multiset.mem_add.mp hi).elim
            (fun h' ↦ q₁.parts_pos h') (fun h' ↦ q₂.parts_pos h'),
          by rw [Multiset.sum_add, q₁.parts_sum, q₂.parts_sum, Nat.add_sub_cancel' hKj]⟩
      have huniq : ∀ q : Nat.Partition j, (q₁.parts + q₂.parts = q.parts ↔ q = q0) :=
        fun q ↦ ⟨fun hq ↦ Nat.Partition.ext hq.symm, fun hq ↦ hq ▸ rfl⟩
      simp only [B, huniq, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      have ht_add : q₁.parts.count t + q₂.parts.count t = q0.parts.count t := by
        simp [q0, Multiset.count_add]
      dsimp only [pTerm]
      rw [hrel t ht (q0.parts.count t) (q₁.parts.count t) (q₂.parts.count t) ht_add]
      rw [← Finset.mul_prod_erase (Icc 1 j)
        (fun i ↦ (-1 : ℂ) ^ (q₂.parts.count i) *
          ((q0.parts.count i).choose (q₁.parts.count i) : ℂ)) ht]
      have hprod_i :
          ∏ i ∈ (Icc 1 j).erase t, pTerm κ q₁.parts i * pTerm (fun i ↦ -κ i) q₂.parts i =
          (∏ i ∈ (Icc 1 j).erase t, pTerm κ q0.parts i) *
            ∏ i ∈ (Icc 1 j).erase t, (-1 : ℂ) ^ (q₂.parts.count i) *
              ((q0.parts.count i).choose (q₁.parts.count i) : ℂ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hxy : q₁.parts.count i + q₂.parts.count i = q0.parts.count i := by
          simp [q0, Multiset.count_add]
        have hx_ne : ((q₁.parts.count i).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hy_ne : ((q₂.parts.count i).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hn_ne : ((q0.parts.count i).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hchoose : ((q0.parts.count i).choose (q₁.parts.count i) : ℂ) *
            ((q₁.parts.count i).factorial : ℂ) * ((q₂.parts.count i).factorial : ℂ) =
            ((q0.parts.count i).factorial : ℂ) := by
          rw [show q₂.parts.count i = q0.parts.count i - q₁.parts.count i by omega]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial
            (by omega : q₁.parts.count i ≤ q0.parts.count i)
        have hκpow : κ i ^ (q0.parts.count i) =
            κ i ^ (q₁.parts.count i) * κ i ^ (q₂.parts.count i) := by rw [← pow_add, hxy]
        dsimp only [pTerm]; rw [neg_eq_neg_one_mul (κ i), mul_pow, hκpow]
        field_simp [hx_ne, hy_ne, hn_ne]; rw [← hchoose]; ring
      dsimp only [pTerm] at hprod_i; rw [hprod_i]; dsimp only [A, pTerm]; ring
    calc
      _ = ∑ K ∈ range (j + 1), ∑ q₁ : Nat.Partition K, ∑ q₂ : Nat.Partition (j - K),
            ∑ q : Nat.Partition j, B t K q₁ q₂ q :=
          Finset.sum_congr rfl fun K hK ↦
            Fintype.sum_congr _ _ fun q₁ ↦ Fintype.sum_congr _ _ fun q₂ ↦ hswap K hK q₁ q₂
      _ = ∑ q : Nat.Partition j, ∑ K ∈ range (j + 1), ∑ q₁ : Nat.Partition K,
            ∑ q₂ : Nat.Partition (j - K), B t K q₁ q₂ q := sum_partitions_comm j univ _
      _ = ∑ q : Nat.Partition j, A q t * partitionContrib j q t := by
          refine Fintype.sum_congr _ _ fun q ↦ ?_
          have hB (K : ℕ) (q₁ : Nat.Partition K) (q₂ : Nat.Partition (j - K)) :
              B t K q₁ q₂ q = A q t * (if q₁.parts + q₂.parts = q.parts then
                (q₁.parts.count t : ℂ) * ∏ i ∈ Icc 1 j, (-1 : ℂ) ^ (q₂.parts.count i) *
                  ((q.parts.count i).choose (q₁.parts.count i) : ℂ) else 0) := by
            dsimp only [B]; split_ifs <;> ring
          simp_rw [hB, ← Finset.mul_sum, ← partitionContrib_eq_sum_add j q ht]
  rw [houter]
  by_cases hj0 : 0 < j
  · simp only [hj0, ↓reduceIte]
    have hj_mem : j ∈ Icc 1 j := mem_Icc.mpr ⟨hj0, le_rfl⟩
    rw [Finset.sum_eq_single j
      (fun t _ htj ↦ Finset.sum_eq_zero fun q _ ↦ by simp [partitionContrib_eq, htj])
      (fun h' ↦ (h' hj_mem).elim)]
    rw [Fintype.sum_eq_single (Nat.Partition.indiscrete j) fun q hq ↦ by
      simp [partitionContrib_eq, hq]]
    simp only [partitionContrib_eq, hj0, and_self, ↓reduceIte, mul_one]
    have hcnt : (Nat.Partition.indiscrete j).parts.count j = 1 := by
      simp [Nat.Partition.indiscrete_parts hj0.ne']
    have hprod : ∏ i ∈ (Icc 1 j).erase j, pTerm κ (Nat.Partition.indiscrete j).parts i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp [pTerm, Nat.Partition.indiscrete_parts hj0.ne', (mem_erase.mp hi).1]
    dsimp only [A]; rw [hcnt, hprod, mul_one]
  · have hj_eq : j = 0 := by omega
    subst hj_eq; simp

/-- Key log-derivative identity 1: `(M_z * M⁻¹) k l = κ' (l - k)` for `k < l` and `0` otherwise
(proof of Theorem 4, `\label{cjtpiche}`). -/
theorem upperTriangularMDeriv_mul_inv (p : ℕ) (κ κ' : ℕ → ℂ) (k l : Fin p) :
    (upperTriangularMDeriv p κ κ' * upperTriangularM p (-κ)) k l =
      if (k : ℕ) < (l : ℕ) then κ' ((l : ℕ) - (k : ℕ)) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hkl : (k : ℕ) < (l : ℕ)
  · simp only [hkl, ↓reduceIte]
    rw [sum_fin_eq_sum_filter_between k l _
      (fun m hmk ↦ by rw [upperTriangularMDeriv_apply_of_le p κ κ' hmk.le, zero_mul])
      (fun m hlm ↦ by rw [upperTriangularM_apply_of_lt p (-κ) hlm, mul_zero])]
    rw [sum_filter_Icc_fin (Fin.lt_def.mpr hkl).le _
      (fun K ↦ partitionWeightDeriv κ κ' K * partitionWeight (-κ) (((l : ℕ) - (k : ℕ)) - K))
      (fun m hkm hml ↦ by
        have hk' : (k : ℕ) ≤ (m : ℕ) := hkm; have hm' : (m : ℕ) ≤ (l : ℕ) := hml
        simp only [upperTriangularMDeriv_apply, upperTriangularM_apply, hm', ↓reduceIte]
        rcases eq_or_lt_of_le hk' with hkm' | hkm'
        · simp [← hkm']
        · simp [hkm', show (l : ℕ) - (k : ℕ) - ((m : ℕ) - (k : ℕ)) = (l : ℕ) - (m : ℕ) by omega])]
    set j := (l : ℕ) - (k : ℕ)
    simp_rw [partitionWeightDeriv_def]
    let g : ℕ → ℕ → ℂ := fun t x ↦
      if 0 < x then κ' t * (κ t ^ (x - 1) / ((x - 1).factorial : ℂ)) else 0
    let h : ℕ → ℕ → ℂ := fun t n ↦
      if 0 < n then κ' t * (κ t ^ (n - 1) / (n.factorial : ℂ)) else 0
    have hmain := weighted_partition_mul_neg_eq j κ g h (fun _ ↦ by simp [g]) fun t _ n x y hxy ↦ by
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp [g]
      · have hn : 0 < n := by omega
        simp only [g, h, hx, hn, ↓reduceIte]
        have hx1_ne : ((x - 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hy_ne : (y.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
        have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hfac_x : (x.factorial : ℂ) = (x : ℂ) * ((x - 1).factorial : ℂ) := by
          exact_mod_cast (Nat.mul_factorial_pred hx.ne').symm
        have hchoose : (n.choose x : ℂ) * (x : ℂ) * ((x - 1).factorial : ℂ) *
            (y.factorial : ℂ) = (n.factorial : ℂ) := by
          rw [mul_assoc (n.choose x : ℂ) (x : ℂ) ((x - 1).factorial : ℂ), ← hfac_x,
            show y = n - x by omega]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ n)
        have hκpow : κ t ^ (n - 1) = κ t ^ (x - 1) * κ t ^ y := by
          rw [← pow_add, show x - 1 + y = n - 1 by omega]
        rw [neg_eq_neg_one_mul (κ t), mul_pow, hκpow]
        field_simp [hx1_ne, hy_ne, hn_ne]; rw [← hchoose]; ring
    have hj_pos : 0 < j := by omega
    simpa [g, h, hj_pos] using hmain
  · simp only [hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases le_or_gt m k with hmk | hkm
    · rw [upperTriangularMDeriv_apply_of_le p κ κ' hmk, zero_mul]
    · rw [upperTriangularM_apply_of_lt p (-κ) (lt_of_le_of_lt (not_lt.mp hkl) hkm), mul_zero]

/-- Key identity 2 (Eq. `\label{rtemp}`): weighted partition convolution with `-κ`. -/
theorem sum_mul_partitionWeight_mul_neg (κ : ℕ → ℂ) (j : ℕ) :
    ∑ r ∈ range (j + 1), (r : ℂ) * partitionWeight κ r * partitionWeight (-κ) (j - r) =
      (j : ℂ) * κ j := by
  have hrewrite :
      ∑ r ∈ range (j + 1), (r : ℂ) * partitionWeight κ r * partitionWeight (-κ) (j - r) =
        ∑ r ∈ range (j + 1),
          (∑ q₁ : Nat.Partition r, ∑ t ∈ Icc 1 r,
            ((t : ℂ) * (q₁.parts.count t : ℂ) *
              (κ t ^ (q₁.parts.count t) / ((q₁.parts.count t).factorial : ℂ))) *
              ∏ i ∈ (Icc 1 r).erase t,
                (κ i ^ (q₁.parts.count i) / ((q₁.parts.count i).factorial : ℂ))) *
            partitionWeight (-κ) (j - r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; rw [partitionWeight_def, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun q₁ ↦ ?_
    have hr : (r : ℂ) = ∑ t ∈ Icc 1 r, (t : ℂ) * (q₁.parts.count t : ℂ) := by
      exact_mod_cast (sum_mul_count_parts_eq q₁).symm
    rw [hr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [← Finset.mul_prod_erase (Icc 1 r)
      (fun i ↦ κ i ^ (q₁.parts.count i) / ((q₁.parts.count i).factorial : ℂ)) ht]
    ring
  rw [hrewrite]
  let g : ℕ → ℕ → ℂ := fun t x ↦ (t : ℂ) * (x : ℂ) * (κ t ^ x / (x.factorial : ℂ))
  let h : ℕ → ℕ → ℂ := fun t n ↦ (t : ℂ) * (κ t ^ n / (n.factorial : ℂ))
  have hmain := weighted_partition_mul_neg_eq j κ g h (fun _ ↦ by simp [g]) fun t _ n x y hxy ↦ by
    have hx_ne : (x.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)
    have hy_ne : (y.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
    have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hchoose : (n.choose x : ℂ) * (x.factorial : ℂ) * (y.factorial : ℂ) =
        (n.factorial : ℂ) := by
      rw [show y = n - x by omega]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ n)
    have hκpow : κ t ^ n = κ t ^ x * κ t ^ y := by rw [← pow_add, hxy]
    dsimp only [g, h]
    rw [neg_eq_neg_one_mul (κ t), mul_pow, hκpow]
    field_simp [hx_ne, hy_ne, hn_ne]; rw [← hchoose]; ring
  rw [hmain]
  by_cases hj : 0 < j
  · simp [h, hj]
  · have hj0 : j = 0 := by omega
    subst hj0; simp

/-- Key log-derivative identity 3: explicit entrywise evaluation of `M * D_z * D⁻¹ * M⁻¹`
(proof of Theorem 4, `\label{cjtpiche}`). -/
theorem upperTriangularM_conj_diagonalDDeriv_mul_inv {N : ℕ} (a : Fin N → ℂ)
    (L : Fin N → ℂ → ℂ) (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (z : ℂ)
    (κ : ℕ → ℂ) (k l : Fin p) :
    (upperTriangularM p κ * diagonalDDeriv a L θ n m p z *
      (diagonalD L θ n m p z)⁻¹ * (upperTriangularM p κ)⁻¹) k l =
      if (l : ℕ) < (k : ℕ) then 0
      else if k = l then ∑ i : Fin N, exponent θ n m k i / (z - a i)
      else -(((l : ℕ) - (k : ℕ) : ℂ) * n / m) * κ ((l : ℕ) - (k : ℕ)) *
        ∑ i : Fin N, (z - a i)⁻¹ := by
  rw [diagonalD_inv_eq, upperTriangularM_inv, Matrix.mul_assoc (upperTriangularM p κ),
    diagonalDDeriv_mul_inv, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  by_cases hlk : (l : ℕ) < (k : ℕ)
  · simp only [hlk, ↓reduceIte]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rcases lt_or_ge h k with hhk | hkh
    · simp [upperTriangularM_apply_of_lt p κ hhk]
    · simp [upperTriangularM_apply_of_lt p (-κ) (lt_of_lt_of_le (Fin.lt_def.mpr hlk) hkh)]
  · simp only [hlk, ↓reduceIte]
    have hkl : k ≤ l := Fin.le_def.mpr (not_lt.mp hlk)
    rw [sum_fin_eq_sum_filter_between k l _
      (fun h hhk ↦ by simp [upperTriangularM_apply_of_lt p κ hhk])
      (fun h hlh ↦ by simp [upperTriangularM_apply_of_lt p (-κ) hlh])]
    have hdiff : ∀ h : Fin p, k ≤ h →
        (∑ i : Fin N, exponent θ n m h i / (z - a i)) =
          (∑ i : Fin N, exponent θ n m k i / (z - a i)) -
            ((((h : ℕ) - (k : ℕ) : ℕ) : ℂ) * n / m) * ∑ i : Fin N, (z - a i)⁻¹ := by
      intro h hkh
      have hexp : ∀ i : Fin N, exponent θ n m h i / (z - a i) =
          exponent θ n m k i / (z - a i) -
            ((((h : ℕ) - (k : ℕ) : ℕ) : ℂ) * n / m) * (z - a i)⁻¹ := fun i ↦ by
        have hsub := exponent_sub_succ θ n m k h i
        rw [← Nat.cast_sub (Fin.le_def.mp hkh)] at hsub
        have h_eq : exponent θ n m h i =
            exponent θ n m k i - (((h : ℕ) - (k : ℕ) : ℕ) : ℂ) * n / m := by
          linear_combination -hsub
        rw [h_eq, sub_div]; simp_rw [div_eq_mul_inv]
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hterm : ∀ h ∈ univ.filter (fun h : Fin p ↦ k ≤ h ∧ h ≤ l),
        upperTriangularM p κ k h *
          (∑ i : Fin N, exponent θ n m h i / (z - a i)) *
          upperTriangularM p (-κ) h l =
        (∑ i : Fin N, exponent θ n m k i / (z - a i)) *
            (upperTriangularM p κ k h * upperTriangularM p (-κ) h l) -
          (n / m * ∑ i : Fin N, (z - a i)⁻¹) *
            ((((h : ℕ) - (k : ℕ) : ℕ) : ℂ) *
              upperTriangularM p κ k h * upperTriangularM p (-κ) h l) := fun h hh ↦ by
      rw [hdiff h (mem_filter.mp hh).2.1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← sum_fin_eq_sum_filter_between k l _
      (fun h hhk ↦ by rw [upperTriangularM_apply_of_lt p κ hhk, zero_mul])
      (fun h hlh ↦ by rw [upperTriangularM_apply_of_lt p (-κ) hlh, mul_zero])]
    have hfirst : ∑ h : Fin p, upperTriangularM p κ k h * upperTriangularM p (-κ) h l =
        if k = l then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (upperTriangularM_mul_neg p κ) k) l
    have hsecond :
        ∑ h ∈ univ.filter (fun h : Fin p ↦ k ≤ h ∧ h ≤ l),
          (((h : ℕ) - (k : ℕ) : ℕ) : ℂ) *
            upperTriangularM p κ k h * upperTriangularM p (-κ) h l =
          (((l : ℕ) - (k : ℕ) : ℕ) : ℂ) * κ ((l : ℕ) - (k : ℕ)) := by
      rw [sum_filter_Icc_fin hkl _
        (fun r ↦ (r : ℂ) * partitionWeight κ r * partitionWeight (-κ) (((l : ℕ) - (k : ℕ)) - r))
        (fun h hkh hhl ↦ by
          have hk' : (k : ℕ) ≤ (h : ℕ) := hkh; have hl' : (h : ℕ) ≤ (l : ℕ) := hhl
          simp only [upperTriangularM_apply, hk', hl', ↓reduceIte,
            show (l : ℕ) - (k : ℕ) - ((h : ℕ) - (k : ℕ)) = (l : ℕ) - (h : ℕ) by omega])]
      exact sum_mul_partitionWeight_mul_neg κ ((l : ℕ) - (k : ℕ))
    rw [hfirst, hsecond]
    by_cases hkeq : k = l
    · subst hkeq; simp
    · simp only [hkeq, ↓reduceIte]; rw [Nat.cast_sub (Fin.le_def.mp hkl)]; ring

end Papers.arxiv_2507_10692

end

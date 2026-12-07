module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shohei Satake, "On cyclotomic
   nearly-doubly-regular tournaments", arXiv:2502.12090v2, https://arxiv.org/abs/2502.12090v2.
   Original paper copyright (c) 2025 Shohei Satake, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12090.Defs
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.NumberTheory.JacobiSum.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quartic Cyclotomy, Almost Difference Sets, and Jacobi Sums for $q \equiv 5 \pmod 8$

This module formalizes the quartic cyclotomic structure of $\mathbb{F}_q$ when $q \equiv 5 \pmod 8$
and proves Theorem 8, Remark 9, Lemma 12, and
Remark 13 from Sections 2 and 3 of Shohei Satake, *On cyclotomic nearly-doubly-regular tournaments*
(`arXiv:2502.12090v2`):

1. **Quartic and quadratic cyclotomic cosets for $q \equiv 5 \pmod 8$**:
   - Explicit power-exponent description, cardinalities, pairwise disjointness, union identities,
     and negation action on $C_i^{(4)}$ and $C_i^{(2)}$.
   - `isSkewPartition_cyclotomicConnSet_two` and `isRegularTournament_cyclotomicTournament_two`:
     for $D = C_0^{(4)} \cup C_1^{(4)}$, $(D, -D)$ is a skew partition of
     $\mathbb{F}_q \setminus \{0\}$ and $CT_q$ ($\ell = 2$) is a regular tournament.
   - `rem_cayleyDigraph_cyclotomicCoset_iso` (Remark 9, `main.tex:217-220`):
     $\mathrm{Cay}(\mathbb{F}_q^+, C_0^{(4)} \cup C_1^{(4)}) \cong
     \mathrm{Cay}(\mathbb{F}_q^+, C_i^{(4)} \cup C_{i+1}^{(4)})$ via $x \mapsto g^i x$.
2. **Constancy of difference multiplicities on $C_0^{(2)}$ and $C_1^{(2)}$**
   (`main.tex:257-263`):
   - `addDiffCount_cyclotomicConnSet_two_eq_one` and `addDiffCount_cyclotomicConnSet_two_eq_gen`:
     $\mathrm{addDiffCount}(D, D, a)$ is constant on $C_0^{(2)}$ (equal to its value at $1$) and
     constant on $C_1^{(2)}$ (equal to its value at $g$), with sum $(q - 3) / 2$.
3. **Quartic Jacobi sums, Lucas's theorem, and Theorem 8 (`thm_DHL`, `main.tex:196-206`)**:
   - Complete proof of the Ding–Helleseth–Lam / Nowak theorem (`thm_DHL`) that
     $C_i^{(4)} \cup C_{i+1}^{(4)}$ is a $(q, (q - 1) / 2, (q - 5) / 4)$-almost difference set of
     $\mathbb{F}_q^+$ if and only if $q = s^2 + 4$ for some odd integer $s$.
   - `lem_techmain` (Lemma 12, `main.tex:249-263`) and `rem_almostDiffBaseSet_eq_iff_one_mem`
     (Remark 13, `main.tex:264-266`): $S_D = C_0^{(2)}$ or $S_D = C_1^{(2)}$, and
     $S_D = C_0^{(2)} \iff 1 \in S_D$.
-/

public section

open Finset Function
open scoped Pointwise

namespace Papers.arxiv_2502_12090

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### 1. Quartic and Quadratic Cyclotomic Cosets for $q \equiv 5 \pmod 8$ -/

section QuarticCosets

omit [Fintype F] [DecidableEq F] in
private lemma modEq_orderOf_of_pow_eq {g : F} (hg : g ≠ 0) {a b : ℕ} (h : g ^ a = g ^ b) :
    a ≡ b [MOD orderOf g] := by
  let u : Fˣ := Units.mk0 g hg
  have hu : u ^ a = u ^ b := Units.ext (by simpa [u] using h)
  have hord : orderOf u = orderOf g := orderOf_units.symm
  exact hord ▸ (pow_eq_pow_iff_modEq (x := u)).mp hu

/-- The index `i` in `cyclotomicCoset g e i` only depends on `i % e`. -/
theorem cyclotomicCoset_mod {g : F} (hg : g ≠ 0) (e i : ℕ) :
    cyclotomicCoset g e (i % e) = cyclotomicCoset g e i := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  ext x
  simp only [mem_cyclotomicCoset_iff, mem_cyclotomicSubgroup_iff]
  have hi : i = e * (i / e) + i % e := (Nat.div_add_mod i e).symm
  have hpow_i : g ^ i = (g ^ (i / e)) ^ e * g ^ (i % e) := by
    conv_lhs => rw [hi, pow_add, mul_comm e (i / e), pow_mul]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨((g ^ (i / e))⁻¹ * y) ^ e, ⟨(g ^ (i / e))⁻¹ * y,
      mul_ne_zero (inv_ne_zero (pow_ne_zero _ hg)) hy, rfl⟩, ?_⟩
    have hinv : ((g ^ (i / e))⁻¹ * y) ^ e = ((g ^ (i / e)) ^ e)⁻¹ * y ^ e := by
      rw [mul_pow, inv_pow]
    have hne : (g ^ (i / e)) ^ e ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hg)
    rw [hpow_i, hinv]
    calc (g ^ (i / e)) ^ e * g ^ (i % e) * (((g ^ (i / e)) ^ e)⁻¹ * y ^ e)
      _ = g ^ (i % e) * ((g ^ (i / e)) ^ e * ((g ^ (i / e)) ^ e)⁻¹) * y ^ e := by ring
      _ = g ^ (i % e) * y ^ e := by rw [mul_inv_cancel₀ hne, mul_one]
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(g ^ (i / e) * y) ^ e, ⟨g ^ (i / e) * y, mul_ne_zero (pow_ne_zero _ hg) hy, rfl⟩, ?_⟩
    rw [hpow_i, mul_pow]; ring

/-- For a primitive element `g : F` and `e ∣ Fintype.card F - 1`, a power `g ^ k` belongs to
`cyclotomicCoset g e i` if and only if `k % e = i % e`. -/
theorem pow_mem_cyclotomicCoset_iff {g : F} (hg : IsPrimitiveElement g) {e : ℕ}
    (hdvd : e ∣ Fintype.card F - 1) (k i : ℕ) :
    g ^ k ∈ cyclotomicCoset g e i ↔ k % e = i % e := by
  rw [← cyclotomicCoset_mod hg.ne_zero e i]
  constructor
  · intro h
    rcases mem_cyclotomicCoset_iff.mp h with ⟨_, hy, hEq⟩
    rcases mem_cyclotomicSubgroup_iff.mp hy with ⟨y, hy0, rfl⟩
    obtain ⟨r, _, rfl⟩ := hg.exists_pow_eq hy0
    have hpow : g ^ (i % e + e * r) = g ^ k := by
      rw [pow_add, mul_comm e r, pow_mul]; exact hEq
    have hmodEq : i % e + e * r ≡ k [MOD Fintype.card F - 1] :=
      hg.orderOf_eq ▸ modEq_orderOf_of_pow_eq hg.ne_zero hpow
    have h1 : (i % e + e * r) % e = k % e := hmodEq.of_dvd hdvd
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod] at h1
    exact h1.symm
  · intro hmodEq
    refine mem_cyclotomicCoset_iff.mpr ⟨(g ^ (k / e)) ^ e,
      mem_cyclotomicSubgroup_iff.mpr ⟨g ^ (k / e), pow_ne_zero _ hg.ne_zero, rfl⟩, ?_⟩
    rw [← pow_mul, mul_comm (k / e) e, ← pow_add, ← hmodEq, add_comm, Nat.div_add_mod]

/-- For `i < e` and `e ∣ Fintype.card F - 1`, `cyclotomicCoset g e i` is the image under `k ↦ g ^ k`
of those exponents `k < Fintype.card F - 1` with `k % e = i`. -/
theorem cyclotomicCoset_eq_image_filter {g : F} (hg : IsPrimitiveElement g) {e i : ℕ}
    (hdvd : e ∣ Fintype.card F - 1) (hi : i < e) :
    cyclotomicCoset g e i =
      ((Finset.range (Fintype.card F - 1)).filter (fun k ↦ k % e = i)).image (fun k ↦ g ^ k) := by
  ext x
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · intro hx
    have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_cyclotomicCoset hg.ne_zero e i (h0 ▸ hx)
    obtain ⟨k, hk, rfl⟩ := hg.exists_pow_eq hx0
    have h := (pow_mem_cyclotomicCoset_iff hg hdvd k i).mp hx
    rw [Nat.mod_eq_of_lt hi] at h
    exact ⟨k, ⟨hk, h⟩, rfl⟩
  · rintro ⟨k, ⟨_, hmod⟩, rfl⟩
    rw [pow_mem_cyclotomicCoset_iff hg hdvd k i, hmod, Nat.mod_eq_of_lt hi]

/-- Special case of `cyclotomicCoset_eq_image_filter` for quartic cosets (`e = 4`) when
`Fintype.card F % 8 = 5`. -/
theorem cyclotomicCoset_four_eq_image_filter {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) {i : ℕ} (hi : i < 4) :
    cyclotomicCoset g 4 i =
      ((Finset.range (Fintype.card F - 1)).filter (fun k ↦ k % 4 = i)).image (fun k ↦ g ^ k) :=
  cyclotomicCoset_eq_image_filter hg (by omega) hi

/-- Two cyclotomic cosets `cyclotomicCoset g e i` and `cyclotomicCoset g e j` with `i % e ≠ j % e`
are disjoint when `e ∣ Fintype.card F - 1`. -/
theorem disjoint_cyclotomicCoset {g : F} (hg : IsPrimitiveElement g) {e i j : ℕ}
    (hdvd : e ∣ Fintype.card F - 1) (hij : i % e ≠ j % e) :
    Disjoint (cyclotomicCoset g e i) (cyclotomicCoset g e j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_cyclotomicCoset hg.ne_zero e i (h0 ▸ hxi)
  obtain ⟨k, _, rfl⟩ := hg.exists_pow_eq hx0
  rw [pow_mem_cyclotomicCoset_iff hg hdvd] at hxi hxj
  exact hij (hxi.symm.trans hxj)

/-- For `i, j < 4` with `i ≠ j`, the quartic cyclotomic cosets `C_i^{(4)}` and `C_j^{(4)}` are
disjoint. -/
theorem disjoint_cyclotomicCoset_four {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) {i j : ℕ} (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
    Disjoint (cyclotomicCoset g 4 i) (cyclotomicCoset g 4 j) := by
  refine disjoint_cyclotomicCoset hg (by omega) ?_
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

/-- The quadratic cyclotomic cosets `C_0^{(2)}` and `C_1^{(2)}` are disjoint. -/
theorem disjoint_cyclotomicCoset_two_of_mod_eight {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    Disjoint (cyclotomicCoset g 2 0) (cyclotomicCoset g 2 1) :=
  disjoint_cyclotomicCoset hg (by omega) (by decide)

/-- The four quartic cyclotomic cosets partition `F \ {0}`. -/
theorem union_cyclotomicCoset_four {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    cyclotomicCoset g 4 0 ∪ cyclotomicCoset g 4 1 ∪
      cyclotomicCoset g 4 2 ∪ cyclotomicCoset g 4 3 = (univ : Finset F).erase 0 := by
  have hdvd : 4 ∣ Fintype.card F - 1 := by omega
  ext x
  simp only [mem_union, mem_erase, mem_univ, and_true]
  constructor
  · rintro (((hx | hx) | hx) | hx) <;>
      exact fun h0 ↦ zero_notMem_cyclotomicCoset hg.ne_zero 4 _ (h0 ▸ hx)
  · intro hx
    obtain ⟨k, _, rfl⟩ := hg.exists_pow_eq hx
    simp only [pow_mem_cyclotomicCoset_iff hg hdvd]
    omega

/-- `C_0^{(4)} ∪ C_2^{(4)} = C_0^{(2)}` (`main.tex:262`). -/
theorem cyclotomicCoset_four_zero_union_two {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    cyclotomicCoset g 4 0 ∪ cyclotomicCoset g 4 2 = cyclotomicCoset g 2 0 := by
  have hdvd4 : 4 ∣ Fintype.card F - 1 := by omega
  have hdvd2 : 2 ∣ Fintype.card F - 1 := by omega
  ext x
  rw [mem_union]
  by_cases hx : x = 0
  · subst hx; simp [zero_notMem_cyclotomicCoset hg.ne_zero]
  · obtain ⟨k, _, rfl⟩ := hg.exists_pow_eq hx
    simp only [pow_mem_cyclotomicCoset_iff hg hdvd4, pow_mem_cyclotomicCoset_iff hg hdvd2]
    omega

/-- `C_1^{(4)} ∪ C_3^{(4)} = C_1^{(2)}`. -/
theorem cyclotomicCoset_four_one_union_three {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    cyclotomicCoset g 4 1 ∪ cyclotomicCoset g 4 3 = cyclotomicCoset g 2 1 := by
  have hdvd4 : 4 ∣ Fintype.card F - 1 := by omega
  have hdvd2 : 2 ∣ Fintype.card F - 1 := by omega
  ext x
  rw [mem_union]
  by_cases hx : x = 0
  · subst hx; simp [zero_notMem_cyclotomicCoset hg.ne_zero]
  · obtain ⟨k, _, rfl⟩ := hg.exists_pow_eq hx
    simp only [pow_mem_cyclotomicCoset_iff hg hdvd4, pow_mem_cyclotomicCoset_iff hg hdvd2]
    omega

/-- The two quadratic cyclotomic cosets `C_0^{(2)}` and `C_1^{(2)}` partition `F \ {0}`. -/
theorem union_cyclotomicCoset_two {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    cyclotomicCoset g 2 0 ∪ cyclotomicCoset g 2 1 = (univ : Finset F).erase 0 := by
  rw [← cyclotomicCoset_four_zero_union_two hmod hg,
    ← cyclotomicCoset_four_one_union_three hmod hg, ← union_cyclotomicCoset_four hmod hg]
  ext x; simp only [mem_union]; tauto

/-- Every quartic cyclotomic coset has cardinality `(Fintype.card F - 1) / 4`. -/
theorem card_cyclotomicCoset_four {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (i : ℕ) :
    #(cyclotomicCoset g 4 i) = (Fintype.card F - 1) / 4 := by
  have h01 : Disjoint (cyclotomicCoset g 4 0) (cyclotomicCoset g 4 1) :=
    disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide)
  have h012 : Disjoint (cyclotomicCoset g 4 0 ∪ cyclotomicCoset g 4 1) (cyclotomicCoset g 4 2) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide),
       disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide)⟩
  have h0123 :
      Disjoint (cyclotomicCoset g 4 0 ∪ cyclotomicCoset g 4 1 ∪ cyclotomicCoset g 4 2)
        (cyclotomicCoset g 4 3) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide),
         disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide)⟩,
       disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide)⟩
  have hunion := congrArg Finset.card (union_cyclotomicCoset_four hmod hg)
  rw [card_union_of_disjoint h0123, card_union_of_disjoint h012, card_union_of_disjoint h01,
    card_erase_of_mem (mem_univ 0), card_univ] at hunion
  simp only [card_cyclotomicCoset hg.ne_zero 4] at hunion ⊢
  omega

/-- Every quadratic cyclotomic coset has cardinality `(Fintype.card F - 1) / 2` (`main.tex:262`). -/
theorem card_cyclotomicCoset_two {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (i : ℕ) :
    #(cyclotomicCoset g 2 i) = (Fintype.card F - 1) / 2 := by
  have hdisj : Disjoint (cyclotomicCoset g 4 0) (cyclotomicCoset g 4 2) :=
    disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide)
  have h0 := congrArg Finset.card (cyclotomicCoset_four_zero_union_two hmod hg)
  rw [card_union_of_disjoint hdisj, card_cyclotomicCoset_four hmod hg 0,
    card_cyclotomicCoset_four hmod hg 2] at h0
  rw [card_cyclotomicCoset hg.ne_zero 2 i, ← card_cyclotomicCoset hg.ne_zero 2 0, ← h0]
  omega

omit [DecidableEq F] in
/-- For a primitive element `g : F` with `Fintype.card F % 8 = 5`,
`g ^ ((Fintype.card F - 1) / 2) = -1`. -/
theorem IsPrimitiveElement.pow_card_sub_one_div_two {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    g ^ ((Fintype.card F - 1) / 2) = -1 := by
  set m := (Fintype.card F - 1) / 2
  have hm_mul : m * 2 = Fintype.card F - 1 := by omega
  have hsq : (g ^ m) ^ 2 = 1 := by rw [← pow_mul, hm_mul, ← hg.orderOf_eq, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hneg1
  · exfalso
    have hdvd : Fintype.card F - 1 ∣ m := hg.orderOf_eq ▸ orderOf_dvd_of_pow_eq_one h1
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  · exact hneg1

/-- For `Fintype.card F % 8 = 5`, `-1 ∈ C_2^{(4)}`. -/
theorem neg_one_mem_cyclotomicCoset_four_two {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    (-1 : F) ∈ cyclotomicCoset g 4 2 := by
  rw [← hg.pow_card_sub_one_div_two hmod, pow_mem_cyclotomicCoset_iff hg (by omega)]
  omega

/-- Negating a quartic cyclotomic coset shifts its index by `2`:
`-C_i^{(4)} = C_{i + 2}^{(4)}`. -/
theorem neg_cyclotomicCoset_four {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (i : ℕ) :
    -(cyclotomicCoset g 4 i) = cyclotomicCoset g 4 (i + 2) := by
  have hdvd : 4 ∣ Fintype.card F - 1 := by omega
  ext x
  rw [mem_neg']
  by_cases hx : x = 0
  · subst hx; simp [zero_notMem_cyclotomicCoset hg.ne_zero]
  · obtain ⟨k, _, rfl⟩ := hg.exists_pow_eq hx
    have hneg : -(g ^ k) = g ^ (k + (Fintype.card F - 1) / 2) := by
      rw [pow_add, hg.pow_card_sub_one_div_two hmod, mul_neg_one]
    rw [hneg, pow_mem_cyclotomicCoset_iff hg hdvd, pow_mem_cyclotomicCoset_iff hg hdvd]
    omega

/-- `-C_0^{(4)} = C_2^{(4)}` when `Fintype.card F % 8 = 5`. -/
theorem neg_cyclotomicCoset_four_zero {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    -(cyclotomicCoset g 4 0) = cyclotomicCoset g 4 2 :=
  neg_cyclotomicCoset_four hmod hg 0

/-- `-C_1^{(4)} = C_3^{(4)}` when `Fintype.card F % 8 = 5`. -/
theorem neg_cyclotomicCoset_four_one {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    -(cyclotomicCoset g 4 1) = cyclotomicCoset g 4 3 :=
  neg_cyclotomicCoset_four hmod hg 1

/-- For `D = cyclotomicConnSet g 2 = C_0^{(4)} ∪ C_1^{(4)}`, `-D = C_2^{(4)} ∪ C_3^{(4)}`. -/
theorem neg_cyclotomicConnSet_two {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    -(cyclotomicConnSet g 2) = cyclotomicCoset g 4 2 ∪ cyclotomicCoset g 4 3 := by
  rw [cyclotomicConnSet_two, ← neg_cyclotomicCoset_four_zero hmod hg,
    ← neg_cyclotomicCoset_four_one hmod hg]
  ext x
  simp only [mem_union, mem_neg']

/-- When `Fintype.card F % 8 = 5`, `D = cyclotomicConnSet g 2 = C_0^{(4)} ∪ C_1^{(4)}` forms a
skew partition of `F \ {0}` (`main.tex:211`). -/
theorem isSkewPartition_cyclotomicConnSet_two {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    IsSkewPartition (cyclotomicConnSet g 2) := by
  rw [isSkewPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [cyclotomicConnSet_two, mem_union, not_or]
    exact ⟨zero_notMem_cyclotomicCoset hg.ne_zero 4 0, zero_notMem_cyclotomicCoset hg.ne_zero 4 1⟩
  · rw [neg_cyclotomicConnSet_two hmod hg, cyclotomicConnSet_two]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide),
       disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide)⟩,
      Finset.disjoint_union_right.mpr
      ⟨disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide),
       disjoint_cyclotomicCoset_four hmod hg (by decide) (by decide) (by decide)⟩⟩
  · rw [neg_cyclotomicConnSet_two hmod hg, cyclotomicConnSet_two, ← union_assoc,
      union_cyclotomicCoset_four hmod hg]

/-- When `Fintype.card F % 8 = 5`, the cyclotomic tournament `cyclotomicTournament g 2` is a
regular tournament (`main.tex:211-212`). -/
theorem isRegularTournament_cyclotomicTournament_two {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    IsRegularTournament (cyclotomicTournament g 2) := by
  rw [cyclotomicTournament_def]
  exact (isSkewPartition_cyclotomicConnSet_two hmod hg).isRegularTournament_cayleyDigraph

/-- The cardinality of `cyclotomicConnSet g 2` is `(Fintype.card F - 1) / 2`. -/
theorem card_cyclotomicConnSet_two {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    #(cyclotomicConnSet g 2) = (Fintype.card F - 1) / 2 :=
  (isSkewPartition_cyclotomicConnSet_two hmod hg).card_eq

/-- Left multiplication by `g ^ j` maps `cyclotomicCoset g e i` onto
`cyclotomicCoset g e (j + i)`. -/
theorem image_mul_pow_cyclotomicCoset (g : F) (e j i : ℕ) :
    (cyclotomicCoset g e i).image (fun x ↦ g ^ j * x) = cyclotomicCoset g e (j + i) := by
  ext x
  simp only [cyclotomicCoset_def, mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by rw [← mul_assoc, ← pow_add]⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨g ^ i * y, ⟨y, hy, rfl⟩, by rw [← mul_assoc, ← pow_add]⟩

omit [Fintype F] [DecidableEq F] in
/-- The additive group automorphism `x ↦ c * x` of `F` for `c ≠ 0`. -/
def mulLeftAddEquiv {c : F} (hc : c ≠ 0) : F ≃+ F where
  toFun x := c * x
  invFun x := c⁻¹ * x
  left_inv x := inv_mul_cancel_left₀ hc x
  right_inv x := mul_inv_cancel_left₀ hc x
  map_add' x y := mul_add c x y

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem mulLeftAddEquiv_apply {c : F} (hc : c ≠ 0) (x : F) :
    mulLeftAddEquiv hc x = c * x := by
  rfl

omit [Fintype F] [DecidableEq F] in
/-- The additive group automorphism `x ↦ g ^ i * x` of `F`. -/
def mulPowAddEquiv {g : F} (hg : g ≠ 0) (i : ℕ) : F ≃+ F :=
  mulLeftAddEquiv (pow_ne_zero i hg)

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem mulPowAddEquiv_apply {g : F} (hg : g ≠ 0) (i : ℕ) (x : F) :
    mulPowAddEquiv hg i x = g ^ i * x := by
  rfl

/-- Mapping `cyclotomicConnSet g 2 = C_0^{(4)} ∪ C_1^{(4)}` by `mulPowAddEquiv hg i` yields
`C_i^{(4)} ∪ C_{i + 1}^{(4)}` (Remark 9, `main.tex:217-220`). -/
theorem map_mulPowAddEquiv_cyclotomicConnSet_two {g : F} (hg : g ≠ 0) (i : ℕ) :
    (cyclotomicConnSet g 2).map (mulPowAddEquiv hg i).toEmbedding =
      cyclotomicCoset g 4 i ∪ cyclotomicCoset g 4 (i + 1) := by
  rw [cyclotomicConnSet_two, Finset.map_union]
  have hmap : ∀ j : ℕ,
      (cyclotomicCoset g 4 j).map (mulPowAddEquiv hg i).toEmbedding =
        cyclotomicCoset g 4 (i + j) := fun j ↦ by
    rw [Finset.map_eq_image]
    exact image_mul_pow_cyclotomicCoset g 4 i j
  rw [hmap 0, hmap 1, add_zero]

/-- Remark 9 (`main.tex:217-220`): `cayleyDigraph F (C_0^{(4)} ∪ C_1^{(4)})` and
`cayleyDigraph F (C_i^{(4)} ∪ C_{i + 1}^{(4)})` are isomorphic via `x ↦ g ^ i * x`. -/
def rem_cayleyDigraph_cyclotomicCoset_iso {g : F} (hg : g ≠ 0) (i : ℕ) :
    (cayleyDigraph F (cyclotomicCoset g 4 0 ∪ cyclotomicCoset g 4 1)).Iso
      (cayleyDigraph F (cyclotomicCoset g 4 i ∪ cyclotomicCoset g 4 (i + 1))) := by
  rw [← cyclotomicConnSet_two, ← map_mulPowAddEquiv_cyclotomicConnSet_two hg i]
  exact cayleyDigraphIsoOfAddEquiv (mulPowAddEquiv hg i) (cyclotomicConnSet g 2)

end QuarticCosets

/-! ### 2. Constant Difference Counts on $C_0^{(2)}$ and $C_1^{(2)}$ -/

section DifferenceCounts

/-- Left multiplication by any `α ∈ C_j^{(4)}` sends `C_i^{(4)}` onto `C_{j + i}^{(4)}`. -/
theorem image_mul_cyclotomicCoset_four {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) {j i : ℕ} {α : F} (hα : α ∈ cyclotomicCoset g 4 j) :
    (cyclotomicCoset g 4 i).image (fun x ↦ α * x) = cyclotomicCoset g 4 (j + i) := by
  have hdvd : 4 ∣ Fintype.card F - 1 := by omega
  have hα0 : α ≠ 0 := fun h0 ↦ zero_notMem_cyclotomicCoset hg.ne_zero 4 j (h0 ▸ hα)
  obtain ⟨k, _, rfl⟩ := hg.exists_pow_eq hα0
  have hk : k % 4 = j % 4 := (pow_mem_cyclotomicCoset_iff hg hdvd k j).mp hα
  rw [image_mul_pow_cyclotomicCoset, ← cyclotomicCoset_mod hg.ne_zero 4 (k + i),
    ← cyclotomicCoset_mod hg.ne_zero 4 (j + i)]
  have hmodEq : (k + i) % 4 = (j + i) % 4 := by omega
  rw [hmodEq]

/-- For every `α ∈ C_0^{(4)}`, left multiplication by `α` leaves
`D = cyclotomicConnSet g 2 = C_0^{(4)} ∪ C_1^{(4)}` invariant (`main.tex:259`). -/
theorem image_mul_cyclotomicConnSet_two_of_mem_zero {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) {α : F} (hα : α ∈ cyclotomicCoset g 4 0) :
    (cyclotomicConnSet g 2).image (fun x ↦ α * x) = cyclotomicConnSet g 2 := by
  rw [cyclotomicConnSet_two, Finset.image_union, image_mul_cyclotomicCoset_four hmod hg hα,
    image_mul_cyclotomicCoset_four hmod hg hα, zero_add, zero_add]

omit [Fintype F] in
/-- Simultaneous scaling by `α ≠ 0` preserves `Finset.addDiffCount`. -/
theorem addDiffCount_image_mul_left (A B : Finset F) {α : F} (hα : α ≠ 0) (a : F) :
    Finset.addDiffCount (A.image (fun x ↦ α * x)) (B.image (fun x ↦ α * x)) (α * a) =
      Finset.addDiffCount A B a := by
  have hA : A.image (fun x ↦ α * x) = A.map (mulLeftAddEquiv hα).toEmbedding := by
    rw [Finset.map_eq_image]; rfl
  have hB : B.image (fun x ↦ α * x) = B.map (mulLeftAddEquiv hα).toEmbedding := by
    rw [Finset.map_eq_image]; rfl
  rw [hA, hB]
  exact Finset.addDiffCount_map_addEquiv (mulLeftAddEquiv hα) A B a

/-- For `α ∈ C_0^{(4)}`, `addDiffCount D D (α * a) = addDiffCount D D a` (`main.tex:259`). -/
theorem addDiffCount_cyclotomicConnSet_two_mul_of_mem_four_zero {g : F}
    (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g) {α : F}
    (hα : α ∈ cyclotomicCoset g 4 0) (a : F) :
    Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) (α * a) =
      Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) a := by
  have hα0 : α ≠ 0 := fun h0 ↦ zero_notMem_cyclotomicCoset hg.ne_zero 4 0 (h0 ▸ hα)
  have himg := image_mul_cyclotomicConnSet_two_of_mem_zero hmod hg hα
  conv_lhs => rw [← himg]
  exact addDiffCount_image_mul_left _ _ hα0 a

/-- For `α ∈ C_2^{(4)}`, `addDiffCount D D (α * a) = addDiffCount D D a` (`main.tex:260-261`). -/
theorem addDiffCount_cyclotomicConnSet_two_mul_of_mem_four_two {g : F}
    (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g) {α : F}
    (hα : α ∈ cyclotomicCoset g 4 2) (a : F) :
    Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) (α * a) =
      Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) a := by
  have hnegα : -α ∈ cyclotomicCoset g 4 0 := by
    have h1 : -α ∈ -(cyclotomicCoset g 4 2) := mem_neg'.mpr (by simpa only [neg_neg] using hα)
    rwa [neg_cyclotomicCoset_four hmod hg 2, ← cyclotomicCoset_mod hg.ne_zero 4 (2 + 2)] at h1
  rw [← Finset.addDiffCount_neg (cyclotomicConnSet g 2) (α * a), ← neg_mul,
    addDiffCount_cyclotomicConnSet_two_mul_of_mem_four_zero hmod hg hnegα a]

/-- For every `α ∈ C_0^{(2)} = C_0^{(4)} ∪ C_2^{(4)}`,
`addDiffCount D D (α * a) = addDiffCount D D a` (`main.tex:261`). -/
theorem addDiffCount_cyclotomicConnSet_two_mul_of_mem_two_zero {g : F}
    (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g) {α : F}
    (hα : α ∈ cyclotomicCoset g 2 0) (a : F) :
    Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) (α * a) =
      Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) a := by
  rw [← cyclotomicCoset_four_zero_union_two hmod hg, mem_union] at hα
  rcases hα with h0 | h2
  · exact addDiffCount_cyclotomicConnSet_two_mul_of_mem_four_zero hmod hg h0 a
  · exact addDiffCount_cyclotomicConnSet_two_mul_of_mem_four_two hmod hg h2 a

/-- On `C_0^{(2)}`, `addDiffCount D D a` is constant and equal to `addDiffCount D D 1`. -/
theorem addDiffCount_cyclotomicConnSet_two_eq_one {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) {a : F} (ha : a ∈ cyclotomicCoset g 2 0) :
    Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) a =
      Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 := by
  simpa using addDiffCount_cyclotomicConnSet_two_mul_of_mem_two_zero hmod hg ha 1

/-- On `C_1^{(2)}`, `addDiffCount D D a` is constant and equal to `addDiffCount D D g`. -/
theorem addDiffCount_cyclotomicConnSet_two_eq_gen {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) {a : F} (ha : a ∈ cyclotomicCoset g 2 1) :
    Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) a =
      Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g := by
  rw [mem_cyclotomicCoset_iff, pow_one, ← cyclotomicCoset_zero g 2] at ha
  rcases ha with ⟨α, hα, rfl⟩
  rw [mul_comm, addDiffCount_cyclotomicConnSet_two_mul_of_mem_two_zero hmod hg hα g]

/-- For `D = cyclotomicConnSet g 2`, the two values `addDiffCount D D 1` and `addDiffCount D D g`
sum to `(Fintype.card F - 3) / 2`. -/
theorem addDiffCount_one_add_addDiffCount_gen {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 +
      Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g =
      (Fintype.card F - 3) / 2 := by
  set D := cyclotomicConnSet g 2
  have hsum := Finset.sum_addDiffCount_erase_zero D
  rw [← union_cyclotomicCoset_two hmod hg,
    sum_union (disjoint_cyclotomicCoset_two_of_mod_eight hmod hg),
    Finset.sum_const_nat (fun a ha ↦ addDiffCount_cyclotomicConnSet_two_eq_one hmod hg ha),
    Finset.sum_const_nat (fun a ha ↦ addDiffCount_cyclotomicConnSet_two_eq_gen hmod hg ha),
    card_cyclotomicCoset_two hmod hg 0, card_cyclotomicCoset_two hmod hg 1,
    card_cyclotomicConnSet_two hmod hg, ← Nat.mul_add] at hsum
  have hpos : 0 < (Fintype.card F - 1) / 2 := by omega
  have hsub : (Fintype.card F - 1) / 2 - 1 = (Fintype.card F - 3) / 2 := by omega
  rw [hsub] at hsum
  exact Nat.eq_of_mul_eq_mul_left hpos hsum

/-- `D = cyclotomicConnSet g 2` is a `(q, (q - 1) / 2, (q - 5) / 4)`-almost difference set if and
only if `((addDiffCount D D g : ℤ) - (addDiffCount D D 1 : ℤ)) ^ 2 = 1`. -/
theorem isAlmostDifferenceSet_cyclotomicConnSet_two_iff_sq_sub_eq_one {g : F}
    (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g) :
    IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) (cyclotomicConnSet g 2) ↔
      ((Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g : ℤ) -
        (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 : ℤ)) ^ 2 = 1 := by
  set l := (Fintype.card F - 5) / 4
  have hsum := addDiffCount_one_add_addDiffCount_gen hmod hg
  have hl : (Fintype.card F - 3) / 2 = 2 * l + 1 := by omega
  have hl1 : (Fintype.card F - 1) / 4 = l + 1 := by omega
  constructor
  · intro hADS
    have h1 := hADS.addDiffCount_eq_or (one_ne_zero : (1 : F) ≠ 0)
    have hg_cnt := hADS.addDiffCount_eq_or hg.ne_zero
    rcases h1 with h1 | h1 <;> rcases hg_cnt with hg_cnt | hg_cnt
    · omega
    · rw [h1, hg_cnt]; push_cast; ring
    · rw [h1, hg_cnt]; push_cast; ring
    · omega
  · intro hsq
    have hdiff := sq_eq_one_iff.mp hsq
    have hor :
        (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 = l ∧
          Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g = l + 1) ∨
        (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 = l + 1 ∧
          Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g = l) := by omega
    refine isAlmostDifferenceSet_of_addDiffCount_eq_or rfl (by omega)
      (card_cyclotomicConnSet_two hmod hg)
      (isSkewPartition_cyclotomicConnSet_two hmod hg).zero_notMem fun a ha ↦ ?_
    rw [hl1]
    have hmem : a ∈ cyclotomicCoset g 2 0 ∪ cyclotomicCoset g 2 1 := by
      rw [union_cyclotomicCoset_two hmod hg]; exact mem_erase.mpr ⟨ha, mem_univ a⟩
    rcases mem_union.mp hmem with ha0 | ha1
    · rw [addDiffCount_cyclotomicConnSet_two_eq_one hmod hg ha0]
      rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rw [addDiffCount_cyclotomicConnSet_two_eq_gen hmod hg ha1]
      rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2

end DifferenceCounts

/-! ### 3. Quartic Character, Jacobi Sums, Lucas's Theorem, and Theorem 8 (`thm_DHL`) -/

section QuarticJacobiSum

/-- Discrete logarithm of `x : F` with respect to a primitive element `g : F`. -/
private noncomputable def dlog (g : F) (x : F) : ℕ :=
  if h : ∃ k < Fintype.card F - 1, g ^ k = x then Nat.find h else 0

private lemma pow_dlog_eq {g : F} (hg : IsPrimitiveElement g) {x : F} (hx : x ≠ 0) :
    g ^ dlog g x = x := by
  have hex : ∃ k < Fintype.card F - 1, g ^ k = x := hg.exists_pow_eq hx
  simp only [dlog, hex, ↓reduceDIte]
  exact (Nat.find_spec hex).2

private lemma dlog_pow_mod_four {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (k : ℕ) :
    dlog g (g ^ k) % 4 = k % 4 := by
  have hpow : g ^ dlog g (g ^ k) = g ^ k := pow_dlog_eq hg (pow_ne_zero k hg.ne_zero)
  have hmodEq : dlog g (g ^ k) ≡ k [MOD Fintype.card F - 1] :=
    hg.orderOf_eq ▸ modEq_orderOf_of_pow_eq hg.ne_zero hpow
  exact hmodEq.of_dvd (by omega)

private lemma dlog_mul_mod_four {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog g (x * y) % 4 = (dlog g x + dlog g y) % 4 := by
  have hxy : x * y = g ^ (dlog g x + dlog g y) := by
    rw [pow_add, pow_dlog_eq hg hx, pow_dlog_eq hg hy]
  rw [hxy, dlog_pow_mod_four hmod hg]

/-- Real part of the quartic character value at `x : F` as an integer in `{-1, 0, 1}`. -/
private noncomputable def quarticRe (g : F) (x : F) : ℤ :=
  if x = 0 then 0 else match dlog g x % 4 with | 0 => 1 | 2 => -1 | _ => 0

/-- Imaginary part of the quartic character value at `x : F` as an integer in `{-1, 0, 1}`. -/
private noncomputable def quarticIm (g : F) (x : F) : ℤ :=
  if x = 0 then 0 else match dlog g x % 4 with | 1 => 1 | 3 => -1 | _ => 0

private lemma quarticRe_zero (g : F) : quarticRe g (0 : F) = 0 := by simp [quarticRe]

private lemma quarticIm_zero (g : F) : quarticIm g (0 : F) = 0 := by simp [quarticIm]

private lemma quarticRe_add_quarticIm_I_eq_pow {g : F} {x : F} (hx : x ≠ 0) :
    (quarticRe g x : ℂ) + (quarticIm g x : ℂ) * Complex.I = Complex.I ^ (dlog g x % 4) := by
  simp only [quarticRe, quarticIm, hx, ↓reduceIte]
  have hlt : dlog g x % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : dlog g x % 4 <;> simp

private lemma complex_I_pow_eq_pow_mod_four (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- The quartic multiplicative character `χ : MulChar F ℂ` sending `g ^ k` to `Complex.I ^ k`. -/
private noncomputable def quarticChar {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) : MulChar F ℂ where
  toFun x := if x = 0 then 0 else Complex.I ^ dlog g x
  map_one' := by
    simp only [one_ne_zero, ↓reduceIte]
    rw [complex_I_pow_eq_pow_mod_four]
    have h0 : dlog g (1 : F) % 4 = 0 := by simpa using dlog_pow_mod_four hmod hg 0
    rw [h0, pow_zero]
  map_mul' x y := by
    by_cases hx : x = 0; · simp [hx]
    by_cases hy : y = 0; · simp [hy]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [hxy, hx, hy, ↓reduceIte]
    rw [complex_I_pow_eq_pow_mod_four (dlog g (x * y)), dlog_mul_mod_four hmod hg hx hy,
      ← complex_I_pow_eq_pow_mod_four (dlog g x + dlog g y), pow_add]
  map_nonunit' x hx := by
    have hx0 : x = 0 := by by_contra hne; exact hx (IsUnit.mk0 x hne)
    simp [hx0]

private lemma quarticChar_apply_pow {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (k : ℕ) :
    quarticChar hmod hg (g ^ k) = Complex.I ^ k := by
  change (if g ^ k = 0 then (0 : ℂ) else Complex.I ^ dlog g (g ^ k)) = Complex.I ^ k
  simp only [pow_ne_zero k hg.ne_zero, ↓reduceIte]
  rw [complex_I_pow_eq_pow_mod_four, dlog_pow_mod_four hmod hg k, ← complex_I_pow_eq_pow_mod_four]

private lemma quarticChar_apply_gen {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    quarticChar hmod hg g = Complex.I := by
  simpa using quarticChar_apply_pow hmod hg 1

private lemma quarticChar_apply_neg_one {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    quarticChar hmod hg (-1) = -1 := by
  rw [← hg.pow_card_sub_one_div_two hmod, quarticChar_apply_pow hmod hg,
    complex_I_pow_eq_pow_mod_four]
  have h2 : ((Fintype.card F - 1) / 2) % 4 = 2 := by omega
  rw [h2]; simp

private lemma quarticChar_eq_re_add_im {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (x : F) :
    quarticChar hmod hg x = (quarticRe g x : ℂ) + (quarticIm g x : ℂ) * Complex.I := by
  by_cases hx : x = 0
  · subst hx; simp [MulChar.map_zero, quarticRe_zero, quarticIm_zero]
  · rw [quarticRe_add_quarticIm_I_eq_pow hx, ← complex_I_pow_eq_pow_mod_four]
    change (if x = 0 then (0 : ℂ) else Complex.I ^ dlog g x) = Complex.I ^ dlog g x
    simp [hx]

private lemma quarticChar_inv_eq_re_sub_im {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (x : F) :
    (quarticChar hmod hg)⁻¹ x = (quarticRe g x : ℂ) - (quarticIm g x : ℂ) * Complex.I := by
  rw [MulChar.inv_apply_eq_inv', quarticChar_eq_re_add_im hmod hg x]
  by_cases hx : x = 0
  · subst hx; simp [quarticRe_zero, quarticIm_zero]
  · simp only [quarticRe, quarticIm, hx, ↓reduceIte]
    have hlt : dlog g x % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases h : dlog g x % 4 <;> simp

private lemma quarticChar_inv_apply_pow {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (k : ℕ) :
    (quarticChar hmod hg)⁻¹ (g ^ k) = (-Complex.I) ^ k := by
  rw [MulChar.inv_apply_eq_inv', quarticChar_apply_pow hmod hg k, ← inv_pow, Complex.inv_I]

private lemma quarticChar_inv_apply_neg_one {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    (quarticChar hmod hg)⁻¹ (-1) = -1 := by
  rw [MulChar.inv_apply_eq_inv', quarticChar_apply_neg_one hmod hg, inv_neg, inv_one]

private lemma quarticChar_ne_one {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    quarticChar hmod hg ≠ 1 := by
  intro h
  have h1 : quarticChar hmod hg g = (1 : MulChar F ℂ) g := congr($h g)
  rw [quarticChar_apply_gen hmod hg, MulChar.one_apply (IsUnit.mk0 g hg.ne_zero)] at h1
  have h2 := congrArg Complex.im h1
  simp at h2

private lemma quarticChar_mul_self_ne_one {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    quarticChar hmod hg * quarticChar hmod hg ≠ 1 := by
  intro h
  have h1 : (quarticChar hmod hg * quarticChar hmod hg) g = (1 : MulChar F ℂ) g := congr($h g)
  rw [MulChar.mul_apply, quarticChar_apply_gen hmod hg,
    MulChar.one_apply (IsUnit.mk0 g hg.ne_zero)] at h1
  have h2 := congrArg Complex.re h1
  norm_num at h2

private lemma quarticChar_inv_sq_eq_sq {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (a : F) :
    ((quarticChar hmod hg)⁻¹ a) ^ 2 = (quarticChar hmod hg a) ^ 2 := by
  by_cases ha : a = 0
  · subst ha; simp [MulChar.map_zero]
  · obtain ⟨k, _, rfl⟩ := hg.exists_pow_eq ha
    rw [quarticChar_inv_apply_pow hmod hg k, quarticChar_apply_pow hmod hg k,
      ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul, neg_sq]

/-- The `-1/+1` indicator function `δ(x) = ((1 - i)/2) χ(x) + ((1 + i)/2) χ⁻¹(x)` of
`D = C_0^{(4)} ∪ C_1^{(4)}` on `F \ {0}`. -/
private noncomputable def quarticInd {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (x : F) : ℂ :=
  ((1 - Complex.I) / 2) * quarticChar hmod hg x +
    ((1 + Complex.I) / 2) * (quarticChar hmod hg)⁻¹ x

private lemma quarticInd_zero {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    quarticInd hmod hg 0 = 0 := by simp [quarticInd, MulChar.map_zero]

private lemma quarticInd_neg {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (x : F) :
    quarticInd hmod hg (-x) = -quarticInd hmod hg x := by
  have hneg : -x = (-1 : F) * x := by ring
  rw [quarticInd, quarticInd, hneg, map_mul, map_mul,
    quarticChar_apply_neg_one hmod hg, quarticChar_inv_apply_neg_one hmod hg]
  ring

private lemma one_add_quarticInd_eq_ite {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) {x : F} (hx : x ≠ 0) :
    1 + quarticInd hmod hg x = if x ∈ cyclotomicConnSet g 2 then 2 else 0 := by
  have hdvd : 4 ∣ Fintype.card F - 1 := by omega
  obtain ⟨k, _, rfl⟩ := hg.exists_pow_eq hx
  simp only [cyclotomicConnSet_two, mem_union, pow_mem_cyclotomicCoset_iff hg hdvd]
  rw [quarticInd, quarticChar_apply_pow hmod hg k, quarticChar_inv_apply_pow hmod hg k,
    ← Complex.inv_I, inv_pow, complex_I_pow_eq_pow_mod_four k]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
  interval_cases k % 4
  · norm_num; ring
  · norm_num; ring_nf; simp; norm_num
  · norm_num; ring
  · norm_num; ring_nf; simp

private lemma sum_quarticInd_eq_zero {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    ∑ x : F, quarticInd hmod hg x = 0 := by
  simp only [quarticInd, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : quarticChar hmod hg ≠ 1 := quarticChar_ne_one hmod hg
  rw [MulChar.sum_eq_zero_of_ne_one h1, MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr h1),
    mul_zero, mul_zero, add_zero]

private lemma sum_quarticInd_mul_sub {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) {a : F} (ha : a ≠ 0) :
    ∑ x : F, quarticInd hmod hg x * quarticInd hmod hg (x - a) =
      -1 + (quarticChar hmod hg a) ^ 2 *
        ((Complex.I / 2) *
          (jacobiSum (quarticChar hmod hg) (quarticChar hmod hg) -
            jacobiSum (quarticChar hmod hg)⁻¹ (quarticChar hmod hg)⁻¹)) := by
  set χ := quarticChar hmod hg
  have hbij :
      ∑ x : F, quarticInd hmod hg x * quarticInd hmod hg (x - a) =
        ∑ u : F, quarticInd hmod hg (a * u) * quarticInd hmod hg (-(a * (1 - u))) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsub : a * u - a = -(a * (1 - u)) := by ring
    simp [hsub]
  rw [hbij]
  have hχa : χ a * χ⁻¹ a = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (IsUnit.mk0 a ha)]
  have hχinv_sq : (χ⁻¹ a) ^ 2 = (χ a) ^ 2 := quarticChar_inv_sq_eq_sq hmod hg a
  have hI1 : ((1 - Complex.I) / 2) ^ 2 = -Complex.I / 2 := by
    calc ((1 - Complex.I) / 2) ^ 2 = (1 - 2 * Complex.I + Complex.I ^ 2) / 4 := by ring
    _ = -Complex.I / 2 := by rw [Complex.I_sq]; ring
  have hI2 : ((1 + Complex.I) / 2) ^ 2 = Complex.I / 2 := by
    calc ((1 + Complex.I) / 2) ^ 2 = (1 + 2 * Complex.I + Complex.I ^ 2) / 4 := by ring
    _ = Complex.I / 2 := by rw [Complex.I_sq]; ring
  have hI3 : ((1 - Complex.I) / 2) * ((1 + Complex.I) / 2) = (1 / 2 : ℂ) := by
    calc ((1 - Complex.I) / 2) * ((1 + Complex.I) / 2) = (1 - Complex.I ^ 2) / 4 := by ring
    _ = 1 / 2 := by rw [Complex.I_sq]; ring
  have hterm : ∀ u : F,
      quarticInd hmod hg (a * u) * quarticInd hmod hg (-(a * (1 - u))) =
        (Complex.I / 2) * (χ a) ^ 2 * (χ u * χ (1 - u)) -
          (Complex.I / 2) * (χ a) ^ 2 * (χ⁻¹ u * χ⁻¹ (1 - u)) -
          (1 / 2 : ℂ) * (χ u * χ⁻¹ (1 - u)) -
          (1 / 2 : ℂ) * (χ⁻¹ u * χ (1 - u)) := fun u ↦ by
    rw [quarticInd_neg, quarticInd, quarticInd, map_mul, map_mul, map_mul, map_mul]
    calc
      (((1 - Complex.I) / 2) * (χ a * χ u) + ((1 + Complex.I) / 2) * (χ⁻¹ a * χ⁻¹ u)) *
          -(((1 - Complex.I) / 2) * (χ a * χ (1 - u)) +
            ((1 + Complex.I) / 2) * (χ⁻¹ a * χ⁻¹ (1 - u)))
        = -(((1 - Complex.I) / 2) ^ 2) * (χ a) ^ 2 * (χ u * χ (1 - u)) -
            (((1 + Complex.I) / 2) ^ 2) * (χ⁻¹ a) ^ 2 * (χ⁻¹ u * χ⁻¹ (1 - u)) -
            (((1 - Complex.I) / 2) * ((1 + Complex.I) / 2)) * (χ a * χ⁻¹ a) *
              (χ u * χ⁻¹ (1 - u)) -
            (((1 - Complex.I) / 2) * ((1 + Complex.I) / 2)) * (χ a * χ⁻¹ a) *
              (χ⁻¹ u * χ (1 - u)) := by ring
      _ = _ := by rw [hI1, hI2, hI3, hχinv_sq, hχa]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (Complex.I / 2) * (χ a) ^ 2 * jacobiSum χ χ -
      (Complex.I / 2) * (χ a) ^ 2 * jacobiSum χ⁻¹ χ⁻¹ -
      (1 / 2 : ℂ) * jacobiSum χ χ⁻¹ - (1 / 2 : ℂ) * jacobiSum χ⁻¹ χ = _
  rw [jacobiSum_comm χ⁻¹ χ, jacobiSum_nontrivial_inv (quarticChar_ne_one hmod hg),
    quarticChar_apply_neg_one hmod hg]
  ring

private lemma four_mul_addDiffCount_cyclotomicConnSet_two {g : F}
    (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g) {a : F} (ha : a ≠ 0) :
    4 * (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) a : ℂ) =
      (Fintype.card F - 3 : ℂ) + (quarticChar hmod hg a) ^ 2 *
        ((Complex.I / 2) *
          (jacobiSum (quarticChar hmod hg) (quarticChar hmod hg) -
            jacobiSum (quarticChar hmod hg)⁻¹ (quarticChar hmod hg)⁻¹)) := by
  set D := cyclotomicConnSet g 2
  set U := ((univ : Finset F).erase 0).erase a
  have h0D : (0 : F) ∉ D := (isSkewPartition_cyclotomicConnSet_two hmod hg).zero_notMem
  have hcnt : Finset.addDiffCount D D a = #(U.filter fun x ↦ x ∈ D ∧ x - a ∈ D) := by
    rw [Finset.addDiffCount_eq_card_filter_sub]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      rw [mem_filter, mem_product] at hp
      dsimp only at hp
      have hy : x - a = y := by rw [← hp.2]; abel
      have hx0 : x ≠ 0 := fun h ↦ h0D (h ▸ hp.1.1)
      have hxa : x ≠ a := fun h ↦ h0D (by rw [← hy, h, sub_self] at hp; exact hp.1.2)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxa, mem_erase.mpr ⟨hx0, mem_univ x⟩⟩,
        hp.1.1, hy.symm ▸ hp.1.2⟩
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ (rfl : x₁ = x₂)
      rw [mem_filter] at hp₁ hp₂
      dsimp only at hp₁ hp₂
      exact Prod.ext rfl (sub_right_inj.mp (hp₁.2.trans hp₂.2.symm))
    · intro x hx
      rw [mem_filter, mem_erase, mem_erase] at hx
      exact ⟨(x, x - a), mem_filter.mpr ⟨mem_product.mpr ⟨hx.2.1, hx.2.2⟩, sub_sub_cancel x a⟩,
        rfl⟩
  have hsum_ind :
      4 * (Finset.addDiffCount D D a : ℂ) =
        ∑ x ∈ U, (1 + quarticInd hmod hg x) * (1 + quarticInd hmod hg (x - a)) := by
    rw [hcnt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mem_erase, mem_erase] at hx
    rw [one_add_quarticInd_eq_ite hmod hg hx.2.1,
      one_add_quarticInd_eq_ite hmod hg (sub_ne_zero.mpr hx.1)]
    by_cases h1 : x ∈ cyclotomicConnSet g 2 <;> by_cases h2 : x - a ∈ cyclotomicConnSet g 2 <;>
      norm_num [D, h1, h2]
  have hexp :
      ∑ x ∈ U, (1 + quarticInd hmod hg x) * (1 + quarticInd hmod hg (x - a)) =
        ∑ _ ∈ U, (1 : ℂ) + ∑ x ∈ U, quarticInd hmod hg x +
          ∑ x ∈ U, quarticInd hmod hg (x - a) +
          ∑ x ∈ U, quarticInd hmod hg x * quarticInd hmod hg (x - a) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have ha_mem0 : a ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨ha, mem_univ a⟩
  have hU_card : ∑ _ ∈ U, (1 : ℂ) = (Fintype.card F : ℂ) - 2 := by
    have hle : 2 ≤ Fintype.card F := by omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem ha_mem0,
      card_erase_of_mem (mem_univ 0), card_univ, Nat.sub_sub, Nat.cast_sub hle, Nat.cast_two]
  have hsum1 : ∑ x ∈ U, quarticInd hmod hg x = -quarticInd hmod hg a := by
    have h1 := Finset.add_sum_erase ((univ : Finset F).erase 0) (quarticInd hmod hg) ha_mem0
    have h2 := Finset.add_sum_erase (univ : Finset F) (quarticInd hmod hg) (mem_univ (0 : F))
    rw [quarticInd_zero hmod hg, zero_add] at h2
    rw [h2, sum_quarticInd_eq_zero hmod hg] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hsum2 : ∑ x ∈ U, quarticInd hmod hg (x - a) = quarticInd hmod hg a := by
    have h1 := Finset.add_sum_erase ((univ : Finset F).erase 0)
      (fun x ↦ quarticInd hmod hg (x - a)) ha_mem0
    have h2 := Finset.add_sum_erase (univ : Finset F)
      (fun x ↦ quarticInd hmod hg (x - a)) (mem_univ (0 : F))
    have htrans : ∑ x : F, quarticInd hmod hg (x - a) = 0 := by
      have hc := (Equiv.subRight a).sum_comp (quarticInd hmod hg)
      simpa [Equiv.subRight_apply] using hc.trans (sum_quarticInd_eq_zero hmod hg)
    rw [sub_self, quarticInd_zero hmod hg, zero_add] at h1
    rw [htrans, zero_sub, quarticInd_neg hmod hg, ← h1] at h2
    exact (neg_add_eq_zero.mp h2).symm
  have hsum3 :
      ∑ x ∈ U, quarticInd hmod hg x * quarticInd hmod hg (x - a) =
        ∑ x : F, quarticInd hmod hg x * quarticInd hmod hg (x - a) := by
    have h1 := Finset.add_sum_erase ((univ : Finset F).erase 0)
      (fun x ↦ quarticInd hmod hg x * quarticInd hmod hg (x - a)) ha_mem0
    have h2 := Finset.add_sum_erase (univ : Finset F)
      (fun x ↦ quarticInd hmod hg x * quarticInd hmod hg (x - a)) (mem_univ (0 : F))
    rw [sub_self, quarticInd_zero hmod hg, mul_zero, zero_add] at h1
    rw [quarticInd_zero hmod hg, zero_mul, zero_add] at h2
    exact h1.trans h2
  rw [hsum_ind, hexp, hU_card, hsum1, hsum2, hsum3, sum_quarticInd_mul_sub hmod hg ha]
  ring

/-- The integer `s` in `jacobiSum χ χ = -s + t i`. -/
private noncomputable def jacobiS (g : F) : ℤ :=
  -∑ x : F, (quarticRe g x * quarticRe g (1 - x) - quarticIm g x * quarticIm g (1 - x))

/-- The integer `t` in `jacobiSum χ χ = -s + t i`. -/
private noncomputable def jacobiT (g : F) : ℤ :=
  ∑ x : F, (quarticRe g x * quarticIm g (1 - x) + quarticIm g x * quarticRe g (1 - x))

private lemma jacobiSum_quarticChar_eq {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    jacobiSum (quarticChar hmod hg) (quarticChar hmod hg) =
      (-jacobiS g : ℂ) + (jacobiT g : ℂ) * Complex.I := by
  rw [jacobiSum, jacobiS, jacobiT]
  push_cast
  rw [neg_neg, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [quarticChar_eq_re_add_im hmod hg x, quarticChar_eq_re_add_im hmod hg (1 - x)]
  calc
    ((quarticRe g x : ℂ) + (quarticIm g x : ℂ) * Complex.I) *
        ((quarticRe g (1 - x) : ℂ) + (quarticIm g (1 - x) : ℂ) * Complex.I)
      = ((quarticRe g x : ℂ) * (quarticRe g (1 - x) : ℂ) +
          (quarticIm g x : ℂ) * (quarticIm g (1 - x) : ℂ) * Complex.I ^ 2) +
        ((quarticRe g x : ℂ) * (quarticIm g (1 - x) : ℂ) +
          (quarticIm g x : ℂ) * (quarticRe g (1 - x) : ℂ)) * Complex.I := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private lemma jacobiSum_quarticChar_inv_eq {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    jacobiSum (quarticChar hmod hg)⁻¹ (quarticChar hmod hg)⁻¹ =
      (-jacobiS g : ℂ) - (jacobiT g : ℂ) * Complex.I := by
  rw [jacobiSum, jacobiS, jacobiT]
  push_cast
  rw [neg_neg, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [quarticChar_inv_eq_re_sub_im hmod hg x, quarticChar_inv_eq_re_sub_im hmod hg (1 - x)]
  calc
    ((quarticRe g x : ℂ) - (quarticIm g x : ℂ) * Complex.I) *
        ((quarticRe g (1 - x) : ℂ) - (quarticIm g (1 - x) : ℂ) * Complex.I)
      = ((quarticRe g x : ℂ) * (quarticRe g (1 - x) : ℂ) +
          (quarticIm g x : ℂ) * (quarticIm g (1 - x) : ℂ) * Complex.I ^ 2) -
        ((quarticRe g x : ℂ) * (quarticIm g (1 - x) : ℂ) +
          (quarticIm g x : ℂ) * (quarticRe g (1 - x) : ℂ)) * Complex.I := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private lemma jacobiS_sq_add_jacobiT_sq {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    jacobiS g ^ 2 + jacobiT g ^ 2 = (Fintype.card F : ℤ) := by
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    obtain ⟨_, hp, _⟩ := FiniteField.card F (ringChar F)
    exact hp.ne_zero.symm
  have hmul := jacobiSum_mul_jacobiSum_inv hchar (quarticChar_ne_one hmod hg)
    (quarticChar_ne_one hmod hg) (quarticChar_mul_self_ne_one hmod hg)
  rw [jacobiSum_quarticChar_eq hmod hg, jacobiSum_quarticChar_inv_eq hmod hg] at hmul
  have hC : ((jacobiS g ^ 2 + jacobiT g ^ 2 : ℤ) : ℂ) = ((Fintype.card F : ℤ) : ℂ) := by
    push_cast
    calc
      (jacobiS g : ℂ) ^ 2 + (jacobiT g : ℂ) ^ 2
        = ((-jacobiS g : ℂ) + (jacobiT g : ℂ) * Complex.I) *
            ((-jacobiS g : ℂ) - (jacobiT g : ℂ) * Complex.I) +
          (jacobiT g : ℂ) ^ 2 * (1 + Complex.I ^ 2) := by ring
      _ = (Fintype.card F : ℂ) := by rw [hmul, Complex.I_sq]; ring
  exact Int.cast_injective hC

private lemma jacobiT_eq_two_mul_sub_addDiffCount {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    jacobiT g =
      2 * ((Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g : ℤ) -
        (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 : ℤ)) := by
  have h1 := four_mul_addDiffCount_cyclotomicConnSet_two hmod hg (one_ne_zero : (1 : F) ≠ 0)
  have hg_eq := four_mul_addDiffCount_cyclotomicConnSet_two hmod hg hg.ne_zero
  rw [map_one, one_pow, jacobiSum_quarticChar_eq hmod hg,
    jacobiSum_quarticChar_inv_eq hmod hg] at h1
  rw [quarticChar_apply_gen hmod hg, jacobiSum_quarticChar_eq hmod hg,
    jacobiSum_quarticChar_inv_eq hmod hg] at hg_eq
  have hC : (jacobiT g : ℂ) =
      ((2 * ((Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g : ℤ) -
        (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 : ℤ)) : ℤ) : ℂ) := by
    push_cast
    have hdiff :
        4 * (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g : ℂ) -
          4 * (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 : ℂ) =
          2 * (jacobiT g : ℂ) := by
      calc
        4 * (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g : ℂ) -
            4 * (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 : ℂ)
          = (Complex.I ^ 2 - 1) * ((jacobiT g : ℂ) * Complex.I ^ 2) := by
            rw [hg_eq, h1]; ring
        _ = 2 * (jacobiT g : ℂ) := by rw [Complex.I_sq]; ring
    linear_combination -hdiff / 2
  exact Int.cast_injective hC

private lemma odd_jacobiS {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    Odd (jacobiS g) := by
  have hsq := jacobiS_sq_add_jacobiT_sq hmod hg
  have ht := jacobiT_eq_two_mul_sub_addDiffCount hmod hg
  have hodd_sq : Odd (jacobiS g ^ 2) := by
    refine ⟨((Fintype.card F : ℤ) - 1) / 2 -
      2 * ((Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g : ℤ) -
        (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 : ℤ)) ^ 2, ?_⟩
    have hq : (Fintype.card F : ℤ) = 2 * (((Fintype.card F : ℤ) - 1) / 2) + 1 := by omega
    calc
      jacobiS g ^ 2 = (Fintype.card F : ℤ) - jacobiT g ^ 2 := by linarith
      _ = 2 * (((Fintype.card F : ℤ) - 1) / 2 -
            2 * ((Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g : ℤ) -
              (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 : ℤ)) ^ 2) +
            1 := by rw [ht]; linarith
  exact Int.Odd.of_mul_left (by simpa [sq] using hodd_sq)

/-! #### Reduction of $(-s + t \omega)$ modulo $p$ in $F$ via Lucas's Theorem -/

omit [DecidableEq F] in
private lemma pow_three_mul_div_four_sq {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    (g ^ (3 * ((Fintype.card F - 1) / 4))) ^ 2 = -1 := by
  have h1 : (3 * ((Fintype.card F - 1) / 4)) * 2 =
      (Fintype.card F - 1) + (Fintype.card F - 1) / 2 := by omega
  rw [← pow_mul, h1, pow_add, FiniteField.pow_card_sub_one_eq_one g hg.ne_zero, one_mul,
    hg.pow_card_sub_one_div_two hmod]

private lemma quarticRe_add_quarticIm_omega_eq_pow {g : F}
    (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g) (x : F) :
    (quarticRe g x : F) + (quarticIm g x : F) * g ^ (3 * ((Fintype.card F - 1) / 4)) =
      x ^ (3 * ((Fintype.card F - 1) / 4)) := by
  set m := (Fintype.card F - 1) / 4
  set ω := g ^ (3 * m)
  have hm_pos : 0 < 3 * m := by omega
  by_cases hx : x = 0
  · subst hx; simp [quarticRe_zero, quarticIm_zero, zero_pow hm_pos.ne']
  · have hω2 : ω ^ 2 = -1 := pow_three_mul_div_four_sq hmod hg
    have hω3 : ω ^ 3 = -ω := by
      calc ω ^ 3 = ω ^ 2 * ω := by ring
      _ = -ω := by rw [hω2]; ring
    have hω4 : ω ^ 4 = 1 := by
      calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hω2, neg_one_sq]
    have hpow_x : x ^ (3 * m) = ω ^ (dlog g x % 4) := by
      conv_lhs => rw [← pow_dlog_eq hg hx, ← pow_mul, mul_comm, pow_mul,
        ← Nat.div_add_mod (dlog g x) 4, pow_add, pow_mul, hω4, one_pow, one_mul]
    rw [hpow_x]
    simp only [quarticRe, quarticIm, hx, ↓reduceIte]
    have hlt : dlog g x % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases h : dlog g x % 4 <;> simp [hω2, hω3]

private lemma jacobiS_jacobiT_eval_in_field {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) :
    (-jacobiS g : F) + (jacobiT g : F) * g ^ (3 * ((Fintype.card F - 1) / 4)) =
      -(-1 : F) ^ ((Fintype.card F - 1) / 4) *
        ((3 * ((Fintype.card F - 1) / 4)).choose ((Fintype.card F - 1) / 4) : F) := by
  set m := (Fintype.card F - 1) / 4
  set ω := g ^ (3 * m)
  have hω2 : ω ^ 2 = -1 := pow_three_mul_div_four_sq hmod hg
  have hsum_pow :
      (-jacobiS g : F) + (jacobiT g : F) * ω =
        ∑ x : F, x ^ (3 * m) * (1 - x) ^ (3 * m) := by
    rw [jacobiS, jacobiT]
    push_cast
    rw [neg_neg, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← quarticRe_add_quarticIm_omega_eq_pow hmod hg x,
      ← quarticRe_add_quarticIm_omega_eq_pow hmod hg (1 - x)]
    calc
      ((quarticRe g x : F) * (quarticRe g (1 - x) : F) -
          (quarticIm g x : F) * (quarticIm g (1 - x) : F)) +
        ((quarticRe g x : F) * (quarticIm g (1 - x) : F) +
          (quarticIm g x : F) * (quarticRe g (1 - x) : F)) * ω
        = ((quarticRe g x : F) + (quarticIm g x : F) * ω) *
            ((quarticRe g (1 - x) : F) + (quarticIm g (1 - x) : F) * ω) -
          (quarticIm g x : F) * (quarticIm g (1 - x) : F) * (1 + ω ^ 2) := by ring
      _ = _ := by rw [hω2]; ring
  rw [hsum_pow]
  have hbinom :
      ∑ x : F, x ^ (3 * m) * (1 - x) ^ (3 * m) =
        ∑ j ∈ range (3 * m + 1),
          (-1 : F) ^ j * ((3 * m).choose j : F) * (∑ x : F, x ^ (3 * m + j)) := by
    have h1 : ∀ x : F,
        x ^ (3 * m) * (1 - x) ^ (3 * m) =
          ∑ j ∈ range (3 * m + 1), (-1 : F) ^ j * ((3 * m).choose j : F) * x ^ (3 * m + j) :=
      fun x ↦ by
        have hsub : (1 - x : F) = -x + 1 := by ring
        rw [hsub, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnegx : (-x) ^ j = (-1 : F) ^ j * x ^ j := neg_eq_neg_one_mul x ▸ mul_pow (-1) x j
        rw [hnegx, one_pow, mul_one, pow_add]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]
  rw [hbinom, Finset.sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · have h4m : 3 * m + m = Fintype.card F - 1 := by omega
    have h4m_pos : 0 < Fintype.card F - 1 := by omega
    have hsum_4m : ∑ x : F, x ^ (3 * m + m) = -1 := by
      rw [h4m, ← Finset.add_sum_erase (univ : Finset F) (fun x : F ↦ x ^ (Fintype.card F - 1))
        (mem_univ (0 : F)), zero_pow h4m_pos.ne', zero_add]
      have hones :
          ∑ x ∈ (univ : Finset F).erase 0, x ^ (Fintype.card F - 1) =
            ∑ _ ∈ (univ : Finset F).erase 0, (1 : F) :=
        Finset.sum_congr rfl fun x hx ↦
          FiniteField.pow_card_sub_one_eq_one x (mem_erase.mp hx).1
      rw [hones, Finset.sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ,
        nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero,
        Nat.cast_one, zero_sub]
    rw [hsum_4m]; ring
  · intro j hj hjm
    rw [mem_range] at hj
    have hzero : ∑ x : F, x ^ (3 * m + j) = 0 := by
      rcases lt_trichotomy j m with hlt | rfl | hgt
      · exact FiniteField.sum_pow_lt_card_sub_one F (3 * m + j) (by omega)
      · exact False.elim (hjm rfl)
      · set l := j - m
        have hl_pos : 0 < l := by omega
        have hadd : 3 * m + j = (Fintype.card F - 1) + l := by omega
        have hpow_eq : ∀ x : F, x ^ (3 * m + j) = x ^ l := fun x ↦ by
          rw [hadd, pow_add]
          by_cases hx : x = 0
          · subst hx; rw [zero_pow hl_pos.ne', mul_zero]
          · rw [FiniteField.pow_card_sub_one_eq_one x hx, one_mul]
        simp_rw [hpow_eq]
        exact FiniteField.sum_pow_lt_card_sub_one F l (by omega)
    rw [hzero, mul_zero]

private lemma choose_three_mul_div_four_modEq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (k : ℕ) :
    (3 * ((p ^ k - 1) / 4)).choose ((p ^ k - 1) / 4) ≡
      ((3 * ((p - 1) / 4)).choose ((p - 1) / 4)) ^ k [MOD p] := by
  set m₀ := (p - 1) / 4
  have h3m₀_lt : 3 * m₀ < p := by omega
  have hm₀_lt : m₀ < p := by omega
  have hsub_pow : ∀ n : ℕ, p ^ (n + 1) - 1 = p * (p ^ n - 1) + (p - 1) := fun n ↦ by
    have hpos : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
    have hle : p ≤ p * p ^ n := Nat.le_mul_of_pos_right p hpos
    rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
    omega
  have hdvd : ∀ n : ℕ, 4 ∣ p ^ n - 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with ⟨c, hc⟩
      have h1 : p * (4 * c) + (p - 1) = 4 * (p * c + m₀) := by
        rw [← mul_assoc, mul_comm p 4, mul_assoc]; omega
      rw [hsub_pow n, hc, h1]
      exact dvd_mul_right 4 _
  induction k with
  | zero => simp [Nat.ModEq.refl]
  | succ k ih =>
    have hk4 : 4 * ((p ^ k - 1) / 4) = p ^ k - 1 := Nat.mul_div_cancel' (hdvd k)
    have hsucc4 : 4 * ((p ^ (k + 1) - 1) / 4) = p ^ (k + 1) - 1 :=
      Nat.mul_div_cancel' (hdvd (k + 1))
    have hM_succ : (p ^ (k + 1) - 1) / 4 = m₀ + p * ((p ^ k - 1) / 4) := by
      have h1 : 4 * ((p ^ (k + 1) - 1) / 4) = 4 * (m₀ + p * ((p ^ k - 1) / 4)) := by
        calc 4 * ((p ^ (k + 1) - 1) / 4) = p ^ (k + 1) - 1 := hsucc4
        _ = p * (p ^ k - 1) + (p - 1) := hsub_pow k
        _ = p * (4 * ((p ^ k - 1) / 4)) + 4 * m₀ := by rw [hk4]; omega
        _ = 4 * (m₀ + p * ((p ^ k - 1) / 4)) := by ring
      omega
    have h3M_succ : 3 * ((p ^ (k + 1) - 1) / 4) = 3 * m₀ + p * (3 * ((p ^ k - 1) / 4)) := by
      rw [hM_succ]; ring
    have hmod1 : (3 * ((p ^ (k + 1) - 1) / 4)) % p = 3 * m₀ := by
      rw [h3M_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3m₀_lt]
    have hdiv1 : (3 * ((p ^ (k + 1) - 1) / 4)) / p = 3 * ((p ^ k - 1) / 4) := by
      rw [h3M_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h3m₀_lt, zero_add]
    have hmod2 : ((p ^ (k + 1) - 1) / 4) % p = m₀ := by
      rw [hM_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm₀_lt]
    have hdiv2 : ((p ^ (k + 1) - 1) / 4) / p = (p ^ k - 1) / 4 := by
      rw [hM_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hm₀_lt, zero_add]
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 3 * ((p ^ (k + 1) - 1) / 4)) (k := (p ^ (k + 1) - 1) / 4) (p := p)
    rw [hmod1, hdiv1, hmod2, hdiv2] at hlucas
    refine hlucas.trans ?_
    rw [pow_succ']
    exact (Nat.ModEq.refl _).mul ih

private lemma not_char_dvd_jacobiS_and_jacobiT {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g) (p : ℕ) [CharP F p] :
    ¬ ((p : ℤ) ∣ jacobiS g ∧ (p : ℤ) ∣ jacobiT g) := by
  obtain ⟨r, hp, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 1 := by
    have hpr_mod4 : (p ^ (r : ℕ)) % 4 = 1 := by omega
    rcases hp.eq_two_or_odd with rfl | hodd
    · exfalso
      rcases Nat.exists_eq_add_of_le r.pos with ⟨k, hk⟩
      rw [hk, pow_add, pow_one] at hpr_mod4
      omega
    · have hp13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp13 with h1 | h3
      · exact h1
      · exfalso
        rcases Nat.even_or_odd (r : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hsq_mod8 : (p ^ 2) % 8 = 1 := by
            have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
            rcases hp8 with h8 | h8 <;>
            · rw [Nat.pow_mod, h8]
          have hpr_mod8 : (p ^ (r : ℕ)) % 8 = 1 := by
            rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hsq_mod8, one_pow]; rfl
          omega
        · have hsq_mod4 : (p ^ 2) % 4 = 1 := by rw [Nat.pow_mod, h3]
          have hpr_mod4' : (p ^ (r : ℕ)) % 4 = 3 := by
            rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod (p ^ 2), hsq_mod4,
              one_pow, h3]
            rfl
          omega
  set m₀ := (p - 1) / 4
  have hnot_dvd_base : ¬ (p ∣ (3 * m₀).choose m₀) := by
    intro hdvd
    have hfact_dvd : p ∣ (3 * m₀).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (by omega : m₀ ≤ 3 * m₀)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    have hle : p ≤ 3 * m₀ := (Nat.Prime.dvd_factorial hp).mp hfact_dvd
    omega
  have hnot_dvd_pow : ¬ (p ∣ ((3 * m₀).choose m₀) ^ (r : ℕ)) :=
    mt hp.dvd_of_dvd_pow hnot_dvd_base
  have hmodEq := choose_three_mul_div_four_modEq hp4 (r : ℕ)
  rw [← hcard] at hmodEq
  have hnot_dvd_choose :
      ¬ (p ∣ (3 * ((Fintype.card F - 1) / 4)).choose ((Fintype.card F - 1) / 4)) :=
    fun hdvd ↦ hnot_dvd_pow ((Nat.ModEq.dvd_iff hmodEq dvd_rfl).mp hdvd)
  have hcast_ne :
      (((3 * ((Fintype.card F - 1) / 4)).choose ((Fintype.card F - 1) / 4) : ℕ) : F) ≠ 0 := by
    rwa [ne_eq, CharP.cast_eq_zero_iff F p]
  rintro ⟨hs, ht⟩
  have hs0 : (jacobiS g : F) = 0 := (CharP.intCast_eq_zero_iff F p (jacobiS g)).mpr hs
  have ht0 : (jacobiT g : F) = 0 := (CharP.intCast_eq_zero_iff F p (jacobiT g)).mpr ht
  have heval := jacobiS_jacobiT_eval_in_field hmod hg
  rw [hs0, ht0, neg_zero, zero_mul, add_zero] at heval
  rcases mul_eq_zero.mp heval.symm with hneg1 | hchoose
  · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) (neg_eq_zero.mp hneg1)
  · exact hcast_ne hchoose

/-- **Theorem 8** (`\label{thm:DHL}`, [\cite{DHL99}, \cite{N14}], `main.tex:196-206`):
For a finite field `F` of order `q ≡ 5 (mod 8)` and a primitive element `g : F`, each union of
consecutive quartic cyclotomic cosets `C_i^{(4)} ∪ C_{i + 1}^{(4)}` is a
`(q, (q - 1) / 2, (q - 5) / 4)`-almost difference set of the additive group of `F` if and only if
`q = s ^ 2 + 4` for some odd integer `s`. -/
theorem thm_DHL {g : F} (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g) (i : ℕ) :
    IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) (cyclotomicCoset g 4 i ∪ cyclotomicCoset g 4 (i + 1)) ↔
      ∃ s : ℤ, Odd s ∧ (Fintype.card F : ℤ) = s ^ 2 + 4 := by
  rw [← map_mulPowAddEquiv_cyclotomicConnSet_two hg.ne_zero i,
    isAlmostDifferenceSet_map_addEquiv,
    isAlmostDifferenceSet_cyclotomicConnSet_two_iff_sq_sub_eq_one hmod hg]
  set s := jacobiS g
  set t := jacobiT g
  have hst : s ^ 2 + t ^ 2 = (Fintype.card F : ℤ) := jacobiS_sq_add_jacobiT_sq hmod hg
  have ht_eq :
      t = 2 * ((Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g : ℤ) -
        (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 : ℤ)) :=
    jacobiT_eq_two_mul_sub_addDiffCount hmod hg
  have ht_sq_iff :
      ((Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g : ℤ) -
        (Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) 1 : ℤ)) ^ 2 = 1 ↔
        t ^ 2 = 4 := by
    rw [ht_eq]; constructor <;> intro h <;> nlinarith
  rw [ht_sq_iff]
  constructor
  · intro ht4
    exact ⟨s, odd_jacobiS hmod hg, by linarith⟩
  · rintro ⟨s₀, hs₀, hq⟩
    obtain ⟨p, _⟩ := CharP.exists F
    obtain ⟨r, hp, hcard⟩ := FiniteField.card F p
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exfalso
        rcases Nat.exists_eq_add_of_le r.pos with ⟨k, hk⟩
        rw [hk, pow_add, pow_one] at hcard
        omega
      · exact hodd
    set A : ℤ := 2 * s - s₀ * t
    set B : ℤ := 2 * s + s₀ * t
    set q : ℤ := (Fintype.card F : ℤ)
    have hq_pow : q = (p : ℤ) ^ (r : ℕ) := by dsimp [q]; rw [hcard, Nat.cast_pow]
    have hAB : A * B = q * (4 - t ^ 2) := by
      calc A * B = 4 * (s ^ 2 + t ^ 2) - (s₀ ^ 2 + 4) * t ^ 2 := by dsimp [A, B]; ring
      _ = q * (4 - t ^ 2) := by rw [hst, ← hq]; ring
    have hnot_both_p : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B) := by
      rintro ⟨hA, hB⟩
      have h4s : (p : ℤ) ∣ 4 * s := by
        have hadd : A + B = 4 * s := by dsimp [A, B]; ring
        rw [← hadd]; exact dvd_add hA hB
      have h2s₀t : (p : ℤ) ∣ 2 * s₀ * t := by
        have hsub : B - A = 2 * s₀ * t := by dsimp [A, B]; ring
        rw [← hsub]; exact dvd_sub hB hA
      have hp_ndvd_2 : ¬ ((p : ℤ) ∣ 2) := by
        intro hd
        have hd_nat : p ∣ 2 := Int.natCast_dvd_natCast.mp (by exact hd : (p : ℤ) ∣ ((2 : ℕ) : ℤ))
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd_nat
        have h2le : 2 ≤ p := hp.two_le
        omega
      have hp_cop2 : IsCoprime (p : ℤ) 2 := hp_int.coprime_iff_not_dvd.mpr hp_ndvd_2
      have hp_cop4 : IsCoprime (p : ℤ) 4 := by
        simpa [(by norm_num : (2 : ℤ) ^ 2 = 4)] using hp_cop2.pow_right (n := 2)
      have hs_dvd : (p : ℤ) ∣ s := hp_cop4.dvd_of_dvd_mul_left h4s
      have hp_dvd_q : (p : ℤ) ∣ q := hq_pow ▸ dvd_pow_self (p : ℤ) r.ne_zero
      have hp_ndvd_s₀ : ¬ ((p : ℤ) ∣ s₀) := by
        intro hs₀_dvd
        have h4_dvd : (p : ℤ) ∣ 4 := by
          have h1 : (4 : ℤ) = q - s₀ * s₀ := by linarith
          rw [h1]; exact dvd_sub hp_dvd_q (dvd_mul_of_dvd_left hs₀_dvd s₀)
        exact hp_int.not_isUnit (hp_cop4.isUnit_of_dvd' dvd_rfl h4_dvd)
      have hp_cops₀ : IsCoprime (p : ℤ) s₀ := hp_int.coprime_iff_not_dvd.mpr hp_ndvd_s₀
      have ht_dvd : (p : ℤ) ∣ t := (hp_cop2.mul_right hp_cops₀).dvd_of_dvd_mul_left h2s₀t
      exact not_char_dvd_jacobiS_and_jacobiT hmod hg p ⟨hs_dvd, ht_dvd⟩
    have hq_dvd_AB : (p : ℤ) ^ (r : ℕ) ∣ A * B := by
      rw [← hq_pow, hAB]; exact dvd_mul_right q (4 - t ^ 2)
    have hq_dvd_or : q ∣ A ∨ q ∣ B := by
      rw [hq_pow]
      by_cases hpA : (p : ℤ) ∣ A
      · have hpB : ¬ ((p : ℤ) ∣ B) := fun h ↦ hnot_both_p ⟨hpA, h⟩
        exact Or.inl ((hp_int.coprime_iff_not_dvd.mpr hpB).pow_left.dvd_of_dvd_mul_right hq_dvd_AB)
      · exact Or.inr ((hp_int.coprime_iff_not_dvd.mpr hpA).pow_left.dvd_of_dvd_mul_left hq_dvd_AB)
    have hs_odd : Odd s := odd_jacobiS hmod hg
    have hq_pos : 0 < q := by dsimp [q]; omega
    have hzero_of_dvd : ∀ {C D : ℤ}, q ∣ C → Odd D → D ^ 2 + C ^ 2 = q ^ 2 → C = 0 := by
      rintro C D ⟨k, rfl⟩ hD_odd hDC
      have hD_pos : 0 < D ^ 2 := sq_pos_of_ne_zero (by rcases hD_odd with ⟨m, hm⟩; omega)
      have hk0 : k = 0 := by
        by_contra hkne
        have hk2 : 1 ≤ k ^ 2 := by have := sq_pos_of_ne_zero hkne; omega
        have hC2 : q ^ 2 ≤ (q * k) ^ 2 := by rw [mul_pow]; nlinarith
        linarith
      rw [hk0, mul_zero]
    rcases hq_dvd_or with hA_dvd | hB_dvd
    · have hodd_D : Odd (s₀ * s + 2 * t) := by
        rcases hs₀.mul hs_odd with ⟨m, hm⟩; exact ⟨m + t, by linarith⟩
      have hfib : (s₀ * s + 2 * t) ^ 2 + A ^ 2 = q ^ 2 := by
        calc (s₀ * s + 2 * t) ^ 2 + A ^ 2 = (s₀ ^ 2 + 4) * (s ^ 2 + t ^ 2) := by dsimp [A]; ring
        _ = q ^ 2 := by rw [← hq, hst]; ring
      have hA0 : A = 0 := hzero_of_dvd hA_dvd hodd_D hfib
      rw [hA0, zero_mul] at hAB
      have h4t : 4 - t ^ 2 = 0 := (mul_eq_zero.mp hAB.symm).resolve_left hq_pos.ne'
      linarith
    · have hodd_D : Odd (s₀ * s - 2 * t) := by
        rcases hs₀.mul hs_odd with ⟨m, hm⟩; exact ⟨m - t, by linarith⟩
      have hfib : (s₀ * s - 2 * t) ^ 2 + B ^ 2 = q ^ 2 := by
        calc (s₀ * s - 2 * t) ^ 2 + B ^ 2 = (s₀ ^ 2 + 4) * (s ^ 2 + t ^ 2) := by dsimp [B]; ring
        _ = q ^ 2 := by rw [← hq, hst]; ring
      have hB0 : B = 0 := hzero_of_dvd hB_dvd hodd_D hfib
      rw [hB0, mul_zero] at hAB
      have h4t : 4 - t ^ 2 = 0 := (mul_eq_zero.mp hAB.symm).resolve_left hq_pos.ne'
      linarith

/-- **Lemma 12** (`\label{lem:techmain}`, `main.tex:249-263`):
When `Fintype.card F % 8 = 5` and `Fintype.card F = s ^ 2 + 4` for an odd integer `s`, the base
set `S_D = almostDiffBaseSet ((Fintype.card F - 5) / 4) (cyclotomicConnSet g 2)` equals either
`C_0^{(2)}` or `C_1^{(2)}`. -/
theorem lem_techmain {g : F} (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g)
    (hsq : ∃ s : ℤ, Odd s ∧ (Fintype.card F : ℤ) = s ^ 2 + 4) :
    almostDiffBaseSet ((Fintype.card F - 5) / 4) (cyclotomicConnSet g 2) =
      cyclotomicCoset g 2 0 ∨
    almostDiffBaseSet ((Fintype.card F - 5) / 4) (cyclotomicConnSet g 2) =
      cyclotomicCoset g 2 1 := by
  set l := (Fintype.card F - 5) / 4
  have hADS :
      IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2) l
        (cyclotomicConnSet g 2) := by
    rw [cyclotomicConnSet_two]
    exact (thm_DHL hmod hg 0).mpr hsq
  have hsum := addDiffCount_one_add_addDiffCount_gen hmod hg
  have hl : (Fintype.card F - 3) / 2 = 2 * l + 1 := by omega
  rcases hADS.addDiffCount_eq_or (one_ne_zero : (1 : F) ≠ 0) with h1 | h1
  · left
    have hg_cnt :
        Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g = l + 1 := by omega
    ext a
    rw [mem_almostDiffBaseSet_iff]
    constructor
    · rintro ⟨ha0, hcnt⟩
      have hmem : a ∈ cyclotomicCoset g 2 0 ∪ cyclotomicCoset g 2 1 := by
        rw [union_cyclotomicCoset_two hmod hg]; exact mem_erase.mpr ⟨ha0, mem_univ a⟩
      rcases mem_union.mp hmem with ha0' | ha1'
      · exact ha0'
      · rw [addDiffCount_cyclotomicConnSet_two_eq_gen hmod hg ha1', hg_cnt] at hcnt; omega
    · intro ha0'
      exact ⟨fun h0 ↦ zero_notMem_cyclotomicCoset hg.ne_zero 2 0 (h0 ▸ ha0'),
        (addDiffCount_cyclotomicConnSet_two_eq_one hmod hg ha0').trans h1⟩
  · right
    have hg_cnt :
        Finset.addDiffCount (cyclotomicConnSet g 2) (cyclotomicConnSet g 2) g = l := by omega
    ext a
    rw [mem_almostDiffBaseSet_iff]
    constructor
    · rintro ⟨ha0, hcnt⟩
      have hmem : a ∈ cyclotomicCoset g 2 0 ∪ cyclotomicCoset g 2 1 := by
        rw [union_cyclotomicCoset_two hmod hg]; exact mem_erase.mpr ⟨ha0, mem_univ a⟩
      rcases mem_union.mp hmem with ha0' | ha1'
      · rw [addDiffCount_cyclotomicConnSet_two_eq_one hmod hg ha0', h1] at hcnt; omega
      · exact ha1'
    · intro ha1'
      exact ⟨fun h0 ↦ zero_notMem_cyclotomicCoset hg.ne_zero 2 1 (h0 ▸ ha1'),
        (addDiffCount_cyclotomicConnSet_two_eq_gen hmod hg ha1').trans hg_cnt⟩

/-- **Remark 13** (`main.tex:264-266`):
Under the hypotheses of Lemma 12, `S_D = C_0^{(2)}` if and only if `1 ∈ S_D`. -/
theorem rem_almostDiffBaseSet_eq_iff_one_mem {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g)
    (hsq : ∃ s : ℤ, Odd s ∧ (Fintype.card F : ℤ) = s ^ 2 + 4) :
    almostDiffBaseSet ((Fintype.card F - 5) / 4) (cyclotomicConnSet g 2) =
      cyclotomicCoset g 2 0 ↔
    (1 : F) ∈ almostDiffBaseSet ((Fintype.card F - 5) / 4) (cyclotomicConnSet g 2) := by
  have hone : (1 : F) ∈ cyclotomicCoset g 2 0 :=
    (cyclotomicCoset_zero g 2).symm ▸ one_mem_cyclotomicSubgroup 2
  constructor
  · intro hEq; rw [hEq]; exact hone
  · intro hmem
    rcases lem_techmain hmod hg hsq with h0 | h1
    · exact h0
    · exfalso
      rw [h1] at hmem
      exact Finset.disjoint_left.mp (disjoint_cyclotomicCoset_two_of_mod_eight hmod hg) hone hmem

end QuarticJacobiSum

end Papers.arxiv_2502_12090

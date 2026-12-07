module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.RootTrace

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Binomial Weil Sums and Root-of-Unity Sum Identities

This module formalizes Lemma `Le2(a)–(e)` from `main.tex`
(Section 2.1):

* `weilSum_zero_right`, `weilSum_zero_right_div`: $S_{2\ell^k}(a, 0) = N S_{2\ell^k}(a)$.
* `xiSum_algebraMap`: explicit evaluation of $S_{2\ell^k}(a)$ for $a \in \mathbb{F}_p$.
* `xiSum_mul_xiElem_pow`, `xiSum_algebraMap_mul_xiElem_pow`, `xiSum_neg_mul`,
  `xiSum_neg_one_pow_mul`: shift and sign-flip invariance of $S_{2\ell^k}$.
* `weilSum_ne_zero`, `weilSum_ne_zero_of_even_sParam`, `weilSum_ne_zero_sqrt`,
  `weilSum_ne_zero_of_even_sParam_sqrt`: evaluation of $S_{2\ell^k}(a, b)$ for
  $b \in \mathbb{F}_q^*$, including the exact $(-1)^s$ factor when $s = (\sqrt{q}+1)/(2\ell^k)$
  is odd and the verbatim companion when $s$ is even.
* `weilSum_zmod_smul_right`: scaling invariance $S_{2\ell^k}(a, y b) = S_{2\ell^k}(a, b)$ for
  $y \in \mathbb{F}_p^*$.

## Source correspondence

* `main.tex`:
  * Section 2.1: Lemma 4 (`weilSum_zero_right`, `xiSum_algebraMap`,
    `xiSum_algebraMap_mul_xiElem_pow`, `weilSum_ne_zero`, `weilSum_zmod_smul_right`).

## Formalization notes

* In `Le2(d)`, the true evaluation of $S_{2\ell^k}(a, b)$ for $b \in \mathbb{F}_q^*$ uses
  $c = (-1)^s a b^{-N}$ where $s = (p^{e/2} + 1)/(2\ell^k)$.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

private lemma sum_range_mul_pow {Fq : Type*} [Field Fq] (f : Fq → ℂ) {M : ℕ} (hM : 0 < M)
    (ξ : Fq) (hξ : ξ ^ M = 1) (c : Fq) (m : ℕ) :
    (∑ j ∈ range (M * m), f (c * ξ ^ j)) = (m : ℂ) * ∑ r ∈ range M, f (c * ξ ^ r) := by
  have hbij : (∑ j ∈ range (M * m), f (c * ξ ^ j)) =
      ∑ qr ∈ range m ×ˢ range M, f (c * ξ ^ qr.2) := by
    refine Finset.sum_bij (fun j _ ↦ (j / M, j % M))
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun qr hqr ↦ ?_) (fun j _ ↦ ?_)
    · rw [Finset.mem_range] at hj
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul hj, Nat.mod_lt j hM⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      rw [← Nat.div_add_mod j₁ M, ← Nat.div_add_mod j₂ M, h1, h2]
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hqr
      refine ⟨qr.1 * M + qr.2, Finset.mem_range.mpr ?_, ?_⟩
      · calc qr.1 * M + qr.2 < qr.1 * M + M := Nat.add_lt_add_left hqr.2 _
          _ = (qr.1 + 1) * M := by ring
          _ ≤ m * M := Nat.mul_le_mul_right M hqr.1
          _ = M * m := mul_comm m M
      · ext
        · dsimp only
          rw [mul_comm qr.1 M, Nat.mul_add_div hM, Nat.div_eq_of_lt hqr.2, add_zero]
        · dsimp only
          rw [mul_comm qr.1 M, Nat.mul_add_mod, Nat.mod_eq_of_lt hqr.2]
    · dsimp only
      rw [pow_eq_pow_mod hξ]
  rw [hbij, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

section WeilSumIdentities

/-- Evaluation of the binomial Weil sum at $b = 0$: $S_{2\ell^k}(a, 0) = N S_{2\ell^k}(a)$. -/
theorem weilSum_zero_right {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) (a : Fq)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    weilSum p ℓ k a 0 = (expN p ℓ k : ℂ) * xiSum p ℓ k α a := by
  have hp : p.Prime := Fact.out
  have hord_α := orderOf_primitive_eq hp hp2 hℓ hℓ2 hpℓ hk hord hcard hα
  have hcard_u : Fintype.card Fqˣ = 2 * ℓ ^ k * expN p ℓ k := by
    rw [Fintype.card_units, hcard, two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord]
  have hξ_pow := xiElem_val_pow_two_mul_pow hp hp2 hℓ hℓ2 hpℓ hk hord hcard α
  let f1 : Fin (2 * ℓ ^ k * expN p ℓ k) → Fqˣ := fun j ↦ α ^ j.1
  have hinj1 : Function.Injective f1 := fun j₁ j₂ h ↦
    Fin.ext (pow_inj_on_lt_orderOf (by rw [hord_α]; exact j₁.2)
      (by rw [hord_α]; exact j₂.2) h)
  have hbij1 : Function.Bijective f1 :=
    (Fintype.bijective_iff_injective_and_card f1).mpr
      ⟨hinj1, by rw [Fintype.card_fin, hcard_u]⟩
  rw [weilSum_def]
  simp only [zero_mul, add_zero]
  rw [← Fintype.sum_bijective f1 hbij1 _ _ (fun _ ↦ rfl)]
  dsimp only [f1]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    AddChar.FiniteField.stdAddChar Fq (a * ((α ^ j : Fqˣ) : Fq) ^ expN p ℓ k))]
  have hterm : ∀ j,
      AddChar.FiniteField.stdAddChar Fq (a * ((α ^ j : Fqˣ) : Fq) ^ expN p ℓ k) =
        AddChar.FiniteField.stdAddChar Fq (a * (xiElem p ℓ k α : Fq) ^ j) := fun j ↦ by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm j, pow_mul, ← xiElem_coe]
  simp_rw [hterm]
  rw [sum_range_mul_pow (AddChar.FiniteField.stdAddChar Fq)
    (Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)) _ hξ_pow a (expN p ℓ k), xiSum_def]

/-- Rational division form of the binomial Weil sum at $b = 0$:
$S_{2\ell^k}(a, 0) = \frac{p^e - 1}{2\ell^k} S_{2\ell^k}(a)$. -/
theorem weilSum_zero_right_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) (a : Fq)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    weilSum p ℓ k a 0 = (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k)) * xiSum p ℓ k α a := by
  rw [weilSum_zero_right hp2 hℓ hℓ2 hpℓ hk hord hcard a hα,
    expN_eq_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord]

/-- Explicit evaluation of $S_{2\ell^k}(a)$ for $a \in \mathbb{F}_p$. -/
theorem xiSum_algebraMap {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (a : ZMod p) :
    xiSum p ℓ k α (algebraMap (ZMod p) Fq a) =
      ZMod.stdAddChar (((ℓ ^ (k - 1) * (ℓ - 1) : ℕ) : ZMod p) * a) +
        ZMod.stdAddChar (-((ℓ ^ (k - 1) * (ℓ - 1) : ℕ) : ZMod p) * a) +
        ((ℓ - 1 : ℕ) : ℂ) *
          (ZMod.stdAddChar (((ℓ ^ (k - 1) : ℕ) : ZMod p) * a) +
            ZMod.stdAddChar (-((ℓ ^ (k - 1) : ℕ) : ZMod p) * a)) +
        ((2 * ℓ ^ k - 2 * ℓ : ℕ) : ℂ) := by
  rw [xiSum_def, ← PSet_def]
  have hterm : ∀ i ∈ PSet ℓ k,
      AddChar.FiniteField.stdAddChar Fq (algebraMap (ZMod p) Fq a * (xiElem p ℓ k α : Fq) ^ i) =
        ZMod.stdAddChar (a * Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ i)) := by
    intro i _
    rw [stdAddChar_eq_zmod_trace, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm]
  have htrace : ∀ i ∈ PSet ℓ k,
      ZMod.stdAddChar (a * Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ i)) =
        if i = 0 then ZMod.stdAddChar (((ℓ ^ (k - 1) * (ℓ - 1) : ℕ) : ZMod p) * a)
        else if i = ℓ ^ k then ZMod.stdAddChar (-((ℓ ^ (k - 1) * (ℓ - 1) : ℕ) : ZMod p) * a)
        else if i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          ZMod.stdAddChar (-((ℓ ^ (k - 1) : ℕ) : ZMod p) * a)
        else if i ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          ZMod.stdAddChar (((ℓ ^ (k - 1) : ℕ) : ZMod p) * a)
        else 1 := by
    intro i hi
    rw [trace_xiElem_pow hp2 hℓ hℓ2 hpℓ hk hord hcard hα hi]
    split_ifs
    · rw [mul_comm, mul_comm (ℓ - 1)]
    · congr 1; rw [mul_comm (ℓ - 1)]; ring
    · congr 1; ring
    · rw [mul_comm]
    · rw [mul_zero, AddChar.map_zero_eq_one]
  rw [Finset.sum_congr rfl htrace]
  set A2 := P1Part2 ℓ k ∪ P3Part2 ℓ k
  set A3 := P1Part3 ℓ k ∪ P3Part3 ℓ k
  set U := ({0, ℓ ^ k} : Finset ℕ) ∪ (A2 ∪ A3)
  have h0_lt : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hlk_lt : ℓ ^ k < 2 * ℓ ^ k := by omega
  have hsub0 : ({0, ℓ ^ k} : Finset ℕ) ⊆ PSet ℓ k := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_PSet_iff]
    rcases hi with rfl | rfl <;> assumption
  have hsubU : U ⊆ PSet ℓ k := Finset.union_subset hsub0
    (Finset.union_subset (P1Part2_union_P3Part2_subset hℓ hℓ2 hk)
      (P1Part3_union_P3Part3_subset hℓ hℓ2 hk))
  have hdisj_U : Disjoint ({0, ℓ ^ k} : Finset ℕ) (A2 ∪ A3) := by
    rw [Finset.disjoint_left]
    intro i hi hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_union, P1Part2_union_P3Part2_iff hℓ hℓ2 hk,
      P1Part3_union_P3Part3_iff hℓ hℓ2 hk] at hA
    rcases hi with rfl | rfl <;> rcases hA with h | h <;> exact absurd rfl (by tauto)
  have hdisj_23 : Disjoint A2 A3 := disjoint_P23_P33 hℓ hℓ2 hk
  let f : ℕ → ℂ := fun i ↦
    if i = 0 then ZMod.stdAddChar (((ℓ ^ (k - 1) * (ℓ - 1) : ℕ) : ZMod p) * a)
    else if i = ℓ ^ k then ZMod.stdAddChar (-((ℓ ^ (k - 1) * (ℓ - 1) : ℕ) : ZMod p) * a)
    else if i ∈ A3 then ZMod.stdAddChar (-((ℓ ^ (k - 1) : ℕ) : ZMod p) * a)
    else if i ∈ A2 then ZMod.stdAddChar (((ℓ ^ (k - 1) : ℕ) : ZMod p) * a)
    else 1
  change (∑ i ∈ PSet ℓ k, f i) = _
  have h0ne : (0 : ℕ) ≠ ℓ ^ k := (Nat.pow_pos (n := k) hℓ.pos).ne'.symm
  rw [← Finset.sum_sdiff hsubU, Finset.sum_union hdisj_U, Finset.sum_pair h0ne,
    Finset.sum_union hdisj_23]
  have hsA2 : (∑ i ∈ A2, f i) =
      ((ℓ - 1 : ℕ) : ℂ) * ZMod.stdAddChar (((ℓ ^ (k - 1) : ℕ) : ZMod p) * a) := by
    have hcon : ∀ i ∈ A2, f i = ZMod.stdAddChar (((ℓ ^ (k - 1) : ℕ) : ZMod p) * a) := by
      intro i hi
      have hhi := (P1Part2_union_P3Part2_iff hℓ hℓ2 hk).mp hi
      have hn3 : i ∉ A3 := Finset.disjoint_left.mp hdisj_23 hi
      dsimp only [f]
      simp only [hhi.2.1, hhi.2.2.1, hn3, hi, ↓reduceIte]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, card_P1Part2_union_P3Part2 hℓ hℓ2 hk,
      nsmul_eq_mul]
  have hsA3 : (∑ i ∈ A3, f i) =
      ((ℓ - 1 : ℕ) : ℂ) * ZMod.stdAddChar (-((ℓ ^ (k - 1) : ℕ) : ZMod p) * a) := by
    have hcon : ∀ i ∈ A3, f i = ZMod.stdAddChar (-((ℓ ^ (k - 1) : ℕ) : ZMod p) * a) := by
      intro i hi
      have hhi := (P1Part3_union_P3Part3_iff hℓ hℓ2 hk).mp hi
      dsimp only [f]
      simp only [hhi.2.1, hhi.2.2.1, hi, ↓reduceIte]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, card_P1Part3_union_P3Part3 hℓ hℓ2 hk,
      nsmul_eq_mul]
  have hsR : (∑ i ∈ PSet ℓ k \ U, f i) = ((2 * ℓ ^ k - 2 * ℓ : ℕ) : ℂ) := by
    have hcon : ∀ i ∈ PSet ℓ k \ U, f i = 1 := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      have hn0 : i ≠ 0 := fun h ↦ hi.2 (Finset.mem_union_left _ (by simp [h]))
      have hnlk : i ≠ ℓ ^ k := fun h ↦ hi.2 (Finset.mem_union_left _ (by simp [h]))
      have hnA2 : i ∉ A2 := fun h ↦ hi.2 (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hnA3 : i ∉ A3 := fun h ↦ hi.2 (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      dsimp only [f]
      simp only [hn0, hnlk, hnA3, hnA2, ↓reduceIte]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const,
      card_sdiff_zero_lk_P1234 hℓ hℓ2 hk, nsmul_eq_mul, mul_one]
  rw [hsA2, hsA3, hsR]
  dsimp only [f]
  simp only [↓reduceIte, h0ne.symm]
  ring

/-- General shift invariance of $S_{2\ell^k}$: $S_{2\ell^k}(x \xi^i) = S_{2\ell^k}(x)$ for all
$x \in \mathbb{F}_q$ and $i \in \mathbb{N}$. -/
theorem xiSum_mul_xiElem_pow {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (x : Fq) (i : ℕ) :
    xiSum p ℓ k α (x * (xiElem p ℓ k α : Fq) ^ i) = xiSum p ℓ k α x := by
  have hp : p.Prime := Fact.out
  set M := 2 * ℓ ^ k
  have hMpos : 0 < M := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have : NeZero M := ⟨hMpos.ne'⟩
  have hξ_pow := xiElem_val_pow_two_mul_pow hp hp2 hℓ hℓ2 hpℓ hk hord hcard α
  rw [xiSum_def, xiSum_def]
  refine Finset.sum_bij (fun j _ ↦ (j + i) % M)
    (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hMpos))
    (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun r hr ↦ ?_) (fun j _ ↦ ?_)
  · rw [Finset.mem_range] at hj₁ hj₂
    have hz : (((j₁ + i : ℕ) : ZMod M)) = (((j₂ + i : ℕ) : ZMod M)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact h
    push_cast at hz
    have hjj : (j₁ : ZMod M) = (j₂ : ZMod M) := add_right_cancel hz
    rw [ZMod.natCast_eq_natCast_iff] at hjj
    rw [← Nat.mod_eq_of_lt hj₁, ← Nat.mod_eq_of_lt hj₂]
    exact hjj
  · rw [Finset.mem_range] at hr
    let j := (r + M - i % M) % M
    refine ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ hMpos), ?_⟩
    have hz : ((j + i : ℕ) : ZMod M) = (r : ZMod M) := by
      have him : i % M < M := Nat.mod_lt i hMpos
      have hle : i % M ≤ r + M := by omega
      push_cast [j]
      rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_mod]
      ring
    rw [ZMod.natCast_eq_natCast_iff] at hz
    rw [Nat.ModEq] at hz
    exact hz.trans (Nat.mod_eq_of_lt hr)
  · rw [mul_assoc, ← pow_add, add_comm i j, pow_eq_pow_mod hξ_pow]

/-- Shift invariance $S_{2\ell^k}(a \xi^i) = S_{2\ell^k}(a)$ for $a \in \mathbb{F}_p$ and
$i \in P$. -/
theorem xiSum_algebraMap_mul_xiElem_pow {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (a : ZMod p)
    {i : ℕ} (_hi : i ∈ PSet ℓ k) :
    xiSum p ℓ k α (algebraMap (ZMod p) Fq a * (xiElem p ℓ k α : Fq) ^ i) =
      xiSum p ℓ k α (algebraMap (ZMod p) Fq a) :=
  xiSum_mul_xiElem_pow hp2 hℓ hℓ2 hpℓ hk hord hcard (algebraMap (ZMod p) Fq a) i

/-- Sign-flip invariance of $S_{2\ell^k}$: $S_{2\ell^k}(-x) = S_{2\ell^k}(x)$ since
$-1 = \xi^{\ell^k}$. -/
theorem xiSum_neg_mul {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (x : Fq) :
    xiSum p ℓ k α ((-1 : Fq) * x) = xiSum p ℓ k α x := by
  rw [mul_comm (-1 : Fq) x, ← xiElem_pow_lk hp2 hℓ hℓ2 hpℓ hk hord hcard hα]
  exact xiSum_mul_xiElem_pow hp2 hℓ hℓ2 hpℓ hk hord hcard x (ℓ ^ k)

/-- Power-of-minus-one invariance $S_{2\ell^k}((-1)^m x) = S_{2\ell^k}(x)$. -/
theorem xiSum_neg_one_pow_mul {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (m : ℕ)
    (x : Fq) :
    xiSum p ℓ k α ((-1 : Fq) ^ m * x) = xiSum p ℓ k α x := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [h.neg_one_pow, xiSum_neg_mul hp2 hℓ hℓ2 hpℓ hk hord hcard hα x]

/-- Evaluation of $S_{2\ell^k}(a, b)$ for $a \in \mathbb{F}_q$ and $b \in \mathbb{F}_q^*$:
letting $c = (-1)^s a b^{-N}$ with $s = (\sqrt{q}+1)/(2\ell^k)$,
$S_{2\ell^k}(a, b) = \sqrt{q}\,\chi_e(c) - s\,S_{2\ell^k}(c)$. -/
theorem weilSum_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (a : Fq) {b : Fq} (hb : b ≠ 0) :
    weilSum p ℓ k a b =
      (p : ℂ) ^ eHalf ℓ k *
          AddChar.FiniteField.stdAddChar Fq ((-1 : Fq) ^ sParam p ℓ k * (a * b⁻¹ ^ expN p ℓ k)) -
        (sParam p ℓ k : ℂ) *
          xiSum p ℓ k α ((-1 : Fq) ^ sParam p ℓ k * (a * b⁻¹ ^ expN p ℓ k)) := by
  have hp : p.Prime := Fact.out
  let bu : Fqˣ := Units.mk0 b hb
  let c₀ : Fq := a * b⁻¹ ^ expN p ℓ k
  have hsubst : weilSum p ℓ k a b =
      ∑ x : Fqˣ, AddChar.FiniteField.stdAddChar Fq (c₀ * (x : Fq) ^ expN p ℓ k + (x : Fq)) := by
    rw [weilSum_def]
    refine Fintype.sum_bijective (fun x : Fqˣ ↦ bu * x)
      (Equiv.mulLeft bu).bijective _ _ fun x ↦ ?_
    have hval : ((bu * x : Fqˣ) : Fq) = b * (x : Fq) := by simp [bu]
    have hbb : b⁻¹ ^ expN p ℓ k * b ^ expN p ℓ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hb, one_pow]
    rw [hval, mul_pow]
    congr 1
    dsimp only [c₀]
    rw [mul_assoc a (b⁻¹ ^ expN p ℓ k), ← mul_assoc (b⁻¹ ^ expN p ℓ k) (b ^ expN p ℓ k), hbb,
      one_mul]
  let σ : Fq →+* Fq := iterateFrobenius Fq p (eHalf ℓ k)
  have hNatCard : Nat.card Fq = p ^ (eHalf ℓ k * 2) := by
    rw [Nat.card_eq_fintype_card, hcard, mul_comm, two_mul_eHalf hℓ hℓ2 hk]
  have hσ : FiniteField.IsQuadraticInvolution σ :=
    FiniteField.isQuadraticInvolution_iterateFrobenius hNatCard
  let K := σ.eqLocusField (RingHom.id Fq)
  let _ := Fintype.ofFinite K
  have hK_card : Nat.card K = p ^ eHalf ℓ k := by
    have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)
    rw [Nat.card_eq_fintype_card, hcard, ← two_mul_eHalf hℓ hℓ2 hk, mul_comm 2, pow_mul] at hsq
    exact (Nat.pow_left_injective two_ne_zero hsq).symm
  have hK_fcard : Fintype.card K = p ^ eHalf ℓ k := by
    rw [← Nat.card_eq_fintype_card]; exact hK_card
  have hr_gt : 1 < p ^ eHalf ℓ k := one_lt_pow₀ hp.one_lt (eHalf_pos hℓ hℓ2 hk).ne'
  have hy_pow : ∀ y : Kˣ, (Units.map K.subtype.toMonoidHom y) ^ (p ^ eHalf ℓ k - 1) = 1 := by
    intro y
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hy_coe : ((Units.map K.subtype.toMonoidHom y : Fqˣ) : Fq) = ((y : K) : Fq) := rfl
    rw [hy_coe]
    have hfix : σ ((y : K) : Fq) = ((y : K) : Fq) := (y : K).2
    rw [FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := σ), hK_card]
      at hfix
    have hmul : ((y : K) : Fq) ^ (p ^ eHalf ℓ k - 1) * ((y : K) : Fq) = 1 * ((y : K) : Fq) := by
      rw [← pow_succ, Nat.sub_add_cancel hr_gt.le, hfix, one_mul]
    exact mul_right_cancel₀ (Subtype.coe_ne_coe.mpr y.ne_zero) hmul
  have hord_α : orderOf α = (p ^ eHalf ℓ k + 1) * (p ^ eHalf ℓ k - 1) := by
    have h1 : Nat.card (Subgroup.zpowers α) = orderOf α := Nat.card_zpowers α
    have h2 : Nat.card (Subgroup.zpowers α) = Nat.card Fqˣ := by
      rw [hα]; exact Nat.card_congr (Equiv.Set.univ _)
    rw [← h1, h2, Nat.card_eq_fintype_card, Fintype.card_units, hcard,
      ← two_mul_eHalf hℓ hℓ2 hk, mul_comm 2, pow_mul]
    zify [hr_gt.le, Nat.one_le_pow 2 (p ^ eHalf ℓ k) (by positivity)]
    ring
  let φ : Fin (p ^ eHalf ℓ k + 1) × Kˣ → Fqˣ :=
    fun jy ↦ α ^ jy.1.1 * Units.map K.subtype.toMonoidHom jy.2
  have hinj : Function.Injective φ := by
    rintro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ heq
    have hpow : (φ (j₁, y₁)) ^ (p ^ eHalf ℓ k - 1) = (φ (j₂, y₂)) ^ (p ^ eHalf ℓ k - 1) := by
      rw [heq]
    simp only [φ, mul_pow, hy_pow, mul_one, ← pow_mul] at hpow
    have hrm : 0 < p ^ eHalf ℓ k - 1 := by omega
    have hj_eq : j₁.1 = j₂.1 := by
      apply Nat.eq_of_mul_eq_mul_right hrm
      refine pow_inj_on_lt_orderOf ?_ ?_ hpow
      · rw [hord_α]; exact Nat.mul_lt_mul_of_pos_right j₁.2 hrm
      · rw [hord_α]; exact Nat.mul_lt_mul_of_pos_right j₂.2 hrm
    have hj : j₁ = j₂ := Fin.ext hj_eq
    subst hj
    have hy_u : Units.map K.subtype.toMonoidHom y₁ = Units.map K.subtype.toMonoidHom y₂ :=
      mul_left_cancel heq
    exact Prod.ext rfl (Units.ext (Subtype.ext (congrArg Units.val hy_u)))
  have hcard_prod : Fintype.card (Fin (p ^ eHalf ℓ k + 1) × Kˣ) = Fintype.card Fqˣ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_units, Fintype.card_units,
      hK_fcard, hcard, ← two_mul_eHalf hℓ hℓ2 hk, mul_comm 2, pow_mul]
    zify [hr_gt.le, Nat.one_le_pow 2 (p ^ eHalf ℓ k) (by positivity)]
    ring
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_prod⟩
  have hinner : ∀ j : Fin (p ^ eHalf ℓ k + 1),
      (∑ y : Kˣ, AddChar.FiniteField.stdAddChar Fq
        (c₀ * (φ (j, y) : Fq) ^ expN p ℓ k + (φ (j, y) : Fq))) =
        AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j.1) *
          ((if σ.relTrace hσ.involutive ((α : Fq) ^ j.1) = 0 then (p ^ eHalf ℓ k : ℂ) else 0) -
            1) := by
    intro j
    have hterm : ∀ y : Kˣ,
        AddChar.FiniteField.stdAddChar Fq
          (c₀ * ((φ (j, y) : Fqˣ) : Fq) ^ expN p ℓ k +
            ((φ (j, y) : Fqˣ) : Fq)) =
          AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j.1) *
            AddChar.FiniteField.stdAddChar K
              ((y : K) * σ.relTrace hσ.involutive ((α : Fq) ^ j.1)) := by
      intro y
      have hy_exp : ((Units.map K.subtype.toMonoidHom y : Fqˣ) : Fq) ^ expN p ℓ k = 1 := by
        rw [expN_eq_sub_one_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord, pow_mul,
          ← Units.val_pow_eq_pow_val, hy_pow y, Units.val_one, one_pow]
      have hφ_val : ((φ (j, y) : Fqˣ) : Fq) = (α : Fq) ^ j.1 * ((y : K) : Fq) := by
        simp [φ, Units.val_pow_eq_pow_val]
      have hφ_exp : ((φ (j, y) : Fqˣ) : Fq) ^ expN p ℓ k =
          (xiElem p ℓ k α : Fq) ^ j.1 := by
        rw [hφ_val, mul_pow, (by simpa using hy_exp : ((y : K) : Fq) ^ expN p ℓ k = 1), mul_one,
          ← pow_mul, mul_comm j.1, pow_mul, ← xiElem_coe]
      rw [hφ_exp, hφ_val, AddChar.map_add_eq_mul]
      congr 1
      rw [← AddChar.FiniteField.traceLift_stdAddChar (K := K) (E := Fq), AddChar.traceLift_apply,
        mul_comm ((α : Fq) ^ j.1),
        show ((y : K) : Fq) * (α : Fq) ^ j.1 = (y : K) • (α : Fq) ^ j.1 from rfl,
        LinearMap.map_smul (Algebra.trace K Fq) (y : K) ((α : Fq) ^ j.1), smul_eq_mul,
        ← RingHom.relTrace_eq_algebraTrace hσ.involutive hσ.ne_id]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    set tj := σ.relTrace hσ.involutive ((α : Fq) ^ j.1)
    have hsum_full : (∑ y : K, AddChar.FiniteField.stdAddChar K (y * tj)) =
        if tj = 0 then (p ^ eHalf ℓ k : ℂ) else 0 := by
      rw [AddChar.sum_mulShift tj (AddChar.FiniteField.isPrimitive_stdAddChar K),
        ← Nat.card_eq_fintype_card, hK_card]
      split_ifs <;> simp
    have hsplit_K : (∑ y : Kˣ, AddChar.FiniteField.stdAddChar K ((y : K) * tj)) =
        (∑ y : K, AddChar.FiniteField.stdAddChar K (y * tj)) - 1 := by
      have h0 : (1 : ℂ) = AddChar.FiniteField.stdAddChar K ((0 : K) * tj) := by
        rw [zero_mul, AddChar.map_zero_eq_one]
      rw [h0, ← Finset.sum_erase_eq_sub (Finset.mem_univ (0 : K))]
      refine Finset.sum_bij (fun u _ ↦ (u : K))
        (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Units.ext h)
        (fun y hy ↦ ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit_K, hsum_full]
  let j₀ := ℓ ^ k * sParam p ℓ k
  have hj₀_double : 2 * j₀ = p ^ eHalf ℓ k + 1 := by
    dsimp [j₀]
    rw [← mul_assoc, two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord]
  have hj₀_mem : j₀ ∈ range (p ^ eHalf ℓ k + 1) := by
    rw [Finset.mem_range, ← hj₀_double]
    have hpos := Nat.mul_pos (Nat.pow_pos hℓ.pos (n := k)) (sParam_pos hp hp2 hℓ hℓ2 hpℓ hk hord)
    omega
  have htr_iff : ∀ j ∈ range (p ^ eHalf ℓ k + 1),
      σ.relTrace hσ.involutive ((α : Fq) ^ j) = 0 ↔ j = j₀ := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hcoe : σ.relTrace hσ.involutive ((α : Fq) ^ j) = 0 ↔
        (α : Fq) ^ j + ((α : Fq) ^ j) ^ (p ^ eHalf ℓ k) = 0 := by
      rw [← Subtype.coe_inj, RingHom.coe_relTrace_apply, ZeroMemClass.coe_zero,
        FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := σ), hK_card]
    have hpow_eq : ((α : Fq) ^ j) ^ (p ^ eHalf ℓ k) =
        (α : Fq) ^ j * (α : Fq) ^ (j * (p ^ eHalf ℓ k - 1)) := by
      rw [← pow_mul, ← pow_add, ← mul_one_add, add_comm 1, Nat.sub_add_cancel hr_gt.le]
    have hm1_iff : (α : Fq) ^ j + ((α : Fq) ^ j) ^ (p ^ eHalf ℓ k) = 0 ↔
        (α : Fq) ^ (j * (p ^ eHalf ℓ k - 1)) = -1 := by
      rw [hpow_eq, show (α : Fq) ^ j + (α : Fq) ^ j * (α : Fq) ^ (j * (p ^ eHalf ℓ k - 1)) =
          (α : Fq) ^ j * (1 + (α : Fq) ^ (j * (p ^ eHalf ℓ k - 1))) by ring, mul_eq_zero]
      simp only [pow_ne_zero j α.ne_zero, false_or]
      constructor <;> intro h <;> linear_combination h
    rw [hcoe, hm1_iff]
    have hm1_ne1 : (-1 : Fq) ≠ 1 := by
      intro h
      have h2 : ((2 : ℕ) : Fq) = 0 := by
        simpa [Nat.cast_ofNat] using (by linear_combination -h : (2 : Fq) = 0)
      rw [CharP.cast_eq_zero_iff Fq p 2] at h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    have hpow_j₀ : (α : Fq) ^ (j₀ * (p ^ eHalf ℓ k - 1)) = -1 := by
      have hord_dvd : 2 * (j₀ * (p ^ eHalf ℓ k - 1)) = orderOf α := by
        rw [hord_α, ← mul_assoc, hj₀_double]
      have hsq : ((α : Fq) ^ (j₀ * (p ^ eHalf ℓ k - 1))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm _ 2, hord_dvd, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
          Units.val_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exfalso
        have hu1 : α ^ (j₀ * (p ^ eHalf ℓ k - 1)) = 1 :=
          Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)
        have hdvd := orderOf_dvd_of_pow_eq_one hu1
        rw [← hord_dvd] at hdvd
        have hpos : 0 < j₀ * (p ^ eHalf ℓ k - 1) :=
          Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hℓ.pos)
            (sParam_pos hp hp2 hℓ hℓ2 hpℓ hk hord)) (by omega)
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · exact hm1
    constructor
    · intro h
      have hsq : α ^ (2 * j * (p ^ eHalf ℓ k - 1)) = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, mul_assoc 2, mul_comm 2, pow_mul, h,
          neg_one_sq]
      have hdvd := orderOf_dvd_of_pow_eq_one hsq
      rw [hord_α] at hdvd
      have hdvd' : p ^ eHalf ℓ k + 1 ∣ 2 * j :=
        Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < p ^ eHalf ℓ k - 1) hdvd
      obtain ⟨m, hm⟩ := hdvd'
      have hm_ne0 : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hm
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [zero_mul, pow_zero] at h
        exact hm1_ne1 h.symm
      have hm_lt : m < 2 := by
        by_contra! hm2
        have h1 : (p ^ eHalf ℓ k + 1) * 2 ≤ (p ^ eHalf ℓ k + 1) * m :=
          Nat.mul_le_mul_left (p ^ eHalf ℓ k + 1) hm2
        rw [← hm] at h1
        omega
      have : m = 1 := by omega
      subst this
      rw [mul_one, ← hj₀_double] at hm
      omega
    · rintro rfl
      exact hpow_j₀
  have hsplit_sum : (∑ j ∈ range (p ^ eHalf ℓ k + 1),
        AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j) *
          ((if σ.relTrace hσ.involutive ((α : Fq) ^ j) = 0 then (p ^ eHalf ℓ k : ℂ) else 0) -
            1)) =
      (p : ℂ) ^ eHalf ℓ k * AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j₀) -
        ∑ j ∈ range (p ^ eHalf ℓ k + 1),
          AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j) := by
    have h1 : ∀ j ∈ range (p ^ eHalf ℓ k + 1),
        AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j) *
          ((if σ.relTrace hσ.involutive ((α : Fq) ^ j) = 0 then (p ^ eHalf ℓ k : ℂ) else 0) -
            1) =
        (if j = j₀ then
          (p : ℂ) ^ eHalf ℓ k * AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j)
        else 0) - AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j) := by
      intro j hj
      by_cases hj0 : j = j₀
      · subst hj0
        have htr := (htr_iff j₀ hj).mpr rfl
        simp only [htr, ↓reduceIte]
        ring
      · have htr := mt (htr_iff j hj).mp hj0
        simp only [hj0, htr, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [hj₀_mem, ↓reduceIte]
  have hfirst : c₀ * (xiElem p ℓ k α : Fq) ^ j₀ =
      (-1 : Fq) ^ sParam p ℓ k * (a * b⁻¹ ^ expN p ℓ k) := by
    dsimp [j₀]
    rw [pow_mul, xiElem_pow_lk hp2 hℓ hℓ2 hpℓ hk hord hcard hα, mul_comm c₀]
  have hξ_pow := xiElem_val_pow_two_mul_pow hp hp2 hℓ hℓ2 hpℓ hk hord hcard α
  have hsecond : (∑ j ∈ range (p ^ eHalf ℓ k + 1),
        AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j)) =
      (sParam p ℓ k : ℂ) * xiSum p ℓ k α c₀ := by
    rw [← two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord,
      sum_range_mul_pow (AddChar.FiniteField.stdAddChar Fq)
        (Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)) _ hξ_pow c₀ (sParam p ℓ k),
      ← xiSum_def]
  rw [hsubst, ← Fintype.sum_bijective φ hbij _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
      AddChar.FiniteField.stdAddChar Fq (c₀ * (xiElem p ℓ k α : Fq) ^ j) *
        ((if σ.relTrace hσ.involutive ((α : Fq) ^ j) = 0 then (p ^ eHalf ℓ k : ℂ) else 0) -
          1)),
    hsplit_sum, hfirst, hsecond,
    ← xiSum_neg_one_pow_mul hp2 hℓ hℓ2 hpℓ hk hord hcard hα (sParam p ℓ k) c₀]

/-- Evaluation of $S_{2\ell^k}(a, b)$ for $b \in \mathbb{F}_q^*$ when
$s = (p^{e/2} + 1)/(2\ell^k)$ is even. -/
theorem weilSum_ne_zero_of_even_sParam {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (hs : Even (sParam p ℓ k)) (a : Fq)
    {b : Fq} (hb : b ≠ 0) :
    weilSum p ℓ k a b =
      (p : ℂ) ^ eHalf ℓ k * AddChar.FiniteField.stdAddChar Fq (a * b⁻¹ ^ expN p ℓ k) -
        (sParam p ℓ k : ℂ) * xiSum p ℓ k α (a * b⁻¹ ^ expN p ℓ k) := by
  rw [weilSum_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα a hb, hs.neg_one_pow, one_mul]

/-- Square-root division form of $S_{2\ell^k}(a, b)$ for $b \in \mathbb{F}_q^*$:
$S_{2\ell^k}(a, b) = \sqrt{q}\,\chi_e(c) - \frac{\sqrt{q}+1}{2\ell^k}\,S_{2\ell^k}(c)$
with $c = (-1)^s a b^{-N}$. -/
theorem weilSum_ne_zero_sqrt {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (a : Fq) {b : Fq} (hb : b ≠ 0) :
    weilSum p ℓ k a b =
      (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) *
          AddChar.FiniteField.stdAddChar Fq ((-1 : Fq) ^ sParam p ℓ k * (a * b⁻¹ ^ expN p ℓ k)) -
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k)) *
          xiSum p ℓ k α ((-1 : Fq) ^ sParam p ℓ k * (a * b⁻¹ ^ expN p ℓ k)) := by
  rw [weilSum_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα a hb, ← real_sqrt_pow_eTot hℓ hℓ2 hk,
    sParam_eq_sqrt_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord]

/-- Square-root division form of $S_{2\ell^k}(a, b)$ for $b \in \mathbb{F}_q^*$ when
$s = (p^{e/2} + 1)/(2\ell^k)$ is even. -/
theorem weilSum_ne_zero_of_even_sParam_sqrt {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (hs : Even (sParam p ℓ k)) (a : Fq)
    {b : Fq} (hb : b ≠ 0) :
    weilSum p ℓ k a b =
      (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) *
          AddChar.FiniteField.stdAddChar Fq (a * b⁻¹ ^ expN p ℓ k) -
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k)) *
          xiSum p ℓ k α (a * b⁻¹ ^ expN p ℓ k) := by
  rw [weilSum_ne_zero_sqrt hp2 hℓ hℓ2 hpℓ hk hord hcard hα a hb, hs.neg_one_pow, one_mul]

/-- Scaling invariance $S_{2\ell^k}(a, y b) = S_{2\ell^k}(a, b)$ for $y \in \mathbb{F}_p^*$. -/
theorem weilSum_zmod_smul_right {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (a b : Fq) {y : ZMod p} (hy : y ≠ 0) :
    weilSum p ℓ k a (algebraMap (ZMod p) Fq y * b) = weilSum p ℓ k a b := by
  have hp : p.Prime := Fact.out
  have hy_inj : algebraMap (ZMod p) Fq y ≠ 0 := by
    rwa [map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective]
  let yu : Fqˣ := Units.mk0 (algebraMap (ZMod p) Fq y) hy_inj
  have hyu : (yu : Fq) = algebraMap (ZMod p) Fq y := rfl
  have hy_pow : (yu : Fq) ^ expN p ℓ k = 1 := by
    obtain ⟨m, hm⟩ := p_sub_one_dvd_expN hp hp2 hℓ hℓ2 hpℓ hk hord
    have hy1 : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy
    have hfq1 : (yu : Fq) ^ (p - 1) = 1 := by rw [hyu, ← map_pow, hy1, map_one]
    rw [hm, pow_mul, hfq1, one_pow]
  rw [weilSum_def, weilSum_def]
  refine Fintype.sum_bijective (fun x : Fqˣ ↦ yu * x) (Equiv.mulLeft yu).bijective _ _
    fun x ↦ ?_
  have hval : ((yu * x : Fqˣ) : Fq) = (yu : Fq) * (x : Fq) := by simp
  rw [hval, mul_pow, hy_pow, one_mul, ← hyu, mul_assoc (yu : Fq) b, mul_left_comm (yu : Fq) b]

end WeilSumIdentities

end Papers.arxiv_2510_25578

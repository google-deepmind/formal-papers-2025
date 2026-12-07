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

public import Papers.arxiv_2510_25578.Partitions

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.RootTrace
import Papers.arxiv_2510_25578.WeilSumIdentities
import Papers.arxiv_2510_25578.WSums

/-!
# Defining-Set Cardinality and Zero-Coordinate Counts for `D_u` (Lemmas `Le8` and `EQ12`)

Formalizes Section 3 (`Le8`, Eqs. `EQ5`–`EQ7`, and `EQ12(a)–(b)`) of
`main.tex` for
$D_u = \{(x, y) \in \mathbb{F}_q^2 \setminus \{(0, 0)\} : \mathrm{Tr}_1^e(x + y^N) = u\}$ and
$N_{\gamma, \delta}^{(1)} = |\{(x, y) \in D_u : \mathrm{Tr}_1^e(\gamma x + \delta y) = 0\}|$.

## Main declarations

* `two_le_eTot`, `two_le_two_mul_eTot`, `card_definingSetD1`, `card_definingSetD1_of_ord`,
  `definingSetD1_card_pos`, `definingSetD1_card_pos_of_ord`: Lemma `Le8` (`|D_u|`).
* `countCodewordZero1_eq_of_not_mem_zmod`, `countCodewordZero1_eq_of_zero_or_not_mem`,
  `countCodewordZero1_eq_zmod_wSum`: character-orthogonality reductions (`EQ6`–`EQ7`).
* `countCodewordZero1_zero`, `countCodewordZero1_zero_nat`, `countCodewordZero1_zero_int`,
  `countCodewordZero1_zero_div`: Lemma `EQ12(a)` ($u = 0$).
* `countCodewordZero1_ne_zero_delta_zero`, `countCodewordZero1_ne_zero_delta_zero_div`,
  `countCodewordZero1_ne_zero_delta_ne_zero`, `countCodewordZero1_ne_zero_delta_ne_zero_nat`,
  `countCodewordZero1_ne_zero_delta_ne_zero_div`, `countCodewordZero1_ne_zero`,
  `countCodewordZero1_ne_zero_nat`, `countCodewordZero1_ne_zero_int`,
  `countCodewordZero1_ne_zero_div`, and `*_of_even_sParam`: Lemma `EQ12(b)` ($u \neq 0$).

## Source correspondence & formalization notes

* `main.tex` §3: Lemma 9 (L604–623),
  Eqs. `EQ5`–`EQ7` (L625–627, L725–756), Lemma 10 (L632–722, L757–779).
* In `EQ12(b)` ($u, \delta \neq 0$), conditions depend on $u' = (-1)^s u$ where
  $s = (p^{e/2} + 1)/(2\ell^k)$, swapping `(ii) ↔ (iii)`, `(iv) ↔ (v)`, `(vi) ↔ (vii)` for
  odd $s$.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Exponent Lower Bounds and Character-Orthogonality Helpers -/

section Helpers

/-- For odd prime $\ell$ and $k > 0$, $2 \le e = \phi(\ell^k)$. -/
theorem two_le_eTot {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) : 2 ≤ eTot ℓ k := by
  obtain ⟨m, hm⟩ := even_eTot hℓ hℓ2 hk; have hpos := eTot_pos hℓ hk; omega

/-- Whenever $0 < e = \phi(\ell^k)$, $2 \le 2 e$. -/
theorem two_le_two_mul_eTot {ℓ k : ℕ} (he : 0 < eTot ℓ k) : 2 ≤ 2 * eTot ℓ k := by omega

private lemma eTot_pos_of_card {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) : 0 < eTot ℓ k := by
  rw [← finrank_zmod_eq_eTot (p := p) hcard]; exact Module.finrank_pos

private lemma pow_pred_eq_mul_local {ℓ k : ℕ} (hk : 0 < k) : ℓ ^ k = ℓ * ℓ ^ (k - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

private lemma nat_eq_sub_of_complex {c a b : ℕ} (h : (c : ℂ) = (a : ℂ) - (b : ℂ)) :
    c = a - b := by
  have h2 : c + b = a := Nat.cast_injective (R := ℂ) (by push_cast; linear_combination h)
  omega

private lemma pow_eTot_sub_one_complex (p ℓ k : ℕ) (he : 2 ≤ eTot ℓ k) :
    (p : ℂ) ^ (eTot ℓ k - 1) = (p : ℂ) ^ (eTot ℓ k - 2) * (p : ℂ) := by
  rw [← pow_succ]; congr 1; omega

private lemma two_mul_pow_mul_expN_complex {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (2 : ℂ) * (ℓ : ℂ) ^ k * (expN p ℓ k : ℂ) = (p : ℂ) ^ eTot ℓ k - 1 := by
  have h1 := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  exact_mod_cast (by rw [h1, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; push_cast; rfl :
    ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℂ) = (p : ℂ) ^ eTot ℓ k - 1)

private lemma sum_zmod_stdAddChar_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (∑ z : ZMod p, ZMod.stdAddChar (z * a)) = if a = 0 then (p : ℂ) else 0 := by
  simpa [ZMod.card] using AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p)

private lemma sum_erase_zero_zmod_stdAddChar_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (∑ z ∈ univ.erase (0 : ZMod p), ZMod.stdAddChar (c * z)) =
      if c = 0 then ((p - 1 : ℕ) : ℂ) else -1 := by
  split_ifs with hc
  · subst hc; simp only [zero_mul, AddChar.map_zero_eq_one, sum_const, ZMod.card,
      card_erase_of_mem (mem_univ (0 : ZMod p)), card_univ, nsmul_eq_mul, mul_one]
  · simp_rw [mul_comm c]
    exact AddChar.sum_mulShift_erase_zero_of_ne_zero (ZMod.isPrimitive_stdAddChar p) hc

private lemma sum_fq_zmod_stdAddChar_mul_trace {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [instA : Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {z : ZMod p} (hz : z ≠ 0) (c : Fq) :
    (∑ x : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (c * x))) =
      if c = 0 then (p : ℂ) ^ eTot ℓ k else 0 := by
  have _ : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hsub : ZMod.algebra Fq p = instA := Subsingleton.elim _ _; cases hsub
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  have hz_inj : algebraMap (ZMod p) Fq z ≠ 0 := by
    rwa [map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective]
  have hterm (x : Fq) : ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (c * x)) =
      FiniteField.traceAddChar p Fq ((algebraMap (ZMod p) Fq z * c) * x) := by
    rw [FiniteField.traceAddChar_apply, ← smul_eq_mul z, ← LinearMap.map_smul, Algebra.smul_def,
      mul_assoc]
  simp_rw [hterm, FiniteField.sum_traceAddChar_mul p, hcard, mul_eq_zero, hz_inj, false_or]
  push_cast; rfl

end Helpers

/-! ### 2. Lemma `Le8`: Cardinality of `definingSetD1` -/

section LemmaLe8

/-- Lemma `Le8`: $|D_u| = p^{2e - 1} - 1$ if $u = 0$, and $p^{2e - 1}$ if $u \neq 0$. -/
theorem card_definingSetD1 {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hN : 0 < expN p ℓ k) (u : ZMod p) :
    (definingSetD1 p ℓ k (Fq := Fq) u).card =
      if u = 0 then p ^ (2 * eTot ℓ k - 1) - 1 else p ^ (2 * eTot ℓ k - 1) := by
  have hp : p.Prime := Fact.out
  have he : 0 < eTot ℓ k := eTot_pos_of_card hcard
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let tr (xy : Fq × Fq) := Algebra.trace (ZMod p) Fq (xy.1 + xy.2 ^ expN p ℓ k)
  let f : Fq × Fq → ℂ := fun xy ↦ ∑ z : ZMod p, ZMod.stdAddChar (z * (tr xy - u))
  have hf_val (xy : Fq × Fq) : f xy = if tr xy = u then (p : ℂ) else 0 := by
    dsimp only [f]; rw [sum_zmod_stdAddChar_mul]; simp only [sub_eq_zero]
  have hcard_mul : (p : ℂ) * ((definingSetD1 p ℓ k (Fq := Fq) u).card : ℂ) =
      (∑ xy : Fq × Fq, f xy) - f (0, 0) := by
    rw [definingSetD1_def, card_filter, Nat.cast_sum, mul_sum,
      ← sum_erase_eq_sub (mem_univ (0, 0))]
    refine sum_congr rfl fun xy _ ↦ ?_; rw [hf_val]; split_ifs <;> simp
  have hf00 : f (0, 0) = if u = 0 then (p : ℂ) else 0 := by
    rw [hf_val]; simp [tr, zero_pow hN.ne', eq_comm]
  have hfull : (∑ xy : Fq × Fq, f xy) = (p : ℂ) ^ (2 * eTot ℓ k) := by
    dsimp only [f]; rw [sum_comm, ← add_sum_erase univ _ (mem_univ (0 : ZMod p))]
    have hz0 : (∑ xy : Fq × Fq, ZMod.stdAddChar ((0 : ZMod p) * (tr xy - u))) =
        (p : ℂ) ^ (2 * eTot ℓ k) := by simp [hcard, two_mul, pow_add]
    rw [hz0, sum_eq_zero, add_zero]
    intro z hz; have hz' : z ≠ 0 := (mem_erase.mp hz).1
    have hinner (x : Fq) : (∑ y : Fq, ZMod.stdAddChar (z * (tr (x, y) - u))) =
        ZMod.stdAddChar (-u * z) * ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (1 * x)) *
          ∑ y : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (y ^ expN p ℓ k)) := by
      rw [mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
      dsimp only [tr]; rw [map_add, mul_sub, mul_add, one_mul, ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul]; congr 1; ring
    rw [Fintype.sum_prod_type]; simp_rw [hinner, ← sum_mul, ← mul_sum]
    rw [sum_fq_zmod_stdAddChar_mul_trace hcard hz' (1 : Fq)]; simp
  have hpow_split : (p : ℂ) ^ (2 * eTot ℓ k) = (p : ℂ) * (p : ℂ) ^ (2 * eTot ℓ k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hfull, hf00, hpow_split] at hcard_mul
  by_cases hu : u = 0
  · subst hu; simp only [↓reduceIte] at hcard_mul ⊢
    exact nat_eq_sub_of_complex (by
      push_cast; exact mul_left_cancel₀ hpC (by linear_combination hcard_mul))
  · simp only [hu, ↓reduceIte] at hcard_mul ⊢
    exact Nat.cast_injective (R := ℂ) (by
      push_cast; exact mul_left_cancel₀ hpC (by linear_combination hcard_mul))

/-- Lemma `Le8` under the standing primitive-root hypotheses. -/
theorem card_definingSetD1_of_ord {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) (u : ZMod p) :
    (definingSetD1 p ℓ k (Fq := Fq) u).card =
      if u = 0 then p ^ (2 * eTot ℓ k - 1) - 1 else p ^ (2 * eTot ℓ k - 1) :=
  card_definingSetD1 hcard (expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord) u

/-- Strict positivity $|D_u| > 0$ under $0 < N$. -/
theorem definingSetD1_card_pos {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (hN : 0 < expN p ℓ k) (u : ZMod p) :
    0 < (definingSetD1 p ℓ k (Fq := Fq) u).card := by
  have hp : p.Prime := Fact.out; have he : 0 < eTot ℓ k := eTot_pos_of_card hcard
  have hpow : 1 < p ^ (2 * eTot ℓ k - 1) := one_lt_pow₀ hp.one_lt (by omega)
  rw [card_definingSetD1 hcard hN]; split_ifs <;> omega

/-- Strict positivity $|D_u| > 0$ under the standing primitive-root hypotheses. -/
theorem definingSetD1_card_pos_of_ord {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) (u : ZMod p) :
    0 < (definingSetD1 p ℓ k (Fq := Fq) u).card :=
  definingSetD1_card_pos hcard (expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord) u

end LemmaLe8

/-! ### 3. Shared Character-Sum Reductions (`EQ5`, `EQ6`, `EQ7`) -/

section SharedCounts

private lemma countCodewordZero1_mul_sq_eq {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) (hN : 0 < expN p ℓ k) (u : ZMod p)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    (p : ℂ) ^ 2 * (countCodewordZero1 p ℓ k u γ δ : ℂ) =
      (p : ℂ) ^ (2 * eTot ℓ k) - (if u = 0 then (p : ℂ) ^ 2 else 0) +
        ∑ z ∈ univ.erase (0 : ZMod p), ∑ v ∈ univ.erase (0 : ZMod p),
          ZMod.stdAddChar (-u * z) *
            (if 1 + algebraMap (ZMod p) Fq v * γ = 0 then (p : ℂ) ^ eTot ℓ k else 0) *
            (∑ y : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq
              (y ^ expN p ℓ k + algebraMap (ZMod p) Fq v * δ * y))) := by
  let tr1 (xy : Fq × Fq) := Algebra.trace (ZMod p) Fq (xy.1 + xy.2 ^ expN p ℓ k)
  let tr2 (xy : Fq × Fq) := Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2)
  let T : ZMod p → ZMod p → ℂ := fun z v ↦ ZMod.stdAddChar (-u * z) *
    (if 1 + algebraMap (ZMod p) Fq v * γ = 0 then (p : ℂ) ^ eTot ℓ k else 0) *
    (∑ y : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq
      (y ^ expN p ℓ k + algebraMap (ZMod p) Fq v * δ * y)))
  let f : Fq × Fq → ℂ := fun xy ↦
    (∑ z : ZMod p, ZMod.stdAddChar (z * (tr1 xy - u))) *
      (∑ w : ZMod p, ZMod.stdAddChar (w * tr2 xy))
  have hf_val (xy : Fq × Fq) : f xy = if tr1 xy = u ∧ tr2 xy = 0 then (p : ℂ) ^ 2 else 0 := by
    dsimp only [f]; rw [sum_zmod_stdAddChar_mul, sum_zmod_stdAddChar_mul]; simp only [sub_eq_zero]
    by_cases h1 : tr1 xy = u <;> by_cases h2 : tr2 xy = 0 <;> simp [h1, h2, sq]
  have hcount : (p : ℂ) ^ 2 * (countCodewordZero1 p ℓ k u γ δ : ℂ) =
      (∑ xy : Fq × Fq, f xy) - f (0, 0) := by
    rw [countCodewordZero1_def, definingSetD1_def, filter_filter, card_filter,
      Nat.cast_sum, mul_sum, ← sum_erase_eq_sub (mem_univ (0, 0))]
    exact sum_congr rfl fun xy _ ↦ by rw [hf_val]; split_ifs <;> simp
  have hf00 : f (0, 0) = if u = 0 then (p : ℂ) ^ 2 else 0 := by
    rw [hf_val]; simp [tr1, tr2, zero_pow hN.ne', eq_comm]
  let G : ZMod p → ZMod p → ℂ := fun z w ↦
    ∑ xy : Fq × Fq, ZMod.stdAddChar (z * (tr1 xy - u) + w * tr2 xy)
  have hswap : (∑ xy : Fq × Fq, f xy) = ∑ z : ZMod p, ∑ w : ZMod p, G z w := by
    have hf_prod (xy : Fq × Fq) : f xy =
        ∑ z : ZMod p, ∑ w : ZMod p, ZMod.stdAddChar (z * (tr1 xy - u) + w * tr2 xy) := by
      dsimp only [f]; simp_rw [sum_mul, mul_sum, ← AddChar.map_add_eq_mul]
    simp_rw [hf_prod]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
  have hG00 : G 0 0 = (p : ℂ) ^ (2 * eTot ℓ k) := by
    dsimp only [G]; simp [hcard, two_mul, pow_add]
  have hG0w (w : ZMod p) (hw : w ∈ univ.erase (0 : ZMod p)) : G 0 w = 0 := by
    have hw' : w ≠ 0 := (mem_erase.mp hw).1
    have hfac : G 0 w = (∑ x : Fq, ZMod.stdAddChar (w * Algebra.trace (ZMod p) Fq (γ * x))) *
        (∑ y : Fq, ZMod.stdAddChar (w * Algebra.trace (ZMod p) Fq (δ * y))) := by
      dsimp only [G, tr2]; rw [Fintype.sum_prod_type]
      simp_rw [zero_mul, zero_add, map_add, mul_add, AddChar.map_add_eq_mul, ← mul_sum,
        ← sum_mul]
    rw [hfac, sum_fq_zmod_stdAddChar_mul_trace hcard hw' γ,
      sum_fq_zmod_stdAddChar_mul_trace hcard hw' δ]
    rcases (by by_contra! h0; exact hgd (Prod.ext h0.1 h0.2) : γ ≠ 0 ∨ δ ≠ 0) with h | h <;>
      simp [h]
  have hGz0 (z : ZMod p) (hz : z ∈ univ.erase (0 : ZMod p)) : G z 0 = 0 := by
    have hz' : z ≠ 0 := (mem_erase.mp hz).1
    have hinner (x : Fq) : (∑ y : Fq, ZMod.stdAddChar (z * (tr1 (x, y) - u) + 0 * tr2 (x, y))) =
        ZMod.stdAddChar (-u * z) * ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (1 * x)) *
          (∑ y : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (y ^ expN p ℓ k))) := by
      rw [mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
      dsimp only [tr1]; rw [zero_mul, add_zero, map_add, mul_sub, mul_add, one_mul,
        ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    dsimp only [G]; rw [Fintype.sum_prod_type]; simp_rw [hinner, ← sum_mul, ← mul_sum]
    rw [sum_fq_zmod_stdAddChar_mul_trace hcard hz' (1 : Fq)]; simp
  have hGzw (z : ZMod p) (hz : z ∈ univ.erase (0 : ZMod p)) :
      (∑ w ∈ univ.erase (0 : ZMod p), G z w) = ∑ v ∈ univ.erase (0 : ZMod p), T z v := by
    have hz' : z ≠ 0 := (mem_erase.mp hz).1
    refine (sum_bij (fun v _ ↦ z * v)
      (fun v hv ↦ mem_erase.mpr ⟨mul_ne_zero hz' (mem_erase.mp hv).1, mem_univ _⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hz' h)
      (fun w hw ↦ ⟨z⁻¹ * w, mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hz') (mem_erase.mp hw).1,
        mem_univ _⟩, by rw [← mul_assoc, mul_inv_cancel₀ hz', one_mul]⟩) (fun v _ ↦ ?_)).symm
    dsimp only [G, T]; rw [Fintype.sum_prod_type]
    have hinner (x : Fq) : (∑ y : Fq, ZMod.stdAddChar
        (z * (tr1 (x, y) - u) + (z * v) * tr2 (x, y))) =
        ZMod.stdAddChar (-u * z) * ZMod.stdAddChar
          (z * Algebra.trace (ZMod p) Fq ((1 + algebraMap (ZMod p) Fq v * γ) * x)) *
          (∑ y : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq
            (y ^ expN p ℓ k + algebraMap (ZMod p) Fq v * δ * y))) := by
      rw [mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1
      dsimp only [tr1, tr2]; simp only [add_mul (1 : Fq), one_mul, map_add, ← Algebra.smul_def,
        smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]; ring
    simp_rw [hinner, ← sum_mul, ← mul_sum]
    rw [← sum_fq_zmod_stdAddChar_mul_trace hcard hz' (1 + algebraMap (ZMod p) Fq v * γ)]
  have hsum_split : (∑ z : ZMod p, ∑ w : ZMod p, G z w) = (p : ℂ) ^ (2 * eTot ℓ k) +
      ∑ z ∈ univ.erase (0 : ZMod p), ∑ v ∈ univ.erase (0 : ZMod p), T z v := by
    rw [← add_sum_erase univ _ (mem_univ (0 : ZMod p)),
      ← add_sum_erase univ (G 0) (mem_univ (0 : ZMod p)), hG00, sum_eq_zero hG0w, add_zero]
    exact congrArg _ (sum_congr rfl fun z hz ↦ by
      rw [← add_sum_erase univ (G z) (mem_univ (0 : ZMod p)), hGz0 z hz, zero_add, hGzw z hz])
  change _ = _ + ∑ z ∈ univ.erase (0 : ZMod p), ∑ v ∈ univ.erase (0 : ZMod p), T z v
  rw [hcount, hswap, hsum_split, hf00]; ring

/-- Eqs. `EQ6`–`EQ7` for $\gamma \notin \mathbb{F}_p^*$ (i.e. $\gamma = 0$ or
$\gamma \notin \mathbb{F}_p$): when $(\gamma, \delta) \neq (0, 0)$ and $N > 0$,
$N_{\gamma, \delta}^{(1)} = p^{2e - 2} - 1$ for $u = 0$ and $p^{2e - 2}$ for $u \neq 0$. -/
theorem countCodewordZero1_eq_of_not_mem_zmod {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) (hN : 0 < expN p ℓ k) (u : ZMod p)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0))
    (hγ : ¬ ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) :
    countCodewordZero1 p ℓ k u γ δ =
      if u = 0 then p ^ (2 * eTot ℓ k - 2) - 1 else p ^ (2 * eTot ℓ k - 2) := by
  have hp : p.Prime := Fact.out
  have he2 : 2 ≤ 2 * eTot ℓ k := two_le_two_mul_eTot (eTot_pos_of_card hcard)
  have hp2C : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hmul := countCodewordZero1_mul_sq_eq hcard hN u hgd
  have hvan : ∀ v ∈ univ.erase (0 : ZMod p), 1 + algebraMap (ZMod p) Fq v * γ ≠ 0 := by
    intro v hv h0; have hv' : v ≠ 0 := (mem_erase.mp hv).1
    apply hγ; refine ⟨-v⁻¹, neg_ne_zero.mpr (inv_ne_zero hv'), ?_⟩
    have hv_fq : algebraMap (ZMod p) Fq v ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hv'
    rw [map_neg, map_inv₀]
    exact eq_of_sub_eq_zero (by field_simp [hv_fq]; linear_combination -h0)
  have hpow : (p : ℂ) ^ (2 * eTot ℓ k) = (p : ℂ) ^ 2 * (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
    rw [← pow_add, Nat.add_sub_cancel' he2]
  rw [sum_eq_zero (fun _ _ ↦ sum_eq_zero fun v hv ↦ by simp [hvan v hv]),
    add_zero, hpow] at hmul
  by_cases hu : u = 0
  · subst hu; simp only [↓reduceIte] at hmul ⊢
    exact nat_eq_sub_of_complex (by
      push_cast; exact mul_left_cancel₀ hp2C (by linear_combination hmul))
  · simp only [hu, ↓reduceIte] at hmul ⊢
    exact Nat.cast_injective (R := ℂ) (by
      push_cast; exact mul_left_cancel₀ hp2C (by linear_combination hmul))

/-- Corollary of `countCodewordZero1_eq_of_not_mem_zmod` stated with
$\gamma = 0 \lor \gamma \notin \mathbb{F}_p$. -/
theorem countCodewordZero1_eq_of_zero_or_not_mem {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) (hN : 0 < expN p ℓ k) (u : ZMod p)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0))
    (hγ : γ = 0 ∨ ¬ ∃ g : ZMod p, algebraMap (ZMod p) Fq g = γ) :
    countCodewordZero1 p ℓ k u γ δ =
      if u = 0 then p ^ (2 * eTot ℓ k - 2) - 1 else p ^ (2 * eTot ℓ k - 2) := by
  refine countCodewordZero1_eq_of_not_mem_zmod hcard hN u hgd ?_
  rintro ⟨g, hg, rfl⟩; rcases hγ with h0 | hn
  · exact hg ((map_eq_zero_iff _ (algebraMap (ZMod p) Fq).injective).mp h0)
  · exact hn ⟨g, rfl⟩

/-- Shared reduction (`EQ6`–`EQ7`) for $\gamma \in \mathbb{F}_p^*$: expresses
$N_{\gamma, \delta}^{(1)}$ in terms of $w(u, \delta)$. -/
theorem countCodewordZero1_eq_zmod_wSum {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) (u : ZMod p) {g : ZMod p} (hg : g ≠ 0) (δ : Fq) :
    (countCodewordZero1 p ℓ k u (algebraMap (ZMod p) Fq g) δ : ℂ) =
      (p : ℂ) ^ (2 * eTot ℓ k - 2) - (if u = 0 then 1 else 0) +
        (p : ℂ) ^ (eTot ℓ k - 2) * (wSum p ℓ k u δ + if u = 0 then (p : ℂ) - 1 else -1) := by
  have hp : p.Prime := Fact.out
  have hN : 0 < expN p ℓ k := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  have he : 2 ≤ eTot ℓ k := two_le_eTot hℓ hℓ2 hk
  have hp2C : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hγ_ne : algebraMap (ZMod p) Fq g ≠ 0 := by
    rwa [map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective]
  have hmul := countCodewordZero1_mul_sq_eq hcard hN u
    (fun h ↦ hγ_ne (congrArg Prod.fst h) : (algebraMap (ZMod p) Fq g, δ) ≠ (0, 0))
  have hv_iff (v : ZMod p) :
      1 + algebraMap (ZMod p) Fq v * algebraMap (ZMod p) Fq g = 0 ↔ v = -g⁻¹ := by
    rw [← map_mul, ← map_one (algebraMap (ZMod p) Fq), ← map_add,
      map_eq_zero_iff _ (algebraMap (ZMod p) Fq).injective]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [neg_mul, inv_mul_cancel₀ hg, add_neg_cancel]⟩
    calc v = (v * g) * g⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hg, mul_one]
      _ = -g⁻¹ := by rw [(by linear_combination h : v * g = -1)]; ring
  have hinner : ∀ z ∈ univ.erase (0 : ZMod p),
      (∑ v ∈ univ.erase (0 : ZMod p), ZMod.stdAddChar (-u * z) *
          (if 1 + algebraMap (ZMod p) Fq v * algebraMap (ZMod p) Fq g = 0 then
            (p : ℂ) ^ eTot ℓ k else 0) *
          (∑ y : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq
            (y ^ expN p ℓ k + algebraMap (ZMod p) Fq v * δ * y)))) =
        (p : ℂ) ^ eTot ℓ k *
          (ZMod.stdAddChar (-u * z) * (1 + weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ)) := by
    intro z hz; have hz' : z ≠ 0 := (mem_erase.mp hz).1
    rw [sum_eq_single (-g⁻¹)
      (fun v _ hv ↦ by simp [mt (hv_iff v).mp hv])
      (fun h ↦ absurd (mem_erase.mpr ⟨neg_ne_zero.mpr (inv_ne_zero hg), mem_univ _⟩) h)]
    simp only [(hv_iff (-g⁻¹)).mpr rfl, ↓reduceIte]
    have hysum : (∑ y : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq
        (y ^ expN p ℓ k + algebraMap (ZMod p) Fq (-g⁻¹) * δ * y))) =
        1 + weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ := by
      rw [← add_sum_erase univ _ (mem_univ (0 : Fq))]
      simp only [zero_pow hN.ne', mul_zero, add_zero, map_zero, AddChar.map_zero_eq_one]
      congr 1; rw [← weilSum_zmod_smul_right hp2 hℓ hℓ2 hpℓ hk hord _ δ
        (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hg)) hz'), weilSum_eq_sum_erase_zero]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [stdAddChar_eq_zmod_trace, ← smul_eq_mul z, ← LinearMap.map_smul, Algebra.smul_def]
      congr 2; rw [map_mul, mul_add]; ring
    rw [hysum]; ring
  have hsum_w : (∑ z ∈ univ.erase (0 : ZMod p),
      ZMod.stdAddChar (-u * z) * (1 + weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ)) =
      wSum p ℓ k u δ + if u = 0 then (p : ℂ) - 1 else -1 := by
    simp_rw [mul_add, mul_one]
    rw [sum_add_distrib, ← wSum_def, sum_erase_zero_zmod_stdAddChar_mul]
    have hc_p : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    simp only [neg_eq_zero, hc_p, add_comm]
  have hpow1 : (p : ℂ) ^ (2 * eTot ℓ k) = (p : ℂ) ^ 2 * (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (p : ℂ) ^ eTot ℓ k = (p : ℂ) ^ 2 * (p : ℂ) ^ (eTot ℓ k - 2) := by
    rw [← pow_add, Nat.add_sub_cancel' he]
  rw [sum_congr rfl hinner, ← mul_sum, hsum_w, hpow1, hpow2] at hmul
  apply mul_left_cancel₀ hp2C
  by_cases hu : u = 0 <;> · simp only [hu, ↓reduceIte] at hmul ⊢; linear_combination hmul

end SharedCounts

/-! ### 4. Lemma `EQ12(a)`: Zero-Coordinate Counts for `u = 0` -/

section LemmaEQ12a

/-- Lemma `EQ12(a)`, denominator-free `expN`/`sParam` form in $\mathbb{C}$ for
$u = 0$. -/
theorem countCodewordZero1_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    (countCodewordZero1 p ℓ k 0 γ δ : ℂ) =
    if ℓ % p = 1 then
      if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
        if δ = 0 then
          (p : ℂ) ^ (2 * eTot ℓ k - 1) - 1 -
            (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (2 * (expN p ℓ k : ℂ))
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (2 * (sParam p ℓ k : ℂ)) -
            (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k
        else
          (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (2 * (sParam p ℓ k : ℂ))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1
    else
      if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
        if δ = 0 then
          (p : ℂ) ^ (2 * eTot ℓ k - 1) - 1 -
            (p : ℂ) ^ (eTot ℓ k - 1) * (2 * (ℓ : ℂ) * (expN p ℓ k : ℂ))
        else if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℂ) ^ (eTot ℓ k - 1) * (2 * (ℓ : ℂ) * (sParam p ℓ k : ℂ)) -
            (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k
        else
          (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℂ) ^ (eTot ℓ k - 1) * (2 * (ℓ : ℂ) * (sParam p ℓ k : ℂ))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 := by
  have hp : p.Prime := Fact.out
  have hN : 0 < expN p ℓ k := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  have he : 2 ≤ eTot ℓ k := two_le_eTot hℓ hℓ2 hk
  by_cases hγ : ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ
  · simp only [hγ, ↓reduceIte]
    rcases hγ with ⟨g, hg, rfl⟩
    have hred := countCodewordZero1_eq_zmod_wSum hp2 hℓ hℓ2 hpℓ hk hord hcard 0 hg δ
    simp only [↓reduceIte] at hred
    have hp1 : (p : ℂ) ^ (2 * eTot ℓ k - 2) = (p : ℂ) ^ (eTot ℓ k - 2) * (p : ℂ) ^ eTot ℓ k := by
      rw [← pow_add]; congr 1; omega
    have hp_e1 := pow_eTot_sub_one_complex p ℓ k he
    have hp_2e1 : (p : ℂ) ^ (2 * eTot ℓ k - 1) =
        (p : ℂ) ^ (eTot ℓ k - 2) * ((p : ℂ) * (p : ℂ) ^ eTot ℓ k) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hexp := two_mul_pow_mul_expN_complex hp hp2 hℓ hℓ2 hpℓ hk hord
    have hs_mul : (2 : ℂ) * (ℓ : ℂ) ^ k * (sParam p ℓ k : ℂ) = (p : ℂ) ^ eHalf ℓ k + 1 := by
      exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
    have hℓ_pow : (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by
      exact_mod_cast pow_pred_eq_mul_local hk
    by_cases hδ : δ = 0
    · subst hδ; rw [wSum_zero_zero hp2 hℓ hℓ2 hpℓ hk hord hcard] at hred
      by_cases hmod : ℓ % p = 1 <;>
        (simp only [hmod, ↓reduceIte] at hred ⊢; rw [hred, hp1, hp_e1, hp_2e1])
      · linear_combination (p : ℂ) ^ (eTot ℓ k - 2) * ((p : ℂ) - 1) * hexp
      · rw [hℓ_pow] at hexp; linear_combination (p : ℂ) ^ (eTot ℓ k - 2) * ((p : ℂ) - 1) * hexp
    · rw [wSum_zero_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hδ] at hred
      by_cases hmod : ℓ % p = 1 <;> simp only [hmod, hδ, ↓reduceIte] at hred ⊢
      · split_ifs at hred ⊢ <;> rw [hred, hp_e1]
        · linear_combination -(p : ℂ) ^ (eTot ℓ k - 2) * (p : ℂ) * hs_mul
        · ring
      · split_ifs at hred ⊢ <;> rw [hred, hp_e1]
        · rw [hℓ_pow] at hs_mul; linear_combination -(p : ℂ) ^ (eTot ℓ k - 2) * (p : ℂ) * hs_mul
        · ring
  · have h0 := countCodewordZero1_eq_of_not_mem_zmod hcard hN 0 hgd hγ
    simp only [↓reduceIte, hγ, ite_self, h0, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
      Nat.cast_pow, Nat.cast_one]

/-- Lemma `EQ12(a)`, division form matching `main.tex` for $u = 0$. -/
theorem countCodewordZero1_zero_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    (countCodewordZero1 p ℓ k 0 γ δ : ℂ) =
    if ℓ % p = 1 then
      if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
        if δ = 0 then
          (p : ℂ) ^ (2 * eTot ℓ k - 1) - 1 -
            (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (((p : ℂ) ^ eTot ℓ k - 1) / (ℓ : ℂ) ^ k)
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
              (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ k) -
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
        else
          (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
              (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ k)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1
    else
      if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
        if δ = 0 then
          (p : ℂ) ^ (2 * eTot ℓ k - 1) - 1 -
            (p : ℂ) ^ (eTot ℓ k - 1) * (((p : ℂ) ^ eTot ℓ k - 1) / (ℓ : ℂ) ^ (k - 1))
        else if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℂ) ^ (eTot ℓ k - 1) *
              (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ (k - 1)) -
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
        else
          (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℂ) ^ (eTot ℓ k - 1) *
              (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ (k - 1))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - 1 := by
  have hp : p.Prime := Fact.out
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have h2s : (2 : ℂ) * (sParam p ℓ k : ℂ) =
      ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ k := by
    rw [sParam_eq_sqrt_div hp hp2 hℓ hℓ2 hpℓ hk hord]; field_simp [pow_ne_zero k hℓC]
  have h2ℓs : (2 : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ) =
      ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ (k - 1) := by
    rw [mul_assoc, ell_mul_sParam_eq_sqrt_div hp hp2 hℓ hℓ2 hpℓ hk hord]
    field_simp [pow_ne_zero (k - 1) hℓC]
  rw [countCodewordZero1_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hgd,
    ← real_sqrt_pow_eTot hℓ hℓ2 hk, two_mul_expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord,
    two_mul_ell_mul_expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord, h2s, h2ℓs]

/-- Lemma `EQ12(a)`, exact natural-number form for $u = 0$. -/
theorem countCodewordZero1_zero_nat {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    countCodewordZero1 p ℓ k 0 γ δ =
    if ℓ % p = 1 then
      if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
        if δ = 0 then
          p ^ (2 * eTot ℓ k - 1) - (1 + p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * expN p ℓ k))
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k) -
            (1 + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k)
        else p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k) - 1
      else p ^ (2 * eTot ℓ k - 2) - 1
    else
      if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
        if δ = 0 then
          p ^ (2 * eTot ℓ k - 1) - (1 + p ^ (eTot ℓ k - 1) * (2 * ℓ * expN p ℓ k))
        else if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) -
            (1 + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k)
        else p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) - 1
      else p ^ (2 * eTot ℓ k - 2) - 1 := by
  have hC := countCodewordZero1_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hgd
  have hcℓ : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
  split_ifs at hC ⊢ <;> exact nat_eq_sub_of_complex (by push_cast [hcℓ]; linear_combination hC)

/-- Lemma `EQ12(a)`, exact integer form for $u = 0$. -/
theorem countCodewordZero1_zero_int {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    (countCodewordZero1 p ℓ k 0 γ δ : ℤ) =
    if ℓ % p = 1 then
      if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
        if δ = 0 then
          (p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 -
            (p : ℤ) ^ (eTot ℓ k - 1) * ((ℓ : ℤ) - 1) * (2 * (expN p ℓ k : ℤ))
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℤ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℤ) ^ (eTot ℓ k - 1) * ((ℓ : ℤ) - 1) * (2 * (sParam p ℓ k : ℤ)) -
            (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k
        else
          (p : ℤ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℤ) ^ (eTot ℓ k - 1) * ((ℓ : ℤ) - 1) * (2 * (sParam p ℓ k : ℤ))
      else (p : ℤ) ^ (2 * eTot ℓ k - 2) - 1
    else
      if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
        if δ = 0 then
          (p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 -
            (p : ℤ) ^ (eTot ℓ k - 1) * (2 * (ℓ : ℤ) * (expN p ℓ k : ℤ))
        else if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℤ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℤ) ^ (eTot ℓ k - 1) * (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ)) -
            (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k
        else
          (p : ℤ) ^ (2 * eTot ℓ k - 2) - 1 +
            (p : ℤ) ^ (eTot ℓ k - 1) * (2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ))
      else (p : ℤ) ^ (2 * eTot ℓ k - 2) - 1 := by
  have hC := countCodewordZero1_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hgd
  split_ifs at hC ⊢ <;> exact Int.cast_injective (α := ℂ) (by push_cast; linear_combination hC)

end LemmaEQ12a

/-! ### 5. Lemma `EQ12(b)`: Zero-Coordinate Counts for `u ≠ 0` -/

section LemmaEQ12b

private lemma pow_cast_zmod_ne_zero_local {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hpℓ : p ≠ ℓ) (m : ℕ) : ((ℓ ^ m : ℕ) : ZMod p) ≠ 0 := by
  intro h; rw [ZMod.natCast_eq_zero_iff] at h
  exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h))

private lemma eTot_cast_zmod_add_pow_ne_zero_local {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) : (eTot ℓ k : ZMod p) + ((ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := by
  have hsum : eTot ℓ k + ℓ ^ (k - 1) = ℓ ^ k := by
    rw [eTot_eq hℓ hk, Nat.sub_mul, one_mul, ← pow_pred_eq_mul_local hk]
    have hle : ℓ ^ (k - 1) ≤ ℓ ^ k := by
      rw [pow_pred_eq_mul_local hk]; exact Nat.le_mul_of_pos_left _ hℓ.pos
    omega
  rw [← Nat.cast_add, hsum]; exact pow_cast_zmod_ne_zero_local hp hℓ hpℓ k

private lemma sq_eq_eTot_and_pow_iff_local {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) (u : ZMod p) :
    (u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) ↔
      (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧
          -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hne : (eTot ℓ k : ZMod p) ≠ -((ℓ ^ (k - 1) : ℕ) : ZMod p) := fun h ↦
    eTot_cast_zmod_add_pow_ne_zero_local hp hℓ hpℓ hk (by rw [h, neg_add_cancel])
  constructor
  · rintro ⟨h1, h2⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with hu1 | hu1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hu2 | hu2
    · exact Or.inl ⟨hu1, hu1.symm.trans hu2⟩
    · exact False.elim (hne (hu1.symm.trans hu2))
    · exact False.elim (hne (by linear_combination -(hu1.symm.trans hu2)))
    · exact Or.inr ⟨hu1, hu1.symm.trans hu2⟩
  · rintro (⟨rfl, he⟩ | ⟨rfl, he⟩)
    · exact ⟨rfl, by rw [he]⟩
    · exact ⟨by ring, by
        rw [(by linear_combination -he : (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p))]
        ring⟩

/-- Lemma `EQ12(b)`, exact $\mathbb{N}$ form for $u \neq 0$, $\delta = 0$. -/
theorem countCodewordZero1_ne_zero_delta_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p} (hu : u ≠ 0) {γ : Fq} (hγ0 : γ ≠ 0) :
    countCodewordZero1 p ℓ k u γ 0 =
    if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
      if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then 0
      else if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        p ^ (eTot ℓ k - 1) * expN p ℓ k
      else if (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        p ^ (eTot ℓ k - 1) * ℓ * expN p ℓ k
      else p ^ (eTot ℓ k - 1) * (ℓ - 1) * expN p ℓ k
    else p ^ (2 * eTot ℓ k - 2) := by
  have hp : p.Prime := Fact.out
  have hN : 0 < expN p ℓ k := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  have he : 2 ≤ eTot ℓ k := two_le_eTot hℓ hℓ2 hk
  by_cases hγ : ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ
  · simp only [hγ, ↓reduceIte]; rcases hγ with ⟨g, hg, rfl⟩
    have hred := countCodewordZero1_eq_zmod_wSum hp2 hℓ hℓ2 hpℓ hk hord hcard u hg (0 : Fq)
    simp only [hu, ↓reduceIte] at hred
    rw [wSum_ne_zero_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu] at hred
    have hp1 : (p : ℂ) ^ (2 * eTot ℓ k - 2) = (p : ℂ) ^ (eTot ℓ k - 2) * (p : ℂ) ^ eTot ℓ k := by
      rw [← pow_add]; congr 1; omega
    have hp_e1 := pow_eTot_sub_one_complex p ℓ k he
    have hexp := two_mul_pow_mul_expN_complex hp hp2 hℓ hℓ2 hpℓ hk hord
    have hℓ_pow : (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by
      exact_mod_cast pow_pred_eq_mul_local hk
    have hcℓ : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
    have heq := sq_eq_eTot_and_pow_iff_local hℓ hpℓ hk u
    by_cases h1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2
    · by_cases h2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2
      · have hiv := heq.mp ⟨h1, h2⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h.1 h1)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h.2 h2)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hiv))]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h.2 h2)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hiv))] at hred
        rw [hℓ_pow] at hexp
        exact Nat.cast_injective (R := ℂ) (by
          push_cast; rw [hred, hp1, hp_e1]; linear_combination -(p : ℂ) ^ (eTot ℓ k - 2) * hexp)
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h.1 h1)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨h1, h2⟩))]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨h1, h2⟩))] at hred
        exact Nat.cast_injective (R := ℂ) (by
          push_cast; rw [hred, hp1, hp_e1]; linear_combination -(p : ℂ) ^ (eTot ℓ k - 2) * hexp)
    · have hniv : ¬ ((u = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
          (u = -(eTot ℓ k : ZMod p) ∧
            -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p))) :=
        fun h ↦ h1 (heq.mpr h).1
      by_cases h2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h.2 h2)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h.1)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hniv h))]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h.1)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hniv h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨h1, h2⟩))] at hred
        exact Nat.cast_injective (R := ℂ) (by
          push_cast [hcℓ]; rw [hred, hp1, hp_e1]
          linear_combination -(p : ℂ) ^ (eTot ℓ k - 2) * hexp)
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨h1, h2⟩))]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h.1)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hniv h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h.2))] at hred
        exact Nat.cast_injective (R := ℂ) (by simp only [Nat.cast_zero]; rw [hred, hp1]; ring)
  · have h0 := countCodewordZero1_eq_of_not_mem_zmod (δ := (0 : Fq)) hcard hN u
      (fun h ↦ hγ0 (congrArg Prod.fst h)) hγ
    simp only [hu, hγ, ↓reduceIte] at h0 ⊢; exact h0

/-- Lemma `EQ12(b)`, division form for $u \neq 0$ and $\delta = 0$. -/
theorem countCodewordZero1_ne_zero_delta_zero_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p} (hu : u ≠ 0) {γ : Fq} (hγ0 : γ ≠ 0) :
    (countCodewordZero1 p ℓ k u γ 0 : ℂ) =
    if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
      if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then 0
      else if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (p : ℂ) ^ (eTot ℓ k - 1) * (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k))
      else if (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        (p : ℂ) ^ (eTot ℓ k - 1) * (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else
        (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
          (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k))
    else (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  have hp : p.Prime := Fact.out
  have hcℓ : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
  rw [countCodewordZero1_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu hγ0]
  split_ifs
  · simp only [Nat.cast_zero]
  · simp only [Nat.cast_mul, Nat.cast_pow, expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  · simp only [Nat.cast_mul, Nat.cast_pow, mul_assoc,
      ell_mul_expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  · simp only [Nat.cast_mul, Nat.cast_pow, hcℓ, expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  · simp only [Nat.cast_pow]

/-- Lemma `EQ12(b)`, repaired with $u' = (-1)^s u$, for $u, \delta \neq 0$. -/
theorem countCodewordZero1_ne_zero_delta_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {u : ZMod p} (hu : u ≠ 0) (γ : Fq) {δ : Fq} (hδ : δ ≠ 0) :
  let u' := (-1 : ZMod p) ^ sParam p ℓ k * u
  (countCodewordZero1 p ℓ k u γ δ : ℂ) =
  if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if u' = (eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
    else if u' = -(eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
    else if u' = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) -
        (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
    else if u' = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) -
        (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
    else if u' = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
    else if u' = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
    else (p : ℂ) ^ (2 * eTot ℓ k - 2)
  else (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  intro u'; dsimp only [u']
  have hN := expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord
  by_cases hγ : ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ
  · simp only [hγ, ↓reduceIte]; rcases hγ with ⟨g, hg, rfl⟩
    have hred := countCodewordZero1_eq_zmod_wSum hp2 hℓ hℓ2 hpℓ hk hord hcard u hg δ
    have hw := wSum_ne_zero_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hδ
    dsimp only at hw; simp only [hu, ↓reduceIte] at hred; rw [hw] at hred
    have hp_e1 := pow_eTot_sub_one_complex p ℓ k (two_le_eTot hℓ hℓ2 hk)
    rw [hred]; split_ifs <;> · (try rw [hp_e1]); ring
  · have h0 := countCodewordZero1_eq_of_not_mem_zmod hcard hN u
      (fun h ↦ hδ (congrArg Prod.snd h)) hγ
    simp only [hu, hγ, ↓reduceIte] at h0 ⊢; rw [h0]; push_cast; rfl

/-- Lemma `EQ12(b)`, repaired $\mathbb{N}$ form for $u, \delta \neq 0$. -/
theorem countCodewordZero1_ne_zero_delta_ne_zero_nat {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {u : ZMod p} (hu : u ≠ 0) (γ : Fq) {δ : Fq} (hδ : δ ≠ 0) :
  let u' := (-1 : ZMod p) ^ sParam p ℓ k * u
  countCodewordZero1 p ℓ k u γ δ = if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if u' = (eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * sParam p ℓ k
    else if u' = -(eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * sParam p ℓ k
    else if u' = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
    else if u' = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
    else if u' = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
    else if u' = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
    else p ^ (2 * eTot ℓ k - 2)
  else p ^ (2 * eTot ℓ k - 2) := by
  intro u'; dsimp only [u']
  have hC := countCodewordZero1_ne_zero_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu γ hδ
  dsimp only at hC
  have hcℓ : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
  split_ifs at hC ⊢ <;> first
    | exact nat_eq_sub_of_complex (by push_cast [hcℓ]; linear_combination hC)
    | exact Nat.cast_injective (R := ℂ) (by push_cast; exact hC)

/-- Lemma `EQ12(b)`, $\sqrt{q}$ division form for $u, \delta \neq 0$. -/
theorem countCodewordZero1_ne_zero_delta_ne_zero_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {u : ZMod p} (hu : u ≠ 0) (γ : Fq) {δ : Fq} (hδ : δ ≠ 0) :
  let u' := (-1 : ZMod p) ^ sParam p ℓ k * u
  (countCodewordZero1 p ℓ k u γ δ : ℂ) =
  if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if u' = (eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u' = -(eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u' = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u' = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u' = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
    else if u' = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
    else (p : ℂ) ^ (2 * eTot ℓ k - 2)
  else (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  intro u'; dsimp only [u']
  rw [countCodewordZero1_ne_zero_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu γ hδ,
    ← real_sqrt_pow_eTot hℓ hℓ2 hk,
    mul_assoc ((p : ℂ) ^ (eTot ℓ k - 1)) (ℓ : ℂ) (sParam p ℓ k : ℂ),
    ell_mul_sParam_eq_sqrt_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord,
    sParam_eq_sqrt_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord]

/-- Verbatim Lemma `EQ12(b)` in $\mathbb{C}$ ($s$ even, $u, \delta \neq 0$). -/
theorem countCodewordZero1_ne_zero_delta_ne_zero_of_even_sParam {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    (hs : Even (sParam p ℓ k)) {u : ZMod p} (hu : u ≠ 0) (γ : Fq) {δ : Fq} (hδ : δ ≠ 0) :
  (countCodewordZero1 p ℓ k u γ δ : ℂ) =
  if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if u = (eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
    else if u = -(eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
    else if u = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) -
        (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
    else if u = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) -
        (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
    else if u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
    else if u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
    else (p : ℂ) ^ (2 * eTot ℓ k - 2)
  else (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  have h := countCodewordZero1_ne_zero_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu γ hδ
  dsimp only at h; rwa [hs.neg_one_pow, one_mul] at h

/-- Verbatim Lemma `EQ12(b)` in $\mathbb{N}$ ($s$ even, $u, \delta \neq 0$). -/
theorem countCodewordZero1_ne_zero_delta_ne_zero_nat_of_even_sParam {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    (hs : Even (sParam p ℓ k)) {u : ZMod p} (hu : u ≠ 0) (γ : Fq) {δ : Fq} (hδ : δ ≠ 0) :
  countCodewordZero1 p ℓ k u γ δ = if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if u = (eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * sParam p ℓ k
    else if u = -(eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * sParam p ℓ k
    else if u = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
    else if u = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
    else if u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
    else if u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
    else p ^ (2 * eTot ℓ k - 2)
  else p ^ (2 * eTot ℓ k - 2) := by
  have h := countCodewordZero1_ne_zero_delta_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu γ hδ
  dsimp only at h; rwa [hs.neg_one_pow, one_mul] at h

/-- Verbatim Lemma `EQ12(b)`, $\sqrt{q}$ division form ($s$ even, $u, \delta \neq 0$). -/
theorem countCodewordZero1_ne_zero_delta_ne_zero_div_of_even_sParam {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    (hs : Even (sParam p ℓ k)) {u : ZMod p} (hu : u ≠ 0) (γ : Fq) {δ : Fq} (hδ : δ ≠ 0) :
  (countCodewordZero1 p ℓ k u γ δ : ℂ) =
  if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if u = (eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u = -(eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
    else if u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
    else (p : ℂ) ^ (2 * eTot ℓ k - 2)
  else (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  have h := countCodewordZero1_ne_zero_delta_ne_zero_div hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu γ hδ
  dsimp only at h; rwa [hs.neg_one_pow, one_mul] at h

/-- Unified Lemma `EQ12(b)`, repaired with $u' = (-1)^s u$, for $u \neq 0$. -/
theorem countCodewordZero1_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {u : ZMod p} (hu : u ≠ 0) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
  let u' := (-1 : ZMod p) ^ sParam p ℓ k * u
  (countCodewordZero1 p ℓ k u γ δ : ℂ) =
  if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if δ = 0 then
      if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then 0
      else if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (p : ℂ) ^ (eTot ℓ k - 1) * (expN p ℓ k : ℂ)
      else if (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (expN p ℓ k : ℂ)
      else (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (expN p ℓ k : ℂ)
    else if u' = (eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
    else if u' = -(eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
    else if u' = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) -
        (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
    else if u' = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) -
        (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
    else if u' = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
    else if u' = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
    else (p : ℂ) ^ (2 * eTot ℓ k - 2)
  else (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  intro u'; dsimp only [u']
  have hN := expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord
  by_cases hγ : ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ
  · by_cases hδ : δ = 0
    · subst hδ
      have h0 := countCodewordZero1_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu
        (fun h ↦ hgd (Prod.ext h rfl))
      have hcℓ : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by
        rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
      simp only [hγ, ↓reduceIte] at h0 ⊢; rw [h0]
      split_ifs <;> simp only [Nat.cast_zero, Nat.cast_mul, Nat.cast_pow, hcℓ]
    · have h1 := countCodewordZero1_ne_zero_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu γ hδ
      dsimp only at h1; simp only [hγ, hδ, ↓reduceIte] at h1 ⊢; exact h1
  · have h0 := countCodewordZero1_eq_of_not_mem_zmod hcard hN u hgd hγ
    simp only [hu, hγ, ↓reduceIte] at h0 ⊢; rw [h0, Nat.cast_pow]

/-- Unified Lemma `EQ12(b)`, exact natural-number form for $u \neq 0$. -/
theorem countCodewordZero1_ne_zero_nat {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {u : ZMod p} (hu : u ≠ 0) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
  let u' := (-1 : ZMod p) ^ sParam p ℓ k * u
  countCodewordZero1 p ℓ k u γ δ = if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if δ = 0 then
      if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then 0
      else if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        p ^ (eTot ℓ k - 1) * expN p ℓ k
      else if (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        p ^ (eTot ℓ k - 1) * ℓ * expN p ℓ k
      else p ^ (eTot ℓ k - 1) * (ℓ - 1) * expN p ℓ k
    else if u' = (eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * sParam p ℓ k
    else if u' = -(eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * sParam p ℓ k
    else if u' = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
    else if u' = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * (ℓ - 1) * sParam p ℓ k
    else if u' = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
    else if u' = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
      else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * ℓ * sParam p ℓ k
    else p ^ (2 * eTot ℓ k - 2)
  else p ^ (2 * eTot ℓ k - 2) := by
  intro u'; dsimp only [u']
  by_cases hγ : ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ
  · by_cases hδ : δ = 0
    · subst hδ
      have h0 := countCodewordZero1_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu
        (fun h ↦ hgd (Prod.ext h rfl))
      simp only [hγ, ↓reduceIte] at h0 ⊢; exact h0
    · have h1 :=
        countCodewordZero1_ne_zero_delta_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu γ hδ
      dsimp only at h1; simp only [hγ, hδ, ↓reduceIte] at h1 ⊢; exact h1
  · have h0 := countCodewordZero1_eq_of_not_mem_zmod hcard
      (expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord) u hgd hγ
    simp only [hu, hγ, ↓reduceIte] at h0 ⊢; exact h0

/-- Unified Lemma `EQ12(b)`, exact integer form for $u \neq 0$. -/
theorem countCodewordZero1_ne_zero_int {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {u : ZMod p} (hu : u ≠ 0) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
  let u' := (-1 : ZMod p) ^ sParam p ℓ k * u
  (countCodewordZero1 p ℓ k u γ δ : ℤ) =
  if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if δ = 0 then
      if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then 0
      else if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (p : ℤ) ^ (eTot ℓ k - 1) * (expN p ℓ k : ℤ)
      else if (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        (p : ℤ) ^ (eTot ℓ k - 1) * (ℓ : ℤ) * (expN p ℓ k : ℤ)
      else (p : ℤ) ^ (eTot ℓ k - 1) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ)
    else if u' = (eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        (p : ℤ) ^ (2 * eTot ℓ k - 2) + (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k -
          (p : ℤ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℤ)
      else (p : ℤ) ^ (2 * eTot ℓ k - 2) - (p : ℤ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℤ)
    else if u' = -(eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        (p : ℤ) ^ (2 * eTot ℓ k - 2) + (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k -
          (p : ℤ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℤ)
      else (p : ℤ) ^ (2 * eTot ℓ k - 2) - (p : ℤ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℤ)
    else if u' = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℤ) ^ (2 * eTot ℓ k - 2) + (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k -
          (p : ℤ) ^ (eTot ℓ k - 1) * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ)
      else (p : ℤ) ^ (2 * eTot ℓ k - 2) -
        (p : ℤ) ^ (eTot ℓ k - 1) * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ)
    else if u' = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℤ) ^ (2 * eTot ℓ k - 2) + (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k -
          (p : ℤ) ^ (eTot ℓ k - 1) * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ)
      else (p : ℤ) ^ (2 * eTot ℓ k - 2) -
        (p : ℤ) ^ (eTot ℓ k - 1) * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ)
    else if u' = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℤ) ^ (2 * eTot ℓ k - 2) + (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k -
          (p : ℤ) ^ (eTot ℓ k - 1) * (ℓ : ℤ) * (sParam p ℓ k : ℤ)
      else (p : ℤ) ^ (2 * eTot ℓ k - 2) - (p : ℤ) ^ (eTot ℓ k - 1) * (ℓ : ℤ) * (sParam p ℓ k : ℤ)
    else if u' = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℤ) ^ (2 * eTot ℓ k - 2) + (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k -
          (p : ℤ) ^ (eTot ℓ k - 1) * (ℓ : ℤ) * (sParam p ℓ k : ℤ)
      else (p : ℤ) ^ (2 * eTot ℓ k - 2) - (p : ℤ) ^ (eTot ℓ k - 1) * (ℓ : ℤ) * (sParam p ℓ k : ℤ)
    else (p : ℤ) ^ (2 * eTot ℓ k - 2)
  else (p : ℤ) ^ (2 * eTot ℓ k - 2) := by
  intro u'; dsimp only [u']
  have hC := countCodewordZero1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hgd
  dsimp only at hC
  by_cases hγ : ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ
  · by_cases hδ : δ = 0
    · simp only [hγ, hδ, ↓reduceIte] at hC ⊢
      split_ifs at hC ⊢ <;>
        exact Int.cast_injective (α := ℂ) (by push_cast; linear_combination hC)
    · simp only [hγ, hδ, ↓reduceIte] at hC ⊢
      split_ifs at hC ⊢ <;>
        exact Int.cast_injective (α := ℂ) (by push_cast; linear_combination hC)
  · simp only [hγ, ↓reduceIte] at hC ⊢
    exact Int.cast_injective (α := ℂ) (by push_cast; linear_combination hC)

/-- Unified Lemma `EQ12(b)`, rational and $\sqrt{q}$ division form for $u \neq 0$. -/
theorem countCodewordZero1_ne_zero_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {u : ZMod p} (hu : u ≠ 0) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
  let u' := (-1 : ZMod p) ^ sParam p ℓ k * u
  (countCodewordZero1 p ℓ k u γ δ : ℂ) =
  if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if δ = 0 then
      if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then 0
      else if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (p : ℂ) ^ (eTot ℓ k - 1) * (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k))
      else if (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        (p : ℂ) ^ (eTot ℓ k - 1) * (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k))
    else if u' = (eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u' = -(eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u' = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u' = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u' = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
    else if u' = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
    else (p : ℂ) ^ (2 * eTot ℓ k - 2)
  else (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  intro u'; dsimp only [u']
  rw [countCodewordZero1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hgd,
    ← real_sqrt_pow_eTot hℓ hℓ2 hk,
    mul_assoc ((p : ℂ) ^ (eTot ℓ k - 1)) (ℓ : ℂ) (expN p ℓ k : ℂ),
    ell_mul_expN_eq_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord,
    expN_eq_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord,
    mul_assoc ((p : ℂ) ^ (eTot ℓ k - 1)) (ℓ : ℂ) (sParam p ℓ k : ℂ),
    ell_mul_sParam_eq_sqrt_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord,
    sParam_eq_sqrt_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord]

/-- Verbatim unified Lemma `EQ12(b)` in $\mathbb{C}$ ($s$ even, $u \neq 0$). -/
theorem countCodewordZero1_ne_zero_of_even_sParam {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    (hs : Even (sParam p ℓ k)) {u : ZMod p} (hu : u ≠ 0) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
  (countCodewordZero1 p ℓ k u γ δ : ℂ) =
  if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if δ = 0 then
      if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then 0
      else if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (p : ℂ) ^ (eTot ℓ k - 1) * (expN p ℓ k : ℂ)
      else if (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (expN p ℓ k : ℂ)
      else (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (expN p ℓ k : ℂ)
    else if u = (eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
    else if u = -(eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (sParam p ℓ k : ℂ)
    else if u = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) -
        (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
    else if u = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) -
        (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
    else if u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
    else if u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) + (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) ^ eHalf ℓ k -
          (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
    else (p : ℂ) ^ (2 * eTot ℓ k - 2)
  else (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  have h := countCodewordZero1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hgd
  dsimp only at h; rwa [hs.neg_one_pow, one_mul] at h

/-- Verbatim unified Lemma `EQ12(b)`, division form ($s$ even, $u \neq 0$). -/
theorem countCodewordZero1_ne_zero_div_of_even_sParam {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    (hs : Even (sParam p ℓ k)) {u : ZMod p} (hu : u ≠ 0) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
  (countCodewordZero1 p ℓ k u γ δ : ℂ) =
  if ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ then
    if δ = 0 then
      if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then 0
      else if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (p : ℂ) ^ (eTot ℓ k - 1) * (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k))
      else if (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        (p : ℂ) ^ (eTot ℓ k - 1) * (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k))
    else if u = (eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = 0 then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u = -(eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ = ℓ ^ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) * ((ℓ : ℂ) - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k))
    else if u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
    else if u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
      if negIndMod ℓ k α δ ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
        (p : ℂ) ^ (2 * eTot ℓ k - 2) +
            (p : ℂ) ^ (eTot ℓ k - 1) * (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) -
          (p : ℂ) ^ (eTot ℓ k - 1) *
            (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else (p : ℂ) ^ (2 * eTot ℓ k - 2) - (p : ℂ) ^ (eTot ℓ k - 1) *
        (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
    else (p : ℂ) ^ (2 * eTot ℓ k - 2)
  else (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  have h := countCodewordZero1_ne_zero_div hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hgd
  dsimp only at h; rwa [hs.neg_one_pow, one_mul] at h

end LemmaEQ12b

end Papers.arxiv_2510_25578

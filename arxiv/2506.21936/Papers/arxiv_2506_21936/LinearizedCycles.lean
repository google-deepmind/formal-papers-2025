module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha Jarali, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Some more constructions of $n-$cycle permutation polynomials",
   arXiv:2506.21936v1, https://arxiv.org/abs/2506.21936. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21936.Preliminary

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# $n$-Cycle Criteria for $2$-Linearized Polynomials over $\mathbb{F}_{2^m}$

This module formalizes the first part of Section 3 of Varsha Jarali, Prasanna Poojary, and
Vadiraja Bhatta G. R., *Some more constructions of $n$-cycle permutation polynomials*
(`arXiv:2506.21936v1`), characterizing when a $2$-linearized polynomial
$L(x) = \sum_{i=0}^{m-1} a_i x^{2^i}$ over $F \cong \mathbb{F}_{2^m}$ is an $n$-cycle
permutation polynomial:

1. **Iterated linearized coefficients (`iterLinearizedCoeff`)**: for $L(x) = \sum_{i=0}^{m-1} a_i
   x^{2^i}$ over a finite field $F$ of order $2^m$ ($m > 0$), the $r$-fold composition iterate
   $L^{(r)}(x)$ reduces modulo $x^{2^m} - x$ to $\sum_{k=0}^{m-1} c^{(r)}_k x^{2^k}$, where
   $c^{(0)}_k = \delta_{k,0}$ and
   $$c^{(r+1)}_k = \sum_{j=0}^{m-1} c^{(r)}_j a_{(k - j) \bmod m}^{2^j}
     = \sum_{j=0}^{k} c^{(r)}_j a_{k - j}^{2^j}
       + \sum_{j=k+1}^{m-1} c^{(r)}_j a_{m + k - j}^{2^j}.$$
2. **General $n$-cycle characterization (`wuLiu_isCyclePermPoly_iff`)**: for $n > 0$, $L$ is an
   $n$-cycle permutation polynomial over $F$ if and only if $\det(D_L) \neq 0$ and the $(k, 0)$-th
   Dickson cofactors satisfy $\bar{a}_k = \det(D_L)\, c^{(n-1)}_k$ for all $k \in \{0, \dots,
   m - 1\}$ (with a split-sum form `wuLiu_isCyclePermPoly_iff_split` for $n \ge 2$).
3. **Triple-cycle characterization (`linearizedPoly_isCyclePermPoly_three_iff`)**: specializing to
   $n = 3$, $L$ is a triple-cycle permutation polynomial over $F$ if and only if $\det(D_L) \neq 0$
   and $\bar{a}_k = \det(D_L) \sum_{i=0}^{m-1} a_i a_{(k - i) \bmod m}^{2^i}$ for all $k$.
4. **Two-term linearized polynomials (`twoTermCoeff`, `eval_iterate_two_twoTermLinearized`,
   `twoTermLinearized_isCyclePermPoly_three_iff`)**: for $m \ge 3$ and $L(x) = a_0 x + a_1 x^2$,
   $L(L(x)) = a_0^2 x + (a_0 a_1 + a_1 a_0^2) x^2 + a_1^3 x^4$, so $L$ is a triple-cycle
   permutation polynomial over $F$ if and only if $\det(D_L) \neq 0$ and
   $\bar{a}_0 = \det(D_L)\, a_0^2$, $\bar{a}_1 = \det(D_L)(a_0 a_1 + a_1 a_0^2)$,
   $\bar{a}_2 = \det(D_L)\, a_1^3$, and $\bar{a}_k = 0$ for $3 \le k \le m - 1$.

## Main declarations

- `Papers.arxiv_2506_21936.iterLinearizedCoeff`,
  `Papers.arxiv_2506_21936.iterLinearizedCoeff_zero`,
  `Papers.arxiv_2506_21936.iterLinearizedCoeff_succ`,
  `Papers.arxiv_2506_21936.iterLinearizedCoeff_one`,
  `Papers.arxiv_2506_21936.iterLinearizedCoeff_two`,
  `Papers.arxiv_2506_21936.iterLinearizedCoeff_succ_eq_split`,
  `Papers.arxiv_2506_21936.eval_iterate_linearizedPoly`: recursive coefficients of $L^{(r)}(x)$
  and evaluation identity over $\mathbb{F}_{2^m}$.
- `Papers.arxiv_2506_21936.wuLiu_isCyclePermPoly_iff`,
  `Papers.arxiv_2506_21936.wuLiu_isCyclePermPoly_iff_split`: general $n$-cycle characterization
  for $2$-linearized polynomials.
- `Papers.arxiv_2506_21936.linearizedPoly_isCyclePermPoly_three_iff`,
  `Papers.arxiv_2506_21936.linearizedPoly_isCyclePermPoly_three_iff_split`: triple-cycle
  characterization for $2$-linearized polynomials.
- `Papers.arxiv_2506_21936.twoTermCoeff`,
  `Papers.arxiv_2506_21936.eval_iterate_two_twoTermLinearized`,
  `Papers.arxiv_2506_21936.twoTermLinearized_eval_two`,
  `Papers.arxiv_2506_21936.twoTermLinearized_isCyclePermPoly_three_iff`,
  `Papers.arxiv_2506_21936.frobenius_gf8_isCyclePermPoly_three`,
  `Papers.arxiv_2506_21936.twoTermLinearized_erratum_counterexample_gf8`,
  `Papers.arxiv_2506_21936.wrapIndex_erratum_counterexample_gf8`: two-term triple-cycle formulas
  for $L(x) = a_0 x + a_1 x^2$ ($m \ge 3$), $\mathbb{F}_8$ benchmark, and errata counterexamples.

## Source correspondence

- `archive_format.tex` (`arXiv:2506.21936v1`):
  - Proposition 3.1 (Eqs. (4)–(9)): `linearizedPoly_isCyclePermPoly_three_iff`,
    `linearizedPoly_isCyclePermPoly_three_iff_split`.
  - Example 3.1 (Eqs. (10)–(11)): `twoTermCoeff`, `eval_iterate_two_twoTermLinearized`,
    `twoTermLinearized_eval_two`, `twoTermLinearized_isCyclePermPoly_three_iff`.
  - Theorem 3.1 (Eqs. (12)–(26)): `iterLinearizedCoeff`,
    `iterLinearizedCoeff_succ_eq_split`, `eval_iterate_linearizedPoly`,
    `wuLiu_isCyclePermPoly_iff`, `wuLiu_isCyclePermPoly_iff_split`.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2506_21936

/-! ### 1. Iterated $2$-Linearized Coefficients -/

section IteratedLinearized

/-- Recursive coefficients $c^{(r)} : \mathrm{Fin}\, m \to F$ of the $r$-fold composition
iterate $L^{(r)}(x) \equiv \sum_{k=0}^{m-1} c^{(r)}_k x^{2^k} \pmod{x^{2^m} - x}$ for a
$2$-linearized polynomial $L(x) = \sum_{i=0}^{m-1} a_i x^{2^i}$. -/
@[expose, nolint defsWithUnderscore]
def iterLinearizedCoeff {F : Type*} [CommRing F] {m : ℕ}
    (hm : 0 < m) (a : Fin m → F) : ℕ → Fin m → F
  | 0 => fun k ↦ if k.1 = 0 then 1 else 0
  | r + 1 => fun k ↦
    ∑ j : Fin m, iterLinearizedCoeff hm a r j *
      a ⟨(k.1 + m - j.1) % m, Nat.mod_lt _ hm⟩ ^ 2 ^ (j : ℕ)

/-- Base case $r = 0$ of `iterLinearizedCoeff`: $c^{(0)}_k = \delta_{k, 0}$. -/
@[simp, grind =]
theorem iterLinearizedCoeff_zero {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a : Fin m → F) (k : Fin m) :
    iterLinearizedCoeff hm a 0 k = if k.1 = 0 then 1 else 0 :=
  rfl

/-- Inductive step of `iterLinearizedCoeff`. -/
theorem iterLinearizedCoeff_succ {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a : Fin m → F) (r : ℕ) (k : Fin m) :
    iterLinearizedCoeff hm a (r + 1) k =
      ∑ j : Fin m, iterLinearizedCoeff hm a r j *
        a ⟨(k.1 + m - j.1) % m, Nat.mod_lt _ hm⟩ ^ 2 ^ (j : ℕ) :=
  rfl

/-- For $r = 1$, `iterLinearizedCoeff` recovers the original coefficient tuple $a$. -/
@[simp, grind =]
theorem iterLinearizedCoeff_one {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a : Fin m → F) (k : Fin m) :
    iterLinearizedCoeff hm a 1 k = a k := by
  rw [iterLinearizedCoeff_succ, Finset.sum_eq_single ⟨0, hm⟩]
  · have hidx : (⟨(k.1 + m - 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = k :=
      Fin.ext (by dsimp only; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.2])
    simp only [iterLinearizedCoeff_zero, ↓reduceIte, one_mul, pow_zero, pow_one]
    rw [hidx]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [iterLinearizedCoeff_zero, hj0]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨0, hm⟩ : Fin m)) hmem

/-- For $r = 2$, `iterLinearizedCoeff` gives the coefficients of $L(L(x)) \bmod (x^{2^m} - x)$. -/
theorem iterLinearizedCoeff_two {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a : Fin m → F) (k : Fin m) :
    iterLinearizedCoeff hm a 2 k =
      ∑ j : Fin m, a j * a ⟨(k.1 + m - j.1) % m, Nat.mod_lt _ hm⟩ ^ 2 ^ (j : ℕ) := by
  rw [iterLinearizedCoeff_succ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterLinearizedCoeff_one]

/-- Splitting `iterLinearizedCoeff hm a (r + 1) k` into the non-wrapping range $j \le k$ and the
wrapping range $k < j$. -/
theorem iterLinearizedCoeff_succ_eq_split {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a : Fin m → F) (r : ℕ) (k : Fin m) :
    iterLinearizedCoeff hm a (r + 1) k =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ k.1),
        iterLinearizedCoeff hm a r j * a ⟨k.1 - j.1, by omega⟩ ^ 2 ^ (j : ℕ)) +
      (∑ j ∈ (Finset.univ.filter (fun j : Fin m ↦ k.1 < j.1)).attach,
        iterLinearizedCoeff hm a r j.1 *
          a ⟨m + k.1 - j.1.1, by have := (Finset.mem_filter.mp j.2).2; omega⟩ ^
            2 ^ (j.1 : ℕ)) := by
  rw [iterLinearizedCoeff_succ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.1 ≤ k.1)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j.1 ≤ k.1 := (Finset.mem_filter.mp hj).2
    have hk : k.1 < m := k.2
    have hidx : (⟨(k.1 + m - j.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨k.1 - j.1, by omega⟩ :=
      Fin.ext (by
        dsimp only
        rw [show k.1 + m - j.1 = (k.1 - j.1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
    rw [hidx]
  · have hfilt : Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 ≤ k.1) =
        Finset.univ.filter (fun j : Fin m ↦ k.1 < j.1) :=
      Finset.filter_congr fun j _ ↦ Nat.not_le
    rw [hfilt, ← Finset.sum_attach (Finset.univ.filter (fun j : Fin m ↦ k.1 < j.1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : k.1 < j.1.1 := (Finset.mem_filter.mp j.2).2
    have hj_lt : j.1.1 < m := j.1.2
    have hidx :
        (⟨(k.1 + m - j.1.1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨m + k.1 - j.1.1, by omega⟩ :=
      Fin.ext (by
        dsimp only
        rw [show k.1 + m - j.1.1 = m + k.1 - j.1.1 by omega, Nat.mod_eq_of_lt (by omega)])
    rw [hidx]

private def cycleSubEquiv {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m ≃ Fin m where
  toFun k := ⟨(k.1 + m - j.1) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.1 + j.1) % m, Nat.mod_lt _ hm⟩
  left_inv k := Fin.ext (by
    have hk : k.1 < m := k.2
    have hj : j.1 < m := j.2
    dsimp only
    rw [Nat.mod_add_mod, show k.1 + m - j.1 + j.1 = k.1 + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk])
  right_inv i := Fin.ext (by
    have hi : i.1 < m := i.2
    have hj : j.1 < m := j.2
    dsimp only
    by_cases hlt : i.1 + j.1 < m
    · rw [Nat.mod_eq_of_lt hlt, show i.1 + j.1 + m - j.1 = i.1 + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    · have hsub : i.1 + j.1 - m < m := by omega
      rw [Nat.mod_eq_sub_mod (show m ≤ i.1 + j.1 by omega), Nat.mod_eq_of_lt hsub,
        show i.1 + j.1 - m + m - j.1 = i.1 by omega, Nat.mod_eq_of_lt hi])

private lemma eval_linearizedPoly_pow_two_pow {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 0 < m) (hcard : Nat.card F = 2 ^ m) (a : Fin m → F) (j : ℕ) (x : F) :
    ((linearizedPoly 2 a).eval x) ^ 2 ^ j =
      ∑ i : Fin m, a i ^ 2 ^ j * x ^ 2 ^ (j + i.1) := by
  induction j with
  | zero =>
    simp [eval_linearizedPoly]
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, sum_pow_of_card_eq_pow hm hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ, add_assoc, add_comm i.1 1,
      ← add_assoc]

/-- Over a finite field $F$ of order $2^m$ ($m > 0$), the $r$-fold evaluation iterate of
$L(x) = \sum_{i=0}^{m-1} a_i x^{2^i}$ agrees with evaluating the $2$-linearized polynomial with
coefficients `iterLinearizedCoeff hm a r`. -/
theorem eval_iterate_linearizedPoly {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 0 < m) (hcard : Nat.card F = 2 ^ m) (a : Fin m → F) (r : ℕ) (x : F) :
    (fun y : F ↦ (linearizedPoly 2 a).eval y)^[r] x =
      (linearizedPoly 2 (iterLinearizedCoeff hm a r)).eval x := by
  induction r generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, eval_linearizedPoly]
    symm
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp [iterLinearizedCoeff_zero]
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [iterLinearizedCoeff_zero, hk0]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨0, hm⟩ : Fin m)) hmem
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih ((linearizedPoly 2 a).eval x), eval_linearizedPoly]
    have hterm : ∀ j : Fin m,
        iterLinearizedCoeff hm a r j * ((linearizedPoly 2 a).eval x) ^ 2 ^ j.1 =
          ∑ k : Fin m, iterLinearizedCoeff hm a r j *
            a ⟨(k.1 + m - j.1) % m, Nat.mod_lt _ hm⟩ ^ 2 ^ (j : ℕ) * x ^ 2 ^ k.1 := by
      intro j
      rw [eval_linearizedPoly_pow_two_pow hm hcard a j.1 x, Finset.mul_sum]
      refine (Fintype.sum_equiv (cycleSubEquiv hm j)
        (fun k ↦ iterLinearizedCoeff hm a r j *
          a (cycleSubEquiv hm j k) ^ 2 ^ (j : ℕ) * x ^ 2 ^ k.1)
        (fun i ↦ iterLinearizedCoeff hm a r j * (a i ^ 2 ^ j.1 * x ^ 2 ^ (j.1 + i.1)))
        fun k ↦ ?_).symm
      dsimp only [cycleSubEquiv, Equiv.coe_fn_mk]
      rw [mul_assoc]
      congr 2
      refine pow_q_pow_eq_of_modEq hcard x ?_
      have hj : j.1 < m := j.2
      have hk : k.1 < m := k.2
      rw [Nat.ModEq, Nat.add_mod_mod, show j.1 + (k.1 + m - j.1) = k.1 + m by omega,
        Nat.add_mod_right]
    simp_rw [hterm]
    rw [Finset.sum_comm, eval_linearizedPoly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, iterLinearizedCoeff_succ]

end IteratedLinearized

/-! ### 2. $n$-Cycle and Triple-Cycle Characterizations for $2$-Linearized Polynomials -/

section LinearizedCycles

/-- Over a finite field $F$ of order $2^m$ ($m > 0$), a $2$-linearized polynomial
$L(x) = \sum_{i=0}^{m-1} a_i x^{2^i}$ is an $n$-cycle permutation polynomial ($n > 0$) if and
only if $\det(D_L) \neq 0$ and the $(k, 0)$-th Dickson cofactors satisfy
$\bar{a}_k = \det(D_L)\, c^{(n-1)}_k$ for every $k \in \mathrm{Fin}\, m$. -/
theorem wuLiu_isCyclePermPoly_iff {F : Type*} [Field F] [Finite F]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcard : Nat.card F = 2 ^ m) (a : Fin m → F) :
    IsCyclePermPoly (linearizedPoly 2 a) n ↔
      (dicksonMatrix 2 a).det ≠ 0 ∧
        ∀ k : Fin m, dicksonCofactor 2 a k =
          (dicksonMatrix 2 a).det * iterLinearizedCoeff hm a (n - 1) k := by
  constructor
  · intro hcycle
    have hperm : (linearizedPoly 2 a).IsPermutation := hcycle.isPermutation
    have hdet : (dicksonMatrix 2 a).det ≠ 0 :=
      (wuLiu_isPermutation_iff_det_ne_zero hm hcard a).mp hperm
    refine ⟨hdet, fun k ↦ ?_⟩
    have hzero : ∀ x : F,
        (∑ i : Fin m, (dicksonCofactor 2 a i -
          (dicksonMatrix 2 a).det * iterLinearizedCoeff hm a (n - 1) i) * x ^ 2 ^ i.1) = 0 := by
      intro x
      have hpred : (fun y : F ↦ (linearizedPoly 2 a).eval y)^[n - 1] x =
          hperm.toEquiv.symm x := hcycle.iterate_pred_eval_eq_symm x
      rw [eval_iterate_linearizedPoly hm hcard a (n - 1) x, eval_linearizedPoly,
        wuLiu_inv_eq hm hcard a hperm x] at hpred
      have hmul := congr_arg ((dicksonMatrix 2 a).det * ·) hpred
      rw [← mul_assoc, mul_inv_cancel₀ hdet, one_mul, Finset.mul_sum] at hmul
      have hsum :
          (∑ i : Fin m, dicksonCofactor 2 a i * x ^ 2 ^ i.1) =
            ∑ i : Fin m,
              (dicksonMatrix 2 a).det * iterLinearizedCoeff hm a (n - 1) i * x ^ 2 ^ i.1 := by
        rw [← hmul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      simp_rw [sub_mul, Finset.sum_sub_distrib, hsum, sub_self]
    have hi := eq_zero_of_sum_frobeniusPow_eq_zero hm hcard hzero k
    exact sub_eq_zero.mp hi
  · rintro ⟨hdet, hcof⟩
    have hperm : (linearizedPoly 2 a).IsPermutation :=
      (wuLiu_isPermutation_iff_det_ne_zero hm hcard a).mpr hdet
    refine ⟨hn, fun x ↦ ?_⟩
    have hpred : (fun y : F ↦ (linearizedPoly 2 a).eval y)^[n - 1] x = hperm.toEquiv.symm x := by
      rw [eval_iterate_linearizedPoly hm hcard a (n - 1) x, eval_linearizedPoly,
        wuLiu_inv_eq hm hcard a hperm x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcof k, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
    have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    conv_lhs => rw [← hn1, Function.iterate_succ_apply']
    rw [hpred, hperm.eval_toEquiv_symm]

/-- Split-sum form of the $n$-cycle characterization for $2$-linearized polynomials ($n \ge 2$),
separating the non-wrapping ($j \le k$) and wrapping ($k < j$) summation ranges. -/
theorem wuLiu_isCyclePermPoly_iff_split {F : Type*} [Field F] [Finite F]
    {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) (hcard : Nat.card F = 2 ^ m) (a : Fin m → F) :
    IsCyclePermPoly (linearizedPoly 2 a) n ↔
      (dicksonMatrix 2 a).det ≠ 0 ∧
        ∀ k : Fin m, dicksonCofactor 2 a k = (dicksonMatrix 2 a).det *
          ((∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ k.1),
              iterLinearizedCoeff hm a (n - 2) j *
                a ⟨k.1 - j.1, by omega⟩ ^ 2 ^ (j : ℕ)) +
            (∑ j ∈ (Finset.univ.filter (fun j : Fin m ↦ k.1 < j.1)).attach,
              iterLinearizedCoeff hm a (n - 2) j.1 *
                a ⟨m + k.1 - j.1.1, by have := (Finset.mem_filter.mp j.2).2; omega⟩ ^
                  2 ^ (j.1 : ℕ))) := by
  rw [wuLiu_isCyclePermPoly_iff hm (by omega) hcard a]
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  simp_rw [hn1, iterLinearizedCoeff_succ_eq_split]

/-- Over a finite field $F$ of order $2^m$ ($m > 0$), a $2$-linearized polynomial
$L(x) = \sum_{i=0}^{m-1} a_i x^{2^i}$ is a triple-cycle permutation polynomial if and only if
$\det(D_L) \neq 0$ and
$\bar{a}_k = \det(D_L) \sum_{i=0}^{m-1} a_i a_{(k - i) \bmod m}^{2^i}$ for all
$k \in \mathrm{Fin}\, m$. -/
theorem linearizedPoly_isCyclePermPoly_three_iff {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 0 < m) (hcard : Nat.card F = 2 ^ m) (a : Fin m → F) :
    IsCyclePermPoly (linearizedPoly 2 a) 3 ↔
      (dicksonMatrix 2 a).det ≠ 0 ∧
        ∀ k : Fin m, dicksonCofactor 2 a k = (dicksonMatrix 2 a).det *
          (∑ i : Fin m, a i * a ⟨(k.1 + m - i.1) % m, Nat.mod_lt _ hm⟩ ^ 2 ^ (i : ℕ)) := by
  rw [wuLiu_isCyclePermPoly_iff hm (by omega) hcard a]
  simp_rw [show (3 : ℕ) - 1 = 2 by rfl, iterLinearizedCoeff_two]

/-- Split-sum form of the triple-cycle characterization for $2$-linearized polynomials over $F$
($|F| = 2^m$, $m > 0$). -/
theorem linearizedPoly_isCyclePermPoly_three_iff_split
    {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 0 < m) (hcard : Nat.card F = 2 ^ m) (a : Fin m → F) :
    IsCyclePermPoly (linearizedPoly 2 a) 3 ↔
      (dicksonMatrix 2 a).det ≠ 0 ∧
        ∀ k : Fin m, dicksonCofactor 2 a k = (dicksonMatrix 2 a).det *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ k.1),
              a i * a ⟨k.1 - i.1, by omega⟩ ^ 2 ^ (i : ℕ)) +
            (∑ i ∈ (Finset.univ.filter (fun i : Fin m ↦ k.1 < i.1)).attach,
              a i.1 *
                a ⟨m + k.1 - i.1.1, by have := (Finset.mem_filter.mp i.2).2; omega⟩ ^
                  2 ^ (i.1 : ℕ))) := by
  rw [wuLiu_isCyclePermPoly_iff_split hm (by omega) hcard a]
  simp_rw [show (3 : ℕ) - 2 = 1 by rfl, iterLinearizedCoeff_one]

end LinearizedCycles

/-! ### 3. Two-Term $2$-Linearized Polynomials $a_0 x + a_1 x^2$ -/

section TwoTermLinearized

/-- Coefficient tuple for the two-term $2$-linearized polynomial $L(x) = a_0 x + a_1 x^2$ over a
degree-$m$ extension ($m \ge 3$), with $a_i = 0$ for $2 \le i < m$. -/
@[expose, nolint defsWithUnderscore]
def twoTermCoeff {F : Type*} [Zero F] {m : ℕ}
    (hm3 : 3 ≤ m) (a₀ a₁ : F) : Fin m → F :=
  fun i ↦
    let _ := hm3
    if i.1 = 0 then a₀ else if i.1 = 1 then a₁ else 0

/-- Definitional unfolding of `twoTermCoeff`. -/
theorem twoTermCoeff_def {F : Type*} [Zero F] {m : ℕ} (hm3 : 3 ≤ m) (a₀ a₁ : F) :
    twoTermCoeff hm3 a₀ a₁ = fun i ↦ if i.1 = 0 then a₀ else if i.1 = 1 then a₁ else 0 :=
  rfl

/-- Pointwise evaluation of `twoTermCoeff`. -/
@[simp, grind =]
theorem twoTermCoeff_apply {F : Type*} [Zero F] {m : ℕ} (hm3 : 3 ≤ m) (a₀ a₁ : F) (i : Fin m) :
    twoTermCoeff hm3 a₀ a₁ i = if i.1 = 0 then a₀ else if i.1 = 1 then a₁ else 0 :=
  rfl

private lemma twoTermCoeff_eq_a0 {F : Type*} [Zero F] {m : ℕ} (hm3 : 3 ≤ m) (a₀ a₁ : F)
    {i : Fin m} (hi : i.1 = 0) : twoTermCoeff hm3 a₀ a₁ i = a₀ := by
  simp [hi]

private lemma twoTermCoeff_eq_a1 {F : Type*} [Zero F] {m : ℕ} (hm3 : 3 ≤ m) (a₀ a₁ : F)
    {i : Fin m} (hi : i.1 = 1) : twoTermCoeff hm3 a₀ a₁ i = a₁ := by
  simp [hi]

private lemma twoTermCoeff_eq_zero {F : Type*} [Zero F] {m : ℕ} (hm3 : 3 ≤ m) (a₀ a₁ : F)
    {i : Fin m} (hi0 : i.1 ≠ 0) (hi1 : i.1 ≠ 1) : twoTermCoeff hm3 a₀ a₁ i = 0 := by
  simp [hi0, hi1]

/-- Evaluation of the two-term $2$-linearized polynomial `linearizedPoly 2 (twoTermCoeff hm3 a₀ a₁)`
at $x \in F$ equals $a_0 x + a_1 x^2$. -/
theorem eval_linearizedPoly_twoTermCoeff {F : Type*} [CommRing F] {m : ℕ}
    (hm3 : 3 ≤ m) (a₀ a₁ x : F) :
    (linearizedPoly 2 (twoTermCoeff hm3 a₀ a₁)).eval x = a₀ * x + a₁ * x ^ 2 := by
  rw [eval_linearizedPoly]
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by
    have := congr_arg Fin.val h
    simp [i₀, i₁] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ i₁⟩)]
  have hrest :
      (∑ i ∈ (Finset.univ.erase i₀).erase i₁,
        twoTermCoeff hm3 a₀ a₁ i * x ^ 2 ^ i.1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases Finset.mem_erase.mp hi with ⟨hne1, hi'⟩
    rcases Finset.mem_erase.mp hi' with ⟨hne0, _⟩
    have h0 : i.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
    have h1 : i.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
    rw [twoTermCoeff_eq_zero hm3 a₀ a₁ h0 h1, zero_mul]
  rw [hrest, add_zero, twoTermCoeff_eq_a0 hm3 a₀ a₁ rfl, twoTermCoeff_eq_a1 hm3 a₀ a₁ rfl]
  simp [i₀, i₁]

/-- Two-fold composition of $L(x) = a_0 x + a_1 x^2$ over a commutative ring $F$ of
characteristic $2$: $L(L(x)) = a_0^2 x + (a_0 a_1 + a_1 a_0^2) x^2 + a_1^3 x^4$. -/
theorem eval_iterate_two_twoTermLinearized {F : Type*} [CommRing F] [CharP F 2]
    {m : ℕ} (hm3 : 3 ≤ m) (a₀ a₁ x : F) :
    (linearizedPoly 2 (twoTermCoeff hm3 a₀ a₁)).eval
        ((linearizedPoly 2 (twoTermCoeff hm3 a₀ a₁)).eval x) =
      a₀ ^ 2 * x + (a₀ * a₁ + a₁ * a₀ ^ 2) * x ^ 2 + a₁ ^ 3 * x ^ 4 := by
  rw [eval_linearizedPoly_twoTermCoeff, eval_linearizedPoly_twoTermCoeff]
  have hsq : (a₀ * x + a₁ * x ^ 2) ^ 2 = (a₀ * x) ^ 2 + (a₁ * x ^ 2) ^ 2 :=
    add_pow_char (a₀ * x) (a₁ * x ^ 2) 2
  rw [hsq]
  ring

/-- Alias for `eval_iterate_two_twoTermLinearized`. -/
theorem twoTermLinearized_eval_two {F : Type*} [CommRing F] [CharP F 2]
    {m : ℕ} (hm3 : 3 ≤ m) (a₀ a₁ x : F) :
    (linearizedPoly 2 (twoTermCoeff hm3 a₀ a₁)).eval
        ((linearizedPoly 2 (twoTermCoeff hm3 a₀ a₁)).eval x) =
      a₀ ^ 2 * x + (a₀ * a₁ + a₁ * a₀ ^ 2) * x ^ 2 + a₁ ^ 3 * x ^ 4 :=
  eval_iterate_two_twoTermLinearized hm3 a₀ a₁ x

private lemma iterLinearizedCoeff_two_twoTermCoeff {F : Type*} [CommRing F]
    {m : ℕ} (hm3 : 3 ≤ m) (a₀ a₁ : F) (k : Fin m) :
    iterLinearizedCoeff (by omega : 0 < m) (twoTermCoeff hm3 a₀ a₁) 2 k =
      if k.1 = 0 then a₀ ^ 2 else if k.1 = 1 then a₀ * a₁ + a₁ * a₀ ^ 2
      else if k.1 = 2 then a₁ ^ 3 else 0 := by
  rw [iterLinearizedCoeff_two (by omega : 0 < m)]
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, by omega⟩
  have hj₁₀ : j₁ ≠ j₀ := fun h ↦ by
    have := congr_arg Fin.val h
    simp [j₀, j₁] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₁₀, Finset.mem_univ j₁⟩)]
  have hrest :
      (∑ j ∈ (Finset.univ.erase j₀).erase j₁,
        twoTermCoeff hm3 a₀ a₁ j *
          twoTermCoeff hm3 a₀ a₁ ⟨(k.1 + m - j.1) % m, Nat.mod_lt _ (by omega)⟩ ^
            2 ^ (j : ℕ)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases Finset.mem_erase.mp hj with ⟨hne1, hj'⟩
    rcases Finset.mem_erase.mp hj' with ⟨hne0, _⟩
    have h0 : j.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
    have h1 : j.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
    rw [twoTermCoeff_eq_zero hm3 a₀ a₁ h0 h1, zero_mul]
  rw [hrest, add_zero, twoTermCoeff_eq_a0 hm3 a₀ a₁ (rfl : j₀.1 = 0),
    twoTermCoeff_eq_a1 hm3 a₀ a₁ (rfl : j₁.1 = 1)]
  have hk : k.1 < m := k.2
  have hj0_val : j₀.1 = 0 := rfl
  have hj1_val : j₁.1 = 1 := rfl
  have hj0_pow : 2 ^ (j₀ : ℕ) = 1 := rfl
  have hj1_pow : 2 ^ (j₁ : ℕ) = 2 := rfl
  rw [hj0_val, hj1_val, hj0_pow, hj1_pow]
  by_cases hk0 : k.1 = 0
  · split_ifs
    have h0 : (⟨(k.1 + m - 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 = 0 := by
      simp [hk0]
    have h1_0 : (⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 ≠ 0 := by
      simp [hk0, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      omega
    have h1_1 : (⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 ≠ 1 := by
      simp [hk0, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      omega
    rw [twoTermCoeff_eq_a0 hm3 a₀ a₁ h0, twoTermCoeff_eq_zero hm3 a₀ a₁ h1_0 h1_1]
    ring
  · split_ifs with hk1 hk2
    · have h0 : (⟨(k.1 + m - 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 = 1 := by
        simp [hk1, Nat.mod_eq_of_lt (show 1 < m by omega)]
      have h1 : (⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 = 0 := by
        simp [hk1]
      rw [twoTermCoeff_eq_a1 hm3 a₀ a₁ h0, twoTermCoeff_eq_a0 hm3 a₀ a₁ h1]
      ring
    · have h0_0 : (⟨(k.1 + m - 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 ≠ 0 := by
        simp [hk2, Nat.mod_eq_of_lt (show 2 < m by omega)]
      have h0_1 : (⟨(k.1 + m - 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 ≠ 1 := by
        simp [hk2, Nat.mod_eq_of_lt (show 2 < m by omega)]
      have h1 : (⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 = 1 := by
        simp [hk2, show 2 + m - 1 = 1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show 1 < m by omega)]
      rw [twoTermCoeff_eq_zero hm3 a₀ a₁ h0_0 h0_1, twoTermCoeff_eq_a1 hm3 a₀ a₁ h1]
      ring
    · have h0_0 : (⟨(k.1 + m - 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 ≠ 0 := by
        simp [Nat.mod_eq_of_lt hk, hk0]
      have h0_1 : (⟨(k.1 + m - 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 ≠ 1 := by
        simp [Nat.mod_eq_of_lt hk, hk1]
      have h1_0 : (⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 ≠ 0 := by
        simp [show k.1 + m - 1 = (k.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show k.1 - 1 < m by omega)]
        omega
      have h1_1 : (⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).1 ≠ 1 := by
        simp [show k.1 + m - 1 = (k.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show k.1 - 1 < m by omega)]
        omega
      rw [twoTermCoeff_eq_zero hm3 a₀ a₁ h0_0 h0_1, twoTermCoeff_eq_zero hm3 a₀ a₁ h1_0 h1_1]
      ring

/-- Over a finite field $F$ of order $2^m$ ($m \ge 3$), the two-term $2$-linearized polynomial
$L(x) = a_0 x + a_1 x^2$ is a triple-cycle permutation polynomial if and only if $\det(D_L) \neq 0$
and the $(k, 0)$-th Dickson cofactors satisfy
$\bar{a}_0 = \det(D_L)\, a_0^2$, $\bar{a}_1 = \det(D_L)(a_0 a_1 + a_1 a_0^2)$,
$\bar{a}_2 = \det(D_L)\, a_1^3$, and $\bar{a}_k = 0$ for $3 \le k \le m - 1$. -/
theorem twoTermLinearized_isCyclePermPoly_three_iff
    {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm3 : 3 ≤ m) (hcard : Nat.card F = 2 ^ m) (a₀ a₁ : F) :
    IsCyclePermPoly (linearizedPoly 2 (twoTermCoeff hm3 a₀ a₁)) 3 ↔
      (dicksonMatrix 2 (twoTermCoeff hm3 a₀ a₁)).det ≠ 0 ∧
        ∀ k : Fin m, dicksonCofactor 2 (twoTermCoeff hm3 a₀ a₁) k =
          (dicksonMatrix 2 (twoTermCoeff hm3 a₀ a₁)).det *
            (if k.1 = 0 then a₀ ^ 2 else if k.1 = 1 then a₀ * a₁ + a₁ * a₀ ^ 2
            else if k.1 = 2 then a₁ ^ 3 else 0) := by
  rw [wuLiu_isCyclePermPoly_iff (by omega : 0 < m) (by omega : 0 < 3) hcard]
  simp_rw [show (3 : ℕ) - 1 = 2 by rfl, iterLinearizedCoeff_two_twoTermCoeff]

/-- Non-vacuity benchmark over $\mathbb{F}_8$: $L(x) = x^2$ ($a_0 = 0, a_1 = 1$) is a triple-cycle
permutation polynomial over `GaloisField 2 3`, witnessing joint satisfiability of the Dickson
determinant and cofactor conditions for $m = 3$. -/
theorem frobenius_gf8_isCyclePermPoly_three :
    IsCyclePermPoly (linearizedPoly 2 (twoTermCoeff (le_refl 3) (0 : GaloisField 2 3) 1)) 3 ∧
      (dicksonMatrix 2 (twoTermCoeff (le_refl 3) (0 : GaloisField 2 3) 1)).det ≠ 0 := by
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Nat.card (GaloisField 2 3) = 2 ^ 3 := GaloisField.card 2 3 (by decide)
  have hcycle :
      IsCyclePermPoly (linearizedPoly 2 (twoTermCoeff (le_refl 3) (0 : GaloisField 2 3) 1)) 3 := by
    refine ⟨by omega, fun x ↦ ?_⟩
    have hev : ∀ y : GaloisField 2 3,
        (linearizedPoly 2 (twoTermCoeff (le_refl 3) (0 : GaloisField 2 3) 1)).eval y = y ^ 2 := by
      intro y
      rw [eval_linearizedPoly_twoTermCoeff]
      ring
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hev]
    calc ((x ^ 2) ^ 2) ^ 2 = x ^ (2 ^ 3) := by ring
      _ = x ^ Fintype.card (GaloisField 2 3) := by rw [← hcard, Nat.card_eq_fintype_card]
      _ = x := FiniteField.pow_card x
  exact ⟨hcycle, ((twoTermLinearized_isCyclePermPoly_three_iff (le_refl 3) hcard 0 1).mp hcycle).1⟩

/-- Counterexample over $\mathbb{F}_8$ (`GaloisField 2 3`, $m = 3$) to the unadjusted
two-term triple-cycle formula: for $L(x) = x^2$ ($a_0 = 0, a_1 = 1$), $L$ is a triple-cycle
permutation polynomial with $\det(D_L) \neq 0$ and $\bar{a}_0 = 0$, whereas
$\det(D_L)(a_0^2 + (a_0 a_1 + a_1 a_0^2) + a_1^3) = \det(D_L) \neq 0$. -/
theorem twoTermLinearized_erratum_counterexample_gf8 :
    let a : Fin 3 → GaloisField 2 3 := twoTermCoeff (le_refl 3) 0 1
    IsCyclePermPoly (linearizedPoly 2 a) 3 ∧
      (dicksonMatrix 2 a).det ≠ 0 ∧
      dicksonCofactor 2 a 0 ≠
        (dicksonMatrix 2 a).det * ((0 : GaloisField 2 3) ^ 2 + (0 * 1 + 1 * 0 ^ 2) + 1 ^ 3) := by
  intro a
  have hcard : Nat.card (GaloisField 2 3) = 2 ^ 3 := GaloisField.card 2 3 (by decide)
  obtain ⟨hcycle, hdet⟩ := frobenius_gf8_isCyclePermPoly_three
  have hcof0 : dicksonCofactor 2 a 0 = 0 := by
    simpa using
      ((twoTermLinearized_isCyclePermPoly_three_iff (le_refl 3) hcard 0 1).mp hcycle).2 0
  refine ⟨hcycle, hdet, ?_⟩
  rw [hcof0]
  have hone : ((0 : GaloisField 2 3) ^ 2 + (0 * 1 + 1 * 0 ^ 2) + 1 ^ 3) = 1 := by ring
  rw [hone, mul_one]
  exact hdet.symm

/-- Counterexample over $\mathbb{F}_8$ (`GaloisField 2 3`, $m = 3$) to the $m + 1 - i$
wrap-around index: for $L(x) = x^4$ ($a_0 = a_1 = 0, a_2 = 1$), $L$ is a triple-cycle
permutation polynomial with $\det(D_L) \neq 0$ and $\bar{a}_0 = 0$, whereas using
$m + 1 - i$ in place of $m + k - i$ at $k = 0$ yields $\det(D_L) \neq 0$. -/
theorem wrapIndex_erratum_counterexample_gf8 :
    let a : Fin 3 → GaloisField 2 3 := fun i ↦ if i.1 = 2 then 1 else 0
    IsCyclePermPoly (linearizedPoly 2 a) 3 ∧
      (dicksonMatrix 2 a).det ≠ 0 ∧
      dicksonCofactor 2 a 0 ≠
        (dicksonMatrix 2 a).det *
          (a 0 * a 0 ^ 1 +
            (a 1 * a ⟨(3 + 1 - 1) % 3, by decide⟩ ^ 2 +
              a 2 * a ⟨(3 + 1 - 2) % 3, by decide⟩ ^ 4)) := by
  intro a
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Nat.card (GaloisField 2 3) = 2 ^ 3 := GaloisField.card 2 3 (by decide)
  have hcycle : IsCyclePermPoly (linearizedPoly 2 a) 3 := by
    refine ⟨by omega, fun x ↦ ?_⟩
    have hev : ∀ y : GaloisField 2 3, (linearizedPoly 2 a).eval y = y ^ 4 := by
      intro y
      rw [eval_linearizedPoly, Fin.sum_univ_three]
      simp [a]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hev]
    have h8 : x ^ 8 = x := by
      calc x ^ 8 = x ^ (2 ^ 3) := by ring
        _ = x ^ Fintype.card (GaloisField 2 3) := by rw [← hcard, Nat.card_eq_fintype_card]
        _ = x := FiniteField.pow_card x
    calc ((x ^ 4) ^ 4) ^ 4 = ((x ^ 8) ^ 8) := by ring
      _ = x := by rw [h8, h8]
  obtain ⟨hdet, hcof⟩ :=
    (linearizedPoly_isCyclePermPoly_three_iff (by omega : 0 < 3) hcard a).mp hcycle
  have hcof0 : dicksonCofactor 2 a 0 = 0 := by
    have h := hcof 0
    rw [Fin.sum_univ_three] at h
    simpa [a] using h
  have hrhs :
      a 0 * a 0 ^ 1 +
        (a 1 * a ⟨(3 + 1 - 1) % 3, by decide⟩ ^ 2 +
          a 2 * a ⟨(3 + 1 - 2) % 3, by decide⟩ ^ 4) = 1 := by
    simp [a]
  refine ⟨hcycle, hdet, ?_⟩
  rw [hcof0, hrhs, mul_one]
  exact hdet.symm

end TwoTermLinearized

end Papers.arxiv_2506_21936

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Guimarães,
   "Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra:
   a survey", arXiv:2508.15628, https://arxiv.org/abs/2508.15628. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15628.DualityAndTypes
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Grassmann Automorphisms of Type 3 (Method B)

This module formalizes ordered generator product identities and Method B of Section 3.3 in
Alan Guimarães, *Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann
algebra: a survey* (`arXiv:2508.15628`), all proved under standard Lean axioms:

1. **Ordered generator product lemmas**: anticommutation sign law
   $e_j (e_1 \cdots e_m) = (-1)^m (e_1 \cdots e_m) e_j$, annihilation when $j \le m$, square-zero
   property for $m \ge 1$, and identification of $(e_1 \cdots e_m) e_n$ ($m < n$) with the
   monomial basis element $B_E(\{1, \dots, m, n\})$.
2. **Method B (Section 3.3)**: for $k \ge 0$, odd $t \ge 1$, and nonzero scalars
   $(\lambda_n)_{n > k+t}$ (constant on $\{n \mid k + t < n\}$ when $k$ is even), the generator
   assignment $\varphi(e_n) = e_n$ ($1 \le n \le k$), $-e_n$ ($k < n \le k+t$), and
   $-e_n + \lambda_n e_1 \cdots e_{k+t} e_n$ ($n > k+t$) defines an involutive automorphism of
   type 3 with adapted basis `b` and eigenvector index set $\{1, \dots, k+t\}$, canonical type if
   and only if $k$ is odd, and explicit homogeneous component subspaces.

## Main declarations

- `Papers.arxiv_2508_15628.grassmannGen_mul_orderedGenProd`,
  `Papers.arxiv_2508_15628.grassmannGen_mul_orderedGenProd_eq_zero`,
  `Papers.arxiv_2508_15628.orderedGenProd_mul_grassmannGen_eq_zero`,
  `Papers.arxiv_2508_15628.orderedGenProd_mul_self`,
  `Papers.arxiv_2508_15628.orderedGenProd_mul_grassmannGen_eq_basis`: algebraic identities for
  initial ordered generator products $e_1 \cdots e_m$.
- `Papers.arxiv_2508_15628.methodBPrefix`, `Papers.arxiv_2508_15628.methodBGenMap`,
  `Papers.arxiv_2508_15628.methodB_antiComm`, `Papers.arxiv_2508_15628.methodB_antiComm_iff`,
  `Papers.arxiv_2508_15628.methodB_involutive`,
  `Papers.arxiv_2508_15628.methodBAut`, `Papers.arxiv_2508_15628.methodBAut_involutive`,
  `Papers.arxiv_2508_15628.methodBAut_isType3`,
  `Papers.arxiv_2508_15628.methodBAut_components`,
  `Papers.arxiv_2508_15628.methodBAut_components_two`,
  `Papers.arxiv_2508_15628.erratum_methodB_odd_span_generator`,
  `Papers.arxiv_2508_15628.not_isCanonicalType_methodBAut_of_even`,
  `Papers.arxiv_2508_15628.isCanonicalType_methodBAut_of_odd`,
  `Papers.arxiv_2508_15628.erratum_methodB_even_k_nonconstant_lam`: Method B type-3
  automorphisms, homogeneous subspaces, canonical-type parity criterion, and source discrepancy
  witnesses.

## Source correspondence

Cites `Automorphism_and_gradings_-_a_survey.tex`
(`arXiv:2508.15628`):

- Section 3.3 (lines 571–620): Method B construction of type-3 automorphisms, involutivity,
  homogeneous components, and non-canonical type when $k$ is even — `methodBPrefix`,
  `methodBGenMap`, `methodB_antiComm`, `methodB_antiComm_iff`, `methodB_involutive`,
  `methodBAut`, `methodBAut_isType3`, `methodBAut_components`, `methodBAut_components_two`,
  `erratum_methodB_odd_span_generator`, `not_isCanonicalType_methodBAut_of_even`,
  `isCanonicalType_methodBAut_of_odd`.

## Formalization Notes

- Section 3.3, lines 584–599 (`arXiv:2508.15628`): for Method B, the text requires only
  $\lambda_n \neq 0$ for $n > k+t$ and asserts $\varphi(e_i)\varphi(e_j) + \varphi(e_j)\varphi(e_i)
  = 0$ for all $i, j$. In fact, for $i, j > k+t$,
  $\varphi(e_i)\varphi(e_j) + \varphi(e_j)\varphi(e_i) =
  (1 - (-1)^{k+t})(\lambda_j - \lambda_i) e_1 \cdots e_{k+t} e_i e_j$, which vanishes for all
  $i, j > k+t$ if and only if either $k$ is odd (so $k+t$ is even) or $\lambda$ is constant on
  $\{n \mid n > k+t\}$ (as in line 615 and Example 10, where $\lambda_n = 2$).
  `methodBGenMap_mul_add_of_gt` proves the exact identity, `methodB_antiComm_iff` proves this
  disjunction is both necessary and sufficient, and `erratum_methodB_even_k_nonconstant_lam`
  exhibits the non-anticommuting witness on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` for $k = 0$, $t = 1$,
  $\lambda_2 = 1$, $\lambda_3 = 2$.
- Section 3.3, line 615 (`arXiv:2508.15628`): the text writes
  `$E_{1,\varphi} \supset \mathrm{span}_F\{e_{k+1}, \ldots, e_{k+t}, e_n - e_1 \cdots e_k e_{k+1}
  \cdots e_{k+t} e_n \mid n > k+t\}$`, omitting the scalar factor $\frac{1}{2}\lambda_n$ in the
  tail terms. Since $\varphi(e_n) = -e_n + \lambda_n e_1 \cdots e_{k+t} e_n$ and
  $\varphi(e_1 \cdots e_{k+t} e_n) = e_1 \cdots e_{k+t} e_n$, the true $-1$-eigenvectors are
  $e_n - \frac{1}{2}\lambda_n e_1 \cdots e_{k+t} e_n$ (`methodBAut_components`), matching line 615
  when $\lambda_n = 2$ (`methodBAut_components_two`). `erratum_methodB_odd_span_generator` exhibits
  the witness on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` with $k = 0$, $t = 1$, and $\lambda_n = 1$, where
  $e_2 - e_1 e_2 \notin E_{1,\varphi}$.
-/

public section

namespace Papers.arxiv_2508_15628

/-! ### 1. Algebraic identities for initial ordered generator products -/

section OrderedGenProdLemmas

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- Commuting `grassmannGen b j` past `orderedGenProd b m` ($e_1 \cdots e_m$) multiplies by
$(-1)^m$. -/
theorem grassmannGen_mul_orderedGenProd (b : Module.Basis ℕ+ F L) (j : ℕ+) (m : ℕ) :
    grassmannGen b j * orderedGenProd b m =
      (-1 : F) ^ m • (orderedGenProd b m * grassmannGen b j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let k : ℕ+ := ⟨m + 1, Nat.succ_pos _⟩
    have hsucc : orderedGenProd b (m + 1) = orderedGenProd b m * grassmannGen b k :=
      orderedGenProd_succ b m
    rw [hsucc, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, grassmannGen_mul_eq_neg_mul b j k,
      mul_neg, smul_neg, pow_succ, mul_neg_one, neg_smul, mul_assoc]

/-- If `(j : ℕ) ≤ m`, then `grassmannGen b j * orderedGenProd b m = 0`. -/
theorem grassmannGen_mul_orderedGenProd_eq_zero (b : Module.Basis ℕ+ F L) {j : ℕ+} {m : ℕ}
    (hj : (j : ℕ) ≤ m) :
    grassmannGen b j * orderedGenProd b m = 0 := by
  induction m with
  | zero =>
    have := j.pos
    omega
  | succ m ih =>
    rw [orderedGenProd_succ, ← mul_assoc]
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [ih (Nat.lt_succ_iff.mp hlt), zero_mul]
    · have hj_eq : j = ⟨m + 1, Nat.succ_pos _⟩ := PNat.eq heq
      rw [← hj_eq, grassmannGen_mul_orderedGenProd, smul_mul_assoc, mul_assoc,
        grassmannGen_mul_self, mul_zero, smul_zero]

/-- If `(j : ℕ) ≤ m`, then `orderedGenProd b m * grassmannGen b j = 0`. -/
theorem orderedGenProd_mul_grassmannGen_eq_zero (b : Module.Basis ℕ+ F L) {j : ℕ+} {m : ℕ}
    (hj : (j : ℕ) ≤ m) :
    orderedGenProd b m * grassmannGen b j = 0 := by
  have h0 := grassmannGen_mul_orderedGenProd_eq_zero b hj
  rw [grassmannGen_mul_orderedGenProd, smul_eq_zero] at h0
  rcases h0 with hpow | hprod
  · exact absurd hpow (pow_ne_zero m (by norm_num))
  · exact hprod

/-- Every nonempty initial ordered product `orderedGenProd b m` ($m > 0$) squares to zero. -/
theorem orderedGenProd_mul_self (b : Module.Basis ℕ+ F L) {m : ℕ} (hm : 0 < m) :
    orderedGenProd b m * orderedGenProd b m = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  conv_lhs =>
    arg 1
    rw [orderedGenProd_succ]
  rw [mul_assoc,
    grassmannGen_mul_orderedGenProd_eq_zero b (j := ⟨r + 1, Nat.succ_pos _⟩) (le_refl (r + 1)),
    mul_zero]

/-- When `m < (n : ℕ)`, `orderedGenProd b m * grassmannGen b n` equals the sorted exterior
monomial basis element `monomialBasis b (insert n (orderedGenFinset m))`. -/
theorem orderedGenProd_mul_grassmannGen_eq_basis (b : Module.Basis ℕ+ F L) {m : ℕ} {n : ℕ+}
    (hm : m < (n : ℕ)) :
    orderedGenProd b m * grassmannGen b n =
      monomialBasis b (insert n (orderedGenFinset m)) := by
  have hnotmem : n ∉ orderedGenFinset m := by
    rw [mem_orderedGenFinset_iff]
    omega
  have hlt_all : ∀ x ∈ orderedGenFinset m, x < n := fun x hx ↦ by
    rw [mem_orderedGenFinset_iff] at hx
    exact (lt_of_le_of_lt hx hm : (x : ℕ) < (n : ℕ))
  have hperm :
      List.Perm ((insert n (orderedGenFinset m)).sort (· ≤ ·))
        ((orderedGenFinset m).sort (· ≤ ·) ++ [n]) := by
    refine List.Perm.trans ?_ (List.perm_append_singleton n _).symm
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, ← Multiset.cons_coe, Finset.sort_eq,
      Finset.insert_val_of_notMem hnotmem]
  have hpair2 : ((orderedGenFinset m).sort (· ≤ ·) ++ [n]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort (orderedGenFinset m) (· ≤ ·), List.pairwise_singleton _ _,
      fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    rw [Finset.mem_sort] at hx
    exact le_of_lt (hlt_all x hx)
  have hsort :
      (insert n (orderedGenFinset m)).sort (· ≤ ·) =
        (orderedGenFinset m).sort (· ≤ ·) ++ [n] :=
    hperm.eq_of_pairwise' (Finset.pairwise_sort (insert n (orderedGenFinset m)) (· ≤ ·)) hpair2
  rw [monomialBasis_eq_prod_sort, hsort, List.map_append, List.prod_append,
    ← monomialBasis_eq_prod_sort, ← orderedGenProd_eq_monomialBasis, List.map_singleton,
    List.prod_singleton]

end OrderedGenProdLemmas

/-! ### 2. Section 3.3: Concrete automorphisms of type 3 (Method B) -/

section MethodB

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- The prefix word $e_1 \cdots e_k e_{k+1} \cdots e_{k+t} = e_1 \cdots e_{k+t}$ used in
Method B. -/
@[expose] noncomputable def methodBPrefix (b : Module.Basis ℕ+ F L) (k t : ℕ) :
    ExteriorAlgebra F L :=
  orderedGenProd b (k + t)

/-- Definitional unfolding of `methodBPrefix`. -/
theorem methodBPrefix_def (b : Module.Basis ℕ+ F L) (k t : ℕ) :
    methodBPrefix b k t = orderedGenProd b (k + t) := rfl

/-- The generator assignment $\varphi(e_n)$ of Method B: `grassmannGen b n` for $1 \le n \le k$,
`-grassmannGen b n` for $k < n \le k+t$, and
`-grassmannGen b n + lam n • (methodBPrefix b k t * grassmannGen b n)` for $n > k+t$. -/
@[expose] noncomputable def methodBGenMap (b : Module.Basis ℕ+ F L) (k t : ℕ) (lam : ℕ+ → F)
    (n : ℕ+) : ExteriorAlgebra F L :=
  if (n : ℕ) ≤ k then grassmannGen b n
  else if (n : ℕ) ≤ k + t then -grassmannGen b n
  else -grassmannGen b n + lam n • (methodBPrefix b k t * grassmannGen b n)

/-- Definitional unfolding of `methodBGenMap`. -/
theorem methodBGenMap_def (b : Module.Basis ℕ+ F L) (k t : ℕ) (lam : ℕ+ → F) (n : ℕ+) :
    methodBGenMap b k t lam n =
      if (n : ℕ) ≤ k then grassmannGen b n
      else if (n : ℕ) ≤ k + t then -grassmannGen b n
      else -grassmannGen b n + lam n • (methodBPrefix b k t * grassmannGen b n) := rfl

/-- Evaluation of `methodBGenMap` for $1 \le n \le k$. -/
theorem methodBGenMap_of_le (b : Module.Basis ℕ+ F L) (k t : ℕ) (lam : ℕ+ → F) {n : ℕ+}
    (hn : (n : ℕ) ≤ k) :
    methodBGenMap b k t lam n = grassmannGen b n :=
  ite_eq_left_iff.mpr fun h ↦ absurd hn h

/-- Evaluation of `methodBGenMap` for $k < n \le k + t$. -/
theorem methodBGenMap_of_lt_le (b : Module.Basis ℕ+ F L) (k t : ℕ) (lam : ℕ+ → F) {n : ℕ+}
    (hk : k < (n : ℕ)) (hkt : (n : ℕ) ≤ k + t) :
    methodBGenMap b k t lam n = -grassmannGen b n := by
  rw [methodBGenMap_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hk)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hkt h)]

/-- Evaluation of `methodBGenMap` for $n > k + t$. -/
theorem methodBGenMap_of_gt (b : Module.Basis ℕ+ F L) (k t : ℕ) (lam : ℕ+ → F) {n : ℕ+}
    (hkt : k + t < (n : ℕ)) :
    methodBGenMap b k t lam n =
      -grassmannGen b n + lam n • (methodBPrefix b k t * grassmannGen b n) := by
  rw [methodBGenMap_def, ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hkt))]

/-- Exact anticommutator formula for two tail generators $i, j > k + t$ in Method B:
$\varphi(e_i)\varphi(e_j) + \varphi(e_j)\varphi(e_i) =
(1 - (-1)^{k+t})(\lambda_j - \lambda_i) e_1 \cdots e_{k+t} e_i e_j$. -/
theorem methodBGenMap_mul_add_of_gt (b : Module.Basis ℕ+ F L) {k t : ℕ} (ht : Odd t)
    (lam : ℕ+ → F) {i j : ℕ+} (hi : k + t < (i : ℕ)) (hj : k + t < (j : ℕ)) :
    methodBGenMap b k t lam i * methodBGenMap b k t lam j +
      methodBGenMap b k t lam j * methodBGenMap b k t lam i =
      (1 - (-1 : F) ^ (k + t)) • (lam j - lam i) •
        (methodBPrefix b k t * grassmannGen b i * grassmannGen b j) := by
  have hkt_pos : 0 < k + t := by obtain ⟨r, rfl⟩ := ht; omega
  let w := methodBPrefix b k t
  have hw_sq : w * w = 0 := orderedGenProd_mul_self b hkt_pos
  have hww : ∀ a c : ℕ+, (w * grassmannGen b a) * (w * grassmannGen b c) = 0 := fun a c ↦ by
    calc
      (w * grassmannGen b a) * (w * grassmannGen b c)
        = w * (grassmannGen b a * w) * grassmannGen b c := by simp only [mul_assoc]
      _ = w * ((-1 : F) ^ (k + t) • (w * grassmannGen b a)) * grassmannGen b c := by
          dsimp only [w]
          rw [methodBPrefix_def, grassmannGen_mul_orderedGenProd b a (k + t)]
      _ = (-1 : F) ^ (k + t) • ((w * w) * (grassmannGen b a * grassmannGen b c)) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = 0 := by rw [hw_sq, zero_mul, smul_zero]
  have hew : ∀ a c : ℕ+,
      (-grassmannGen b a) * (lam c • (w * grassmannGen b c)) +
        (lam c • (w * grassmannGen b c)) * (-grassmannGen b a) =
      (1 - (-1 : F) ^ (k + t)) • lam c • (w * grassmannGen b a * grassmannGen b c) := by
    intro a c
    have h1 : (-grassmannGen b a) * (lam c • (w * grassmannGen b c)) =
        -((-1 : F) ^ (k + t) • lam c • (w * grassmannGen b a * grassmannGen b c)) := by
      dsimp only [w]
      rw [neg_mul, mul_smul_comm, ← mul_assoc, methodBPrefix_def,
        grassmannGen_mul_orderedGenProd b a (k + t), smul_mul_assoc, mul_assoc, smul_comm]
    have h2 : (lam c • (w * grassmannGen b c)) * (-grassmannGen b a) =
        lam c • (w * grassmannGen b a * grassmannGen b c) := by
      rw [mul_neg, smul_mul_assoc, mul_assoc, grassmannGen_mul_eq_neg_mul b c a, mul_neg,
        smul_neg, neg_neg, mul_assoc]
    rw [h1, h2, sub_smul, one_smul, sub_eq_add_neg, add_comm]
  rw [methodBGenMap_of_gt b k t lam hi, methodBGenMap_of_gt b k t lam hj]
  change (-grassmannGen b i + lam i • (w * grassmannGen b i)) *
      (-grassmannGen b j + lam j • (w * grassmannGen b j)) +
    (-grassmannGen b j + lam j • (w * grassmannGen b j)) *
      (-grassmannGen b i + lam i • (w * grassmannGen b i)) = _
  have hexpand :
      (-grassmannGen b i + lam i • (w * grassmannGen b i)) *
        (-grassmannGen b j + lam j • (w * grassmannGen b j)) +
      (-grassmannGen b j + lam j • (w * grassmannGen b j)) *
        (-grassmannGen b i + lam i • (w * grassmannGen b i)) =
      (grassmannGen b i * grassmannGen b j + grassmannGen b j * grassmannGen b i) +
      ((-grassmannGen b i) * (lam j • (w * grassmannGen b j)) +
        (lam j • (w * grassmannGen b j)) * (-grassmannGen b i)) +
      ((-grassmannGen b j) * (lam i • (w * grassmannGen b i)) +
        (lam i • (w * grassmannGen b i)) * (-grassmannGen b j)) +
      (lam i * lam j) • ((w * grassmannGen b i) * (w * grassmannGen b j)) +
      (lam j * lam i) • ((w * grassmannGen b j) * (w * grassmannGen b i)) := by
    simp only [add_mul, mul_add, neg_mul_neg, smul_mul_smul_comm]
    abel
  rw [hexpand, grassmannGen_mul_add, zero_add, hww i j, hww j i, smul_zero, smul_zero,
    add_zero, add_zero, hew i j, hew j i]
  have hswap_ij : w * grassmannGen b j * grassmannGen b i =
      -(w * grassmannGen b i * grassmannGen b j) := by
    rw [mul_assoc, grassmannGen_mul_eq_neg_mul b j i, mul_neg, mul_assoc]
  rw [hswap_ij, smul_neg, smul_neg, ← sub_eq_add_neg, ← smul_sub, ← sub_smul]

/-- Source discrepancy witness on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` for Section 3.3, line 598:
for $k = 0$, $t = 1$ (odd), and nonzero scalars $\lambda_2 = 1$, $\lambda_3 = 2$, the tail
generators $e_2, e_3$ fail to anticommute under `methodBGenMap`. -/
theorem erratum_methodB_even_k_nonconstant_lam :
    let b : Module.Basis ℕ+ ℚ (ℕ+ →₀ ℚ) := Finsupp.basisSingleOne
    let lam : ℕ+ → ℚ := fun n ↦ if n = 2 then 1 else 2
    (∀ n : ℕ+, 0 + 1 < (n : ℕ) → lam n ≠ 0) ∧
      methodBGenMap b 0 1 lam 2 * methodBGenMap b 0 1 lam 3 +
        methodBGenMap b 0 1 lam 3 * methodBGenMap b 0 1 lam 2 ≠ 0 := by
  intro b lam
  refine ⟨fun n _ ↦ ?_, fun hzero ↦ ?_⟩
  · dsimp only [lam]
    split_ifs <;> norm_num
  · have hform := methodBGenMap_mul_add_of_gt b (k := 0) (t := 1) (by decide : Odd 1) lam
      (i := 2) (j := 3) (by decide) (by decide)
    rw [hzero] at hform
    have hlam2 : lam 2 = 1 := rfl
    have hlam3 : lam 3 = 2 := rfl
    have hprod :
        methodBPrefix b 0 1 * grassmannGen b 2 * grassmannGen b 3 =
          monomialBasis b (insert (3 : ℕ+) (orderedGenFinset 2)) := by
      have hsucc2 : orderedGenProd b 2 = orderedGenProd b 1 * grassmannGen b 2 :=
        orderedGenProd_succ b 1
      rw [methodBPrefix_def, zero_add, ← hsucc2,
        orderedGenProd_mul_grassmannGen_eq_basis b (m := 2) (n := 3) (by decide)]
    rw [hlam2, hlam3, hprod] at hform
    have hcoeff : ((1 - (-1 : ℚ) ^ (0 + 1)) * (2 - 1) : ℚ) = 2 := by norm_num
    rw [smul_smul, hcoeff] at hform
    have hne : monomialBasis b (insert (3 : ℕ+) (orderedGenFinset 2)) ≠ 0 :=
      b.ExteriorAlgebra.ne_zero _
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    exact absurd (smul_eq_zero.mp hform.symm |>.resolve_left h2) hne

/-- Pairwise anticommutation `methodBGenMap b k t lam i * methodBGenMap b k t lam j +
methodBGenMap b k t lam j * methodBGenMap b k t lam i = 0` when `t` is odd and either `k` is odd
or `lam` is constant on `{n | k + t < (n : ℕ)}`. -/
theorem methodB_antiComm (b : Module.Basis ℕ+ F L) {k t : ℕ} (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (i j : ℕ+) :
    methodBGenMap b k t lam i * methodBGenMap b k t lam j +
      methodBGenMap b k t lam j * methodBGenMap b k t lam i = 0 := by
  have hle_gt : ∀ a c : ℕ+, (a : ℕ) ≤ k + t → k + t < (c : ℕ) →
      grassmannGen b a * methodBGenMap b k t lam c +
        methodBGenMap b k t lam c * grassmannGen b a = 0 := by
    intro a c ha hc
    rw [methodBGenMap_of_gt b k t lam hc, methodBPrefix_def]
    have h1 : grassmannGen b a * (orderedGenProd b (k + t) * grassmannGen b c) = 0 := by
      rw [← mul_assoc, grassmannGen_mul_orderedGenProd_eq_zero b ha, zero_mul]
    have h2 : (orderedGenProd b (k + t) * grassmannGen b c) * grassmannGen b a = 0 := by
      rw [mul_assoc, grassmannGen_mul_eq_neg_mul b c a, mul_neg, ← mul_assoc,
        orderedGenProd_mul_grassmannGen_eq_zero b ha, zero_mul, neg_zero]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2, smul_zero, add_zero, add_zero,
      mul_neg, neg_mul, ← neg_add, grassmannGen_mul_add, neg_zero]
  by_cases hi1 : (i : ℕ) ≤ k
  · rw [methodBGenMap_of_le b k t lam hi1]
    by_cases hj1 : (j : ℕ) ≤ k
    · rw [methodBGenMap_of_le b k t lam hj1, grassmannGen_mul_add]
    · by_cases hj2 : (j : ℕ) ≤ k + t
      · rw [methodBGenMap_of_lt_le b k t lam (not_le.mp hj1) hj2, mul_neg, neg_mul, ← neg_add,
          grassmannGen_mul_add, neg_zero]
      · exact hle_gt i j (by omega) (not_le.mp hj2)
  · by_cases hi2 : (i : ℕ) ≤ k + t
    · rw [methodBGenMap_of_lt_le b k t lam (not_le.mp hi1) hi2]
      by_cases hj1 : (j : ℕ) ≤ k
      · rw [methodBGenMap_of_le b k t lam hj1, neg_mul, mul_neg, ← neg_add,
          grassmannGen_mul_add, neg_zero]
      · by_cases hj2 : (j : ℕ) ≤ k + t
        · rw [methodBGenMap_of_lt_le b k t lam (not_le.mp hj1) hj2, neg_mul_neg, neg_mul_neg,
            grassmannGen_mul_add]
        · rw [neg_mul, mul_neg, ← neg_add, hle_gt i j hi2 (not_le.mp hj2), neg_zero]
    · by_cases hj1 : (j : ℕ) ≤ k
      · rw [methodBGenMap_of_le b k t lam hj1, add_comm]
        exact hle_gt j i (by omega) (not_le.mp hi2)
      · by_cases hj2 : (j : ℕ) ≤ k + t
        · rw [methodBGenMap_of_lt_le b k t lam (not_le.mp hj1) hj2, mul_neg, neg_mul, ← neg_add,
            add_comm, hle_gt j i hj2 (not_le.mp hi2), neg_zero]
        · rw [methodBGenMap_mul_add_of_gt b ht lam (not_le.mp hi2) (not_le.mp hj2)]
          rcases hconst with hk | hc
          · have hev : Even (k + t) := hk.add_odd ht
            rw [hev.neg_one_pow, sub_self, zero_smul]
          · rw [hc i j (not_le.mp hi2) (not_le.mp hj2), sub_self, zero_smul, smul_zero]

private lemma monomialBasis_mul_grassmannGen_of_lt (b : Module.Basis ℕ+ F L) {s : Finset ℕ+}
    {k : ℕ+} (hk : ∀ i ∈ s, i < k) :
    monomialBasis b s * grassmannGen b k = monomialBasis b (insert k s) := by
  have hk_notMem : k ∉ s := fun h ↦ lt_irrefl k (hk k h)
  have hperm : List.Perm ((insert k s).sort (· ≤ ·)) (s.sort (· ≤ ·) ++ [k]) := by
    refine List.Perm.trans ?_ (List.perm_append_singleton k _).symm
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, ← Multiset.cons_coe, Finset.sort_eq,
      Finset.insert_val_of_notMem hk_notMem]
  have hpair : (s.sort (· ≤ ·) ++ [k]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort s (· ≤ ·), List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    rw [Finset.mem_sort] at hx
    exact le_of_lt (hk x hx)
  have hsort : (insert k s).sort (· ≤ ·) = s.sort (· ≤ ·) ++ [k] :=
    hperm.eq_of_pairwise' (Finset.pairwise_sort (insert k s) (· ≤ ·)) hpair
  rw [monomialBasis_eq_prod_sort, monomialBasis_eq_prod_sort, hsort, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton]

private lemma methodBPrefix_mul_two_ne_zero (b : Module.Basis ℕ+ F L) {m : ℕ} {i j : ℕ+}
    (hi : m < (i : ℕ)) (hj : m < (j : ℕ)) (hij : i ≠ j) :
    orderedGenProd b m * grassmannGen b i * grassmannGen b j ≠ 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [orderedGenProd_mul_grassmannGen_eq_basis b hi, monomialBasis_mul_grassmannGen_of_lt b]
    · exact b.ExteriorAlgebra.ne_zero _
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxm
      · exact hlt
      · rw [mem_orderedGenFinset_iff] at hxm
        change (x : ℕ) < (j : ℕ)
        exact lt_of_le_of_lt hxm hj
  · exact absurd rfl hij
  · rw [mul_assoc, grassmannGen_mul_eq_neg_mul b i j, mul_neg, ← mul_assoc, neg_ne_zero,
      orderedGenProd_mul_grassmannGen_eq_basis b hj, monomialBasis_mul_grassmannGen_of_lt b]
    · exact b.ExteriorAlgebra.ne_zero _
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxm
      · exact hgt
      · rw [mem_orderedGenFinset_iff] at hxm
        change (x : ℕ) < (i : ℕ)
        exact lt_of_le_of_lt hxm hi

/-- Sharpness of `methodB_antiComm`: over a field `F` with `ringChar F ≠ 2` and odd `t`, the
Method B generator assignment `methodBGenMap b k t lam` pairwise anticommutes if and only if
either `k` is odd or `lam` is constant on `{n | k + t < (n : ℕ)}`. -/
theorem methodB_antiComm_iff (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F) :
    (∀ i j : ℕ+,
      methodBGenMap b k t lam i * methodBGenMap b k t lam j +
        methodBGenMap b k t lam j * methodBGenMap b k t lam i = 0) ↔
      Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j := by
  refine ⟨fun hanti ↦ ?_, fun hconst ↦ methodB_antiComm b ht lam hconst⟩
  by_cases hk : Odd k
  · exact Or.inl hk
  · refine Or.inr fun i j hi hj ↦ ?_
    by_cases hij : i = j
    · rw [hij]
    · have hform := methodBGenMap_mul_add_of_gt b ht lam hi hj
      rw [hanti i j, smul_smul] at hform
      have hprod_ne : methodBPrefix b k t * grassmannGen b i * grassmannGen b j ≠ 0 := by
        rw [methodBPrefix_def]
        exact methodBPrefix_mul_two_ne_zero b hi hj hij
      have hcoeff : (1 - (-1 : F) ^ (k + t)) * (lam j - lam i) = 0 :=
        (smul_eq_zero.mp hform.symm).resolve_right hprod_ne
      have hkt_odd : Odd (k + t) := (Nat.not_odd_iff_even.mp hk).add_odd ht
      have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
      have hfac : 1 - (-1 : F) ^ (k + t) ≠ 0 := by
        rw [hkt_odd.neg_one_pow, sub_neg_eq_add, one_add_one_eq_two]
        exact htwo
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left hfac)).symm

/-- The algebra endomorphism of `ExteriorAlgebra F L` induced by `methodBGenMap`. -/
@[expose] noncomputable def methodBEnd (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j) :
    ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L :=
  endomorphismOfAntiComm hchar b (methodBGenMap b k t lam) (methodB_antiComm b ht lam hconst)

/-- Action of `methodBEnd` on the prefix product $e_1 \cdots e_{k+t}$: since $e_1, \dots, e_k$
are fixed and $e_{k+1}, \dots, e_{k+t}$ are negated ($t$ odd), $\varphi(e_1 \cdots e_{k+t}) =
-(e_1 \cdots e_{k+t})$. -/
theorem methodBEnd_methodBPrefix (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j) :
    methodBEnd hchar b ht lam hconst (methodBPrefix b k t) = -methodBPrefix b k t := by
  let g := methodBEnd hchar b ht lam hconst
  have hprefix : ∀ r : ℕ, r ≤ k + t →
      g (orderedGenProd b r) =
        (if r ≤ k then (1 : F) else (-1 : F) ^ (r - k)) • orderedGenProd b r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [orderedGenProd_succ, map_mul, ih (Nat.le_of_succ_le hr)]
      let idx : ℕ+ := ⟨r + 1, Nat.succ_pos _⟩
      have hgen : g (grassmannGen b idx) = methodBGenMap b k t lam idx :=
        endomorphismOfAntiComm_grassmannGen hchar b _ _ idx
      rw [hgen]
      by_cases hr1 : r + 1 ≤ k
      · have hr0 : r ≤ k := Nat.le_of_succ_le hr1
        rw [methodBGenMap_of_le b k t lam (n := ⟨r + 1, Nat.succ_pos _⟩) hr1,
          ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h), one_smul, one_smul]
      · rw [methodBGenMap_of_lt_le b k t lam (n := ⟨r + 1, Nat.succ_pos _⟩) (not_le.mp hr1) hr,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hr1)]
        by_cases hr0 : r ≤ k
        · have hrk : r = k := by omega
          subst hrk
          simp [mul_neg]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), smul_mul_assoc, mul_neg, smul_neg,
            ← neg_smul]
          have hsub : r + 1 - k = (r - k) + 1 := by omega
          rw [hsub, pow_succ, mul_neg_one]
  rw [methodBPrefix_def, hprefix (k + t) (le_refl _)]
  have ht_pos : 0 < t := by obtain ⟨r, rfl⟩ := ht; omega
  rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), Nat.add_sub_cancel_left, ht.neg_one_pow,
    neg_one_smul]

/-- Involutivity of `methodBEnd` on every generator `grassmannGen b n`. -/
theorem methodB_involutive (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (n : ℕ+) :
    methodBEnd hchar b ht lam hconst (methodBGenMap b k t lam n) = grassmannGen b n := by
  let g := methodBEnd hchar b ht lam hconst
  have hgen : ∀ m : ℕ+, g (grassmannGen b m) = methodBGenMap b k t lam m := fun m ↦
    endomorphismOfAntiComm_grassmannGen hchar b _ _ m
  by_cases hn1 : (n : ℕ) ≤ k
  · rw [methodBGenMap_of_le b k t lam hn1, hgen, methodBGenMap_of_le b k t lam hn1]
  · by_cases hn2 : (n : ℕ) ≤ k + t
    · rw [methodBGenMap_of_lt_le b k t lam (not_le.mp hn1) hn2, map_neg, hgen,
        methodBGenMap_of_lt_le b k t lam (not_le.mp hn1) hn2, neg_neg]
    · have hgt : k + t < (n : ℕ) := not_le.mp hn2
      have hkt_pos : 0 < k + t := by obtain ⟨r, rfl⟩ := ht; omega
      have hw_sq : methodBPrefix b k t * methodBPrefix b k t = 0 :=
        orderedGenProd_mul_self b hkt_pos
      rw [methodBGenMap_of_gt b k t lam hgt, map_add, map_neg, map_smul, map_mul, hgen,
        methodBGenMap_of_gt b k t lam hgt, methodBEnd_methodBPrefix hchar b ht lam hconst]
      change -(-grassmannGen b n + lam n • (methodBPrefix b k t * grassmannGen b n)) +
          lam n • ((-methodBPrefix b k t) *
            (-grassmannGen b n + lam n • (methodBPrefix b k t * grassmannGen b n))) =
        grassmannGen b n
      rw [neg_mul, mul_add, mul_neg, mul_smul_comm, ← mul_assoc, hw_sq, zero_mul, smul_zero,
        add_zero, neg_neg, neg_add, neg_neg, add_assoc, neg_add_cancel, add_zero]

/-- The bundled order-$\le 2$ `F`-algebra automorphism of `ExteriorAlgebra F L` produced by
Method B. -/
@[expose] noncomputable def methodBAut (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j) :
    ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  automorphismOfAntiCommInvolutive hchar b (methodBGenMap b k t lam)
    (methodB_antiComm b ht lam hconst) (methodB_involutive hchar b ht lam hconst)

/-- Definitional unfolding of `methodBAut`. -/
theorem methodBAut_def (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j) :
    methodBAut hchar b ht lam hconst =
      automorphismOfAntiCommInvolutive hchar b (methodBGenMap b k t lam)
        (methodB_antiComm b ht lam hconst) (methodB_involutive hchar b ht lam hconst) := rfl

/-- Evaluation of `methodBAut` on a Grassmann generator `grassmannGen b n`. -/
@[simp, grind =]
theorem methodBAut_grassmannGen (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (n : ℕ+) :
    methodBAut hchar b ht lam hconst (grassmannGen b n) = methodBGenMap b k t lam n :=
  automorphismOfAntiCommInvolutive_grassmannGen hchar b _ _ _ n

/-- `methodBAut` is an involution on `ExteriorAlgebra F L`. -/
@[simp, grind =]
theorem methodBAut_involutive (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (x : ExteriorAlgebra F L) :
    methodBAut hchar b ht lam hconst (methodBAut hchar b ht lam hconst x) = x :=
  automorphismOfAntiCommInvolutive_involutive hchar b _ _ _ x

/-- The eigenvector index set of `methodBAut` with respect to `b` is `{n : ℕ+ | (n : ℕ) ≤ k + t}`.
-/
theorem methodBAut_eigenvectorIndexSet (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (hlam : ∀ n : ℕ+, k + t < (n : ℕ) → lam n ≠ 0) :
    eigenvectorIndexSet (methodBAut hchar b ht lam hconst) b = {n : ℕ+ | (n : ℕ) ≤ k + t} := by
  ext n
  rw [mem_eigenvectorIndexSet_iff, methodBAut_grassmannGen, Set.mem_ofPred_eq]
  refine ⟨fun hpm ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt_not
    have hgt : k + t < (n : ℕ) := not_le.mp hgt_not
    rw [methodBGenMap_of_gt b k t lam hgt, methodBPrefix_def,
      orderedGenProd_mul_grassmannGen_eq_basis b hgt] at hpm
    have ht_pos : 0 < t := by obtain ⟨r, rfl⟩ := ht; omega
    have hne_set : insert n (orderedGenFinset (k + t)) ≠ ({n} : Finset ℕ+) := by
      intro heq
      have h1 : (1 : ℕ+) ∈ insert n (orderedGenFinset (k + t)) :=
        Finset.mem_insert_of_mem
          (mem_orderedGenFinset_iff.mpr (show ((1 : ℕ+) : ℕ) ≤ k + t by change 1 ≤ k + t; omega))
      rw [heq, Finset.mem_singleton] at h1
      have h1_coe : ((1 : ℕ+) : ℕ) = (n : ℕ) := congrArg PNat.val h1
      change (1 : ℕ) = (n : ℕ) at h1_coe
      omega
    rcases hpm with hpos | hneg
    · have h2 : (2 : F) • monomialBasis b {n} =
          lam n • monomialBasis b (insert n (orderedGenFinset (k + t))) := by
        rw [monomialBasis_singleton, two_smul, ← add_left_inj (-grassmannGen b n),
          add_neg_cancel_right, add_comm]
        exact hpos.symm
      have h0 :
          (2 : F) • b.ExteriorAlgebra {n} +
            (-lam n) • b.ExteriorAlgebra (insert n (orderedGenFinset (k + t))) = 0 := by
        rw [← monomialBasis_def, ← monomialBasis_def, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
        exact h2
      have hcoord := DFunLike.congr_fun
        (linearIndependent_iff.mp b.ExteriorAlgebra.linearIndependent
          (Finsupp.single {n} (2 : F) +
            Finsupp.single (insert n (orderedGenFinset (k + t))) (-lam n))
          (by
            rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
            exact h0)) {n}
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_set.symm,
        add_zero, Finsupp.zero_apply] at hcoord
      exact ringChar_ne_two_iff_two_ne_zero.mp hchar hcoord
    · have hzero : lam n • monomialBasis b (insert n (orderedGenFinset (k + t))) = 0 := by
        simpa [add_eq_right] using hneg
      rcases smul_eq_zero.mp hzero with hlam0 | hbasis0
      · exact hlam n hgt hlam0
      · exact b.ExteriorAlgebra.ne_zero _ hbasis0
  · by_cases hk : (n : ℕ) ≤ k
    · exact Or.inl (methodBGenMap_of_le b k t lam hk)
    · exact Or.inr (methodBGenMap_of_lt_le b k t lam (not_le.mp hk) hle)

/-- The `ℕ+`-indexed basis `b` is adapted to `methodBAut`. -/
theorem methodBAut_isAdaptedBasis (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (hlam : ∀ n : ℕ+, k + t < (n : ℕ) → lam n ≠ 0) :
    IsAdaptedBasis (methodBAut hchar b ht lam hconst) b := by
  classical
  let φ := methodBAut hchar b ht lam hconst
  have hht_pos : 0 < t := by obtain ⟨r, rfl⟩ := ht; omega
  have htail_zero : ∀ (v : L) (sgn : F),
      φ (ExteriorAlgebra.ι F v) = sgn • ExteriorAlgebra.ι F v →
      ∀ n : ℕ+, k + t < (n : ℕ) → b.repr v n = 0 := by
    intro v sgn hv n hgt
    let supp := (b.repr v).support
    let c := b.repr v
    have hv_sum : v = ∑ m ∈ supp, c m • b m := by
      have hlin := b.linearCombination_repr v
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    have hιv : ExteriorAlgebra.ι F v = ∑ m ∈ supp, c m • grassmannGen b m := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, grassmannGen_def]
    let f_lin : ℕ+ → Finsupp (Finset ℕ+) F := fun m ↦
      if (m : ℕ) ≤ k then Finsupp.single {m} (c m * (1 - sgn))
      else if (m : ℕ) ≤ k + t then Finsupp.single {m} (c m * (-1 - sgn))
      else Finsupp.single {m} (c m * (-1 - sgn)) +
        Finsupp.single (insert m (orderedGenFinset (k + t))) (c m * lam m)
    have hcomb :
        Finsupp.linearCombination F b.ExteriorAlgebra (∑ m ∈ supp, f_lin m) = 0 := by
      rw [map_sum]
      have hterm : ∀ m ∈ supp,
          Finsupp.linearCombination F b.ExteriorAlgebra (f_lin m) =
            c m • (φ (grassmannGen b m) - sgn • grassmannGen b m) := by
        intro m _
        dsimp only [f_lin]
        by_cases hm1 : (m : ℕ) ≤ k
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), Finsupp.linearCombination_single,
            ← monomialBasis_def, monomialBasis_singleton, methodBAut_grassmannGen,
            methodBGenMap_of_le b k t lam hm1, mul_smul, sub_smul, one_smul]
        · by_cases hm2 : (m : ℕ) ≤ k + t
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
              ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h), Finsupp.linearCombination_single,
              ← monomialBasis_def, monomialBasis_singleton, methodBAut_grassmannGen,
              methodBGenMap_of_lt_le b k t lam (not_le.mp hm1) hm2, mul_smul, sub_smul,
              neg_one_smul]
          · have hmgt : k + t < (m : ℕ) := not_le.mp hm2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hm2), map_add,
              Finsupp.linearCombination_single, Finsupp.linearCombination_single,
              ← monomialBasis_def, ← monomialBasis_def, monomialBasis_singleton,
              methodBAut_grassmannGen, methodBGenMap_of_gt b k t lam hmgt, methodBPrefix_def,
              orderedGenProd_mul_grassmannGen_eq_basis b hmgt]
            rw [mul_smul, sub_smul, neg_one_smul, mul_smul, ← smul_add, sub_add_eq_add_sub]
      have hsum_eq :
          (∑ m ∈ supp, Finsupp.linearCombination F b.ExteriorAlgebra (f_lin m)) =
            φ (ExteriorAlgebra.ι F v) - sgn • ExteriorAlgebra.ι F v := by
        rw [Finset.sum_congr rfl hterm, hιv, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, smul_comm sgn (c m), ← smul_sub]
      rw [hsum_eq, hv, sub_self]
    let S_n : Finset ℕ+ := insert n (orderedGenFinset (k + t))
    have hSn_card : 2 ≤ S_n.card := by
      have hnotmem : n ∉ orderedGenFinset (k + t) := by
        rw [mem_orderedGenFinset_iff]
        omega
      rw [Finset.card_insert_of_notMem hnotmem, card_orderedGenFinset]
      omega
    have hSn_ne_sing : ∀ m : ℕ+, ({m} : Finset ℕ+) ≠ S_n := fun m heq ↦ by
      have hc := congrArg Finset.card heq
      rw [Finset.card_singleton] at hc
      omega
    have hSn_inj : ∀ m : ℕ+, k + t < (m : ℕ) →
        insert m (orderedGenFinset (k + t)) = S_n → m = n := by
      intro m hm heq
      have hmem : m ∈ S_n := by
        rw [← heq]
        exact Finset.mem_insert_self m _
      rcases Finset.mem_insert.mp hmem with rfl | hord
      · rfl
      · rw [mem_orderedGenFinset_iff] at hord
        omega
    have hcoeff_zero : (∑ m ∈ supp, f_lin m) S_n = 0 := by
      rw [linearIndependent_iff.mp b.ExteriorAlgebra.linearIndependent _ hcomb, Finsupp.zero_apply]
    have hsum_apply : (∑ m ∈ supp, f_lin m) S_n = ∑ m ∈ supp, f_lin m S_n := by
      induction supp using Finset.induction_on with
      | empty => simp
      | @insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum_apply] at hcoeff_zero
    by_cases hn_supp : n ∈ supp
    · have hsingle :
          (∑ m ∈ supp, f_lin m S_n) = c n * lam n := by
        rw [Finset.sum_eq_single n]
        · dsimp only [f_lin]
          rw [ite_eq_right_iff.mpr (fun _ ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)), Finsupp.add_apply,
            Finsupp.single_eq_of_ne (hSn_ne_sing n).symm, Finsupp.single_eq_same, zero_add]
        · intro m _ hmn
          dsimp only [f_lin]
          split_ifs with hm1 hm2
          · exact Finsupp.single_eq_of_ne (hSn_ne_sing m).symm
          · exact Finsupp.single_eq_of_ne (hSn_ne_sing m).symm
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (hSn_ne_sing m).symm,
              Finsupp.single_eq_of_ne fun h ↦ hmn (hSn_inj m (not_le.mp hm2) h.symm), zero_add]
        · intro hnot; exact absurd hn_supp hnot
      rw [hsingle] at hcoeff_zero
      exact (mul_eq_zero.mp hcoeff_zero).resolve_right (hlam n hgt)
    · exact Finsupp.notMem_support_iff.mp hn_supp
  have hcov : ∀ n : ℕ+, (n : ℕ) ≤ k + t →
      b n ∈ posEigenspaceL φ ∨ b n ∈ negEigenspaceL φ := fun n hn ↦ by
    by_cases hk : (n : ℕ) ≤ k
    · left
      rw [mem_posEigenspaceL_iff, ← grassmannGen_def, methodBAut_grassmannGen,
        methodBGenMap_of_le b k t lam hk]
    · right
      rw [mem_negEigenspaceL_iff, ← grassmannGen_def, methodBAut_grassmannGen,
        methodBGenMap_of_lt_le b k t lam (not_le.mp hk) hn]
  have hspan_of_tail : ∀ {P Q : Submodule F L} (hdisj : Disjoint P Q)
      (hPQ : ∀ n : ℕ+, (n : ℕ) ≤ k + t → b n ∈ P ∨ b n ∈ Q)
      (htailP : ∀ v ∈ P, ∀ n : ℕ+, k + t < (n : ℕ) → b.repr v n = 0),
      Submodule.span F (b '' {n : ℕ+ | b n ∈ P}) = P := by
    intro P Q hdisj hPQ htailP
    have hle : Submodule.span F (b '' {n : ℕ+ | b n ∈ P}) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨n, hn, rfl⟩
      exact hn
    refine le_antisymm hle fun v hv ↦ ?_
    let supp := (b.repr v).support
    have hv_sum : v = ∑ n ∈ supp, (b.repr v n) • b n := by
      have hlin := b.linearCombination_repr v
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    let vP := ∑ n ∈ supp with b n ∈ P, (b.repr v n) • b n
    let vQ := ∑ n ∈ supp with b n ∉ P, (b.repr v n) • b n
    have hsplit : v = vP + vQ := by
      rw [hv_sum, ← Finset.sum_filter_add_sum_filter_not supp (fun n ↦ b n ∈ P)]
    have hvP_span : vP ∈ Submodule.span F (b '' {n : ℕ+ | b n ∈ P}) :=
      Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨n, (Finset.mem_filter.mp hn).2, rfl⟩)
    have hvQ_mem : vQ ∈ Q := by
      refine Submodule.sum_mem _ fun n hn ↦ ?_
      obtain ⟨hn_supp, hn_notP⟩ := Finset.mem_filter.mp hn
      by_cases hle_kt : (n : ℕ) ≤ k + t
      · exact Submodule.smul_mem _ _ ((hPQ n hle_kt).resolve_left hn_notP)
      · rw [htailP v hv n (not_le.mp hle_kt), zero_smul]
        exact Q.zero_mem
    have hvQ_zero : vQ = 0 := Submodule.disjoint_def.mp hdisj vQ
      (by rw [eq_sub_of_add_eq' hsplit.symm]; exact sub_mem hv (hle hvP_span)) hvQ_mem
    rw [hsplit, hvQ_zero, add_zero]
    exact hvP_span
  have hdisj := disjoint_posEigenspaceL_negEigenspaceL hchar φ
  refine ⟨hspan_of_tail hdisj hcov fun v hv n hgt ↦ ?_,
    hspan_of_tail hdisj.symm (fun n hn ↦ (hcov n hn).symm) fun v hv n hgt ↦ ?_⟩
  · have hv1 : φ (ExteriorAlgebra.ι F v) = (1 : F) • ExteriorAlgebra.ι F v := by
      rw [one_smul]; exact mem_posEigenspaceL_iff.mp hv
    exact htail_zero v 1 hv1 n hgt
  · have hv1 : φ (ExteriorAlgebra.ι F v) = (-1 : F) • ExteriorAlgebra.ι F v := by
      rw [neg_one_smul]; exact mem_negEigenspaceL_iff.mp hv
    exact htail_zero v (-1) hv1 n hgt

/-- Every automorphism produced by Method B is of type 3. -/
theorem methodBAut_isType3 (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (hlam : ∀ n : ℕ+, k + t < (n : ℕ) → lam n ≠ 0) :
    IsType3 (methodBAut hchar b ht lam hconst) := by
  refine ⟨b, methodBAut_isAdaptedBasis hchar b ht lam hconst hlam, ?_, ?_⟩
  · rw [methodBAut_eigenvectorIndexSet hchar b ht lam hconst hlam]
    have hset : {n : ℕ+ | (n : ℕ) ≤ k + t} = (orderedGenFinset (k + t) : Set ℕ+) := by
      ext n
      simp
    rw [hset]
    exact (orderedGenFinset (k + t)).finite_toSet
  · rw [methodBAut_eigenvectorIndexSet hchar b ht lam hconst hlam]
    have ht_pos : 0 < t := by obtain ⟨r, rfl⟩ := ht; omega
    exact ⟨1, show (1 : ℕ) ≤ k + t by omega⟩

/-- Homogeneous component span inclusions for `methodBAut`:
$E_{0,\varphi} \supseteq \mathrm{span}_F \{e_1, \dots, e_k\}$ and
$E_{1,\varphi} \supseteq \mathrm{span}_F (\{e_{k+1}, \dots, e_{k+t}\} \cup
\{e_n - \tfrac{1}{2}\lambda_n e_1 \cdots e_{k+t} e_n \mid n > k + t\})$. -/
theorem methodBAut_components (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j) :
    Submodule.span F {x | ∃ n : ℕ+, (n : ℕ) ≤ k ∧ grassmannGen b n = x} ≤
        inducedZ2Grading (methodBAut hchar b ht lam hconst) 0 ∧
      Submodule.span F
          ({x | ∃ n : ℕ+, k < (n : ℕ) ∧ (n : ℕ) ≤ k + t ∧ grassmannGen b n = x} ∪
            {x | ∃ n : ℕ+, k + t < (n : ℕ) ∧
              grassmannGen b n -
                ((2 : F)⁻¹ * lam n) • (methodBPrefix b k t * grassmannGen b n) = x}) ≤
        inducedZ2Grading (methodBAut hchar b ht lam hconst) 1 := by
  let φ := methodBAut hchar b ht lam hconst
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  have hkt_pos : 0 < k + t := by obtain ⟨r, rfl⟩ := ht; omega
  refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    rw [SetLike.mem_coe, mem_inducedZ2Grading_zero_iff]
    rw [methodBAut_grassmannGen, methodBGenMap_of_le b k t lam hn]
  · rintro x (⟨n, hk, hkt, rfl⟩ | ⟨n, hgt, rfl⟩)
    · rw [SetLike.mem_coe, mem_inducedZ2Grading_one_iff]
      rw [methodBAut_grassmannGen, methodBGenMap_of_lt_le b k t lam hk hkt]
    · rw [SetLike.mem_coe, mem_inducedZ2Grading_one_iff]
      have hφ_pref : φ (methodBPrefix b k t) = -methodBPrefix b k t :=
        methodBEnd_methodBPrefix hchar b ht lam hconst
      have hφ_gen : φ (grassmannGen b n) =
          -grassmannGen b n + lam n • (methodBPrefix b k t * grassmannGen b n) := by
        rw [methodBAut_grassmannGen, methodBGenMap_of_gt b k t lam hgt]
      have hw_sq : methodBPrefix b k t * methodBPrefix b k t = 0 :=
        orderedGenProd_mul_self b hkt_pos
      have hφ_tail :
          φ (methodBPrefix b k t * grassmannGen b n) =
            methodBPrefix b k t * grassmannGen b n := by
        rw [map_mul, hφ_pref, hφ_gen, neg_mul, mul_add, mul_neg, mul_smul_comm, ← mul_assoc,
          hw_sq, zero_mul, smul_zero, add_zero, neg_neg]
      rw [map_sub, map_smul, hφ_gen, hφ_tail, sub_eq_add_neg, add_assoc,
        ← sub_eq_add_neg (lam n • _), ← sub_smul]
      have hcoeff : lam n - (2 : F)⁻¹ * lam n = (2 : F)⁻¹ * lam n := by
        field_simp [htwo]
        ring
      rw [hcoeff, neg_sub, sub_eq_add_neg, add_comm]

/-- Specialization of the odd component inclusion in `methodBAut_components` to $\lambda_n = 2$
for all $n > k + t$, matching `arXiv:2508.15628` Section 3.3, line 615. -/
theorem methodBAut_components_two (hchar : ringChar F ≠ 2) {k t : ℕ} (ht : Odd t)
    (b : Module.Basis ℕ+ F L) :
    let hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → (2 : F) = (2 : F) :=
      Or.inr fun _ _ _ _ ↦ rfl
    Submodule.span F
        ({x | ∃ n : ℕ+, k < (n : ℕ) ∧ (n : ℕ) ≤ k + t ∧ grassmannGen b n = x} ∪
          {x | ∃ n : ℕ+, k + t < (n : ℕ) ∧
            grassmannGen b n - methodBPrefix b k t * grassmannGen b n = x}) ≤
      inducedZ2Grading (methodBAut hchar b ht (fun _ ↦ 2) hconst) 1 := by
  intro hconst
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  have hcomp := (methodBAut_components hchar b ht (fun _ ↦ 2) hconst).2
  have hset :
      {x | ∃ n : ℕ+, k + t < (n : ℕ) ∧
          grassmannGen b n -
            ((2 : F)⁻¹ * (2 : F)) • (methodBPrefix b k t * grassmannGen b n) = x} =
        {x | ∃ n : ℕ+, k + t < (n : ℕ) ∧
          grassmannGen b n - methodBPrefix b k t * grassmannGen b n = x} := by
    ext x
    simp [inv_mul_cancel₀ htwo]
  rwa [hset] at hcomp

/-- **Erratum witness for Section 3.3, line 615 (`arXiv:2508.15628`)**: on
`ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` with `b = Finsupp.basisSingleOne`, $k = 0$, $t = 1$ (odd), and
nonzero constant scalar $\lambda_n = 1$ ($n > 1$), `methodBAut` is a valid order-`2` automorphism
$\varphi$, yet the literal element $e_2 - e_1 e_2$ from line 615 satisfies
$\varphi(e_2 - e_1 e_2) = -e_2 \neq -(e_2 - e_1 e_2)$ and therefore does not belong to
$E_{1,\varphi}$. -/
theorem erratum_methodB_odd_span_generator :
    let b : Module.Basis ℕ+ ℚ (ℕ+ →₀ ℚ) := Finsupp.basisSingleOne
    let hchar : ringChar ℚ ≠ 2 := by norm_num
    let hconst : Odd 0 ∨ ∀ i j : ℕ+, 0 + 1 < (i : ℕ) → 0 + 1 < (j : ℕ) → (1 : ℚ) = 1 :=
      Or.inr fun _ _ _ _ ↦ rfl
    let φ := methodBAut hchar b odd_one (fun _ ↦ 1) hconst
    let w₂ := methodBPrefix b 0 1 * grassmannGen b 2
    φ (grassmannGen b 2 - w₂) = -grassmannGen b 2 ∧
      φ (grassmannGen b 2 - w₂) ≠ -(grassmannGen b 2 - w₂) ∧
      grassmannGen b 2 - w₂ ∉ inducedZ2Grading φ 1 := by
  intro b hchar hconst φ w₂
  have hφ_pref : φ (methodBPrefix b 0 1) = -methodBPrefix b 0 1 :=
    methodBEnd_methodBPrefix hchar b odd_one (fun _ ↦ 1) hconst
  have hφ_gen2 : φ (grassmannGen b 2) = -grassmannGen b 2 + w₂ := by
    rw [methodBAut_grassmannGen,
      methodBGenMap_of_gt b 0 1 (fun _ ↦ 1) (n := 2) (by decide), one_smul]
  have hw_sq : methodBPrefix b 0 1 * methodBPrefix b 0 1 = 0 :=
    orderedGenProd_mul_self b (by decide)
  have hφ_w2 : φ w₂ = w₂ := by
    dsimp only [w₂]
    rw [map_mul, hφ_pref, hφ_gen2, neg_mul, mul_add, mul_neg, ← mul_assoc, hw_sq, zero_mul,
      add_zero, neg_neg]
  have hval : φ (grassmannGen b 2 - w₂) = -grassmannGen b 2 := by
    rw [map_sub, hφ_gen2, hφ_w2]
    abel
  have hw2_ne : w₂ ≠ 0 := by
    dsimp only [w₂]
    rw [methodBPrefix_def, zero_add,
      orderedGenProd_mul_grassmannGen_eq_basis b (by decide : 1 < (2 : ℕ))]
    exact b.ExteriorAlgebra.ne_zero _
  have hne : φ (grassmannGen b 2 - w₂) ≠ -(grassmannGen b 2 - w₂) := by
    rw [hval, neg_sub]
    intro heq
    apply hw2_ne
    have hadd : -grassmannGen b 2 + grassmannGen b 2 = (w₂ - grassmannGen b 2) + grassmannGen b 2 :=
      congrArg (· + grassmannGen b 2) heq
    simpa [sub_add_cancel] using hadd.symm
  exact ⟨hval, hne, fun hmem ↦ hne (mem_inducedZ2Grading_one_iff.mp hmem)⟩

/-- When `k` is even, `methodBAut` is not of canonical type (`arXiv:2508.15628`, Section 3.3,
line 619). -/
theorem not_isCanonicalType_methodBAut_of_even (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {k t : ℕ} (hk : Even k) (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (hlam : ∀ n : ℕ+, k + t < (n : ℕ) → lam n ≠ 0) :
    ¬ IsCanonicalType (methodBAut hchar b ht lam hconst).toAlgHom := by
  rw [isCanonicalType_iff_forall_basis b]
  intro hcan
  let n : ℕ+ := ⟨k + t + 1, Nat.succ_pos _⟩
  have hgt : k + t < (n : ℕ) := Nat.lt_succ_self (k + t)
  have hmem1 := hcan n
  rw [AlgEquiv.toAlgHom_apply, methodBAut_grassmannGen, methodBGenMap_of_gt b k t lam hgt,
    methodBPrefix_def, orderedGenProd_mul_grassmannGen_eq_basis b hgt] at hmem1
  have htail1 :
      lam n • monomialBasis b (insert n (orderedGenFinset (k + t))) ∈
        canonicalGrassmannGrading F L 1 := by
    have hsub := sub_mem hmem1 (neg_mem (grassmannGen_mem_canonical_one b n))
    rwa [sub_neg_eq_add, add_comm, ← add_assoc, add_neg_cancel, zero_add] at hsub
  have hbasis1 :
      monomialBasis b (insert n (orderedGenFinset (k + t))) ∈
        canonicalGrassmannGrading F L 1 := by
    have hsmul := Submodule.smul_mem (canonicalGrassmannGrading F L 1) (lam n)⁻¹ htail1
    rwa [smul_smul, inv_mul_cancel₀ (hlam n hgt), one_smul] at hsmul
  have hbasis0 :
      monomialBasis b (insert n (orderedGenFinset (k + t))) ∈
        canonicalGrassmannGrading F L 0 := by
    rw [canonicalGrassmannGrading_zero_eq_span b]
    refine Submodule.subset_span ⟨insert n (orderedGenFinset (k + t)), ?_, rfl⟩
    have hnotmem : n ∉ orderedGenFinset (k + t) := by
      rw [mem_orderedGenFinset_iff]
      omega
    rw [Finset.card_insert_of_notMem hnotmem, card_orderedGenFinset]
    exact hk.add_odd ht |>.add_odd odd_one
  have hbot :
      monomialBasis b (insert n (orderedGenFinset (k + t))) ∈
        canonicalGrassmannGrading F L 0 ⊓ canonicalGrassmannGrading F L 1 :=
    ⟨hbasis0, hbasis1⟩
  rw [Superalgebra.inf_eq_bot (canonicalGrassmannGrading F L), Submodule.mem_bot] at hbot
  exact b.ExteriorAlgebra.ne_zero _ hbot

/-- Conversely, when `k` is odd, `methodBAut` is of canonical type. -/
theorem isCanonicalType_methodBAut_of_odd (hchar : ringChar F ≠ 2) {k t : ℕ} (hk : Odd k)
    (ht : Odd t) (b : Module.Basis ℕ+ F L) (lam : ℕ+ → F) :
    IsCanonicalType (methodBAut hchar b ht lam (Or.inl hk)).toAlgHom := by
  rw [isCanonicalType_iff_forall_basis b]
  intro n
  rw [AlgEquiv.toAlgHom_apply, methodBAut_grassmannGen]
  by_cases hn1 : (n : ℕ) ≤ k
  · rw [methodBGenMap_of_le b k t lam hn1]
    exact grassmannGen_mem_canonical_one b n
  · by_cases hn2 : (n : ℕ) ≤ k + t
    · rw [methodBGenMap_of_lt_le b k t lam (not_le.mp hn1) hn2]
      exact neg_mem (grassmannGen_mem_canonical_one b n)
    · have hgt : k + t < (n : ℕ) := not_le.mp hn2
      rw [methodBGenMap_of_gt b k t lam hgt, methodBPrefix_def,
        orderedGenProd_mul_grassmannGen_eq_basis b hgt]
      refine add_mem (neg_mem (grassmannGen_mem_canonical_one b n))
        (Submodule.smul_mem _ _ ?_)
      rw [canonicalGrassmannGrading_one_eq_span b]
      refine Submodule.subset_span ⟨insert n (orderedGenFinset (k + t)), ?_, rfl⟩
      have hnotmem : n ∉ orderedGenFinset (k + t) := by
        rw [mem_orderedGenFinset_iff]
        omega
      rw [Finset.card_insert_of_notMem hnotmem, card_orderedGenFinset]
      exact (hk.add_odd ht).add_one

end MethodB

end Papers.arxiv_2508_15628

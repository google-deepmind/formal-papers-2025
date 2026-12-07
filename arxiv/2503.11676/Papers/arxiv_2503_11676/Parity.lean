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

public import Papers.arxiv_2503_11676.Recurrence
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Auxiliary Sequence $g(n)$ and Even-Value Lower Density for $f_{2,q}(n)$

This module formalizes the first half of Section 4 of Ding, Liu, and Wang, *Note on a theorem of
Birch--Erdős and $m$-ary partitions* (`arXiv:2503.11676v3`):

* The auxiliary block sequence $g(n)$ (`gSeq q n`), defined by $g(0) = 0$ and
  $g(n) = f_{2,q}(qn - 1)$ for $n \ge 1$.
* Block constancy $g(n) = f_{2,q}(qn - r)$ for $1 \le r \le q$ (`expRepCount_mul_sub_eq_gSeq`),
  evaluation $g(n) = n$ for $n \le q$ (`gSeq_eq_self_of_le`), and the recurrence
  $g(n + 1) = g(n) + g(\lceil (n + 1) / q \rceil)$ (`gSeq_succ`, `gSeq_succ_ceil`).
* Lower asymptotic density of even values of $f_{2,q}(n)$ (`theorem3_even_liminf`):
  $\liminf_{x \to \infty} \#\{1 \le n \le x : 2 \mid f_{2,q}(n)\} / x \ge 1/(2q) - 1/(2q^2)$.

## Main declarations

* `Papers.«arxiv-2503.11676».gSeq`, `Papers.«arxiv-2503.11676».expRepCount_mul_sub_eq_gSeq`,
  `Papers.«arxiv-2503.11676».expRepCount_eq_gSeq`, `Papers.«arxiv-2503.11676».gSeq_eq_self_of_le`
* `Papers.«arxiv-2503.11676».gSeq_succ`, `Papers.«arxiv-2503.11676».gSeq_succ_ceil`
* `Papers.«arxiv-2503.11676».theorem3_even_liminf`

## Source correspondence

* Section 4 definition of $g(n)$ and `\label{definition-g}`: `gSeq`,
  `expRepCount_mul_sub_eq_gSeq`, `expRepCount_eq_gSeq`, `gSeq_eq_self_of_le`, `gSeq_succ`,
  `gSeq_succ_ceil`.
* `\label{thm3}` (even lower density): `theorem3_even_liminf`.
-/

public section

namespace Papers.arxiv_2503_11676

open scoped BigOperators

/-! ### 1. Auxiliary Sequence $g(n)$ and Block Recurrence -/

/-- Auxiliary block sequence $g(n)$ associated with $f_{2,q}$: $g(0) = 0$ and
$g(n) = f_{2,q}(qn - 1)$ for $n \ge 1$. -/
noncomputable def gSeq (q n : ℕ) : ℕ :=
  if n = 0 then 0 else expRepCount 2 q (q * n - 1)

/-- Definitional unfolding of `gSeq`. -/
theorem gSeq_def (q n : ℕ) :
    gSeq q n = if n = 0 then 0 else expRepCount 2 q (q * n - 1) := by rfl

/-- `gSeq q 0 = 0`. -/
@[simp]
theorem gSeq_zero (q : ℕ) : gSeq q 0 = 0 := by simp [gSeq]

/-- `gSeq q n = expRepCount 2 q (q * n - 1)` for `1 ≤ n`. -/
theorem gSeq_of_pos {q n : ℕ} (hn : 1 ≤ n) : gSeq q n = expRepCount 2 q (q * n - 1) := by
  rw [gSeq, ite_eq_right (by omega)]

/-- For odd $q > 2$ and $n \ge 1$, $f_{2,q}(qn - r) = g(n)$ for all $1 \le r \le q$. -/
theorem expRepCount_mul_sub_eq_gSeq {q : ℕ} (hq : 2 < q) (hq_odd : Odd q)
    {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    expRepCount 2 q (q * n - r) = gSeq q n := by
  rw [gSeq_of_pos hn]
  have hle : q * n - r ≤ q * n - 1 := by omega
  have hge : q * (n - 1) ≤ q * n - r := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have h1 : ∀ k, q * (n - 1) ≤ k → k < q * n - 1 →
      expRepCount 2 q (k + 1) = expRepCount 2 q k := by
    intro k hk1 hk2
    have hnd : ¬ q ∣ k + 1 := by
      rintro ⟨m, hm⟩
      have hm1 : n - 1 < m := Nat.lt_of_mul_lt_mul_left (by omega : q * (n - 1) < q * m)
      have hm2 : m < n := Nat.lt_of_mul_lt_mul_left (by omega : q * m < q * n)
      omega
    rw [theorem2 hq hq_odd k, ite_eq_right hnd]
  have hconst : ∀ m, q * (n - 1) ≤ m → m ≤ q * n - 1 →
      expRepCount 2 q m = expRepCount 2 q (q * n - 1) := by
    intro m _ hm2
    have hdiff : ∀ d, m + d ≤ q * n - 1 → expRepCount 2 q (m + d) = expRepCount 2 q m := by
      intro d hd
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, h1 (m + d) (by omega) (by omega), ih (by omega)]
    have h := hdiff (q * n - 1 - m) (by omega)
    rw [Nat.add_sub_cancel' hm2] at h
    exact h.symm
  exact hconst (q * n - r) hge hle

/-- For odd $q > 2$ and any $k \in \mathbb{N}$, $f_{2,q}(k) = g(\lfloor k / q \rfloor + 1)$. -/
theorem expRepCount_eq_gSeq {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (k : ℕ) :
    expRepCount 2 q k = gSeq q (k / q + 1) := by
  have hmod : k = q * (k / q) + k % q := (Nat.div_add_mod k q).symm
  have hlt : k % q < q := Nat.mod_lt k (by omega)
  have hle1 : q - k % q ≤ q := by omega
  have heq_add : q * (k / q + 1) - (q - k % q) = q * (k / q) + k % q := by
    rw [mul_add, mul_one, Nat.add_sub_assoc (by omega)]
    congr 1
    omega
  have hsub_eq : k = q * (k / q + 1) - (q - k % q) := (heq_add.trans hmod.symm).symm
  have hr1 : 1 ≤ q - k % q := by omega
  conv_lhs => rw [hsub_eq]
  exact expRepCount_mul_sub_eq_gSeq hq hq_odd (Nat.le_add_left 1 (k / q)) hr1 hle1

private lemma gSeq_one {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) : gSeq q 1 = 1 := by
  have h0 : expRepCount 2 q 0 = 1 := expRepCount_zero (by decide) (by omega)
  have heqq := expRepCount_mul_sub_eq_gSeq hq hq_odd (n := 1) (r := q) le_rfl (by omega) le_rfl
  rw [mul_one, Nat.sub_self, h0] at heqq
  exact heqq.symm

/-- Recurrence for $g(n)$: for any odd integer $q > 2$ and all $n \in \mathbb{N}$,
$g(n + 1) = g(n) + g(\lfloor n / q \rfloor + 1)$. -/
theorem gSeq_succ {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (n : ℕ) :
    gSeq q (n + 1) = gSeq q n + gSeq q (n / q + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [gSeq_one hq hq_odd]
  · rw [gSeq_of_pos (by omega), gSeq_of_pos (Nat.one_le_iff_ne_zero.mpr hn0)]
    have h1 : q * (n + 1) - 1 = q * n + (q - 1) := by rw [mul_add, mul_one]; omega
    have h2 : expRepCount 2 q (q * n + (q - 1)) = expRepCount 2 q (q * n) := by
      have hsub : q * n = q * (n + 1) - q := by rw [mul_add, mul_one]; omega
      have heq1 := expRepCount_mul_sub_eq_gSeq hq hq_odd (by omega : 1 ≤ n + 1)
        (by omega : 1 ≤ 1) (by omega : 1 ≤ q)
      have heq2 := expRepCount_mul_sub_eq_gSeq hq hq_odd (by omega : 1 ≤ n + 1)
        (by omega : 1 ≤ q) le_rfl
      rw [← h1, heq1, ← heq2, ← hsub]
    rw [h1, h2]
    have hqn1 : q * n = (q * n - 1) + 1 := by
      have : 1 ≤ q * n := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn0)
      omega
    rw [hqn1, theorem2 hq hq_odd (q * n - 1),
      ite_eq_left (by rw [← hqn1]; exact dvd_mul_right q n)]
    rw [← hqn1, Nat.mul_div_right _ (by omega), expRepCount_eq_gSeq hq hq_odd n]

/-- For any odd integer $q > 2$ and $n \le q$, $g(n) = n$. -/
theorem gSeq_eq_self_of_le {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) {n : ℕ} (hn : n ≤ q) :
    gSeq q n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gSeq_succ hq hq_odd n, ih (by omega), Nat.div_eq_of_lt (by omega), zero_add,
      gSeq_one hq hq_odd]

/-- Ceiling form of the $g(n)$ recurrence: for any odd integer $q > 2$ and all $n \in \mathbb{N}$,
$g(n + 1) = g(n) + g(\lceil (n + 1) / q \rceil)$. -/
theorem gSeq_succ_ceil {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (n : ℕ) :
    gSeq q (n + 1) = gSeq q n + gSeq q ⌈((n : ℝ) + 1) / q⌉₊ := by
  have hceil : ⌈((n : ℝ) + 1) / q⌉₊ = n / q + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero (n / q))]
    have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
    have hmod1 : n % q + 1 ≤ q := Nat.mod_lt n (by omega)
    have hdivR : (q : ℝ) * ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) = n := by exact_mod_cast hdiv
    have hmodR : ((n % q : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast hmod1
    have hq1 : ((n / q + 1 - 1 : ℕ) : ℝ) = (n / q : ℕ) := by simp
    rw [hq1, lt_div_iff₀ hqR, div_le_iff₀ hqR]
    constructor <;> push_cast <;> linarith
  rw [hceil, gSeq_succ hq hq_odd n]

/-! ### 2. Lower Density of Even Values -/

private lemma card_filter_even_gSeq_ge {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (M : ℕ) :
    ((Finset.Icc 1 ((M - 1) / (2 * q))).filter (fun j ↦ ¬ q ∣ j)).card ≤
      ((Finset.Icc 1 M).filter (fun n ↦ 2 ∣ gSeq q n)).card := by
  classical
  let J := (Finset.Icc 1 ((M - 1) / (2 * q))).filter (fun j ↦ ¬ q ∣ j)
  have hex : ∀ j ∈ J, ∃ n ∈ ({2 * j * q, 2 * j * q + 1, 2 * j + 1} : Finset ℕ),
      2 ∣ gSeq q n := by
    intro j _
    have hrec : gSeq q (2 * j * q + 1) = gSeq q (2 * j * q) + gSeq q (2 * j + 1) := by
      have h := gSeq_succ hq hq_odd (2 * j * q)
      rw [show 2 * j * q / q = 2 * j by
        rw [show 2 * j * q = q * (2 * j) by ring, Nat.mul_div_right _ (by omega)]] at h
      exact h
    by_cases h1 : 2 ∣ gSeq q (2 * j * q)
    · exact ⟨2 * j * q, by simp, h1⟩
    · by_cases h2 : 2 ∣ gSeq q (2 * j + 1)
      · exact ⟨2 * j + 1, by simp, h2⟩
      · refine ⟨2 * j * q + 1, by simp, ?_⟩
        rw [hrec]
        omega
  choose pick hpick_mem hpick_even using fun j : {j // j ∈ J} ↦ hex j.1 j.2
  have hinj : Function.Injective pick := by
    rintro ⟨j, hj⟩ ⟨ℓ, hℓ⟩ hEq
    have hj_mem := Finset.mem_filter.mp hj
    have hℓ_mem := Finset.mem_filter.mp hℓ
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem.1).1
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem.1).1
    have hjn : ¬ q ∣ j := hj_mem.2
    have hℓn : ¬ q ∣ ℓ := hℓ_mem.2
    have hmj := hpick_mem ⟨j, hj⟩
    have hmℓ := hpick_mem ⟨ℓ, hℓ⟩
    rw [hEq] at hmj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmj hmℓ
    have hjeq : j = ℓ := by
      rcases hmj with h1 | h1 | h1 <;> rcases hmℓ with h2 | h2 | h2
      · nlinarith
      · exfalso; have : 2 * (j * q) = 2 * (ℓ * q) + 1 := by linarith
        omega
      · exfalso; have : 2 * (j * q) = 2 * ℓ + 1 := by linarith
        omega
      · exfalso; have : 2 * (j * q) + 1 = 2 * (ℓ * q) := by linarith
        omega
      · nlinarith
      · exfalso; exact hℓn ⟨j, by nlinarith⟩
      · exfalso; have : 2 * j + 1 = 2 * (ℓ * q) := by linarith
        omega
      · exfalso; exact hjn ⟨ℓ, by nlinarith⟩
      · omega
    exact Subtype.ext hjeq
  have hsub : Finset.univ.image pick ⊆ (Finset.Icc 1 M).filter (fun n ↦ 2 ∣ gSeq q n) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨⟨j, hj⟩, _, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
    have hmul : 2 * j * q ≤ M - 1 := by
      have h1 : (2 * q) * ((M - 1) / (2 * q)) ≤ M - 1 := Nat.mul_div_le _ _
      nlinarith
    have h6 : 6 ≤ 2 * j * q := by nlinarith [hjI.1]
    have hm := hpick_mem ⟨j, hj⟩
    dsimp only at hm ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hjq : 2 * j + 1 ≤ 2 * j * q := by nlinarith [hjI.1]
    refine ⟨⟨?_, ?_⟩, hpick_even ⟨j, hj⟩⟩
    · rcases hm with h | h | h <;> rw [h] <;> omega
    · rcases hm with h | h | h <;> rw [h] <;> omega
  calc
    J.card = Fintype.card {j // j ∈ J} := (Fintype.card_coe J).symm
    _ = (Finset.univ.image pick).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ ((Finset.Icc 1 M).filter (fun n ↦ 2 ∣ gSeq q n)).card := Finset.card_le_card hsub

private lemma card_filter_not_dvd (q K : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 K).filter (fun j ↦ ¬ q ∣ j)).card = K - K / q := by
  have hdvd : ((Finset.Icc 1 K).filter (fun j ↦ q ∣ j)).card = K / q := by
    induction K with
    | zero => simp
    | succ K ih =>
      have hIcc_ins : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_ins, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih]
        rcases h with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp at hm
          · omega
        have hdiv1 : (K + 1) / q = m := by rw [hm, Nat.mul_div_right _ hq]
        have hdiv2 : K / q = m - 1 := by
          have hqm : q * m = q * (m - 1) + q := by
            rw [← mul_add_one, Nat.sub_add_cancel hm1]
          have hK : K = q * (m - 1) + (q - 1) := by omega
          rw [hK, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
        omega
      · rw [ih]
        have hlt : K % q + 1 < q := by
          have hltq := Nat.mod_lt K hq
          by_contra hge
          have hqeq : K % q + 1 = q := by omega
          have hdiv := Nat.div_add_mod K q
          exact h ⟨K / q + 1, by rw [mul_add_one]; omega⟩
        rw [show K + 1 = q * (K / q) + (K % q + 1) by have := Nat.div_add_mod K q; omega]
        rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, add_zero]
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 K) (p := fun j ↦ q ∣ j)
  rw [hdvd, Nat.card_Icc] at hpart
  omega

private lemma card_even_f_ge_q_mul_card_even_g {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (N : ℕ) :
    q * (((Finset.Icc 1 (N / q)).filter (fun n ↦ 2 ∣ gSeq q n)).card - 1) ≤
      ((Finset.Icc 1 N).filter (fun k ↦ 2 ∣ expRepCount 2 q k)).card := by
  classical
  let G := (Finset.Icc 2 (N / q)).filter (fun n ↦ 2 ∣ gSeq q n)
  have hGcard : ((Finset.Icc 1 (N / q)).filter (fun n ↦ 2 ∣ gSeq q n)).card - 1 ≤ G.card := by
    have hsub : (Finset.Icc 1 (N / q)).filter (fun n ↦ 2 ∣ gSeq q n) ⊆ insert 1 G := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases eq_or_ne n 1 with rfl | hn1
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn.1.2⟩, hn.2⟩)
    have h1 := Finset.card_le_card hsub
    have h2 : (insert 1 G).card ≤ G.card + 1 := Finset.card_insert_le 1 G
    omega
  let B : Finset (ℕ × ℕ) := G ×ˢ Finset.Icc 1 q
  have hinj : Set.InjOn (fun nr : ℕ × ℕ ↦ q * nr.1 - nr.2) B := by
    rintro ⟨n₁, r₁⟩ h₁ ⟨n₂, r₂⟩ h₂ hEq
    have h₁' := Finset.mem_product.mp h₁
    have h₂' := Finset.mem_product.mp h₂
    have hn1_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp h₁'.1).1
    have hn2_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp h₂'.1).1
    have hr1_mem := Finset.mem_Icc.mp h₁'.2
    have hr2_mem := Finset.mem_Icc.mp h₂'.2
    have hle1 : r₁ ≤ q * n₁ := by nlinarith [hn1_mem.1, hr1_mem.2]
    have hle2 : r₂ ≤ q * n₂ := by nlinarith [hn2_mem.1, hr2_mem.2]
    have hn : n₁ = n₂ := by
      have h1 : q * (n₁ - 1) ≤ q * n₁ - r₁ := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      have h2 : q * (n₂ - 1) ≤ q * n₂ - r₂ := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : q * n₁ ≤ q * (n₂ - 1) := Nat.mul_le_mul_left q (by omega)
        have heq_val : q * n₁ - r₁ = q * n₂ - r₂ := hEq
        omega
      · have : q * n₂ ≤ q * (n₁ - 1) := Nat.mul_le_mul_left q (by omega)
        have heq_val : q * n₁ - r₁ = q * n₂ - r₂ := hEq
        omega
    subst hn
    have heq_val : q * n₁ - r₁ = q * n₁ - r₂ := hEq
    exact Prod.ext rfl (by omega)
  have himg_sub : B.image (fun nr : ℕ × ℕ ↦ q * nr.1 - nr.2) ⊆
      (Finset.Icc 1 N).filter (fun k ↦ 2 ∣ expRepCount 2 q k) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨n, r⟩, hnr, rfl⟩
    have hnr' := Finset.mem_product.mp hnr
    have hnf := Finset.mem_filter.mp hnr'.1
    have hnI := Finset.mem_Icc.mp hnf.1
    have hrI := Finset.mem_Icc.mp hnr'.2
    have hk_ge : 1 ≤ q * n - r := by
      have : q * 1 ≤ q * (n - 1) := Nat.mul_le_mul_left q (by omega)
      have : q * (n - 1) ≤ q * n - r := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      omega
    have hk_le : q * n - r ≤ N := by
      have : q * n ≤ q * (N / q) := Nat.mul_le_mul_left q hnI.2
      have : q * (N / q) ≤ N := Nat.mul_div_le N q
      omega
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hk_ge, hk_le⟩, ?_⟩
    rw [expRepCount_mul_sub_eq_gSeq hq hq_odd (by omega) hrI.1 hrI.2]
    exact hnf.2
  have hBcard : B.card = q * G.card := by
    rw [Finset.card_product, Nat.card_Icc, show q + 1 - 1 = q by omega]
    ring
  calc
    q * (((Finset.Icc 1 (N / q)).filter (fun n ↦ 2 ∣ gSeq q n)).card - 1)
      ≤ q * G.card := Nat.mul_le_mul_left q hGcard
    _ = B.card := hBcard.symm
    _ = (B.image (fun nr : ℕ × ℕ ↦ q * nr.1 - nr.2)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc 1 N).filter (fun k ↦ 2 ∣ expRepCount 2 q k)).card :=
      Finset.card_le_card himg_sub

/-- For any odd integer $q > 2$, the lower asymptotic density of integers $n \ge 1$ at which
$f_{2,q}(n)$ is even satisfies
$$\liminf_{x \to \infty} \frac{\#\{1 \le n \le x : 2 \mid f_{2,q}(n)\}}{x} \ge
  \frac{1}{2q} - \frac{1}{2q^2}.$$ -/
theorem theorem3_even_liminf {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) :
    1 / (2 * (q : ℝ)) - 1 / (2 * (q : ℝ) ^ 2) ≤
      Filter.liminf
        (fun x : ℝ ↦
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 q n)).card : ℝ) / x)
        Filter.atTop := by
  let ratio : ℝ → ℝ :=
    fun x ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 q n)).card : ℝ) / x
  have hbdd_above : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop ratio := by
    refine Filter.IsBoundedUnder.isCoboundedUnder_ge
      (Filter.isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hcard_le : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 q n)).card ≤ ⌊x⌋₊ := by
      calc ((Finset.Icc 1 ⌊x⌋₊).filter _).card ≤ (Finset.Icc 1 ⌊x⌋₊).card :=
            Finset.card_filter_le _ _
        _ = ⌊x⌋₊ := by simp
    have hleR : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 q n)).card : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hcard_le) (Nat.floor_le (by linarith))
    exact (div_le_one (by linarith : 0 < x)).mpr hleR
  refine le_of_forall_lt fun b hb ↦ ?_
  have hb' : (b + (1 / (2 * (q : ℝ)) - 1 / (2 * (q : ℝ) ^ 2))) / 2 <
      1 / (2 * (q : ℝ)) - 1 / (2 * (q : ℝ) ^ 2) := by linarith
  refine lt_of_lt_of_le (by linarith :
      b < (b + (1 / (2 * (q : ℝ)) - 1 / (2 * (q : ℝ) ^ 2))) / 2)
    (Filter.le_liminf_of_le hbdd_above ?_)
  have hlim_lb : Filter.Tendsto
      (fun x : ℝ ↦
        (q : ℝ) * (((((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) -
          (((⌊x⌋₊ / q - 1) / (2 * q) / q : ℕ) : ℝ)) - 1) / x)
      Filter.atTop (nhds (1 / (2 * (q : ℝ)) - 1 / (2 * (q : ℝ) ^ 2))) := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hq_ge3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    have hq_ne : (q : ℝ) ≠ 0 := hqR.ne'
    have h1 : Filter.Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) / x)
        Filter.atTop (nhds (1 / (2 * (q : ℝ) ^ 2))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun x : ℝ ↦ (x - 4 * (q : ℝ) ^ 2) / (2 * (q : ℝ) ^ 2 * x))
        (h := fun x : ℝ ↦ x / (2 * (q : ℝ) ^ 2 * x)) ?_ ?_ ?_ ?_
      · have hlim_sub : Filter.Tendsto
            (fun x : ℝ ↦ 1 / (2 * (q : ℝ) ^ 2) - 2 / x)
            Filter.atTop (nhds (1 / (2 * (q : ℝ) ^ 2))) := by
          have h2 : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) / x) Filter.atTop (nhds 0) := by
            have h2' : (fun x : ℝ ↦ (2 : ℝ) / x) = fun x ↦ (2 : ℝ) * x⁻¹ := by
              ext x; rw [div_eq_mul_inv]
            rw [h2']
            simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
          have hlim_sub' := (tendsto_const_nhds (x := 1 / (2 * (q : ℝ) ^ 2))).sub h2
          rwa [sub_zero] at hlim_sub'
        refine hlim_sub.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : x ≠ 0 := by linarith
        field_simp [hq_ne, hx0]
        ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : x ≠ 0 := by linarith
        field_simp [hq_ne, hx0]
      · filter_upwards [Filter.eventually_ge_atTop (4 * (q : ℝ) ^ 2)] with x hx
        have h4q : (0 : ℝ) < 4 * q ^ 2 := by positivity
        have hx0 : 0 < x := lt_of_lt_of_le h4q hx
        rw [div_le_div_iff₀ (by positivity) hx0]
        have hfloor : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
        have hq1 : (q : ℝ) ≤ ⌊x⌋₊ := by
          have : (4 : ℝ) * q ^ 2 - 1 ≥ q := by nlinarith [hq_ge3]
          linarith
        have hM_ge : (x / q - 3 : ℝ) < ((⌊x⌋₊ / q - 1 : ℕ) : ℝ) := by
          have hdiv1 : (q : ℝ) * ((⌊x⌋₊ / q : ℕ) : ℝ) + q > (⌊x⌋₊ : ℝ) := by
            have := Nat.div_add_mod ⌊x⌋₊ q
            have hm := Nat.mod_lt ⌊x⌋₊ (by omega : 0 < q)
            have h1' : (q : ℝ) * ((⌊x⌋₊ / q : ℕ) : ℝ) + ((⌊x⌋₊ % q : ℕ) : ℝ) = ⌊x⌋₊ := by
              exact_mod_cast this
            have h2' : ((⌊x⌋₊ % q : ℕ) : ℝ) < q := by exact_mod_cast hm
            linarith
          have hge1 : 1 ≤ ⌊x⌋₊ / q := by
            rw [Nat.le_div_iff_mul_le (by omega), one_mul]
            exact_mod_cast hq1
          rw [Nat.cast_sub hge1, Nat.cast_one]
          have h1' : x - 1 < (q : ℝ) * ((⌊x⌋₊ / q : ℕ) : ℝ) + q := by linarith
          have h2' : x - 2 * (q : ℝ) - 1 < (q : ℝ) * (((⌊x⌋₊ / q : ℕ) : ℝ) - 1) := by
            have hmul_sub : (q : ℝ) * (((⌊x⌋₊ / q : ℕ) : ℝ) - 1) =
                (q : ℝ) * ((⌊x⌋₊ / q : ℕ) : ℝ) - q := by ring
            linarith [h1', hmul_sub]
          have h3' : (x - 2 * (q : ℝ) - 1) / q < ((⌊x⌋₊ / q : ℕ) : ℝ) - 1 :=
            (div_lt_iff₀ hqR).mpr (by linarith)
          have h4' : x / q - 2 - 1 / q = (x - 2 * (q : ℝ) - 1) / q := by field_simp [hq_ne]
          have h5' : (1 : ℝ) / q ≤ 1 := div_le_one_of_le₀ (by linarith) hqR.le
          linarith
        have hK_ge : ((⌊x⌋₊ / q - 1 : ℕ) : ℝ) / (2 * q) - 1 <
            (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) := by
          have := Nat.div_add_mod (⌊x⌋₊ / q - 1) (2 * q)
          have hm := Nat.mod_lt (⌊x⌋₊ / q - 1) (by omega : 0 < 2 * q)
          have h1' : (2 * (q : ℝ)) * (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) +
              (((⌊x⌋₊ / q - 1) % (2 * q) : ℕ) : ℝ) = ((⌊x⌋₊ / q - 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          have h2' : (((⌊x⌋₊ / q - 1) % (2 * q) : ℕ) : ℝ) < 2 * q := by exact_mod_cast hm
          have h3' : ((⌊x⌋₊ / q - 1 : ℕ) : ℝ) - 2 * q <
              (2 * (q : ℝ)) * (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) := by linarith
          have h4' : (((⌊x⌋₊ / q - 1 : ℕ) : ℝ) - 2 * q) / (2 * q) <
              (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr (by linarith)
          have h5' : ((⌊x⌋₊ / q - 1 : ℕ) : ℝ) / (2 * q) - 1 =
              (((⌊x⌋₊ / q - 1 : ℕ) : ℝ) - 2 * q) / (2 * q) := by field_simp [hq_ne]
          linarith
        have hcomb : (x - 4 * (q : ℝ) ^ 2) / (2 * q ^ 2) ≤
            (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) := by
          have h1' : (x / q - 3) / (2 * q) - 1 = (x - 3 * q - 2 * q ^ 2) / (2 * q ^ 2) := by
            field_simp [hq_ne]
          have h2' : 3 * (q : ℝ) + 2 * q ^ 2 ≤ 4 * q ^ 2 := by nlinarith [hq_ge3]
          have hdiv_lt : (x / q - 3) / (2 * q) < ((⌊x⌋₊ / q - 1 : ℕ) : ℝ) / (2 * q) :=
            div_lt_div_of_pos_right hM_ge (by positivity)
          have hsub_le : (x - 4 * q ^ 2) / (2 * q ^ 2) ≤ (x / q - 3) / (2 * q) - 1 := by
            rw [h1']
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        rw [div_le_iff₀ (by positivity)] at hcomb
        nlinarith
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        rw [div_le_div_iff₀ hx0 (by positivity)]
        have h1' : 2 * q * ((⌊x⌋₊ / q - 1) / (2 * q)) ≤ ⌊x⌋₊ / q - 1 := Nat.mul_div_le _ _
        have h2' : q * (⌊x⌋₊ / q) ≤ ⌊x⌋₊ := Nat.mul_div_le _ _
        have hleN : 2 * q ^ 2 * ((⌊x⌋₊ / q - 1) / (2 * q)) ≤ ⌊x⌋₊ := by
          calc 2 * q ^ 2 * ((⌊x⌋₊ / q - 1) / (2 * q))
              = q * (2 * q * ((⌊x⌋₊ / q - 1) / (2 * q))) := by ring
            _ ≤ q * (⌊x⌋₊ / q - 1) := Nat.mul_le_mul_left q h1'
            _ ≤ q * (⌊x⌋₊ / q) := Nat.mul_le_mul_left q (Nat.sub_le _ 1)
            _ ≤ ⌊x⌋₊ := h2'
        have hleR : 2 * (q : ℝ) ^ 2 * (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
          exact_mod_cast hleN
        nlinarith [Nat.floor_le (by linarith : 0 ≤ x)]
    have h2 : Filter.Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ / q - 1) / (2 * q) / q : ℕ) / x)
        Filter.atTop (nhds (1 / (2 * (q : ℝ) ^ 3))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun x : ℝ ↦ (x / (2 * (q : ℝ) ^ 2) - 2 - q) / ((q : ℝ) * x))
        (h := fun x : ℝ ↦ x / (2 * (q : ℝ) ^ 3 * x)) ?_ ?_ ?_ ?_
      · have hlim_sub : Filter.Tendsto
            (fun x : ℝ ↦ 1 / (2 * (q : ℝ) ^ 3) - (2 + (q : ℝ)) / ((q : ℝ) * x))
            Filter.atTop (nhds (1 / (2 * (q : ℝ) ^ 3))) := by
          have h0 : Filter.Tendsto (fun x : ℝ ↦ (2 + (q : ℝ)) / ((q : ℝ) * x))
              Filter.atTop (nhds 0) := by
            have h0' : (fun x : ℝ ↦ (2 + (q : ℝ)) / ((q : ℝ) * x)) =
                fun x : ℝ ↦ ((2 + (q : ℝ)) / (q : ℝ)) * x⁻¹ := by
              ext x; ring
            rw [h0']
            simpa using
              (tendsto_const_nhds (x := (2 + (q : ℝ)) / (q : ℝ))).mul tendsto_inv_atTop_zero
          have hlim_sub' := (tendsto_const_nhds (x := 1 / (2 * (q : ℝ) ^ 3))).sub h0
          rwa [sub_zero] at hlim_sub'
        refine hlim_sub.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : x ≠ 0 := by linarith
        field_simp [hq_ne, hx0]
        ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : x ≠ 0 := by linarith
        field_simp [hq_ne, hx0]
      · filter_upwards [Filter.eventually_ge_atTop (6 * (q : ℝ) ^ 3)] with x hx
        have h6q : (0 : ℝ) < 6 * q ^ 3 := by positivity
        have hx0 : 0 < x := lt_of_lt_of_le h6q hx
        rw [div_le_div_iff₀ (by positivity) hx0]
        have hK_ge : x / (2 * (q : ℝ) ^ 2) - 2 < (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) := by
          have hfloor : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
          have hq1 : (q : ℝ) ≤ ⌊x⌋₊ := by
            have : (6 : ℝ) * q ^ 3 - 1 ≥ q := by nlinarith [hq_ge3]
            linarith
          have hge1 : 1 ≤ ⌊x⌋₊ / q := by
            rw [Nat.le_div_iff_mul_le (by omega), one_mul]
            exact_mod_cast hq1
          have hdiv1 : (q : ℝ) * ((⌊x⌋₊ / q : ℕ) : ℝ) + q > (⌊x⌋₊ : ℝ) := by
            have := Nat.div_add_mod ⌊x⌋₊ q
            have hm := Nat.mod_lt ⌊x⌋₊ (by omega : 0 < q)
            have h1' : (q : ℝ) * ((⌊x⌋₊ / q : ℕ) : ℝ) + ((⌊x⌋₊ % q : ℕ) : ℝ) = ⌊x⌋₊ := by
              exact_mod_cast this
            have h2' : ((⌊x⌋₊ % q : ℕ) : ℝ) < q := by exact_mod_cast hm
            linarith
          have hM_ge : (x - 2 * q - 1) / q < ((⌊x⌋₊ / q - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hge1, Nat.cast_one]
            have hmul_sub : (q : ℝ) * (((⌊x⌋₊ / q : ℕ) : ℝ) - 1) =
                (q : ℝ) * ((⌊x⌋₊ / q : ℕ) : ℝ) - q := by ring
            have h1' : x - 2 * q - 1 < (q : ℝ) * (((⌊x⌋₊ / q : ℕ) : ℝ) - 1) := by linarith
            exact (div_lt_iff₀ hqR).mpr (by linarith)
          have hdiv2 : 2 * (q : ℝ) * (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) + 2 * q >
              ((⌊x⌋₊ / q - 1 : ℕ) : ℝ) := by
            have := Nat.div_add_mod (⌊x⌋₊ / q - 1) (2 * q)
            have hm := Nat.mod_lt (⌊x⌋₊ / q - 1) (by omega : 0 < 2 * q)
            have h1' : (2 * (q : ℝ)) * (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) +
                (((⌊x⌋₊ / q - 1) % (2 * q) : ℕ) : ℝ) = ((⌊x⌋₊ / q - 1 : ℕ) : ℝ) := by
              exact_mod_cast this
            have h2' : (((⌊x⌋₊ / q - 1) % (2 * q) : ℕ) : ℝ) < 2 * q := by exact_mod_cast hm
            linarith
          have h1' : (2 * (q : ℝ) ^ 2) * (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) + 4 * q ^ 2 > x := by
            have hlt_q : (x - 2 * q - 1) / q <
                2 * q * (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) + 2 * q := lt_trans hM_ge hdiv2
            have hmul_lt := (div_lt_iff₀ hqR).mp hlt_q
            have h2q_le : 2 * (q : ℝ) ^ 2 + 2 * (q : ℝ) + 1 ≤ 4 * (q : ℝ) ^ 2 := by
              nlinarith [hq_ge3]
            nlinarith
          have hdiv_lt'' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * q ^ 2)).mpr
            (by linarith : x - 4 * (q : ℝ) ^ 2 <
              (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) * (2 * q ^ 2))
          have heq' : x / (2 * (q : ℝ) ^ 2) - 2 = (x - 4 * (q : ℝ) ^ 2) / (2 * q ^ 2) := by
            field_simp [hq_ne]
            ring
          linarith
        have hdiv3 : (q : ℝ) * (((⌊x⌋₊ / q - 1) / (2 * q) / q : ℕ) : ℝ) + q >
            (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) := by
          have := Nat.div_add_mod ((⌊x⌋₊ / q - 1) / (2 * q)) q
          have hm := Nat.mod_lt ((⌊x⌋₊ / q - 1) / (2 * q)) (by omega : 0 < q)
          have h1' : (q : ℝ) * (((⌊x⌋₊ / q - 1) / (2 * q) / q : ℕ) : ℝ) +
              (((⌊x⌋₊ / q - 1) / (2 * q) % q : ℕ) : ℝ) =
              (((⌊x⌋₊ / q - 1) / (2 * q) : ℕ) : ℝ) := by
            exact_mod_cast this
          have h2' : (((⌊x⌋₊ / q - 1) / (2 * q) % q : ℕ) : ℝ) < q := by exact_mod_cast hm
          linarith
        have hlt3 : x / (2 * (q : ℝ) ^ 2) - 2 - q <
            (q : ℝ) * (((⌊x⌋₊ / q - 1) / (2 * q) / q : ℕ) : ℝ) := by linarith
        have hmul_sub : (x / (2 * (q : ℝ) ^ 2) - 2 - q) * x <
            (q : ℝ) * (((⌊x⌋₊ / q - 1) / (2 * q) / q : ℕ) : ℝ) * x :=
          mul_lt_mul_of_pos_right hlt3 hx0
        nlinarith
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        rw [div_le_div_iff₀ hx0 (by positivity)]
        have h1' : q * (((⌊x⌋₊ / q - 1) / (2 * q)) / q) ≤ (⌊x⌋₊ / q - 1) / (2 * q) :=
          Nat.mul_div_le _ _
        have h2' : 2 * q * ((⌊x⌋₊ / q - 1) / (2 * q)) ≤ ⌊x⌋₊ / q - 1 := Nat.mul_div_le _ _
        have h3' : q * (⌊x⌋₊ / q) ≤ ⌊x⌋₊ := Nat.mul_div_le _ _
        have hleN : 2 * q ^ 3 * (((⌊x⌋₊ / q - 1) / (2 * q)) / q) ≤ ⌊x⌋₊ := by
          calc 2 * q ^ 3 * (((⌊x⌋₊ / q - 1) / (2 * q)) / q)
              = q * (2 * q * (q * (((⌊x⌋₊ / q - 1) / (2 * q)) / q))) := by ring
            _ ≤ q * (2 * q * ((⌊x⌋₊ / q - 1) / (2 * q))) :=
                Nat.mul_le_mul_left q (Nat.mul_le_mul_left (2 * q) h1')
            _ ≤ q * (⌊x⌋₊ / q - 1) := Nat.mul_le_mul_left q h2'
            _ ≤ q * (⌊x⌋₊ / q) := Nat.mul_le_mul_left q (Nat.sub_le _ 1)
            _ ≤ ⌊x⌋₊ := h3'
        have hleR :
            2 * (q : ℝ) ^ 3 * ((((⌊x⌋₊ / q - 1) / (2 * q)) / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
          exact_mod_cast hleN
        nlinarith [Nat.floor_le (by linarith : 0 ≤ x)]
    have hdiff := (h1.sub h2).const_mul (q : ℝ)
    have hinv : Filter.Tendsto (fun x : ℝ ↦ (q : ℝ) / x) Filter.atTop (nhds 0) := by
      have : (fun x : ℝ ↦ (q : ℝ) / x) = fun x : ℝ ↦ (q : ℝ) * x⁻¹ := by ext x; ring
      rw [this]
      simpa using (tendsto_const_nhds (x := (q : ℝ))).mul tendsto_inv_atTop_zero
    have hsub := hdiff.sub hinv
    have hlim_eq : (q : ℝ) * (1 / (2 * (q : ℝ) ^ 2) - 1 / (2 * (q : ℝ) ^ 3)) - 0 =
        1 / (2 * (q : ℝ)) - 1 / (2 * (q : ℝ) ^ 2) := by
      field_simp [hq_ne]
      ring
    rw [hlim_eq] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    field_simp [hx0]
  have hlt := hlim_lb.eventually (lt_mem_nhds hb')
  filter_upwards [hlt, Filter.eventually_ge_atTop (1 : ℝ)] with x hx_lt hx1
  refine le_of_lt (lt_of_lt_of_le hx_lt ?_)
  rw [div_le_div_iff_of_pos_right (by linarith)]
  have hcard1 := card_filter_even_gSeq_ge hq hq_odd (⌊x⌋₊ / q)
  rw [card_filter_not_dvd q ((⌊x⌋₊ / q - 1) / (2 * q)) (by omega)] at hcard1
  have hcard2 := card_even_f_ge_q_mul_card_even_g hq hq_odd ⌊x⌋₊
  have hle_div : ((⌊x⌋₊ / q - 1) / (2 * q)) / q ≤ (⌊x⌋₊ / q - 1) / (2 * q) :=
    Nat.div_le_self _ _
  have hleN : q * (((⌊x⌋₊ / q - 1) / (2 * q) - (⌊x⌋₊ / q - 1) / (2 * q) / q) - 1) ≤
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 q n)).card :=
    (Nat.mul_le_mul_left q (Nat.sub_le_sub_right hcard1 1)).trans hcard2
  have hleR : (q : ℝ) * (((((⌊x⌋₊ / q - 1) / (2 * q) - (⌊x⌋₊ / q - 1) / (2 * q) / q : ℕ) : ℝ) -
      1)) ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 q n)).card : ℝ) := by
    by_cases hpos : 1 ≤ (⌊x⌋₊ / q - 1) / (2 * q) - (⌊x⌋₊ / q - 1) / (2 * q) / q
    · have hcast : (((⌊x⌋₊ / q - 1) / (2 * q) - (⌊x⌋₊ / q - 1) / (2 * q) / q - 1 : ℕ) : ℝ) =
          (((⌊x⌋₊ / q - 1) / (2 * q) - (⌊x⌋₊ / q - 1) / (2 * q) / q : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hleN
    · have hzero : (⌊x⌋₊ / q - 1) / (2 * q) - (⌊x⌋₊ / q - 1) / (2 * q) / q = 0 := by omega
      rw [hzero, Nat.cast_zero, zero_sub, mul_neg_one]
      have hneg : -(q : ℝ) ≤ 0 := by linarith
      exact hneg.trans (Nat.cast_nonneg _)
  rw [Nat.cast_sub hle_div] at hleR
  exact hleR

end Papers.arxiv_2503_11676

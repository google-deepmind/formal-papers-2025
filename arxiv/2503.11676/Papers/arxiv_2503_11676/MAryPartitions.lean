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

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Consequences of the $f_{2,q}$ Recurrence and $m$-ary Partition Correspondence

This module formalizes the immediate corollaries of the $f_{2,q}$ recurrence and the $m$-ary
partition results from Section 1 of Ding, Liu, and Wang, *Note on a theorem of Birch--Erdős and
$m$-ary partitions* (`arXiv:2503.11676v3`):

* Monotonicity $f_{2,q}(n) \le f_{2,q}(n + 1)$ (`corollary4`), natural density $(q - 1)/q$ of
  $\{n : f_{2,q}(n + 1) = f_{2,q}(n)\}$ (`corollary5`), prefix-sum identity
  $f_{2,q}(qm + r) = 1 + \sum_{i = 1}^m f_{2,q}(i)$ (`corollary6`), and comparison
  $f_{2,q_2}(n) \le f_{2,q_1}(n)$ for odd $q_2 > q_1 > 2$ (`corollary7`).
* Reduction of `conjecture4` from $1 < p < q$ to $2 < p < q$ (`conjecture4_iff_gt_two`) via the
  unconditional $p = 2$ plateau sequence $n = q(k + 1)$.
* The exact recurrence `mAryPartitionCount_succ` for $b_m(n)$ ($m \ge 2$), the identity
  $f_{2,q}(n) = b_q(n)$ for odd $q > 2$ (`proposition1`), and the concrete benchmark
  `mAryPartitionCount_three_three` ($b_3(3) = 2$).

## Main declarations

* `Papers.«arxiv-2503.11676».corollary4`, `Papers.«arxiv-2503.11676».corollary5`,
  `Papers.«arxiv-2503.11676».corollary6`, `Papers.«arxiv-2503.11676».corollary7`
* `Papers.«arxiv-2503.11676».conjecture4_iff_gt_two`
* `Papers.«arxiv-2503.11676».mAryPartitionCount_succ`,
  `Papers.«arxiv-2503.11676».proposition1`,
  `Papers.«arxiv-2503.11676».mAryPartitionCount_three_three`

## Source correspondence

* `\label{cor4}`–`\label{cor7}`: `corollary4`–`corollary7`.
* Conjecture 4 (`\label{conjecture3}`, $p = 2$ case vs. $p > 2$): `conjecture4_iff_gt_two`.
* `\label{pro1}` and Mahler–Rødseth $m$-ary partition recurrence: `mAryPartitionCount_succ`,
  `proposition1`, `mAryPartitionCount_three_three`.
-/

public section

namespace Papers.arxiv_2503_11676

open scoped BigOperators

/-! ### 1. Monotonicity, Plateau Density, Prefix Sums, and Base Comparison -/

/-- For any odd integer $q > 2$ and any $n \in \mathbb{N}$ (generalizing $n \ge 1$),
$f_{2,q}(n) \le f_{2,q}(n + 1)$. -/
theorem corollary4 {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (n : ℕ) :
    expRepCount 2 q n ≤ expRepCount 2 q (n + 1) := by
  rw [theorem2 hq hq_odd n]
  split_ifs <;> omega

private lemma card_filter_dvd_succ (q N : ℕ) (hq : 2 < q) :
    ((Finset.Icc 1 N).filter (fun n ↦ q ∣ n + 1)).card = (N + 1) / q := by
  induction N with
  | zero =>
    have hq0 : (1 : ℕ) / q = 0 := Nat.div_eq_of_lt (by omega)
    simp [hq0]
  | succ N ih =>
    have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
    have hIcc_ins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_ins, Finset.filter_insert]
    split_ifs with hdvd
    · rw [Finset.card_insert_of_notMem (fun h ↦ hmem (Finset.mem_filter.mp h).1), ih]
      rcases hdvd with ⟨k, hk⟩
      have hk1 : k ≥ 1 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk
        · omega
      have hdiv1 : (N + 1 + 1) / q = k := by
        rw [hk, Nat.mul_div_right _ (by omega)]
      have hqk : q * k = q * (k - 1) + q := by
        rw [← mul_add_one, Nat.sub_add_cancel hk1]
      have hN1 : N + 1 = q * (k - 1) + (q - 1) := by omega
      have hdiv2 : (N + 1) / q = k - 1 := by
        rw [hN1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      omega
    · rw [ih]
      have hlt : (N + 1) % q + 1 < q := by
        have hltq := Nat.mod_lt (N + 1) (by omega : 0 < q)
        by_contra hge
        have hqeq : (N + 1) % q + 1 = q := by omega
        have hdiv := Nat.div_add_mod (N + 1) q
        exact hdvd ⟨(N + 1) / q + 1, by rw [mul_add_one]; omega⟩
      have hdiv : (N + 1 + 1) / q = (N + 1) / q := by
        rw [show N + 1 + 1 = q * ((N + 1) / q) + ((N + 1) % q + 1) by
          have := Nat.div_add_mod (N + 1) q; omega]
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
      exact hdiv.symm

/-- For any odd integer $q > 2$,
$$\lim_{x \to \infty} \frac{\#\{1 \le n \le x : f_{2,q}(n + 1) = f_{2,q}(n)\}}{x}
  = \frac{q - 1}{q}.$$ -/
theorem corollary5 {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ expRepCount 2 q (n + 1) = expRepCount 2 q n)).card : ℝ) / x)
      Filter.atTop (nhds (((q : ℝ) - 1) / q)) := by
  have heq_pred : ∀ n : ℕ,
      (expRepCount 2 q (n + 1) = expRepCount 2 q n) ↔ ¬ q ∣ n + 1 := by
    intro n
    rw [theorem2 hq hq_odd n]
    split_ifs with hdvd
    · have hpos : 1 ≤ expRepCount 2 q ((n + 1) / q) := one_le_expRepCount_two q _
      constructor
      · intro heq; omega
      · intro h; exact absurd hdvd h
    · simp [hdvd]
  have hcard : ∀ N : ℕ,
      ((Finset.Icc 1 N).filter (fun n ↦ expRepCount 2 q (n + 1) = expRepCount 2 q n)).card =
        N - (N + 1) / q := by
    intro N
    have hfilt : (Finset.Icc 1 N).filter (fun n ↦ expRepCount 2 q (n + 1) = expRepCount 2 q n) =
        (Finset.Icc 1 N).filter (fun n ↦ ¬ q ∣ n + 1) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hn, heq⟩ ↦ ⟨hn, (heq_pred n).mp heq⟩,
        fun ⟨hn, hnd⟩ ↦ ⟨hn, (heq_pred n).mpr hnd⟩⟩
    rw [hfilt]
    have hpart :=
      Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := fun n ↦ q ∣ n + 1)
    rw [card_filter_dvd_succ q N hq, Nat.card_Icc] at hpart
    omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hratio : Filter.Tendsto
      (fun x : ℝ ↦ (1 : ℝ) - ((⌊x⌋₊ + 1) / q : ℕ) / x)
      Filter.atTop (nhds (((q : ℝ) - 1) / q)) := by
    have hlim_div : Filter.Tendsto (fun x : ℝ ↦ (((⌊x⌋₊ + 1) / q : ℕ) : ℝ) / x)
        Filter.atTop (nhds (1 / (q : ℝ))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun x : ℝ ↦ (x - q) / (q * x))
        (h := fun x : ℝ ↦ (x + 1) / (q * x)) ?_ ?_ ?_ ?_
      · have hlim_sub : Filter.Tendsto (fun x : ℝ ↦ 1 / (q : ℝ) - 1 / x)
            Filter.atTop (nhds (1 / (q : ℝ))) := by
          simpa using (tendsto_const_nhds (x := (1 / (q : ℝ)))).sub tendsto_inv_atTop_zero
        refine hlim_sub.congr' ?_
        filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with x hx
        field_simp
      · have h0 : Filter.Tendsto (fun x : ℝ ↦ 1 / ((q : ℝ) * x)) Filter.atTop (nhds 0) := by
          have : (fun x : ℝ ↦ 1 / ((q : ℝ) * x)) = fun x : ℝ ↦ (1 / (q : ℝ)) * x⁻¹ := by
            ext x; ring
          rw [this]
          simpa using (tendsto_const_nhds (x := 1 / (q : ℝ))).mul tendsto_inv_atTop_zero
        have hlim_add : Filter.Tendsto (fun x : ℝ ↦ 1 / (q : ℝ) + 1 / ((q : ℝ) * x))
            Filter.atTop (nhds (1 / (q : ℝ))) := by
          simpa using (tendsto_const_nhds (x := 1 / (q : ℝ))).add h0
        refine hlim_add.congr' ?_
        filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with x hx
        field_simp
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        rw [div_le_div_iff₀ (mul_pos hqR hx0) hx0]
        have hfloor : x - 1 < (⌊x⌋₊ : ℝ) := by
          have := Nat.lt_floor_add_one x
          linarith
        have hqmod : ((⌊x⌋₊ + 1) % q : ℕ) ≤ q - 1 :=
          Nat.le_pred_of_lt (Nat.mod_lt _ (by omega))
        have hdiv_eq : q * ((⌊x⌋₊ + 1) / q) + (⌊x⌋₊ + 1) % q = ⌊x⌋₊ + 1 :=
          Nat.div_add_mod (⌊x⌋₊ + 1) q
        have hdivR : (q : ℝ) * (((⌊x⌋₊ + 1) / q : ℕ) : ℝ) + ((⌊x⌋₊ + 1) % q : ℕ) =
            (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast hdiv_eq
        have hmodR : (((⌊x⌋₊ + 1) % q : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
          have : (1 : ℕ) ≤ q := by omega
          have h1 : (((⌊x⌋₊ + 1) % q : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hqmod
          rwa [Nat.cast_sub this, Nat.cast_one] at h1
        nlinarith
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        rw [div_le_div_iff₀ hx0 (mul_pos hqR hx0)]
        have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
        have hdiv_le : q * ((⌊x⌋₊ + 1) / q) ≤ ⌊x⌋₊ + 1 := Nat.mul_div_le _ _
        have hdivR : (q : ℝ) * (((⌊x⌋₊ + 1) / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by
          exact_mod_cast hdiv_le
        nlinarith
    have htarget : (1 : ℝ) - 1 / (q : ℝ) = ((q : ℝ) - 1) / q := by field_simp
    rw [← htarget]
    exact tendsto_const_nhds.sub hlim_div
  have hdiff_zero : Filter.Tendsto
      (fun x : ℝ ↦ ((⌊x⌋₊ : ℝ) - x) / x) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun x : ℝ ↦ -1 / x) (h := fun _ ↦ 0) ?_ tendsto_const_nhds ?_ ?_
    · have : (fun x : ℝ ↦ -1 / x) = fun x : ℝ ↦ (-1 : ℝ) * x⁻¹ := by ext x; ring
      rw [this]
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).mul tendsto_inv_atTop_zero
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      rw [div_le_div_iff_of_pos_right hx0]
      have := Nat.lt_floor_add_one x
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.floor_le (by linarith))) hx0.le
  have hsum := hratio.add hdiff_zero
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  rw [hcard ⌊x⌋₊]
  have hle : (⌊x⌋₊ + 1) / q ≤ ⌊x⌋₊ := by
    rcases eq_or_ne ⌊x⌋₊ 0 with h0 | hpos
    · rw [h0, Nat.div_eq_of_lt (by omega)]
    · have h1 : (⌊x⌋₊ + 1) / q ≤ (⌊x⌋₊ + 1) / 2 := Nat.div_le_div_left (by omega) (by decide)
      omega
  rw [Nat.cast_sub hle]
  field_simp
  ring

private lemma theorem2_sum_range {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (n : ℕ) :
    expRepCount 2 q n = 1 + ∑ i ∈ Finset.Icc 1 (n / q), expRepCount 2 q i := by
  induction n with
  | zero =>
    have hq0 : (0 : ℕ) / q = 0 := by simp
    simp [hq0, expRepCount_zero (by decide : 1 ≤ 2) (by omega : 1 ≤ q)]
  | succ n ih =>
    rw [theorem2 hq hq_odd n, ih]
    split_ifs with hdvd
    · rcases hdvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk
        · omega
      have hdiv_succ : (n + 1) / q = k := by rw [hk, Nat.mul_div_right _ (by omega)]
      have hqk : q * k = q * (k - 1) + q := by
        rw [← mul_add_one, Nat.sub_add_cancel hk1]
      have hnq : n = q * (k - 1) + (q - 1) := by omega
      have hdiv_n : n / q = k - 1 := by
        rw [hnq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hIcc_ins : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hdiv_succ, hdiv_n, hIcc_ins, Finset.sum_insert (by simp; omega)]
      omega
    · have hlt : n % q + 1 < q := by
        have hltq := Nat.mod_lt n (by omega : 0 < q)
        by_contra hge
        have hqeq : n % q + 1 = q := by omega
        have hdiv := Nat.div_add_mod n q
        exact hdvd ⟨n / q + 1, by rw [mul_add_one]; omega⟩
      have hdiv : (n + 1) / q = n / q := by
        rw [show n + 1 = q * (n / q) + (n % q + 1) by have := Nat.div_add_mod n q; omega]
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
      rw [hdiv]

/-- For any odd integer $q > 2$ and $n, m, r \in \mathbb{N}$ with $r < q$ and $n = q m + r$
(generalizing $m \ge 1$ to all $m \in \mathbb{N}$),
$$f_{2,q}(n) = 1 + \sum_{i = 1}^{m} f_{2,q}(i).$$ -/
theorem corollary6 {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) {n m r : ℕ}
    (hr : r < q) (hn : n = q * m + r) :
    expRepCount 2 q n = 1 + ∑ i ∈ Finset.Icc 1 m, expRepCount 2 q i := by
  have hdiv : n / q = m := by
    rw [hn, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  rw [theorem2_sum_range hq hq_odd n, hdiv]

/-- For any odd integers $q_2 > q_1 > 2$ and any $n \in \mathbb{N}$ (generalizing $n \ge 1$),
$f_{2, q_2}(n) \le f_{2, q_1}(n)$. -/
theorem corollary7 {q₁ q₂ : ℕ} (hq₁ : 2 < q₁) (hq₁_odd : Odd q₁)
    (hlt : q₁ < q₂) (hq₂_odd : Odd q₂) (n : ℕ) :
    expRepCount 2 q₂ n ≤ expRepCount 2 q₁ n := by
  have hq₂ : 2 < q₂ := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [theorem2_sum_range hq₁ hq₁_odd n, theorem2_sum_range hq₂ hq₂_odd n]
    have hdiv_le : n / q₂ ≤ n / q₁ := Nat.div_le_div_left hlt.le (by omega)
    have hsum1 : ∑ i ∈ Finset.Icc 1 (n / q₂), expRepCount 2 q₂ i ≤
        ∑ i ∈ Finset.Icc 1 (n / q₂), expRepCount 2 q₁ i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : i ≤ n / q₂ := (Finset.mem_Icc.mp hi).2
      have hin : i < n := by
        have hlt_n : n / q₂ < n := by
          rcases eq_or_ne n 0 with rfl | hn0
          · simp at hi2; omega
          · exact Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
        omega
      exact ih i hin
    have hsum2 : ∑ i ∈ Finset.Icc 1 (n / q₂), expRepCount 2 q₁ i ≤
        ∑ i ∈ Finset.Icc 1 (n / q₁), expRepCount 2 q₁ i :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hdiv_le)
    omega

/-- Because $f_{2,q}(n + 1) = f_{2,q}(n)$ holds unconditionally for infinitely many $n$ whenever
$q > 2$ is odd (`theorem2`), `conjecture4` over all coprime $1 < p < q$ is equivalent to its
restriction to coprime $2 < p < q$. -/
theorem conjecture4_iff_gt_two :
    conjecture4 ↔
      ∀ (p q : ℕ), 2 < p → p < q → Nat.Coprime p q →
        {n : ℕ | expRepCount p q (n + 1) = expRepCount p q n}.Infinite := by
  rw [conjecture4_iff]
  refine ⟨fun h p q hp hpq hcop ↦ h p q (by omega) hpq hcop, fun h p q hp hpq hcop ↦ ?_⟩
  rcases eq_or_lt_of_le (by omega : 2 ≤ p) with rfl | hp2
  · have hq_odd : Odd q := Nat.coprime_two_left.mp hcop
    rw [Set.infinite_iff_exists_gt]
    intro N
    refine ⟨q * (N + 1), ?_, by nlinarith⟩
    have hnd : ¬ q ∣ q * (N + 1) + 1 := by
      intro hdvd
      have hd1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_right q (N + 1))).mp hdvd
      have hle := Nat.le_of_dvd (by decide) hd1
      omega
    change expRepCount 2 q (q * (N + 1) + 1) = expRepCount 2 q (q * (N + 1))
    rw [theorem2 hpq hq_odd (q * (N + 1)), ite_eq_right hnd]
  · exact h p q hp2 hpq hcop

/-! ### 2. $m$-ary Partition Recurrence and Correspondence with $f_{2,q}(n)$ -/

/-- Exact recurrence for the $m$-ary partition function $b_m(n)$ for any integer $m \ge 2$:
$b_m(n + 1) = b_m(n) + [m \mid n + 1]\, b_m((n + 1)/m)$. -/
theorem mAryPartitionCount_succ {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    mAryPartitionCount m (n + 1) =
      if m ∣ n + 1 then mAryPartitionCount m n + mAryPartitionCount m ((n + 1) / m)
      else mAryPartitionCount m n := by
  classical
  let A : Set ℕ := {x | ∃ k : ℕ, x = m ^ k}
  have hP : ∀ k, mAryPartitionCount m k =
      (Finset.univ.filter fun p : Nat.Partition k ↦ ∀ a ∈ p.parts, a ∈ A).card := by
    intro k
    rw [mAryPartitionCount_def, Nat.Partition.restrictedCount_eq_card_restricted, Fintype.card_coe]
    rfl
  let S (k : ℕ) : Finset (Nat.Partition k) :=
    Finset.univ.filter fun p : Nat.Partition k ↦ ∀ a ∈ p.parts, a ∈ A
  let S₁ : Finset (Nat.Partition (n + 1)) := (S (n + 1)).filter (fun p ↦ (1 : ℕ) ∈ p.parts)
  let S₂ : Finset (Nat.Partition (n + 1)) := (S (n + 1)).filter (fun p ↦ (1 : ℕ) ∉ p.parts)
  have hsplit : (S (n + 1)).card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not
      (s := S (n + 1)) (p := fun p ↦ (1 : ℕ) ∈ p.parts)).symm
  have hS₁ : S₁.card = mAryPartitionCount m n := by
    rw [hP n]
    refine Finset.card_bij
      (fun p hp ↦ ⟨p.parts.erase 1, fun {a} ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha), by
        have h1 : (1 : ℕ) ∈ p.parts := (Finset.mem_filter.mp hp).2
        have hs := congrArg Multiset.sum (Multiset.cons_erase h1)
        rw [Multiset.sum_cons, p.parts_sum] at hs
        omega⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 a (Multiset.mem_of_mem_erase ha)
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 : (1 : ℕ) ∈ p₁.parts := (Finset.mem_filter.mp hp₁).2
      have h2 : (1 : ℕ) ∈ p₂.parts := (Finset.mem_filter.mp hp₂).2
      have heq_parts : p₁.parts.erase 1 = p₂.parts.erase 1 := congrArg Nat.Partition.parts hEq
      exact Nat.Partition.ext (by
        rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, heq_parts])
    · intro q hq
      have hqmem : ∀ a ∈ q.parts, a ∈ A := (Finset.mem_filter.mp hq).2
      refine ⟨⟨1 ::ₘ q.parts, fun {a} ha ↦ ?_,
        by rw [Multiset.sum_cons, q.parts_sum]; ring⟩, ?_, ?_⟩
      · rcases Multiset.mem_cons.mp ha with rfl | ha'
        · omega
        · exact q.parts_pos ha'
      · simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_cons,
          true_or, and_true]
        rintro a (rfl | ha')
        · exact ⟨0, by simp⟩
        · exact hqmem a ha'
      · exact Nat.Partition.ext (Multiset.erase_cons_head 1 q.parts)
  rw [hP (n + 1), hsplit, hS₁]
  split_ifs with hdvd
  · rcases hdvd with ⟨r, hr⟩
    have hr_eq : (n + 1) / m = r := by rw [hr, Nat.mul_div_right _ (by omega)]
    rw [hr_eq, hP r]
    congr 1
    have hS₂_dvd : ∀ p ∈ S₂, ∀ a ∈ p.parts, m ∣ a ∧ 1 ≤ a / m ∧ a / m ∈ A := by
      intro p hp a ha
      have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hnot1 : (1 : ℕ) ∉ p.parts := (Finset.mem_filter.mp hp).2
      obtain ⟨k, rfl⟩ := hpS a ha
      cases k with
      | zero =>
        simp only [pow_zero] at ha
        exact absurd ha hnot1
      | succ k =>
        refine ⟨⟨m ^ k, by ring⟩, ?_, ⟨k, ?_⟩⟩
        · rw [pow_succ', Nat.mul_div_right _ (by omega)]
          exact Nat.one_le_pow _ _ (by omega)
        · rw [pow_succ', Nat.mul_div_right _ (by omega)]
    refine Finset.card_bij
      (fun p hp ↦ ⟨p.parts.map (· / m), fun {b} hb ↦ ?_, ?_⟩) ?_ ?_ ?_
    · rcases Multiset.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact (hS₂_dvd p hp a ha).2.1
    · have hmul : m * (p.parts.map (· / m)).sum = p.parts.sum := by
        rw [← Multiset.sum_map_mul_left]
        conv_rhs => rw [← Multiset.map_id' p.parts]
        congr 1
        refine Multiset.map_congr rfl fun a ha ↦ ?_
        exact Nat.mul_div_cancel' (hS₂_dvd p hp a ha).1
      have hpsum : p.parts.sum = m * r := p.parts_sum.trans hr
      rw [hpsum] at hmul
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro b hb
      rcases Multiset.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact (hS₂_dvd p hp a ha).2.2
    · intro p₁ hp₁ p₂ hp₂ hEq
      have heq_map : p₁.parts.map (· / m) = p₂.parts.map (· / m) :=
        congrArg Nat.Partition.parts hEq
      have hrec : ∀ p ∈ S₂, (p.parts.map (· / m)).map (m * ·) = p.parts := by
        intro p hp
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id' p.parts]
        refine Multiset.map_congr rfl fun a ha ↦ ?_
        exact Nat.mul_div_cancel' (hS₂_dvd p hp a ha).1
      exact Nat.Partition.ext (by rw [← hrec p₁ hp₁, ← hrec p₂ hp₂, heq_map])
    · intro q hq
      have hqmem : ∀ b ∈ q.parts, b ∈ A := (Finset.mem_filter.mp hq).2
      refine ⟨⟨q.parts.map (m * ·), fun {a} ha ↦ ?_, ?_⟩, ?_, ?_⟩
      · rcases Multiset.mem_map.mp ha with ⟨b, hb, rfl⟩
        exact Nat.mul_pos (by omega) (q.parts_pos hb)
      · rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum, hr]
      · simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_map]
        refine ⟨fun a ha ↦ ?_, ?_⟩
        · rcases ha with ⟨b, hb, rfl⟩
          obtain ⟨k, rfl⟩ := hqmem b hb
          exact ⟨k + 1, by ring⟩
        · rintro ⟨b, hb, hmb⟩
          have hb1 : 1 ≤ b := q.parts_pos hb
          nlinarith
      · refine Nat.Partition.ext ?_
        simp only [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id' q.parts]
        refine Multiset.map_congr rfl fun b _ ↦ ?_
        exact Nat.mul_div_right b (by omega)
  · have hS₂0 : S₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hnot1 : (1 : ℕ) ∉ p.parts := (Finset.mem_filter.mp hp).2
      have hdvd_parts : ∀ a ∈ p.parts, m ∣ a := by
        intro a ha
        obtain ⟨k, rfl⟩ := hpS a ha
        cases k with
        | zero =>
          simp only [pow_zero] at ha
          exact absurd ha hnot1
        | succ k => exact ⟨m ^ k, by ring⟩
      have hdvd_sum : m ∣ p.parts.sum := Multiset.dvd_sum hdvd_parts
      rw [p.parts_sum] at hdvd_sum
      exact hdvd hdvd_sum
    rw [hS₂0, Finset.card_empty, add_zero]

/-- For any odd integer $q > 2$ and any $n \in \mathbb{N}$ (generalizing $n \ge 1$), the
exponential-type representation count $f_{2,q}(n)$ coincides with the $q$-ary partition count
$b_q(n)$. -/
theorem proposition1 {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (n : ℕ) :
    expRepCount 2 q n = mAryPartitionCount q n := by
  have hm : 2 ≤ q := by omega
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [expRepCount_zero (by decide : 1 ≤ 2) (by omega : 1 ≤ q), mAryPartitionCount_zero]
    | succ k =>
      rw [theorem2 hq hq_odd k, mAryPartitionCount_succ hm k, ih k (Nat.lt_succ_self k)]
      split_ifs with hdvd
      · have hdiv_lt : (k + 1) / q < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
        rw [ih ((k + 1) / q) hdiv_lt]
      · rfl

/-- Concrete benchmark evaluation: $b_3(3) = 2$, corresponding to the two $3$-ary partitions
$3 = 3^1$ and $3 = 1 + 1 + 1$. -/
theorem mAryPartitionCount_three_three : mAryPartitionCount 3 3 = 2 := by
  have hm : 2 ≤ 3 := by decide
  have h2 : mAryPartitionCount 3 2 = mAryPartitionCount 3 1 := by
    simpa using mAryPartitionCount_succ hm 1
  have h3 : mAryPartitionCount 3 3 = mAryPartitionCount 3 2 + mAryPartitionCount 3 (3 / 3) := by
    simpa using mAryPartitionCount_succ hm 2
  rw [h3, h2, show 3 / 3 = 1 by decide, mAryPartitionCount_one]

end Papers.arxiv_2503_11676

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, "Intersections of Sylow
   2-subgroups in symmetric groups", arXiv:2506.11609 (v2), https://arxiv.org/abs/2506.11609v2,
   DOI: https://doi.org/10.1515/jgth-2025-0094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Papers.arxiv_2506_11609.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Cycle-Class Size Bounds and Partition-Support Estimates

This module establishes the elementary binomial, factorial, analytic phase-transition,
partition-support, and conjugacy-class size bounds used in the analysis of random intersections of
Sylow $2$-subgroups in symmetric and alternating groups, all scoped strictly inside
`namespace Papers.arxiv_2506_11609`:

1. **Binomial and factorial estimates**:
   - `choose_half_le_exp_mul_div_pow`: $\binom{\lfloor n / 2 \rfloor}{k} \le e^k (n / (2k))^k$
     for $k \ge 1$.
   - `pow_le_choose_mul_pow` and `cast_pow_le_exp_mul_choose_mul_factorial`:
     $n^s \le \binom{n}{s} s^s \le e^s \binom{n}{s} s!$ for $s \le n$.
2. **Analytic phase-transition upper bound (`bigSum_le_pow_mul_div_pow`)**:
   Upper bound $32^{2k} (n / (2k))^{k - 1}$ on
   $2^{2k} \sum_{(m_i)} \prod_{i=0}^{k-1} n^{m_i} / m_i!$ over nonnegative solutions with
   $\sum_i 2^i m_i = k$ and $m_0 < k$ ($k \ge 2$, $2k \le n$), proved via both the sparse
   partition-counting regime ($2k^2 \le n$) and the generating-function saddle-point regime
   ($n < 2k^2$).
3. **Partition support and cycle types**:
   - `partitionSupportSize` (from `Papers.arxiv_2506_11609.Defs`): sum of non-unit parts of a
     partition, bounded by $n$ (`partitionSupportSize_le`, `partitionSupportSize_zero`,
     `partitionSupportSize_one`) and taking at most $2^s$ partitions of $n$ with given support $s$
     (`card_filter_partitionSupportSize_eq_le`).
   - `cycleTypesOfSum` (from `Papers.arxiv_2506_11609.Defs`): finite set of cycle types of fixed
     support $s$, bounded in cardinality by $2^s$ (`card_cycleTypesOfSum_le`), matching
     `g.partition` (`partitionSupportSize_partition`, `cycleType_mem_cycleTypesOfSum`).
4. **Centralizer and conjugacy-class lower bounds**:
   - `centralizerDenom_sq_le_sum_pow` and `centralizerDenom_le_mul_pow_of_sum_eq_two_mul`:
     centralizer denominator bound $z_\lambda^2 \le s^s$ for cycle types $\lambda$ of sum $s$.
   - `exp_neg_mul_pow_div_le_card_of_cycleType` and
     `exp_neg_mul_rpow_mul_pow_le_card_of_cycleType`: conjugacy-class lower bounds
     $|\mathcal{C}_\lambda| \ge e^{-s} s^{-s/2} n^s$ in $S_n$.
5. **Super-exponential tail sum (`exists_sum_pow_div_self_pow_le`)**:
   Uniform upper bound on $\sum_{k=2}^N B^{2k} / (2k)^{k-1}$ for any $B \in \mathbb{R}$.

## Main declarations

- `choose_half_le_exp_mul_div_pow`, `pow_le_choose_mul_pow`,
  `cast_pow_le_exp_mul_choose_mul_factorial`
- `partitionSupportSize_le`, `partitionSupportSize_zero`, `partitionSupportSize_one`,
  `card_filter_partitionSupportSize_eq_le`
- `mem_cycleTypesOfSum_iff`, `card_cycleTypesOfSum_le`, `partitionSupportSize_partition`,
  `cycleType_mem_cycleTypesOfSum`
- `bigSum_le_pow_mul_div_pow`
- `centralizerDenom_sq_le_sum_pow`, `centralizerDenom_le_mul_pow_of_sum_eq_two_mul`,
  `exp_neg_mul_pow_div_le_card_of_cycleType`, `exp_neg_mul_rpow_mul_pow_le_card_of_cycleType`
- `exists_sum_pow_div_self_pow_le`

## Source correspondence

Source file: `main.tex` (lines 148–243):

- `\label{key-lemma}` part (1) (lines 149–151): `choose_half_le_exp_mul_div_pow`.
- `\label{key-lemma}` part (2), `\label{eq:m_h}` (lines 173–216):
  `bigSum_le_pow_mul_div_pow`.
- Support of a partition and count of support-$s$ partitions (lines 219–220):
  `partitionSupportSize_le`, `partitionSupportSize_zero`, `partitionSupportSize_one`,
  `card_filter_partitionSupportSize_eq_le`, `mem_cycleTypesOfSum_iff`, `card_cycleTypesOfSum_le`,
  `partitionSupportSize_partition`, `cycleType_mem_cycleTypesOfSum`.
- Conjugacy-class lower bound (lines 233–234): `pow_le_choose_mul_pow`,
  `cast_pow_le_exp_mul_choose_mul_factorial`, `centralizerDenom_sq_le_sum_pow`,
  `centralizerDenom_le_mul_pow_of_sum_eq_two_mul`, `exp_neg_mul_pow_div_le_card_of_cycleType`,
  `exp_neg_mul_rpow_mul_pow_le_card_of_cycleType`.
- Convergent super-exponential sum (lines 239–240): `exists_sum_pow_div_self_pow_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_11609

open scoped Finset

/-! ### 1. Binomial and Factorial Estimates -/

private lemma pow_div_factorial_le_exp (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  calc
    (k : ℝ) ^ k / (k.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
            (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    _ ≤ Real.exp (k : ℝ) := Real.sum_le_exp_of_nonneg hk0 (k + 1)

private lemma cast_pow_le_exp_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
  have h := pow_div_factorial_le_exp k
  rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h

/-- Upper bound $\binom{\lfloor n / 2 \rfloor}{k} \le e^k (n / (2k))^k$ for all $n \in \mathbb{N}$
and $k \ge 1$. -/
theorem choose_half_le_exp_mul_div_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((n / 2).choose k : ℝ) ≤ Real.exp k * ((n : ℝ) / (2 * k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose : ((n / 2).choose k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n / 2) k).symm.le.trans
      (Nat.descFactorial_le_pow (n / 2) k)
  have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := n) (n := 2))
  have hpow : ((n / 2 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤
      ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hhalf k) hfac_pos.le
  have hsplit : ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) =
      ((k : ℝ) ^ k / (k.factorial : ℝ)) * ((n : ℝ) / (2 * k : ℝ)) ^ k := by
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    rw [div_pow, div_pow, mul_pow]
    field_simp [hk_ne]
  have hnonneg : 0 ≤ ((n : ℝ) / (2 * k : ℝ)) ^ k := by positivity
  calc
    ((n / 2).choose k : ℝ)
        ≤ ((n / 2 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := hchoose
    _ ≤ ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := hpow
    _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * ((n : ℝ) / (2 * k : ℝ)) ^ k := hsplit
    _ ≤ Real.exp k * ((n : ℝ) / (2 * k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp k) hnonneg

/-- Natural-number binomial lower bound $n^s \le \binom{n}{s} s^s$ for $s \le n$. -/
theorem pow_le_choose_mul_pow {n s : ℕ} (hsn : s ≤ n) :
    n ^ s ≤ n.choose s * s ^ s := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos s)
  calc
    s.factorial * n ^ s
        = (∏ j ∈ Finset.range s, (s - j)) * ∏ _j ∈ Finset.range s, n := by
          rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self,
            Finset.prod_const, Finset.card_range]
    _ = ∏ j ∈ Finset.range s, ((s - j) * n) := by
          rw [Finset.prod_mul_distrib]
    _ ≤ ∏ j ∈ Finset.range s, ((n - j) * s) := by
          refine Finset.prod_le_prod fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hsz : (s : ℤ) ≤ (n : ℤ) := by exact_mod_cast hsn
          zify [hj.le, hj.le.trans hsn]
          nlinarith
    _ = (∏ j ∈ Finset.range s, (n - j)) * ∏ _j ∈ Finset.range s, s := by
          rw [Finset.prod_mul_distrib]
    _ = s.factorial * (n.choose s * s ^ s) := by
          rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
            Finset.prod_const, Finset.card_range, mul_assoc]

/-- Real binomial-factorial lower bound $n^s \le e^s \binom{n}{s} s!$ for $s \le n$. -/
theorem cast_pow_le_exp_mul_choose_mul_factorial {n s : ℕ} (hsn : s ≤ n) :
    (n : ℝ) ^ s ≤ Real.exp s * (n.choose s * s.factorial : ℝ) := by
  have h1 : (n : ℝ) ^ s ≤ (n.choose s : ℝ) * (s : ℝ) ^ s := by
    exact_mod_cast pow_le_choose_mul_pow hsn
  have h2 : (n.choose s : ℝ) * (s : ℝ) ^ s ≤
      (n.choose s : ℝ) * (Real.exp s * (s.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left (cast_pow_le_exp_mul_factorial s) (Nat.cast_nonneg _)
  calc
    (n : ℝ) ^ s ≤ (n.choose s : ℝ) * (s : ℝ) ^ s := h1
    _ ≤ (n.choose s : ℝ) * (Real.exp s * (s.factorial : ℝ)) := h2
    _ = Real.exp s * (n.choose s * s.factorial : ℝ) := by ring

/-! ### 2. Partition Support and Cycle-Type Counts -/

private lemma card_partition_le_two_pow_pred (t : ℕ) :
    Fintype.card (Nat.Partition t) ≤ 2 ^ (t - 1) :=
  (Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj).trans_eq
    (composition_card t)

private lemma card_partition_le_two_pow (t : ℕ) :
    Fintype.card (Nat.Partition t) ≤ 2 ^ t :=
  (card_partition_le_two_pow_pred t).trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le t 1))

/-- The support size of a partition of `n` is at most `n`. -/
theorem partitionSupportSize_le {n : ℕ} (p : Nat.Partition n) : partitionSupportSize p ≤ n :=
  calc
    partitionSupportSize p = (p.parts.filter (· ≠ 1)).sum := partitionSupportSize_def p
    _ ≤ (p.parts.filter (· ≠ 1)).sum + (p.parts.filter (fun a ↦ ¬ a ≠ 1)).sum :=
        Nat.le_add_right _ _
    _ = p.parts.sum := by rw [← Multiset.sum_add, Multiset.filter_add_not]
    _ = n := p.parts_sum

/-- Every partition of `0` has support size `0`. -/
@[simp, grind =]
theorem partitionSupportSize_zero (p : Nat.Partition 0) : partitionSupportSize p = 0 := by
  have h := partitionSupportSize_le p
  omega

/-- Every partition of `1` has support size `0`. -/
@[simp, grind =]
theorem partitionSupportSize_one (p : Nat.Partition 1) : partitionSupportSize p = 0 := by
  rw [partitionSupportSize_def, Nat.Partition.partition_one_parts]
  decide

/-- The number of partitions of `n` with support size `s` is at most `2 ^ s`. -/
theorem card_filter_partitionSupportSize_eq_le (n s : ℕ) :
    #(Finset.univ.filter (fun p : Nat.Partition n ↦ partitionSupportSize p = s)) ≤ 2 ^ s := by
  let toPart : Nat.Partition n → Nat.Partition s := fun p ↦
    if hp : partitionSupportSize p = s then
      ⟨p.parts.filter (· ≠ 1), fun hi ↦ p.parts_pos (Multiset.mem_of_mem_filter hi),
        by simpa [partitionSupportSize_def] using hp⟩
    else Nat.Partition.indiscrete s
  have hinj : Set.InjOn toPart
      ((Finset.univ.filter (fun p : Nat.Partition n ↦ partitionSupportSize p = s) :
        Finset (Nat.Partition n)) : Set (Nat.Partition n)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : partitionSupportSize p₁ = s := (Finset.mem_filter.mp hp₁).2
    have h2 : partitionSupportSize p₂ = s := (Finset.mem_filter.mp hp₂).2
    have hparts_ne : p₁.parts.filter (· ≠ 1) = p₂.parts.filter (· ≠ 1) := by
      have hsub := congrArg Nat.Partition.parts heq
      dsimp only [toPart] at hsub
      split_ifs at hsub
      exact hsub
    have hcount_one (p : Nat.Partition n) : partitionSupportSize p + p.parts.count 1 = n := by
      have hsplit := congrArg Multiset.sum (Multiset.filter_add_not (· ≠ 1) p.parts)
      rw [Multiset.sum_add, p.parts_sum] at hsplit
      have hones : p.parts.filter (fun a ↦ ¬ a ≠ 1) = Multiset.replicate (p.parts.count 1) 1 := by
        ext a
        by_cases ha : a = 1
        · subst ha; simp
        · simp [Multiset.count_replicate, Ne.symm ha, ha]
      rw [hones, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsplit
      simpa [partitionSupportSize_def] using hsplit
    have hc1 : p₁.parts.count 1 = p₂.parts.count 1 := by
      have ho1 := hcount_one p₁
      have ho2 := hcount_one p₂
      omega
    ext k
    by_cases hk : k = 1
    · subst hk; exact hc1
    · have hc := congrArg (fun m : Multiset ℕ ↦ m.count k) hparts_ne
      simpa [Multiset.count_filter, hk] using hc
  calc
    #(Finset.univ.filter (fun p : Nat.Partition n ↦ partitionSupportSize p = s))
        ≤ #(Finset.univ : Finset (Nat.Partition s)) :=
          Finset.card_le_card_of_injOn toPart (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = Fintype.card (Nat.Partition s) := Finset.card_univ
    _ ≤ 2 ^ s := card_partition_le_two_pow s

/-- Membership characterization for `cycleTypesOfSum`. -/
@[simp, grind =]
theorem mem_cycleTypesOfSum_iff {s : ℕ} {m : Multiset ℕ} :
    m ∈ cycleTypesOfSum s ↔ (∀ a ∈ m, 2 ≤ a) ∧ m.sum = s := by
  simp only [cycleTypesOfSum_def, Finset.mem_image, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp, p.parts_sum⟩
  · rintro ⟨hm2, hsum⟩
    exact ⟨⟨m, fun ha ↦ lt_of_lt_of_le (by norm_num) (hm2 _ ha), hsum⟩, hm2, rfl⟩

/-- There are at most `2 ^ s` cycle types of support sum `s`. -/
theorem card_cycleTypesOfSum_le (s : ℕ) : #(cycleTypesOfSum s) ≤ 2 ^ s := by
  rw [cycleTypesOfSum_def]
  calc
    #((Nat.Partition.restricted s (2 ≤ ·)).image Nat.Partition.parts)
        ≤ #(Nat.Partition.restricted s (2 ≤ ·)) := Finset.card_image_le
    _ ≤ #(Finset.univ : Finset (Nat.Partition s)) := Finset.card_filter_le _ _
    _ = Fintype.card (Nat.Partition s) := Finset.card_univ
    _ ≤ 2 ^ s := card_partition_le_two_pow s

/-- The partition support size of `g.partition` equals the permutation support cardinality
`#g.support`. -/
@[simp, grind =]
theorem partitionSupportSize_partition {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) :
    partitionSupportSize g.partition = #g.support := by
  rw [partitionSupportSize_def, Equiv.Perm.parts_partition, Multiset.filter_add]
  have hcyc : g.cycleType.filter (· ≠ 1) = g.cycleType :=
    Multiset.filter_eq_self.mpr fun a ha ↦
      Nat.ne_of_gt (Equiv.Perm.one_lt_of_mem_cycleType ha)
  have hrep : (Multiset.replicate (Fintype.card α - #g.support) 1).filter (· ≠ 1) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    rw [Multiset.eq_of_mem_replicate ha]
    decide
  rw [hcyc, hrep, add_zero, Equiv.Perm.sum_cycleType]

/-- The cycle type of `g` belongs to `cycleTypesOfSum #g.support`. -/
theorem cycleType_mem_cycleTypesOfSum {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) : g.cycleType ∈ cycleTypesOfSum #g.support :=
  mem_cycleTypesOfSum_iff.mpr
    ⟨fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha, g.sum_cycleType⟩

/-! ### 3. Analytic Phase-Transition Upper Bound -/

private lemma exp_nat_le_three_pow (m : ℕ) : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
  have hexp1 : Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc
    Real.exp (m : ℝ) = Real.exp ((m : ℝ) * 1) := by ring_nf
    _ = (Real.exp 1) ^ m := Real.exp_nat_mul 1 m
    _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 m

private def validBigSumSet (k : ℕ) : Finset (Fin k → Fin (k + 1)) :=
  Finset.univ.filter (fun m ↦
    (∑ i : Fin k, 2 ^ i.1 * (m i).1 = k) ∧ ∀ i : Fin k, i.1 = 0 → (m i).1 < k)

private lemma fin_sum_pow_two_split {k : ℕ} (hk : 0 < k) (m : Fin k → Fin (k + 1)) :
    ∑ i : Fin k, 2 ^ i.1 * (m i).1 =
      (m ⟨0, hk⟩).1 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.1), 2 ^ i.1 * (m i).1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
  congr 1
  · simp
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    exact ⟨fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ h (Fin.ext h0), fun h h0 ↦ by simp [h0] at h⟩

private lemma sum_lt_of_mem_validBigSumSet {k : ℕ} (hk : 2 ≤ k)
    {m : Fin k → Fin (k + 1)} (hm : m ∈ validBigSumSet k) :
    ∑ i : Fin k, (m i).1 < k := by
  obtain ⟨hsum, h0⟩ := (Finset.mem_filter.mp hm).2
  have hsplit : ∑ i : Fin k, 2 ^ i.1 * (m i).1 =
      (∑ i : Fin k, (2 ^ i.1 - 1) * (m i).1) + ∑ i : Fin k, (m i).1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
    zify [hpow]
    ring
  rw [hsum] at hsplit
  by_contra! hge
  have hdiff0 : ∑ i : Fin k, (2 ^ i.1 - 1) * (m i).1 = 0 := by omega
  have hterm0 : ∀ i : Fin k, (2 ^ i.1 - 1) * (m i).1 = 0 := fun i ↦
    Finset.sum_eq_zero_iff.mp hdiff0 i (Finset.mem_univ i)
  let z : Fin k := ⟨0, by omega⟩
  have hi_zero : ∀ i : Fin k, i ≠ z → (m i).1 = 0 := by
    intro i hi
    have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
    have hpow2 : 2 ≤ 2 ^ i.1 := Nat.pow_le_pow_right zero_lt_two hi_pos
    rcases Nat.mul_eq_zero.mp (hterm0 i) with h1 | h2
    · omega
    · exact h2
  have hk0 : ∑ i : Fin k, 2 ^ i.1 * (m i).1 = (m z).1 := by
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro i _ hi
      simp [hi_zero i hi]
    · intro hnot
      exact absurd (Finset.mem_univ z) hnot
  rw [hk0] at hsum
  exact (h0 z rfl).ne hsum

private lemma bigSum_fiber_sum_eq {k : ℕ}
    {m : Fin k → Fin (k + 1)} (hm : m ∈ validBigSumSet k) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.1),
        (Multiset.replicate (m i).1 (2 ^ i.1 - 1)).sum) =
      k - ∑ i : Fin k, (m i).1 := by
  obtain ⟨hsum, _⟩ := (Finset.mem_filter.mp hm).2
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.1),
      (Multiset.replicate (m i).1 (2 ^ i.1 - 1)).sum) =
      ∑ i : Fin k, (2 ^ i.1 - 1) * (m i).1 := by
    have hpos : ∀ i : Fin k, (Multiset.replicate (m i).1 (2 ^ i.1 - 1)).sum =
        (2 ^ i.1 - 1) * (m i).1 := fun i ↦ by
      rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
    simp_rw [hpos]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · have hi0 : i.1 = 0 := by omega
      simp [hi0]
  have h2 : (∑ i : Fin k, (2 ^ i.1 - 1) * (m i).1) + ∑ i : Fin k, (m i).1 =
      ∑ i : Fin k, 2 ^ i.1 * (m i).1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
    zify [hpow]
    ring
  rw [hsum] at h2
  omega

private lemma card_validBigSumSet_filter_eq_le (k t : ℕ) (hk : 2 ≤ k) :
    #((validBigSumSet k).filter (fun m ↦ k - ∑ i : Fin k, (m i).1 = t)) ≤ 2 ^ t := by
  let idxSet : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 0 < i.1)
  let toParts (m : Fin k → Fin (k + 1)) : Multiset ℕ :=
    ∑ i ∈ idxSet, Multiset.replicate (m i).1 (2 ^ i.1 - 1)
  have hparts_pos : ∀ m {a}, a ∈ toParts m → 0 < a := by
    intro m
    refine Finset.sum_induction (fun i ↦ Multiset.replicate (m i).1 (2 ^ i.1 - 1))
      (fun M ↦ ∀ {a}, a ∈ M → 0 < a)
      (fun _ _ h1 h2 {a} ha ↦ (Multiset.mem_add.mp ha).elim (fun h ↦ h1 h) (fun h ↦ h2 h))
      (fun {a} ha ↦ by simp at ha) fun i hi {a} ha ↦ ?_
    rw [Multiset.eq_of_mem_replicate ha]
    have hi1 : 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hpow : 2 ≤ 2 ^ i.1 := Nat.pow_le_pow_right zero_lt_two hi1
    omega
  have hparts_sum (m : Fin k → Fin (k + 1)) (hm : m ∈ validBigSumSet k) :
      (toParts m).sum = k - ∑ i : Fin k, (m i).1 := by
    let sumHom : Multiset ℕ →+ ℕ := ⟨⟨Multiset.sum, Multiset.sum_zero⟩, Multiset.sum_add⟩
    have hsum_mult : (toParts m).sum =
        ∑ i ∈ idxSet, (Multiset.replicate (m i).1 (2 ^ i.1 - 1)).sum :=
      map_sum sumHom (fun i ↦ Multiset.replicate (m i).1 (2 ^ i.1 - 1)) idxSet
    rw [hsum_mult]
    exact bigSum_fiber_sum_eq hm
  let toPart (m : Fin k → Fin (k + 1)) : Nat.Partition t :=
    if hm : m ∈ validBigSumSet k ∧ k - ∑ i : Fin k, (m i).1 = t then
      ⟨toParts m, hparts_pos m, by rw [hparts_sum m hm.1, hm.2]⟩
    else Nat.Partition.indiscrete t
  have hcount (m : Fin k → Fin (k + 1)) (j : Fin k) (hj : j ∈ idxSet) :
      (toParts m).count (2 ^ j.1 - 1) = (m j).1 := by
    have hsum_cnt : (toParts m).count (2 ^ j.1 - 1) =
        ∑ i ∈ idxSet, (Multiset.replicate (m i).1 (2 ^ i.1 - 1)).count (2 ^ j.1 - 1) :=
      map_sum (Multiset.countAddMonoidHom (2 ^ j.1 - 1))
        (fun i ↦ Multiset.replicate (m i).1 (2 ^ i.1 - 1)) idxSet
    rw [hsum_cnt, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Multiset.count_replicate]
      split_ifs with heq
      · exfalso
        have hi1 : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
        have hj1 : 1 ≤ 2 ^ j.1 := Nat.one_le_two_pow
        have hpow_eq : 2 ^ i.1 = 2 ^ j.1 := by omega
        have hval_eq : i.1 = j.1 := Nat.pow_right_injective (by norm_num : 1 < 2) hpow_eq
        exact hij (Fin.ext hval_eq)
      · rfl
    · intro hnot
      exact absurd hj hnot
  have hinj : Set.InjOn toPart
      (((validBigSumSet k).filter (fun m ↦ k - ∑ i : Fin k, (m i).1 = t) :
        Finset (Fin k → Fin (k + 1))) : Set (Fin k → Fin (k + 1))) := by
    intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨hm₁_mem, ht₁⟩ := Finset.mem_filter.mp hm₁
    obtain ⟨hm₂_mem, ht₂⟩ := Finset.mem_filter.mp hm₂
    have hparts_eq : toParts m₁ = toParts m₂ := by
      have hsub := congrArg Nat.Partition.parts heq
      dsimp only [toPart] at hsub
      split_ifs at hsub <;> first | exact hsub | (exfalso; tauto)
    have hm_pos : ∀ j : Fin k, 0 < j.1 → (m₁ j).1 = (m₂ j).1 := by
      intro j hj
      have hj_mem : j ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hc1 := hcount m₁ j hj_mem
      have hc2 := hcount m₂ j hj_mem
      rw [hparts_eq] at hc1
      omega
    have hsum1 := (Finset.mem_filter.mp hm₁_mem).2.1
    have hsum2 := (Finset.mem_filter.mp hm₂_mem).2.1
    have htail : ∑ i ∈ idxSet, 2 ^ i.1 * (m₁ i).1 = ∑ i ∈ idxSet, 2 ^ i.1 * (m₂ i).1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hm_pos i (Finset.mem_filter.mp hi).2]
    have hm0 : (m₁ ⟨0, by omega⟩).1 = (m₂ ⟨0, by omega⟩).1 := by
      rw [fin_sum_pow_two_split (by omega : 0 < k) m₁] at hsum1
      rw [fin_sum_pow_two_split (by omega : 0 < k) m₂] at hsum2
      dsimp only [idxSet] at htail
      omega
    funext i
    apply Fin.ext
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      exact hm0
    · exact hm_pos i hipos
  calc
    #((validBigSumSet k).filter (fun m ↦ k - ∑ i : Fin k, (m i).1 = t))
        ≤ #(Finset.univ : Finset (Nat.Partition t)) :=
          Finset.card_le_card_of_injOn toPart (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = Fintype.card (Nat.Partition t) := Finset.card_univ
    _ ≤ 2 ^ t := card_partition_le_two_pow t

private lemma sub_two_mul_le_zero_val {k t : ℕ} (hk : 2 ≤ k) {m : Fin k → Fin (k + 1)}
    (hm : m ∈ validBigSumSet k) (ht : k - ∑ i : Fin k, (m i).1 = t) :
    k - 2 * t ≤ (m ⟨0, by omega⟩).1 := by
  obtain ⟨hsum, _⟩ := (Finset.mem_filter.mp hm).2
  have hfib := bigSum_fiber_sum_eq hm
  rw [ht] at hfib
  rw [fin_sum_pow_two_split (by omega : 0 < k) m] at hsum
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.1), 2 ^ i.1 * (m i).1 ≤ 2 * t := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.1), 2 ^ i.1 * (m i).1
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.1),
              2 * ((2 ^ i.1 - 1) * (m i).1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi1 : 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
            have hpow2 : 2 ≤ 2 ^ i.1 := Nat.pow_le_pow_right zero_lt_two hi1
            have h2le : 2 ^ i.1 ≤ 2 * (2 ^ i.1 - 1) := by omega
            calc
              2 ^ i.1 * (m i).1 ≤ (2 * (2 ^ i.1 - 1)) * (m i).1 :=
                Nat.mul_le_mul_right _ h2le
              _ = 2 * ((2 ^ i.1 - 1) * (m i).1) := by ring
      _ = 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.1),
            (2 ^ i.1 - 1) * (m i).1 := by rw [Finset.mul_sum]
      _ = 2 * t := by
            congr 1
            rw [← hfib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  omega

private lemma term_le_of_mem_validBigSumSet {n k t : ℕ} (hk : 2 ≤ k)
    {m : Fin k → Fin (k + 1)} (hm : m ∈ validBigSumSet k)
    (ht : k - ∑ i : Fin k, (m i).1 = t) :
    ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) ≤
      (n : ℝ) ^ (k - t) / ((k - 2 * t).factorial : ℝ) := by
  have hMle : ∑ i : Fin k, (m i).1 ≤ k := (sum_lt_of_mem_validBigSumSet hk hm).le
  have hMeq : ∑ i : Fin k, (m i).1 = k - t := by omega
  have hnum : (∏ i : Fin k, (n : ℝ) ^ (m i).1) = (n : ℝ) ^ (k - t) := by
    rw [Finset.prod_pow_eq_pow_sum, hMeq]
  have hden_le : ((k - 2 * t).factorial : ℝ) ≤ ∏ i : Fin k, ((m i).1.factorial : ℝ) := by
    have h0 : (k - 2 * t).factorial ≤ (m ⟨0, by omega⟩).1.factorial :=
      Nat.factorial_le (sub_two_mul_le_zero_val hk hm ht)
    have hprod : (m ⟨0, by omega⟩).1.factorial ≤ ∏ i : Fin k, (m i).1.factorial :=
      Finset.single_le_prod (fun i _ ↦ Nat.succ_le_of_lt (Nat.factorial_pos (m i).1))
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    exact_mod_cast h0.trans hprod
  have hden_pos : (0 : ℝ) < ((k - 2 * t).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Finset.prod_div_distrib, hnum]
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

private lemma regime1_term_antitone {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ^ 2 ≤ n) :
    ∀ t : ℕ, 1 ≤ t → t + 1 ≤ k →
      (2 : ℝ) ^ (t + 1) * (n : ℝ) ^ (k - (t + 1)) / ((k - 2 * (t + 1)).factorial : ℝ) ≤
        (2 : ℝ) ^ t * (n : ℝ) ^ (k - t) / ((k - 2 * t).factorial : ℝ) := by
  intro t ht1 htk
  have hnat : 2 * (k - 2 * t).factorial ≤ n * (k - 2 * (t + 1)).factorial := by
    rcases le_or_gt (k - 2 * t) 1 with hm1 | hm2
    · have hf1 : (k - 2 * t).factorial = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h0 | h1
        · simp [h0]
        · simp [h1]
      have hf2 : (k - 2 * (t + 1)).factorial = 1 := by
        have hzero : k - 2 * (t + 1) = 0 := by omega
        simp [hzero]
      rw [hf1, hf2]
      have hn8 : 8 ≤ n := by
        calc
          8 = 2 * 2 ^ 2 := by norm_num
          _ ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2)
          _ ≤ n := hn
      omega
    · have hfac : (k - 2 * t).factorial =
          (k - 2 * t) * (k - 2 * t - 1) * (k - 2 * (t + 1)).factorial := by
        calc
          (k - 2 * t).factorial
              = (k - 2 * t) * (k - 2 * t - 1).factorial :=
                (Nat.mul_factorial_pred (by omega)).symm
          _ = (k - 2 * t) * ((k - 2 * t - 1) * (k - 2 * t - 2).factorial) := by
                congr 1
                exact (Nat.mul_factorial_pred (by omega)).symm
          _ = (k - 2 * t) * (k - 2 * t - 1) * (k - 2 * (t + 1)).factorial := by
                rw [mul_assoc, show k - 2 * t - 2 = k - 2 * (t + 1) by omega]
      rw [hfac, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have hle1 : k - 2 * t ≤ k := Nat.sub_le k (2 * t)
      have hle2 : k - 2 * t - 1 ≤ k := (Nat.sub_le _ 1).trans hle1
      calc
        2 * ((k - 2 * t) * (k - 2 * t - 1)) ≤ 2 * (k * k) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hle1 hle2)
        _ = 2 * k ^ 2 := by ring
        _ ≤ n := hn
  have hreal : (2 : ℝ) * ((k - 2 * t).factorial : ℝ) ≤
      (n : ℝ) * ((k - 2 * (t + 1)).factorial : ℝ) := by
    exact_mod_cast hnat
  have hkt : k - t = (k - (t + 1)) + 1 := by omega
  have hden1 : (0 : ℝ) < ((k - 2 * (t + 1)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden2 : (0 : ℝ) < ((k - 2 * t).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ hden1 hden2, hkt, pow_succ, pow_succ]
  calc
    (2 : ℝ) ^ t * 2 * (n : ℝ) ^ (k - (t + 1)) * ((k - 2 * t).factorial : ℝ)
        = (2 : ℝ) ^ t * (n : ℝ) ^ (k - (t + 1)) * (2 * ((k - 2 * t).factorial : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ t * (n : ℝ) ^ (k - (t + 1)) *
          ((n : ℝ) * ((k - 2 * (t + 1)).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (2 : ℝ) ^ t * ((n : ℝ) ^ (k - (t + 1)) * (n : ℝ)) *
          ((k - 2 * (t + 1)).factorial : ℝ) := by ring

private lemma bigSum_regime_one {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ^ 2 ≤ n) :
    (2 : ℝ) ^ (2 * k) *
      ∑ m ∈ validBigSumSet k,
        ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) ≤
      (32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by
  let a : ℕ → ℝ := fun t ↦ (2 : ℝ) ^ t * (n : ℝ) ^ (k - t) / ((k - 2 * t).factorial : ℝ)
  have ha_step : ∀ d : ℕ, 1 + d ≤ k → a (1 + d) ≤ a 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hdk
      have hstep : a (1 + (d + 1)) ≤ a (1 + d) := by
        simpa [Nat.add_assoc] using regime1_term_antitone hk hn (1 + d) (by omega) (by omega)
      exact hstep.trans (ih (by omega))
  have ha_le : ∀ t ∈ Finset.Icc 1 k, a t ≤ a 1 := by
    intro t ht
    obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
    exact ha_step d htk
  have hmaps : Set.MapsTo (fun m : Fin k → Fin (k + 1) ↦ k - ∑ i : Fin k, (m i).1)
      (validBigSumSet k) (Finset.Icc 1 k) := by
    intro m hm
    have hlt := sum_lt_of_mem_validBigSumSet hk hm
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt), Nat.sub_le k _⟩
  have hsum_Icc : ∑ m ∈ validBigSumSet k,
      ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) ≤
      (k : ℝ) * a 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc
      ∑ t ∈ Finset.Icc 1 k,
          ∑ m ∈ (validBigSumSet k).filter (fun m ↦ k - ∑ i : Fin k, (m i).1 = t),
            ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ)
          ≤ ∑ t ∈ Finset.Icc 1 k, a t := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            calc
              ∑ m ∈ (validBigSumSet k).filter (fun m ↦ k - ∑ i : Fin k, (m i).1 = t),
                  ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ)
                  ≤ ∑ _m ∈ (validBigSumSet k).filter (fun m ↦ k - ∑ i : Fin k, (m i).1 = t),
                      (n : ℝ) ^ (k - t) / ((k - 2 * t).factorial : ℝ) := by
                    refine Finset.sum_le_sum fun m hm ↦ ?_
                    obtain ⟨hm_mem, hmt⟩ := Finset.mem_filter.mp hm
                    exact term_le_of_mem_validBigSumSet hk hm_mem hmt
              _ = (#((validBigSumSet k).filter (fun m ↦ k - ∑ i : Fin k, (m i).1 = t)) : ℝ) *
                    ((n : ℝ) ^ (k - t) / ((k - 2 * t).factorial : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 : ℝ) ^ t * ((n : ℝ) ^ (k - t) / ((k - 2 * t).factorial : ℝ)) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact_mod_cast card_validBigSumSet_filter_eq_le k t hk
              _ = a t := by dsimp [a]; ring
      _ ≤ ∑ _t ∈ Finset.Icc 1 k, a 1 := Finset.sum_le_sum ha_le
      _ = (k : ℝ) * a 1 := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hfac_k : (k.factorial : ℝ) ≤ (k : ℝ) ^ 2 * ((k - 2).factorial : ℝ) := by
    have hnat : k.factorial ≤ k ^ 2 * (k - 2).factorial := by
      have h1 : k.factorial = k * (k - 1) * (k - 2).factorial := by
        rw [← Nat.mul_factorial_pred (by omega), mul_assoc, ← Nat.mul_factorial_pred (by omega),
          show k - 1 - 1 = k - 2 by omega]
      rw [h1]
      exact Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left k (Nat.sub_le k 1)).trans_eq (sq k).symm)
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcoeff : (2 : ℝ) ^ (2 * k) * ((2 * (k : ℝ)) ^ k / ((k - 2).factorial : ℝ)) ≤
      (32 : ℝ) ^ (2 * k) := by
    have hexp_k : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (3 : ℝ) ^ k :=
      (pow_div_factorial_le_exp k).trans (exp_nat_le_three_pow k)
    have hinv_fac : 1 / ((k - 2).factorial : ℝ) ≤ (k : ℝ) ^ 2 / (k.factorial : ℝ) := by
      rw [div_le_div_iff₀ hk2_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), one_mul]
      exact hfac_k
    have hk_le_two_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have hk_sq : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
      calc
        (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hk_pos.le hk_le_two_pow 2
        _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    calc
      (2 : ℝ) ^ (2 * k) * ((2 * (k : ℝ)) ^ k / ((k - 2).factorial : ℝ))
          = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k *
              ((k : ℝ) ^ k * (1 / ((k - 2).factorial : ℝ))) := by
            rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k *
              ((k : ℝ) ^ k * ((k : ℝ) ^ 2 / (k.factorial : ℝ))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_fac (by positivity)) (by positivity)
      _ = (4 : ℝ) ^ k * (2 : ℝ) ^ k * (k : ℝ) ^ 2 * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
            have h4 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
              rw [pow_mul]; norm_num
            rw [h4]; ring
      _ ≤ (4 : ℝ) ^ k * (2 : ℝ) ^ k * (4 : ℝ) ^ k * (3 : ℝ) ^ k := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hk_sq (by positivity)) hexp_k
              (by positivity) (by positivity)
      _ = (96 : ℝ) ^ k := by
            rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
      _ ≤ (1024 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = (32 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
  have hmain : (2 : ℝ) ^ (2 * k) * ((k : ℝ) * a 1) =
      ((2 : ℝ) ^ (2 * k) * ((2 * (k : ℝ)) ^ k / ((k - 2).factorial : ℝ))) *
        ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by
    have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
    have hpowk : (2 * (k : ℝ)) ^ k = (2 * (k : ℝ)) * (2 * (k : ℝ)) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
      conv_lhs =>
        rhs
        rw [hk1]
      rw [pow_succ']
    dsimp [a]
    rw [pow_one, div_pow, hpowk]
    field_simp [hk_ne]
  calc
    (2 : ℝ) ^ (2 * k) * ∑ m ∈ validBigSumSet k,
        ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ)
        ≤ (2 : ℝ) ^ (2 * k) * ((k : ℝ) * a 1) :=
          mul_le_mul_of_nonneg_left hsum_Icc (by positivity)
    _ = ((2 : ℝ) ^ (2 * k) * ((2 * (k : ℝ)) ^ k / ((k - 2).factorial : ℝ))) *
          ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := hmain
    _ ≤ (32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)

private lemma bigSum_regime_two {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hn : n < 2 * k ^ 2) :
    (2 : ℝ) ^ (2 * k) *
      ∑ m ∈ validBigSumSet k,
        ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) ≤
      (32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (k : ℝ) / (n : ℝ)
  have hx_pos : 0 < x := div_pos hk_pos hn_pos
  have hx_le : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have hkn_r : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hfactor : ∀ m ∈ validBigSumSet k,
      ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) =
        (x ^ k)⁻¹ * ∏ i : Fin k, ((n : ℝ) * x ^ (2 ^ i.1)) ^ (m i).1 /
          ((m i).1.factorial : ℝ) := by
    intro m hm
    have hsum := (Finset.mem_filter.mp hm).2.1
    have hprod_x : ∏ i : Fin k, (x ^ (2 ^ i.1)) ^ (m i).1 = x ^ k := by
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum, hsum]
    have hxpow_ne : x ^ k ≠ 0 := pow_ne_zero k hx_pos.ne'
    calc
      ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ)
          = (x ^ k)⁻¹ * ((∏ i : Fin k, (x ^ (2 ^ i.1)) ^ (m i).1) *
              ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ)) := by
            rw [hprod_x, inv_mul_cancel_left₀ hxpow_ne]
      _ = (x ^ k)⁻¹ * ∏ i : Fin k, ((n : ℝ) * x ^ (2 ^ i.1)) ^ (m i).1 /
              ((m i).1.factorial : ℝ) := by
            congr 1
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [mul_pow]
            ring
  have hsum_univ :
      ∑ m ∈ validBigSumSet k,
        ∏ i : Fin k, ((n : ℝ) * x ^ (2 ^ i.1)) ^ (m i).1 / ((m i).1.factorial : ℝ) ≤
      ∑ m : Fin k → Fin (k + 1),
        ∏ i : Fin k, ((n : ℝ) * x ^ (2 ^ i.1)) ^ (m i).1 / ((m i).1.factorial : ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg fun m ↦ Finset.prod_nonneg fun i _ ↦ by positivity
  have hprod_sum :
      ∑ m : Fin k → Fin (k + 1),
        ∏ i : Fin k, ((n : ℝ) * x ^ (2 ^ i.1)) ^ (m i).1 / ((m i).1.factorial : ℝ) =
      ∏ i : Fin k, ∑ j ∈ Finset.range (k + 1),
        ((n : ℝ) * x ^ (2 ^ i.1)) ^ j / (j.factorial : ℝ) := by
    rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin (k + 1)) ↦
      ((n : ℝ) * x ^ (2 ^ i.1)) ^ j.1 / (j.1.factorial : ℝ))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ ((n : ℝ) * x ^ (2 ^ i.1)) ^ j / (j.factorial : ℝ)) (k + 1)
  have hexp_prod :
      ∏ i : Fin k, ∑ j ∈ Finset.range (k + 1),
        ((n : ℝ) * x ^ (2 ^ i.1)) ^ j / (j.factorial : ℝ) ≤
      Real.exp (∑ i : Fin k, (n : ℝ) * x ^ (2 ^ i.1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) fun i _ ↦ ?_
    exact Real.sum_le_exp_of_nonneg (by positivity) (k + 1)
  have hexp_arg : ∑ i : Fin k, (n : ℝ) * x ^ (2 ^ i.1) ≤ 2 * (k : ℝ) := by
    have hnx : (n : ℝ) * x = (k : ℝ) := by
      dsimp [x]
      exact mul_div_cancel₀ _ hn_pos.ne'
    have hterm : ∀ i : Fin k, (n : ℝ) * x ^ (2 ^ i.1) ≤ (k : ℝ) * (1 / 2 : ℝ) ^ i.1 := by
      intro i
      have hpow_ge : i.1 + 1 ≤ 2 ^ i.1 := Nat.lt_pow_self (by norm_num : 1 < 2)
      have hsub : 2 ^ i.1 = (2 ^ i.1 - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      calc
        (n : ℝ) * x ^ (2 ^ i.1)
            = (n : ℝ) * (x * x ^ (2 ^ i.1 - 1)) := by
              rw [← pow_succ', ← hsub]
        _ = (k : ℝ) * x ^ (2 ^ i.1 - 1) := by rw [← mul_assoc, hnx]
        _ ≤ (k : ℝ) * x ^ i.1 := by
              refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
              exact pow_le_pow_of_le_one hx_pos.le (hx_le.trans (by norm_num)) (by omega)
        _ ≤ (k : ℝ) * (1 / 2 : ℝ) ^ i.1 := by
              refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
              exact pow_le_pow_left₀ hx_pos.le hx_le i.1
    calc
      ∑ i : Fin k, (n : ℝ) * x ^ (2 ^ i.1)
          ≤ ∑ i : Fin k, (k : ℝ) * (1 / 2 : ℝ) ^ i.1 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (k : ℝ) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      _ ≤ (k : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le k) hk_pos.le
      _ = 2 * (k : ℝ) := mul_comm _ _
  have hinv_x : (x ^ k)⁻¹ = (2 : ℝ) ^ k * ((n : ℝ) / (2 * k : ℝ)) *
      ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hsplit_pow : ((n : ℝ) / (2 * k : ℝ)) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) =
        ((n : ℝ) / (2 * k : ℝ)) ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [mul_assoc, hsplit_pow]
    dsimp [x]
    rw [div_pow, inv_div, div_pow, mul_pow]
    field_simp [hk_ne]
  have hndiv_le : (n : ℝ) / (2 * k : ℝ) ≤ (2 : ℝ) ^ k := by
    have hn_lt : (n : ℝ) < 2 * (k : ℝ) ^ 2 := by exact_mod_cast hn
    have h1 : (n : ℝ) / (2 * k : ℝ) ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h1.trans h2
  have hexp_three : Real.exp (2 * (k : ℝ)) ≤ (3 : ℝ) ^ (2 * k) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using exp_nat_le_three_pow (2 * k)
  calc
    (2 : ℝ) ^ (2 * k) * ∑ m ∈ validBigSumSet k,
        ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ)
        = (2 : ℝ) ^ (2 * k) * (x ^ k)⁻¹ * ∑ m ∈ validBigSumSet k,
            ∏ i : Fin k, ((n : ℝ) * x ^ (2 ^ i.1)) ^ (m i).1 / ((m i).1.factorial : ℝ) := by
          rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, mul_assoc]
    _ ≤ (2 : ℝ) ^ (2 * k) * (x ^ k)⁻¹ * Real.exp (2 * k : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsum_univ.trans (hprod_sum.symm ▸ (hexp_prod.trans (Real.exp_le_exp.mpr hexp_arg)))
    _ ≤ (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1)) *
          (3 : ℝ) ^ (2 * k) := by
          refine mul_le_mul ?_ hexp_three (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hinv_x]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hndiv_le (by positivity)
    _ = (12 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by
          have hpow2k : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
            rw [two_mul, pow_add]
          have h12 : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k) * (3 : ℝ) ^ (2 * k) =
              (12 : ℝ) ^ (2 * k) := by
            rw [← mul_pow, ← mul_pow]
            norm_num
          calc
            (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1)) *
                (3 : ℝ) ^ (2 * k)
                = ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (3 : ℝ) ^ (2 * k)) *
                    ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by ring
            _ = (12 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by
                rw [← hpow2k, h12]
    _ ≤ (32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * k)

/-- Analytic phase-transition upper bound on the factorial-weighted sum over nonnegative integer
solutions `m : Fin k → Fin (k + 1)` to $\sum_{i=0}^{k-1} 2^i m_i = k$ with $m_0 < k$, for
$k \ge 2$ and $2k \le n$. -/
theorem bigSum_le_pow_mul_div_pow {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    (2 : ℝ) ^ (2 * k) *
      ∑ m ∈ Finset.univ.filter (fun m : Fin k → Fin (k + 1) ↦
        (∑ i : Fin k, 2 ^ i.1 * (m i).1 = k) ∧ ∀ i : Fin k, i.1 = 0 → (m i).1 < k),
      ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) ≤
        (32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by
  change (2 : ℝ) ^ (2 * k) *
      ∑ m ∈ validBigSumSet k,
        ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) ≤
      (32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1)
  rcases le_or_gt (2 * k ^ 2) n with hn | hn
  · exact bigSum_regime_one hk hn
  · exact bigSum_regime_two hk hkn hn

/-! ### 4. Centralizer Denominator and Conjugacy-Class Lower Bounds -/

/-- Squared centralizer denominator bound: for any cycle type `m : Multiset ℕ` whose parts are all
at least `2`, $( \prod m \cdot \prod_d (m.\mathrm{count}\ d)! )^2 \le s^s$ where
$s = m.\mathrm{sum}$. -/
theorem centralizerDenom_sq_le_sum_pow {m : Multiset ℕ} (hm : ∀ d ∈ m, 2 ≤ d) :
    (m.prod * ∏ d ∈ m.toFinset, (m.count d).factorial) ^ 2 ≤ m.sum ^ m.sum := by
  rw [Finset.prod_multiset_count, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  have hsum : m.sum = ∑ d ∈ m.toFinset, d * m.count d := by
    rw [Finset.sum_multiset_count]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hpow : m.sum ^ m.sum = ∏ d ∈ m.toFinset, m.sum ^ (d * m.count d) := by
    rw [hsum, Finset.prod_pow_eq_pow_sum]
  rw [hpow]
  refine Finset.prod_le_prod fun d hd ↦ ?_
  have hd_mem : d ∈ m := Multiset.mem_toFinset.mp hd
  have hd2 : 2 ≤ d := hm d hd_mem
  have hc1 : 1 ≤ m.count d := Multiset.count_pos.mpr hd_mem
  have hdc_le : d * m.count d ≤ m.sum := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun x ↦ x * m.count x)
      (fun x _ ↦ Nat.zero_le (x * m.count x)) hd
  have hsum1 : 1 ≤ m.sum := by nlinarith
  have hfac_pow : (m.count d).factorial ≤ (m.count d) ^ (m.count d) := Nat.factorial_le_pow _
  calc
    (d ^ m.count d * (m.count d).factorial) ^ 2
        ≤ (d ^ m.count d * (m.count d) ^ (m.count d)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hfac_pow) 2
    _ = (d * m.count d) ^ (2 * m.count d) := by
          rw [← mul_pow, ← pow_mul, mul_comm (m.count d) 2]
    _ ≤ m.sum ^ (2 * m.count d) := Nat.pow_le_pow_left hdc_le _
    _ ≤ m.sum ^ (d * m.count d) :=
          Nat.pow_le_pow_right hsum1 (Nat.mul_le_mul_right _ hd2)

/-- Centralizer denominator bound for cycle types of even sum `2 * k`:
$\prod m \cdot \prod_d (m.\mathrm{count}\ d)! \le (2k)^k$. -/
theorem centralizerDenom_le_mul_pow_of_sum_eq_two_mul {k : ℕ} {m : Multiset ℕ}
    (hm : ∀ d ∈ m, 2 ≤ d) (hsum : m.sum = 2 * k) :
    m.prod * ∏ d ∈ m.toFinset, (m.count d).factorial ≤ (2 * k) ^ k := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _)
  calc
    (m.prod * ∏ d ∈ m.toFinset, (m.count d).factorial) ^ 2
        ≤ m.sum ^ m.sum := centralizerDenom_sq_le_sum_pow hm
    _ = (2 * k) ^ (2 * k) := by rw [hsum]
    _ = ((2 * k) ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]

private lemma card_of_cycleType_mul_denom {n s : ℕ} {m : Multiset ℕ}
    (hm : ∀ d ∈ m, 2 ≤ d) (hsum : m.sum = s) (hsn : s ≤ n) :
    #(Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦ g.cycleType = m)) *
        (m.prod * ∏ d ∈ m.toFinset, (m.count d).factorial) =
      n.choose s * s.factorial := by
  have hmul := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
  have hcond : m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a := by
    rw [hsum]
    exact ⟨hsn, hm⟩
  rw [Fintype.card_fin] at hmul
  split_ifs at hmul
  have hchoose : n.factorial = n.choose s * s.factorial * (n - s).factorial :=
    (Nat.choose_mul_factorial_mul_factorial hsn).symm
  rw [hsum, hchoose] at hmul
  have hpos : 0 < (n - s).factorial := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    #(Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦ g.cycleType = m)) *
        (m.prod * ∏ d ∈ m.toFinset, (m.count d).factorial) * (n - s).factorial
        = #({g : Equiv.Perm (Fin n) | g.cycleType = m} : Finset (Equiv.Perm (Fin n))) *
            ((n - s).factorial * m.prod * ∏ d ∈ m.toFinset, (m.count d).factorial) := by
          ring
    _ = n.choose s * s.factorial * (n - s).factorial := hmul

/-- Conjugacy-class lower bound for cycle types of even support sum `2 * k` (`2 * k ≤ n`):
$e^{-2k} n^{2k} / (2k)^k \le |\mathcal{C}_m|$. -/
theorem exp_neg_mul_pow_div_le_card_of_cycleType {n k : ℕ} {m : Multiset ℕ}
    (hm : ∀ d ∈ m, 2 ≤ d) (hsum : m.sum = 2 * k) (hkn : 2 * k ≤ n) :
    Real.exp (-(2 * k : ℝ)) * (n : ℝ) ^ (2 * k) / ((2 * k : ℝ) ^ k) ≤
      (#(Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦ g.cycleType = m)) : ℝ) := by
  let C : ℕ := #(Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦ g.cycleType = m))
  let D : ℕ := m.prod * ∏ d ∈ m.toFinset, (m.count d).factorial
  have hnat : C * D = n.choose (2 * k) * (2 * k).factorial :=
    card_of_cycleType_mul_denom hm hsum hkn
  have hpow : (n : ℝ) ^ (2 * k) ≤ Real.exp (2 * k : ℝ) * ((C : ℝ) * (D : ℝ)) := by
    have h1 := cast_pow_le_exp_mul_choose_mul_factorial hkn
    have hnat_r : (n.choose (2 * k) * (2 * k).factorial : ℝ) = (C : ℝ) * (D : ℝ) := by
      exact_mod_cast hnat.symm
    simpa [Nat.cast_mul, Nat.cast_ofNat, hnat_r] using h1
  have hD_le : (D : ℝ) ≤ (2 * k : ℝ) ^ k := by
    exact_mod_cast centralizerDenom_le_mul_pow_of_sum_eq_two_mul hm hsum
  have hden_pos : (0 : ℝ) < (2 * k : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · positivity
  have hexp_pos : (0 : ℝ) < Real.exp (2 * k : ℝ) := Real.exp_pos _
  have hCD : Real.exp (-(2 * k : ℝ)) * (n : ℝ) ^ (2 * k) ≤ (C : ℝ) * (D : ℝ) := by
    rw [Real.exp_neg]
    calc
      (Real.exp (2 * k : ℝ))⁻¹ * (n : ℝ) ^ (2 * k)
          ≤ (Real.exp (2 * k : ℝ))⁻¹ * (Real.exp (2 * k : ℝ) * ((C : ℝ) * (D : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hexp_pos.le)
      _ = (C : ℝ) * (D : ℝ) := inv_mul_cancel_left₀ hexp_pos.ne' _
  calc
    Real.exp (-(2 * k : ℝ)) * (n : ℝ) ^ (2 * k) / ((2 * k : ℝ) ^ k)
        ≤ ((C : ℝ) * (D : ℝ)) / ((2 * k : ℝ) ^ k) :=
          div_le_div_of_nonneg_right hCD hden_pos.le
    _ ≤ ((C : ℝ) * ((2 * k : ℝ) ^ k)) / ((2 * k : ℝ) ^ k) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg _))
            hden_pos.le
    _ = (C : ℝ) := mul_div_cancel_right₀ _ hden_pos.ne'

/-- General conjugacy-class lower bound (`[EG, Lemma 4.7]`) for any cycle type `m` of sum `s`
with `1 ≤ s ≤ n`: $e^{-s} s^{-s/2} n^s \le |\mathcal{C}_m|$. -/
theorem exp_neg_mul_rpow_mul_pow_le_card_of_cycleType {n s : ℕ} {m : Multiset ℕ}
    (hm : ∀ d ∈ m, 2 ≤ d) (hsum : m.sum = s) (hs : 1 ≤ s) (hsn : s ≤ n) :
    Real.exp (-(s : ℝ)) * ((s : ℝ) ^ (-((s : ℝ) / 2))) * (n : ℝ) ^ s ≤
      (#(Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦ g.cycleType = m)) : ℝ) := by
  let C : ℕ := #(Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦ g.cycleType = m))
  let D : ℕ := m.prod * ∏ d ∈ m.toFinset, (m.count d).factorial
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hnat : C * D = n.choose s * s.factorial :=
    card_of_cycleType_mul_denom hm hsum hsn
  have hpow : (n : ℝ) ^ s ≤ Real.exp (s : ℝ) * ((C : ℝ) * (D : ℝ)) := by
    have h1 := cast_pow_le_exp_mul_choose_mul_factorial hsn
    have hnat_r : (n.choose s * s.factorial : ℝ) = (C : ℝ) * (D : ℝ) := by
      exact_mod_cast hnat.symm
    simpa [hnat_r] using h1
  have hD_sq : (D : ℝ) ^ 2 ≤ ((s : ℝ) ^ ((s : ℝ) / 2)) ^ 2 := by
    have hnat_sq : D ^ 2 ≤ s ^ s := by
      simpa [hsum] using centralizerDenom_sq_le_sum_pow hm
    have hreal_sq : (D : ℝ) ^ 2 ≤ (s : ℝ) ^ s := by exact_mod_cast hnat_sq
    have hrpow_sq : ((s : ℝ) ^ ((s : ℝ) / 2)) ^ 2 = (s : ℝ) ^ s := by
      rw [← Real.rpow_natCast ((s : ℝ) ^ ((s : ℝ) / 2)) 2, ← Real.rpow_mul hs_pos.le]
      simp [Real.rpow_natCast]
    exact hreal_sq.trans_eq hrpow_sq.symm
  have hD_le : (D : ℝ) ≤ (s : ℝ) ^ ((s : ℝ) / 2) :=
    le_of_sq_le_sq hD_sq (Real.rpow_nonneg hs_pos.le _)
  have hden_pos : (0 : ℝ) < (s : ℝ) ^ ((s : ℝ) / 2) := Real.rpow_pos_of_pos hs_pos _
  have hexp_pos : (0 : ℝ) < Real.exp (s : ℝ) := Real.exp_pos _
  have hCD : Real.exp (-(s : ℝ)) * (n : ℝ) ^ s ≤ (C : ℝ) * (D : ℝ) := by
    rw [Real.exp_neg]
    calc
      (Real.exp (s : ℝ))⁻¹ * (n : ℝ) ^ s
          ≤ (Real.exp (s : ℝ))⁻¹ * (Real.exp (s : ℝ) * ((C : ℝ) * (D : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hexp_pos.le)
      _ = (C : ℝ) * (D : ℝ) := inv_mul_cancel_left₀ hexp_pos.ne' _
  calc
    Real.exp (-(s : ℝ)) * ((s : ℝ) ^ (-((s : ℝ) / 2))) * (n : ℝ) ^ s
        = (Real.exp (-(s : ℝ)) * (n : ℝ) ^ s) / ((s : ℝ) ^ ((s : ℝ) / 2)) := by
          rw [Real.rpow_neg hs_pos.le, div_eq_mul_inv]
          ring
    _ ≤ ((C : ℝ) * (D : ℝ)) / ((s : ℝ) ^ ((s : ℝ) / 2)) :=
          div_le_div_of_nonneg_right hCD hden_pos.le
    _ ≤ ((C : ℝ) * ((s : ℝ) ^ ((s : ℝ) / 2))) / ((s : ℝ) ^ ((s : ℝ) / 2)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg _))
            hden_pos.le
    _ = (C : ℝ) := mul_div_cancel_right₀ _ hden_pos.ne'

/-! ### 5. Uniformly Bounded Super-Exponential Tail Sum -/

/-- For every real constant `B`, the partial sums $\sum_{k=2}^N B^{2k} / (2k)^{k-1}$ are
uniformly bounded above by a strictly positive constant `M` independent of `N`. -/
theorem exists_sum_pow_div_self_pow_le (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ,
      ∑ k ∈ Finset.Icc 2 N, B ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1)) ≤ M := by
  let K0 : ℕ := Nat.ceil (B ^ 2) + 2
  let f : ℕ → ℝ := fun k ↦ B ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    dsimp [f]
    rw [pow_mul]
    exact div_nonneg (pow_nonneg (sq_nonneg B) k) (pow_nonneg (by positivity) _)
  let M : ℝ := (∑ k ∈ Finset.Icc 2 K0, f k) + 2 * B ^ 2 + 1
  have hM_pos : 0 < M := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 2 K0, f k :=
      Finset.sum_nonneg fun k _ ↦ hf_nonneg k
    have hsq : 0 ≤ 2 * B ^ 2 := by positivity
    linarith
  refine ⟨M, hM_pos, fun N ↦ ?_⟩
  rcases le_or_gt N K0 with hNK | hKN
  · have hsub : Finset.Icc 2 N ⊆ Finset.Icc 2 K0 := Finset.Icc_subset_Icc_right hNK
    have hsum_le : ∑ k ∈ Finset.Icc 2 N, f k ≤ ∑ k ∈ Finset.Icc 2 K0, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hf_nonneg k
    have hsq : 0 ≤ 2 * B ^ 2 + 1 := by positivity
    dsimp [M]
    linarith
  · have hsplit : Finset.Icc 2 N = Finset.Icc 2 K0 ∪ Finset.Icc (K0 + 1) N := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : _root_.Disjoint (Finset.Icc 2 K0) (Finset.Icc (K0 + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    have htail_term : ∀ k ∈ Finset.Icc (K0 + 1) N,
        f k ≤ B ^ 2 * (1 / 2 : ℝ) ^ (k - 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hB_le : B ^ 2 ≤ (k : ℝ) := by
        have hceil : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil _
        have hK : (Nat.ceil (B ^ 2) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (B ^ 2) ≤ k)
        exact hceil.trans hK
      have hdiv_le : B ^ 2 / (2 * (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hsub : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      calc
        f k = (B ^ 2) ^ k / ((2 * (k : ℝ)) ^ (k - 1)) := by
              dsimp [f]
              rw [pow_mul]
        _ = B ^ 2 * (B ^ 2 / (2 * (k : ℝ))) ^ (k - 1) := by
              have hBpow : (B ^ 2) ^ k = B ^ 2 * (B ^ 2) ^ (k - 1) := by
                conv_lhs =>
                  rhs
                  rw [hsub]
                rw [pow_succ']
              rw [hBpow, div_pow]
              ring
        _ ≤ B ^ 2 * (1 / 2 : ℝ) ^ (k - 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
              exact pow_le_pow_left₀ (by positivity) hdiv_le (k - 1)
    have hgeom : ∑ k ∈ Finset.Icc (K0 + 1) N, (1 / 2 : ℝ) ^ (k - 1) ≤ 2 := by
      have hinj : Set.InjOn (fun k : ℕ ↦ k - 1) (Finset.Icc (K0 + 1) N : Set ℕ) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      calc
        ∑ k ∈ Finset.Icc (K0 + 1) N, (1 / 2 : ℝ) ^ (k - 1)
            = ∑ j ∈ (Finset.Icc (K0 + 1) N).image (fun k ↦ k - 1), (1 / 2 : ℝ) ^ j := by
              symm
              exact Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab
        _ ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ by positivity
              intro j hj
              rw [Finset.mem_image] at hj
              obtain ⟨k, hk, rfl⟩ := hj
              rw [Finset.mem_Icc] at hk
              rw [Finset.mem_range]
              omega
        _ ≤ 2 := sum_geometric_two_le N
    have htail_sum : ∑ k ∈ Finset.Icc (K0 + 1) N, f k ≤ 2 * B ^ 2 := by
      calc
        ∑ k ∈ Finset.Icc (K0 + 1) N, f k
            ≤ ∑ k ∈ Finset.Icc (K0 + 1) N, B ^ 2 * (1 / 2 : ℝ) ^ (k - 1) :=
              Finset.sum_le_sum htail_term
        _ = B ^ 2 * ∑ k ∈ Finset.Icc (K0 + 1) N, (1 / 2 : ℝ) ^ (k - 1) := by
              rw [← Finset.mul_sum]
        _ ≤ B ^ 2 * 2 := mul_le_mul_of_nonneg_left hgeom (sq_nonneg B)
        _ = 2 * B ^ 2 := mul_comm _ _
    rw [hsplit, Finset.sum_union hdisj]
    dsimp [M]
    linarith

end Papers.arxiv_2506_11609

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claus Kadelka, "On the number of
   non-degenerate canalizing Boolean functions", arXiv:2510.26556 (v1),
   https://arxiv.org/abs/2510.26556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26556.Definitions
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Enumeration of Non-Degenerate Canalizing Boolean Functions (Section 3)

This module formalizes all enumeration results from Section 3 of Claus Kadelka,
*"On the number of non-degenerate canalizing Boolean functions"* (`arXiv:2510.26556v1`):

- **Lemma 3.3 (`lemma1`)**: Partition identities relating $N(n)$, $N(n, m)$, $C(n, k)$, and
  $N(n, m, k)$.
- **Remark 3.4 (`rem:N_m`) & Inclusion-Exclusion (OEIS A000371)**:
  $N(n) = 2^{2^n}$, $N(n, 0) = 2$, $N(n, m) = \binom{n}{m} N(m, m)$,
  $N(n, n) = N(n) - \sum_{m=0}^{n-1} N(n, m) = \sum_{m=0}^n (-1)^{n-m} \binom{n}{m} 2^{2^m}$,
  together with the exact values $N(0,0)=2$, $N(1,1)=2$, $N(2,2)=10$, $N(3,3)=218$, and
  $N(4,4)=64594$.
- **Theorem 3.5 (`thm:main`)**: Exact recursive formula for $N(n, m, k)$, the number of $n$-input
  Boolean functions with $m$ essential variables and canalizing depth $k$.
- **Corollary 3.10 (`cor:main`)**: Exact recursive formula for $N(n, m, k, r)$, the number of
  $n$-input Boolean functions with $m$ essential variables, canalizing depth $k$, and $r$
  canalizing layers.
-/

public section

namespace Papers.arxiv_2510_26556

open BooleanFunction

/-! ### Lemma 3.3 (`lemma1`): Partition Sums -/

section PartitionLemmas

/-- **Lemma 3.3 (`lemma1`, eq. 1)**: $N(n) = \sum_{m=0}^n N(n, m)$. -/
theorem numBooleanFuns_eq_sum_essential (n : ℕ) :
    numBooleanFuns n = ∑ m ∈ Finset.Icc 0 n, numEssentialBooleanFuns n m := by
  rw [numBooleanFuns_def]
  simp_rw [numEssentialBooleanFuns_def]
  convert (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset ((Fin n → Bool) → Bool)))
    (t := Finset.Icc 0 n) (f := fun f ↦ numEssentialVars f)
    (fun f _ ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Nat.zero_le _, ?_⟩
      simpa using (numEssentialVars_le f)))

/-- **Lemma 3.3 (`lemma1`, eq. 2)**: $N(n) = \sum_{k=0}^n C(n, k)$. -/
theorem numBooleanFuns_eq_sum_depth (n : ℕ) :
    numBooleanFuns n = ∑ k ∈ Finset.Icc 0 n, numDepthBooleanFuns n k := by
  rw [numBooleanFuns_def]
  simp_rw [numDepthBooleanFuns_def]
  convert (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset ((Fin n → Bool) → Bool)))
    (t := Finset.Icc 0 n) (f := fun f ↦ BooleanFunction.canalizingDepth f)
    (fun f _ ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Nat.zero_le _, ?_⟩
      simpa using (canalizingDepth_le_card f)))

/-- **Lemma 3.3 (`lemma1`, eq. 3)**: $N(n, m) = \sum_{k=0}^n N(n, m, k)$. -/
theorem numEssentialBooleanFuns_eq_sum_depth (n m : ℕ) :
    numEssentialBooleanFuns n m = ∑ k ∈ Finset.Icc 0 n, numEssentialDepthBooleanFuns n m k := by
  rw [numEssentialBooleanFuns_def]
  simp_rw [numEssentialDepthBooleanFuns_def]
  classical
  calc
    (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦ numEssentialVars f = m).card
      = ∑ k ∈ Finset.Icc 0 n,
          ((Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦ numEssentialVars f = m).filter
            fun f ↦ BooleanFunction.canalizingDepth f = k).card := by
          rw [← Finset.card_eq_sum_card_fiberwise]
          intro f _
          rw [Finset.mem_coe, Finset.mem_Icc]
          refine ⟨Nat.zero_le _, ?_⟩
          simpa using (canalizingDepth_le_card f)
    _ = ∑ k ∈ Finset.Icc 0 n,
          (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
            numEssentialVars f = m ∧ BooleanFunction.canalizingDepth f = k).card := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.filter_filter]

/-- **Lemma 3.3 (`lemma1`, eq. 4)**: $C(n, k) = \sum_{m=0}^n N(n, m, k)$. -/
theorem numDepthBooleanFuns_eq_sum_essential (n k : ℕ) :
    numDepthBooleanFuns n k = ∑ m ∈ Finset.Icc 0 n, numEssentialDepthBooleanFuns n m k := by
  rw [numDepthBooleanFuns_def]
  simp_rw [numEssentialDepthBooleanFuns_def]
  classical
  calc
    (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
        BooleanFunction.canalizingDepth f = k).card
      = ∑ m ∈ Finset.Icc 0 n,
          ((Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
              BooleanFunction.canalizingDepth f = k).filter
            fun f ↦ numEssentialVars f = m).card := by
          rw [← Finset.card_eq_sum_card_fiberwise]
          intro f _
          rw [Finset.mem_coe, Finset.mem_Icc]
          refine ⟨Nat.zero_le _, ?_⟩
          simpa using (numEssentialVars_le f)
    _ = ∑ m ∈ Finset.Icc 0 n,
          (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
            numEssentialVars f = m ∧ BooleanFunction.canalizingDepth f = k).card := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.filter_filter]
          congr 2
          funext f
          exact propext and_comm

/-- Analogous partition identity for $(k, r)$:
$C(n, k, r) = \sum_{m=0}^n N(n, m, k, r)$. -/
theorem numDepthLayersBooleanFuns_eq_sum_essential (n k r : ℕ) :
    numDepthLayersBooleanFuns n k r =
      ∑ m ∈ Finset.Icc 0 n, numEssentialDepthLayersBooleanFuns n m k r := by
  rw [numDepthLayersBooleanFuns_def]
  simp_rw [numEssentialDepthLayersBooleanFuns_def]
  classical
  calc
    (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
        BooleanFunction.canalizingDepth f = k ∧ BooleanFunction.numCanalizingLayers f = r).card
      = ∑ m ∈ Finset.Icc 0 n,
          ((Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
              BooleanFunction.canalizingDepth f = k ∧
                BooleanFunction.numCanalizingLayers f = r).filter
            fun f ↦ numEssentialVars f = m).card := by
          rw [← Finset.card_eq_sum_card_fiberwise]
          intro f _
          rw [Finset.mem_coe, Finset.mem_Icc]
          refine ⟨Nat.zero_le _, ?_⟩
          simpa using (numEssentialVars_le f)
    _ = ∑ m ∈ Finset.Icc 0 n,
          (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
            numEssentialVars f = m ∧ BooleanFunction.canalizingDepth f = k ∧
              BooleanFunction.numCanalizingLayers f = r).card := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.filter_filter]
          congr 2
          funext f
          exact propext ⟨fun h ↦ ⟨h.2, h.1.1, h.1.2⟩, fun h ↦ ⟨⟨h.2.1, h.2.2⟩, h.1⟩⟩

end PartitionLemmas

/-! ### Remark 3.4 (`rem:N_m`): Counting by Number of Essential Variables & Inclusion-Exclusion -/

section EssentialCount

/-- **Remark 3.4 (`rem:N_m`)**: There are $N(n) = 2^{2^n}$ Boolean functions in $n$ inputs. -/
theorem numBooleanFuns_eq_two_pow_two_pow (n : ℕ) :
    numBooleanFuns n = 2 ^ (2 ^ n) := by
  rw [numBooleanFuns_def]
  simp

private lemma card_nonDegenerate_fin_zero :
    Fintype.card {g : (Fin 0 → Bool) → Bool // BooleanFunction.IsNonDegenerate g} = 2 := by
  rw [Fintype.card_of_subtype (Finset.univ) (fun g ↦ by simp)]
  simp

/-- **Remark 3.4 (`rem:N_m`)**: For any $n \ge 0$, $N(n, 0) = 2$ (the two constant functions). -/
theorem numEssentialBooleanFuns_zero (n : ℕ) :
    numEssentialBooleanFuns n 0 = 2 := by
  rw [numEssentialBooleanFuns_def]
  convert card_numEssentialVars_eq_choose_mul n 0 using 2
  rw [card_nonDegenerate_fin_zero]
  simp

/-- **Remark 3.4 (`rem:N_m`)**: For any $n, m \ge 0$, $N(n, m) = \binom{n}{m} N(m, m)$. -/
theorem numEssentialBooleanFuns_eq_choose_mul (n m : ℕ) :
    numEssentialBooleanFuns n m = Nat.choose n m * numEssentialBooleanFuns m m := by
  rw [numEssentialBooleanFuns_def, numEssentialBooleanFuns_def]
  have h1 := card_numEssentialVars_eq_choose_mul n m
  have h2 := card_numEssentialVars_eq_choose_mul m m
  rw [Nat.choose_self, one_mul] at h2
  convert h1.trans (congrArg (Nat.choose n m * ·) h2.symm)

/-- **Remark 3.4 (`rem:N_m`)**: $N(n, n) = N(n) - \sum_{m=0}^{n-1} N(n, m)$. -/
theorem numEssentialBooleanFuns_self_eq_sub (n : ℕ) :
    numEssentialBooleanFuns n n =
      numBooleanFuns n - ∑ m ∈ Finset.range n, numEssentialBooleanFuns n m := by
  have hsum := numBooleanFuns_eq_sum_essential n
  have hsplit : Finset.Icc 0 n = insert n (Finset.range n) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_range, zero_le, true_and]
    omega
  rw [hsplit, Finset.sum_insert Finset.notMem_range_self] at hsum
  omega

/-- **Remark 3.4 (Inclusion-Exclusion)**:
$N(n, n) = \sum_{m=0}^n (-1)^{n-m} \binom{n}{m} 2^{2^m}$. -/
theorem numEssentialBooleanFuns_self_eq_alt_sum (n : ℕ) :
    (numEssentialBooleanFuns n n : ℤ) =
      ∑ m ∈ Finset.Icc 0 n,
        (-1 : ℤ) ^ (n - m) * (Nat.choose n m : ℤ) * (2 : ℤ) ^ (2 ^ m) := by
  have hbinom :
      ∀ k : ℕ, (2 : ℤ) ^ (2 ^ k) =
        ∑ m ∈ Finset.Icc 0 k, (Nat.choose k m : ℤ) * (numEssentialBooleanFuns m m : ℤ) := by
    intro k
    have hk := numBooleanFuns_eq_sum_essential k
    rw [numBooleanFuns_eq_two_pow_two_pow] at hk
    have hkz : ((2 ^ (2 ^ k) : ℕ) : ℤ) =
        ((∑ m ∈ Finset.Icc 0 k, numEssentialBooleanFuns k m : ℕ) : ℤ) := congrArg Nat.cast hk
    push_cast at hkz
    rw [hkz]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [numEssentialBooleanFuns_eq_choose_mul k m]
    push_cast
    rfl
  calc
    (numEssentialBooleanFuns n n : ℤ)
      = ∑ m ∈ Finset.Icc 0 n,
          ((∑ j ∈ Finset.range (n - m + 1),
              (-1 : ℤ) ^ j * (Nat.choose (n - m) j : ℤ)) *
            (Nat.choose n m : ℤ) * (numEssentialBooleanFuns m m : ℤ)) := by
        have hsplit : Finset.Icc 0 n = insert n (Finset.range n) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_range, zero_le, true_and]
          omega
        rw [hsplit, Finset.sum_insert Finset.notMem_range_self]
        have hterm_n :
            (∑ j ∈ Finset.range (n - n + 1), (-1 : ℤ) ^ j * (Nat.choose (n - n) j : ℤ)) *
              (Nat.choose n n : ℤ) * (numEssentialBooleanFuns n n : ℤ) =
            (numEssentialBooleanFuns n n : ℤ) := by
          simp
        rw [hterm_n]
        have hrest :
            ∑ m ∈ Finset.range n,
              (∑ j ∈ Finset.range (n - m + 1), (-1 : ℤ) ^ j * (Nat.choose (n - m) j : ℤ)) *
                (Nat.choose n m : ℤ) * (numEssentialBooleanFuns m m : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hnm : n - m ≠ 0 := by
            rw [Finset.mem_range] at hm
            omega
          rw [Int.alternating_sum_range_choose, ite_eq_right hnm]
          ring
        rw [hrest, add_zero]
    _ = ∑ m ∈ Finset.Icc 0 n, ∑ k ∈ Finset.Icc m n,
          (-1 : ℤ) ^ (n - k) * (Nat.choose n k : ℤ) *
            ((Nat.choose k m : ℤ) * (numEssentialBooleanFuns m m : ℤ)) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hreindex :
            ∑ j ∈ Finset.range (n - m + 1),
              (-1 : ℤ) ^ j * (Nat.choose (n - m) j : ℤ) =
            ∑ k ∈ Finset.Icc m n,
              (-1 : ℤ) ^ (n - k) * (Nat.choose (n - m) (n - k) : ℤ) := by
          refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_range] at hj
            rw [Finset.mem_Icc]
            omega
          · intro j₁ hj₁ j₂ hj₂ h
            rw [Finset.mem_range] at hj₁ hj₂
            omega
          · intro k hk
            rw [Finset.mem_Icc] at hk
            refine ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j hj
            rw [Finset.mem_range] at hj
            have hsub : n - (n - j) = j := by omega
            rw [hsub]
        rw [hreindex, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hch :
            Nat.choose (n - m) (n - k) * Nat.choose n m = Nat.choose n k * Nat.choose k m := by
          have hsub_le : k - m ≤ n - m := Nat.sub_le_sub_right hk.2 m
          have hsub_eq : n - m - (k - m) = n - k := by omega
          conv_lhs => rw [← hsub_eq, Nat.choose_symm hsub_le]
          rw [mul_comm (Nat.choose (n - m) (k - m))]
          exact (Nat.choose_mul (n := n) (k := k) (s := m) hk.1).symm
        have hchz :
            (Nat.choose (n - m) (n - k) : ℤ) * (Nat.choose n m : ℤ) =
              (Nat.choose n k : ℤ) * (Nat.choose k m : ℤ) := by
          exact_mod_cast hch
        calc
          (-1 : ℤ) ^ (n - k) * (Nat.choose (n - m) (n - k) : ℤ) *
              (Nat.choose n m : ℤ) * (numEssentialBooleanFuns m m : ℤ)
            = (-1 : ℤ) ^ (n - k) *
                ((Nat.choose (n - m) (n - k) : ℤ) * (Nat.choose n m : ℤ)) *
                (numEssentialBooleanFuns m m : ℤ) := by ring
          _ = (-1 : ℤ) ^ (n - k) *
                ((Nat.choose n k : ℤ) * (Nat.choose k m : ℤ)) *
                (numEssentialBooleanFuns m m : ℤ) := by rw [hchz]
          _ = (-1 : ℤ) ^ (n - k) * (Nat.choose n k : ℤ) *
                ((Nat.choose k m : ℤ) * (numEssentialBooleanFuns m m : ℤ)) := by ring
    _ = ∑ k ∈ Finset.Icc 0 n, ∑ m ∈ Finset.Icc 0 k,
          (-1 : ℤ) ^ (n - k) * (Nat.choose n k : ℤ) *
            ((Nat.choose k m : ℤ) * (numEssentialBooleanFuns m m : ℤ)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
          omega
        · intro p₁ _ p₂ _ h
          cases p₁
          cases p₂
          cases h
          rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
          refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_Icc]
          omega
        · intro _ _
          rfl
    _ = ∑ k ∈ Finset.Icc 0 n,
          (-1 : ℤ) ^ (n - k) * (Nat.choose n k : ℤ) * (2 : ℤ) ^ (2 ^ k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, ← hbinom k]

/-- **OEIS A000371 ($n=0$)**: $N(0, 0) = 2$. -/
theorem numEssentialBooleanFuns_self_zero :
    numEssentialBooleanFuns 0 0 = 2 :=
  numEssentialBooleanFuns_zero 0

/-- **OEIS A000371 ($n=1$)**: $N(1, 1) = 2$. -/
theorem numEssentialBooleanFuns_self_one :
    numEssentialBooleanFuns 1 1 = 2 := by
  rw [numEssentialBooleanFuns_self_eq_sub, numBooleanFuns_eq_two_pow_two_pow,
    Finset.sum_range_one, numEssentialBooleanFuns_zero]
  norm_num

/-- **OEIS A000371 ($n=2$)**: $N(2, 2) = 10$. -/
theorem numEssentialBooleanFuns_self_two :
    numEssentialBooleanFuns 2 2 = 10 := by
  rw [numEssentialBooleanFuns_self_eq_sub, numBooleanFuns_eq_two_pow_two_pow,
    Finset.sum_range_succ, Finset.sum_range_one,
    numEssentialBooleanFuns_zero, numEssentialBooleanFuns_eq_choose_mul 2 1,
    numEssentialBooleanFuns_self_one]
  norm_num

/-- **OEIS A000371 ($n=3$)**: $N(3, 3) = 218$. -/
theorem numEssentialBooleanFuns_self_three :
    numEssentialBooleanFuns 3 3 = 218 := by
  rw [numEssentialBooleanFuns_self_eq_sub, numBooleanFuns_eq_two_pow_two_pow,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    numEssentialBooleanFuns_zero,
    numEssentialBooleanFuns_eq_choose_mul 3 1, numEssentialBooleanFuns_self_one,
    numEssentialBooleanFuns_eq_choose_mul 3 2, numEssentialBooleanFuns_self_two]
  norm_num

/-- **OEIS A000371 ($n=4$)**: $N(4, 4) = 64594$. -/
theorem numEssentialBooleanFuns_self_four :
    numEssentialBooleanFuns 4 4 = 64594 := by
  rw [numEssentialBooleanFuns_self_eq_sub, numBooleanFuns_eq_two_pow_two_pow,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    numEssentialBooleanFuns_zero,
    numEssentialBooleanFuns_eq_choose_mul 4 1, numEssentialBooleanFuns_self_one,
    numEssentialBooleanFuns_eq_choose_mul 4 2, numEssentialBooleanFuns_self_two,
    numEssentialBooleanFuns_eq_choose_mul 4 3, numEssentialBooleanFuns_self_three]
  have hc : Nat.choose 4 2 = 6 := by decide
  rw [hc]
  norm_num

end EssentialCount

/-! ### Master Stratification Helper & Theorem 3.5 (`thm:main`) -/

section MainTheorem

private theorem card_numEssentialVars_and_prop_eq_choose_mul
    (P : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ((ι → Bool) → Bool) → Prop)
    (hrelabel : ∀ {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
      (e : κ ≃ ι) (f : (ι → Bool) → Bool), P (relabelVars e f) ↔ P f)
    (hembed : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (s : Finset ι) (g : (s → Bool) → Bool), P (embedSubcube s g) ↔ P g)
    (n m : ℕ) :
    (by
      classical
      exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
        numEssentialVars f = m ∧ P f).card) =
      Nat.choose n m *
        (by
          classical
          exact (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
            numEssentialVars g = m ∧ P g).card) := by
  classical
  let F : Finset ((Fin n → Bool) → Bool) :=
    Finset.univ.filter fun f ↦ numEssentialVars f = m ∧ P f
  let S : Finset (Finset (Fin n)) := Finset.powersetCard m Finset.univ
  have hfib : F.card = ∑ s ∈ S, (F.filter fun f ↦ essentialVars f = s).card := by
    rw [← Finset.card_eq_sum_card_fiberwise]
    intro f hf
    have hf' : numEssentialVars f = m ∧ P f := by
      simpa [F] using hf
    simpa [S, numEssentialVars_def] using hf'.1
  have hterm :
      ∀ s ∈ S, (F.filter fun f ↦ essentialVars f = s).card =
        (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
          numEssentialVars g = m ∧ P g).card := by
    intro s hs
    have hs_card : s.card = m := by
      simpa [S] using hs
    let e : Fin m ≃ s := (s.equivFinOfCardEq hs_card).symm
    refine Finset.card_bij
      (fun f _ ↦ relabelVars e (restrictSubcube s f)) ?_ ?_ ?_
    · intro f hf
      have hf' : (numEssentialVars f = m ∧ P f) ∧ essentialVars f = s := by
        simpa [F] using hf
      have hf_eq : embedSubcube s (restrictSubcube s f) = f :=
        embedSubcube_restrictSubcube_of_essentialVars_subset (le_of_eq hf'.2)
      have hnd_res : BooleanFunction.IsNonDegenerate (restrictSubcube s f) := by
        intro u
        have hu : u.1 ∈ essentialVars f := hf'.2 ▸ u.2
        rw [mem_essentialVars_iff] at hu
        obtain ⟨x, hx⟩ := hu
        refine ⟨fun v ↦ x v.1, fun heq ↦ hx ?_⟩
        have hx1 : f x = restrictSubcube s f (fun v ↦ x v.1) := by
          conv_lhs => rw [← hf_eq]
          rfl
        have hx2 : f (flipCoord u.1 x) = restrictSubcube s f (flipCoord u (fun v ↦ x v.1)) := by
          conv_lhs => rw [← hf_eq]
          rw [embedSubcube_apply]
          congr 1
          funext v
          by_cases hvu : v = u
          · subst hvu
            simp [flipCoord_same]
          · have hne : v.1 ≠ u.1 := Subtype.coe_ne_coe.mpr hvu
            simp [flipCoord_of_ne, hne, hvu]
        rw [hx1, hx2, heq]
      have hp_res : P (restrictSubcube s f) := by
        rw [← hembed s (restrictSubcube s f), hf_eq]
        exact hf'.1.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, (hrelabel e (restrictSubcube s f)).mpr hp_res⟩
      have hcard_m : Fintype.card (Fin m) = m := Fintype.card_fin m
      conv_rhs => rw [← hcard_m]
      rw [← isNonDegenerate_iff_numEssentialVars_eq]
      exact (isNonDegenerate_relabelVars_iff e (restrictSubcube s f)).mpr hnd_res
    · intro f₁ hf₁ f₂ hf₂ heq
      have hf₁' : (numEssentialVars f₁ = m ∧ P f₁) ∧ essentialVars f₁ = s := by
        simpa [F] using hf₁
      have hf₂' : (numEssentialVars f₂ = m ∧ P f₂) ∧ essentialVars f₂ = s := by
        simpa [F] using hf₂
      have hres_eq : restrictSubcube s f₁ = restrictSubcube s f₂ :=
        (relabelVarsEquiv e).injective heq
      have h1 : embedSubcube s (restrictSubcube s f₁) = f₁ :=
        embedSubcube_restrictSubcube_of_essentialVars_subset (le_of_eq hf₁'.2)
      have h2 : embedSubcube s (restrictSubcube s f₂) = f₂ :=
        embedSubcube_restrictSubcube_of_essentialVars_subset (le_of_eq hf₂'.2)
      rw [← h1, ← h2, hres_eq]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      let h : (s → Bool) → Bool := (relabelVarsEquiv e).symm g
      have hrel : relabelVars e h = g := (relabelVarsEquiv e).apply_symm_apply g
      have hnd_h : BooleanFunction.IsNonDegenerate h := by
        rw [← isNonDegenerate_relabelVars_iff e h, hrel,
          isNonDegenerate_iff_numEssentialVars_eq]
        simpa using hg.1
      have hp_h : P h := by
        rw [← hrelabel e h, hrel]
        exact hg.2
      refine ⟨embedSubcube s h, ?_, ?_⟩
      · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        have hess : essentialVars (embedSubcube s h) = s := by
          rw [essentialVars_embedSubcube]
          ext i
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨u, _, rfl⟩
            exact u.2
          · intro hi
            refine ⟨⟨i, hi⟩, ?_, rfl⟩
            rw [mem_essentialVars_iff]
            exact hnd_h ⟨i, hi⟩
        refine ⟨⟨?_, (hembed s h).mpr hp_h⟩, hess⟩
        rw [numEssentialVars_def, hess, hs_card]
      · rw [restrictSubcube_embedSubcube, hrel]
  calc
    F.card = ∑ s ∈ S, (F.filter fun f ↦ essentialVars f = s).card := hfib
    _ = ∑ _s ∈ S,
          (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
            numEssentialVars g = m ∧ P g).card :=
        Finset.sum_congr rfl hterm
    _ = S.card *
          (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
            numEssentialVars g = m ∧ P g).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose n m *
          (Finset.univ.filter fun g : (Fin m → Bool) → Bool ↦
            numEssentialVars g = m ∧ P g).card := by
        simp [S]

/-- **Theorem 3.5 (`thm:main`, case $m < k$)**: Since canalizing depth never exceeds the number
of essential variables, $N(n, m, k) = 0$ whenever $m < k$. -/
theorem numEssentialDepthBooleanFuns_eq_zero_of_lt {n m k : ℕ} (hmk : m < k) :
    numEssentialDepthBooleanFuns n m k = 0 := by
  rw [numEssentialDepthBooleanFuns_def]
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ ⟨hm, hk⟩
  have hle := canalizingDepth_le_numEssentialVars f
  omega

/-- **Theorem 3.5 (`thm:main`, case $m = k = 0$)**: $N(n, 0, 0) = 2$ for every $n \ge 0$. -/
theorem numEssentialDepthBooleanFuns_zero_zero (n : ℕ) :
    numEssentialDepthBooleanFuns n 0 0 = 2 := by
  rw [numEssentialDepthBooleanFuns_def]
  classical
  have hfilter :
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
        numEssentialVars f = 0 ∧ BooleanFunction.canalizingDepth f = 0) =
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
        numEssentialVars f = 0) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hm
    have hle := canalizingDepth_le_numEssentialVars f
    omega
  convert numEssentialBooleanFuns_zero n using 1
  rw [numEssentialBooleanFuns_def]
  congr 1

/-- **Theorem 3.5 (`thm:main`, case $m < n$)**: $N(n, m, k) = \binom{n}{m} N(m, m, k)$. -/
theorem numEssentialDepthBooleanFuns_eq_choose_mul (n m k : ℕ) :
    numEssentialDepthBooleanFuns n m k =
      Nat.choose n m * numEssentialDepthBooleanFuns m m k := by
  rw [numEssentialDepthBooleanFuns_def, numEssentialDepthBooleanFuns_def]
  convert card_numEssentialVars_and_prop_eq_choose_mul
    (fun f ↦ BooleanFunction.canalizingDepth f = k)
    (fun e f ↦ by rw [canalizingDepth_relabelVars])
    (fun s g ↦ by rw [canalizingDepth_embedSubcube])
    n m

/-- **Theorem 3.5 (`thm:main`, case $m = n$)**:
$N(n, n, k) = C(n, k) - \sum_{i=0}^{n-1} N(n, i, k)$. -/
theorem numEssentialDepthBooleanFuns_self_eq_sub (n k : ℕ) :
    numEssentialDepthBooleanFuns n n k =
      numDepthBooleanFuns n k - ∑ i ∈ Finset.range n, numEssentialDepthBooleanFuns n i k := by
  have hsum := numDepthBooleanFuns_eq_sum_essential n k
  have hsplit : Finset.Icc 0 n = insert n (Finset.range n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_range, zero_le, true_and]
    omega
  rw [hsplit, Finset.sum_insert Finset.notMem_range_self] at hsum
  omega

/-- **Theorem 3.5 (`thm:main`)**: Unified recursive formula for $N(n, m, k)$ for all $m \le n$. -/
theorem numEssentialDepthBooleanFuns_rec {n m k : ℕ} (hmn : m ≤ n) :
    numEssentialDepthBooleanFuns n m k =
      if m < k then 0
      else if m = 0 ∧ k = 0 then 2
      else if m < n then Nat.choose n m * numEssentialDepthBooleanFuns m m k
      else numDepthBooleanFuns n k - ∑ i ∈ Finset.range n, numEssentialDepthBooleanFuns n i k := by
  split_ifs with h1 h2 h3
  · exact numEssentialDepthBooleanFuns_eq_zero_of_lt h1
  · rw [h2.1, h2.2]
    exact numEssentialDepthBooleanFuns_zero_zero n
  · exact numEssentialDepthBooleanFuns_eq_choose_mul n m k
  · have heq : m = n := by omega
    rw [heq]
    exact numEssentialDepthBooleanFuns_self_eq_sub n k

end MainTheorem

/-! ### Corollary 3.10 (`cor:main`): Joint Stratification by Depth $k$ and Layers $r$ -/

section MainCorollary

/-- **Corollary 3.10 (`cor:main`, case $m < k \lor k < r$)**:
$N(n, m, k, r) = 0$ whenever $m < k$ or $k < r$. -/
theorem numEssentialDepthLayersBooleanFuns_eq_zero_of_lt {n m k r : ℕ} (h : m < k ∨ k < r) :
    numEssentialDepthLayersBooleanFuns n m k r = 0 := by
  rw [numEssentialDepthLayersBooleanFuns_def]
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ ⟨hm, hk, hr⟩
  have h1 := canalizingDepth_le_numEssentialVars f
  have h2 := numCanalizingLayers_le_canalizingDepth f
  omega

/-- **Corollary 3.10 (`cor:main`, case $m = k = r = 0$)**:
$N(n, 0, 0, 0) = 2$ for every $n \ge 0$. -/
theorem numEssentialDepthLayersBooleanFuns_zero_zero_zero (n : ℕ) :
    numEssentialDepthLayersBooleanFuns n 0 0 0 = 2 := by
  rw [numEssentialDepthLayersBooleanFuns_def]
  classical
  have hfilter :
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
        numEssentialVars f = 0 ∧ BooleanFunction.canalizingDepth f = 0 ∧
          BooleanFunction.numCanalizingLayers f = 0) =
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
        numEssentialVars f = 0) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hm
    have h1 := canalizingDepth_le_numEssentialVars f
    have h2 := numCanalizingLayers_le_canalizingDepth f
    omega
  convert numEssentialBooleanFuns_zero n using 1
  rw [numEssentialBooleanFuns_def]
  congr 1

/-- **Corollary 3.10 (`cor:main`, case $m < n$)**:
$N(n, m, k, r) = \binom{n}{m} N(m, m, k, r)$. -/
theorem numEssentialDepthLayersBooleanFuns_eq_choose_mul (n m k r : ℕ) :
    numEssentialDepthLayersBooleanFuns n m k r =
      Nat.choose n m * numEssentialDepthLayersBooleanFuns m m k r := by
  rw [numEssentialDepthLayersBooleanFuns_def, numEssentialDepthLayersBooleanFuns_def]
  convert card_numEssentialVars_and_prop_eq_choose_mul
    (fun f ↦ BooleanFunction.canalizingDepth f = k ∧ BooleanFunction.numCanalizingLayers f = r)
    (fun e f ↦ by rw [canalizingDepth_relabelVars, numCanalizingLayers_relabelVars])
    (fun s g ↦ by rw [canalizingDepth_embedSubcube, numCanalizingLayers_embedSubcube])
    n m

/-- **Corollary 3.10 (`cor:main`, case $m = n$)**:
$N(n, n, k, r) = C(n, k, r) - \sum_{i=0}^{n-1} N(n, i, k, r)$. -/
theorem numEssentialDepthLayersBooleanFuns_self_eq_sub (n k r : ℕ) :
    numEssentialDepthLayersBooleanFuns n n k r =
      numDepthLayersBooleanFuns n k r -
        ∑ i ∈ Finset.range n, numEssentialDepthLayersBooleanFuns n i k r := by
  have hsum := numDepthLayersBooleanFuns_eq_sum_essential n k r
  have hsplit : Finset.Icc 0 n = insert n (Finset.range n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_range, zero_le, true_and]
    omega
  rw [hsplit, Finset.sum_insert Finset.notMem_range_self] at hsum
  omega

/-- **Corollary 3.10 (`cor:main`)**:
Unified recursive formula for $N(n, m, k, r)$ for all $m \le n$. -/
theorem numEssentialDepthLayersBooleanFuns_rec {n m k r : ℕ} (hmn : m ≤ n) :
    numEssentialDepthLayersBooleanFuns n m k r =
      if m < k ∨ k < r then 0
      else if m = 0 ∧ k = 0 ∧ r = 0 then 2
      else if m < n then Nat.choose n m * numEssentialDepthLayersBooleanFuns m m k r
      else numDepthLayersBooleanFuns n k r -
        ∑ i ∈ Finset.range n, numEssentialDepthLayersBooleanFuns n i k r := by
  split_ifs with h1 h2 h3
  · exact numEssentialDepthLayersBooleanFuns_eq_zero_of_lt h1
  · rw [h2.1, h2.2.1, h2.2.2]
    exact numEssentialDepthLayersBooleanFuns_zero_zero_zero n
  · exact numEssentialDepthLayersBooleanFuns_eq_choose_mul n m k r
  · have heq : m = n := by omega
    rw [heq]
    exact numEssentialDepthLayersBooleanFuns_self_eq_sub n k r

end MainCorollary

end Papers.arxiv_2510_26556

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Counting the Collatz
   numbers", arXiv:2512.13760 (v2), https://arxiv.org/abs/2512.13760. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_13760.Congruence
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Congruence Branching, Ordered Partitions, and the Repaired Partition Bound

This module formalizes Section 3 and the partition-bound results of Section 4 of Chunlei Liu,
*Counting the Collatz numbers* (`arXiv:2512.13760v2`):

1. **Section 3 (Lemma 3.1) refutation and repair**: explicit counterexamples
   `lemma_3_1_nonunique_counterexample` and `lemma_3_1_not_unique` refuting the uniqueness claim
   in Section 3, together with `lemma_3_1_proof_mod_three_erratum` for the modulo-3 condition in
   its proof, followed by:
   - `exists_primaryCongruenceSol_paperInterval`: existence of solutions on the source's intervals
     `[(v j + 1) / 6] = u j - 1` (for arbitrary positive tuples `u`);
   - `branchSol`, `isPrimaryCongruenceSol_branchSol`, `branchSol_inj`: exact $2^{l - 1}$-branching
     family of solutions in the mod-6 blocks `(v j - 1) / 6 = u j - 1` with $v_1 > 2$ and
     `v j ≤ 6 * u j`.
2. **Ordered partition counter $\omega(y, l)$**: `orderedPartitionFinset`,
   `orderedPartitionCount`, and the closed form `orderedPartitionCount_eq_choose` proving
   $\omega(y, l) = \binom{\lfloor y \rfloor}{l}$ for $l \ge 1$.
3. **Section 4 Partition Bound (compiled Lemma 4.4) refutation and repair**: concrete
   counterexample `lemma_4_3_counterexample` (paired with `lemma_4_3_counterexample_forall`
   showing failure for every $x \in \mathbb{R}$ at sufficiently large $l$, and
   `not_unshifted_partition_bound` for the negated universal statement over $x > 0, l \ge 1$),
   paired with the sharp repaired bound `collatzLevelCount_ge_repaired_partition_bound`:
   $2^{l - 1} \omega(\frac{1}{3} \log_4 x + \frac{l}{3} \log_4 3, l) \le \pi(x, l)$.

All results in this module are proved unconditionally under standard Lean axioms (zero `sorry`).

## Main declarations

- `lemma_3_1_nonunique_counterexample`, `lemma_3_1_not_unique`, `lemma_3_1_proof_mod_three_erratum`.
- `exists_primaryCongruenceSol_paperInterval`, `branchSol`, `isPrimaryCongruenceSol_branchSol`,
  `two_lt_branchSol_zero`, `branchSol_le_six_mul`, `branchSol_inj`.
- `orderedPartitionFinset`, `orderedPartitionCount`, `orderedPartitionCount_eq_choose`.
- `lemma_4_3_counterexample`, `lemma_4_3_counterexample_forall`, `not_unshifted_partition_bound`,
  `collatzLevelCount_ge_repaired_partition_bound`.

## Source correspondence

- `collaz.tex` (`arXiv:2512.13760v2`):
  - Section 3 Lemma 3.1 and proof: `lemma_3_1_nonunique_counterexample`,
    `lemma_3_1_proof_mod_three_erratum`, `exists_primaryCongruenceSol_paperInterval`, `branchSol`.
  - Section 4 definition $\omega(y, l)$ (Definition 4.3) and Lemma 4.4 (Partition Bound):
    `orderedPartitionCount`, `orderedPartitionCount_eq_choose`, `lemma_4_3_counterexample`,
    `collatzLevelCount_ge_repaired_partition_bound`.
-/

public section

namespace Papers.arxiv_2512_13760

/-! ### 1. Section 3 Counterexamples and Modulo-9 Branching Mechanics -/

/-- Counterexample refuting uniqueness in Section 3's lemma: for $l = 1$ and $u = (2)$ (positive
and coprime to `3`), both `v₁ = (8)` and `v₂ = (10)` are solutions of the $(2,3)$-primary
congruence equation satisfying `(v j + 1) / 6 = u j - 1` and `2 < v 0`. -/
theorem lemma_3_1_nonunique_counterexample :
    let u : Fin 1 → ℕ := fun _ ↦ 2
    let v₁ : Fin 1 → ℕ := fun _ ↦ 8
    let v₂ : Fin 1 → ℕ := fun _ ↦ 10
    (∀ j, 1 ≤ u j ∧ Nat.Coprime (u j) 3) ∧
      IsPrimaryCongruenceSol v₁ ∧ 2 < v₁ 0 ∧ (∀ j, (v₁ j + 1) / 6 = u j - 1) ∧
      IsPrimaryCongruenceSol v₂ ∧ 2 < v₂ 0 ∧ (∀ j, (v₂ j + 1) / 6 = u j - 1) ∧
      v₁ ≠ v₂ := by
  dsimp only
  refine ⟨fun _ ↦ ⟨by omega, by decide⟩, ?_, by decide, fun _ ↦ by decide,
    ?_, by decide, fun _ ↦ by decide, ?_⟩
  · refine ⟨fun _ ↦ by dsimp only; decide, ?_, ?_⟩ <;>
      simp [primaryCongruenceLHS_one, primaryCongruenceRHS_one, Int.ModEq]
  · refine ⟨fun _ ↦ by dsimp only; decide, ?_, ?_⟩ <;>
      simp [primaryCongruenceLHS_one, primaryCongruenceRHS_one, Int.ModEq]
  · intro h
    have h0 := congrFun h 0
    simp at h0

/-- Negated universal statement for Section 3's uniqueness claim: it is false that every
positive tuple coprime to `3` determines a unique congruence solution on
`[(v j + 1) / 6] = u j - 1`. -/
theorem lemma_3_1_not_unique :
    ¬ (∀ l : ℕ, 1 ≤ l → ∀ u : Fin l → ℕ, (∀ j, 1 ≤ u j ∧ Nat.Coprime (u j) 3) →
      ∃! v : Fin l → ℕ,
        IsPrimaryCongruenceSol v ∧ ∀ j, (v j + 1) / 6 = u j - 1) := by
  intro h
  obtain ⟨hu, hsol₁, _, hdiv₁, hsol₂, _, hdiv₂, hne⟩ := lemma_3_1_nonunique_counterexample
  obtain ⟨v, _, hvuniq⟩ := h 1 le_rfl (fun _ ↦ 2) hu
  have h1 : (fun _ : Fin 1 ↦ 8) = v := hvuniq _ ⟨hsol₁, hdiv₁⟩
  have h2 : (fun _ : Fin 1 ↦ 10) = v := hvuniq _ ⟨hsol₂, hdiv₂⟩
  exact hne (h1.trans h2.symm)

/-- Proof-step erratum on line 186 of Section 3: whenever $2^r \equiv a \pmod 3$, one always has
$4^w 2^r a \equiv 1 \pmod 3$, so the stated condition $4^{w_l} 2^{r_l} a \not\equiv 1 \pmod 3$
is unsatisfiable (modulus $3^2 = 9$ was intended). -/
theorem lemma_3_1_proof_mod_three_erratum (w r a : ℕ) (h : 2 ^ r ≡ a [MOD 3]) :
    4 ^ w * 2 ^ r * a ≡ 1 [MOD 3] := by
  have h4 : (4 : ℕ) ^ w ≡ 1 [MOD 3] := by
    have : 4 ≡ 1 [MOD 3] := by decide
    simpa using this.pow w
  have h2r : 2 ^ r * a ≡ a * a [MOD 3] := h.mul_right a
  have ha2 : a * a ≡ 1 [MOD 3] := by
    have h20 : ∀ k : ℕ, (2 ^ k) % 3 = 1 ∨ (2 ^ k) % 3 = 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod]
        rcases ih with h1 | h2
        · simp [h1]
        · simp [h2]
    have ha0 : a % 3 = 1 ∨ a % 3 = 2 := by
      have hk := h20 r
      have hmod : (2 ^ r) % 3 = a % 3 := h
      omega
    rcases ha0 with h1 | h2
    · change (a * a) % 3 = 1 % 3
      rw [Nat.mul_mod, h1]
    · change (a * a) % 3 = 1 % 3
      rw [Nat.mul_mod, h2]
  have hmul := (h4.mul (h2r.trans ha2))
  simpa [mul_assoc] using hmul

/-- Two-element set of valid mod-9 extension residues in `{1, ..., 6}` for a given $a$ coprime to
`3`. -/
private def stepCandidates (a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 6).filter fun r ↦ (2 ^ r * a) % 3 = 1 ∧ (2 ^ r * a) % 9 ≠ 1

private lemma stepCandidates_eq_mod_nine (a : ℕ) :
    stepCandidates a = stepCandidates (a % 9) := by
  ext r
  simp only [stepCandidates, Finset.mem_filter, Finset.mem_Icc]
  have h3 : (2 ^ r * a) % 3 = (2 ^ r * (a % 9)) % 3 := by
    have hd : (a % 9) % 3 = a % 3 := Nat.mod_mod_of_dvd a (by decide : 3 ∣ 9)
    rw [Nat.mul_mod, Nat.mul_mod (2 ^ r) (a % 9), hd]
  have h9 : (2 ^ r * a) % 9 = (2 ^ r * (a % 9)) % 9 := by
    rw [Nat.mul_mod, Nat.mul_mod (2 ^ r) (a % 9), Nat.mod_mod]
  rw [h3, h9]

private lemma card_stepCandidates_eq_two {a : ℕ} (ha : ¬ 3 ∣ a) :
    (stepCandidates a).card = 2 := by
  rw [stepCandidates_eq_mod_nine]
  have hlt : a % 9 < 9 := Nat.mod_lt a (by omega)
  have hmod3 : (a % 9) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd a (by decide : 3 ∣ 9)]
    intro h0
    exact ha (Nat.dvd_of_mod_eq_zero h0)
  set r := a % 9
  interval_cases r <;> first | exact absurd rfl hmod3 | decide

private lemma stepCandidates_nonempty {a : ℕ} (ha : ¬ 3 ∣ a) :
    (stepCandidates a).Nonempty :=
  Finset.card_pos.mp (by rw [card_stepCandidates_eq_two ha]; omega)

private def stepMin (a : ℕ) : ℕ :=
  if h : (stepCandidates a).Nonempty then (stepCandidates a).min' h else 2

private def stepMax (a : ℕ) : ℕ :=
  if h : (stepCandidates a).Nonempty then (stepCandidates a).max' h else 4

private lemma stepMin_mem {a : ℕ} (ha : ¬ 3 ∣ a) : stepMin a ∈ stepCandidates a := by
  have h := stepCandidates_nonempty ha
  simp [stepMin, h, Finset.min'_mem]

private lemma stepMax_mem {a : ℕ} (ha : ¬ 3 ∣ a) : stepMax a ∈ stepCandidates a := by
  have h := stepCandidates_nonempty ha
  simp [stepMax, h, Finset.max'_mem]

private lemma stepMin_lt_stepMax {a : ℕ} (ha : ¬ 3 ∣ a) : stepMin a < stepMax a := by
  have h := stepCandidates_nonempty ha
  simp only [stepMin, stepMax, h, ↓reduceDIte]
  refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ h)) ?_
  intro hEq
  have hsub : stepCandidates a ⊆ { (stepCandidates a).min' h } := by
    intro x hx
    have h1 := Finset.min'_le _ x hx
    have h2 := Finset.le_max' _ x hx
    rw [← hEq] at h2
    simp [show x = (stepCandidates a).min' h by omega]
  have hc := Finset.card_le_card hsub
  rw [card_stepCandidates_eq_two ha, Finset.card_singleton] at hc
  omega

private lemma pow_six_mul_mul_mod_nine (m r a : ℕ) :
    (2 ^ (6 * m + r) * a) % 9 = (2 ^ r * a) % 9 ∧
      (2 ^ (6 * m + r) * a) % 3 = (2 ^ r * a) % 3 := by
  have hpow6 : (2 ^ 6) % 9 = 1 := by decide
  have hpow6m : (2 ^ (6 * m)) % 9 = 1 := by
    rw [pow_mul]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hpow6]
  have h9 : (2 ^ (6 * m + r) * a) % 9 = (2 ^ r * a) % 9 := by
    rw [pow_add, mul_assoc, Nat.mul_mod, hpow6m, one_mul, Nat.mod_mod]
  have h3 : (2 ^ (6 * m + r) * a) % 3 = (2 ^ r * a) % 3 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), h9,
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
  exact ⟨h9, h3⟩

/-- Paper-interval candidates in `{1, ..., 4}` when `u = 1` (`[(v + 1) / 6] = 0`). -/
private def stepCandidatesOne (a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 4).filter fun r ↦ (2 ^ r * a) % 3 = 1 ∧ (2 ^ r * a) % 9 ≠ 1

private lemma stepCandidatesOne_nonempty {a : ℕ} (ha : ¬ 3 ∣ a) :
    (stepCandidatesOne a).Nonempty := by
  have hEq : stepCandidatesOne a = stepCandidatesOne (a % 9) := by
    ext r
    simp only [stepCandidatesOne, Finset.mem_filter, Finset.mem_Icc]
    have h3 : (2 ^ r * a) % 3 = (2 ^ r * (a % 9)) % 3 := by
      have hd : (a % 9) % 3 = a % 3 := Nat.mod_mod_of_dvd a (by decide : 3 ∣ 9)
      rw [Nat.mul_mod, Nat.mul_mod (2 ^ r) (a % 9), hd]
    have h9 : (2 ^ r * a) % 9 = (2 ^ r * (a % 9)) % 9 := by
      rw [Nat.mul_mod, Nat.mul_mod (2 ^ r) (a % 9), Nat.mod_mod]
    rw [h3, h9]
  rw [hEq]
  have hlt : a % 9 < 9 := Nat.mod_lt a (by omega)
  have hmod3 : (a % 9) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd a (by decide : 3 ∣ 9)]
    intro h0
    exact ha (Nat.dvd_of_mod_eq_zero h0)
  set r := a % 9
  interval_cases r <;> first | exact absurd rfl hmod3 | decide

/-- Lifting criterion: appending `v_last ≥ 1` to a level-`k` tuple `v'` (with `k = 0` or
`IsPrimaryCongruenceSol v'`) yields a level-`(k + 1)` solution iff
`2 ^ v_last * a % 3 = 1 ∧ 2 ^ v_last * a % 9 ≠ 1` where `a = primaryCongruenceB v'`. -/
private lemma isPrimaryCongruenceSol_snoc_iff {k : ℕ} (v : Fin (k + 1) → ℕ)
    (hv' : ∀ i : Fin k, 1 ≤ v i.castSucc)
    (hmod' : (primaryCongruenceLHS (fun i : Fin k ↦ v i.castSucc) : ℤ) ≡
      (primaryCongruenceRHS (fun i : Fin k ↦ v i.castSucc) : ℤ) [ZMOD (3 : ℤ) ^ k])
    (hlast : 1 ≤ v (Fin.last k)) :
    IsPrimaryCongruenceSol v ↔
      (2 ^ v (Fin.last k) * primaryCongruenceB (fun i : Fin k ↦ v i.castSucc)) % 3 = 1 ∧
      (2 ^ v (Fin.last k) * primaryCongruenceB (fun i : Fin k ↦ v i.castSucc)) % 9 ≠ 1 := by
  let v' : Fin k → ℕ := fun i ↦ v i.castSucc
  let a := primaryCongruenceB v'
  have hmul' := three_pow_mul_primaryCongruenceB_add_RHS_eq_LHS hv' hmod'
  have hdiff_z : (primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v =
      (3 : ℤ) ^ k * ((2 : ℤ) ^ v (Fin.last k) * a - 1) := by
    rw [primaryCongruenceLHS_succ, primaryCongruenceRHS_succ]
    have hmul_z : (3 : ℤ) ^ k * a + primaryCongruenceRHS (fun i : Fin k ↦ v i.castSucc) =
        primaryCongruenceLHS (fun i : Fin k ↦ v i.castSucc) := by
      exact_mod_cast hmul'
    push_cast at hmul_z ⊢
    rw [← hmul_z]
    ring
  have hvall : ∀ i : Fin (k + 1), 1 ≤ v i := by
    intro i
    by_cases hi : i = Fin.last k
    · subst hi; exact hlast
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      exact hv' j
  have h3pow_ne : (3 : ℤ) ^ k ≠ 0 := by positivity
  have hmod_iff :
      ((primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ (k + 1)]) ↔
        (2 ^ v (Fin.last k) * a) % 3 = 1 := by
    rw [Int.modEq_iff_dvd]
    have hsym : (primaryCongruenceRHS v : ℤ) - primaryCongruenceLHS v =
        -((primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v) := by ring
    rw [hsym, dvd_neg, hdiff_z, pow_succ, Int.mul_dvd_mul_iff_left h3pow_ne]
    have hpos : 1 ≤ 2 ^ v (Fin.last k) * a ∨ a = 0 := by
      rcases Nat.eq_zero_or_pos a with ha0 | hapos
      · exact Or.inr ha0
      · have h2pos : 1 ≤ 2 ^ v (Fin.last k) := Nat.one_le_pow _ _ (by omega)
        exact Or.inl (by nlinarith)
    constructor
    · intro hdvd
      rcases hpos with h1 | ha0
      · have hdvd_n : 3 ∣ 2 ^ v (Fin.last k) * a - 1 := by
          rw [← Int.natCast_dvd_natCast, Nat.cast_sub h1]
          exact_mod_cast hdvd
        obtain ⟨q, hq⟩ := hdvd_n
        omega
      · simp [ha0] at hdvd
    · intro hmod3
      have hdvd_n : 3 ∣ 2 ^ v (Fin.last k) * a - 1 := by omega
      have ha1 : 1 ≤ 2 ^ v (Fin.last k) * a := by omega
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub ha1] at hdvd_n
      exact_mod_cast hdvd_n
  have hnot_iff :
      ¬ ((primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ (k + 2)]) ↔
        (2 ^ v (Fin.last k) * a) % 9 ≠ 1 := by
    rw [Int.modEq_iff_dvd]
    have hsym : (primaryCongruenceRHS v : ℤ) - primaryCongruenceLHS v =
        -((primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v) := by ring
    rw [hsym, dvd_neg, hdiff_z, pow_add, Int.mul_dvd_mul_iff_left h3pow_ne]
    have h9 : (3 : ℤ) ^ 2 = 9 := by norm_num
    rw [h9]
    constructor
    · intro hnot hmod9
      apply hnot
      have ha1 : 1 ≤ 2 ^ v (Fin.last k) * a := by omega
      have hdvd_n : 9 ∣ 2 ^ v (Fin.last k) * a - 1 := by omega
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub ha1] at hdvd_n
      exact_mod_cast hdvd_n
    · intro hne hdvd
      apply hne
      rcases Nat.eq_zero_or_pos (2 ^ v (Fin.last k) * a) with h0 | hpos
      · have h0z : (2 : ℤ) ^ v (Fin.last k) * (a : ℤ) = 0 := by exact_mod_cast h0
        rw [h0z] at hdvd
        exact absurd hdvd (by decide)
      · have hdvd_n : 9 ∣ 2 ^ v (Fin.last k) * a - 1 := by
          rw [← Int.natCast_dvd_natCast, Nat.cast_sub hpos]
          exact_mod_cast hdvd
        omega
  rw [isPrimaryCongruenceSol_iff, hmod_iff, hnot_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hvall, h⟩⟩

private lemma isPrimaryCongruenceSol_of_seq {l₁ l₂ : ℕ} (hl : l₁ = l₂) (f : ℕ → ℕ)
    (h : IsPrimaryCongruenceSol (fun i : Fin l₁ ↦ f i.1)) :
    IsPrimaryCongruenceSol (fun i : Fin l₂ ↦ f i.1) := by
  subst hl
  exact h

/-! ### 2. Repaired Section 3 Theorems: Paper-Interval Existence and $2^{l-1}$-Branching -/

private lemma exists_paperInterval_seq (u : ℕ → ℕ) (hu : ∀ j, 1 ≤ u j) :
    ∀ k : ℕ, ∃ f : ℕ → ℕ,
      (∀ i ≤ k, (f i + 1) / 6 = u i - 1) ∧
      IsPrimaryCongruenceSol (fun i : Fin (k + 1) ↦ f i.1) ∧
      (u 0 = 1 → f 0 = 4) ∧
      (2 ≤ u 0 → 2 < f 0)
  | 0 => by
    refine ⟨fun _ ↦ if u 0 = 1 then 4 else 6 * u 0 - 4, ?_, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      have : i = 0 := by omega
      subst this
      have h1 := hu 0
      split_ifs <;> omega
    · refine ⟨fun _ ↦ by dsimp only; have := hu 0; split_ifs <;> omega, ?_, ?_⟩
      · simp only [primaryCongruenceLHS_one, primaryCongruenceRHS_one]
        by_cases h1 : u 0 = 1
        · simp [h1, Int.ModEq]
        · simp only [h1, ↓reduceIte]
          have hu0 := hu 0
          have heq : 6 * u 0 - 4 = 6 * (u 0 - 1) + 2 := by omega
          rw [heq, Int.modEq_iff_dvd]
          have h := (pow_six_mul_mul_mod_nine (u 0 - 1) 2 1).2
          simp only [mul_one] at h
          have h1p : 1 ≤ 2 ^ (6 * (u 0 - 1) + 2) := Nat.one_le_pow _ _ (by omega)
          have hd : (3 : ℕ) ∣ 2 ^ (6 * (u 0 - 1) + 2) - 1 := by omega
          obtain ⟨q, hq⟩ := hd
          refine ⟨-(q : ℤ), ?_⟩
          zify [h1p] at hq
          push_cast
          linarith
      · simp only [primaryCongruenceLHS_one, primaryCongruenceRHS_one]
        by_cases h1 : u 0 = 1
        · simp [h1, Int.ModEq]
        · simp only [h1, ↓reduceIte]
          have hu0 := hu 0
          have heq : 6 * u 0 - 4 = 6 * (u 0 - 1) + 2 := by omega
          rw [heq, Int.modEq_iff_dvd]
          have h := (pow_six_mul_mul_mod_nine (u 0 - 1) 2 1).1
          simp only [mul_one] at h
          intro hdvd
          have h1p : 1 ≤ 2 ^ (6 * (u 0 - 1) + 2) := Nat.one_le_pow _ _ (by omega)
          have hd9 : 9 ∣ 2 ^ (6 * (u 0 - 1) + 2) - 1 := by
            rw [← Int.natCast_dvd_natCast, Nat.cast_sub h1p]
            have hneg : (3 : ℤ) ^ (0 + 1 + 1) ∣ 2 ^ (6 * (u 0 - 1) + 2) - 1 := by
              have hd' := dvd_neg.mpr hdvd
              simpa using hd'
            exact_mod_cast hneg
          omega
    · intro h0
      simp [h0]
    · intro h2
      dsimp only
      split_ifs <;> omega
  | k + 1 => by
    obtain ⟨f, hdiv, hsol, h01, h02⟩ := exists_paperInterval_seq u hu k
    let v' : Fin (k + 1) → ℕ := fun i ↦ f i.1
    let a := primaryCongruenceB v'
    have hcop : ¬ 3 ∣ a := by
      have hc := coprime_primaryCongruenceB_three hsol
      rw [Nat.coprime_comm, (by decide : Nat.Prime 3).coprime_iff_not_dvd] at hc
      exact hc
    by_cases hu1 : u (k + 1) = 1
    · obtain ⟨r, hr⟩ := stepCandidatesOne_nonempty hcop
      simp only [stepCandidatesOne, Finset.mem_filter, Finset.mem_Icc] at hr
      let g : ℕ → ℕ := fun i ↦ if i = k + 1 then r else f i
      have hpref : (fun i : Fin (k + 1) ↦ g i.1) = v' := by
        ext i; simp [v', g, show i.1 ≠ k + 1 by omega]
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · simp [g, hu1]; omega
        · simp only [g, show i ≠ k + 1 by omega, ↓reduceIte]; exact hdiv i (by omega)
      · have hpref' : (fun i : Fin (k + 1) ↦ g i.castSucc.1) = v' := hpref
        rw [isPrimaryCongruenceSol_snoc_iff (fun i : Fin (k + 2) ↦ g i.1)
          (fun i ↦ by rw [congrFun hpref' i]; exact hsol.1 i)
          (by rw [hpref']; exact hsol.2.1)
          (by simp [g]; omega)]
        change (2 ^ g (k + 1) * primaryCongruenceB (fun i : Fin (k + 1) ↦ g i.1)) % 3 = 1 ∧
          (2 ^ g (k + 1) * primaryCongruenceB (fun i : Fin (k + 1) ↦ g i.1)) % 9 ≠ 1
        rw [hpref]
        simpa [g] using hr.2
      · intro h0; simp only [g, show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte]; exact h01 h0
      · intro h2; simp only [g, show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte]; exact h02 h2
    · have hu2 : 2 ≤ u (k + 1) := by have := hu (k + 1); omega
      let r := stepMin a
      have hr := stepMin_mem hcop
      simp only [stepCandidates, Finset.mem_filter, Finset.mem_Icc] at hr
      let m := if r ≤ 4 then u (k + 1) - 1 else u (k + 1) - 2
      let val := 6 * m + r
      let g : ℕ → ℕ := fun i ↦ if i = k + 1 then val else f i
      have hpref : (fun i : Fin (k + 1) ↦ g i.1) = v' := by
        ext i; simp [v', g, show i.1 ≠ k + 1 by omega]
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · simp only [g, ↓reduceIte, val, m]; split_ifs <;> omega
        · simp only [g, show i ≠ k + 1 by omega, ↓reduceIte]; exact hdiv i (by omega)
      · have hpref' : (fun i : Fin (k + 1) ↦ g i.castSucc.1) = v' := hpref
        rw [isPrimaryCongruenceSol_snoc_iff (fun i : Fin (k + 2) ↦ g i.1)
          (fun i ↦ by rw [congrFun hpref' i]; exact hsol.1 i)
          (by rw [hpref']; exact hsol.2.1)
          (by simp [g, val]; omega)]
        change (2 ^ g (k + 1) * primaryCongruenceB (fun i : Fin (k + 1) ↦ g i.1)) % 3 = 1 ∧
          (2 ^ g (k + 1) * primaryCongruenceB (fun i : Fin (k + 1) ↦ g i.1)) % 9 ≠ 1
        rw [hpref]
        have hpow6 := pow_six_mul_mul_mod_nine m r a
        have hg : g (k + 1) = 6 * m + r := by simp [g, val]
        rw [hg]
        exact ⟨hpow6.2.trans hr.2.1, by rw [hpow6.1]; exact hr.2.2⟩
      · intro h0; simp only [g, show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte]; exact h01 h0
      · intro h2; simp only [g, show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte]; exact h02 h2

/-- **Section 3 Existence Theorem (repaired)**: for every $l \ge 1$ and every tuple
$u : \mathrm{Fin}\ l \to \mathbb{N}$ of positive integers ($1 \le u_j$), there exists a solution
$v : \mathrm{Fin}\ l \to \mathbb{N}$ of the $(2,3)$-primary congruence equation of level $l$
satisfying $\lfloor (v_j + 1) / 6 \rfloor = u_j - 1$ for all $j$, with $v_0 = 4$ when $u_0 = 1$
and $v_0 > 2$ when $u_0 \ge 2$. -/
theorem exists_primaryCongruenceSol_paperInterval {l : ℕ} (hl : 1 ≤ l)
    {u : Fin l → ℕ} (hu : ∀ j : Fin l, 1 ≤ u j) :
    ∃ v : Fin l → ℕ,
      IsPrimaryCongruenceSol v ∧
      (∀ j : Fin l, (v j + 1) / 6 = u j - 1) ∧
      (u ⟨0, hl⟩ = 1 → v ⟨0, hl⟩ = 4) ∧
      (2 ≤ u ⟨0, hl⟩ → 2 < v ⟨0, hl⟩) := by
  let uExt : ℕ → ℕ := fun i ↦ if h : i < l then u ⟨i, h⟩ else 1
  have huExt : ∀ i, 1 ≤ uExt i := by
    intro i
    dsimp [uExt]
    split_ifs with h
    · exact hu ⟨i, h⟩
    · exact le_rfl
  obtain ⟨f, hdiv, hsol, h01, h02⟩ := exists_paperInterval_seq uExt huExt (l - 1)
  have hl0 : 0 < l := by omega
  refine ⟨fun j ↦ f j.1, ?_, ?_, ?_, ?_⟩
  · exact isPrimaryCongruenceSol_of_seq (by omega) f hsol
  · intro j; simpa [uExt, j.isLt] using hdiv j.1 (by omega)
  · intro h0
    have h0' : uExt 0 = 1 := by dsimp [uExt]; rw [dite_eq_left hl0]; exact h0
    exact h01 h0'
  · intro h2
    have h2' : 2 ≤ uExt 0 := by dsimp [uExt]; rw [dite_eq_left hl0]; exact h2
    exact h02 h2'

private def branchSeq (u : ℕ → ℕ) (ε : ℕ → Bool) : ℕ → ℕ
  | 0 => 6 * (u 0 - 1) + 4
  | k + 1 =>
    let a := primaryCongruenceB (fun i : Fin (k + 1) ↦ branchSeq u ε i.1)
    let r := if ε k then stepMax a else stepMin a
    6 * (u (k + 1) - 1) + r

private lemma branchSeq_zero (u : ℕ → ℕ) (ε : ℕ → Bool) :
    branchSeq u ε 0 = 6 * (u 0 - 1) + 4 := by
  simp [branchSeq]

private lemma branchSeq_succ (u : ℕ → ℕ) (ε : ℕ → Bool) (k : ℕ) :
    branchSeq u ε (k + 1) =
      6 * (u (k + 1) - 1) +
        if ε k then stepMax (primaryCongruenceB (fun i : Fin (k + 1) ↦ branchSeq u ε i.1))
        else stepMin (primaryCongruenceB (fun i : Fin (k + 1) ↦ branchSeq u ε i.1)) := by
  simp [branchSeq]

private lemma branchSeq_spec (u : ℕ → ℕ) (hu : ∀ i, 1 ≤ u i) (ε : ℕ → Bool) :
    ∀ k : ℕ,
      IsPrimaryCongruenceSol (fun i : Fin (k + 1) ↦ branchSeq u ε i.1) ∧
      (∀ i ≤ k, 1 ≤ branchSeq u ε i ∧ branchSeq u ε i ≤ 6 * u i)
  | 0 => by
    refine ⟨⟨fun i ↦ by fin_cases i; simp only [branchSeq_zero]; omega, ?_, ?_⟩, ?_⟩
    · simp only [primaryCongruenceLHS_one, primaryCongruenceRHS_one, Fin.val_zero, branchSeq_zero]
      rw [Int.modEq_iff_dvd]
      have h := (pow_six_mul_mul_mod_nine (u 0 - 1) 4 1).2
      simp only [mul_one] at h
      have h1p : 1 ≤ 2 ^ (6 * (u 0 - 1) + 4) := Nat.one_le_pow _ _ (by omega)
      have hd : (3 : ℕ) ∣ 2 ^ (6 * (u 0 - 1) + 4) - 1 := by omega
      obtain ⟨q, hq⟩ := hd
      refine ⟨-(q : ℤ), ?_⟩
      zify [h1p] at hq
      push_cast
      linarith
    · simp only [primaryCongruenceLHS_one, primaryCongruenceRHS_one, Fin.val_zero, branchSeq_zero]
      rw [Int.modEq_iff_dvd]
      have h := (pow_six_mul_mul_mod_nine (u 0 - 1) 4 1).1
      simp only [mul_one] at h
      intro hdvd
      have h1p : 1 ≤ 2 ^ (6 * (u 0 - 1) + 4) := Nat.one_le_pow _ _ (by omega)
      have hd9 : 9 ∣ 2 ^ (6 * (u 0 - 1) + 4) - 1 := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_sub h1p]
        have hneg : (3 : ℤ) ^ (0 + 1 + 1) ∣ 2 ^ (6 * (u 0 - 1) + 4) - 1 := by
          have hd' := dvd_neg.mpr hdvd
          simpa using hd'
        exact_mod_cast hneg
      omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      rw [branchSeq_zero]
      have := hu 0
      omega
  | k + 1 => by
    obtain ⟨hsol, hbnd⟩ := branchSeq_spec u hu ε k
    let v' : Fin (k + 1) → ℕ := fun i ↦ branchSeq u ε i.1
    let a := primaryCongruenceB v'
    have hcop : ¬ 3 ∣ a := by
      have hc := coprime_primaryCongruenceB_three hsol
      rw [Nat.coprime_comm, (by decide : Nat.Prime 3).coprime_iff_not_dvd] at hc
      exact hc
    let r := if ε k then stepMax a else stepMin a
    have hr_mem : r ∈ stepCandidates a := by
      dsimp [r]
      split_ifs
      · exact stepMax_mem hcop
      · exact stepMin_mem hcop
    simp only [stepCandidates, Finset.mem_filter, Finset.mem_Icc] at hr_mem
    have hlast_eq : branchSeq u ε (k + 1) = 6 * (u (k + 1) - 1) + r := branchSeq_succ u ε k
    refine ⟨?_, ?_⟩
    · let vg : Fin (k + 2) → ℕ := fun i ↦ branchSeq u ε i.1
      have hlast' : vg (Fin.last (k + 1)) = 6 * (u (k + 1) - 1) + r := hlast_eq
      rw [isPrimaryCongruenceSol_snoc_iff vg hsol.1 hsol.2.1 (by rw [hlast']; omega)]
      change (2 ^ vg (Fin.last (k + 1)) * a) % 3 = 1 ∧
        (2 ^ vg (Fin.last (k + 1)) * a) % 9 ≠ 1
      rw [hlast']
      have hpow6 := pow_six_mul_mul_mod_nine (u (k + 1) - 1) r a
      exact ⟨hpow6.2.trans hr_mem.2.1, by rw [hpow6.1]; exact hr_mem.2.2⟩
    · intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [hlast_eq]
        have := hu (k + 1)
        omega
      · exact hbnd i (by omega)

private lemma branchSeq_inj_on_prefix (u : ℕ → ℕ) (hu : ∀ i, 1 ≤ u i) (ε₁ ε₂ : ℕ → Bool) :
    ∀ k : ℕ, (∀ i ≤ k + 1, branchSeq u ε₁ i = branchSeq u ε₂ i) →
      ∀ m ≤ k, ε₁ m = ε₂ m
  | 0, hEq, m, hm => by
    have : m = 0 := by omega
    subst this
    have h1 := hEq 1 (by omega)
    rw [branchSeq_succ, branchSeq_succ] at h1
    have h0 : (fun i : Fin 1 ↦ branchSeq u ε₁ i.1) = (fun i : Fin 1 ↦ branchSeq u ε₂ i.1) := by
      ext i; fin_cases i; exact hEq 0 (by omega)
    rw [h0] at h1
    set a := primaryCongruenceB (fun i : Fin 1 ↦ branchSeq u ε₂ i.1)
    have hsol0 := (branchSeq_spec u hu ε₂ 0).1
    have hcop : ¬ 3 ∣ a := by
      have hc := coprime_primaryCongruenceB_three hsol0
      rw [Nat.coprime_comm, (by decide : Nat.Prime 3).coprime_iff_not_dvd] at hc
      exact hc
    have hlt := stepMin_lt_stepMax hcop
    cases hε1 : ε₁ 0 <;> cases hε2 : ε₂ 0 <;> simp_all
  | k + 1, hEq, m, hm => by
    rcases eq_or_lt_of_le hm with rfl | hlt_m
    · have hk2 := hEq (k + 2) (by omega)
      rw [branchSeq_succ, branchSeq_succ] at hk2
      have hpref : (fun i : Fin (k + 2) ↦ branchSeq u ε₁ i.1) =
          (fun i : Fin (k + 2) ↦ branchSeq u ε₂ i.1) := by
        ext i; exact hEq i.1 (by omega)
      rw [hpref] at hk2
      set a := primaryCongruenceB (fun i : Fin (k + 2) ↦ branchSeq u ε₂ i.1)
      have hsolk := (branchSeq_spec u hu ε₂ (k + 1)).1
      have hcop : ¬ 3 ∣ a := by
        have hc := coprime_primaryCongruenceB_three hsolk
        rw [Nat.coprime_comm, (by decide : Nat.Prime 3).coprime_iff_not_dvd] at hc
        exact hc
      have hlt := stepMin_lt_stepMax hcop
      cases hε1 : ε₁ (k + 1) <;> cases hε2 : ε₂ (k + 1) <;> simp_all
    · exact branchSeq_inj_on_prefix u hu ε₁ ε₂ k (fun i hi ↦ hEq i (by omega)) m (by omega)

/-- Explicit $2^{l-1}$-branching family of solutions of the $(2,3)$-primary congruence equation of
level $l$ parameterized by `ε : Fin (l - 1) → Bool`, lying in the mod-6 blocks
`6 * (u j - 1) + 1 ≤ v j ≤ 6 * u j` with `v 0 = 6 * (u 0 - 1) + 4 > 2`. -/
def branchSol {l : ℕ} (u : Fin l → ℕ) (ε : Fin (l - 1) → Bool) : Fin l → ℕ :=
  fun i ↦
    branchSeq
      (fun m ↦ if h : m < l then u ⟨m, h⟩ else 1)
      (fun m ↦ if h : m < l - 1 then ε ⟨m, h⟩ else false)
      i.1

/-- Every branch `branchSol u ε` ($l \ge 1$, $1 \le u_j$) solves the $(2,3)$-primary congruence
equation of level $l$. -/
theorem isPrimaryCongruenceSol_branchSol {l : ℕ} (hl : 1 ≤ l)
    {u : Fin l → ℕ} (hu : ∀ j : Fin l, 1 ≤ u j) (ε : Fin (l - 1) → Bool) :
    IsPrimaryCongruenceSol (branchSol u ε) := by
  let uExt : ℕ → ℕ := fun m ↦ if h : m < l then u ⟨m, h⟩ else 1
  let εExt : ℕ → Bool := fun m ↦ if h : m < l - 1 then ε ⟨m, h⟩ else false
  have huExt : ∀ m, 1 ≤ uExt m := by
    intro m
    dsimp [uExt]
    split_ifs with h
    · exact hu ⟨m, h⟩
    · exact le_rfl
  exact isPrimaryCongruenceSol_of_seq (by omega) (branchSeq uExt εExt)
    (branchSeq_spec uExt huExt εExt (l - 1)).1

/-- The initial entry of `branchSol u ε` is always `6 * (u 0 - 1) + 4 > 2`. -/
theorem two_lt_branchSol_zero {l : ℕ} (hl : 1 ≤ l) (u : Fin l → ℕ) (ε : Fin (l - 1) → Bool) :
    2 < branchSol u ε ⟨0, hl⟩ := by
  dsimp [branchSol]
  rw [branchSeq_zero]
  have hu0 := u ⟨0, hl⟩
  omega

/-- Each entry of `branchSol u ε` satisfies `branchSol u ε j ≤ 6 * u j`. -/
theorem branchSol_le_six_mul {l : ℕ} {u : Fin l → ℕ} (hu : ∀ j : Fin l, 1 ≤ u j)
    (ε : Fin (l - 1) → Bool) (j : Fin l) :
    branchSol u ε j ≤ 6 * u j := by
  let uExt : ℕ → ℕ := fun m ↦ if h : m < l then u ⟨m, h⟩ else 1
  let εExt : ℕ → Bool := fun m ↦ if h : m < l - 1 then ε ⟨m, h⟩ else false
  have huExt : ∀ m, 1 ≤ uExt m := by
    intro m
    dsimp [uExt]
    split_ifs with h
    · exact hu ⟨m, h⟩
    · exact le_rfl
  have hb := (branchSeq_spec uExt huExt εExt (l - 1)).2 j.1 (by omega)
  simpa [branchSol, uExt, εExt, j.isLt] using hb.2

/-- Lower bound `6 * (u j - 1) + 1 ≤ branchSol u ε j`. -/
theorem six_mul_sub_one_add_one_le_branchSol {l : ℕ} (u : Fin l → ℕ)
    (ε : Fin (l - 1) → Bool) (j : Fin l) :
    6 * (u j - 1) + 1 ≤ branchSol u ε j := by
  rcases j with ⟨_ | k, hj⟩
  · dsimp [branchSol]
    rw [branchSeq_zero]
    simp only [hj, ↓reduceDIte]
    have hu0 := u ⟨0, hj⟩
    omega
  · dsimp [branchSol]
    rw [branchSeq_succ]
    simp only [hj, ↓reduceDIte]
    set r := if (if h : k < l - 1 then ε ⟨k, h⟩ else false) then
      stepMax (primaryCongruenceB (fun i : Fin (k + 1) ↦
        branchSeq (fun m ↦ if h : m < l then u ⟨m, h⟩ else 1)
          (fun m ↦ if h : m < l - 1 then ε ⟨m, h⟩ else false) i.1))
    else
      stepMin (primaryCongruenceB (fun i : Fin (k + 1) ↦
        branchSeq (fun m ↦ if h : m < l then u ⟨m, h⟩ else 1)
          (fun m ↦ if h : m < l - 1 then ε ⟨m, h⟩ else false) i.1))
    have hr1 : 1 ≤ r := by
      dsimp [r]
      split_ifs <;> simp only [stepMax, stepMin] <;> split_ifs with hne <;>
        first
        | exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).1
        | exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1).1
        | omega
    have huk := u ⟨k + 1, hj⟩
    omega

/-- Distinct sign vectors `ε : Fin (l - 1) → Bool` yield distinct congruence solutions
`branchSol u ε`. -/
theorem branchSol_inj {l : ℕ} {u : Fin l → ℕ} (hu : ∀ j : Fin l, 1 ≤ u j)
    {ε₁ ε₂ : Fin (l - 1) → Bool} (hEq : branchSol u ε₁ = branchSol u ε₂) :
    ε₁ = ε₂ := by
  rcases Nat.eq_zero_or_pos (l - 1) with h0 | hpos
  · ext m
    have := m.isLt
    omega
  · let uExt : ℕ → ℕ := fun m ↦ if h : m < l then u ⟨m, h⟩ else 1
    let ε₁Ext : ℕ → Bool := fun m ↦ if h : m < l - 1 then ε₁ ⟨m, h⟩ else false
    let ε₂Ext : ℕ → Bool := fun m ↦ if h : m < l - 1 then ε₂ ⟨m, h⟩ else false
    have huExt : ∀ m, 1 ≤ uExt m := by
      intro m
      dsimp [uExt]
      split_ifs with h
      · exact hu ⟨m, h⟩
      · exact le_rfl
    have hpref : ∀ i ≤ (l - 2) + 1, branchSeq uExt ε₁Ext i = branchSeq uExt ε₂Ext i := by
      intro i hi
      have hil : i < l := by omega
      have h := congrFun hEq ⟨i, hil⟩
      simpa [branchSol] using h
    ext m
    have hm := branchSeq_inj_on_prefix uExt huExt ε₁Ext ε₂Ext (l - 2) hpref m.1 (by omega)
    simpa [ε₁Ext, ε₂Ext, m.isLt] using hm

/-- Joint injectivity of `(u, ε) ↦ primaryCongruenceB (branchSol u ε)` on positive `l`-tuples
`u : Fin l → ℕ` and branch signs `ε : Fin (l - 1) → Bool`. -/
theorem primaryCongruenceB_branchSol_inj {l : ℕ} (hl : 1 ≤ l)
    {u₁ u₂ : Fin l → ℕ} (hu₁ : ∀ j, 1 ≤ u₁ j) (hu₂ : ∀ j, 1 ≤ u₂ j)
    {ε₁ ε₂ : Fin (l - 1) → Bool}
    (hEq : primaryCongruenceB (branchSol u₁ ε₁) = primaryCongruenceB (branchSol u₂ ε₂)) :
    u₁ = u₂ ∧ ε₁ = ε₂ := by
  have hvEq : branchSol u₁ ε₁ = branchSol u₂ ε₂ :=
    primaryCongruenceB_injOn hl
      (isPrimaryCongruenceSol_branchSol hl hu₁ ε₁) (two_lt_branchSol_zero hl u₁ ε₁)
      (isPrimaryCongruenceSol_branchSol hl hu₂ ε₂) (two_lt_branchSol_zero hl u₂ ε₂) hEq
  have huEq : u₁ = u₂ := by
    ext j
    have hlow₁ := six_mul_sub_one_add_one_le_branchSol u₁ ε₁ j
    have hhigh₁ := branchSol_le_six_mul hu₁ ε₁ j
    have hlow₂ := six_mul_sub_one_add_one_le_branchSol u₂ ε₂ j
    have hhigh₂ := branchSol_le_six_mul hu₂ ε₂ j
    have hvj : branchSol u₁ ε₁ j = branchSol u₂ ε₂ j := congrFun hvEq j
    have h1 := hu₁ j
    have h2 := hu₂ j
    omega
  subst huEq
  exact ⟨rfl, branchSol_inj hu₁ hvEq⟩

/-! ### 3. Ordered Partition Counter $\omega(y, l) = \binom{\lfloor y \rfloor}{l}$ -/

/-- The finite set of ordered $l$-tuples $(u_1, \dots, u_l) \in (\mathbb{N} + 1)^l$ with
$\sum_{j=1}^l u_j \le y$. -/
noncomputable def orderedPartitionFinset (y : ℝ) (l : ℕ) : Finset (Fin l → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 (Nat.floor y)).filter fun u ↦
    ((∑ i : Fin l, u i : ℕ) : ℝ) ≤ y

/-- The ordered partition counter
$\omega(y, l) = \#\{(u_1, \dots, u_l) \in (\mathbb{N} + 1)^l \mid \sum_{j=1}^l u_j \le y\}$. -/
noncomputable def orderedPartitionCount (y : ℝ) (l : ℕ) : ℕ :=
  (orderedPartitionFinset y l).card

/-- Membership characterization for `orderedPartitionFinset`. -/
theorem mem_orderedPartitionFinset_iff {y : ℝ} {l : ℕ} {u : Fin l → ℕ} :
    u ∈ orderedPartitionFinset y l ↔
      (∀ i : Fin l, 1 ≤ u i) ∧ ((∑ i : Fin l, u i : ℕ) : ℝ) ≤ y := by
  classical
  simp only [orderedPartitionFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hb, hsum⟩
    exact ⟨fun i ↦ (hb i).1, hsum⟩
  · rintro ⟨h1, hsum⟩
    refine ⟨fun i ↦ ⟨h1 i, ?_⟩, hsum⟩
    have hy : 0 ≤ y := le_trans (Nat.cast_nonneg _) hsum
    rw [Nat.le_floor_iff hy]
    have hle : (u i : ℝ) ≤ ((∑ j : Fin l, u j : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact le_trans hle hsum

/-- Monotonicity of `orderedPartitionCount` in $y$. -/
theorem orderedPartitionCount_mono_left {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (l : ℕ) :
    orderedPartitionCount y₁ l ≤ orderedPartitionCount y₂ l := by
  refine Finset.card_le_card fun u hu ↦ ?_
  rw [mem_orderedPartitionFinset_iff] at hu ⊢
  exact ⟨hu.1, le_trans hu.2 hy⟩

/-- Discrete stars-and-bars finset of `l`-tuples of positive integers summing to `≤ N`. -/
private def natPartitionFinset (N l : ℕ) : Finset (Fin l → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 N).filter fun u ↦ ∑ i : Fin l, u i ≤ N

private lemma mem_natPartitionFinset_iff {N l : ℕ} {u : Fin l → ℕ} :
    u ∈ natPartitionFinset N l ↔ (∀ i : Fin l, 1 ≤ u i) ∧ ∑ i : Fin l, u i ≤ N := by
  classical
  simp only [natPartitionFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨hb, hs⟩ ↦ ⟨fun i ↦ (hb i).1, hs⟩, fun ⟨h1, hs⟩ ↦ ⟨fun i ↦ ⟨h1 i, ?_⟩, hs⟩⟩
  exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hs

private lemma card_natPartitionFinset_eq_choose :
    ∀ (N l : ℕ), 1 ≤ l → (natPartitionFinset N l).card = N.choose l
  | 0, l, hl => by
    have hemp : natPartitionFinset 0 l = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun u hu ↦ ?_
      obtain ⟨h1, hsum⟩ := mem_natPartitionFinset_iff.mp hu
      have h0 := h1 ⟨0, hl⟩
      have hle : u ⟨0, hl⟩ ≤ ∑ i : Fin l, u i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega
    rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt hl]
  | N + 1, 1, _ => by
    have hcard : (natPartitionFinset (N + 1) 1).card = (Finset.Icc 1 (N + 1)).card := by
      refine Finset.card_bij (fun u _ ↦ u 0) ?_ ?_ ?_
      · intro u hu
        rw [mem_natPartitionFinset_iff] at hu
        simp only [Fin.sum_univ_one] at hu
        exact Finset.mem_Icc.mpr ⟨hu.1 0, hu.2⟩
      · intro u₁ _ u₂ _ hEq
        ext i; fin_cases i; exact hEq
      · intro a ha
        rw [Finset.mem_Icc] at ha
        refine ⟨fun _ ↦ a, ?_, rfl⟩
        rw [mem_natPartitionFinset_iff]
        simp [ha.1, ha.2]
    rw [hcard, Nat.card_Icc]
    simp
  | N + 1, k + 2, _ => by
    classical
    let S := natPartitionFinset (N + 1) (k + 2)
    let S₁ := S.filter fun u ↦ u (Fin.last (k + 1)) = 1
    let S₂ := S.filter fun u ↦ 2 ≤ u (Fin.last (k + 1))
    have hunion : S₁ ∪ S₂ = S := by
      ext u
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        have hlast := (mem_natPartitionFinset_iff.mp hu).1 (Fin.last (k + 1))
        rcases eq_or_lt_of_le hlast with h1 | h2
        · exact Or.inl ⟨hu, h1.symm⟩
        · exact Or.inr ⟨hu, by omega⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      omega
    have hcard₁ : S₁.card = (natPartitionFinset N (k + 1)).card := by
      refine Finset.card_bij (fun u _ (i : Fin (k + 1)) ↦ u i.castSucc) ?_ ?_ ?_
      · intro u hu
        obtain ⟨huS, hlast⟩ := Finset.mem_filter.mp hu
        obtain ⟨hu1, hsum⟩ := mem_natPartitionFinset_iff.mp huS
        rw [Fin.sum_univ_castSucc, hlast] at hsum
        exact mem_natPartitionFinset_iff.mpr ⟨fun i ↦ hu1 i.castSucc, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ hEq
        have hl₁ := (Finset.mem_filter.mp hu₁).2
        have hl₂ := (Finset.mem_filter.mp hu₂).2
        ext i
        by_cases hi : i = Fin.last (k + 1)
        · subst hi; rw [hl₁, hl₂]
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          exact congrFun hEq j
      · intro w hw
        obtain ⟨hw1, hwsum⟩ := mem_natPartitionFinset_iff.mp hw
        refine ⟨Fin.snoc w 1, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_natPartitionFinset_iff]
          refine ⟨⟨fun i ↦ ?_, ?_⟩, by simp⟩
          · by_cases hi : i = Fin.last (k + 1)
            · subst hi; simp
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
              simpa using hw1 j
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            omega
        · ext j; simp
    have hcard₂ : S₂.card = (natPartitionFinset N (k + 2)).card := by
      let decLast : (Fin (k + 2) → ℕ) → Fin (k + 2) → ℕ :=
        fun u i ↦ if i = Fin.last (k + 1) then u i - 1 else u i
      let incLast : (Fin (k + 2) → ℕ) → Fin (k + 2) → ℕ :=
        fun w i ↦ if i = Fin.last (k + 1) then w i + 1 else w i
      refine Finset.card_bij (fun u _ ↦ decLast u) ?_ ?_ ?_
      · intro u hu
        obtain ⟨huS, hlast⟩ := Finset.mem_filter.mp hu
        obtain ⟨hu1, hsum⟩ := mem_natPartitionFinset_iff.mp huS
        rw [mem_natPartitionFinset_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp [decLast]
          split_ifs with hi
          · subst hi; omega
          · exact hu1 i
        · have hsum_dec : ∑ i : Fin (k + 2), decLast u i + 1 = ∑ i : Fin (k + 2), u i := by
            conv_lhs => rw [Fin.sum_univ_castSucc]
            conv_rhs => rw [Fin.sum_univ_castSucc]
            have hprefix : ∑ i : Fin (k + 1), decLast u i.castSucc =
                ∑ i : Fin (k + 1), u i.castSucc := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [decLast, Fin.castSucc_ne_last]
            rw [hprefix]
            simp only [decLast, ↓reduceIte]
            omega
          omega
      · intro u₁ hu₁ u₂ hu₂ hEq
        have hl₁ := (Finset.mem_filter.mp hu₁).2
        have hl₂ := (Finset.mem_filter.mp hu₂).2
        ext i
        have hi := congrFun hEq i
        dsimp [decLast] at hi
        by_cases hlast : i = Fin.last (k + 1)
        · subst hlast
          simp only [↓reduceIte] at hi
          omega
        · simpa [hlast] using hi
      · intro w hw
        obtain ⟨hw1, hwsum⟩ := mem_natPartitionFinset_iff.mp hw
        refine ⟨incLast w, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_natPartitionFinset_iff]
          refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
          · dsimp [incLast]
            split_ifs with hi
            · have := hw1 i; omega
            · exact hw1 i
          · rw [Fin.sum_univ_castSucc]
            have hprefix : ∑ i : Fin (k + 1), incLast w i.castSucc =
                ∑ i : Fin (k + 1), w i.castSucc := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [incLast, Fin.castSucc_ne_last]
            rw [Fin.sum_univ_castSucc] at hwsum
            rw [hprefix]
            simp only [incLast, ↓reduceIte]
            omega
          · simp only [incLast, ↓reduceIte]
            have := hw1 (Fin.last (k + 1))
            omega
        · ext i
          dsimp [decLast, incLast]
          split_ifs <;> omega
    change S.card = (N + 1).choose (k + 2)
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂,
      card_natPartitionFinset_eq_choose N (k + 1) (by omega),
      card_natPartitionFinset_eq_choose N (k + 2) (by omega),
      Nat.choose_succ_succ]

/-- Closed-form stars-and-bars identity: for $y \ge 0$ and $l \ge 1$,
$\omega(y, l) = \binom{\lfloor y \rfloor}{l}$. -/
theorem orderedPartitionCount_eq_choose {y : ℝ} (hy : 0 ≤ y) {l : ℕ} (hl : 1 ≤ l) :
    orderedPartitionCount y l = (Nat.floor y).choose l := by
  have hfin : orderedPartitionFinset y l = natPartitionFinset (Nat.floor y) l := by
    ext u
    rw [mem_orderedPartitionFinset_iff, mem_natPartitionFinset_iff, Nat.le_floor_iff hy]
  rw [orderedPartitionCount, hfin, card_natPartitionFinset_eq_choose (Nat.floor y) l hl]

/-! ### 4. Section 4 Partition Bound (Lemma 4.4) Refutation and Repaired Bound -/

/-- Counterexample refuting the unshifted Section 4 Partition Bound (compiled Lemma 4.4) at
`(x, l) = (2, 2)`: `collatzLevelCount 2 2 = 0`, whereas
`orderedPartitionCount (1/3 * logb 4 2 + 2 * (1 + 1/3 * logb 4 3)) 2 ≥ 1`. -/
theorem lemma_4_3_counterexample :
    collatzLevelCount 2 2 <
      orderedPartitionCount
        ((1 / 3 : ℝ) * Real.logb 4 2 + 2 * (1 + (1 / 3 : ℝ) * Real.logb 4 3)) 2 := by
  have hpi : collatzLevelCount 2 2 = 0 := by
    classical
    rw [collatzLevelCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hfl : Nat.floor (2 : ℝ) = 2 := Nat.floor_natCast 2
    rw [hfl] at hn
    obtain ⟨hn1, hn2⟩ := hn
    interval_cases n
    · simp
    · intro ⟨hcol, _⟩
      exact absurd hcol.odd (by decide)
  have hy2 :
      (2 : ℝ) ≤ (1 / 3 : ℝ) * Real.logb 4 2 + 2 * (1 + (1 / 3 : ℝ) * Real.logb 4 3) := by
    have hlog2 : 0 ≤ Real.logb 4 2 := Real.logb_nonneg (by norm_num) (by norm_num)
    have hlog3 : 0 ≤ Real.logb 4 3 := Real.logb_nonneg (by norm_num) (by norm_num)
    linarith
  have homega : 1 ≤ orderedPartitionCount
      ((1 / 3 : ℝ) * Real.logb 4 2 + 2 * (1 + (1 / 3 : ℝ) * Real.logb 4 3)) 2 := by
    rw [orderedPartitionCount_eq_choose (by linarith) (by omega)]
    have h2fl : 2 ≤ Nat.floor
        ((1 / 3 : ℝ) * Real.logb 4 2 + 2 * (1 + (1 / 3 : ℝ) * Real.logb 4 3)) :=
      (Nat.le_floor_iff (by linarith)).mpr hy2
    have hch := Nat.choose_le_choose 2 h2fl
    simpa using hch
  omega

/-- For **every** $x \in \mathbb{R}$, the unshifted Section 4 Partition Bound (compiled Lemma 4.4)
fails for sufficiently large $l$. -/
theorem lemma_4_3_counterexample_forall (x : ℝ) :
    ∃ l : ℕ, 1 ≤ l ∧
      collatzLevelCount x l <
        orderedPartitionCount
          ((1 / 3 : ℝ) * Real.logb 4 x + (l : ℝ) * (1 + (1 / 3 : ℝ) * Real.logb 4 3)) l := by
  classical
  let S := (Finset.Icc 1 (Nat.floor x)).image collatzLevel
  let L₁ := S.sup id + 1
  have hlog3 : 0 < Real.logb 4 3 := Real.logb_pos (by norm_num) (by norm_num)
  obtain ⟨L₂, hL₂⟩ :=
    exists_nat_gt (-(1 / 3 : ℝ) * Real.logb 4 x / ((1 / 3 : ℝ) * Real.logb 4 3))
  let l := max 1 (max L₁ L₂)
  refine ⟨l, le_max_left _ _, ?_⟩
  have hpi : collatzLevelCount x l = 0 := by
    rw [collatzLevelCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn ⟨_, hlvl⟩
    have hmem : collatzLevel n ∈ S := Finset.mem_image_of_mem _ hn
    have hle : collatzLevel n ≤ S.sup id := Finset.le_sup (f := id) hmem
    have hl_ge : L₁ ≤ l := le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp [L₁] at hl_ge
    omega
  have hy_ge_l : (l : ℝ) ≤
      (1 / 3 : ℝ) * Real.logb 4 x + (l : ℝ) * (1 + (1 / 3 : ℝ) * Real.logb 4 3) := by
    have hl_ge2 : (L₂ : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    have hpos3 : (0 : ℝ) < (1 / 3 : ℝ) * Real.logb 4 3 := by linarith
    have hmul : -(1 / 3 : ℝ) * Real.logb 4 x < (L₂ : ℝ) * ((1 / 3 : ℝ) * Real.logb 4 3) :=
      (div_lt_iff₀ hpos3).mp hL₂
    have hmul' : -(1 / 3 : ℝ) * Real.logb 4 x ≤ (l : ℝ) * ((1 / 3 : ℝ) * Real.logb 4 3) :=
      le_trans (le_of_lt hmul) (mul_le_mul_of_nonneg_right hl_ge2 (le_of_lt hpos3))
    linarith
  have homega : 1 ≤ orderedPartitionCount
      ((1 / 3 : ℝ) * Real.logb 4 x + (l : ℝ) * (1 + (1 / 3 : ℝ) * Real.logb 4 3)) l := by
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_max_left 1 (max L₁ L₂)
    rw [orderedPartitionCount_eq_choose (by linarith) (le_max_left _ _)]
    have hfl : l ≤ Nat.floor
        ((1 / 3 : ℝ) * Real.logb 4 x + (l : ℝ) * (1 + (1 / 3 : ℝ) * Real.logb 4 3)) :=
      (Nat.le_floor_iff (by linarith)).mpr hy_ge_l
    simpa using Nat.choose_le_choose l hfl
  omega

/-- Negated universal statement for Section 4's unshifted Partition Bound (compiled Lemma 4.4)
over $x > 0$ and $l \ge 1$. -/
theorem not_unshifted_partition_bound :
    ¬ (∀ x : ℝ, 0 < x → ∀ l : ℕ, 1 ≤ l →
      orderedPartitionCount
        ((1 / 3 : ℝ) * Real.logb 4 x + (l : ℝ) * (1 + (1 / 3 : ℝ) * Real.logb 4 3)) l ≤
      collatzLevelCount x l) := by
  intro h
  have hle := h 2 (by norm_num) 2 (by omega)
  exact absurd lemma_4_3_counterexample (not_lt.mpr hle)

/-- **Repaired Section 4 Partition Bound**: for every $x \ge 1$ and $l \ge 1$,
$$2^{l - 1} \cdot \omega\left(\frac{1}{3}\log_4 x + \frac{l}{3}\log_4 3,\, l\right)
\le \pi(x, l).$$ -/
theorem collatzLevelCount_ge_repaired_partition_bound {x : ℝ} (hx : 1 ≤ x) {l : ℕ} (hl : 1 ≤ l) :
    2 ^ (l - 1) *
        orderedPartitionCount ((1 / 3 : ℝ) * Real.logb 4 x + (l : ℝ) / 3 * Real.logb 4 3) l ≤
      collatzLevelCount x l := by
  classical
  let y := (1 / 3 : ℝ) * Real.logb 4 x + (l : ℝ) / 3 * Real.logb 4 3
  let dom := (orderedPartitionFinset y l) ×ˢ (Finset.univ : Finset (Fin (l - 1) → Bool))
  let img := dom.image fun p ↦ primaryCongruenceB (branchSol p.1 p.2)
  have hinj : Set.InjOn (fun p : (Fin l → ℕ) × (Fin (l - 1) → Bool) ↦
      primaryCongruenceB (branchSol p.1 p.2)) dom := by
    intro p₁ hp₁ p₂ hp₂ hEq
    simp only [dom, Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp₁ hp₂
    have hu₁ := (mem_orderedPartitionFinset_iff.mp hp₁.1).1
    have hu₂ := (mem_orderedPartitionFinset_iff.mp hp₂.1).1
    obtain ⟨huEq, hεEq⟩ := primaryCongruenceB_branchSol_inj hl hu₁ hu₂ hEq
    exact Prod.ext huEq hεEq
  have hcard_dom : dom.card = 2 ^ (l - 1) * orderedPartitionCount y l := by
    simp [dom, orderedPartitionCount, Finset.card_product, mul_comm]
  have hcard_img : img.card = 2 ^ (l - 1) * orderedPartitionCount y l := by
    rw [Finset.card_image_of_injOn hinj, hcard_dom]
  rw [← hcard_img]
  refine card_le_collatzLevelCount (by linarith) fun n hn ↦ ?_
  rcases Finset.mem_image.mp hn with ⟨⟨u, ε⟩, hp, rfl⟩
  simp only [dom, Finset.mem_product, Finset.mem_univ, and_true] at hp
  obtain ⟨hu1, hsum_le⟩ := mem_orderedPartitionFinset_iff.mp hp
  have hsol := isPrimaryCongruenceSol_branchSol hl hu1 ε
  have hv0 := two_lt_branchSol_zero hl u ε
  obtain ⟨_, hcol, _, hlvl, _⟩ :=
    collatzNumber_of_isPrimaryCongruenceSol hl (branchSol u ε) hsol hv0
  refine ⟨?_, hcol, hlvl⟩
  have hB_lt := primaryCongruenceB_lt_real hl hsol
  have hsum_v : ∑ i : Fin l, branchSol u ε i ≤ 6 * ∑ i : Fin l, u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ branchSol_le_six_mul hu1 ε i
  have hpow2 : (2 : ℝ) ^ (∑ i : Fin l, branchSol u ε i) ≤ (4 : ℝ) ^ (3 * ∑ i : Fin l, u i) := by
    calc (2 : ℝ) ^ (∑ i : Fin l, branchSol u ε i)
        ≤ (2 : ℝ) ^ (6 * ∑ i : Fin l, u i) :=
          pow_le_pow_right₀ (by norm_num) hsum_v
      _ = ((2 : ℝ) ^ 6) ^ (∑ i : Fin l, u i) := by rw [pow_mul]
      _ = ((4 : ℝ) ^ 3) ^ (∑ i : Fin l, u i) := by norm_num
      _ = (4 : ℝ) ^ (3 * ∑ i : Fin l, u i) := by rw [← pow_mul]
  have hexp_le :
      (3 : ℝ) * ∑ i : Fin l, (u i : ℝ) ≤ Real.logb 4 x + (l : ℝ) * Real.logb 4 3 := by
    have hsum_r : ∑ i : Fin l, (u i : ℝ) ≤ y := by exact_mod_cast hsum_le
    dsimp [y] at hsum_r
    linarith
  have hrpow_le : (4 : ℝ) ^ (3 * ∑ i : Fin l, u i) ≤ x * (3 : ℝ) ^ l := by
    calc (4 : ℝ) ^ (3 * ∑ i : Fin l, u i)
        = (4 : ℝ) ^ ((3 : ℝ) * ∑ i : Fin l, (u i : ℝ)) := by norm_cast
      _ ≤ (4 : ℝ) ^ (Real.logb 4 x + (l : ℝ) * Real.logb 4 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (4 : ℝ) ^ Real.logb 4 x * (4 : ℝ) ^ ((l : ℝ) * Real.logb 4 3) :=
          Real.rpow_add (by norm_num) _ _
      _ = (4 : ℝ) ^ Real.logb 4 x * ((4 : ℝ) ^ Real.logb 4 3) ^ (l : ℝ) := by
          rw [mul_comm (l : ℝ), Real.rpow_mul (by norm_num)]
      _ = x * (3 : ℝ) ^ (l : ℝ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
            Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
      _ = x * (3 : ℝ) ^ l := by norm_cast
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
  have hdiv_le : (2 : ℝ) ^ (∑ i : Fin l, branchSol u ε i) / (3 : ℝ) ^ l ≤ x := by
    rw [div_le_iff₀ h3pos]
    exact le_trans hpow2 hrpow_le
  exact le_trans (le_of_lt hB_lt) hdiv_le

end Papers.arxiv_2512_13760

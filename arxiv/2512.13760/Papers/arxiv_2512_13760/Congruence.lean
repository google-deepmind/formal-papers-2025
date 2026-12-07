module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Counting the Collatz
   numbers", arXiv:2512.13760 (v2), https://arxiv.org/abs/2512.13760. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_13760.Definitions
public import Mathlib.Data.Int.ModEq

/-!
# The $(2,3)$-Primary Congruence Equation

This module formalizes Section 2 of Chunlei Liu, *Counting the Collatz numbers*
(`arXiv:2512.13760v2`):

1. **The $(2,3)$-primary congruence equation of level $l$**: `primaryCongruenceLHS`,
   `primaryCongruenceRHS`, `IsPrimaryCongruenceSol`, and `primaryCongruenceB` ($B(v_1,\dots,v_l)$),
   together with exact bridges to `Nat.collatzExponentSum` and `Nat.collatzAffineOffset` from
   `PaperLib.NumberTheory.Collatz.Accelerated`.
2. **Bijection between prime-to-3 Collatz numbers and congruence solutions**: forward encoding
   (Section 2, first lemma), backward decoding (Section 2, second lemma), and injectivity of
   $B$ on solutions with $v_1 > 2$.

All results in this module are proved unconditionally under standard Lean axioms (zero `sorry`).

## Main declarations

- `primaryCongruenceLHS`, `primaryCongruenceRHS`, `IsPrimaryCongruenceSol`,
  `primaryCongruenceB`, `three_pow_mul_primaryCongruenceB_add_RHS_eq_LHS`,
  `one_le_primaryCongruenceB`, `coprime_primaryCongruenceB_three`, `primaryCongruenceB_lt_real`.
- `isPrimaryCongruenceSol_of_collatzNumber`, `collatzNumber_of_isPrimaryCongruenceSol`,
  `primaryCongruenceB_injOn`.

## Source correspondence

- `collaz.tex` (`arXiv:2512.13760v2`):
  - Section 2 definitions and both lemmas linking prime-to-3 Collatz numbers of level $l$ to
    solutions $(v_1, \dots, v_l)$ of the $(2,3)$-primary congruence equation of level $l$ with
    $v_1 > 2$, plus the injectivity remark following the second lemma.

## Formalization Notes

None for Section 2 (variables of the $(2,3)$-primary congruence equation are positive integers
$\ge 1$, matching $(\mathbb{N} + 1)^l$ in Section 4).
-/

@[expose] public section

namespace Papers.arxiv_2512_13760

/-! ### 1. The $(2,3)$-Primary Congruence Equation and $B(v_1, \dots, v_l)$ -/

/-- Left-hand side $2^{x_1 + \dots + x_l}$ of the $(2,3)$-primary congruence equation. -/
def primaryCongruenceLHS {l : ℕ} (v : Fin l → ℕ) : ℕ :=
  2 ^ (∑ i : Fin l, v i)

/-- Right-hand side $\sum_{j=0}^{l-1} 3^j 2^{x_{j+2} + \dots + x_l}$ of the $(2,3)$-primary
congruence equation. -/
def primaryCongruenceRHS {l : ℕ} (v : Fin l → ℕ) : ℕ :=
  ∑ j ∈ Finset.range l, 3 ^ j * 2 ^ (∑ i : Fin l, if j + 1 ≤ i.1 then v i else 0)

/-- Definitional unfolding of `primaryCongruenceLHS`. -/
lemma primaryCongruenceLHS_def {l : ℕ} (v : Fin l → ℕ) :
    primaryCongruenceLHS v = 2 ^ (∑ i : Fin l, v i) :=
  rfl

/-- Definitional unfolding of `primaryCongruenceRHS`. -/
lemma primaryCongruenceRHS_def {l : ℕ} (v : Fin l → ℕ) :
    primaryCongruenceRHS v =
      ∑ j ∈ Finset.range l, 3 ^ j * 2 ^ (∑ i : Fin l, if j + 1 ≤ i.1 then v i else 0) :=
  rfl

/-- At level `0`, `primaryCongruenceLHS` equals `1`. -/
@[simp, grind =]
theorem primaryCongruenceLHS_zero (v : Fin 0 → ℕ) : primaryCongruenceLHS v = 1 := by
  simp [primaryCongruenceLHS_def]

/-- At level `0`, `primaryCongruenceRHS` equals `0`. -/
@[simp, grind =]
theorem primaryCongruenceRHS_zero (v : Fin 0 → ℕ) : primaryCongruenceRHS v = 0 := by
  simp [primaryCongruenceRHS_def]

/-- Level-one evaluation of `primaryCongruenceLHS`. -/
theorem primaryCongruenceLHS_one (v : Fin 1 → ℕ) : primaryCongruenceLHS v = 2 ^ v 0 := by
  simp [primaryCongruenceLHS_def]

/-- Level-one evaluation of `primaryCongruenceRHS`. -/
theorem primaryCongruenceRHS_one (v : Fin 1 → ℕ) : primaryCongruenceRHS v = 1 := by
  simp [primaryCongruenceRHS_def]

/-- One-step recurrence for `primaryCongruenceLHS` when appending `v (Fin.last k)`. -/
theorem primaryCongruenceLHS_succ {k : ℕ} (v : Fin (k + 1) → ℕ) :
    primaryCongruenceLHS v =
      2 ^ v (Fin.last k) * primaryCongruenceLHS (fun i : Fin k ↦ v i.castSucc) := by
  rw [primaryCongruenceLHS_def, primaryCongruenceLHS_def, Fin.sum_univ_castSucc, pow_add, mul_comm]

/-- One-step recurrence for `primaryCongruenceRHS` when appending `v (Fin.last k)`. -/
theorem primaryCongruenceRHS_succ {k : ℕ} (v : Fin (k + 1) → ℕ) :
    primaryCongruenceRHS v =
      2 ^ v (Fin.last k) * primaryCongruenceRHS (fun i : Fin k ↦ v i.castSucc) + 3 ^ k := by
  rw [primaryCongruenceRHS_def, Finset.sum_range_succ, primaryCongruenceRHS_def, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hsum : (∑ i : Fin (k + 1), if j + 1 ≤ i.1 then v i else 0) =
        (∑ i : Fin k, if j + 1 ≤ i.1 then v i.castSucc else 0) + v (Fin.last k) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last, hjk]
    rw [hsum, pow_add]
    ring
  · have hsum0 : (∑ i : Fin (k + 1), if k + 1 ≤ i.1 then v i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i.1 < k + 1 := i.isLt
      simp [show ¬ (k + 1 ≤ i.1) by omega]
    rw [hsum0, pow_zero, mul_one]

/-- Positive-integer solution of the $(2,3)$-primary congruence equation of level $l$:
$2^{v_1 + \dots + v_l} \equiv \sum_{j=0}^{l-1} 3^j 2^{v_{j+2}+\dots+v_l} \pmod{3^l}$ and
$2^{v_1 + \dots + v_l} \not\equiv \sum_{j=0}^{l-1} 3^j 2^{v_{j+2}+\dots+v_l} \pmod{3^{l+1}}$. -/
def IsPrimaryCongruenceSol {l : ℕ} (v : Fin l → ℕ) : Prop :=
  (∀ i : Fin l, 1 ≤ v i) ∧
    (primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ l] ∧
    ¬ ((primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ (l + 1)])

/-- Definitional unfolding of `IsPrimaryCongruenceSol`. -/
lemma isPrimaryCongruenceSol_def {l : ℕ} (v : Fin l → ℕ) :
    IsPrimaryCongruenceSol v =
      ((∀ i : Fin l, 1 ≤ v i) ∧
        (primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ l] ∧
        ¬ ((primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ (l + 1)])) :=
  rfl

/-- Characterization of `IsPrimaryCongruenceSol`. -/
@[simp, grind =]
theorem isPrimaryCongruenceSol_iff {l : ℕ} (v : Fin l → ℕ) :
    IsPrimaryCongruenceSol v ↔
      (∀ i : Fin l, 1 ≤ v i) ∧
        (primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ l] ∧
        ¬ ((primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ (l + 1)]) :=
  Iff.rfl

/-- Associated Collatz value $B(v_1, \dots, v_l) = 3^{-l}(2^{\sum v_i} - \sum 3^j 2^{\dots})$. -/
def primaryCongruenceB {l : ℕ} (v : Fin l → ℕ) : ℕ :=
  (primaryCongruenceLHS v - primaryCongruenceRHS v) / 3 ^ l

/-- Definitional unfolding of `primaryCongruenceB`. -/
lemma primaryCongruenceB_def {l : ℕ} (v : Fin l → ℕ) :
    primaryCongruenceB v = (primaryCongruenceLHS v - primaryCongruenceRHS v) / 3 ^ l :=
  rfl

/-- For any positive tuple satisfying the $\bmod\, 3^l$ congruence,
`primaryCongruenceRHS v + 3 ^ l ≤ primaryCongruenceLHS v`. -/
theorem primaryCongruenceRHS_add_pow_le_LHS :
    ∀ {l : ℕ} (v : Fin l → ℕ),
      (∀ i : Fin l, 1 ≤ v i) →
      (primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ l] →
        primaryCongruenceRHS v + 3 ^ l ≤ primaryCongruenceLHS v
  | 0, v, _, _ => by
    simp [primaryCongruenceLHS_zero, primaryCongruenceRHS_zero]
  | k + 1, v, hv, hmod => by
    let v' : Fin k → ℕ := fun i ↦ v i.castSucc
    have hv' : ∀ i : Fin k, 1 ≤ v' i := fun i ↦ hv i.castSucc
    have hlast : 1 ≤ v (Fin.last k) := hv (Fin.last k)
    have hEq : (primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v =
        (2 : ℤ) ^ v (Fin.last k) * ((primaryCongruenceLHS v' : ℤ) - primaryCongruenceRHS v') -
          (3 : ℤ) ^ k := by
      rw [primaryCongruenceLHS_succ, primaryCongruenceRHS_succ]
      push_cast
      ring
    have hdvd : (3 : ℤ) ^ (k + 1) ∣ (primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v :=
      Int.modEq_iff_dvd.mp hmod.symm
    have hdvd_k : (3 : ℤ) ^ k ∣
        (2 : ℤ) ^ v (Fin.last k) * ((primaryCongruenceLHS v' : ℤ) - primaryCongruenceRHS v') := by
      have hk1 : (3 : ℤ) ^ k ∣ (3 : ℤ) ^ (k + 1) := pow_dvd_pow (3 : ℤ) (Nat.le_succ k)
      have hsub := hk1.trans hdvd
      rw [hEq] at hsub
      have hadd := dvd_add hsub (dvd_refl ((3 : ℤ) ^ k))
      simpa using hadd
    have hcop : IsCoprime ((2 : ℤ) ^ v (Fin.last k)) ((3 : ℤ) ^ k) :=
      ((by decide : Nat.Coprime 2 3).pow (v (Fin.last k)) k).isCoprime
    have hdvd' : (3 : ℤ) ^ k ∣ (primaryCongruenceLHS v' : ℤ) - primaryCongruenceRHS v' :=
      hcop.symm.dvd_of_dvd_mul_left hdvd_k
    have hmod' : (primaryCongruenceLHS v' : ℤ) ≡ (primaryCongruenceRHS v' : ℤ) [ZMOD (3 : ℤ) ^ k] :=
      (Int.modEq_iff_dvd.mpr hdvd').symm
    have ih := primaryCongruenceRHS_add_pow_le_LHS v' hv' hmod'
    have h2 : 2 ≤ 2 ^ v (Fin.last k) := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ v (Fin.last k) := Nat.pow_le_pow_right (by omega) hlast
    have hpos_diff : 1 ≤ (primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v := by
      rw [hEq]
      have ihz : (primaryCongruenceRHS v' : ℤ) + (3 : ℤ) ^ k ≤ primaryCongruenceLHS v' := by
        exact_mod_cast ih
      have h2z : (2 : ℤ) ≤ (2 : ℤ) ^ v (Fin.last k) := by exact_mod_cast h2
      have h3pos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
      nlinarith
    have hdvd_nat :
        3 ^ (k + 1) ∣ Int.toNat ((primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v) := by
      obtain ⟨t, ht⟩ := hdvd
      have ht_nonneg : 0 ≤ t := by
        nlinarith [show (0 : ℤ) < (3 : ℤ) ^ (k + 1) by positivity]
      refine ⟨t.toNat, ?_⟩
      have hnonneg : 0 ≤ (primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v := by omega
      zify [Int.toNat_of_nonneg hnonneg, Int.toNat_of_nonneg ht_nonneg]
      exact ht
    have hle_diff :
        3 ^ (k + 1) ≤ Int.toNat ((primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v) :=
      Nat.le_of_dvd (by omega) hdvd_nat
    omega

/-- Exact clearing identity for `primaryCongruenceB` on a positive $\bmod\, 3^l$ solution. -/
theorem three_pow_mul_primaryCongruenceB_add_RHS_eq_LHS {l : ℕ} {v : Fin l → ℕ}
    (hv : ∀ i : Fin l, 1 ≤ v i)
    (hmod : (primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ l]) :
    3 ^ l * primaryCongruenceB v + primaryCongruenceRHS v = primaryCongruenceLHS v := by
  have hdvd_z : (3 : ℤ) ^ l ∣ (primaryCongruenceLHS v : ℤ) - primaryCongruenceRHS v :=
    Int.modEq_iff_dvd.mp hmod.symm
  have hle : primaryCongruenceRHS v + 3 ^ l ≤ primaryCongruenceLHS v :=
    primaryCongruenceRHS_add_pow_le_LHS v hv hmod
  have hle' : primaryCongruenceRHS v ≤ primaryCongruenceLHS v := le_trans (Nat.le_add_right _ _) hle
  have hdvd_n : 3 ^ l ∣ primaryCongruenceLHS v - primaryCongruenceRHS v := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub hle', Nat.cast_pow]
    exact_mod_cast hdvd_z
  rw [primaryCongruenceB_def, Nat.mul_div_cancel' hdvd_n]
  omega

/-- On any solution of the $(2,3)$-primary congruence equation, `primaryCongruenceB v` is at least
`1`. -/
theorem one_le_primaryCongruenceB {l : ℕ} {v : Fin l → ℕ} (hsol : IsPrimaryCongruenceSol v) :
    1 ≤ primaryCongruenceB v := by
  have hle := primaryCongruenceRHS_add_pow_le_LHS v hsol.1 hsol.2.1
  have hmul := three_pow_mul_primaryCongruenceB_add_RHS_eq_LHS hsol.1 hsol.2.1
  have h3pos : 0 < 3 ^ l := by positivity
  nlinarith

/-- On any solution of the $(2,3)$-primary congruence equation, `primaryCongruenceB v` is coprime
to `3`. -/
theorem coprime_primaryCongruenceB_three {l : ℕ} {v : Fin l → ℕ}
    (hsol : IsPrimaryCongruenceSol v) : Nat.Coprime (primaryCongruenceB v) 3 := by
  rw [Nat.coprime_comm]
  refine (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun hdvd ↦ hsol.2.2 ?_
  rw [Int.modEq_iff_dvd]
  have hmul := three_pow_mul_primaryCongruenceB_add_RHS_eq_LHS hsol.1 hsol.2.1
  have hsub : (primaryCongruenceRHS v : ℤ) - primaryCongruenceLHS v =
      -((3 : ℤ) ^ l * primaryCongruenceB v) := by
    have hz : (3 : ℤ) ^ l * primaryCongruenceB v + primaryCongruenceRHS v =
        primaryCongruenceLHS v := by exact_mod_cast hmul
    linarith
  rw [hsub]
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨-(m : ℤ), ?_⟩
  rw [hm]
  push_cast
  rw [pow_succ']
  ring

/-- Real upper bound $B(v_1, \dots, v_l) < 3^{-l} 2^{v_1 + \dots + v_l}$ for $l \ge 1$. -/
theorem primaryCongruenceB_lt_real {l : ℕ} (hl : 1 ≤ l) {v : Fin l → ℕ}
    (hsol : IsPrimaryCongruenceSol v) :
    (primaryCongruenceB v : ℝ) < (2 : ℝ) ^ (∑ i : Fin l, v i) / (3 : ℝ) ^ l := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
  rw [lt_div_iff₀ h3pos, mul_comm]
  have hmul : (3 : ℝ) ^ l * primaryCongruenceB v + primaryCongruenceRHS v =
      (2 : ℝ) ^ (∑ i : Fin l, v i) := by
    have h := three_pow_mul_primaryCongruenceB_add_RHS_eq_LHS hsol.1 hsol.2.1
    rw [primaryCongruenceLHS_def] at h
    exact_mod_cast h
  have hrhs_pos : (1 : ℕ) ≤ primaryCongruenceRHS v := by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [primaryCongruenceRHS_succ]
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    omega
  have hrhs_pos_r : (0 : ℝ) < primaryCongruenceRHS v := by exact_mod_cast hrhs_pos
  linarith

/-! ### 2. Bridge with `Nat.collatzAffineOffset` and Section 2 Lemmas -/

private def revExtend (l : ℕ) (v : Fin l → ℕ) (m : ℕ) : ℕ :=
  if h : m < l then v ⟨l - 1 - m, by omega⟩ else 0

private lemma collatzExponentSum_revExtend :
    ∀ (l : ℕ) (v : Fin l → ℕ),
      Nat.collatzExponentSum (revExtend l v) l = ∑ i : Fin l, v i
  | 0, _ => by simp
  | k + 1, v => by
    rw [Nat.collatzExponentSum_succ, Fin.sum_univ_succ]
    have hlast : revExtend (k + 1) v k = v 0 := by
      simp [revExtend]
    have hprefix : Nat.collatzExponentSum (revExtend (k + 1) v) k =
        Nat.collatzExponentSum (revExtend k (fun i : Fin k ↦ v i.succ)) k := by
      refine Nat.collatzExponentSum_congr fun i hi ↦ ?_
      simp only [revExtend, hi, show i < k + 1 by omega, ↓reduceDIte]
      congr 1
      ext
      simp only [Fin.val_succ]
      omega
    rw [hlast, hprefix, collatzExponentSum_revExtend k (fun i : Fin k ↦ v i.succ)]
    ring

private lemma collatzAffineOffset_revExtend (l : ℕ) (v : Fin l → ℕ) :
    Nat.collatzAffineOffset (revExtend l v) l = primaryCongruenceRHS v := by
  rw [Nat.collatzAffineOffset_def, primaryCongruenceRHS_def]
  refine Finset.sum_bij (fun j _ ↦ l - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro b hb
    rw [Finset.mem_range] at hb
    exact ⟨l - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    congr 2
    rw [Nat.collatzExponentSum_def, ← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ ⟨l - 1 - m, by omega⟩) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro m₁ hm₁ m₂ hm₂ hEq
      rw [Finset.mem_range] at hm₁ hm₂
      have := congrArg Fin.val hEq
      dsimp at this
      omega
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨l - 1 - i.1, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      dsimp
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      have hml : m < l := by omega
      simp [revExtend, hml]

/-- **Section 2, First Lemma**: Let $n > 1$ be a Collatz number prime to $3$ of level $l$, and set
$v_m = \mathrm{ord}_2(3 S^{l - m}(n) + 1)$ for $m = 1, \dots, l$. Then $l \ge 1$, $v_1 > 2$,
$(v_1, \dots, v_l)$ solves the $(2,3)$-primary congruence equation of level $l$, and
$B(v_1, \dots, v_l) = n$. -/
theorem isPrimaryCongruenceSol_of_collatzNumber {n : ℕ} (hn1 : 1 < n)
    (hcol : IsCollatzNumber n) (hcop : Nat.Coprime n 3) :
    ∃ (hl : 1 ≤ collatzLevel n),
      let v : Fin (collatzLevel n) → ℕ :=
        fun m ↦ multiplicity 2 (3 * Nat.collatzSyracuseStep^[collatzLevel n - 1 - m.1] n + 1)
      2 < v ⟨0, hl⟩ ∧ IsPrimaryCongruenceSol v ∧ primaryCongruenceB v = n := by
  have hl : 1 ≤ collatzLevel n := one_le_collatzLevel_of_one_lt hcol hn1
  refine ⟨hl, ?_⟩
  let l := collatzLevel n
  let v : Fin l → ℕ :=
    fun m ↦ multiplicity 2 (3 * Nat.collatzSyracuseStep^[l - 1 - m.1] n + 1)
  have hv_code : ∀ m < l, revExtend l v m = Nat.collatzExponentCode n m := by
    intro m hm
    simp [revExtend, hm, v, Nat.collatzExponentCode_def, show l - 1 - (l - 1 - m) = m by omega]
  have hsum : ∑ i : Fin l, v i = Nat.collatzExponentSum (Nat.collatzExponentCode n) l := by
    rw [← collatzExponentSum_revExtend l v]
    exact Nat.collatzExponentSum_congr hv_code
  have hRHS : primaryCongruenceRHS v = Nat.collatzAffineOffset (Nat.collatzExponentCode n) l := by
    rw [← collatzAffineOffset_revExtend l v]
    exact Nat.collatzAffineOffset_congr fun i hi ↦ hv_code i (by omega)
  have horbit := Nat.two_pow_mul_iterate_collatzSyracuseStep_eq n l
  rw [iterate_collatzLevel hcol, mul_one] at horbit
  have hLHS : primaryCongruenceLHS v = 3 ^ l * n + primaryCongruenceRHS v := by
    rw [primaryCongruenceLHS_def, hsum, hRHS, horbit]
  have hv0 : 2 < v ⟨0, hl⟩ := by
    let k := Nat.collatzSyracuseStep^[l - 1] n
    have hk_odd : Odd k := Nat.odd_iterate_collatzSyracuseStep hcol.odd (l - 1)
    have hk_ne1 : k ≠ 1 := lt_collatzLevel_ne_one (by omega)
    have hk_pos : 0 < k := by obtain ⟨t, ht⟩ := hk_odd; omega
    have hk_ge3 : 3 ≤ k := by obtain ⟨t, ht⟩ := hk_odd; omega
    have hSk : Nat.collatzSyracuseStep k = 1 := by
      dsimp [k]
      rw [← Function.iterate_succ_apply' Nat.collatzSyracuseStep,
        show (l - 1).succ = l by omega]
      exact iterate_collatzLevel hcol
    have hpow : 2 ^ v ⟨0, hl⟩ = 3 * k + 1 := by
      have hmul := Nat.two_pow_mul_collatzSyracuseStep k
      rw [hSk, mul_one] at hmul
      simpa [v, l] using hmul
    have hpow_gt : 2 ^ 2 < 2 ^ v ⟨0, hl⟩ := by omega
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_gt
  have hv_ge1 : ∀ i : Fin l, 1 ≤ v i := fun i ↦
    Nat.one_le_collatzExponentCode hcol.odd (l - 1 - i.1)
  have hmod : (primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ) [ZMOD (3 : ℤ) ^ l] := by
    rw [Int.modEq_iff_dvd, hLHS]
    push_cast
    exact ⟨-(n : ℤ), by ring⟩
  have hnot : ¬ ((primaryCongruenceLHS v : ℤ) ≡ (primaryCongruenceRHS v : ℤ)
      [ZMOD (3 : ℤ) ^ (l + 1)]) := by
    rw [Int.modEq_iff_dvd, hLHS]
    intro hdvd
    have h3l1 : (3 : ℤ) ^ (l + 1) ∣ -(3 ^ l * (n : ℤ)) := by
      convert hdvd using 1
      push_cast
      ring
    have h3l1' : (3 : ℤ) ^ l * 3 ∣ (3 : ℤ) ^ l * (n : ℤ) := by
      rw [← pow_succ]
      exact dvd_neg.mp h3l1
    have h3dvd : (3 : ℤ) ∣ (n : ℤ) :=
      (Int.mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ l ≠ 0)).mp h3l1'
    have h3nat : 3 ∣ n := Int.natCast_dvd_natCast.mp h3dvd
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hcop.symm h3nat
  have hB : primaryCongruenceB v = n := by
    rw [primaryCongruenceB_def, hLHS, Nat.add_sub_cancel, Nat.mul_div_cancel_left n (by positivity)]
  exact ⟨hv0, ⟨hv_ge1, hmod, hnot⟩, hB⟩

/-- **Section 2, Second Lemma**: If $(v_1, \dots, v_l)$ with $v_1 > 2$ is a solution of the
$(2,3)$-primary congruence equation of level $l$ ($l \ge 1$), and $n = B(v_1, \dots, v_l)$, then
$n > 1$ is a Collatz number prime to $3$ of level $l$, and
$v_{l - m} = \mathrm{ord}_2(3 S^m(n) + 1)$ for $m = 0, \dots, l - 1$. -/
theorem collatzNumber_of_isPrimaryCongruenceSol :
    ∀ {l : ℕ} (hl : 1 ≤ l) (v : Fin l → ℕ),
      IsPrimaryCongruenceSol v →
      2 < v ⟨0, hl⟩ →
      let n := primaryCongruenceB v
      1 < n ∧ IsCollatzNumber n ∧ Nat.Coprime n 3 ∧ collatzLevel n = l ∧
        ∀ m : Fin l,
          v ⟨l - 1 - m.1, by omega⟩ =
            multiplicity 2 (3 * Nat.collatzSyracuseStep^[m.1] n + 1)
  | 0, hl, _, _, _ => by omega
  | 1, hl, v, hsol, hv0 => by
    dsimp only
    let n := primaryCongruenceB v
    have hmul := three_pow_mul_primaryCongruenceB_add_RHS_eq_LHS hsol.1 hsol.2.1
    rw [pow_one, primaryCongruenceRHS_one, primaryCongruenceLHS_one] at hmul
    have hv0' : 2 < v 0 := hv0
    have hpow_ge : 8 ≤ 2 ^ v 0 := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ v 0 := Nat.pow_le_pow_right (by omega) hv0'
    have hn1 : 1 < n := by omega
    have hn_odd : Odd n := by
      have heven : Even (3 * n + 1) := by
        rw [hmul]
        exact Nat.even_pow.mpr ⟨even_two, by omega⟩
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | h
      · obtain ⟨t, ht⟩ := heven
        omega
      · exact h
    have hmult : multiplicity 2 (3 * n + 1) = v 0 := by
      rw [hmul]
      exact multiplicity_base_pow (by omega : 1 < 2) (v 0)
    have hS : Nat.collatzSyracuseStep n = 1 := by
      have htwo := Nat.two_pow_mul_collatzSyracuseStep n
      rw [hmult, hmul] at htwo
      exact mul_left_cancel₀ (by positivity : 2 ^ v 0 ≠ 0) (by simpa using htwo)
    have hcol : IsCollatzNumber n := ⟨hn_odd, 1, by simpa using hS⟩
    have hcop : Nat.Coprime n 3 := coprime_primaryCongruenceB_three hsol
    have hlvl : collatzLevel n = 1 := by
      rw [collatzLevel_eq_iff_pred_ne_one hcol le_rfl]
      exact ⟨by simpa using hS, by simp; omega⟩
    refine ⟨hn1, hcol, hcop, hlvl, fun m ↦ ?_⟩
    fin_cases m
    exact hmult.symm
  | k + 2, hl, v, hsol, hv0 => by
    dsimp only
    let n := primaryCongruenceB v
    let v' : Fin (k + 1) → ℕ := fun i ↦ v i.castSucc
    let v_last := v (Fin.last (k + 1))
    have hv' : ∀ i : Fin (k + 1), 1 ≤ v' i := fun i ↦ hsol.1 i.castSucc
    have hlast : 1 ≤ v_last := hsol.1 (Fin.last (k + 1))
    have hmul_full := three_pow_mul_primaryCongruenceB_add_RHS_eq_LHS hsol.1 hsol.2.1
    rw [primaryCongruenceLHS_succ, primaryCongruenceRHS_succ] at hmul_full
    have hclear_z :
        (2 : ℤ) ^ v_last * ((primaryCongruenceLHS v' : ℤ) - primaryCongruenceRHS v') =
          (3 : ℤ) ^ (k + 1) * (3 * (n : ℤ) + 1) := by
      have hfull_z : (3 : ℤ) ^ (k + 2) * n +
          (2 ^ v_last * primaryCongruenceRHS v' + 3 ^ (k + 1)) =
          2 ^ v_last * primaryCongruenceLHS v' := by exact_mod_cast hmul_full
      rw [pow_succ'] at hfull_z
      linarith
    have hcop_23 : IsCoprime ((2 : ℤ) ^ v_last) ((3 : ℤ) ^ (k + 1)) :=
      ((by decide : Nat.Coprime 2 3).pow v_last (k + 1)).isCoprime
    have hdvd_k1 : (3 : ℤ) ^ (k + 1) ∣ (primaryCongruenceLHS v' : ℤ) - primaryCongruenceRHS v' :=
      hcop_23.symm.dvd_of_dvd_mul_left ⟨3 * (n : ℤ) + 1, hclear_z⟩
    have hmod' : (primaryCongruenceLHS v' : ℤ) ≡ (primaryCongruenceRHS v' : ℤ)
        [ZMOD (3 : ℤ) ^ (k + 1)] := (Int.modEq_iff_dvd.mpr hdvd_k1).symm
    have hnot' : ¬ ((primaryCongruenceLHS v' : ℤ) ≡ (primaryCongruenceRHS v' : ℤ)
        [ZMOD (3 : ℤ) ^ (k + 2)]) := by
      rw [Int.modEq_iff_dvd]
      intro hdvd_k2
      have hdiv_prod : (3 : ℤ) ^ (k + 2) ∣
          (3 : ℤ) ^ (k + 1) * (3 * (n : ℤ) + 1) := by
        rw [← hclear_z]
        exact dvd_mul_of_dvd_right (dvd_neg.mpr hdvd_k2 |> fun h ↦ by simpa using h) _
      rw [pow_succ] at hdiv_prod
      have h3dvd : (3 : ℤ) ∣ 3 * (n : ℤ) + 1 :=
        (Int.mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (k + 1) ≠ 0)).mp hdiv_prod
      omega
    have hsol' : IsPrimaryCongruenceSol v' := ⟨hv', hmod', hnot'⟩
    have hv0' : 2 < v' ⟨0, by omega⟩ := by simpa [v'] using hv0
    have ih := collatzNumber_of_isPrimaryCongruenceSol (by omega : 1 ≤ k + 1) v' hsol' hv0'
    rcases ih with ⟨hm1, hm_col, _, hm_lvl, hm_mult⟩
    let m := primaryCongruenceB v'
    have hm_eq : 3 * n + 1 = 2 ^ v_last * m := by
      have hmul' := three_pow_mul_primaryCongruenceB_add_RHS_eq_LHS hv' hmod'
      have hdiff_z : (primaryCongruenceLHS v' : ℤ) - primaryCongruenceRHS v' =
          (3 : ℤ) ^ (k + 1) * m := by
        have hz : (3 : ℤ) ^ (k + 1) * m + primaryCongruenceRHS v' = primaryCongruenceLHS v' := by
          exact_mod_cast hmul'
        linarith
      rw [hdiff_z] at hclear_z
      have h3nz : 3 * (n : ℤ) + 1 = (2 : ℤ) ^ v_last * m :=
        mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (k + 1) ≠ 0) (by linarith)
      exact_mod_cast h3nz
    have hn_odd : Odd n := by
      have hev : Even (3 * n + 1) := by
        rw [hm_eq]
        exact Nat.even_mul.mpr (Or.inl (Nat.even_pow.mpr ⟨even_two, by omega⟩))
      rcases Nat.even_or_odd n with ⟨t, ht⟩ | h
      · obtain ⟨s, hs⟩ := hev; omega
      · exact h
    have hm_odd : Odd m := hm_col.odd
    have hmult0 : multiplicity 2 (3 * n + 1) = v_last := by
      rw [hm_eq]
      have hnot2 : ¬ (2 ∣ m) := fun hd ↦
        (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hd)
      have hge : v_last ≤ multiplicity 2 (2 ^ v_last * m) :=
        (Nat.pow_dvd_iff_le_multiplicity (by omega : 2 ≠ 1) (by positivity)).mp
          (dvd_mul_right (2 ^ v_last) m)
      have hlt : multiplicity 2 (2 ^ v_last * m) < v_last + 1 := by
        by_contra! hle
        have hdvd1 : 2 ^ (v_last + 1) ∣ 2 ^ v_last * m :=
          (Nat.pow_dvd_iff_le_multiplicity (by omega : 2 ≠ 1) (by omega)).mpr hle
        rw [pow_succ] at hdvd1
        exact hnot2 ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ v_last)).mp hdvd1)
      omega
    have hS : Nat.collatzSyracuseStep n = m := by
      have htwo := Nat.two_pow_mul_collatzSyracuseStep n
      rw [hmult0, hm_eq] at htwo
      exact mul_left_cancel₀ (by positivity : 2 ^ v_last ≠ 0) htwo
    have hn1 : 1 < n := by
      have h2_ge : 2 ≤ 2 ^ v_last := by
        calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ v_last := Nat.pow_le_pow_right (by omega) hlast
      have hm_ge3 : 3 ≤ m := by obtain ⟨t, ht⟩ := hm_odd; omega
      nlinarith
    have hcol : IsCollatzNumber n := (isCollatzNumber_syracuseStep_iff hn_odd).mp (by rwa [hS])
    have hcop : Nat.Coprime n 3 := coprime_primaryCongruenceB_three hsol
    have hlvl : collatzLevel n = k + 2 := by
      have hstep := collatzLevel_syracuseStep hcol hn1
      rw [hS, hm_lvl] at hstep
      have hpos : 1 ≤ collatzLevel n := one_le_collatzLevel_of_one_lt hcol hn1
      omega
    refine ⟨hn1, hcol, hcop, hlvl, fun t ↦ ?_⟩
    rcases t with ⟨t, ht⟩
    cases t with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have hidx : (⟨k + 2 - 1 - 0, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
        ext
        simp
      rw [hidx]
      exact hmult0.symm
    | succ t =>
      have ht' : t < k + 1 := by omega
      have hprev := hm_mult ⟨t, ht'⟩
      rw [Function.iterate_succ_apply, hS]
      have hidx : (⟨k + 2 - 1 - (t + 1), by omega⟩ : Fin (k + 2)) =
          (⟨k + 1 - 1 - t, by omega⟩ : Fin (k + 1)).castSucc := by
        ext
        simp only [Fin.val_castSucc]
        omega
      rw [hidx]
      exact hprev

/-- Injectivity of $B$ on level-$l$ solutions of the $(2,3)$-primary congruence equation with
$v_1 > 2$ (Section 2, remark following the second lemma). -/
theorem primaryCongruenceB_injOn {l : ℕ} (hl : 1 ≤ l)
    {v₁ v₂ : Fin l → ℕ}
    (hsol₁ : IsPrimaryCongruenceSol v₁) (hv₁ : 2 < v₁ ⟨0, hl⟩)
    (hsol₂ : IsPrimaryCongruenceSol v₂) (hv₂ : 2 < v₂ ⟨0, hl⟩)
    (hEq : primaryCongruenceB v₁ = primaryCongruenceB v₂) : v₁ = v₂ := by
  have h₁ := (collatzNumber_of_isPrimaryCongruenceSol hl v₁ hsol₁ hv₁).2.2.2.2
  have h₂ := (collatzNumber_of_isPrimaryCongruenceSol hl v₂ hsol₂ hv₂).2.2.2.2
  ext j
  rcases j with ⟨j, hj⟩
  let m : Fin l := ⟨l - 1 - j, by omega⟩
  have hIdx : (⟨l - 1 - m.1, by omega⟩ : Fin l) = ⟨j, hj⟩ := by
    ext
    dsimp [m]
    omega
  rw [← hIdx, h₁ m, h₂ m, hEq]

end Papers.arxiv_2512_13760

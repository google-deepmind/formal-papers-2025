module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvari, Janos Pach, Thang Pham,
   "Polynomial extensions of Raimi's theorem", arXiv:2511.06650,
   https://arxiv.org/abs/2511.06650v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Polynomial
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.NumberTheory.Equidistribution.Discrepancy
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.PrimeCounting

/-!
# Higher-Dimensional Diagonal Raimi Partition Theorem

Formalization of Section 1 (`Theorem \ref{raimithm}` and `Theorem \ref{HD}`) and Section 2
(`Lemma \ref{lm2.1}`, nearest-integer estimates, `Lemma \ref{lm2.2}`, `Lemma \ref{lm2.3}`) of
Norbert Hegyvari, Janos Pach, and Thang Pham, "Polynomial extensions of Raimi's theorem"
(`arXiv:2511.06650v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_06650.chosenAlpha`,
  `Papers.arxiv_2511_06650.chosenAlpha_linearIndependent`,
  `Papers.arxiv_2511_06650.exists_rat_linearIndependent_real`,
  `Papers.arxiv_2511_06650.irrational_sum_chosenAlpha`,
  `Papers.arxiv_2511_06650.chosenAlpha_int_rel_eq_zero`: explicit $\mathbb{Q}$-linearly
  independent real frequencies via $\log_2 p_{i+1}$.
- `Papers.arxiv_2511_06650.varphi`: fractional-part linear form on $(\mathbb{N}_+)^k$.
- `Papers.arxiv_2511_06650.bandS`, `Papers.arxiv_2511_06650.tileT`,
  `Papers.arxiv_2511_06650.raimiColor`, `Papers.arxiv_2511_06650.raimiPartition`: dyadic
  partition of $(0, 1)$ into bands and tiles and the induced $r$-partition of $(\mathbb{N}_+)^k$.
- `Papers.arxiv_2511_06650.dense_varphi_of_finite_cover`: density of some color class in a
  subinterval of $(0, 1)$.
- `Papers.arxiv_2511_06650.finiteSums`,
  `Papers.arxiv_2511_06650.exists_strictMono_finiteSums_distInt_lt`: strictly increasing
  sequence whose finite sums have small nearest-integer distance modulo $1$.
- `Papers.arxiv_2511_06650.circleThickening`, `Papers.arxiv_2511_06650.circleInner`,
  `Papers.arxiv_2511_06650.circleInner_translate_subset_and_subset_circleThickening`: metric
  stability of circle translates.
- `Papers.arxiv_2511_06650.raimiPartition_dense_shift_criterion`: shared dense-shift bridge
  criterion for `raimiPartition`.
- `Papers.arxiv_2511_06650.theorem_HD`, `Papers.arxiv_2511_06650.theorem_raimi`:
  higher-dimensional diagonal Raimi theorem and classical 1-dimensional Raimi theorem.

## Source correspondence

- `Theorem \ref{raimithm}`: `theorem_raimi`.
- `Theorem \ref{HD}`: `theorem_HD`.
- Section 2.1 (frequencies, $\varphi$, bands, tiles, coloring): `chosenAlpha`,
  `chosenAlpha_linearIndependent`, `exists_rat_linearIndependent_real`,
  `irrational_sum_chosenAlpha`, `chosenAlpha_int_rel_eq_zero`, `varphi`, `bandS`, `tileT`,
  `raimiColor`, `raimiPartition`, `raimiPartition_pairwiseDisjoint`,
  `raimiPartition_iUnion_eq_univ`.
- `Lemma \ref{lm2.1}`: `dense_varphi_of_finite_cover`.
- Section 2.2 nearest-integer properties (1)--(5): delegated to `Real.distInt_*` in
  `PaperLib.NumberTheory.Equidistribution.{Basic,Discrepancy}` and `UnitAddCircle.norm_eq`.
- `Lemma \ref{lm2.2}`: `finiteSums`, `exists_strictMono_finiteSums_distInt_lt`.
- `Lemma \ref{lm2.3}`: `circleThickening`, `circleInner`,
  `circleInner_translate_subset_and_subset_circleThickening`.
- Section 2.3 proof bridge: `raimiPartition_dense_shift_criterion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_06650

/-! ### Logarithmic prime frequencies and rational linear independence -/

/-- Explicit positive real numbers $\alpha_i = \log_2 p_{i+1}$ for $i \in \mathrm{Fin}\,k$, where
$p_0 = 2, p_1 = 3, \dots$ enumerates the rational primes. -/
noncomputable def chosenAlpha (k : ℕ) (i : Fin k) : ℝ :=
  Real.logb 2 ((Nat.nth Nat.Prime (i.1 + 1) : ℕ) : ℝ)

/-- Each chosen frequency $\alpha_i = \log_2 p_{i+1}$ is strictly positive. -/
theorem chosenAlpha_pos (k : ℕ) (i : Fin k) : 0 < chosenAlpha k i := by
  have hprime : Nat.Prime (Nat.nth Nat.Prime (i.1 + 1)) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i.1 + 1)
  have h1lt : (1 : ℝ) < ((Nat.nth Nat.Prime (i.1 + 1) : ℕ) : ℝ) := by
    exact_mod_cast hprime.one_lt
  exact Real.logb_pos (by norm_num) h1lt

private lemma nth_prime_pos (n : ℕ) : 0 < Nat.nth Nat.Prime n :=
  (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).pos

private lemma nth_prime_eq_iff {m n : ℕ} :
    Nat.nth Nat.Prime m = Nat.nth Nat.Prime n ↔ m = n :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.eq_iff

private lemma log_nth_prime_int_rel_eq_zero {k : ℕ} (z : Fin (k + 1) → ℤ)
    (h : ∑ j : Fin (k + 1), (z j : ℝ) * Real.log ((Nat.nth Nat.Prime j.1 : ℕ) : ℝ) = 0) :
    ∀ j : Fin (k + 1), z j = 0 := by
  let a : Fin (k + 1) → ℕ := fun j ↦ (z j).toNat
  let b : Fin (k + 1) → ℕ := fun j ↦ (-z j).toNat
  have hz_split : ∀ j : Fin (k + 1), (z j : ℝ) = (a j : ℝ) - (b j : ℝ) := fun j ↦ by
    have hz_int : z j = (a j : ℤ) - (b j : ℤ) := by
      dsimp only [a, b]
      rcases le_or_gt 0 (z j) with hj | hj
      · rw [Int.toNat_of_nonneg hj, Int.toNat_of_nonpos (by omega), Nat.cast_zero, sub_zero]
      · rw [Int.toNat_of_nonpos hj.le, Int.toNat_of_nonneg (by omega : 0 ≤ -z j),
          Nat.cast_zero, zero_sub, neg_neg]
    exact_mod_cast hz_int
  have hsum_eq : ∑ j : Fin (k + 1), (a j : ℝ) * Real.log ((Nat.nth Nat.Prime j.1 : ℕ) : ℝ) =
      ∑ j : Fin (k + 1), (b j : ℝ) * Real.log ((Nat.nth Nat.Prime j.1 : ℕ) : ℝ) := by
    have hsub : ∑ j : Fin (k + 1), ((a j : ℝ) - (b j : ℝ)) *
        Real.log ((Nat.nth Nat.Prime j.1 : ℕ) : ℝ) = 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h
      rw [hz_split j]
    simp_rw [sub_mul, Finset.sum_sub_distrib] at hsub
    linarith
  let PA : ℕ := ∏ j : Fin (k + 1), (Nat.nth Nat.Prime j.1) ^ a j
  let PB : ℕ := ∏ j : Fin (k + 1), (Nat.nth Nat.Prime j.1) ^ b j
  have hPA_pos : 0 < PA :=
    Finset.prod_pos fun j _ ↦ pow_pos (nth_prime_pos j.1) (a j)
  have hPB_pos : 0 < PB :=
    Finset.prod_pos fun j _ ↦ pow_pos (nth_prime_pos j.1) (b j)
  have hlogA : Real.log (PA : ℝ) =
      ∑ j : Fin (k + 1), (a j : ℝ) * Real.log ((Nat.nth Nat.Prime j.1 : ℕ) : ℝ) := by
    dsimp only [PA]
    push_cast
    rw [Real.log_prod fun j _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (nth_prime_pos j.1).ne')]
    simp_rw [Real.log_pow]
  have hlogB : Real.log (PB : ℝ) =
      ∑ j : Fin (k + 1), (b j : ℝ) * Real.log ((Nat.nth Nat.Prime j.1 : ℕ) : ℝ) := by
    dsimp only [PB]
    push_cast
    rw [Real.log_prod fun j _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (nth_prime_pos j.1).ne')]
    simp_rw [Real.log_pow]
  have hP_eq : PA = PB := by
    have hlog_eq : Real.log (PA : ℝ) = Real.log (PB : ℝ) := by rw [hlogA, hlogB, hsum_eq]
    exact_mod_cast Real.log_injOn_pos (Nat.cast_pos.mpr hPA_pos) (Nat.cast_pos.mpr hPB_pos) hlog_eq
  have hfac_eq : ∀ (c : Fin (k + 1) → ℕ) (i : Fin (k + 1)),
      (∏ j : Fin (k + 1), (Nat.nth Nat.Prime j.1) ^ c j).factorization
        (Nat.nth Nat.Prime i.1) = c i := by
    intro c i
    rw [Nat.factorization_prod_apply fun j _ ↦ pow_ne_zero _ (nth_prime_pos j.1).ne']
    have hterm : ∀ j : Fin (k + 1),
        ((Nat.nth Nat.Prime j.1) ^ c j).factorization (Nat.nth Nat.Prime i.1) =
          if j = i then c i else 0 := by
      intro j
      have hj : Nat.Prime (Nat.nth Nat.Prime j.1) :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j.1
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        hj.factorization, Finsupp.single_apply]
      simp_rw [nth_prime_eq_iff, ← Fin.ext_iff]
      split_ifs with hji
      · subst hji; simp
      · simp
    simp_rw [hterm]
    simp
  intro j
  have hfac_ab : a j = b j := by
    have h1 := congrArg (fun n : ℕ ↦ n.factorization (Nat.nth Nat.Prime j.1)) hP_eq
    simpa only [PA, PB, hfac_eq a j, hfac_eq b j] using h1
  have hzR : (z j : ℝ) = 0 := by rw [hz_split j, hfac_ab, sub_self]
  exact_mod_cast hzR

/-- Any integer linear relation among $1$ and the chosen frequencies $\alpha_0, \dots, \alpha_{k-1}$
must be trivial. -/
theorem chosenAlpha_int_rel_eq_zero {k : ℕ} {z₀ : ℤ} {z : Fin k → ℤ}
    (h : (z₀ : ℝ) + ∑ i : Fin k, (z i : ℝ) * chosenAlpha k i = 0) :
    z₀ = 0 ∧ z = 0 := by
  let Z : Fin (k + 1) → ℤ := Fin.cons z₀ z
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsum_logb : ∑ j : Fin (k + 1),
      (Z j : ℝ) * Real.logb 2 ((Nat.nth Nat.Prime j.1 : ℕ) : ℝ) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Z, Fin.cons_zero, Fin.val_zero, Nat.nth_prime_zero_eq_two, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Fin.cons_succ, Fin.val_succ]
    exact h
  have hsum_log : ∑ j : Fin (k + 1),
      (Z j : ℝ) * Real.log ((Nat.nth Nat.Prime j.1 : ℕ) : ℝ) = 0 := by
    have hmul : (∑ j : Fin (k + 1),
        (Z j : ℝ) * Real.logb 2 ((Nat.nth Nat.Prime j.1 : ℕ) : ℝ)) * Real.log 2 = 0 := by
      rw [hsum_logb, zero_mul]
    rw [Finset.sum_mul] at hmul
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hmul
    rw [Real.logb, mul_assoc, div_mul_cancel₀ _ hlog2_ne]
  have hZ0 := log_nth_prime_int_rel_eq_zero Z hsum_log
  refine ⟨?_, funext fun i ↦ ?_⟩
  · simpa [Z] using hZ0 0
  · simpa [Z] using hZ0 i.succ

/-- The family `Fin.cons 1 (chosenAlpha k)` is linearly independent over $\mathbb{Q}$. -/
theorem chosenAlpha_linearIndependent (k : ℕ) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) (chosenAlpha k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let D : ℕ := ∏ j : Fin (k + 1), (c j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (c j).pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let Z : Fin (k + 1) → ℤ := fun j ↦ (c j).num * ((D / (c j).den : ℕ) : ℤ)
  have hZ_eq : ∀ j : Fin (k + 1), (Z j : ℝ) = (D : ℝ) * (c j : ℝ) := fun j ↦ by
    have hdvd : (c j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hden_ne : ((c j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).pos.ne'
    have hdiv : ((D / (c j).den : ℕ) : ℝ) = (D : ℝ) / ((c j).den : ℝ) :=
      Nat.cast_div hdvd hden_ne
    dsimp only [Z]
    rw [Int.cast_mul, Int.cast_natCast, hdiv, Rat.cast_def]
    ring
  have hrel : ((Z 0 : ℤ) : ℝ) + ∑ i : Fin k, (Z i.succ : ℝ) * chosenAlpha k i = 0 := by
    have hmul : (D : ℝ) * ∑ j : Fin (k + 1), (c j • Fin.cons (1 : ℝ) (chosenAlpha k) j) = 0 := by
      rw [hc, mul_zero]
    rw [Finset.mul_sum, Fin.sum_univ_succ] at hmul
    simp only [Rat.smul_def, Fin.cons_zero, mul_one, Fin.cons_succ] at hmul
    rw [← hZ_eq 0] at hmul
    have htail : ∑ i : Fin k, (D : ℝ) * ((c i.succ : ℝ) * chosenAlpha k i) =
        ∑ i : Fin k, (Z i.succ : ℝ) * chosenAlpha k i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← hZ_eq i.succ]
    rw [htail] at hmul
    exact hmul
  obtain ⟨hZ0, hZtail⟩ := chosenAlpha_int_rel_eq_zero hrel
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have hR : (D : ℝ) * (c 0 : ℝ) = 0 := by rw [← hZ_eq 0, hZ0, Int.cast_zero]
    have hc0R : (c 0 : ℝ) = 0 := (mul_eq_zero.mp hR).resolve_left hD_ne
    exact_mod_cast hc0R
  · have hZi : Z i.succ = 0 := congrFun hZtail i
    have hR : (D : ℝ) * (c i.succ : ℝ) = 0 := by rw [← hZ_eq i.succ, hZi, Int.cast_zero]
    have hciR : (c i.succ : ℝ) = 0 := (mul_eq_zero.mp hR).resolve_left hD_ne
    exact_mod_cast hciR

/-- For every dimension $k$, there exist positive real numbers $\alpha_0, \dots, \alpha_{k-1}$ such
that $1, \alpha_0, \dots, \alpha_{k-1}$ are linearly independent over $\mathbb{Q}$. -/
theorem exists_rat_linearIndependent_real (k : ℕ) :
    ∃ α : Fin k → ℝ, (∀ i, 0 < α i) ∧ LinearIndependent ℚ (Fin.cons (1 : ℝ) α) :=
  ⟨chosenAlpha k, chosenAlpha_pos k, chosenAlpha_linearIndependent k⟩

private lemma irrational_sum_of_linearIndependent {k : ℕ} {α : Fin k → ℝ}
    (hα : LinearIndependent ℚ (Fin.cons (1 : ℝ) α)) (c : Fin k → ℚ)
    (hc : ∃ i : Fin k, c i ≠ 0) :
    Irrational (∑ i : Fin k, (c i : ℝ) * α i) := by
  rintro ⟨q, hq⟩
  let c' : Fin (k + 1) → ℚ := Fin.cons (-q) c
  let v : Fin (k + 1) → ℝ := Fin.cons (1 : ℝ) α
  have hli := Fintype.linearIndependent_iff.mp hα c'
  have hsum : ∑ j : Fin (k + 1), c' j • v j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c', v, Fin.cons_zero, Rat.smul_def, Rat.cast_neg, mul_one, Fin.cons_succ]
    linarith
  obtain ⟨i, hi⟩ := hc
  exact hi (by simpa [c'] using hli hsum i.succ)

/-- When $k \ge 1$, the diagonal sum $\beta = \sum_{i=0}^{k-1} \alpha_i$ of the chosen frequencies
is irrational. -/
theorem irrational_sum_chosenAlpha {k : ℕ} (hk : 1 ≤ k) :
    Irrational (∑ i : Fin k, chosenAlpha k i) := by
  have h := irrational_sum_of_linearIndependent (chosenAlpha_linearIndependent k)
    (fun _ ↦ (1 : ℚ)) ⟨⟨0, hk⟩, one_ne_zero⟩
  simpa only [Rat.cast_one, one_mul] using h

/-! ### Fractional-part linear form and circle translation -/

/-- Fractional-part linear form $\varphi(\mathbf{a}) = \{\sum_{m=0}^{k-1} \alpha_m a_m\}$ on
$(\mathbb{N}_+)^k$. -/
@[expose] noncomputable def varphi {k : ℕ} (α : Fin k → ℝ) (a : Fin k → ℕ+) : ℝ :=
  Int.fract (∑ m : Fin k, α m * (a m : ℝ))

/-- Definitional equality for `varphi`. -/
theorem varphi_def {k : ℕ} (α : Fin k → ℝ) (a : Fin k → ℕ+) :
    varphi α a = Int.fract (∑ m : Fin k, α m * (a m : ℝ)) := rfl

/-- Nonnegativity $0 \le \varphi(\mathbf{a})$ of the fractional-part linear form. -/
theorem varphi_nonneg {k : ℕ} (α : Fin k → ℝ) (a : Fin k → ℕ+) : 0 ≤ varphi α a :=
  Int.fract_nonneg _

/-- Strict upper bound $\varphi(\mathbf{a}) < 1$ of the fractional-part linear form. -/
theorem varphi_lt_one {k : ℕ} (α : Fin k → ℝ) (a : Fin k → ℕ+) : varphi α a < 1 :=
  Int.fract_lt_one _

/-- When $k \ge 1$ and $1, \alpha_0, \dots, \alpha_{k-1}$ are $\mathbb{Q}$-linearly independent,
$\varphi(\mathbf{a}) > 0$ for every $\mathbf{a} \in (\mathbb{N}_+)^k$. -/
theorem varphi_pos_of_linearIndependent {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : LinearIndependent ℚ (Fin.cons (1 : ℝ) α)) (a : Fin k → ℕ+) :
    0 < varphi α a := by
  refine lt_of_le_of_ne (varphi_nonneg α a) fun h0 ↦ ?_
  rw [varphi_def, Eq.comm, Int.fract_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  have hirr := irrational_sum_of_linearIndependent hα (fun i ↦ ((a i : ℕ) : ℚ))
    ⟨⟨0, hk⟩, Nat.cast_ne_zero.mpr (a ⟨0, hk⟩).ne_zero⟩
  have heq : ∑ i : Fin k, (((a i : ℕ) : ℚ) : ℝ) * α i = (m : ℝ) := by
    rw [hm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Rat.cast_natCast, mul_comm]
  exact hirr.ne_int m heq

private lemma coe_fract_eq_coe (x : ℝ) :
    ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  have hfloor : ((⌊x⌋ : ℝ) : UnitAddCircle) = 0 :=
    (QuotientAddGroup.eq_zero_iff (⌊x⌋ : ℝ)).mpr ⟨⌊x⌋, by simp⟩
  change ((x - (⌊x⌋ : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
  rw [QuotientAddGroup.mk_sub, hfloor, sub_zero]

/-- On the unit circle $\mathbb{R}/\mathbb{Z}$, shifting $\mathbf{a}$ by $h\mathbf{1}_k$ shifts
$\varphi(\mathbf{a})$ by $h \sum_i \alpha_i$. -/
theorem coe_varphi_add_diag {k : ℕ} (α : Fin k → ℝ) (a : Fin k → ℕ+) (h : ℕ+) :
    (varphi α (a + fun _ ↦ h) : UnitAddCircle) =
      (varphi α a : UnitAddCircle) +
        (((∑ i : Fin k, α i) * (h : ℝ) : ℝ) : UnitAddCircle) := by
  rw [varphi_def, coe_fract_eq_coe, varphi_def, coe_fract_eq_coe, ← QuotientAddGroup.mk_add]
  congr 1
  have hsum : ∑ m : Fin k, α m * (((a + fun _ ↦ h : Fin k → ℕ+) m : ℕ) : ℝ) =
      (∑ m : Fin k, α m * (a m : ℝ)) + (∑ m : Fin k, α m) * (h : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Pi.add_apply, PNat.add_coe, Nat.cast_add]
    ring
  exact hsum

/-! ### Dyadic bands, tiles, and the Raimi partition -/

/-- Dyadic band $S_j = (1 - 2^{-j}, 1 - 2^{-(j+1)}]$ inside $(0, 1)$. -/
@[expose] noncomputable def bandS (j : ℕ) : Set ℝ :=
  Set.Ioc (1 - (2 : ℝ)⁻¹ ^ j) (1 - (2 : ℝ)⁻¹ ^ (j + 1))

/-- Definitional equality for `bandS`. -/
theorem bandS_def (j : ℕ) :
    bandS j = Set.Ioc (1 - (2 : ℝ)⁻¹ ^ j) (1 - (2 : ℝ)⁻¹ ^ (j + 1)) := rfl

/-- Every dyadic band $S_j$ lies in $(0, 1)$. -/
theorem bandS_subset_Ioo (j : ℕ) : bandS j ⊆ Set.Ioo 0 1 := by
  intro x hx
  rw [bandS_def, Set.mem_Ioc] at hx
  have hpow_le : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The dyadic bands $(S_j)_{j \ge 0}$ are pairwise disjoint. -/
theorem bandS_pairwiseDisjoint : Set.PairwiseDisjoint Set.univ bandS := by
  have hlt_disj : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → Disjoint (bandS j₁) (bandS j₂) := by
    intro j₁ j₂ hlt
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [bandS_def, Set.mem_Ioc] at hx₁ hx₂
    have hpow : (2 : ℝ)⁻¹ ^ j₂ ≤ (2 : ℝ)⁻¹ ^ (j₁ + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    linarith
  intro j₁ _ j₂ _ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_disj hlt
  · exact (hlt_disj hgt).symm

/-- The dyadic bands $(S_j)_{j \ge 0}$ cover $(0, 1)$. -/
theorem iUnion_bandS_eq_Ioo : (⋃ j : ℕ, bandS j) = Set.Ioo 0 1 := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset bandS_subset_Ioo) fun x hx ↦ ?_
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 - x := by
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_le_nhds h1x_pos)).exists
    exact ⟨n, hn⟩
  let j : ℕ := Nat.find hex
  have hj_le : (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 - x := Nat.find_spec hex
  have hj_lt : 1 - x < (2 : ℝ)⁻¹ ^ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · rw [hj0, pow_zero]
      linarith [hx.1]
    · have hmin := Nat.find_min hex (Nat.sub_lt hjpos Nat.zero_lt_one)
      rw [Nat.sub_add_cancel hjpos] at hmin
      exact lt_of_not_ge hmin
  exact Set.mem_iUnion.mpr ⟨j, by rw [bandS_def, Set.mem_Ioc]; exact ⟨by linarith, by linarith⟩⟩

/-- Sub-tile $T_{j, i} = (1 - 2^{-j} + i \cdot \frac{2^{-(j+1)}}{r},
1 - 2^{-j} + (i + 1) \cdot \frac{2^{-(j+1)}}{r}]$ partitioning band $S_j$ into $r$ equal pieces
(indexed by $i \in \mathrm{Fin}\,r$). -/
@[expose] noncomputable def tileT (r j : ℕ) (i : Fin r) : Set ℝ :=
  Set.Ioc
    (1 - (2 : ℝ)⁻¹ ^ j + (i.1 : ℝ) * ((2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ)))
    (1 - (2 : ℝ)⁻¹ ^ j + ((i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ)))

/-- Definitional equality for `tileT`. -/
theorem tileT_def (r j : ℕ) (i : Fin r) :
    tileT r j i =
      Set.Ioc
        (1 - (2 : ℝ)⁻¹ ^ j + (i.1 : ℝ) * ((2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ)))
        (1 - (2 : ℝ)⁻¹ ^ j + ((i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ))) := rfl

private lemma one_sub_pow_add_succ_pow (j : ℕ) :
    1 - (2 : ℝ)⁻¹ ^ j + (2 : ℝ)⁻¹ ^ (j + 1) = 1 - (2 : ℝ)⁻¹ ^ (j + 1) := by
  rw [pow_succ]
  ring

/-- Each tile $T_{j, i}$ is contained in the dyadic band $S_j$. -/
theorem tileT_subset_bandS (r j : ℕ) (i : Fin r) : tileT r j i ⊆ bandS j := by
  intro x hx
  rw [tileT_def, Set.mem_Ioc] at hx
  rw [bandS_def, Set.mem_Ioc]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have htau_nn : 0 ≤ (2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ) := by positivity
  have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hlo : 1 - (2 : ℝ)⁻¹ ^ j ≤
      1 - (2 : ℝ)⁻¹ ^ j + (i.1 : ℝ) * ((2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
  have hhi : 1 - (2 : ℝ)⁻¹ ^ j + ((i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ)) ≤
      1 - (2 : ℝ)⁻¹ ^ (j + 1) := by
    calc 1 - (2 : ℝ)⁻¹ ^ j + ((i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ))
      _ ≤ 1 - (2 : ℝ)⁻¹ ^ j + (r : ℝ) * ((2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ)) := by
        gcongr
      _ = 1 - (2 : ℝ)⁻¹ ^ j + (2 : ℝ)⁻¹ ^ (j + 1) := by
        rw [mul_div_cancel₀ _ hr_pos.ne']
      _ = 1 - (2 : ℝ)⁻¹ ^ (j + 1) := one_sub_pow_add_succ_pow j
  exact ⟨lt_of_le_of_lt hlo hx.1, hx.2.trans hhi⟩

/-- For fixed $r$ and $j$, the tiles $(T_{j, i})_{i \in \mathrm{Fin}\,r}$ are pairwise disjoint. -/
theorem tileT_pairwiseDisjoint (r j : ℕ) : Set.PairwiseDisjoint Set.univ (tileT r j) := by
  have hlt_disj : ∀ {i₁ i₂ : Fin r}, i₁ < i₂ → Disjoint (tileT r j i₁) (tileT r j i₂) := by
    intro i₁ i₂ hlt
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [tileT_def, Set.mem_Ioc] at hx₁ hx₂
    have htau_nn : 0 ≤ (2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ) := by positivity
    have hle : ((i₁.1 + 1 : ℕ) : ℝ) ≤ (i₂.1 : ℝ) := by exact_mod_cast hlt
    nlinarith
  intro i₁ _ i₂ _ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_disj hlt
  · exact (hlt_disj hgt).symm

/-- When $r \ge 1$, the tiles $(T_{j, i})_{i \in \mathrm{Fin}\,r}$ cover the band $S_j$. -/
theorem iUnion_tileT_eq_bandS {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    (⋃ i : Fin r, tileT r j i) = bandS j := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset (tileT_subset_bandS r j)) fun x hx ↦ ?_
  rw [bandS_def, Set.mem_Ioc] at hx
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let τ : ℝ := (2 : ℝ)⁻¹ ^ (j + 1) / (r : ℝ)
  have htau_pos : 0 < τ := by positivity
  have htop : 1 - (2 : ℝ)⁻¹ ^ j + (r : ℝ) * τ = 1 - (2 : ℝ)⁻¹ ^ (j + 1) := by
    dsimp only [τ]
    rw [mul_div_cancel₀ _ hr_pos.ne']
    exact one_sub_pow_add_succ_pow j
  have hex : ∃ n : ℕ, x ≤ 1 - (2 : ℝ)⁻¹ ^ j + ((n + 1 : ℕ) : ℝ) * τ := by
    refine ⟨r - 1, ?_⟩
    have hcast : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr
    rw [hcast, htop]
    exact hx.2
  let n : ℕ := Nat.find hex
  have hn_le : x ≤ 1 - (2 : ℝ)⁻¹ ^ j + ((n + 1 : ℕ) : ℝ) * τ := Nat.find_spec hex
  have hn_gt : 1 - (2 : ℝ)⁻¹ ^ j + (n : ℝ) * τ < x := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · rw [hn0, Nat.cast_zero, zero_mul, add_zero]; exact hx.1
    · have hmin := Nat.find_min hex (Nat.sub_lt hnpos Nat.zero_lt_one)
      rw [Nat.sub_add_cancel hnpos] at hmin
      exact lt_of_not_ge hmin
  have hn_lt_r : n < r := by
    by_contra hge
    have hrm1 : r - 1 < n := by omega
    have hspec := Nat.find_min hex hrm1
    have hcast : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr
    rw [hcast, htop] at hspec
    exact hspec hx.2
  refine Set.mem_iUnion.mpr ⟨⟨n, hn_lt_r⟩, ?_⟩
  rw [tileT_def, Set.mem_Ioc]
  exact ⟨hn_gt, hn_le⟩

/-- Coloring of $(\mathbb{N}_+)^k$ with $r \ge 1$ colors: for $r = 1$ constant `0`, and for
$r \ge 2$ assigning the unique $i \in \mathrm{Fin}\,r$ such that
$\varphi(\mathbf{a}) \in \bigcup_j T_{j,i}$ (defaulting to `0` if
$\varphi(\mathbf{a}) \notin (0, 1)$). -/
noncomputable def raimiColor (r k : ℕ) (hr : 1 ≤ r) (a : Fin k → ℕ+) : Fin r := by
  classical
  exact if r = 1 then ⟨0, hr⟩
  else if h : ∃ i : Fin r, ∃ j : ℕ, varphi (chosenAlpha k) a ∈ tileT r j i then h.choose
  else ⟨0, hr⟩

/-- Partition $(E_i)_{i \in \mathrm{Fin}\,r}$ of $(\mathbb{N}_+)^k$ induced by `raimiColor`. -/
noncomputable def raimiPartition (r k : ℕ) : Fin r → Set (Fin k → ℕ+) :=
  fun i ↦ {a | raimiColor r k (Fin.pos i) a = i}

/-- When $r = 1$, the single Raimi partition piece is all of $(\mathbb{N}_+)^k$. -/
theorem raimiPartition_one_eq_univ (k : ℕ) (i : Fin 1) :
    raimiPartition 1 k i = Set.univ := by
  ext a
  simp only [raimiPartition, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [raimiColor]
  split_ifs <;> exact Subsingleton.elim _ _

/-- For $r \ge 1$ and $k \ge 1$, membership $\mathbf{a} \in E_i$ holds iff
$\varphi(\mathbf{a}) \in \bigcup_{j \ge 0} T_{j, i}$. -/
theorem mem_raimiPartition_iff {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (i : Fin r)
    (a : Fin k → ℕ+) :
    a ∈ raimiPartition r k i ↔ ∃ j : ℕ, varphi (chosenAlpha k) a ∈ tileT r j i := by
  classical
  have hphi_Ioo : varphi (chosenAlpha k) a ∈ Set.Ioo 0 1 :=
    ⟨varphi_pos_of_linearIndependent hk (chosenAlpha_linearIndependent k) a,
      varphi_lt_one (chosenAlpha k) a⟩
  have hex : ∃ i' : Fin r, ∃ j : ℕ, varphi (chosenAlpha k) a ∈ tileT r j i' := by
    rw [← iUnion_bandS_eq_Ioo, Set.mem_iUnion] at hphi_Ioo
    obtain ⟨j, hj⟩ := hphi_Ioo
    rw [← iUnion_tileT_eq_bandS hr j, Set.mem_iUnion] at hj
    obtain ⟨i', hi'⟩ := hj
    exact ⟨i', j, hi'⟩
  have huniq : ∀ {i₁ i₂ : Fin r} {j₁ j₂ : ℕ},
      varphi (chosenAlpha k) a ∈ tileT r j₁ i₁ →
      varphi (chosenAlpha k) a ∈ tileT r j₂ i₂ → i₁ = i₂ := by
    intro i₁ i₂ j₁ j₂ h₁ h₂
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (bandS_pairwiseDisjoint (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
        (tileT_subset_bandS r j₁ i₁ h₁) (tileT_subset_bandS r j₂ i₂ h₂)
    subst hj_eq
    by_contra hne
    exact Set.disjoint_left.mp (tileT_pairwiseDisjoint r j₁ (Set.mem_univ i₁) (Set.mem_univ i₂) hne)
      h₁ h₂
  rcases eq_or_ne r 1 with rfl | hr1
  · have hi0 : i = ⟨0, hr⟩ := Subsingleton.elim _ _
    subst hi0
    obtain ⟨i', j, hj⟩ := hex
    have hi'0 : i' = ⟨0, hr⟩ := Subsingleton.elim _ _
    subst hi'0
    simp only [raimiPartition_one_eq_univ, Set.mem_univ, true_iff]
    exact ⟨j, hj⟩
  · have hcol : raimiColor r k (Fin.pos i) a = hex.choose := by
      rw [raimiColor]
      simp [hr1, hex]
    change raimiColor r k (Fin.pos i) a = i ↔ _
    rw [hcol]
    obtain ⟨j₀, hj₀⟩ := hex.choose_spec
    refine ⟨fun heq ↦ ⟨j₀, heq ▸ hj₀⟩, fun ⟨j, hj⟩ ↦ huniq hj₀ hj⟩

/-- The Raimi partition sets $(E_i)_{i \in \mathrm{Fin}\,r}$ are pairwise disjoint. -/
theorem raimiPartition_pairwiseDisjoint (r k : ℕ) :
    Set.PairwiseDisjoint Set.univ (raimiPartition r k) := by
  intro i₁ _ i₂ _ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro a h₁ h₂
  simp only [raimiPartition, Set.mem_ofPred_eq] at h₁ h₂
  exact hne (h₁.symm.trans (by rw [← h₂]))

/-- When $r \ge 1$, the Raimi partition sets cover $(\mathbb{N}_+)^k$. -/
theorem raimiPartition_iUnion_eq_univ {r k : ℕ} (hr : 1 ≤ r) :
    (⋃ i : Fin r, raimiPartition r k i) = Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ⟨raimiColor r k hr a, ?_⟩
  simp only [raimiPartition, Set.mem_ofPred_eq]

/-! ### Density of a color class on a subinterval -/

private lemma exists_varphi_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : LinearIndependent ℚ (Fin.cons (1 : ℝ) α)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) : ∃ a : Fin k → ℕ+, varphi α a ∈ Set.Ioo x y := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hi₀_irr : Irrational (α i₀) := by
    have h := irrational_sum_of_linearIndependent hα (fun i ↦ if i = i₀ then 1 else 0)
      ⟨i₀, by simp⟩
    simp only [apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  let β₀ : ℝ := ∑ i : Fin k, α i
  have heq_wd := (Real.isEquidistributedModOne_nat_mul_add_iff (α i₀) β₀).mpr hi₀_irr
  have hlim := (Real.isEquidistributedModOne_iff_Ioo _).mp heq_wd x y hx hxy hy
  obtain ⟨N, hN⟩ := (hlim.eventually (eventually_gt_nhds (sub_pos.mpr hxy))).exists
  have hcard_pos : 0 < ((Finset.Icc 1 N).filter fun n : ℕ ↦
      x < Int.fract ((n : ℝ) * α i₀ + β₀) ∧ Int.fract ((n : ℝ) * α i₀ + β₀) < y).card := by
    by_contra h0
    have hzero : ((Finset.Icc 1 N).filter fun n : ℕ ↦
        x < Int.fract ((n : ℝ) * α i₀ + β₀) ∧ Int.fract ((n : ℝ) * α i₀ + β₀) < y).card = 0 :=
      Nat.eq_zero_of_not_pos h0
    rw [hzero, Nat.cast_zero, zero_div] at hN
    exact lt_irrefl 0 hN
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  let a : Fin k → ℕ+ := fun i ↦ if i = i₀ then ⟨n + 1, Nat.succ_pos n⟩ else 1
  refine ⟨a, ?_⟩
  have hsum : ∑ i : Fin k, α i * (a i : ℝ) = (n : ℝ) * α i₀ + β₀ := by
    have hterm : ∀ i : Fin k, α i * (a i : ℝ) = α i + if i = i₀ then (n : ℝ) * α i₀ else 0 :=
      fun i ↦ by
        by_cases hi : i = i₀
        · simp only [a, hi, ↓reduceIte, PNat.mk_coe, Nat.cast_add, Nat.cast_one]; ring
        · simp only [a, hi, ↓reduceIte, PNat.one_coe, Nat.cast_one, mul_one, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, β₀]
    ring
  rw [varphi_def, hsum]
  exact hn.2

/-- For any finite cover of $(\mathbb{N}_+)^k$ and $\mathbb{Q}$-linearly independent
$1, \alpha_0, \dots, \alpha_{k-1}$, some part $F_m$ has $\varphi(F_m)$ dense in an open
subinterval $(x, y) \subseteq (0, 1)$. -/
theorem dense_varphi_of_finite_cover {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) {α : Fin k → ℝ}
    (hα : LinearIndependent ℚ (Fin.cons (1 : ℝ) α)) (F : Fin t → Set (Fin k → ℕ+))
    (hF : (⋃ j : Fin t, F j) = Set.univ) :
    ∃ (m : Fin t) (x y : ℝ), 0 < x ∧ x < y ∧ y < 1 ∧
      Set.Ioo x y ⊆ closure (varphi α '' F m) := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ n : ℕ, 1 ≤ n → n ≤ t → ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧
      ∀ j : Fin t, j.1 < n → Disjoint (Set.Ioo x y) (varphi α '' F j) := by
    intro n
    induction n with
    | zero =>
      intro h1
      omega
    | succ n ih =>
      intro _ hnt
      have hex : ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧
          ∀ j : Fin t, j.1 < n → Disjoint (Set.Ioo x y) (varphi α '' F j) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · exact ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num,
            fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
        · exact ih hn0 (Nat.le_of_succ_le hnt)
      obtain ⟨x, y, hx0, hxy, hy1, hdisj⟩ := hex
      let m : Fin t := ⟨n, hnt⟩
      have hnot_sub := hnot m x y hx0 hxy hy1
      rw [Set.not_subset] at hnot_sub
      obtain ⟨z, hzIoo, hz_ncl⟩ := hnot_sub
      have hopen : IsOpen (Set.Ioo x y ∩ (closure (varphi α '' F m))ᶜ) :=
        isOpen_Ioo.inter isClosed_closure.isOpen_compl
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen z ⟨hzIoo, hz_ncl⟩
      let r' : ℝ := min (r / 2) (min ((z - x) / 2) ((y - z) / 2))
      have hr'_pos : 0 < r' := lt_min (half_pos hr_pos)
        (lt_min (half_pos (sub_pos.mpr hzIoo.1)) (half_pos (sub_pos.mpr hzIoo.2)))
      have hr'_le_r : r' ≤ r / 2 := min_le_left _ _
      have hr'_le_zx : r' ≤ (z - x) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr'_le_yz : r' ≤ (y - z) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨z - r', z + r', by linarith, by linarith, by linarith, fun j hj ↦ ?_⟩
      have hsub_Ioo : Set.Ioo (z - r') (z + r') ⊆ Set.Ioo x y := fun w hw ↦
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact (hdisj j hlt).mono_left hsub_Ioo
      · have hjm : j = m := Fin.ext heq
        subst hjm
        rw [Set.disjoint_left]
        intro w hw hw_img
        have hw_ball : w ∈ Metric.ball z r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
        exact (hr_sub hw_ball).2 (subset_closure hw_img)
  obtain ⟨x, y, hx0, hxy, hy1, hdisj⟩ := hstep t ht le_rfl
  obtain ⟨a, ha⟩ := exists_varphi_mem_Ioo hk hα hx0.le hxy hy1.le
  have ha_univ : a ∈ ⋃ j : Fin t, F j := hF ▸ Set.mem_univ a
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha_univ
  exact Set.disjoint_left.mp (hdisj j j.isLt) ha ⟨a, hj, rfl⟩

/-! ### Finite sums with small nearest-integer distance -/

/-- The set $\mathrm{FS}(x)$ of finite nonempty sums $\sum_{n \in s} x_n$ formed from a sequence
$x : \mathbb{N} \to \mathbb{N}_+$. -/
@[expose] def finiteSums (x : ℕ → ℕ+) : Set ℕ+ :=
  {h : ℕ+ | ∃ s : Finset ℕ, s.Nonempty ∧ (h : ℕ) = ∑ n ∈ s, (x n : ℕ)}

/-- Definitional equality for `finiteSums`. -/
theorem finiteSums_def (x : ℕ → ℕ+) :
    finiteSums x = {h : ℕ+ | ∃ s : Finset ℕ, s.Nonempty ∧ (h : ℕ) = ∑ n ∈ s, (x n : ℕ)} := rfl

/-- Membership characterization for `finiteSums`. -/
@[simp]
theorem mem_finiteSums_iff {x : ℕ → ℕ+} {h : ℕ+} :
    h ∈ finiteSums x ↔ ∃ s : Finset ℕ, s.Nonempty ∧ (h : ℕ) = ∑ n ∈ s, (x n : ℕ) :=
  Iff.rfl

private lemma exists_pnat_gt_distInt_lt {β δ : ℝ} (hβ : Irrational β) (hδ : 0 < δ) (M : ℕ) :
    ∃ n : ℕ+, M < (n : ℕ) ∧ Real.distInt (β * (n : ℝ)) < δ := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le_one : δ' ≤ 1 := (min_le_right δ (1 / 2)).trans (by norm_num)
  have heq := (Real.isEquidistributedModOne_nat_mul_iff β).mpr hβ
  have hlim := (Real.isEquidistributedModOne_iff_Ioo _).mp heq 0 δ' le_rfl hδ'_pos hδ'_le_one
  have hlim_sub : Filter.Tendsto (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter fun k : ℕ ↦
        0 < Int.fract ((k : ℝ) * β) ∧ Int.fract ((k : ℝ) * β) < δ').card : ℝ) / (N : ℝ))
      Filter.atTop (nhds δ') := by simpa only [sub_zero] using hlim
  obtain ⟨N₀, hN₀⟩ :=
    (hlim_sub.eventually (eventually_gt_nhds (half_lt_self hδ'_pos))).exists_forall_of_atTop
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * (M : ℝ)) / δ')
  let N : ℕ := max N₀ (max N₁ 1)
  have hN_ge0 : N₀ ≤ N := le_max_left _ _
  have hN_ge1 : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_pos : 0 < N :=
    lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hratio := hN₀ N hN_ge0
  set S : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ ↦
    0 < Int.fract ((k : ℝ) * β) ∧ Int.fract ((k : ℝ) * β) < δ'
  have hcard_gt_real : (M : ℝ) < (S.card : ℝ) := by
    have hM_lt : (M : ℝ) < (δ' / 2) * (N : ℝ) := by
      have h1 : (2 * (M : ℝ)) / δ' < (N : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN_ge1)
      rw [div_lt_iff₀ hδ'_pos] at h1
      linarith
    have h2 : (δ' / 2) * (N : ℝ) < (S.card : ℝ) := (lt_div_iff₀ hN_cast_pos).mp hratio
    exact hM_lt.trans h2
  have hcard_gt : M < S.card := by exact_mod_cast hcard_gt_real
  have hnot_sub : ¬ S ⊆ Finset.Icc 1 M := fun hsub ↦ by
    have := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 M)
    omega
  obtain ⟨k, hkS, hk_not⟩ := Finset.not_subset.mp hnot_sub
  have hk_mem := Finset.mem_filter.mp hkS
  have hk_Icc := Finset.mem_Icc.mp hk_mem.1
  have hk_gt : M < k := by
    rw [Finset.mem_Icc] at hk_not
    omega
  let kp : ℕ+ := ⟨k, hk_Icc.1⟩
  refine ⟨kp, hk_gt, ?_⟩
  change Real.distInt (β * (k : ℝ)) < δ
  rw [mul_comm β (k : ℝ), Real.distInt_eq_min_fract]
  exact (min_le_left _ _).trans_lt (hk_mem.2.2.trans_le (min_le_left δ (1 / 2)))

private lemma distInt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.distInt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.distInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.distInt_add_le _ _).trans (add_le_add_right ih _)

/-- For every irrational real $\beta$ and $\varepsilon > 0$, there exists a strictly increasing
sequence $x : \mathbb{N} \to \mathbb{N}_+$ such that every finite sum $h \in \mathrm{FS}(x)$
satisfies $\|\beta h\| < \varepsilon$. -/
theorem exists_strictMono_finiteSums_distInt_lt {β ε : ℝ} (hβ : Irrational β) (hε : 0 < ε) :
    ∃ x : ℕ → ℕ+, StrictMono x ∧ ∀ h ∈ finiteSums x, Real.distInt (β * (h : ℝ)) < ε := by
  have hchoice : ∀ n M : ℕ, ∃ k : ℕ+,
      M < (k : ℕ) ∧ Real.distInt (β * (k : ℝ)) < ε / (2 : ℝ) ^ (n + 1) :=
    fun n M ↦ exists_pnat_gt_distInt_lt hβ (by positivity) M
  let x : ℕ → ℕ+ := Nat.rec
    (Classical.choose (hchoice 0 0))
    (fun n prev ↦ Classical.choose (hchoice (n + 1) (prev : ℕ)))
  have hx_lt : ∀ n : ℕ, x n < x (n + 1) := fun n ↦ by
    change (x n : ℕ) < ((Classical.choose (hchoice (n + 1) (x n : ℕ)) : ℕ+) : ℕ)
    exact (Classical.choose_spec (hchoice (n + 1) (x n : ℕ))).1
  have hx_dist : ∀ n : ℕ, Real.distInt (β * (PNat.val (x n) : ℝ)) < ε / (2 : ℝ) ^ (n + 1) := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hchoice 0 0)).2
    | succ n => exact (Classical.choose_spec (hchoice (n + 1) (PNat.val (x n)))).2
  refine ⟨x, strictMono_nat_of_lt_succ hx_lt, fun h hh ↦ ?_⟩
  rw [mem_finiteSums_iff] at hh
  obtain ⟨s, hs_ne, hs_eq⟩ := hh
  have hcast_sum : ((h : ℕ) : ℝ) = ∑ n ∈ s, (PNat.val (x n) : ℝ) := by
    exact_mod_cast hs_eq
  rw [hcast_sum, Finset.mul_sum]
  have htri := distInt_sum_le s (fun n ↦ β * (PNat.val (x n) : ℝ))
  have hsum_lt :
      ∑ n ∈ s, Real.distInt (β * (PNat.val (x n) : ℝ)) < ∑ n ∈ s, ε / (2 : ℝ) ^ (n + 1) :=
    Finset.sum_lt_sum_of_nonempty hs_ne fun n _ ↦ hx_dist n
  let N : ℕ := s.max' hs_ne + 1
  have hs_sub : s ⊆ Finset.range N := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s n hn))
  have hsum_le_range : ∑ n ∈ s, ε / (2 : ℝ) ^ (n + 1) ≤
      ∑ n ∈ Finset.range N, ε / (2 : ℝ) ^ (n + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun n _ _ ↦ by positivity
  have hgeom_le : ∑ n ∈ Finset.range N, ε / (2 : ℝ) ^ (n + 1) ≤ ε := by
    have hrewrite : ∑ n ∈ Finset.range N, ε / (2 : ℝ) ^ (n + 1) =
        (ε / 2) * ∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [pow_succ', inv_pow]; ring
    rw [hrewrite, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
    calc
      (ε / 2) * (((2 : ℝ)⁻¹ ^ N - 1) / ((2 : ℝ)⁻¹ - 1)) =
          ε * (1 - (2 : ℝ)⁻¹ ^ N) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = ε := mul_one ε
  exact htri.trans_lt (hsum_lt.trans_le (hsum_le_range.trans hgeom_le))

/-! ### Circle thickenings, inner sets, and shift stability -/

/-- The $\varepsilon$-thickening
$A_{+\varepsilon} = \{x \in \mathbb{T} : \mathrm{dist}(x, A) < \varepsilon\}$
of a subset $A \subseteq \mathbb{T}$. -/
@[expose] def circleThickening (A : Set UnitAddCircle) (ε : ℝ) : Set UnitAddCircle :=
  {x | ∃ a ∈ A, dist x a < ε}

/-- Definitional equality for `circleThickening`. -/
theorem circleThickening_def (A : Set UnitAddCircle) (ε : ℝ) :
    circleThickening A ε = {x | ∃ a ∈ A, dist x a < ε} := rfl

/-- The $\varepsilon$-interior
$A_{-\varepsilon} = \{x \in A : \forall b \in \partial A,\, \varepsilon < \mathrm{dist}(x, b)\}$
of a subset $A \subseteq \mathbb{T}$ (avoiding empty-frontier pathologies). -/
@[expose] def circleInner (A : Set UnitAddCircle) (ε : ℝ) : Set UnitAddCircle :=
  {x ∈ A | ∀ b ∈ frontier A, ε < dist x b}

/-- Definitional equality for `circleInner`. -/
theorem circleInner_def (A : Set UnitAddCircle) (ε : ℝ) :
    circleInner A ε = {x ∈ A | ∀ b ∈ frontier A, ε < dist x b} := rfl

private lemma coe_image_ball_eq_ball (x₀ ε : ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' Metric.ball x₀ ε = Metric.ball (x₀ : UnitAddCircle) ε := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨y₀, hy₀, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    have hle : |(y₀ - x₀) - round (y₀ - x₀)| ≤ |y₀ - x₀| := by
      simpa [Real.distInt_def] using Real.distInt_le_abs (y₀ - x₀)
    exact hle.trans_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hy₀)
  · intro hy
    obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hy
    refine ⟨y₀ - round (y₀ - x₀), ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      simpa only [sub_right_comm] using hy
    · have hround : ((round (y₀ - x₀) : ℝ) : UnitAddCircle) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨round (y₀ - x₀), by simp⟩
      rw [QuotientAddGroup.mk_sub, hround, sub_zero]

private lemma isPreconnected_ball_unitAddCircle (u : UnitAddCircle) (ε : ℝ) :
    IsPreconnected (Metric.ball u ε) := by
  obtain ⟨u₀, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [← coe_image_ball_eq_ball]
  exact IsPreconnected.image Metric.isPreconnected_ball _ continuous_quotient_mk'.continuousOn

private lemma mem_of_isPreconnected_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {S U : Set X} (hU : IsPreconnected U) {x z : X} (hxU : x ∈ U) (hzU : z ∈ U) (hxS : x ∈ S)
    (hdisj : Disjoint U (frontier S)) : z ∈ S := by
  have hx_int : x ∈ interior S := by
    by_contra hx_nint
    exact Set.disjoint_left.mp hdisj hxU ⟨subset_closure hxS, hx_nint⟩
  have hsub : U ⊆ interior S ∪ (closure S)ᶜ := fun y hyU ↦ by
    by_cases hy_cl : y ∈ closure S
    · left
      by_contra hy_int
      exact Set.disjoint_left.mp hdisj hyU ⟨hy_cl, hy_int⟩
    · exact Or.inr hy_cl
  by_contra hzS
  have hz_nint : z ∉ interior S := fun hz_int ↦ hzS (interior_subset hz_int)
  have hz_ncl : z ∈ (closure S)ᶜ := (hsub hzU).resolve_left hz_nint
  obtain ⟨w, _, hw_int, hw_ncl⟩ :=
    hU (interior S) (closure S)ᶜ isOpen_interior isClosed_closure.isOpen_compl hsub
      ⟨x, hxU, hx_int⟩ ⟨z, hzU, hz_ncl⟩
  exact hw_ncl (subset_closure (interior_subset hw_int))

/-- For any subset $A \subseteq \mathbb{T}$, $\varepsilon > 0$, and shifts
$\sigma, \gamma \in \mathbb{T}$ with $\|\gamma - \sigma\| < \varepsilon$, we have
$(A + \sigma)_{-\varepsilon} \subseteq A + \gamma \subseteq (A + \sigma)_{+\varepsilon}$. -/
theorem circleInner_translate_subset_and_subset_circleThickening (A : Set UnitAddCircle)
    {ε : ℝ} (hε : 0 < ε) (σ γ : UnitAddCircle) (hdist : ‖γ - σ‖ < ε) :
    circleInner ((· + σ) '' A) ε ⊆ (· + γ) '' A ∧
      (· + γ) '' A ⊆ circleThickening ((· + σ) '' A) ε := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [circleInner_def, Set.mem_ofPred_eq] at hx
    obtain ⟨hx_mem, hx_fr⟩ := hx
    let z : UnitAddCircle := x + (σ - γ)
    have hz_ball : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← neg_sub γ σ, norm_neg]
      exact hdist
    have hx_ball : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
    have hdisj : Disjoint (Metric.ball x ε) (frontier ((· + σ) '' A)) := by
      rw [Set.disjoint_left]
      intro b hb_ball hb_fr
      rw [Metric.mem_ball, dist_comm] at hb_ball
      exact absurd (hx_fr b hb_fr) (not_lt_of_gt hb_ball)
    have hz_mem : z ∈ (· + σ) '' A :=
      mem_of_isPreconnected_disjoint_frontier (isPreconnected_ball_unitAddCircle x ε)
        hx_ball hz_ball hx_mem hdisj
    obtain ⟨u, huA, huz⟩ := hz_mem
    change u + σ = z at huz
    refine ⟨u, huA, ?_⟩
    calc u + γ = (u + σ) - σ + γ := by abel
      _ = z - σ + γ := by rw [huz]
      _ = x := by dsimp only [z]; abel
  · obtain ⟨v, hvA, rfl⟩ := hy
    refine ⟨v + σ, ⟨v, hvA, rfl⟩, ?_⟩
    rw [dist_eq_norm, show v + γ - (v + σ) = γ - σ by abel]
    exact hdist

/-! ### Shared dense-shift bridge, higher-dimensional theorem, and Raimi's theorem -/

private lemma exists_band_le_and_shift {k : ℕ} (hk : 1 ≤ k) {x y : ℝ} (hxy : x < y) :
    ∃ (jStar : ℕ) (x₀ : ℕ+),
      (2 : ℝ)⁻¹ ^ (jStar + 1) ≤ (y - x) / 4 ∧
      ∀ t ∈ bandS jStar,
        dist (t : UnitAddCircle)
          ((((x + y) / 2 : ℝ) : UnitAddCircle) +
            (((x₀ : ℕ) : ℝ) * (∑ i : Fin k, chosenAlpha k i) : UnitAddCircle)) < (y - x) / 3 := by
  let δ : ℝ := y - x
  have hδ : 0 < δ := sub_pos.mpr hxy
  let c : ℝ := (x + y) / 2
  have hlim : Filter.Tendsto (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨jStar, hjStar⟩ :=
    (hlim.eventually (eventually_le_nhds (by positivity : 0 < δ / 4))).exists
  let a : ℝ := 1 - (2 : ℝ)⁻¹ ^ jStar
  let b : ℝ := 1 - (2 : ℝ)⁻¹ ^ (jStar + 1)
  let mid : ℝ := (a + b) / 2
  have hab : b - a = (2 : ℝ)⁻¹ ^ (jStar + 1) := by
    dsimp only [a, b]
    have h := one_sub_pow_add_succ_pow jStar
    linarith
  let β : ℝ := ∑ i : Fin k, chosenAlpha k i
  have hβ : Irrational β := irrational_sum_chosenAlpha hk
  have heq := (Real.isEquidistributedModOne_nat_mul_add_iff β (-(mid - c))).mpr hβ
  let η : ℝ := min (δ / 6) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_one : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hlim_Ioo := (Real.isEquidistributedModOne_iff_Ioo _).mp heq 0 η le_rfl hη_pos hη_le_one
  obtain ⟨N, hN⟩ := (hlim_Ioo.eventually (eventually_gt_nhds (by simpa using hη_pos))).exists
  have hcard_pos : 0 < ((Finset.Icc 1 N).filter fun n : ℕ ↦
      0 < Int.fract ((n : ℝ) * β - (mid - c)) ∧ Int.fract ((n : ℝ) * β - (mid - c)) < η).card := by
    by_contra h0
    have hz : ((Finset.Icc 1 N).filter fun n : ℕ ↦
        0 < Int.fract ((n : ℝ) * β - (mid - c)) ∧
          Int.fract ((n : ℝ) * β - (mid - c)) < η).card = 0 :=
      Nat.eq_zero_of_not_pos h0
    simp only [sub_eq_add_neg] at hz hN
    rw [hz, Nat.cast_zero, zero_div] at hN
    exact lt_irrefl 0 hN
  obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_Icc] at hn₀
  let x₀ : ℕ+ := ⟨n₀, hn₀.1.1⟩
  have hdist_mid : dist (mid : UnitAddCircle)
      ((c : UnitAddCircle) + (((x₀ : ℕ) : ℝ) * β : UnitAddCircle)) < δ / 6 := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    have hrew : mid - (c + ((x₀ : ℕ) : ℝ) * β) = -(((n₀ : ℝ) * β + -(mid - c))) := by
      simp only [x₀, PNat.mk_coe]; ring
    rw [hrew, ← Real.distInt_def, Real.distInt_neg, Real.distInt_eq_min_fract]
    exact (min_le_left _ _).trans_lt (hn₀.2.2.trans_le (min_le_left _ _))
  refine ⟨jStar, x₀, hjStar, fun t ht ↦ ?_⟩
  rw [bandS_def, Set.mem_Ioc] at ht
  have htm_le : dist (t : UnitAddCircle) (mid : UnitAddCircle) ≤ δ / 8 := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, ← Real.distInt_def]
    have h1 := Real.distInt_le_abs (t - mid)
    have hlo : a < t := ht.1
    have hhi : t ≤ b := ht.2
    have h2 : |t - mid| ≤ (b - a) / 2 := by
      rw [abs_le]
      dsimp only [mid]
      exact ⟨by linarith, by linarith⟩
    linarith [hab, hjStar]
  exact (dist_triangle (t : UnitAddCircle) (mid : UnitAddCircle) _).trans_lt (by linarith)

/-- Shared dense-shift bridge criterion: for every $r, t, k \ge 1$ and finite cover
$\bigcup_{j=0}^{t-1} F_j = (\mathbb{N}_+)^k$, there exist a color $m$, base shift
$x_0 \in \mathbb{N}_+$, and $\varepsilon > 0$ such that every $h' \in \mathbb{N}$
(including $h' = 0$) satisfying $\|\beta h'\| < \varepsilon$ yields infinitely many elements of
$(F_m + (x_0 + h')\mathbf{1}_k) \cap E_i$ in every piece $E_i$ of `raimiPartition r k`. -/
theorem raimiPartition_dense_shift_criterion {r t k : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (F : Fin t → Set (Fin k → ℕ+)) (hF : (⋃ j : Fin t, F j) = Set.univ) :
    ∃ (m : Fin t) (x₀ : ℕ+) (ε : ℝ), 0 < ε ∧
      ∀ h' : ℕ, Real.distInt ((∑ i : Fin k, chosenAlpha k i) * (h' : ℝ)) < ε →
        ∀ i : Fin r,
          (((fun a : Fin k → ℕ+ ↦
            a + (fun _ ↦ ⟨(x₀ : ℕ) + h', Nat.add_pos_left x₀.pos h'⟩)) '' F m) ∩
              raimiPartition r k i).Infinite := by
  let α : Fin k → ℝ := chosenAlpha k
  let β : ℝ := ∑ i : Fin k, α i
  obtain ⟨m, x, y, hx0, hxy, hy1, hdense⟩ :=
    dense_varphi_of_finite_cover hk ht (chosenAlpha_linearIndependent k) F hF
  let δ : ℝ := y - x
  have hδ : 0 < δ := sub_pos.mpr hxy
  let c : ℝ := (x + y) / 2
  obtain ⟨jStar, x₀, _, hband_ball⟩ := exists_band_le_and_shift hk hxy
  let ε : ℝ := δ / 12
  have hε : 0 < ε := by positivity
  refine ⟨m, x₀, ε, hε, fun h' hh' i ↦ ?_⟩
  let J : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo x y
  let σ : UnitAddCircle := (((x₀ : ℕ) : ℝ) * β : UnitAddCircle)
  let xh : ℕ+ := ⟨(x₀ : ℕ) + h', Nat.add_pos_left x₀.pos h'⟩
  let γ : UnitAddCircle := (((xh : ℕ) : ℝ) * β : UnitAddCircle)
  have hJ_ball : J = Metric.ball (c : UnitAddCircle) (δ / 2) := by
    have hIoo_ball : Set.Ioo x y = Metric.ball c (δ / 2) := by
      ext u
      simp only [Set.mem_Ioo, Metric.mem_ball, Real.dist_eq, abs_lt, c, δ]
      constructor <;> intro hu <;> exact ⟨by linarith, by linarith⟩
    rw [← coe_image_ball_eq_ball, ← hIoo_ball]
  have hshift_ball : (· + σ) '' J = Metric.ball ((c : UnitAddCircle) + σ) (δ / 2) := by
    rw [hJ_ball]
    ext w
    simp only [Set.mem_image, Metric.mem_ball]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using hu
    · intro hw
      refine ⟨w - σ, ?_, sub_add_cancel w σ⟩
      rw [dist_eq_norm, show w - σ - c = w - (c + σ) by abel]
      rw [dist_eq_norm] at hw
      exact hw
  have hband_inner : ∀ t ∈ bandS jStar, (t : UnitAddCircle) ∈ circleInner ((· + σ) '' J) ε := by
    intro t ht
    have ht_ball : (t : UnitAddCircle) ∈ Metric.ball ((c : UnitAddCircle) + σ) (δ / 3) :=
      hband_ball t ht
    rw [Metric.mem_ball] at ht_ball
    rw [circleInner_def, Set.mem_ofPred_eq, hshift_ball]
    refine ⟨Metric.mem_ball.mpr (ht_ball.trans (by linarith)), fun b hb ↦ ?_⟩
    have hb_not_ball : b ∉ Metric.ball ((c : UnitAddCircle) + σ) (δ / 2) := by
      rw [← Metric.isOpen_ball.interior_eq]
      exact hb.2
    rw [Metric.mem_ball, not_lt, dist_comm] at hb_not_ball
    have htri := dist_triangle ((c : UnitAddCircle) + σ) (t : UnitAddCircle) b
    have hcomm := dist_comm (t : UnitAddCircle) ((c : UnitAddCircle) + σ)
    dsimp only [ε]
    linarith
  have hnorm_diff : ‖γ - σ‖ < ε := by
    dsimp only [γ, σ, xh]
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, ← Real.distInt_def, PNat.mk_coe]
    have hrew : ((((x₀ : ℕ) + h' : ℕ) : ℝ) * β - ((x₀ : ℕ) : ℝ) * β) = β * (h' : ℝ) := by
      push_cast; ring
    rw [hrew]
    exact hh'
  have hsub_gamma : circleInner ((· + σ) '' J) ε ⊆ (· + γ) '' J :=
    (circleInner_translate_subset_and_subset_circleThickening J hε σ γ hnorm_diff).1
  let lo : ℝ := 1 - (2 : ℝ)⁻¹ ^ jStar + (i.1 : ℝ) * ((2 : ℝ)⁻¹ ^ (jStar + 1) / (r : ℝ))
  let hi : ℝ :=
    1 - (2 : ℝ)⁻¹ ^ jStar + ((i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (jStar + 1) / (r : ℝ))
  have hlo_lt_hi : lo < hi := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have htau_pos : 0 < (2 : ℝ)⁻¹ ^ (jStar + 1) / (r : ℝ) := by positivity
    dsimp only [lo, hi]
    push_cast
    nlinarith
  have hIoo_sub_tile : Set.Ioo lo hi ⊆ tileT r jStar i := fun w hw ↦ by
    rw [tileT_def, Set.mem_Ioc]
    exact ⟨hw.1, hw.2.le⟩
  have hIoo_sub_Ioo : Set.Ioo lo hi ⊆ Set.Ioo 0 1 :=
    hIoo_sub_tile.trans ((tileT_subset_bandS r jStar i).trans (bandS_subset_Ioo jStar))
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo lo hi
  have hU_sub : U ⊆ (· + γ) '' J := by
    rintro _ ⟨w, hw, rfl⟩
    exact hsub_gamma (hband_inner w (tileT_subset_bandS r jStar i (hIoo_sub_tile hw)))
  let g : (Fin k → ℕ+) → UnitAddCircle := fun a ↦ (varphi α a : UnitAddCircle)
  let F' : Set (Fin k → ℕ+) := (fun a ↦ a + (fun _ ↦ xh)) '' F m
  have hg_img : (· + γ) '' (g '' F m) = g '' F' := by
    ext z
    simp only [Set.mem_image, F']
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a + (fun _ ↦ xh), ⟨a, ha, rfl⟩, ?_⟩
      dsimp only [g]
      rw [coe_varphi_add_diag α a xh, mul_comm β _]
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨g a, ⟨a, ha, rfl⟩, ?_⟩
      dsimp only [g]
      rw [coe_varphi_add_diag α a xh, mul_comm β _]
  have hJ_cl : J ⊆ closure (g '' F m) := by
    rintro _ ⟨w, hw, rfl⟩
    have hsub : ((↑) : ℝ → UnitAddCircle) '' closure (varphi α '' F m) ⊆
        closure (((↑) : ℝ → UnitAddCircle) '' (varphi α '' F m)) :=
      image_closure_subset_closure_image continuous_quotient_mk'
    have himg_eq : ((↑) : ℝ → UnitAddCircle) '' (varphi α '' F m) = g '' F m := by
      ext z; simp [g]
    rw [himg_eq] at hsub
    exact hsub ⟨w, hdense hw, rfl⟩
  have hU_cl : U ⊆ closure (g '' F') := by
    refine hU_sub.trans ?_
    rw [← hg_img]
    have hsub := image_closure_subset_closure_image (continuous_id.add continuous_const :
      Continuous fun z : UnitAddCircle ↦ z + γ) (s := g '' F m)
    exact (Set.image_mono hJ_cl).trans hsub
  have hU_open : IsOpen U := QuotientAddGroup.isOpenMap_coe (Set.Ioo lo hi) isOpen_Ioo
  have hInj : Set.InjOn ((↑) : ℝ → UnitAddCircle) (Set.Ioo lo hi) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁' : w₁ ∈ Set.Ico 0 (0 + 1) :=
      ⟨(hIoo_sub_Ioo hw₁).1.le, by simpa using (hIoo_sub_Ioo hw₁).2⟩
    have hw₂' : w₂ ∈ Set.Ico 0 (0 + 1) :=
      ⟨(hIoo_sub_Ioo hw₂).1.le, by simpa using (hIoo_sub_Ioo hw₂).2⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hw₁' hw₂').mp heq
  have hU_inf : U.Infinite := (Set.Ioo_infinite hlo_lt_hi).image hInj
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hinter_sub : g '' F' ∩ U ⊆ g '' (F' ∩ raimiPartition r k i) := by
    rintro z ⟨⟨b, hbF', rfl⟩, w, hw_Ioo, hwb⟩
    refine ⟨b, ⟨hbF', ?_⟩, rfl⟩
    have hb_Ico : varphi α b ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨varphi_nonneg α b, by simpa using varphi_lt_one α b⟩
    have hw_Ico : w ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨(hIoo_sub_Ioo hw_Ioo).1.le, by simpa using (hIoo_sub_Ioo hw_Ioo).2⟩
    have hphi_eq : varphi α b = w :=
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico hw_Ico hb_Ico).mp hwb).symm
    rw [mem_raimiPartition_iff hr hk i b]
    exact ⟨jStar, hphi_eq ▸ hIoo_sub_tile hw_Ioo⟩
  have hinter_fin : (g '' F' ∩ U).Finite := (hfin.image g).subset hinter_sub
  have hdiff_open : IsOpen (U \ (g '' F' ∩ U)) := hU_open.sdiff hinter_fin.isClosed
  have hdiff_ne : (U \ (g '' F' ∩ U)).Nonempty := (hU_inf.sdiff hinter_fin).nonempty
  obtain ⟨z, hzU, hz_n⟩ := hdiff_ne
  obtain ⟨y', hy'1, hy'2⟩ := mem_closure_iff.mp (hU_cl hzU) (U \ (g '' F' ∩ U)) hdiff_open
    ⟨hzU, hz_n⟩
  exact hy'1.2 ⟨hy'2, hy'1.1⟩

/-- Higher-dimensional diagonal Raimi theorem: for every $r, t, k \ge 1$, there exists an
$r$-partition $(E_i)_{i \in \mathrm{Fin}\,r}$ of $(\mathbb{N}_+)^k$ such that for any $t$-coloring
$(F_j)_{j \in \mathrm{Fin}\,t}$ of $(\mathbb{N}_+)^k$, some $F_m$, $x_0 \in \mathbb{N}_+$, and
strictly increasing sequence $(x_n)_{n \ge 0}$ satisfy that $(F_m + (x_0 + h)\mathbf{1}_k) \cap E_i$
is infinite for every $h \in \mathrm{FS}(x)$ and every $i \in \mathrm{Fin}\,r$. -/
theorem theorem_HD {r t k : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    ∃ E : Fin r → Set (Fin k → ℕ+),
      Set.PairwiseDisjoint Set.univ E ∧ (⋃ i : Fin r, E i) = Set.univ ∧
      ∀ F : Fin t → Set (Fin k → ℕ+), (⋃ j : Fin t, F j) = Set.univ →
        ∃ (m : Fin t) (x₀ : ℕ+) (x : ℕ → ℕ+), StrictMono x ∧
          ∀ h ∈ finiteSums x, ∀ i : Fin r,
            (((fun a : Fin k → ℕ+ ↦ a + (fun _ ↦ x₀ + h)) '' F m) ∩ E i).Infinite := by
  refine ⟨raimiPartition r k, raimiPartition_pairwiseDisjoint r k,
    raimiPartition_iUnion_eq_univ hr, fun F hF ↦ ?_⟩
  obtain ⟨m, x₀, ε, hε, hcrit⟩ := raimiPartition_dense_shift_criterion hr ht hk F hF
  obtain ⟨x, hx_mono, hx_dist⟩ :=
    exists_strictMono_finiteSums_distInt_lt (irrational_sum_chosenAlpha hk) hε
  refine ⟨m, x₀, x, hx_mono, fun h hh i ↦ ?_⟩
  have hcrit_i := hcrit (h : ℕ) (hx_dist h hh) i
  have hshift_eq : (fun a : Fin k → ℕ+ ↦
      a + (fun _ ↦ (⟨(x₀ : ℕ) + (h : ℕ), Nat.add_pos_left x₀.pos (h : ℕ)⟩ : ℕ+))) =
      fun a : Fin k → ℕ+ ↦ a + (fun _ ↦ x₀ + h) := by
    ext a j
    rfl
  rwa [← hshift_eq]

/-- Raimi's theorem: there exists a subset $E \subseteq \mathbb{N}_+$ such that for every $t \ge 1$
and every $t$-coloring $\mathbb{N}_+ = \bigcup_{j=0}^{t-1} F_j$, there exist a color $m$ and a
shift $k \in \mathbb{N}_+$ such that both $(F_m + k) \cap E$ and $(F_m + k) \setminus E$ are
infinite. -/
theorem theorem_raimi :
    ∃ E : Set ℕ+, ∀ t : ℕ, 1 ≤ t → ∀ F : Fin t → Set ℕ+,
      (⋃ j : Fin t, F j) = Set.univ →
      ∃ (m : Fin t) (k : ℕ+),
        (((fun a : ℕ+ ↦ a + k) '' F m) ∩ E).Infinite ∧
        (((fun a : ℕ+ ↦ a + k) '' F m) \ E).Infinite := by
  let E : Set ℕ+ := {n : ℕ+ | (fun _ : Fin 1 ↦ n) ∈ raimiPartition 2 1 0}
  refine ⟨E, fun t ht F hF ↦ ?_⟩
  let F' : Fin t → Set (Fin 1 → ℕ+) := fun j ↦ {a | a 0 ∈ F j}
  have hF' : (⋃ j : Fin t, F' j) = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ ?_
    have ha : a 0 ∈ ⋃ j : Fin t, F j := hF ▸ Set.mem_univ (a 0)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨m, x₀, ε, hε, hcrit⟩ :=
    raimiPartition_dense_shift_criterion (r := 2) (t := t) (k := 1) (by omega) ht (le_refl 1) F' hF'
  obtain ⟨x, _, hx_dist⟩ :=
    exists_strictMono_finiteSums_distInt_lt (irrational_sum_chosenAlpha (le_refl 1)) hε
  let h₁ : ℕ+ := x 0
  have hh₁ : h₁ ∈ finiteSums x := ⟨{0}, Finset.singleton_nonempty 0, by simp [h₁]⟩
  let k : ℕ+ := x₀ + h₁
  let k' : ℕ+ := ⟨(x₀ : ℕ) + (h₁ : ℕ), Nat.add_pos_left x₀.pos (h₁ : ℕ)⟩
  have hk'_eq : k' = k := Subtype.ext rfl
  have hconst_eq : ∀ b : Fin 1 → ℕ+, (fun _ : Fin 1 ↦ b 0) = b := fun b ↦ by
    ext i; simp [Fin.eq_zero i]
  have hinj : Set.InjOn (fun a : Fin 1 → ℕ+ ↦ a 0) Set.univ := fun a _ b _ h ↦ by
    ext i; simp [Fin.eq_zero i, h]
  refine ⟨m, k, ?_, ?_⟩
  · have hinf0 : (((fun a : Fin 1 → ℕ+ ↦ a + (fun _ ↦ k')) '' F' m) ∩
        raimiPartition 2 1 0).Infinite := hcrit (h₁ : ℕ) (hx_dist h₁ hh₁) 0
    have himg0 : (fun a : Fin 1 → ℕ+ ↦ a 0) ''
        (((fun a : Fin 1 → ℕ+ ↦ a + (fun _ ↦ k')) '' F' m) ∩ raimiPartition 2 1 0) ⊆
        ((fun a : ℕ+ ↦ a + k) '' F m) ∩ E := by
      rintro _ ⟨a, ⟨⟨b, hbF', rfl⟩, ha0⟩, rfl⟩
      refine ⟨⟨b 0, hbF', ?_⟩, ?_⟩
      · dsimp only
        rw [Pi.add_apply, hk'_eq]
      · dsimp only [E]
        rw [Set.mem_ofPred_eq, hconst_eq]
        exact ha0
    exact (hinf0.image (hinj.mono (Set.subset_univ _))).mono himg0
  · have hinf1 : (((fun a : Fin 1 → ℕ+ ↦ a + (fun _ ↦ k')) '' F' m) ∩
        raimiPartition 2 1 1).Infinite := hcrit (h₁ : ℕ) (hx_dist h₁ hh₁) 1
    have himg1 : (fun a : Fin 1 → ℕ+ ↦ a 0) ''
        (((fun a : Fin 1 → ℕ+ ↦ a + (fun _ ↦ k')) '' F' m) ∩ raimiPartition 2 1 1) ⊆
        ((fun a : ℕ+ ↦ a + k) '' F m) \ E := by
      rintro _ ⟨a, ⟨⟨b, hbF', rfl⟩, ha1⟩, rfl⟩
      refine ⟨⟨b 0, hbF', ?_⟩, fun haE ↦ ?_⟩
      · dsimp only
        rw [Pi.add_apply, hk'_eq]
      · dsimp only [E] at haE
        rw [Set.mem_ofPred_eq, hconst_eq] at haE
        exact Set.disjoint_left.mp
          (raimiPartition_pairwiseDisjoint 2 1 (Set.mem_univ 0) (Set.mem_univ 1) (by decide))
          haE ha1
    exact (hinf1.image (hinj.mono (Set.subset_univ _))).mono himg1

end Papers.arxiv_2511_06650

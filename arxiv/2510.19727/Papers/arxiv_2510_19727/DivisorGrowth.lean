module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie and Wouter van Doorn,
"Resolution of two conjectures by Erdős and Hall concerning separable numbers",
arXiv:2510.19727 (v2), https://arxiv.org/abs/2510.19727.
Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumberTheory.Sieve.IntervalDivisorFree
public import Papers.arxiv_2510_19727.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.NatDivisors

/-!
# Consecutive-Divisor Growth Sets and Positive Density Bounds

This module formalizes Lemma 4 and Lemma 5 of Section 2 of Cambie and van Doorn
(`arXiv:2510.19727v2`, lines 129–161). Using the explicit Selberg-sieve upper bound on integers
avoiding divisors in $[y, z]$, we define the set $S$ of positive integers $n$ whose ordered
divisors $1 = d_1 < \dots < d_{\tau(n)} = n$ satisfy $d_j \le \exp(\max(C, d_{j - 1}))$ for
$C = \log 2 \cdot 2^{t - 2}$, and prove that $|S(x)| > x / 2$ for every integer $x \ge 1$.

## Main declarations

* `Papers.arxiv_2510_19727.exists_const_card_no_divisor_Icc_le`: existential divisor-avoidance
  formulation of the interval sieve upper bound $c x \log y / \log z$ for $2 \le y \le z \le x$.
* `Papers.arxiv_2510_19727.divisorExpBoundedSet`,
  `Papers.arxiv_2510_19727.mem_divisorExpBoundedSet_iff_consecutive`,
  `Papers.arxiv_2510_19727.divisorExpBoundedFinset`: general $C$-parameterized
  consecutive-divisor growth set and its prefix finset on $[1, x]$.
* `Papers.arxiv_2510_19727.separableExpShift`,
  `Papers.arxiv_2510_19727.separableExpShift_eq_fifty`,
  `Papers.arxiv_2510_19727.separableExpShift_cast_eq_max`,
  `Papers.arxiv_2510_19727.separableCutoffC`,
  `Papers.arxiv_2510_19727.separableBaseSet`,
  `Papers.arxiv_2510_19727.separableBaseFinset`: canonical shift $t$, cutoff
  $C = \log 2 \cdot 2^{t - 2}$, consecutive-divisor set $S$, and prefix finset $S(x)$.
* `Papers.arxiv_2510_19727.half_lt_card_divisorExpBoundedFinset_of_bound`,
  `Papers.arxiv_2510_19727.half_lt_card_separableBaseFinset`: more than half of all positive
  integers up to $x$ belong to $S(x)$ ($|S(x)| > x / 2$ for $x \ge 1$).

## Source correspondence

* Section 2, Lemma 4 (lines 129–131):
  `exists_const_card_no_divisor_Icc_le` (via `Nat.exists_const_card_intervalDivisorFreeFinset_le`
  and `Nat.card_intervalDivisorFreeFinset_le`).
* Section 2, definitions of $t$, $C$, $S$, and $S(x)$ (line 133):
  `divisorExpBoundedSet`,
  `mem_divisorExpBoundedSet_iff_consecutive`, `divisorExpBoundedFinset`,
  `separableExpShift`, `separableExpShift_eq_fifty`, `separableExpShift_cast_eq_max`,
  `separableCutoffC`, `separableBaseSet`, `separableBaseFinset`.
* Section 2, Lemma 5 (lines 135–161):
  `half_lt_card_divisorExpBoundedFinset_of_bound`, `half_lt_card_separableBaseFinset`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_19727

/-! ### Interval divisor-avoidance bound -/

/-- Existential divisor-avoidance form of the interval sieve bound: there exists an absolute
constant $c > 0$ such that for all real $2 \le y \le z \le x$, at most $c x \log y / \log z$
positive integers $n \le x$ fail to have a divisor in $[y, z]$. -/
theorem exists_const_card_no_divisor_Icc_le :
    ∃ c : ℝ, 0 < c ∧ ∀ {x y z : ℝ}, 2 ≤ y → y ≤ z → z ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ ¬ ∃ d ∈ n.divisors, y ≤ (d : ℝ) ∧ (d : ℝ) ≤ z)).card : ℝ) ≤
        c * x * Real.log y / Real.log z := by
  obtain ⟨c, hc, hbound⟩ := Nat.exists_const_card_intervalDivisorFreeFinset_le
  refine ⟨c, hc, fun hy hyz hzx ↦ ?_⟩
  rw [show (Finset.Icc 1 ⌊_⌋₊).filter (fun n : ℕ ↦ ¬ ∃ d ∈ n.divisors, _ ≤ (d : ℝ) ∧ (d : ℝ) ≤ _) =
    Nat.intervalDivisorFreeFinset _ _ _ by
      rw [Nat.intervalDivisorFreeFinset_def]
      exact Finset.filter_congr fun _ _ ↦ by push Not; rfl]
  exact hbound hy hyz hzx

/-! ### Consecutive-divisor growth set $S$, cutoff $C$, shift $t$, and prefix finset $S(x)$ -/

/-- Set of positive integers $n$ whose ordered divisors $1 = d_0 < d_1 < \dots < d_{\tau(n) - 1}$
satisfy $d_j \le \exp(\max(C, d_{j - 1}))$ for every $1 \le j < \tau(n)$. -/
@[expose] def divisorExpBoundedSet (C : ℝ) : Set ℕ :=
  {n : ℕ | 0 < n ∧
    ∀ j : Fin n.divisors.card, 1 ≤ (j : ℕ) →
      let d := n.divisors.orderEmbOfFin rfl
      (d j : ℝ) ≤ Real.exp (max C (d ⟨(j : ℕ) - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩ : ℝ))}

/-- Definitional unfolding of `divisorExpBoundedSet`. -/
theorem divisorExpBoundedSet_def (C : ℝ) :
    divisorExpBoundedSet C =
      {n : ℕ | 0 < n ∧
        ∀ j : Fin n.divisors.card, 1 ≤ (j : ℕ) →
          let d := n.divisors.orderEmbOfFin rfl
          (d j : ℝ) ≤
            Real.exp (max C (d ⟨(j : ℕ) - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩ : ℝ))} := rfl

/-- Membership characterization of `divisorExpBoundedSet`. -/
@[simp, grind =]
theorem mem_divisorExpBoundedSet_iff {C : ℝ} {n : ℕ} :
    n ∈ divisorExpBoundedSet C ↔
      0 < n ∧ ∀ j : Fin n.divisors.card, 1 ≤ (j : ℕ) →
        let d := n.divisors.orderEmbOfFin rfl
        (d j : ℝ) ≤
          Real.exp (max C (d ⟨(j : ℕ) - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩ : ℝ)) := Iff.rfl

/-- Characterization of `divisorExpBoundedSet` directly via consecutive divisors $d_1 < d_2$ of
$n$ with no divisor strictly between them. -/
theorem mem_divisorExpBoundedSet_iff_consecutive {C : ℝ} {n : ℕ} :
    n ∈ divisorExpBoundedSet C ↔
      0 < n ∧ ∀ d₁ ∈ n.divisors, ∀ d₂ ∈ n.divisors, d₁ < d₂ →
        (∀ d ∈ n.divisors, d₁ < d → d₂ ≤ d) →
        (d₂ : ℝ) ≤ Real.exp (max C (d₁ : ℝ)) := by
  rw [mem_divisorExpBoundedSet_iff]
  refine and_congr_right fun _ ↦ ?_
  let emb := n.divisors.orderEmbOfFin rfl
  have hrange : Set.range emb = (n.divisors : Set ℕ) := Finset.range_orderEmbOfFin n.divisors rfl
  constructor
  · intro hfin d₁ hd₁ d₂ hd₂ hlt hmin
    rcases (hrange.symm ▸ hd₁ : d₁ ∈ Set.range emb) with ⟨i₁, rfl⟩
    rcases (hrange.symm ▸ hd₂ : d₂ ∈ Set.range emb) with ⟨i₂, rfl⟩
    have hi_lt : i₁ < i₂ := emb.lt_iff_lt.mp hlt
    let i₂' : Fin n.divisors.card := ⟨(i₂ : ℕ) - 1, (Nat.sub_le _ _).trans_lt i₂.isLt⟩
    have hi₁_le : i₁ ≤ i₂' := Fin.le_def.mpr (by dsimp [i₂']; omega)
    have hi₁_eq : i₁ = i₂' := by
      rcases lt_or_eq_of_le hi₁_le with hlt' | heq
      · have hle' := emb.le_iff_le.mp (hmin (emb i₂')
          (Finset.orderEmbOfFin_mem n.divisors rfl i₂') (emb.lt_iff_lt.mpr hlt'))
        have : (i₂ : ℕ) ≤ (i₂ : ℕ) - 1 := Fin.le_def.mp hle'
        omega
      · exact heq
    simpa [emb, hi₁_eq] using hfin i₂ (by omega)
  · intro hconsec j hj1
    let j' : Fin n.divisors.card := ⟨(j : ℕ) - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩
    have hj'_lt : j' < j := Fin.lt_def.mpr (by dsimp [j']; omega)
    refine hconsec (emb j') (Finset.orderEmbOfFin_mem n.divisors rfl j')
      (emb j) (Finset.orderEmbOfFin_mem n.divisors rfl j) (emb.lt_iff_lt.mpr hj'_lt)
      fun d hd hlt ↦ ?_
    rcases (hrange.symm ▸ hd : d ∈ Set.range emb) with ⟨k, rfl⟩
    have hk : (j : ℕ) - 1 < (k : ℕ) := Fin.lt_def.mp (emb.lt_iff_lt.mp hlt)
    exact emb.le_iff_le.mpr (Fin.le_def.mpr (by omega))

/-- The unit integer $1$ belongs to `divisorExpBoundedSet C` for every $C \in \mathbb{R}$. -/
theorem one_mem_divisorExpBoundedSet (C : ℝ) : 1 ∈ divisorExpBoundedSet C := by
  rw [mem_divisorExpBoundedSet_iff_consecutive]
  refine ⟨zero_lt_one, fun d₁ hd₁ d₂ hd₂ hlt _ ↦ ?_⟩
  rw [Nat.divisors_one, Finset.mem_singleton] at hd₁ hd₂; omega

/-- Every positive integer $n \le \exp(C)$ belongs to `divisorExpBoundedSet C`. -/
theorem mem_divisorExpBoundedSet_of_le_exp {C : ℝ} {n : ℕ} (hn : 0 < n)
    (hle : (n : ℝ) ≤ Real.exp C) : n ∈ divisorExpBoundedSet C := by
  rw [mem_divisorExpBoundedSet_iff_consecutive]
  refine ⟨hn, fun d₁ _ d₂ hd₂ _ _ ↦ ?_⟩
  have hd₂_le : (d₂ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd₂)
  exact hd₂_le.trans (hle.trans (Real.exp_le_exp.mpr (le_max_left C (d₁ : ℝ))))

/-- Noncomputable decidability of membership in `divisorExpBoundedSet`. -/
noncomputable instance instDecidableMemDivisorExpBoundedSet (C : ℝ) (n : ℕ) :
    Decidable (n ∈ divisorExpBoundedSet C) :=
  Classical.propDecidable _

/-- Finite prefix subset $\{1 \le n \le x : n \in \mathrm{divisorExpBoundedSet}\ C\}$. -/
@[expose] noncomputable def divisorExpBoundedFinset (C : ℝ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (· ∈ divisorExpBoundedSet C)

/-- Definitional unfolding of `divisorExpBoundedFinset`. -/
theorem divisorExpBoundedFinset_def (C : ℝ) (x : ℕ) :
    divisorExpBoundedFinset C x = (Finset.Icc 1 x).filter (· ∈ divisorExpBoundedSet C) := rfl

/-- Membership characterization of `divisorExpBoundedFinset`. -/
@[simp, grind =]
theorem mem_divisorExpBoundedFinset_iff {C : ℝ} {x n : ℕ} :
    n ∈ divisorExpBoundedFinset C x ↔ (1 ≤ n ∧ n ≤ x) ∧ n ∈ divisorExpBoundedSet C := by
  rw [divisorExpBoundedFinset_def, Finset.mem_filter, Finset.mem_Icc]

/-- Canonical exponent shift $t := \max(\lceil 5 + 3 \log c_0 \rceil_+, 50)$, where $c_0$ is the
explicit interval sieve constant `Nat.intervalDivisorFreeConst`. -/
@[expose] noncomputable def separableExpShift : ℕ :=
  max ⌈5 + 3 * Real.log Nat.intervalDivisorFreeConst⌉₊ 50

/-- Definitional unfolding of `separableExpShift`. -/
theorem separableExpShift_def :
    separableExpShift = max ⌈5 + 3 * Real.log Nat.intervalDivisorFreeConst⌉₊ 50 := rfl

/-- Exact evaluation `separableExpShift = 50` from
`Nat.five_add_three_mul_log_intervalDivisorFreeConst_le_fifty`. -/
theorem separableExpShift_eq_fifty : separableExpShift = 50 := by
  rw [separableExpShift_def]
  exact max_eq_right
    (Nat.ceil_le.mpr
      (by exact_mod_cast Nat.five_add_three_mul_log_intervalDivisorFreeConst_le_fifty))

/-- Exact real-valued identity $(t : \mathbb{R}) = \max(5 + 3 \log c_0, 50)$ with zero rounding
discrepancy. -/
theorem separableExpShift_cast_eq_max :
    (separableExpShift : ℝ) = max (5 + 3 * Real.log Nat.intervalDivisorFreeConst) 50 := by
  rw [separableExpShift_eq_fifty,
    max_eq_right Nat.five_add_three_mul_log_intervalDivisorFreeConst_le_fifty]; norm_num

/-- Canonical cutoff $C := \log 2 \cdot 2^{t - 2}$ governing consecutive-divisor growth in $S$. -/
@[expose] noncomputable def separableCutoffC : ℝ :=
  Real.log 2 * (2 : ℝ) ^ (separableExpShift - 2)

/-- Definitional unfolding of `separableCutoffC`. -/
theorem separableCutoffC_def :
    separableCutoffC = Real.log 2 * (2 : ℝ) ^ (separableExpShift - 2) := rfl

/-- Canonical consecutive-divisor growth set $S := \mathrm{divisorExpBoundedSet}(C)$. -/
@[expose] noncomputable def separableBaseSet : Set ℕ :=
  divisorExpBoundedSet separableCutoffC

/-- Definitional unfolding of `separableBaseSet`. -/
theorem separableBaseSet_def : separableBaseSet = divisorExpBoundedSet separableCutoffC := rfl

/-- Membership characterization of `separableBaseSet`. -/
@[simp, grind =]
theorem mem_separableBaseSet_iff {n : ℕ} :
    n ∈ separableBaseSet ↔ n ∈ divisorExpBoundedSet separableCutoffC := Iff.rfl

/-- Canonical prefix finset $S(x) := \{1 \le n \le x : n \in S\}$. -/
@[expose] noncomputable def separableBaseFinset (x : ℕ) : Finset ℕ :=
  divisorExpBoundedFinset separableCutoffC x

/-- Definitional unfolding of `separableBaseFinset`. -/
theorem separableBaseFinset_def (x : ℕ) :
    separableBaseFinset x = divisorExpBoundedFinset separableCutoffC x := rfl

/-- Membership characterization of `separableBaseFinset`. -/
@[simp, grind =]
theorem mem_separableBaseFinset_iff {x n : ℕ} :
    n ∈ separableBaseFinset x ↔ (1 ≤ n ∧ n ≤ x) ∧ n ∈ separableBaseSet := by
  rw [separableBaseFinset_def, mem_divisorExpBoundedFinset_iff, mem_separableBaseSet_iff]

/-! ### Lower bound $|S(x)| > x / 2$ for consecutive-divisor growth sets -/

/-- Lower bounds $100 < C$ and $5 c^2 < C$ for $C = \log 2 \cdot 2^{t - 2}$ whenever $c > 0$,
$t \ge 50$, and $5 + 3 \log c \le t$. -/
private lemma one_hundred_and_five_mul_sq_lt_cutoff {c : ℝ} (hc : 0 < c) {t : ℕ} (ht50 : 50 ≤ t)
    (htc : 5 + 3 * Real.log c ≤ (t : ℝ)) :
    100 < Real.log 2 * (2 : ℝ) ^ (t - 2) ∧ 5 * c ^ 2 < Real.log 2 * (2 : ℝ) ^ (t - 2) := by
  set C : ℝ := Real.log 2 * (2 : ℝ) ^ (t - 2)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h100 : 100 < C := by
    have hpow : (2 : ℝ) ^ (48 : ℕ) ≤ (2 : ℝ) ^ (t - 2) :=
      pow_le_pow_right₀ one_le_two (by omega)
    nlinarith [show (100 : ℝ) < 0.69 * (2 : ℝ) ^ (48 : ℕ) by norm_num,
      show (0 : ℝ) < (2 : ℝ) ^ (48 : ℕ) by positivity]
  refine ⟨h100, ?_⟩
  by_cases hc1 : c ≤ 1
  · nlinarith
  · push Not at hc1
    have hlogc_pos : 0 < Real.log c := Real.log_pos hc1
    have ht_sub : 3 + 3 * Real.log c ≤ ((t - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ t)]; push_cast; linarith
    have h1 : (2 : ℝ) ^ (3 + 3 * Real.log c) ≤ (2 : ℝ) ^ (t - 2) := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le one_le_two ht_sub
    have h2 : (8 : ℝ) * c ^ 2 ≤ (2 : ℝ) ^ (3 + 3 * Real.log c) := by
      rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num,
        Real.rpow_def_of_pos two_pos]
      have h2logc : c ^ 2 = Real.exp (2 * Real.log c) := by
        rw [show (2 : ℝ) * Real.log c = ((2 : ℕ) : ℝ) * Real.log c by norm_num,
          Real.exp_nat_mul, Real.exp_log hc]
      have hexp : c ^ 2 ≤ Real.exp (Real.log 2 * (3 * Real.log c)) :=
        h2logc ▸ Real.exp_le_exp.mpr (by nlinarith)
      linarith
    nlinarith [h2.trans h1, sq_pos_of_pos hc]

/-- Elementary growth bound $4 u \log C < C ^ u$ for all $C > 100$ and $u \ge 1 / 2$. -/
private lemma four_mul_log_lt_rpow_of_half_le {C u : ℝ} (hC : 100 < C) (hu : 1 / 2 ≤ u) :
    4 * u * Real.log C < C ^ u := by
  have hC_pos : 0 < C := by linarith
  set R : ℝ := Real.sqrt C
  have h10_sq : (10 : ℝ) = Real.sqrt 100 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR_gt10 : 10 < R := h10_sq ▸ Real.sqrt_lt_sqrt (by norm_num) hC
  have hR_pos : 0 < R := by linarith
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have h4logR : 4 * Real.log R < R := by
    have hsplit : Real.log R = Real.log 8 + Real.log (R / 8) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < R / 8 by positivity)]
  have h2logC : 2 * Real.log C < R := by
    have hC_sq : C = R ^ (2 : ℕ) := (Real.sq_sqrt hC_pos.le).symm
    have hlogC : Real.log C = 2 * Real.log R := by rw [hC_sq, Real.log_pow]; norm_num
    linarith
  have hlogC_gt2 : 2 < Real.log C := by
    have hexp2 : Real.exp 2 < C := by
      have he2 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by simp [← Real.exp_nat_mul]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2
  set s : ℝ := 2 * u - 1
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  have hu_eq : u = (1 + s) / 2 := by dsimp [s]; ring
  have hlhs : 4 * u * Real.log C < R * (1 + s) := by
    rw [hu_eq]; nlinarith [show 0 < 1 + s by linarith]
  have hrhs : R * (1 + s) ≤ C ^ u := by
    rw [hu_eq, show (1 + s) / 2 = (1 : ℝ) / 2 + s / 2 by ring, Real.rpow_add hC_pos,
      ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos hC_pos]
    exact mul_le_mul_of_nonneg_left
      ((by linarith [Real.add_one_le_exp s] : 1 + s ≤ Real.exp s).trans
        (Real.exp_le_exp.mpr (by nlinarith))) hR_pos.le
  exact hlhs.trans_le hrhs

/-- Finite sum bound $\sum_{i=0}^l C^{-2^{i - 1}} < C^{-1/2} + C^{-1} + (C^2 - 1)^{-1}$ for all
$C > 100$ and $l \in \mathbb{N}$. -/
private lemma sum_range_inv_rpow_two_pow_lt {C : ℝ} (hC : 100 < C) (l : ℕ) :
    (∑ i ∈ Finset.range (l + 1), 1 / C ^ ((2 : ℝ) ^ ((i : ℝ) - 1))) <
      1 / Real.sqrt C + 1 / C + 1 / (C ^ 2 - 1) := by
  have hC_pos : 0 < C := by linarith
  have hC1 : 1 ≤ C := by linarith
  let f : ℕ → ℝ := fun i ↦ 1 / C ^ ((2 : ℝ) ^ ((i : ℝ) - 1))
  have hf0 : f 0 = 1 / Real.sqrt C := by
    dsimp [f]; push_cast
    rw [show (0 : ℝ) - 1 = -1 by ring, show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have hf1 : f 1 = 1 / C := by
    dsimp [f]; push_cast; rw [sub_self, Real.rpow_zero, Real.rpow_one]
  have hC2_pos : 0 < C ^ 2 - 1 := by nlinarith
  rcases l with _ | _ | m
  · rw [zero_add, Finset.range_one, Finset.sum_singleton]
    change f 0 < _; rw [hf0]
    linarith [show 0 < 1 / C + 1 / (C ^ 2 - 1) by positivity]
  · rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    change f 0 + f 1 < _; rw [hf0, hf1]
    linarith [show 0 < 1 / (C ^ 2 - 1) by positivity]
  · have hsplit : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 3), f i =
        f 0 + f 1 + ∑ j ∈ Finset.range (k + 1), f (j + 2) := by
      intro k
      induction k with
      | zero =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          Finset.sum_singleton]
      | succ k ih =>
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, Finset.sum_range_succ (n := k + 3), ih,
          Finset.sum_range_succ (f := fun j ↦ f (j + 2)) (n := k + 1), add_assoc]
    rw [hsplit m, hf0, hf1]
    have h2k : ∀ k : ℕ, 2 * (k + 1) ≤ 2 ^ (k + 1) := fun k ↦ by
      induction k with
      | zero => norm_num
      | succ j ih =>
        have hj1 : 2 ≤ 2 ^ (j + 1) := le_self_pow₀ (by norm_num) (by omega)
        calc 2 * (j + 2) = 2 * (j + 1) + 2 := by ring
          _ ≤ 2 ^ (j + 1) + 2 ^ (j + 1) := Nat.add_le_add ih hj1
          _ = 2 ^ (j + 2) := by ring
    let r : ℝ := 1 / C ^ 2
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hterm : ∀ k : ℕ, f (k + 2) ≤ r ^ (k + 1) := fun k ↦ by
      dsimp [f, r]
      rw [show ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        one_div_pow, ← pow_mul C 2 (k + 1)]
      exact one_div_le_one_div_of_le (pow_pos hC_pos _)
        (Real.rpow_natCast C _ ▸ Real.rpow_le_rpow_of_exponent_le hC1 (by exact_mod_cast h2k k))
    have hgeom : ∀ K : ℕ, (1 - r) * ∑ k ∈ Finset.range K, r ^ (k + 1) = r * (1 - r ^ K) := by
      intro K; induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have h1r_pos : 0 < 1 - r := by
      dsimp [r]; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    have hsum_lt : ∑ k ∈ Finset.range (m + 1), f (k + 2) < 1 / (C ^ 2 - 1) := by
      refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_lt ?_
      have hdiv_eq : r / (1 - r) = 1 / (C ^ 2 - 1) := by
        dsimp [r]; field_simp [hC_pos.ne', hC2_pos.ne']
      rw [← hdiv_eq, lt_div_iff₀' h1r_pos, hgeom (m + 1)]
      nlinarith [pow_pos hr_pos (m + 1)]
    linarith

/-- Union cardinality bound `< x / 2` on integers in `[1, x]` missing a divisor in some dyadic-tower
interval `[exp(C ^ 2^(i-1)), exp(C ^ 2^i)]` for `0 ≤ i ≤ l`. -/
private lemma card_biUnion_intervalDivisorFree_lt_half {c C : ℝ} (hc : 0 < c) (hC100 : 100 < C)
    (hC5c : 5 * c ^ 2 < C)
    (hbound : ∀ {x y z : ℝ}, 2 ≤ y → y ≤ z → z ≤ x →
      ((Nat.intervalDivisorFreeFinset x y z).card : ℝ) ≤ c * x * Real.log y / Real.log z)
    {x l : ℕ} (hx : 1 ≤ x)
    (hzl_le_x : Real.exp (C ^ ((2 : ℝ) ^ (l : ℝ))) ≤ (x : ℝ)) :
    ((((Finset.range (l + 1)).biUnion fun i ↦
      Nat.intervalDivisorFreeFinset (x : ℝ) (Real.exp (C ^ ((2 : ℝ) ^ ((i : ℝ) - 1))))
        (Real.exp (C ^ ((2 : ℝ) ^ (i : ℝ))))).card : ℝ)) < (x : ℝ) / 2 := by
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hC_pos : 0 < C := by linarith
  have hC1 : 1 ≤ C := by linarith
  let y : ℕ → ℝ := fun i ↦ Real.exp (C ^ ((2 : ℝ) ^ ((i : ℝ) - 1)))
  let z : ℕ → ℝ := fun i ↦ Real.exp (C ^ ((2 : ℝ) ^ (i : ℝ)))
  have hy0_ge2 : 2 ≤ y 0 :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (Real.one_le_rpow hC1 (by positivity)))
  have hcard_le : ((((Finset.range (l + 1)).biUnion
      fun i ↦ Nat.intervalDivisorFreeFinset (x : ℝ) (y i) (z i)).card : ℝ)) ≤
      ∑ i ∈ Finset.range (l + 1), c * (x : ℝ) * Real.log (y i) / Real.log (z i) := by
    refine (show _ ≤ ∑ i ∈ Finset.range (l + 1),
      ((Nat.intervalDivisorFreeFinset (x : ℝ) (y i) (z i)).card : ℝ) by
        exact_mod_cast Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hyi : 2 ≤ y i := hy0_ge2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hC1
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (sub_le_sub_right (by exact_mod_cast Nat.zero_le i) 1))))
    have hyz : y i ≤ z i := Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hC1
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
    have hzx : z i ≤ (x : ℝ) := (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hC1
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hil)))).trans hzl_le_x
    exact hbound hyi hyz hzx
  have hratio : ∀ i : ℕ, c * (x : ℝ) * Real.log (y i) / Real.log (z i) =
      c * (x : ℝ) * (1 / C ^ ((2 : ℝ) ^ ((i : ℝ) - 1))) := fun i ↦ by
    dsimp [y, z]; rw [Real.log_exp, Real.log_exp]
    set u := C ^ ((2 : ℝ) ^ ((i : ℝ) - 1))
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hC_pos _
    have hsq : C ^ ((2 : ℝ) ^ (i : ℝ)) = u ^ (2 : ℕ) := by
      dsimp [u]; rw [← Real.rpow_natCast u, ← Real.rpow_mul hC_pos.le]
      congr 1; rw [show (i : ℝ) = ((i : ℝ) - 1) + 1 by ring, Real.rpow_add two_pos]; norm_num
    rw [hsq]; field_simp [hu_pos.ne']
  rw [Finset.sum_congr rfl fun i _ ↦ hratio i, ← Finset.mul_sum] at hcard_le
  set R := Real.sqrt C
  have h10_sq : (10 : ℝ) = Real.sqrt 100 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR_gt10 : 10 < R := h10_sq ▸ Real.sqrt_lt_sqrt (by norm_num) hC100
  have hR_pos : 0 < R := by linarith
  have hC_eq : C = R ^ 2 := (Real.sq_sqrt hC_pos.le).symm
  have htail_lt : 1 / R + 1 / C + 1 / (C ^ 2 - 1) < 10 / (9 * R) := by
    rw [hC_eq]
    have hR4 : 90 * R < (R ^ 2) ^ 2 - 1 := by nlinarith
    have h9R4 : 9 * R / ((R ^ 2) ^ 2 - 1) < 1 / 10 :=
      (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    have h9R : 9 / R < 9 / 10 := (div_lt_div_iff₀ hR_pos (by norm_num)).mpr (by linarith)
    refine (lt_div_iff₀' (by positivity)).mpr ?_
    have heq : (9 * R) * (1 / R + 1 / R ^ 2 + 1 / ((R ^ 2) ^ 2 - 1)) =
        9 + 9 / R + 9 * R / ((R ^ 2) ^ 2 - 1) := by
      field_simp [hR_pos.ne', (show (R ^ 2) ^ 2 - 1 ≠ 0 by linarith)]
    linarith
  have h10c_lt : 10 * c / (9 * R) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hC_eq, show (20 * c) ^ 2 < (9 * R) ^ 2 by nlinarith [hC_eq]]
  calc _ ≤ c * (x : ℝ) * ∑ i ∈ Finset.range (l + 1),
            1 / C ^ ((2 : ℝ) ^ ((i : ℝ) - 1)) := hcard_le
    _ < c * (x : ℝ) * (1 / R + 1 / C + 1 / (C ^ 2 - 1)) :=
        mul_lt_mul_of_pos_left (sum_range_inv_rpow_two_pow_lt hC100 l) (by positivity)
    _ < c * (x : ℝ) * (10 / (9 * R)) := mul_lt_mul_of_pos_left htail_lt (by positivity)
    _ = (x : ℝ) * (10 * c / (9 * R)) := by ring
    _ < (x : ℝ) * (1 / 2) := mul_lt_mul_of_pos_left h10c_lt hx_pos
    _ = (x : ℝ) / 2 := by ring

/-- For any positive constant $c > 0$ bounding `Nat.intervalDivisorFreeFinset` by
$c x \log y / \log z$ on $2 \le y \le z \le x$, any shift $t \ge 50$ with $5 + 3 \log c \le t$,
and any integer $x \ge 1$, more than $x / 2$ integers in $[1, x]$ belong to
`divisorExpBoundedSet (Real.log 2 * 2 ^ (t - 2))`. -/
theorem half_lt_card_divisorExpBoundedFinset_of_bound {c : ℝ} (hc : 0 < c)
    (hbound : ∀ {x y z : ℝ}, 2 ≤ y → y ≤ z → z ≤ x →
      ((Nat.intervalDivisorFreeFinset x y z).card : ℝ) ≤ c * x * Real.log y / Real.log z)
    {t : ℕ} (ht50 : 50 ≤ t) (htc : 5 + 3 * Real.log c ≤ (t : ℝ))
    {x : ℕ} (hx : 1 ≤ x) :
    (x : ℝ) / 2 <
      ((divisorExpBoundedFinset (Real.log 2 * (2 : ℝ) ^ (t - 2)) x).card : ℝ) := by
  set C : ℝ := Real.log 2 * (2 : ℝ) ^ (t - 2)
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  by_cases hsmall : (x : ℝ) < Real.exp C
  · have hall : divisorExpBoundedFinset C x = Finset.Icc 1 x := by
      classical
      rw [divisorExpBoundedFinset_def, Finset.filter_eq_self]
      intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
      exact mem_divisorExpBoundedSet_of_le_exp hn1
        ((show (n : ℝ) ≤ (x : ℝ) by exact_mod_cast hnx).trans hsmall.le)
    rw [hall, Nat.card_Icc, Nat.add_sub_cancel]; linarith
  · push Not at hsmall
    obtain ⟨hC100, hC5c⟩ := one_hundred_and_five_mul_sq_lt_cutoff hc ht50 htc
    have hC_pos : 0 < C := by linarith
    have hlogC_pos : 0 < Real.log C := Real.log_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hC_le_logx : C ≤ Real.log (x : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos C) hsmall
    have hlogx_pos : 0 < Real.log (x : ℝ) := hC_pos.trans_le hC_le_logx
    have hdiv_ge1 : 1 ≤ Real.log (Real.log (x : ℝ)) / Real.log C :=
      (one_le_div hlogC_pos).mpr (Real.log_le_log hC_pos hC_le_logx)
    set L_real : ℝ := Real.log (Real.log (Real.log (x : ℝ)) / Real.log C) / Real.log 2
    let l : ℕ := ⌊L_real⌋₊
    let y : ℕ → ℝ := fun i ↦ Real.exp (C ^ ((2 : ℝ) ^ ((i : ℝ) - 1)))
    let z : ℕ → ℝ := fun i ↦ Real.exp (C ^ ((2 : ℝ) ^ (i : ℝ)))
    have hzl_le_x : z l ≤ (x : ℝ) := by
      have hfl := (le_div_iff₀ hlog2_pos).mp
        (Nat.floor_le (div_nonneg (Real.log_nonneg hdiv_ge1) hlog2_pos.le))
      have h2l : (2 : ℝ) ^ (l : ℝ) ≤ Real.log (Real.log (x : ℝ)) / Real.log C := by
        rw [Real.rpow_def_of_pos two_pos, mul_comm]
        exact (Real.exp_le_exp.mpr hfl).trans_eq (Real.exp_log (zero_lt_one.trans_le hdiv_ge1))
      have hCl : C ^ ((2 : ℝ) ^ (l : ℝ)) ≤ Real.log (x : ℝ) := by
        rw [Real.rpow_def_of_pos hC_pos, mul_comm]
        exact (Real.exp_le_exp.mpr ((le_div_iff₀ hlogC_pos).mp h2l)).trans_eq
          (Real.exp_log hlogx_pos)
      exact (Real.exp_le_exp.mpr hCl).trans_eq (Real.exp_log hx_pos)
    have hx_lt_zl1 : (x : ℝ) < z (l + 1) := by
      have hfl : Real.log (Real.log (Real.log (x : ℝ)) / Real.log C) <
          ((l + 1 : ℕ) : ℝ) * Real.log 2 :=
        ((div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one L_real)).trans_eq (by push_cast; ring)
      have h2l : Real.log (Real.log (x : ℝ)) / Real.log C < (2 : ℝ) ^ ((l + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_def_of_pos two_pos, mul_comm,
          ← Real.exp_log (zero_lt_one.trans_le hdiv_ge1)]
        exact Real.exp_lt_exp.mpr hfl
      have hCl : Real.log (x : ℝ) < C ^ ((2 : ℝ) ^ ((l + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos hC_pos, mul_comm, ← Real.exp_log hlogx_pos]
        exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlogC_pos).mp h2l)
      dsimp only [z]
      exact (Real.exp_log hx_pos).symm.trans_lt (Real.exp_lt_exp.mpr hCl)
    let Bad := (Finset.range (l + 1)).biUnion
      (fun i ↦ Nat.intervalDivisorFreeFinset (x : ℝ) (y i) (z i))
    have hBad_lt : (Bad.card : ℝ) < (x : ℝ) / 2 :=
      card_biUnion_intervalDivisorFree_lt_half hc hC100 hC5c hbound hx hzl_le_x
    let Good := Finset.Icc 1 x \ Bad
    have hGood_sub : Good ⊆ divisorExpBoundedFinset C x := by
      intro n hn
      rcases Finset.mem_sdiff.mp hn with ⟨hnIcc, hnBad⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnx⟩
      refine mem_divisorExpBoundedFinset_iff.mpr ⟨⟨hn1, hnx⟩, ?_⟩
      rw [mem_divisorExpBoundedSet_iff_consecutive]
      refine ⟨hn1, fun d₁ _ d₂ hd₂ _ hmin ↦ ?_⟩
      by_cases hd₂_z0 : (d₂ : ℝ) ≤ z 0
      · have hz0 : z 0 = Real.exp C := by dsimp [z]; simp
        exact (hz0 ▸ hd₂_z0).trans (Real.exp_le_exp.mpr (le_max_left C (d₁ : ℝ)))
      · push Not at hd₂_z0
        let I := (Finset.range (l + 1)).filter (fun i ↦ z i < (d₂ : ℝ))
        have h0I : 0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd₂_z0⟩
        let i := I.max' ⟨0, h0I⟩
        rcases Finset.mem_filter.mp (Finset.max'_mem I ⟨0, h0I⟩) with ⟨hi_range, hzi_lt⟩
        have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_range)
        have hd₂_le_x : (d₂ : ℝ) ≤ (x : ℝ) := by
          exact_mod_cast (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hd₂)).trans hnx
        have hd₂_le_zi1 : (d₂ : ℝ) ≤ z (i + 1) := by
          by_contra! hgt
          rcases lt_or_eq_of_le hil with hilt | hi_eq
          · have := Finset.le_max' I (i + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩)
            omega
          · rw [hi_eq] at hgt; linarith [hx_lt_zl1]
        have hn_not_free : n ∉ Nat.intervalDivisorFreeFinset (x : ℝ) (y i) (z i) :=
          fun hmem ↦ hnBad (Finset.mem_biUnion.mpr ⟨i, hi_range, hmem⟩)
        rw [Nat.mem_intervalDivisorFreeFinset_iff] at hn_not_free; push Not at hn_not_free
        obtain ⟨d_star, hd_star_div, hyi_le, hle_zi⟩ := hn_not_free hn1 (by exact_mod_cast hnx)
        have hd_star_lt_d₂ : d_star < d₂ := by exact_mod_cast hle_zi.trans_lt hzi_lt
        have hd_star_le_d₁ : d_star ≤ d₁ := by
          by_contra! hd₁_lt; have := hmin d_star hd_star_div hd₁_lt; omega
        have hyi_le_d₁ : y i ≤ (d₁ : ℝ) := hyi_le.trans (by exact_mod_cast hd_star_le_d₁)
        set u := (2 : ℝ) ^ ((i : ℝ) - 1)
        have hu_half : 1 / 2 ≤ u := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have h4u_eq : (2 : ℝ) ^ ((i + 1 : ℕ) : ℝ) = 4 * u := by
          dsimp [u]; rw [show ((i + 1 : ℕ) : ℝ) = ((i : ℝ) - 1) + 2 by push_cast; ring,
            Real.rpow_add two_pos]; norm_num; ring
        have hexp_lt : C ^ ((2 : ℝ) ^ ((i + 1 : ℕ) : ℝ)) ≤ (d₁ : ℝ) := by
          have h1 := h4u_eq ▸ four_mul_log_lt_rpow_of_half_le hC100 hu_half
          have h2 : C ^ ((2 : ℝ) ^ ((i + 1 : ℕ) : ℝ)) ≤ y i := by
            dsimp [y]; rw [Real.rpow_def_of_pos hC_pos, mul_comm]; exact Real.exp_le_exp.mpr h1.le
          exact h2.trans hyi_le_d₁
        exact hd₂_le_zi1.trans ((Real.exp_le_exp.mpr hexp_lt).trans
          (Real.exp_le_exp.mpr (le_max_right C (d₁ : ℝ))))
    have hx_le_sum : x ≤ Good.card + Bad.card := by
      have hsub_u : Finset.Icc 1 x ⊆ Good ∪ Bad := fun m hm ↦
        if hmB : m ∈ Bad then Finset.mem_union_right _ hmB
        else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, hmB⟩)
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
        (Finset.card_le_card hsub_u).trans (Finset.card_union_le Good Bad)
    have hx_real_le : (x : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hx_le_sum
    have hGood_le : (Good.card : ℝ) ≤ ((divisorExpBoundedFinset C x).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hGood_sub
    linarith

/-- More than half of all positive integers $1 \le n \le x$ belong to $S(x)$: for every integer
$x \ge 1$, $|S(x)| > x / 2$. -/
theorem half_lt_card_separableBaseFinset {x : ℕ} (hx : 1 ≤ x) :
    (x : ℝ) / 2 < ((separableBaseFinset x).card : ℝ) := by
  rw [separableBaseFinset_def, separableCutoffC_def]
  exact half_lt_card_divisorExpBoundedFinset_of_bound Nat.intervalDivisorFreeConst_pos
    (fun hy hyz hzx ↦ Nat.card_intervalDivisorFreeFinset_le hy hyz hzx)
    (by rw [separableExpShift_eq_fifty])
    (by rw [separableExpShift_eq_fifty]; push_cast
        exact Nat.five_add_three_mul_log_intervalDivisorFreeConst_le_fifty) hx

end Papers.arxiv_2510_19727

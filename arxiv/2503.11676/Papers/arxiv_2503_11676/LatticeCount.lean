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

public import Papers.arxiv_2503_11676.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice-Point Cardinality Asymptotics for Exponential-Type Pairs

This module establishes the Section 2 lattice-triangle counts and subset-sum remainder bounds from
Ding, Liu, and Wang, *Note on a theorem of Birch--Erdős and $m$-ary partitions*
(`arXiv:2503.11676v3`):

* Exact floor-sum formula for $|\mathscr{E}| = |\{(\alpha, \beta) \in \mathbb{N}^2 :
  p^\alpha q^\beta \le B\}|$ (`card_expPairBoundFinset_eq_sum`).
* Quadratic logarithm asymptotic $|\mathscr{E}| = \frac{(\log B)^2}{2 \log p \log q} + O(\log B)$
  (`card_expPairBoundFinset_sub_bounds`, `card_expPairBoundFinset_approx`).
* Truncated exponent-pair set $\widetilde{\mathscr{E}} = \{(\alpha, \beta) \in \mathbb{N}^2 :
  p^\alpha q^\beta \le n / (\log n)^4\}$ (`truncExpBound`, `truncExpPairFinset`), its cardinality
  asymptotic $|\widetilde{\mathscr{E}}| = \frac{(\log n)^2}{2 \log p \log q} +
  O(\log n \log \log n)$ (`card_truncExpPairFinset_approx`), and the subset-sum remainder bounds
  for $S \subseteq \widetilde{\mathscr{E}}$ (`truncExpPairFinset_subset_sum_le_div_log_sq`,
  `truncExpPairFinset_subset_sum_bound`).
* Exact finite-set representation formula and concrete small-input evaluations
  (`expRepCount_eq_card_filter_powerset`, `card_expPairBoundFinset_two_three_six`,
  `expRepCount_two_three_three`, `expRepCount_two_three_six`).

## Main declarations

* `Papers.«arxiv-2503.11676».card_expPairBoundFinset_eq_sum`
* `Papers.«arxiv-2503.11676».card_expPairBoundFinset_sub_bounds`
* `Papers.«arxiv-2503.11676».card_expPairBoundFinset_approx`
* `Papers.«arxiv-2503.11676».truncExpBound`, `Papers.«arxiv-2503.11676».truncExpPairFinset`
* `Papers.«arxiv-2503.11676».mem_truncExpPairFinset_iff`
* `Papers.«arxiv-2503.11676».card_truncExpPairFinset_approx`
* `Papers.«arxiv-2503.11676».truncExpPairFinset_subset_sum_le_div_log_sq`
* `Papers.«arxiv-2503.11676».truncExpPairFinset_subset_sum_bound`
* `Papers.«arxiv-2503.11676».expRepCount_eq_card_filter_powerset`

## Source correspondence

* `\label{eq1}`: `card_expPairBoundFinset_eq_sum`, `card_expPairBoundFinset_sub_bounds`,
  `card_expPairBoundFinset_approx`.
* `\label{eq2}`: `truncExpBound`, `truncExpPairFinset`, `mem_truncExpPairFinset_iff`,
  `card_truncExpPairFinset_approx`.
* `\label{eq3}`: `truncExpPairFinset_subset_sum_le_div_log_sq`.
* `\label{eq4}`: `truncExpPairFinset_subset_sum_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2503_11676

open scoped BigOperators

/-! ### 1. Exact Floor-Sum Identity for Exponent-Pair Triangles -/

private lemma log_natCast_pos {m : ℕ} (hm : 1 < m) : 0 < Real.log (m : ℝ) := by
  apply Real.log_pos
  exact_mod_cast hm

private lemma rpow_nat_le_iff_le_floor_log_div {m α : ℕ} {R : ℝ} (hm : 1 < m) (hR : 1 ≤ R) :
    (m : ℝ) ^ α ≤ R ↔ α ≤ ⌊Real.log R / Real.log (m : ℝ)⌋₊ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm_pos : 0 < Real.log (m : ℝ) := log_natCast_pos hm
  have hR_pos : 0 < R := by linarith
  have hlogR_nonneg : 0 ≤ Real.log R := Real.log_nonneg hR
  have hdiv_nonneg : 0 ≤ Real.log R / Real.log (m : ℝ) :=
    div_nonneg hlogR_nonneg hlogm_pos.le
  rw [Nat.le_floor_iff hdiv_nonneg, le_div_iff₀ hlogm_pos, ← Real.log_pow,
    Real.log_le_log_iff (pow_pos hm_pos α) hR_pos]

private lemma pow_mul_pow_le_iff_le_floors {p q B α β : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hB : 1 ≤ B) :
    p ^ α * q ^ β ≤ B ↔
      α ≤ ⌊Real.log (B : ℝ) / Real.log (p : ℝ)⌋₊ ∧
        β ≤ ⌊(Real.log (B : ℝ) - (α : ℝ) * Real.log (p : ℝ)) / Real.log (q : ℝ)⌋₊ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hpα_pos : (0 : ℝ) < (p : ℝ) ^ α := pow_pos hp_pos α
  have hB_one : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_ne : (B : ℝ) ≠ 0 := by linarith
  refine ⟨fun hle ↦ ?_, fun ⟨hα, hβ⟩ ↦ ?_⟩
  · have hq_pos : 0 < q ^ β := Nat.pow_pos (by omega)
    have hpα_le_B : p ^ α ≤ B := le_trans (Nat.le_mul_of_pos_right _ hq_pos) hle
    have hpα_real : (p : ℝ) ^ α ≤ (B : ℝ) := by exact_mod_cast hpα_le_B
    have hα_floor : α ≤ ⌊Real.log (B : ℝ) / Real.log (p : ℝ)⌋₊ :=
      (rpow_nat_le_iff_le_floor_log_div hp hB_one).mp hpα_real
    have hdiv_ge_one : 1 ≤ (B : ℝ) / (p : ℝ) ^ α := (one_le_div hpα_pos).mpr hpα_real
    have hmul_real : (p : ℝ) ^ α * (q : ℝ) ^ β ≤ (B : ℝ) := by exact_mod_cast hle
    have hqβ_le : (q : ℝ) ^ β ≤ (B : ℝ) / (p : ℝ) ^ α := by
      rw [le_div_iff₀ hpα_pos]
      linarith
    have hβ_floor := (rpow_nat_le_iff_le_floor_log_div hq hdiv_ge_one).mp hqβ_le
    rw [Real.log_div hB_ne hpα_pos.ne', Real.log_pow] at hβ_floor
    exact ⟨hα_floor, hβ_floor⟩
  · have hpα_real : (p : ℝ) ^ α ≤ (B : ℝ) :=
      (rpow_nat_le_iff_le_floor_log_div hp hB_one).mpr hα
    have hdiv_ge_one : 1 ≤ (B : ℝ) / (p : ℝ) ^ α := (one_le_div hpα_pos).mpr hpα_real
    have hβ' : β ≤ ⌊Real.log ((B : ℝ) / (p : ℝ) ^ α) / Real.log (q : ℝ)⌋₊ := by
      rwa [Real.log_div hB_ne hpα_pos.ne', Real.log_pow]
    have hqβ_le : (q : ℝ) ^ β ≤ (B : ℝ) / (p : ℝ) ^ α :=
      (rpow_nat_le_iff_le_floor_log_div hq hdiv_ge_one).mpr hβ'
    have hmul_real : (p : ℝ) ^ α * (q : ℝ) ^ β ≤ (B : ℝ) := by
      have h := (le_div_iff₀ hpα_pos).mp hqβ_le
      linarith
    exact_mod_cast hmul_real

/-- Exact floor-sum identity for the number of exponent pairs $(\alpha, \beta) \in \mathbb{N}^2$
satisfying $p^\alpha q^\beta \le B$, for integers $p > 1$, $q > 1$, and $B \ge 1$. -/
theorem card_expPairBoundFinset_eq_sum {p q B : ℕ} (hp : 1 < p) (hq : 1 < q) (hB : 1 ≤ B) :
    (expPairBoundFinset p q B).card =
      ∑ α ∈ Finset.range (⌊Real.log (B : ℝ) / Real.log (p : ℝ)⌋₊ + 1),
        (⌊(Real.log (B : ℝ) - (α : ℝ) * Real.log (p : ℝ)) / Real.log (q : ℝ)⌋₊ + 1) := by
  let A : ℕ := ⌊Real.log (B : ℝ) / Real.log (p : ℝ)⌋₊
  let K : ℕ → ℕ := fun α ↦
    ⌊(Real.log (B : ℝ) - (α : ℝ) * Real.log (p : ℝ)) / Real.log (q : ℝ)⌋₊
  let fiber : ℕ → Finset (ℕ × ℕ) := fun α ↦
    (Finset.range (K α + 1)).image (fun β ↦ (α, β))
  have hpart : expPairBoundFinset p q B = (Finset.range (A + 1)).biUnion fiber := by
    ext ⟨α, β⟩
    rw [mem_expPairBoundFinset_iff hp hq, pow_mul_pow_le_iff_le_floors hp hq hB,
      Finset.mem_biUnion]
    simp only [A, K, fiber, Finset.mem_range, Finset.mem_image, Prod.mk.injEq, Nat.lt_succ_iff]
    refine ⟨fun ⟨hα, hβ⟩ ↦ ⟨α, hα, β, hβ, rfl, rfl⟩, ?_⟩
    rintro ⟨α', hα', β', hβ', rfl, rfl⟩
    exact ⟨hα', hβ'⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (A + 1)) : Set ℕ) fiber := by
    intro α₁ _ α₂ _ hne
    change Disjoint (fiber α₁) (fiber α₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨β₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨β₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [fiber]
  rw [Finset.card_image_of_injective _ (fun β₁ β₂ h ↦ (Prod.mk.inj h).2), Finset.card_range]

/-! ### 2. Quadratic Logarithm Estimate for $|\mathscr{E}|$ -/

private lemma sum_range_cast_real (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (i : ℝ) = ((m : ℝ) + 1) * (m : ℝ) / 2 := by
  have hnat : (∑ i ∈ Finset.range (m + 1), i) * 2 = (m + 1) * m :=
    Finset.sum_range_id_mul_two (m + 1)
  have hreal : (↑((∑ i ∈ Finset.range (m + 1), i) * 2) : ℝ) = (↑((m + 1) * m) : ℝ) :=
    congrArg Nat.cast hnat
  push_cast at hreal
  linarith

/-- Explicit two-sided bounds on the discrepancy between $|\mathscr{E}|$ and
$\frac{(\log B)^2}{2 \log p \log q}$ for all $p > 1$, $q > 1$, and $B \ge 1$. -/
theorem card_expPairBoundFinset_sub_bounds {p q B : ℕ} (hp : 1 < p) (hq : 1 < q) (hB : 1 ≤ B) :
    0 ≤ ((expPairBoundFinset p q B).card : ℝ) -
        (Real.log (B : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ)) ∧
      ((expPairBoundFinset p q B).card : ℝ) -
        (Real.log (B : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ)) ≤
        Real.log (B : ℝ) * (1 / Real.log (p : ℝ) + 1 / (2 * Real.log (q : ℝ))) +
          (1 + Real.log (p : ℝ) / (2 * Real.log (q : ℝ))) := by
  set lp : ℝ := Real.log (p : ℝ)
  set lq : ℝ := Real.log (q : ℝ)
  set L : ℝ := Real.log (B : ℝ)
  have hlp_pos : 0 < lp := log_natCast_pos hp
  have hlq_pos : 0 < lq := log_natCast_pos hq
  have hB_one : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hL_nonneg : 0 ≤ L := Real.log_nonneg hB_one
  set A : ℕ := ⌊L / lp⌋₊
  have hdiv_nonneg : 0 ≤ L / lp := div_nonneg hL_nonneg hlp_pos.le
  have hA_le : (A : ℝ) ≤ L / lp := Nat.floor_le hdiv_nonneg
  have hA_gt : L / lp < (A : ℝ) + 1 := Nat.lt_floor_add_one (L / lp)
  set K : ℕ → ℕ := fun α ↦ ⌊(L - (α : ℝ) * lp) / lq⌋₊
  set x : ℕ → ℝ := fun α ↦ (L - (α : ℝ) * lp) / lq
  have hx_nonneg : ∀ α ∈ Finset.range (A + 1), 0 ≤ x α := by
    intro α hα
    have hα_le : (α : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
    have hmul_le : (α : ℝ) * lp ≤ L := by
      have h1 : (α : ℝ) ≤ L / lp := hα_le.trans hA_le
      rwa [le_div_iff₀ hlp_pos] at h1
    exact div_nonneg (sub_nonneg.mpr hmul_le) hlq_pos.le
  have hcard_eq : ((expPairBoundFinset p q B).card : ℝ) =
      ∑ α ∈ Finset.range (A + 1), ((K α : ℝ) + 1) := by
    rw [card_expPairBoundFinset_eq_sum hp hq hB]
    push_cast
    rfl
  set S : ℝ := ∑ α ∈ Finset.range (A + 1), x α
  have hS_le_card : S ≤ ((expPairBoundFinset p q B).card : ℝ) := by
    rw [hcard_eq]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    exact (Nat.lt_floor_add_one (x α)).le
  have hcard_le_S : ((expPairBoundFinset p q B).card : ℝ) ≤ S + ((A : ℝ) + 1) := by
    have hsum1 : ∑ _α ∈ Finset.range (A + 1), (1 : ℝ) = (A : ℝ) + 1 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard_eq, ← hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    linarith [Nat.floor_le (hx_nonneg α hα)]
  have hS_eval : S = (((A : ℝ) + 1) * L - lp * (((A : ℝ) + 1) * (A : ℝ) / 2)) / lq := by
    have h1 : S = (∑ α ∈ Finset.range (A + 1), (L - (α : ℝ) * lp)) / lq := by
      simp only [S, x, div_eq_mul_inv, ← Finset.sum_mul]
    have hconst : ∑ _α ∈ Finset.range (A + 1), L = ((A : ℝ) + 1) * L := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hlin : ∑ α ∈ Finset.range (A + 1), (α : ℝ) * lp =
        lp * (((A : ℝ) + 1) * (A : ℝ) / 2) := by
      rw [← Finset.sum_mul, sum_range_cast_real, mul_comm]
    rw [h1, Finset.sum_sub_distrib, hconst, hlin]
  set δ : ℝ := L / lp - (A : ℝ)
  have hδ_nonneg : 0 ≤ δ := sub_nonneg.mpr hA_le
  have hδ_lt_one : δ < 1 := by dsimp [δ]; linarith
  have hL_eq : L = lp * ((A : ℝ) + δ) := by dsimp [δ]; field_simp [hlp_pos.ne']; ring
  have hS_diff : S - L ^ 2 / (2 * lp * lq) =
      L / (2 * lq) + lp * (δ * (1 - δ)) / (2 * lq) := by
    rw [hS_eval, hL_eq]
    field_simp [hlp_pos.ne', hlq_pos.ne']
    ring
  have hδ_prod_nonneg : 0 ≤ δ * (1 - δ) := mul_nonneg hδ_nonneg (by linarith)
  have hδ_prod_le_one : δ * (1 - δ) ≤ 1 := by nlinarith
  have hS_diff_nonneg : 0 ≤ S - L ^ 2 / (2 * lp * lq) := by
    rw [hS_diff]
    linarith [div_nonneg hL_nonneg (by positivity : (0 : ℝ) ≤ 2 * lq),
      div_nonneg (mul_nonneg hlp_pos.le hδ_prod_nonneg) (by positivity : (0 : ℝ) ≤ 2 * lq)]
  have hS_diff_le : S - L ^ 2 / (2 * lp * lq) ≤ L / (2 * lq) + lp / (2 * lq) := by
    rw [hS_diff]
    have h2 : lp * (δ * (1 - δ)) / (2 * lq) ≤ lp / (2 * lq) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  refine ⟨by linarith, ?_⟩
  have hA_bound : (A : ℝ) + 1 ≤ L * (1 / lp) + 1 := by rw [mul_one_div]; linarith
  linarith [show L * (1 / lp) + 1 + (L / (2 * lq) + lp / (2 * lq)) =
      L * (1 / lp + 1 / (2 * lq)) + (1 + lp / (2 * lq)) by ring]

/-- Quadratic logarithm approximation for the cardinality of `expPairBoundFinset p q B`:
for $p > 1$ and $q > 1$, there exists $C > 0$ such that for all $B \ge 2$,
$\bigl||\mathscr{E}| - \frac{(\log B)^2}{2 \log p \log q}\bigr| \le C \log B$. -/
theorem card_expPairBoundFinset_approx {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B →
      |((expPairBoundFinset p q B).card : ℝ) -
          (Real.log (B : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))| ≤
        C * Real.log (B : ℝ) := by
  set lp : ℝ := Real.log (p : ℝ)
  set lq : ℝ := Real.log (q : ℝ)
  have hlp_pos : 0 < lp := log_natCast_pos hp
  have hlq_pos : 0 < lq := log_natCast_pos hq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := 1 / lp + 1 / (2 * lq)
  let c₀ : ℝ := 1 + lp / (2 * lq)
  refine ⟨c₁ + c₀ / Real.log 2, by positivity, fun B hB ↦ ?_⟩
  obtain ⟨hnonneg, hupper⟩ := card_expPairBoundFinset_sub_bounds hp hq (by omega : 1 ≤ B)
  have hB_ge_two : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlog2_le : Real.log 2 ≤ Real.log (B : ℝ) := Real.log_le_log (by norm_num) hB_ge_two
  have hc₀_le : c₀ ≤ (c₀ / Real.log 2) * Real.log (B : ℝ) := by
    have hc₀_pos : 0 ≤ c₀ := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlog2_le hc₀_pos
  rw [abs_of_nonneg hnonneg]
  calc
    ((expPairBoundFinset p q B).card : ℝ) -
        (Real.log (B : ℝ)) ^ 2 / (2 * lp * lq)
      ≤ Real.log (B : ℝ) * c₁ + c₀ := hupper
    _ ≤ Real.log (B : ℝ) * c₁ + (c₀ / Real.log 2) * Real.log (B : ℝ) := by linarith
    _ = (c₁ + c₀ / Real.log 2) * Real.log (B : ℝ) := by ring

/-! ### 3. Truncated Exponent-Pair Threshold $n / (\log n)^4$ and Subset-Sum Bounds -/

/-- The truncated exponent-pair threshold $\lfloor n / (\log n)^4 \rfloor$. -/
noncomputable def truncExpBound (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / (Real.log (n : ℝ)) ^ 4⌋₊

/-- Definitional unfolding of `truncExpBound`. -/
theorem truncExpBound_def (n : ℕ) :
    truncExpBound n = ⌊(n : ℝ) / (Real.log (n : ℝ)) ^ 4⌋₊ := rfl

/-- Real upper bound `(truncExpBound n : ℝ) ≤ n / (log n) ^ 4` for `n ≥ 2`. -/
theorem truncExpBound_le {n : ℕ} (hn : 2 ≤ n) :
    (truncExpBound n : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
  rw [truncExpBound_def]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  exact Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (pow_pos hlog_pos 4).le)

/-- The truncated exponent-pair finset
$\widetilde{\mathscr{E}} = \{(\alpha, \beta) \in \mathbb{N}^2 :
p^\alpha q^\beta \le \lfloor n / (\log n)^4 \rfloor\}$. -/
noncomputable def truncExpPairFinset (p q n : ℕ) : Finset (ℕ × ℕ) :=
  expPairBoundFinset p q (truncExpBound n)

/-- Definitional unfolding of `truncExpPairFinset`. -/
theorem truncExpPairFinset_def (p q n : ℕ) :
    truncExpPairFinset p q n = expPairBoundFinset p q (truncExpBound n) := rfl

/-- Every pair in `truncExpPairFinset p q n` satisfies `p ^ α * q ^ β ≤ truncExpBound n`
when $p > 1$ and $q > 1$. -/
theorem pow_mul_pow_le_truncExpBound_of_mem {p q n : ℕ} (hp : 1 < p) (hq : 1 < q)
    {ab : ℕ × ℕ} (hab : ab ∈ truncExpPairFinset p q n) :
    p ^ ab.1 * q ^ ab.2 ≤ truncExpBound n := by
  rwa [truncExpPairFinset_def, mem_expPairBoundFinset_iff hp hq] at hab

/-- Membership characterization for `truncExpPairFinset p q n` when $p > 1$, $q > 1$, and
$n \ge 3$: $(\alpha, \beta) \in \widetilde{\mathscr{E}}$ iff
$p^\alpha q^\beta \le n / (\log n)^4$ in $\mathbb{R}$. -/
theorem mem_truncExpPairFinset_iff {p q n : ℕ} (hp : 1 < p) (hq : 1 < q) (hn : 3 ≤ n)
    (ab : ℕ × ℕ) :
    ab ∈ truncExpPairFinset p q n ↔
      ((p ^ ab.1 * q ^ ab.2 : ℕ) : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hdiv_nonneg : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 :=
    div_nonneg (Nat.cast_nonneg n) (pow_pos (Real.log_pos hn_gt_one) 4).le
  rw [truncExpPairFinset_def, mem_expPairBoundFinset_iff hp hq, truncExpBound_def,
    Nat.le_floor_iff hdiv_nonneg]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  have hhalf_le : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  nlinarith

private lemma log_self_lt {x : ℝ} (hx : 0 < x) : Real.log x < x := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

private lemma large_n_log_and_trunc_estimates {n : ℕ} (hn : ⌊Real.exp 128⌋₊ + 3 ≤ n) :
    128 < Real.log (n : ℝ) ∧
      1 < Real.log (Real.log (n : ℝ)) ∧
      4 < (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
  have hexp_lt_n : Real.exp 128 < (n : ℝ) := by
    have hlt : Real.exp 128 < (⌊Real.exp 128⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : (⌊Real.exp 128⌋₊ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos 128) hexp_lt_n
  have hlog_gt : 128 < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 128) hexp_lt_n
  have hloglog_gt : 1 < Real.log (Real.log (n : ℝ)) := by
    have hexp1_lt : Real.exp 1 < Real.log (n : ℝ) :=
      lt_of_le_of_lt (exp_one_le_four.trans (by norm_num : (4 : ℝ) ≤ 128)) hlog_gt
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1_lt
  set u : ℝ := Real.log (n : ℝ) / 8
  have hu_gt : 16 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hpow8 : u ^ 8 ≤ (n : ℝ) := by
    have h1 : u ^ 8 ≤ (Real.exp u) ^ 8 :=
      pow_le_pow_left₀ hu_pos.le (by linarith [Real.add_one_le_exp u]) 8
    have h3 : ((8 : ℕ) : ℝ) * u = Real.log (n : ℝ) := by dsimp [u]; ring
    rwa [← Real.exp_nat_mul u 8, h3, Real.exp_log hn_pos] at h1
  have hu4_gt : (16 : ℝ) ^ 4 < u ^ 4 :=
    pow_lt_pow_left₀ hu_gt (by norm_num) (by decide : 4 ≠ 0)
  have h4log4_lt : 4 * (Real.log (n : ℝ)) ^ 4 < (n : ℝ) := by
    have hlog_eq : Real.log (n : ℝ) = 8 * u := by dsimp [u]; ring
    rw [hlog_eq, show 4 * (8 * u) ^ 4 = 16384 * u ^ 4 by ring]
    nlinarith [pow_pos hu_pos 4, show (16 : ℝ) ^ 4 = 65536 by norm_num,
      show u ^ 4 * u ^ 4 = u ^ 8 by ring]
  refine ⟨hlog_gt, hloglog_gt, (lt_div_iff₀ (pow_pos (by linarith) 4)).mpr h4log4_lt⟩

/-- Quadratic logarithm approximation for the cardinality of `truncExpPairFinset p q n`:
for $p > 1$ and $q > 1$, there exist $C > 0$ and $N_0 \ge 3$ such that for all $n \ge N_0$,
$\bigl||\widetilde{\mathscr{E}}| - \frac{(\log n)^2}{2 \log p \log q}\bigr| \le
C \log n \log \log n$. -/
theorem card_truncExpPairFinset_approx {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      |((truncExpPairFinset p q n).card : ℝ) -
          (Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))| ≤
        C * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := card_expPairBoundFinset_approx hp hq
  set lp : ℝ := Real.log (p : ℝ)
  set lq : ℝ := Real.log (q : ℝ)
  have hlp_pos : 0 < lp := log_natCast_pos hp
  have hlq_pos : 0 < lq := log_natCast_pos hq
  refine ⟨C₁ + 5 / (lp * lq), by positivity, ⌊Real.exp 128⌋₊ + 3, by omega, fun n hn ↦ ?_⟩
  obtain ⟨hlog_gt, hloglog_gt, hx_gt4⟩ := large_n_log_and_trunc_estimates hn
  set Ln : ℝ := Real.log (n : ℝ)
  set LLn : ℝ := Real.log Ln
  set x : ℝ := (n : ℝ) / Ln ^ 4
  set B : ℕ := truncExpBound n
  have hB_eq : B = ⌊x⌋₊ := rfl
  have hLn_pos : 0 < Ln := by linarith
  have hx_pos : 0 < x := by linarith
  have hB_ge_two : 2 ≤ B := by
    rw [hB_eq, Nat.le_floor_iff hx_pos.le]
    norm_num
    linarith
  have hB_le_x : (B : ℝ) ≤ x := hB_eq ▸ Nat.floor_le hx_pos.le
  have hhalf_x_le_B : x / 2 ≤ (B : ℝ) := by
    have hlt : x < (B : ℝ) + 1 := hB_eq ▸ Nat.lt_floor_add_one x
    linarith
  have hB_pos : 0 < (B : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_x : Real.log x = Ln - 4 * LLn := by
    dsimp [x, Ln, LLn]
    rw [Real.log_div hn_pos.ne' (pow_pos hLn_pos 4).ne', Real.log_pow]
    ring
  set LB : ℝ := Real.log (B : ℝ)
  have hLB_nonneg : 0 ≤ LB := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hLB_le_logx : LB ≤ Ln - 4 * LLn := hlog_x ▸ Real.log_le_log hB_pos hB_le_x
  have hLB_le_Ln : LB ≤ Ln := by linarith
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2_le_e
  have hLB_ge : Ln - 4 * LLn - Real.log 2 ≤ LB := by
    have h1 : Real.log (x / 2) ≤ LB := Real.log_le_log (by linarith) hhalf_x_le_B
    rwa [Real.log_div hx_pos.ne' (by norm_num), hlog_x] at h1
  have hsq_diff : |LB ^ 2 - Ln ^ 2| ≤ 10 * (Ln * LLn) := by
    rw [show LB ^ 2 - Ln ^ 2 = -((Ln - LB) * (Ln + LB)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hLB_le_Ln) (by linarith))]
    nlinarith
  have hterm1 : |((truncExpPairFinset p q n).card : ℝ) - LB ^ 2 / (2 * lp * lq)| ≤
      C₁ * (Ln * LLn) := by
    rw [truncExpPairFinset_def]
    exact (hC₁ B hB_ge_two).trans (mul_le_mul_of_nonneg_left (by nlinarith) hC₁_pos.le)
  have hterm2 : |LB ^ 2 / (2 * lp * lq) - Ln ^ 2 / (2 * lp * lq)| ≤
      (5 / (lp * lq)) * (Ln * LLn) := by
    have hdenom_pos : 0 < 2 * lp * lq := by positivity
    rw [show LB ^ 2 / (2 * lp * lq) - Ln ^ 2 / (2 * lp * lq) =
        (LB ^ 2 - Ln ^ 2) / (2 * lp * lq) by ring, abs_div, abs_of_pos hdenom_pos]
    have hdiv := div_le_div_of_nonneg_right hsq_diff hdenom_pos.le
    have hrew : 10 * (Ln * LLn) / (2 * lp * lq) = (5 / (lp * lq)) * (Ln * LLn) := by
      field_simp [hlp_pos.ne', hlq_pos.ne']
      ring
    linarith
  calc
    |((truncExpPairFinset p q n).card : ℝ) - Ln ^ 2 / (2 * lp * lq)|
      ≤ |((truncExpPairFinset p q n).card : ℝ) - LB ^ 2 / (2 * lp * lq)| +
          |LB ^ 2 / (2 * lp * lq) - Ln ^ 2 / (2 * lp * lq)| := abs_sub_le _ _ _
    _ ≤ C₁ * (Ln * LLn) + (5 / (lp * lq)) * (Ln * LLn) := add_le_add hterm1 hterm2
    _ = (C₁ + 5 / (lp * lq)) * (Ln * LLn) := by ring

/-- Upper bound on subset sums over $S \subseteq \widetilde{\mathscr{E}}$: for $p > 1$ and $q > 1$,
there exist $C > 0$ and $N_0 \ge 3$ such that for all $n \ge N_0$ and all
$S \subseteq \widetilde{\mathscr{E}}$,
$\sum_{(\alpha, \beta) \in S} p^\alpha q^\beta \le C n / (\log n)^2$. -/
theorem truncExpPairFinset_subset_sum_le_div_log_sq {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ S ∈ (truncExpPairFinset p q n).powerset,
        ((∑ ab ∈ S, p ^ ab.1 * q ^ ab.2 : ℕ) : ℝ) ≤
          C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, N₁, hN₁, hcard⟩ := card_truncExpPairFinset_approx hp hq
  set lp : ℝ := Real.log (p : ℝ)
  set lq : ℝ := Real.log (q : ℝ)
  have hlp_pos : 0 < lp := log_natCast_pos hp
  have hlq_pos : 0 < lq := log_natCast_pos hq
  let C : ℝ := 1 / (2 * lp * lq) + C₁
  refine ⟨C, by positivity, N₁, hN₁, fun n hn S hS ↦ ?_⟩
  have hLn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsub : S ⊆ truncExpPairFinset p q n := Finset.mem_powerset.mp hS
  have hsum_nat : ∑ ab ∈ S, p ^ ab.1 * q ^ ab.2 ≤
      (truncExpPairFinset p q n).card * truncExpBound n := by
    calc
      ∑ ab ∈ S, p ^ ab.1 * q ^ ab.2
        ≤ ∑ _ab ∈ S, truncExpBound n := Finset.sum_le_sum fun ab hab ↦
            pow_mul_pow_le_truncExpBound_of_mem hp hq (hsub hab)
      _ = S.card * truncExpBound n := by simp
      _ ≤ (truncExpPairFinset p q n).card * truncExpBound n :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
  have hsum_real : ((∑ ab ∈ S, p ^ ab.1 * q ^ ab.2 : ℕ) : ℝ) ≤
      ((truncExpPairFinset p q n).card : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 4) :=
    (by exact_mod_cast hsum_nat : _ ≤ ((truncExpPairFinset p q n).card : ℝ) * _).trans
      (mul_le_mul_of_nonneg_left (truncExpBound_le (by omega)) (Nat.cast_nonneg _))
  have hcard_upper : ((truncExpPairFinset p q n).card : ℝ) ≤
      C * (Real.log (n : ℝ)) ^ 2 := by
    have habs := (le_abs_self _).trans (hcard n hn)
    have hLL_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := (log_self_lt hLn_pos).le
    have hprod_le : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h2 : (Real.log (n : ℝ)) ^ 2 / (2 * lp * lq) + C₁ * (Real.log (n : ℝ)) ^ 2 =
        C * (Real.log (n : ℝ)) ^ 2 := by dsimp [C]; ring
    nlinarith
  have hdiv_nonneg : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 :=
    div_nonneg (Nat.cast_nonneg n) (pow_pos hLn_pos 4).le
  calc
    ((∑ ab ∈ S, p ^ ab.1 * q ^ ab.2 : ℕ) : ℝ)
      ≤ C * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 4) :=
          hsum_real.trans (mul_le_mul_of_nonneg_right hcard_upper hdiv_nonneg)
    _ = C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by field_simp [hLn_pos.ne']

/-- Subset-sum remainder bound for `truncExpPairFinset p q n`: for $p > 1$ and $q > 1$, there
exists $N_0 \ge 3$ such that for all $n \ge N_0$ and every $S \subseteq \widetilde{\mathscr{E}}$,
$\sum_{(\alpha, \beta) \in S} p^\alpha q^\beta \le \lfloor n / 2 \rfloor$ and
$n - \sum_{(\alpha, \beta) \in S} p^\alpha q^\beta > n / 2$ in $\mathbb{R}$. -/
theorem truncExpPairFinset_subset_sum_bound {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ S ∈ (truncExpPairFinset p q n).powerset,
        (∑ ab ∈ S, p ^ ab.1 * q ^ ab.2) ≤ n / 2 ∧
        (n : ℝ) / 2 < ((n - ∑ ab ∈ S, p ^ ab.1 * q ^ ab.2 : ℕ) : ℝ) := by
  obtain ⟨C, hC_pos, N₁, hN₁, hbound⟩ := truncExpPairFinset_subset_sum_le_div_log_sq hp hq
  let N₂ : ℕ := ⌊Real.exp (Real.sqrt (3 * C))⌋₊ + 3
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun n hn S hS ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hexp_lt : Real.exp (Real.sqrt (3 * C)) < (n : ℝ) := by
    have hlt : Real.exp (Real.sqrt (3 * C)) < (⌊Real.exp (Real.sqrt (3 * C))⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle : (⌊Real.exp (Real.sqrt (3 * C))⌋₊ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn₂
    linarith
  have hlog_gt : Real.sqrt (3 * C) < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog_sq_gt : 3 * C < (Real.log (n : ℝ)) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hlog_gt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by have := le_trans hN₁ hn₁; omega : 0 < n)
  set s : ℕ := ∑ ab ∈ S, p ^ ab.1 * q ^ ab.2
  have hs_lt_third : (s : ℝ) < (n : ℝ) / 3 := by
    refine lt_of_le_of_lt (hbound n hn₁ S hS) ?_
    rw [div_lt_div_iff₀ (by linarith : 0 < (Real.log (n : ℝ)) ^ 2) (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have h3s_lt_n : 3 * s < n := by exact_mod_cast (by linarith : (3 : ℝ) * (s : ℝ) < (n : ℝ))
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_sub (by omega : s ≤ n)]
  linarith

/-! ### 4. Finite-Set Representation Formula and Concrete Evaluations -/

/-- For $p > 1$ and $q > 1$, the representation count $f_{p,q}(n)$ equals the number of subsets
of $\{p^\alpha q^\beta : (\alpha, \beta) \in \mathscr{E}\}$ whose elements sum to $n$. -/
theorem expRepCount_eq_card_filter_powerset {p q n : ℕ} (hp : 1 < p) (hq : 1 < q) :
    expRepCount p q n =
      (((expPairBoundFinset p q n).image (fun ab ↦ p ^ ab.1 * q ^ ab.2)).powerset.filter
        (fun F ↦ F.sum id = n)).card := by
  let E : Finset ℕ := (expPairBoundFinset p q n).image (fun ab ↦ p ^ ab.1 * q ^ ab.2)
  have hEq : expRepSet p q n = ↑(E.powerset.filter (fun F ↦ F.sum id = n)) := by
    ext F
    simp only [mem_expRepSet_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun ⟨hmem, hsum⟩ ↦ ⟨fun x hx ↦ ?_, hsum⟩, fun ⟨hsub, hsum⟩ ↦ ⟨fun x hx ↦ ?_, hsum⟩⟩
    · obtain ⟨α, β, rfl⟩ := hmem x hx
      have hle : p ^ α * q ^ β ≤ n := by
        have h1 : p ^ α * q ^ β ≤ F.sum id :=
          Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
        omega
      exact Finset.mem_image.mpr ⟨(α, β), (mem_expPairBoundFinset_iff hp hq (α, β)).mpr hle, rfl⟩
    · rcases Finset.mem_image.mp (hsub hx) with ⟨ab, _, rfl⟩
      exact pow_mul_pow_mem_expPairSet p q ab.1 ab.2
  rw [expRepCount_def, hEq, Set.ncard_coe_finset]

private lemma expPairBoundFinset_two_three_three :
    expPairBoundFinset 2 3 3 = {(0, 0), (1, 0), (0, 1)} := by
  rw [expPairBoundFinset_def]
  decide

private lemma expPairBoundFinset_two_three_six :
    expPairBoundFinset 2 3 6 = {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)} := by
  rw [expPairBoundFinset_def]
  decide

/-- There are exactly $3$ pairs $(\alpha, \beta) \in \mathbb{N}^2$ with $2^\alpha 3^\beta \le 3$,
corresponding to $\{1, 2, 3\}$. -/
theorem card_expPairBoundFinset_two_three_three :
    (expPairBoundFinset 2 3 3).card = 3 := by
  rw [expPairBoundFinset_two_three_three]
  decide

/-- There are exactly $5$ pairs $(\alpha, \beta) \in \mathbb{N}^2$ with $2^\alpha 3^\beta \le 6$,
corresponding to $\{1, 2, 3, 4, 6\}$. -/
theorem card_expPairBoundFinset_two_three_six :
    (expPairBoundFinset 2 3 6).card = 5 := by
  rw [expPairBoundFinset_two_three_six]
  decide

/-- Concrete evaluation $f_{2,3}(3) = 2$, witnessing the two representations $3 = 3$ and
$3 = 1 + 2$. -/
theorem expRepCount_two_three_three : expRepCount 2 3 3 = 2 := by
  rw [expRepCount_eq_card_filter_powerset (by decide) (by decide),
    expPairBoundFinset_two_three_three]
  decide

/-- Concrete evaluation $f_{2,3}(6) = 3$, witnessing the three representations $6 = 6$,
$6 = 2 + 4$, and $6 = 1 + 2 + 3$. -/
theorem expRepCount_two_three_six : expRepCount 2 3 6 = 3 := by
  rw [expRepCount_eq_card_filter_powerset (by decide) (by decide),
    expPairBoundFinset_two_three_six]
  decide

end Papers.arxiv_2503_11676

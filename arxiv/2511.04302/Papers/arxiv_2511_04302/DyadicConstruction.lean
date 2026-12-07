module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Angelini, Ursula Molter, "Two-Scale
   Frostman Measures", arXiv:2511.04302, https://arxiv.org/abs/2511.04302. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04302.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Dyadic Measure Construction for Two-Scale Frostman Measures (`arXiv:2511.04302`)

This module formalizes the dyadic tree branching product, inductive top-down mass capping,
maximal saturated dyadic cover partition, total mass lower bound, and weak-* Radon probability
measure extraction from the proof of Theorem 3.2 (Section 3, lines 217–393) of Nicolás Angelini
and Úrsula Molter, *Two-Scale Frostman Measures* (`arXiv:2511.04302v2`).

## Main declarations

- `Papers.arxiv_2511_04302.dyadicBranchingProd`,
  `Papers.arxiv_2511_04302.sum_inv_dyadicBranchingProd_activeChildren`,
  `Papers.arxiv_2511_04302.rpow_le_dyadicBranchingProd`: cumulative active branching product
  `\Phi_{m+1}(Q)`, projective mass preservation (line 251), and fine-scale lower bound
  `2^{s(n-m)} \le \Phi_{m+1}(Q)` (Eq. (10), line 367).
- `Papers.arxiv_2511_04302.activeDescendantsAtBase`,
  `Papers.arxiv_2511_04302.dyadicInitWeight`, `Papers.arxiv_2511_04302.rescaleDyadicWeight`,
  `Papers.arxiv_2511_04302.dyadicCappedWeight`, `Papers.arxiv_2511_04302.dyadicLevelMass`:
  initial dyadic weight `\mu_m`, inductive ancestor capping `\mu_{m-k}`, and level-`n` cube mass.
- `Papers.arxiv_2511_04302.sum_dyadicCappedWeight_le`,
  `Papers.arxiv_2511_04302.dyadicCappedWeight_anti`,
  `Papers.arxiv_2511_04302.dyadicLevelMass_anti`,
  `Papers.arxiv_2511_04302.exists_saturated_dyadicAncestor`: coarse-scale upper bound
  Eq. (7), step monotonicity Eq. (8), and saturated ancestor existence.
- `Papers.arxiv_2511_04302.line311_literal_formula_violates_monotonicity`: concrete compact-set
  counterexample on `EuclideanSpace ℝ (Fin 1)` to the literal unscaled formula on line 311.
- `Papers.arxiv_2511_04302.maxSaturatedStep`,
  `Papers.arxiv_2511_04302.div_lt_sum_dyadicCappedWeight_of_cover_lower_bound`,
  `Papers.arxiv_2511_04302.exists_intermediateFrostmanMeasure_of_cover_lower_bound`,
  `Papers.arxiv_2511_04302.exists_twoScaleFrostmanMeasure_of_cover_lower_bound`: maximal
  saturated cover, total mass lower bound, and single/two-scale Frostman measure extraction.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04302

/-! ### Section 3.1: Dyadic Branching Product `\Phi_{m+1}(Q)` -/

/-- Recursive helper for the cumulative active branching product `\Phi_{m+1}(Q)` over `k` steps
above base level `m` (Section 3, line 239). -/
noncomputable def dyadicBranchingProdSteps {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) : ℕ → (Fin d → ℤ) → ℕ
  | 0, _ => 1
  | k + 1, q =>
    dyadicBranchingProdSteps E m k (dyadicAncestor 1 q) *
      activeChildCount E (m + k) (dyadicAncestor 1 q)

/-- Unfolding lemma for `dyadicBranchingProdSteps` at `0`. -/
@[simp]
theorem dyadicBranchingProdSteps_zero {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) (q : Fin d → ℤ) : dyadicBranchingProdSteps E m 0 q = 1 := by rfl

/-- Unfolding lemma for `dyadicBranchingProdSteps` at `k + 1`. -/
theorem dyadicBranchingProdSteps_succ {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (m k : ℕ) (q : Fin d → ℤ) :
    dyadicBranchingProdSteps E m (k + 1) q =
      dyadicBranchingProdSteps E m k (dyadicAncestor 1 q) *
        activeChildCount E (m + k) (dyadicAncestor 1 q) := by rfl

/-- The cumulative active branching product
`\Phi_{m+1}(Q) = \prod_{i=0}^{n-(m+1)} \#\mathcal{Q}_{n-i}(Q^{*_i})` for a level-`n` dyadic cube
`q` relative to base level `m` (Section 3, line 239). -/
noncomputable def dyadicBranchingProd {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (m n : ℕ) (q : Fin d → ℤ) : ℕ :=
  dyadicBranchingProdSteps E m (n - m) q

/-- Unfolding lemma for `dyadicBranchingProd`. -/
theorem dyadicBranchingProd_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (m n : ℕ) (q : Fin d → ℤ) :
    dyadicBranchingProd E m n q = dyadicBranchingProdSteps E m (n - m) q := by rfl

/-- At the base level `n = m`, `dyadicBranchingProd E m m q = 1`. -/
@[simp]
theorem dyadicBranchingProd_self {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) (q : Fin d → ℤ) : dyadicBranchingProd E m m q = 1 := by
  simp [dyadicBranchingProd]

/-- For `n ≤ m`, `dyadicBranchingProd E m n q = 1`. -/
theorem dyadicBranchingProd_of_le {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    {m n : ℕ} (hnm : n ≤ m) (q : Fin d → ℤ) : dyadicBranchingProd E m n q = 1 := by
  simp [dyadicBranchingProd, Nat.sub_eq_zero_of_le hnm]

/-- Step recurrence for `dyadicBranchingProd` when `m ≤ n`:
`\Phi_{m+1}(Q) = \Phi_{m+1}(Q^{*_1}) \cdot \#\mathcal{Q}_{n+1}(Q)`. -/
theorem dyadicBranchingProd_succ {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    {m n : ℕ} (hmn : m ≤ n) (q : Fin d → ℤ) :
    dyadicBranchingProd E m (n + 1) q =
      dyadicBranchingProd E m n (dyadicAncestor 1 q) *
        activeChildCount E n (dyadicAncestor 1 q) := by
  rw [dyadicBranchingProd_def, Nat.succ_sub hmn, dyadicBranchingProdSteps_succ,
    Nat.add_sub_of_le hmn, ← dyadicBranchingProd_def]

/-- Any ancestor of an active level-`n` dyadic cube is active at level `n - i` (`i ≤ n`). -/
theorem dyadicAncestor_mem_activeDyadicCubes {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) {n i : ℕ} (hi : i ≤ n) {q : Fin d → ℤ}
    (hq : q ∈ activeDyadicCubes E n) :
    dyadicAncestor i q ∈ activeDyadicCubes E (n - i) := by
  rw [mem_activeDyadicCubes_iff hE] at hq ⊢
  obtain ⟨x, hxE, hxq⟩ := hq
  exact ⟨x, hxE, dyadicCubeSet_subset_dyadicAncestor hi q hxq⟩

/-- For a bounded set `E`, `q'` belongs to `activeChildrenFinset E n q` if and only if
`dyadicAncestor 1 q' = q` and `q' ∈ activeDyadicCubes E (n + 1)`. -/
theorem mem_activeChildrenFinset_iff_activeDyadicCubes {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    {n : ℕ} {q q' : Fin d → ℤ} :
    q' ∈ activeChildrenFinset E n q ↔
      dyadicAncestor 1 q' = q ∧ q' ∈ activeDyadicCubes E (n + 1) := by
  rw [mem_activeChildrenFinset_iff, mem_dyadicChildren_iff, mem_activeDyadicCubes_iff hE]

/-- For a bounded set `E`, `m ≤ n`, and any active cube `q ∈ activeDyadicCubes E n`,
`0 < dyadicBranchingProd E m n q`. -/
theorem dyadicBranchingProd_pos {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) {m n : ℕ} (hmn : m ≤ n) :
    ∀ {q : Fin d → ℤ}, q ∈ activeDyadicCubes E n → 0 < dyadicBranchingProd E m n q := by
  induction n, hmn using Nat.le_induction with
  | base => intro q _; simp
  | succ n hmn ih =>
    intro q hq
    rw [dyadicBranchingProd_succ E hmn q]
    have hanc : dyadicAncestor 1 q ∈ activeDyadicCubes E n := by
      simpa using dyadicAncestor_mem_activeDyadicCubes hE (Nat.le_add_left 1 n) hq
    exact Nat.mul_pos (ih hanc) (activeChildCount_pos ((mem_activeDyadicCubes_iff hE).mp hanc))

/-- Projective mass identity for `dyadicBranchingProd` (Section 3, line 251): summing
`(\Phi_{m+1}(Q'))^{-1}` over all active level-`(n+1)` children `Q'` of an active level-`n` cube
`Q` recovers `(\Phi_{m+1}(Q))^{-1}`. -/
theorem sum_inv_dyadicBranchingProd_activeChildren {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    {m n : ℕ} (hmn : m ≤ n) {q : Fin d → ℤ} (hq : q ∈ activeDyadicCubes E n) :
    ∑ q' ∈ activeChildrenFinset E n q, ((dyadicBranchingProd E m (n + 1) q' : ℝ))⁻¹ =
      ((dyadicBranchingProd E m n q : ℝ))⁻¹ := by
  have hcongr :
      ∑ q' ∈ activeChildrenFinset E n q, ((dyadicBranchingProd E m (n + 1) q' : ℝ))⁻¹ =
        ∑ _q' ∈ activeChildrenFinset E n q,
          (((dyadicBranchingProd E m n q : ℝ) * (activeChildCount E n q : ℝ)))⁻¹ := by
    refine Finset.sum_congr rfl fun q' hq' ↦ ?_
    have hanc := ((mem_activeChildrenFinset_iff_activeDyadicCubes hE).mp hq').1
    rw [dyadicBranchingProd_succ E hmn q', hanc, Nat.cast_mul]
  rw [hcongr, Finset.sum_const, ← activeChildCount_def, nsmul_eq_mul, mul_inv]
  have hcnt_ne : (activeChildCount E n q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (activeChildCount_pos ((mem_activeDyadicCubes_iff hE).mp hq)).ne'
  rw [← mul_assoc, mul_comm (activeChildCount E n q : ℝ), mul_inv_cancel_right₀ hcnt_ne]

/-- Lower bound `2^{s(n-m)} \le \Phi_{m+1}(Q)` on the cumulative branching product when every
level `k ≥ m` satisfies `2^s \le \mathcal{N}_k(E)` (Section 3, Eq. (10), line 367). -/
theorem rpow_le_dyadicBranchingProd {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) {s : ℝ} {m : ℕ}
    (hs : ∀ k ≥ m, (2 : ℝ) ^ s ≤ (dyadicMinBranching E k : ℝ))
    {n : ℕ} (hmn : m ≤ n) :
    ∀ {q : Fin d → ℤ}, q ∈ activeDyadicCubes E n →
      (2 : ℝ) ^ (s * ((n - m : ℕ) : ℝ)) ≤ (dyadicBranchingProd E m n q : ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => intro q _; simp
  | succ n hmn ih =>
    intro q hq
    have hanc : dyadicAncestor 1 q ∈ activeDyadicCubes E n := by
      simpa using dyadicAncestor_mem_activeDyadicCubes hE (Nat.le_add_left 1 n) hq
    have hsub : ((n + 1 - m : ℕ) : ℝ) = ((n - m : ℕ) : ℝ) + 1 := by
      rw [Nat.succ_sub hmn, Nat.cast_succ]
    rw [hsub, mul_add, mul_one, Real.rpow_add two_pos, dyadicBranchingProd_succ E hmn q,
      Nat.cast_mul]
    have hstep : (2 : ℝ) ^ s ≤ (activeChildCount E n (dyadicAncestor 1 q) : ℝ) :=
      (hs n hmn).trans (Nat.cast_le.mpr (dyadicMinBranching_le_activeChildCount hanc))
    exact mul_le_mul (ih hanc) hstep (by positivity) (by positivity)

/-! ### Section 3.2: Initial Dyadic Mass `\mu_m` and Inductive Capping `\mu_{m-k}` -/

/-- The active level-`m` dyadic descendants of a level-`(m - i)` dyadic cube `p`: all
`q ∈ activeDyadicCubes E m` with `dyadicAncestor i q = p`. -/
noncomputable def activeDescendantsAtBase {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (m i : ℕ) (p : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (activeDyadicCubes E m).filter fun q ↦ dyadicAncestor i q = p

/-- Unfolding lemma for `activeDescendantsAtBase`. -/
theorem activeDescendantsAtBase_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (m i : ℕ) (p : Fin d → ℤ) :
    activeDescendantsAtBase E m i p =
      (activeDyadicCubes E m).filter fun q ↦ dyadicAncestor i q = p := by rfl

/-- Membership characterization for `activeDescendantsAtBase`. -/
theorem mem_activeDescendantsAtBase_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {m i : ℕ} {p q : Fin d → ℤ} :
    q ∈ activeDescendantsAtBase E m i p ↔
      q ∈ activeDyadicCubes E m ∧ dyadicAncestor i q = p := by
  rw [activeDescendantsAtBase_def, Finset.mem_filter]

/-- At `i = 0`, for any `q ∈ activeDyadicCubes E m`, `activeDescendantsAtBase E m 0 q = {q}`. -/
theorem activeDescendantsAtBase_zero_of_mem {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {m : ℕ} {q : Fin d → ℤ} (hq : q ∈ activeDyadicCubes E m) :
    activeDescendantsAtBase E m 0 q = {q} := by
  ext q'
  simp only [mem_activeDescendantsAtBase_iff, dyadicAncestor_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hq, h⟩⟩

/-- For `i ≤ j`, the level-`m` active descendants of `dyadicAncestor i q` are contained in the
level-`m` active descendants of `dyadicAncestor j q`. -/
theorem activeDescendantsAtBase_subset_of_le {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) {i j : ℕ} (hij : i ≤ j) (q : Fin d → ℤ) :
    activeDescendantsAtBase E m i (dyadicAncestor i q) ⊆
      activeDescendantsAtBase E m j (dyadicAncestor j q) := by
  intro q' hq'
  rw [mem_activeDescendantsAtBase_iff] at hq' ⊢
  refine ⟨hq'.1, ?_⟩
  rw [← Nat.add_sub_of_le hij, ← dyadicAncestor_add, hq'.2, dyadicAncestor_add]

/-- The initial level-`m` dyadic mass `\mu_m(Q)` assigning `(2 : ℝ) ^ (-(m : ℝ) * t)` to each
active cube `q ∈ activeDyadicCubes E m` and `0` otherwise (Section 3, line 237 and line 251). -/
noncomputable def dyadicInitWeight {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m : ℕ) (q : Fin d → ℤ) : ℝ :=
  if q ∈ activeDyadicCubes E m then (2 : ℝ) ^ (-(m : ℝ) * t) else 0

/-- Unfolding lemma for `dyadicInitWeight`. -/
theorem dyadicInitWeight_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m : ℕ) (q : Fin d → ℤ) :
    dyadicInitWeight E t m q =
      if q ∈ activeDyadicCubes E m then (2 : ℝ) ^ (-(m : ℝ) * t) else 0 := by rfl

/-- One top-down capping step from level `m` to ancestor level `m - i`: if the total weight
`S = \sum_{q' \in \mathcal{D}_m(p)} w(q')` on the level-`(m - i)` ancestor `p = Q^{*_i}` exceeds
`2^{-(m-i)t}`, rescale `w(q)` proportionally by `2^{-(m-i)t} / S` so that the capped mass on `p`
equals `2^{-(m-i)t}` while preserving monotonicity `\mu_{m-i} \le \mu_{m-i+1}` (Section 3, lines
269–327). -/
noncomputable def rescaleDyadicWeight {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m i : ℕ) (w : (Fin d → ℤ) → ℝ) (q : Fin d → ℤ) : ℝ :=
  let p := dyadicAncestor i q
  let S := ∑ q' ∈ activeDescendantsAtBase E m i p, w q'
  let cap := (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t)
  if cap < S then w q * (cap / S) else w q

/-- Unfolding lemma for `rescaleDyadicWeight`. -/
theorem rescaleDyadicWeight_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m i : ℕ) (w : (Fin d → ℤ) → ℝ) (q : Fin d → ℤ) :
    rescaleDyadicWeight E t m i w q =
      if (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) <
          ∑ q' ∈ activeDescendantsAtBase E m i (dyadicAncestor i q), w q' then
        w q * ((2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) /
          ∑ q' ∈ activeDescendantsAtBase E m i (dyadicAncestor i q), w q')
      else w q := by rfl

/-- The inductively capped level-`m` dyadic weight `\mu_{m-k}` on level-`m` dyadic cubes after
`k` ancestor capping steps (Section 3, lines 244–317). -/
noncomputable def dyadicCappedWeight {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m : ℕ) : ℕ → (Fin d → ℤ) → ℝ
  | 0, q => dyadicInitWeight E t m q
  | k + 1, q =>
    if k + 1 ≤ m then rescaleDyadicWeight E t m (k + 1) (dyadicCappedWeight E t m k) q
    else dyadicCappedWeight E t m k q

/-- Unfolding lemma for `dyadicCappedWeight` at `k = 0`. -/
@[simp]
theorem dyadicCappedWeight_zero {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m : ℕ) (q : Fin d → ℤ) :
    dyadicCappedWeight E t m 0 q = dyadicInitWeight E t m q := by rfl

/-- Unfolding lemma for `dyadicCappedWeight` at `k + 1`. -/
theorem dyadicCappedWeight_succ {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m k : ℕ) (q : Fin d → ℤ) :
    dyadicCappedWeight E t m (k + 1) q =
      if k + 1 ≤ m then rescaleDyadicWeight E t m (k + 1) (dyadicCappedWeight E t m k) q
      else dyadicCappedWeight E t m k q := by rfl

/-- The level-`n` dyadic cube mass `\mu_{m-k}(Q)` for `n ≥ m`, obtained by distributing the
level-`m` capped mass `dyadicCappedWeight E t m k (Q^{*_{n-m}})` uniformly across active
descendants via `dyadicBranchingProd E m n q` (Section 3, lines 246, 258, 311). -/
noncomputable def dyadicLevelMass {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m k n : ℕ) (q : Fin d → ℤ) : ℝ :=
  if q ∈ activeDyadicCubes E n then
    dyadicCappedWeight E t m k (dyadicAncestor (n - m) q) / (dyadicBranchingProd E m n q : ℝ)
  else 0

/-- Unfolding lemma for `dyadicLevelMass`. -/
theorem dyadicLevelMass_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m k n : ℕ) (q : Fin d → ℤ) :
    dyadicLevelMass E t m k n q =
      if q ∈ activeDyadicCubes E n then
        dyadicCappedWeight E t m k (dyadicAncestor (n - m) q) / (dyadicBranchingProd E m n q : ℝ)
      else 0 := by rfl

private lemma rescaleDyadicWeight_nonneg {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m i : ℕ) {w : (Fin d → ℤ) → ℝ} (hw : ∀ q, 0 ≤ w q) (q : Fin d → ℤ) :
    0 ≤ rescaleDyadicWeight E t m i w q := by
  rw [rescaleDyadicWeight_def]
  split_ifs with hlt
  · have hcap : (0 : ℝ) < (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) := by positivity
    exact mul_nonneg (hw q) (div_nonneg hcap.le (hcap.trans hlt).le)
  · exact hw q

private lemma rescaleDyadicWeight_le {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m i : ℕ) {w : (Fin d → ℤ) → ℝ} (hw : ∀ q, 0 ≤ w q) (q : Fin d → ℤ) :
    rescaleDyadicWeight E t m i w q ≤ w q := by
  rw [rescaleDyadicWeight_def]
  split_ifs with hlt
  · have hcap : (0 : ℝ) < (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) := by positivity
    exact mul_le_of_le_one_right (hw q) (div_le_one_of_le₀ hlt.le (hcap.trans hlt).le)
  · exact le_rfl

private lemma sum_rescaleDyadicWeight_eq_min {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m i : ℕ) (w : (Fin d → ℤ) → ℝ) (p : Fin d → ℤ) :
    ∑ q ∈ activeDescendantsAtBase E m i p, rescaleDyadicWeight E t m i w q =
      min (∑ q ∈ activeDescendantsAtBase E m i p, w q)
        ((2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t)) := by
  have hcongr :
      ∑ q ∈ activeDescendantsAtBase E m i p, rescaleDyadicWeight E t m i w q =
        ∑ q ∈ activeDescendantsAtBase E m i p,
          if (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) <
              ∑ q' ∈ activeDescendantsAtBase E m i p, w q' then
            w q * ((2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) /
              ∑ q' ∈ activeDescendantsAtBase E m i p, w q')
          else w q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    simp only [rescaleDyadicWeight_def, (mem_activeDescendantsAtBase_iff.mp hq).2]
  rw [hcongr]
  by_cases hlt :
      (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) < ∑ q' ∈ activeDescendantsAtBase E m i p, w q'
  · simp only [hlt, ↓reduceIte, ← Finset.sum_mul, min_eq_right hlt.le]
    have hcap : (0 : ℝ) < (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) := by positivity
    exact mul_div_cancel₀ _ (hcap.trans hlt).ne'
  · simp only [hlt, ↓reduceIte, min_eq_left (not_lt.mp hlt)]

/-- Nonnegativity of `dyadicCappedWeight`. -/
theorem dyadicCappedWeight_nonneg {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m k : ℕ) (q : Fin d → ℤ) :
    0 ≤ dyadicCappedWeight E t m k q := by
  induction k generalizing q with
  | zero =>
    rw [dyadicCappedWeight_zero, dyadicInitWeight_def]
    split_ifs <;> positivity
  | succ k ih =>
    rw [dyadicCappedWeight_succ]
    split_ifs
    · exact rescaleDyadicWeight_nonneg E t m (k + 1) ih q
    · exact ih q

/-- `dyadicCappedWeight` vanishes outside `activeDyadicCubes E m`. -/
theorem dyadicCappedWeight_eq_zero_of_notMem {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m k : ℕ) {q : Fin d → ℤ} (hq : q ∉ activeDyadicCubes E m) :
    dyadicCappedWeight E t m k q = 0 := by
  induction k with
  | zero => simp [dyadicInitWeight_def, hq]
  | succ k ih =>
    rw [dyadicCappedWeight_succ]
    split_ifs
    · rw [rescaleDyadicWeight_def, ih]; simp
    · exact ih

/-- At level `n = m`, `dyadicLevelMass E t m k m q = dyadicCappedWeight E t m k q`. -/
@[simp]
theorem dyadicLevelMass_self {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m k : ℕ) (q : Fin d → ℤ) :
    dyadicLevelMass E t m k m q = dyadicCappedWeight E t m k q := by
  rw [dyadicLevelMass_def]
  split_ifs with hq
  · simp
  · exact (dyadicCappedWeight_eq_zero_of_notMem E t m k hq).symm

/-- Single-step monotonicity `\mu_{m-(k+1)}(Q) \le \mu_{m-k}(Q)` (Section 3, Eq. (8),
line 326). -/
theorem dyadicCappedWeight_succ_le {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m k : ℕ) (q : Fin d → ℤ) :
    dyadicCappedWeight E t m (k + 1) q ≤ dyadicCappedWeight E t m k q := by
  rw [dyadicCappedWeight_succ]
  split_ifs
  · exact rescaleDyadicWeight_le E t m (k + 1) (dyadicCappedWeight_nonneg E t m k) q
  · exact le_rfl

/-- Monotonicity of `dyadicCappedWeight` across capping steps: for `k₁ ≤ k₂`,
`\mu_{m-k₂}(Q) \le \mu_{m-k₁}(Q)` (Section 3, Eq. (8), line 326). -/
theorem dyadicCappedWeight_anti {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (q : Fin d → ℤ) :
    dyadicCappedWeight E t m k₂ q ≤ dyadicCappedWeight E t m k₁ q := by
  induction k₂, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (dyadicCappedWeight_succ_le E t m k q).trans ih

/-- Nonnegativity of `dyadicLevelMass`. -/
theorem dyadicLevelMass_nonneg {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m k n : ℕ) (q : Fin d → ℤ) :
    0 ≤ dyadicLevelMass E t m k n q := by
  rw [dyadicLevelMass_def]
  split_ifs
  · exact div_nonneg (dyadicCappedWeight_nonneg E t m k _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- `dyadicLevelMass` vanishes outside `activeDyadicCubes E n`. -/
theorem dyadicLevelMass_eq_zero_of_notMem {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m k n : ℕ) {q : Fin d → ℤ} (hq : q ∉ activeDyadicCubes E n) :
    dyadicLevelMass E t m k n q = 0 := by
  simp [dyadicLevelMass_def, hq]

/-- Monotonicity of `dyadicLevelMass` across capping steps for all `n`: for `k₁ ≤ k₂`,
`\mu_{m-k₂}(Q) \le \mu_{m-k₁}(Q)` (Section 3, Eq. (8), line 326). -/
theorem dyadicLevelMass_anti {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) (q : Fin d → ℤ) :
    dyadicLevelMass E t m k₂ n q ≤ dyadicLevelMass E t m k₁ n q := by
  rw [dyadicLevelMass_def, dyadicLevelMass_def]
  split_ifs
  · exact div_le_div_of_nonneg_right
      (dyadicCappedWeight_anti E t m hk (dyadicAncestor (n - m) q)) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Coarse-scale upper bound `\mu_{m-k}(P) \le 2^{-(m-i)t}` for any level-`(m - i)` cube `p` and
`i ≤ k ≤ m` (Section 3, Eq. (7), line 321). -/
theorem sum_dyadicCappedWeight_le {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) {m i k : ℕ} (hik : i ≤ k) (hkm : k ≤ m) (p : Fin d → ℤ) :
    ∑ q ∈ activeDescendantsAtBase E m i p, dyadicCappedWeight E t m k q ≤
      (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hik
    subst hi0
    have hsub : activeDescendantsAtBase E m 0 p ⊆ {p} := fun q hq ↦ by
      rw [mem_activeDescendantsAtBase_iff, dyadicAncestor_zero] at hq
      exact Finset.mem_singleton.mpr hq.2
    calc ∑ q ∈ activeDescendantsAtBase E m 0 p, dyadicCappedWeight E t m 0 q
        ≤ ∑ q ∈ ({p} : Finset (Fin d → ℤ)), dyadicCappedWeight E t m 0 q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
            dyadicCappedWeight_nonneg E t m 0 q
      _ = dyadicInitWeight E t m p := by simp
      _ ≤ (2 : ℝ) ^ (-((m - 0 : ℕ) : ℝ) * t) := by
          rw [dyadicInitWeight_def, Nat.sub_zero]; split_ifs <;> [exact le_rfl; positivity]
  | succ k ih =>
    rcases eq_or_lt_of_le hik with rfl | hlt
    · have hstep :
          ∑ q ∈ activeDescendantsAtBase E m (k + 1) p, dyadicCappedWeight E t m (k + 1) q =
            ∑ q ∈ activeDescendantsAtBase E m (k + 1) p,
              rescaleDyadicWeight E t m (k + 1) (dyadicCappedWeight E t m k) q :=
        Finset.sum_congr rfl fun q _ ↦ by simp [dyadicCappedWeight_succ, hkm]
      rw [hstep, sum_rescaleDyadicWeight_eq_min]
      exact min_le_right _ _
    · exact (Finset.sum_le_sum fun q _ ↦ dyadicCappedWeight_succ_le E t m k q).trans
        (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hkm))

/-- Saturated ancestor existence (Section 3, lines 330–333): for any `k ≤ m` and active base-level
cube `q ∈ activeDyadicCubes E m`, there exists `i ≤ k` such that the ancestor `dyadicAncestor i q`
at level `m - i` achieves equality `\mu_{m-k}(Q^{*_i}) = 2^{-(m-i)t}` in Eq. (7). -/
theorem exists_saturated_dyadicAncestor {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) {m k : ℕ} (hkm : k ≤ m) {q : Fin d → ℤ} (hq : q ∈ activeDyadicCubes E m) :
    ∃ i ≤ k,
      ∑ q' ∈ activeDescendantsAtBase E m i (dyadicAncestor i q),
        dyadicCappedWeight E t m k q' = (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    rw [dyadicAncestor_zero, activeDescendantsAtBase_zero_of_mem hq, Finset.sum_singleton,
      dyadicCappedWeight_zero, dyadicInitWeight_def, ite_eq_left_iff.mpr (fun h ↦ (h hq).elim),
      Nat.sub_zero]
  | succ k ih =>
    let p := dyadicAncestor (k + 1) q
    by_cases hgt :
        (2 : ℝ) ^ (-((m - (k + 1) : ℕ) : ℝ) * t) <
          ∑ q' ∈ activeDescendantsAtBase E m (k + 1) p, dyadicCappedWeight E t m k q'
    · refine ⟨k + 1, le_rfl, ?_⟩
      have hstep :
          ∑ q' ∈ activeDescendantsAtBase E m (k + 1) p, dyadicCappedWeight E t m (k + 1) q' =
            ∑ q' ∈ activeDescendantsAtBase E m (k + 1) p,
              rescaleDyadicWeight E t m (k + 1) (dyadicCappedWeight E t m k) q' :=
        Finset.sum_congr rfl fun q' _ ↦ by simp [dyadicCappedWeight_succ, hkm]
      rw [hstep, sum_rescaleDyadicWeight_eq_min, min_eq_right hgt.le]
    · obtain ⟨i, hik, hsat⟩ := ih (Nat.le_of_succ_le hkm)
      refine ⟨i, Nat.le_succ_of_le hik, ?_⟩
      have hsub := activeDescendantsAtBase_subset_of_le E m (Nat.le_succ_of_le hik) q
      have hcongr :
          ∑ q' ∈ activeDescendantsAtBase E m i (dyadicAncestor i q),
            dyadicCappedWeight E t m (k + 1) q' =
          ∑ q' ∈ activeDescendantsAtBase E m i (dyadicAncestor i q),
            dyadicCappedWeight E t m k q' := by
        refine Finset.sum_congr rfl fun q' hq' ↦ ?_
        have hanc : dyadicAncestor (k + 1) q' = p :=
          (mem_activeDescendantsAtBase_iff.mp (hsub hq')).2
        rw [dyadicCappedWeight_succ, ite_eq_left_iff.mpr (fun h ↦ (h hkm).elim),
          rescaleDyadicWeight_def, hanc, ite_eq_right_iff.mpr (fun h ↦ (hgt h).elim)]
      rw [hcongr, hsat]

/-! ### Counterexample to the Unscaled Formula on Line 311 (`k = 1`, `m = 2`) -/

/-- Three-point compact subset `{0, 1/4, 1/2}` of `EuclideanSpace ℝ (Fin 1)` exhibiting
non-uniform dyadic branching at level `1` (`#\mathcal{Q}_2(P_1) = 2`, `#\mathcal{Q}_2(P_2) = 1`). -/
noncomputable def line311CounterexampleSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)),
   WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 4 : ℝ)),
   WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))}

/-- `line311CounterexampleSet` is compact. -/
theorem isCompact_line311CounterexampleSet : IsCompact line311CounterexampleSet :=
  ((Set.finite_singleton _).insert _ |>.insert _).isCompact

private lemma activeDyadicCubes_line311CounterexampleSet (n : ℕ) :
    activeDyadicCubes line311CounterexampleSet n =
      {dyadicCoord n (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))),
       dyadicCoord n (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 4 : ℝ))),
       dyadicCoord n (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))} := by
  ext q
  rw [mem_activeDyadicCubes_iff isCompact_line311CounterexampleSet.isBounded]
  simp only [line311CounterexampleSet, Set.Nonempty, mem_inter_iff, mem_insert_iff,
    mem_singleton_iff, mem_dyadicCubeSet_iff, Finset.mem_insert, Finset.mem_singleton]
  aesop

private lemma dyadicCoord_const_fin1 (n : ℕ) (c : ℝ) :
    dyadicCoord n (WithLp.toLp 2 (fun _ : Fin 1 ↦ c)) =
      fun _ : Fin 1 ↦ ⌊c / (2 : ℝ) ^ (-(n : ℤ))⌋ := by
  ext i; rw [dyadicCoord_apply]

/-- Concrete compact-set counterexample on `EuclideanSpace ℝ (Fin 1)` to the literal unscaled
formula `2^{-(m-k-1)t} / \Phi_{m-k}(Q)` on line 311 at `m = 2`, `k = 1`: for
`E = {0, 1/4, 1/2}` and `t = \log(3/2) / \log 2` (so `2^{-t} = 2/3`), the active level-`2` cube
`q₂ = (2)` (`[1/2, 3/4)`) has `\mu_1(q₂) = 4/9` and `\Phi_1(q₂) = 2`, so the literal formula for
`\mu_0(q₂)` evaluates to `2^0 / \Phi_1(q₂) = 1/2 > 4/9 = \mu_1(q₂)`, violating the monotonicity
`\mu_0(q₂) \le \mu_1(q₂)` of Eq. (8) (line 326), whereas proportional capping
yields `\mu_0(q₂) = 2/5 \le \mu_1(q₂)`. -/
theorem line311_literal_formula_violates_monotonicity :
    let E := line311CounterexampleSet
    let t := Real.log (3 / 2) / Real.log 2
    let q₂ : Fin 1 → ℤ := fun _ ↦ 2
    q₂ ∈ activeDyadicCubes E 2 ∧
      dyadicBranchingProd E 0 2 q₂ = 2 ∧
      dyadicCappedWeight E t 2 1 q₂ = 4 / 9 ∧
      dyadicCappedWeight E t 2 2 q₂ = 2 / 5 ∧
      dyadicCappedWeight E t 2 1 q₂ <
        (2 : ℝ) ^ (-((2 - 1 - 1 : ℕ) : ℝ) * t) / (dyadicBranchingProd E 0 2 q₂ : ℝ) := by
  dsimp only
  set E := line311CounterexampleSet
  set t := Real.log (3 / 2) / Real.log 2
  let q₀ : Fin 1 → ℤ := fun _ ↦ 0
  let q₁ : Fin 1 → ℤ := fun _ ↦ 1
  let q₂ : Fin 1 → ℤ := fun _ ↦ 2
  have h2t : (2 : ℝ) ^ (-t) = 2 / 3 := by
    have h1 : (2 : ℝ) ^ t = 3 / 2 := by
      dsimp only [t]; rw [Real.rpow_def_of_pos two_pos,
        mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by norm_num)]
    rw [Real.rpow_neg zero_le_two, h1, inv_div]
  have h2_2t : (2 : ℝ) ^ (-(2 * t)) = 4 / 9 := by
    rw [show -(2 * t) = -t + -t by ring, Real.rpow_add two_pos, h2t]; norm_num
  have h2_1t : (2 : ℝ) ^ (-((2 - 1 : ℕ) : ℝ) * t) = 2 / 3 := by simpa using h2t
  have hact1 : activeDyadicCubes E 1 = {q₀, q₁} := by
    rw [activeDyadicCubes_line311CounterexampleSet 1, dyadicCoord_const_fin1,
      dyadicCoord_const_fin1, dyadicCoord_const_fin1]
    have h0 : ⌊(0 : ℝ) / (2 : ℝ) ^ (-((1 : ℕ) : ℤ))⌋ = 0 := by norm_num
    have h1 : ⌊(1 / 4 : ℝ) / (2 : ℝ) ^ (-((1 : ℕ) : ℤ))⌋ = 0 := by norm_num
    have h2 : ⌊(1 / 2 : ℝ) / (2 : ℝ) ^ (-((1 : ℕ) : ℤ))⌋ = 1 := by norm_num
    rw [h0, h1, h2]; ext q; simp [q₀, q₁]
  have hact2 : activeDyadicCubes E 2 = {q₀, q₁, q₂} := by
    rw [activeDyadicCubes_line311CounterexampleSet 2, dyadicCoord_const_fin1,
      dyadicCoord_const_fin1, dyadicCoord_const_fin1]
    have h0 : ⌊(0 : ℝ) / (2 : ℝ) ^ (-((2 : ℕ) : ℤ))⌋ = 0 := by norm_num
    have h1 : ⌊(1 / 4 : ℝ) / (2 : ℝ) ^ (-((2 : ℕ) : ℤ))⌋ = 1 := by norm_num
    have h2 : ⌊(1 / 2 : ℝ) / (2 : ℝ) ^ (-((2 : ℕ) : ℤ))⌋ = 2 := by norm_num
    rw [h0, h1, h2]
  have hq01 : q₀ ≠ q₁ := fun h ↦ by have := congrFun h 0; norm_num [q₀, q₁] at this
  have hq02 : q₀ ≠ q₂ := fun h ↦ by have := congrFun h 0; norm_num [q₀, q₂] at this
  have hq12 : q₁ ≠ q₂ := fun h ↦ by have := congrFun h 0; norm_num [q₁, q₂] at this
  have hanc1_0 : dyadicAncestor 1 q₀ = q₀ := by ext i; simp [q₀]
  have hanc1_1 : dyadicAncestor 1 q₁ = q₀ := by ext i; simp [q₀, q₁]
  have hanc1_2 : dyadicAncestor 1 q₂ = q₁ := by ext i; simp [q₁, q₂]
  have hanc2_0 : dyadicAncestor 2 q₀ = q₀ := by ext i; simp [q₀]
  have hanc2_1 : dyadicAncestor 2 q₁ = q₀ := by ext i; simp [q₀, q₁]
  have hanc2_2 : dyadicAncestor 2 q₂ = q₀ := by ext i; simp [q₀, q₂]
  have hq2_mem : q₂ ∈ activeDyadicCubes E 2 := by simp [hact2]
  have hchildren0 : activeChildrenFinset E 0 q₀ = {q₀, q₁} := by
    ext q; rw [mem_activeChildrenFinset_iff_activeDyadicCubes
      isCompact_line311CounterexampleSet.isBounded, hact1]
    rcases eq_or_ne q q₀ with rfl | h0; · simp [hanc1_0]
    rcases eq_or_ne q q₁ with rfl | h1; { simp [hanc1_1] }; simp [h0, h1]
  have hchildren1 : activeChildrenFinset E 1 q₁ = {q₂} := by
    ext q; rw [mem_activeChildrenFinset_iff_activeDyadicCubes
      isCompact_line311CounterexampleSet.isBounded, hact2]
    rcases eq_or_ne q q₀ with rfl | h0; · simp [hanc1_0, hq01, hq02]
    rcases eq_or_ne q q₁ with rfl | h1; · simp [hanc1_1, hq01, hq12]
    rcases eq_or_ne q q₂ with rfl | h2; { simp [hanc1_2] }; simp [h0, h1, h2]
  have hprod : dyadicBranchingProd E 0 2 q₂ = 2 := by
    rw [dyadicBranchingProd_succ E (Nat.zero_le 1) q₂,
      dyadicBranchingProd_succ E (Nat.zero_le 0) (dyadicAncestor 1 q₂),
      dyadicBranchingProd_self, hanc1_2, hanc1_1, activeChildCount_def, activeChildCount_def,
      hchildren0, hchildren1, Finset.card_pair hq01, Finset.card_singleton]
  have hdesc1_0 : activeDescendantsAtBase E 2 1 q₀ = {q₀, q₁} := by
    ext q; rw [mem_activeDescendantsAtBase_iff, hact2]
    rcases eq_or_ne q q₀ with rfl | h0; · simp [hanc1_0]
    rcases eq_or_ne q q₁ with rfl | h1; · simp [hanc1_1]
    rcases eq_or_ne q q₂ with rfl | h2
    · simp [hanc1_2, hq01.symm, hq02.symm, hq12.symm]
    · simp [h0, h1, h2]
  have hdesc1_1 : activeDescendantsAtBase E 2 1 q₁ = {q₂} := by
    ext q; rw [mem_activeDescendantsAtBase_iff, hact2]
    rcases eq_or_ne q q₀ with rfl | h0; · simp [hanc1_0, hq01, hq02]
    rcases eq_or_ne q q₁ with rfl | h1; · simp [hanc1_1, hq01, hq12]
    rcases eq_or_ne q q₂ with rfl | h2; { simp [hanc1_2] }; simp [h0, h1, h2]
  have hdesc2_0 : activeDescendantsAtBase E 2 2 q₀ = {q₀, q₁, q₂} := by
    ext q; rw [mem_activeDescendantsAtBase_iff, hact2]
    rcases eq_or_ne q q₀ with rfl | h0; · simp [hanc2_0]
    rcases eq_or_ne q q₁ with rfl | h1; · simp [hanc2_1]
    rcases eq_or_ne q q₂ with rfl | h2; { simp [hanc2_2] }; simp [h0, h1, h2]
  have hw0_0 : dyadicCappedWeight E t 2 0 q₀ = 4 / 9 := by simp [dyadicInitWeight_def, hact2, h2_2t]
  have hw0_1 : dyadicCappedWeight E t 2 0 q₁ = 4 / 9 := by simp [dyadicInitWeight_def, hact2, h2_2t]
  have hw0_2 : dyadicCappedWeight E t 2 0 q₂ = 4 / 9 := by simp [dyadicInitWeight_def, hact2, h2_2t]
  have hw1_0 : dyadicCappedWeight E t 2 1 q₀ = 1 / 3 := by
    rw [dyadicCappedWeight_succ, ite_eq_left_iff.mpr (by omega), rescaleDyadicWeight_def,
      hanc1_0, hdesc1_0, Finset.sum_pair hq01, hw0_0, hw0_1, h2_1t]; norm_num
  have hw1_1 : dyadicCappedWeight E t 2 1 q₁ = 1 / 3 := by
    rw [dyadicCappedWeight_succ, ite_eq_left_iff.mpr (by omega), rescaleDyadicWeight_def,
      hanc1_1, hdesc1_0, Finset.sum_pair hq01, hw0_0, hw0_1, h2_1t]; norm_num
  have hw1_2 : dyadicCappedWeight E t 2 1 q₂ = 4 / 9 := by
    rw [dyadicCappedWeight_succ, ite_eq_left_iff.mpr (by omega), rescaleDyadicWeight_def,
      hanc1_2, hdesc1_1, Finset.sum_singleton, hw0_2, h2_1t]; norm_num
  have hw2_2 : dyadicCappedWeight E t 2 2 q₂ = 2 / 5 := by
    have hnot : q₀ ∉ ({q₁, q₂} : Finset (Fin 1 → ℤ)) := by simp [hq01, hq02]
    rw [dyadicCappedWeight_succ, ite_eq_left_iff.mpr (by omega), rescaleDyadicWeight_def,
      hanc2_2, hdesc2_0, Finset.sum_insert hnot, Finset.sum_pair hq12, hw1_0, hw1_1, hw1_2]
    norm_num
  refine ⟨hq2_mem, hprod, hw1_2, hw2_2, ?_⟩
  rw [hw1_2, hprod]; norm_num

/-! ### Section 3.3: Maximal Saturated Ancestor Cover and Total Mass Lower Bound -/

/-- The finite set of capping step indices `i ∈ {0, ..., ℓ}` for which the level-`(m - i)` ancestor
`dyadicAncestor i q` of `q` is saturated at step `ℓ` (Section 3, lines 332–334). -/
noncomputable def saturatedStepsFinset {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ : ℕ) (q : Fin d → ℤ) : Finset ℕ := by
  classical
  exact (Finset.range (ℓ + 1)).filter fun i ↦
    ∑ q' ∈ activeDescendantsAtBase E m i (dyadicAncestor i q),
      dyadicCappedWeight E t m ℓ q' = (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t)

/-- Unfolding lemma for `saturatedStepsFinset`. -/
theorem saturatedStepsFinset_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ : ℕ) (q : Fin d → ℤ) :
    saturatedStepsFinset E t m ℓ q =
      (Finset.range (ℓ + 1)).filter fun i ↦
        ∑ q' ∈ activeDescendantsAtBase E m i (dyadicAncestor i q),
          dyadicCappedWeight E t m ℓ q' = (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) := by rfl

/-- Membership characterization for `saturatedStepsFinset`. -/
theorem mem_saturatedStepsFinset_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {t : ℝ} {m ℓ : ℕ} {q : Fin d → ℤ} {i : ℕ} :
    i ∈ saturatedStepsFinset E t m ℓ q ↔
      i ≤ ℓ ∧
        ∑ q' ∈ activeDescendantsAtBase E m i (dyadicAncestor i q),
          dyadicCappedWeight E t m ℓ q' = (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) := by
  rw [saturatedStepsFinset_def, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- The maximal saturated ancestor step `i ≤ ℓ` of a level-`m` dyadic cube `q`, corresponding to
the largest dyadic ancestor cube `Q^{*_i} ∈ \mathcal{D}_{m-i}` containing `Q` that achieves
equality in Eq. (7) (Section 3, line 334). -/
noncomputable def maxSaturatedStep {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ : ℕ) (q : Fin d → ℤ) : ℕ :=
  (saturatedStepsFinset E t m ℓ q).sup id

/-- Unfolding lemma for `maxSaturatedStep`. -/
theorem maxSaturatedStep_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ : ℕ) (q : Fin d → ℤ) :
    maxSaturatedStep E t m ℓ q = (saturatedStepsFinset E t m ℓ q).sup id := by rfl

/-- `maxSaturatedStep E t m ℓ q` never exceeds `ℓ`. -/
theorem maxSaturatedStep_le {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ : ℕ) (q : Fin d → ℤ) :
    maxSaturatedStep E t m ℓ q ≤ ℓ := by
  rw [maxSaturatedStep_def]
  exact Finset.sup_le fun i hi ↦ (mem_saturatedStepsFinset_iff.mp hi).1

/-- Any saturated step `i ≤ ℓ` for `q` is at most `maxSaturatedStep E t m ℓ q`. -/
theorem le_maxSaturatedStep_of_saturated {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ : ℕ) (q : Fin d → ℤ) {i : ℕ} (hi : i ≤ ℓ)
    (hsat : ∑ q' ∈ activeDescendantsAtBase E m i (dyadicAncestor i q),
      dyadicCappedWeight E t m ℓ q' = (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t)) :
    i ≤ maxSaturatedStep E t m ℓ q := by
  rw [maxSaturatedStep_def]
  exact Finset.le_sup (f := id) (mem_saturatedStepsFinset_iff.mpr ⟨hi, hsat⟩)

/-- For `ℓ ≤ m` and `q ∈ activeDyadicCubes E m`, `maxSaturatedStep E t m ℓ q` belongs to
`saturatedStepsFinset E t m ℓ q`. -/
theorem maxSaturatedStep_mem_saturatedStepsFinset {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    {q : Fin d → ℤ} (hq : q ∈ activeDyadicCubes E m) :
    maxSaturatedStep E t m ℓ q ∈ saturatedStepsFinset E t m ℓ q := by
  obtain ⟨i, hiℓ, hsat⟩ := exists_saturated_dyadicAncestor E t hℓm hq
  have hne : (saturatedStepsFinset E t m ℓ q).Nonempty :=
    ⟨i, mem_saturatedStepsFinset_iff.mpr ⟨hiℓ, hsat⟩⟩
  rw [maxSaturatedStep_def, ← Finset.sup'_eq_sup hne, ← Finset.max'_eq_sup']
  exact Finset.max'_mem _ hne

/-- For `ℓ ≤ m` and `q ∈ activeDyadicCubes E m`, the ancestor of `q` at step
`i = maxSaturatedStep E t m ℓ q` achieves equality in Eq. (7). -/
theorem sum_dyadicCappedWeight_maxSaturatedStep {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    {q : Fin d → ℤ} (hq : q ∈ activeDyadicCubes E m) :
    ∑ q' ∈ activeDescendantsAtBase E m (maxSaturatedStep E t m ℓ q)
        (dyadicAncestor (maxSaturatedStep E t m ℓ q) q),
      dyadicCappedWeight E t m ℓ q' =
        (2 : ℝ) ^ (-((m - maxSaturatedStep E t m ℓ q : ℕ) : ℝ) * t) :=
  (mem_saturatedStepsFinset_iff.mp (maxSaturatedStep_mem_saturatedStepsFinset E t hℓm hq)).2

/-- The maximal saturated ancestor pair `(i, Q^{*_i})` of a level-`m` dyadic cube `q`. -/
noncomputable def maxSaturatedCube {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ : ℕ) (q : Fin d → ℤ) : ℕ × (Fin d → ℤ) :=
  (maxSaturatedStep E t m ℓ q, dyadicAncestor (maxSaturatedStep E t m ℓ q) q)

/-- The finite collection `{Q_1, ..., Q_p}` of maximal saturated ancestor cubes `(i, Q_r)` covering
`E` (Section 3, line 334). -/
noncomputable def maxSaturatedCubesFinset {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ : ℕ) : Finset (ℕ × (Fin d → ℤ)) :=
  by classical exact (activeDyadicCubes E m).image (maxSaturatedCube E t m ℓ)

private lemma maxSaturatedCube_eq_of_mem_activeDescendantsAtBase {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    {q q' : Fin d → ℤ} (hq : q ∈ activeDyadicCubes E m)
    (hq' : q' ∈ activeDescendantsAtBase E m (maxSaturatedStep E t m ℓ q)
      (dyadicAncestor (maxSaturatedStep E t m ℓ q) q)) :
    maxSaturatedCube E t m ℓ q' = maxSaturatedCube E t m ℓ q := by
  set i := maxSaturatedStep E t m ℓ q
  obtain ⟨hq'_act, hanc_i⟩ := mem_activeDescendantsAtBase_iff.mp hq'
  have hi_le : i ≤ maxSaturatedStep E t m ℓ q' := by
    refine le_maxSaturatedStep_of_saturated E t m ℓ q' (maxSaturatedStep_le E t m ℓ q) ?_
    rw [hanc_i]; exact sum_dyadicCappedWeight_maxSaturatedStep E t hℓm hq
  set j := maxSaturatedStep E t m ℓ q'
  have hj_le : j ≤ i := by
    have hanc_j : dyadicAncestor j q = dyadicAncestor j q' := by
      rw [← Nat.add_sub_of_le hi_le, ← dyadicAncestor_add, ← hanc_i, dyadicAncestor_add]
    refine le_maxSaturatedStep_of_saturated E t m ℓ q (maxSaturatedStep_le E t m ℓ q') ?_
    rw [hanc_j]; exact sum_dyadicCappedWeight_maxSaturatedStep E t hℓm hq'_act
  change (j, dyadicAncestor j q') = (i, dyadicAncestor i q)
  rw [le_antisymm hj_le hi_le, hanc_i]

private lemma filter_maxSaturatedCube_eq {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    {c : ℕ × (Fin d → ℤ)} (hc : c ∈ maxSaturatedCubesFinset E t m ℓ) :
    (activeDyadicCubes E m).filter (fun q' ↦ maxSaturatedCube E t m ℓ q' = c) =
      activeDescendantsAtBase E m c.1 c.2 := by
  classical
  simp only [maxSaturatedCubesFinset, Finset.mem_image] at hc
  obtain ⟨q, hq, rfl⟩ := hc
  ext q'
  simp only [Finset.mem_filter, mem_activeDescendantsAtBase_iff]
  refine ⟨fun ⟨hq', hEq⟩ ↦ ⟨hq', ?_⟩, fun hq' ↦
    ⟨hq'.1, maxSaturatedCube_eq_of_mem_activeDescendantsAtBase E t hℓm hq
      (mem_activeDescendantsAtBase_iff.mpr hq')⟩⟩
  have h1 : maxSaturatedStep E t m ℓ q' = maxSaturatedStep E t m ℓ q := congrArg Prod.fst hEq
  have h2 : dyadicAncestor (maxSaturatedStep E t m ℓ q') q' =
      dyadicAncestor (maxSaturatedStep E t m ℓ q) q := congrArg Prod.snd hEq
  rwa [h1] at h2

/-- Partition identity (Section 3, line 338): the sum of `2^{-(m-i)t}` over all maximal saturated
cubes `(i, Q_r) ∈ maxSaturatedCubesFinset E t m ℓ` equals the total capped mass
`\mu_{m-ℓ}(E) = \sum_{q \in \mathcal{D}_m(E)} \mu_{m-ℓ}(q)`. -/
theorem sum_maxSaturatedCubesFinset_eq {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) {m ℓ : ℕ} (hℓm : ℓ ≤ m) :
    ∑ c ∈ maxSaturatedCubesFinset E t m ℓ, (2 : ℝ) ^ (-((m - c.1 : ℕ) : ℝ) * t) =
      ∑ q ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun q hq ↦ Finset.mem_image_of_mem (maxSaturatedCube E t m ℓ) hq)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [filter_maxSaturatedCube_eq E t hℓm hc]
  simp only [Finset.mem_image] at hc
  obtain ⟨q, hq, rfl⟩ := hc
  exact (sum_dyadicCappedWeight_maxSaturatedStep E t hℓm hq).symm

/-- The maximal saturated cubes in `maxSaturatedCubesFinset E t m ℓ` cover `E` (Section 3,
line 334). -/
theorem subset_biUnion_maxSaturatedCubesFinset {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    (t : ℝ) {m ℓ : ℕ} (hℓm : ℓ ≤ m) :
    E ⊆ ⋃ c ∈ maxSaturatedCubesFinset E t m ℓ, dyadicCubeSet (m - c.1) c.2 := by
  classical
  intro x hx
  have hq : dyadicCoord m x ∈ activeDyadicCubes E m :=
    (mem_activeDyadicCubes_iff hE).mpr ⟨x, hx, mem_dyadicCubeSet_dyadicCoord m x⟩
  refine mem_iUnion₂.mpr ⟨maxSaturatedCube E t m ℓ (dyadicCoord m x),
    Finset.mem_image_of_mem _ hq, ?_⟩
  exact dyadicCubeSet_subset_dyadicAncestor
    ((maxSaturatedStep_le E t m ℓ (dyadicCoord m x)).trans hℓm) _
    (mem_dyadicCubeSet_dyadicCoord m x)

private def closedBox {d : ℕ} (a : Fin d → ℝ) (S : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ r : Fin d, x r ∈ Icc (a r) (a r + S)}

private lemma dist_le_of_mem_closedBox {d : ℕ} (a : Fin d → ℝ) {S : ℝ} (hS : 0 ≤ S)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBox a S) (hy : y ∈ closedBox a S) :
    dist x y ≤ Real.sqrt d * S := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ r : Fin d, dist (x r) (y r) ^ 2 ≤ ∑ _r : Fin d, S ^ 2 := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have habs : |x r - y r| ≤ S := abs_sub_le_iff.mpr ⟨by linarith [(hx r).2, (hy r).1],
      by linarith [(hy r).2, (hx r).1]⟩
    rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc √(∑ r : Fin d, dist (x r) (y r) ^ 2)
      ≤ √(∑ _r : Fin d, S ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * S := by
        simp [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hS]

private lemma isBounded_closedBox {d : ℕ} (a : Fin d → ℝ) {S : ℝ} (hS : 0 ≤ S) :
    Bornology.IsBounded (closedBox a S) := by
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
  have hx₀ : x₀ ∈ closedBox a S := fun r ↦ ⟨le_rfl, le_add_of_nonneg_right hS⟩
  exact (Metric.isBounded_iff_subset_closedBall x₀).mpr
    ⟨Real.sqrt d * S, fun x hx ↦ Metric.mem_closedBall.mpr (dist_le_of_mem_closedBox a hS hx hx₀)⟩

private lemma diam_closedBox {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) {S : ℝ} (hS : 0 ≤ S) :
    Metric.diam (closedBox a S) = Real.sqrt d * S := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦
      dist_le_of_mem_closedBox a hS hx hy) ?_
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
  let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun r ↦ a r + S)
  have hx₀ : x₀ ∈ closedBox a S := fun r ↦ ⟨le_rfl, le_add_of_nonneg_right hS⟩
  have hx₁ : x₁ ∈ closedBox a S := fun r ↦ ⟨le_add_of_nonneg_right hS, le_rfl⟩
  have hdist : dist x₀ x₁ = Real.sqrt d * S := by
    rw [EuclideanSpace.dist_eq]
    have hterm : ∀ r : Fin d, dist (x₀ r) (x₁ r) ^ 2 = S ^ 2 := fun r ↦ by
      change |a r - (a r + S)| ^ 2 = S ^ 2
      rw [show a r - (a r + S) = -S by ring, abs_neg, abs_of_nonneg hS]
    simp [hterm, Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hS]
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem (isBounded_closedBox a hS) hx₀ hx₁

private noncomputable def dyadicSubBox {d : ℕ} (δ θ : ℝ) (n : ℕ) (p : Fin d → ℤ)
    (v : Fin d → Fin (d + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  let L := (2 : ℝ) ^ (-(n : ℤ))
  closedBox (fun r ↦ (p r : ℝ) * L + (v r : ℝ) * (L / (d + 1 : ℝ)))
    (max (L / (d + 1 : ℝ)) (δ ^ (1 / θ) / Real.sqrt d))

private lemma dyadicCubeSet_subset_iUnion_dyadicSubBox {d : ℕ} (δ θ : ℝ) (n : ℕ)
    (p : Fin d → ℤ) :
    dyadicCubeSet n p ⊆ ⋃ v : Fin d → Fin (d + 1), dyadicSubBox δ θ n p v := by
  intro x hx
  rw [mem_dyadicCubeSet_iff_Ico] at hx
  let L := (2 : ℝ) ^ (-(n : ℤ))
  have hL_pos : 0 < L := by positivity
  let step := L / (d + 1 : ℝ)
  have hstep_pos : 0 < step := div_pos hL_pos (by positivity)
  have hlt : ∀ r : Fin d, ⌊(x r - (p r : ℝ) * L) / step⌋₊ < d + 1 := fun r ↦ by
    rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr (hx r).1) hstep_pos.le)]
    have hdiv_lt : (x r - (p r : ℝ) * L) / step < L / step :=
      (div_lt_div_iff_of_pos_right hstep_pos).mpr (by linarith [(hx r).2])
    have hLstep : L / step = (d + 1 : ℕ) := by
      dsimp only [step]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hL_pos.ne']; push_cast; rfl
    rwa [hLstep] at hdiv_lt
  let v : Fin d → Fin (d + 1) := fun r ↦ ⟨⌊(x r - (p r : ℝ) * L) / step⌋₊, hlt r⟩
  refine mem_iUnion.mpr ⟨v, fun r ↦ ?_⟩
  have hfloor_le : (v r : ℝ) ≤ (x r - (p r : ℝ) * L) / step :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr (hx r).1) hstep_pos.le)
  have h1 := (le_div_iff₀ hstep_pos).mp hfloor_le
  have h2 := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one ((x r - (p r : ℝ) * L) / step))
  have h3 : step ≤ max step (δ ^ (1 / θ) / Real.sqrt d) := le_max_left _ _
  exact ⟨by linarith, by linarith⟩

private lemma dyadicSubBox_props {d : ℕ} (hd : 0 < d) {δ θ : ℝ} (hθ : 0 < θ)
    {n : ℕ} (p : Fin d → ℤ) (v : Fin d → Fin (d + 1))
    (hL_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ δ) (hδ_le : δ ^ (1 / θ) ≤ δ)
    (hδ_2L : δ ^ (1 / θ) ≤ 2 * (2 : ℝ) ^ (-(n : ℤ))) :
    Bornology.IsBounded (dyadicSubBox δ θ n p v) ∧
      lowerDiamBound δ θ ≤ Metric.diam (dyadicSubBox δ θ n p v) ∧
      Metric.diam (dyadicSubBox δ θ n p v) ≤ δ ∧
      Metric.diam (dyadicSubBox δ θ n p v) ≤ 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
  let L := (2 : ℝ) ^ (-(n : ℤ))
  have hL_pos : 0 < L := by positivity
  let S := max (L / (d + 1 : ℝ)) (δ ^ (1 / θ) / Real.sqrt d)
  have hS_nonneg : 0 ≤ S := le_trans (by positivity) (le_max_left _ _)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hsqrt_le : Real.sqrt d ≤ (d + 1 : ℝ) := by
    have h1 : Real.sqrt d ≤ (d : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      nlinarith
    linarith
  have hdiam : Metric.diam (dyadicSubBox δ θ n p v) =
      max (Real.sqrt d * (L / (d + 1 : ℝ))) (δ ^ (1 / θ)) := by
    change Metric.diam (closedBox _ S) = _
    rw [diam_closedBox hd _ hS_nonneg, mul_max_of_nonneg _ _ hsqrt_pos.le,
      mul_div_cancel₀ _ hsqrt_pos.ne']
  have hfirst_le_L : Real.sqrt d * (L / (d + 1 : ℝ)) ≤ L := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < d + 1)).mpr (by nlinarith)
  refine ⟨isBounded_closedBox _ hS_nonneg, ?_, ?_, ?_⟩
  · rw [lowerDiamBound_of_pos hθ, hdiam]; exact le_max_right _ _
  · rw [hdiam]; exact max_le (hfirst_le_L.trans hL_le) hδ_le
  · rw [hdiam]; exact max_le (hfirst_le_L.trans (by linarith)) hδ_2L

/-- Total mass lower bound (Section 3, line 338): if `0 < d`, `0 < θ`, `0 ≤ t`, `ℓ ≤ m`,
`δ ^ (1 / θ) ≤ min δ (2 * 2^{-m})`, `2^{-(m-ℓ)} ≤ δ`, and every admissible `(δ, θ)`-intermediate
cover `U` of `E` satisfies `ε < coverDiamSum t U`, then
`ε / ((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) <`
`∑ q ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q`. -/
theorem div_lt_sum_dyadicCappedWeight_of_cover_lower_bound {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    {θ δ t ε : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    (hδ_le : δ ^ (1 / θ) ≤ δ) (hlo : δ ^ (1 / θ) ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)))
    (hhi : (2 : ℝ) ^ (-((m - ℓ : ℕ) : ℤ)) ≤ δ)
    (hcov : ∀ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
      IsIntermediateCover E θ δ U →
        Summable (fun i : I ↦ Metric.diam (U i) ^ t) → ε < coverDiamSum t U) :
    ε / ((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) <
      ∑ q ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q := by
  classical
  let 𝒞 := maxSaturatedCubesFinset E t m ℓ
  let 𝒱 : Finset (Fin d → Fin (d + 1)) := Finset.univ
  let ℐ := 𝒞 ×ˢ 𝒱
  let k := ℐ.card
  let e : Fin k ≃ ℐ := ℐ.equivFin.symm
  let U : Fin k → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ dyadicSubBox δ θ (m - (e j).1.1.1) (e j).1.1.2 (e j).1.2
  have hci_props : ∀ c ∈ 𝒞,
      (2 : ℝ) ^ (-((m - c.1 : ℕ) : ℤ)) ≤ δ ∧
        δ ^ (1 / θ) ≤ 2 * (2 : ℝ) ^ (-((m - c.1 : ℕ) : ℤ)) := by
    intro c hc
    simp only [𝒞, maxSaturatedCubesFinset, Finset.mem_image] at hc
    obtain ⟨q, _, rfl⟩ := hc
    have hi_le : (maxSaturatedCube E t m ℓ q).1 ≤ ℓ := maxSaturatedStep_le E t m ℓ q
    have hpow_hi : (2 : ℝ) ^ (-((m - (maxSaturatedCube E t m ℓ q).1 : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-((m - ℓ : ℕ) : ℤ)) := zpow_le_zpow_right₀ one_le_two (by omega)
    have hpow_lo : (2 : ℝ) ^ (-(m : ℤ)) ≤
        (2 : ℝ) ^ (-((m - (maxSaturatedCube E t m ℓ q).1 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    exact ⟨hpow_hi.trans hhi, hlo.trans (mul_le_mul_of_nonneg_left hpow_lo zero_le_two)⟩
  have hU_cov : IsIntermediateCover E θ δ U := by
    rw [isIntermediateCover_iff]
    refine ⟨inferInstance, ?_, fun j ↦ ?_⟩
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (subset_biUnion_maxSaturatedCubesFinset hE t hℓm hx)
      obtain ⟨v, hxv⟩ := mem_iUnion.mp
        (dyadicCubeSet_subset_iUnion_dyadicSubBox δ θ (m - c.1) c.2 hxc)
      have hcv : (c, v) ∈ ℐ := Finset.mem_product.mpr ⟨hc, Finset.mem_univ v⟩
      exact mem_iUnion.mpr ⟨e.symm ⟨(c, v), hcv⟩, by simpa [U] using hxv⟩
    · obtain ⟨h1, h2⟩ := hci_props (e j).1.1 (Finset.mem_product.mp (e j).2).1
      have hp := dyadicSubBox_props hd hθ (e j).1.1.2 (e j).1.2 h1 hδ_le h2
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hsum_le :
      coverDiamSum t U ≤
        ((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) *
          ∑ q ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q := by
    rw [coverDiamSum_fintype]
    have hbij :
        ∑ j : Fin k, Metric.diam (U j) ^ t =
          ∑ x ∈ ℐ, Metric.diam (dyadicSubBox δ θ (m - x.1.1) x.1.2 x.2) ^ t := by
      rw [← Finset.sum_coe_sort ℐ]
      exact e.sum_comp
        (fun x : ℐ ↦ Metric.diam (dyadicSubBox δ θ (m - x.1.1.1) x.1.1.2 x.1.2) ^ t)
    rw [hbij, Finset.sum_product]
    have hcard_V : (𝒱.card : ℝ) = (d + 1 : ℝ) ^ d := by simp [𝒱]
    calc ∑ c ∈ 𝒞, ∑ v ∈ 𝒱, Metric.diam (dyadicSubBox δ θ (m - c.1) c.2 v) ^ t
        ≤ ∑ c ∈ 𝒞, ∑ _v ∈ 𝒱, (2 : ℝ) ^ t * (2 : ℝ) ^ (-((m - c.1 : ℕ) : ℝ) * t) := by
          refine Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun v _ ↦ ?_
          obtain ⟨h1, h2⟩ := hci_props c hc
          have hp := dyadicSubBox_props hd hθ c.2 v h1 hδ_le h2
          calc Metric.diam (dyadicSubBox δ θ (m - c.1) c.2 v) ^ t
              ≤ (2 * (2 : ℝ) ^ (-((m - c.1 : ℕ) : ℤ))) ^ t :=
                Real.rpow_le_rpow Metric.diam_nonneg hp.2.2.2 ht
            _ = (2 : ℝ) ^ t * (2 : ℝ) ^ (-((m - c.1 : ℕ) : ℝ) * t) := by
                rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_intCast,
                  ← Real.rpow_mul zero_le_two]; push_cast; rfl
      _ = ((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) *
            ∑ c ∈ 𝒞, (2 : ℝ) ^ (-((m - c.1 : ℕ) : ℝ) * t) := by
          simp [Finset.sum_const, nsmul_eq_mul, hcard_V, ← Finset.mul_sum, mul_assoc]
      _ = ((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) *
            ∑ q ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q := by
          rw [sum_maxSaturatedCubesFinset_eq E t hℓm]
  have hlt := (hcov (Fin k) U hU_cov Summable.of_finite).trans_le hsum_le
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

/-! ### Section 3.4: Level-`n` Atomic Probability Measures and Radon Measure Extraction -/

private lemma exists_ge_dyadic_scale {m₀ : ℕ} {x : ℝ} (hx0 : 0 < x)
    (hhi : x < 2 * (2 : ℝ) ^ (-(m₀ : ℤ))) :
    ∃ n ≥ m₀, (2 : ℝ) ^ (-(n : ℤ)) ≤ x ∧ x < 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
  classical
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    have hinv : (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) = fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n := by
      ext n; rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hinv]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n : ℕ, m₀ ≤ n ∧ (2 : ℝ) ^ (-(n : ℤ)) ≤ x :=
    ((eventually_ge_atTop m₀).and (hlim.eventually (ge_mem_nhds hx0))).exists
  let n := Nat.find hex
  have hmn : m₀ ≤ n := (Nat.find_spec hex).1
  refine ⟨n, hmn, (Nat.find_spec hex).2, ?_⟩
  rcases eq_or_lt_of_le hmn with hEq | hlt
  · rwa [← hEq]
  · have hmin := Nat.find_min hex (Nat.sub_lt (Nat.zero_lt_of_lt hlt) zero_lt_one)
    have hnot : ¬ (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) ≤ x := fun h ↦ hmin ⟨by omega, h⟩
    push Not at hnot
    have heq : (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [show (-((n - 1 : ℕ) : ℤ)) = 1 + -(n : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
    rwa [heq] at hnot

private lemma le_of_zpow_neg_le_two_mul {m n : ℕ} {x : ℝ}
    (h1 : (2 : ℝ) ^ (-(m : ℤ)) ≤ x) (h2 : x < 2 * (2 : ℝ) ^ (-(n : ℤ))) :
    n ≤ m := by
  by_contra hlt
  have heq : 2 * (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (1 - (n : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one]
  have hpow : (2 : ℝ) ^ (1 - (n : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  linarith

private lemma sum_dyadicLevelMass_activeChildren {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    (t : ℝ) (m ℓ : ℕ) {n : ℕ} (hmn : m ≤ n) {q : Fin d → ℤ} (hq : q ∈ activeDyadicCubes E n) :
    ∑ q' ∈ activeChildrenFinset E n q, dyadicLevelMass E t m ℓ (n + 1) q' =
      dyadicLevelMass E t m ℓ n q := by
  have hcongr :
      ∑ q' ∈ activeChildrenFinset E n q, dyadicLevelMass E t m ℓ (n + 1) q' =
        ∑ q' ∈ activeChildrenFinset E n q,
          dyadicCappedWeight E t m ℓ (dyadicAncestor (n - m) q) *
            ((dyadicBranchingProd E m (n + 1) q' : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun q' hq' ↦ ?_
    obtain ⟨hanc1, hq'_act⟩ := (mem_activeChildrenFinset_iff_activeDyadicCubes hE).mp hq'
    have hanc : dyadicAncestor (n + 1 - m) q' = dyadicAncestor (n - m) q := by
      rw [show n + 1 - m = 1 + (n - m) by omega, ← dyadicAncestor_add, hanc1]
    rw [dyadicLevelMass_def, ite_eq_left_iff.mpr (fun h ↦ (h hq'_act).elim), hanc, div_eq_mul_inv]
  rw [hcongr, ← Finset.mul_sum, sum_inv_dyadicBranchingProd_activeChildren hE hmn hq,
    ← div_eq_mul_inv, dyadicLevelMass_def, ite_eq_left_iff.mpr (fun h ↦ (h hq).elim)]

private lemma sum_dyadicLevelMass_filter_dyadicAncestor {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    (t : ℝ) (m ℓ : ℕ) {k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (p : Fin d → ℤ) :
    ∑ q ∈ (activeDyadicCubes E n).filter (fun q ↦ dyadicAncestor (n - k) q = p),
      dyadicLevelMass E t m ℓ n q = dyadicLevelMass E t m ℓ k p := by
  induction n, hkn using Nat.le_induction generalizing p with
  | base =>
    by_cases hp : p ∈ activeDyadicCubes E k
    · have hfilt :
          (activeDyadicCubes E k).filter (fun q ↦ dyadicAncestor (k - k) q = p) = {p} := by
        ext q; simp only [Nat.sub_self, dyadicAncestor_zero, Finset.mem_filter,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hp, h⟩⟩
      rw [hfilt, Finset.sum_singleton]
    · have hfilt :
          (activeDyadicCubes E k).filter (fun q ↦ dyadicAncestor (k - k) q = p) = ∅ := by
        ext q; simp only [Nat.sub_self, dyadicAncestor_zero, Finset.mem_filter,
          Finset.notMem_empty, iff_false, not_and]
        rintro hq rfl; exact hp hq
      rw [hfilt, Finset.sum_empty, dyadicLevelMass_eq_zero_of_notMem E t m ℓ k hp]
  | succ n hkn ih =>
    let S₁ := (activeDyadicCubes E (n + 1)).filter (fun q' ↦ dyadicAncestor (n + 1 - k) q' = p)
    let S₀ := (activeDyadicCubes E n).filter (fun q ↦ dyadicAncestor (n - k) q = p)
    have hsub : n + 1 - k = 1 + (n - k) := by omega
    have hmaps : ∀ q' ∈ S₁, dyadicAncestor 1 q' ∈ S₀ := fun q' hq' ↦ by
      simp only [S₁, S₀, Finset.mem_filter] at hq' ⊢
      exact ⟨by simpa using dyadicAncestor_mem_activeDyadicCubes hE (Nat.le_add_left 1 n) hq'.1,
        by rw [dyadicAncestor_add, ← hsub, hq'.2]⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (dyadicLevelMass E t m ℓ (n + 1))]
    have hcongr :
        ∑ q ∈ S₀, ∑ q' ∈ S₁.filter (fun q' ↦ dyadicAncestor 1 q' = q),
          dyadicLevelMass E t m ℓ (n + 1) q' =
        ∑ q ∈ S₀, dyadicLevelMass E t m ℓ n q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp only [S₀, Finset.mem_filter] at hq
      have hfeq : S₁.filter (fun q' ↦ dyadicAncestor 1 q' = q) = activeChildrenFinset E n q := by
        ext q'
        simp only [S₁, Finset.mem_filter, mem_activeChildrenFinset_iff_activeDyadicCubes hE]
        refine ⟨fun ⟨⟨hq'1, _⟩, hq'2⟩ ↦ ⟨hq'2, hq'1⟩, fun ⟨hq'2, hq'1⟩ ↦ ⟨⟨hq'1, ?_⟩, hq'2⟩⟩
        rw [hsub, ← dyadicAncestor_add, hq'2, hq.2]
      rw [hfeq]
      exact sum_dyadicLevelMass_activeChildren hE t m ℓ (hmk.trans hkn) hq.1
    rw [hcongr, ih p]

private lemma sum_dyadicLevelMass_coarse {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    (t : ℝ) (m ℓ : ℕ) {i n : ℕ} (hi : i ≤ m) (hmn : m ≤ n) (p : Fin d → ℤ) :
    ∑ q ∈ (activeDyadicCubes E n).filter (fun q ↦ dyadicAncestor (n - (m - i)) q = p),
      dyadicLevelMass E t m ℓ n q =
        ∑ q₀ ∈ activeDescendantsAtBase E m i p, dyadicCappedWeight E t m ℓ q₀ := by
  let S := (activeDyadicCubes E n).filter (fun q ↦ dyadicAncestor (n - (m - i)) q = p)
  have hsub : n - (m - i) = (n - m) + i := by omega
  have hmaps : ∀ q ∈ S, dyadicAncestor (n - m) q ∈ activeDescendantsAtBase E m i p := fun q hq ↦ by
    simp only [S, Finset.mem_filter, mem_activeDescendantsAtBase_iff] at hq ⊢
    exact ⟨by simpa [Nat.sub_sub_self hmn] using
        dyadicAncestor_mem_activeDyadicCubes hE (Nat.sub_le n m) hq.1,
      by rw [dyadicAncestor_add, ← hsub, hq.2]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (dyadicLevelMass E t m ℓ n)]
  refine Finset.sum_congr rfl fun q₀ hq₀ ↦ ?_
  rw [mem_activeDescendantsAtBase_iff] at hq₀
  have hfeq :
      S.filter (fun q ↦ dyadicAncestor (n - m) q = q₀) =
        (activeDyadicCubes E n).filter (fun q ↦ dyadicAncestor (n - m) q = q₀) := by
    ext q; simp only [S, Finset.mem_filter]
    refine ⟨fun ⟨⟨hq1, _⟩, hq2⟩ ↦ ⟨hq1, hq2⟩, fun ⟨hq1, hq2⟩ ↦ ⟨⟨hq1, ?_⟩, hq2⟩⟩
    rw [hsub, ← dyadicAncestor_add, hq2, hq₀.2]
  rw [hfeq, sum_dyadicLevelMass_filter_dyadicAncestor hE t m ℓ le_rfl hmn q₀, dyadicLevelMass_self]

private lemma sum_dyadicLevelMass_eq_sum_dyadicCappedWeight {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    (t : ℝ) (m ℓ : ℕ) {n : ℕ} (hmn : m ≤ n) :
    ∑ q ∈ activeDyadicCubes E n, dyadicLevelMass E t m ℓ n q =
      ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀ := by
  have hmaps : ∀ q ∈ activeDyadicCubes E n, dyadicAncestor (n - m) q ∈ activeDyadicCubes E m :=
    fun q hq ↦ by
      simpa [Nat.sub_sub_self hmn] using dyadicAncestor_mem_activeDyadicCubes hE (Nat.sub_le n m) hq
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (dyadicLevelMass E t m ℓ n)]
  refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
  rw [sum_dyadicLevelMass_filter_dyadicAncestor hE t m ℓ le_rfl hmn q₀, dyadicLevelMass_self]

private noncomputable def dyadicAtomMeasure {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ n : ℕ) (M : ℝ) (q : Fin d → ℤ) : Measure (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : (E ∩ dyadicCubeSet n q).Nonempty then
    ENNReal.ofReal (dyadicLevelMass E t m ℓ n q / M) • Measure.dirac (Classical.choose h)
  else 0

private noncomputable def dyadicApproxMeasure {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ n : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  let M := ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀
  ∑ q ∈ activeDyadicCubes E n, dyadicAtomMeasure E t m ℓ n M q

private lemma dyadicApproxMeasure_apply {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (m ℓ n : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    dyadicApproxMeasure E t m ℓ n A =
      ∑ q ∈ activeDyadicCubes E n,
        dyadicAtomMeasure E t m ℓ n
          (∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀) q A := by
  simp [dyadicApproxMeasure]

private lemma dyadicApproxMeasure_compl_eq_zero {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hEm : MeasurableSet E) (t : ℝ) (m ℓ n : ℕ) :
    dyadicApproxMeasure E t m ℓ n Eᶜ = 0 := by
  classical
  rw [dyadicApproxMeasure_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  dsimp only [dyadicAtomMeasure]
  split_ifs with h
  · simp [Measure.dirac_apply' _ hEm.compl, (Classical.choose_spec h).1]
  · simp

private lemma dyadicApproxMeasure_univ {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    (t : ℝ) (m ℓ : ℕ) {n : ℕ} (hmn : m ≤ n)
    (hM : 0 < ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀) :
    dyadicApproxMeasure E t m ℓ n univ = 1 := by
  classical
  set M := ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀
  rw [dyadicApproxMeasure_apply]
  have hcongr :
      ∑ q ∈ activeDyadicCubes E n, dyadicAtomMeasure E t m ℓ n M q univ =
        ∑ q ∈ activeDyadicCubes E n, ENNReal.ofReal (dyadicLevelMass E t m ℓ n q / M) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hne : (E ∩ dyadicCubeSet n q).Nonempty := (mem_activeDyadicCubes_iff hE).mp hq
    simp [dyadicAtomMeasure, hne]
  rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦
    div_nonneg (dyadicLevelMass_nonneg E t m ℓ n q) hM.le),
    ← Finset.sum_div, sum_dyadicLevelMass_eq_sum_dyadicCappedWeight hE t m ℓ hmn,
    div_self hM.ne', ENNReal.ofReal_one]

private lemma dyadicApproxMeasure_dyadicCubeSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    (t : ℝ) (m ℓ : ℕ) {k n : ℕ} (hkn : k ≤ n) (p : Fin d → ℤ)
    (hM : 0 < ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀) :
    dyadicApproxMeasure E t m ℓ n (dyadicCubeSet k p) =
      ENNReal.ofReal
        ((∑ q ∈ (activeDyadicCubes E n).filter (fun q ↦ dyadicAncestor (n - k) q = p),
            dyadicLevelMass E t m ℓ n q) /
          ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀) := by
  classical
  set M := ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀
  have hmeas := measurableSet_dyadicCubeSet k p
  rw [dyadicApproxMeasure_apply,
    ← Finset.sum_filter_of_ne (p := fun q ↦ dyadicAncestor (n - k) q = p)]
  · have hcongr :
        ∑ q ∈ (activeDyadicCubes E n).filter (fun q ↦ dyadicAncestor (n - k) q = p),
          dyadicAtomMeasure E t m ℓ n M q (dyadicCubeSet k p) =
        ∑ q ∈ (activeDyadicCubes E n).filter (fun q ↦ dyadicAncestor (n - k) q = p),
          ENNReal.ofReal (dyadicLevelMass E t m ℓ n q / M) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      have hne : (E ∩ dyadicCubeSet n q).Nonempty := (mem_activeDyadicCubes_iff hE).mp hq.1
      have hmem : Classical.choose hne ∈ dyadicCubeSet k p :=
        (dyadicCubeSet_subset_iff_dyadicAncestor_eq hkn q p).mpr hq.2 (Classical.choose_spec hne).2
      simp [dyadicAtomMeasure, hne, Measure.dirac_apply' _ hmeas, hmem]
    rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦
      div_nonneg (dyadicLevelMass_nonneg E t m ℓ n q) hM.le), ← Finset.sum_div]
  · intro q hq hne_zero
    have hne : (E ∩ dyadicCubeSet n q).Nonempty := (mem_activeDyadicCubes_iff hE).mp hq
    by_contra hnot
    apply hne_zero
    have hmem_k : Classical.choose hne ∉ dyadicCubeSet k p := fun hmem ↦
      hnot (((dyadicCubeSet_subset_iff_dyadicAncestor_eq hkn q p).mp
        (Or.resolve_right (dyadicCubeSet_subset_or_disjoint hkn q p)
          (Set.not_disjoint_iff.mpr ⟨Classical.choose hne,
            (Classical.choose_spec hne).2, hmem⟩))))
    simp [dyadicAtomMeasure, hne, Measure.dirac_apply' _ hmeas, hmem_k]

private lemma dyadicApproxMeasure_ball_le_coarse {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) {m ℓ n : ℕ} (hℓm : ℓ ≤ m) (hmn : m ≤ n)
    (hM : ε / ((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) <
      ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr_lo : (2 : ℝ) ^ (-(m : ℤ)) ≤ r)
    (hr_hi : r < 2 * (2 : ℝ) ^ (-((m - ℓ : ℕ) : ℤ))) :
    dyadicApproxMeasure E t m ℓ n (Metric.ball x r) ≤
      ENNReal.ofReal (((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * t) / ε) * r ^ t) := by
  set M := ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀
  have hM_pos : 0 < M := lt_trans (by positivity) hM
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lo
  obtain ⟨k, hkl, hk_lo, hk_hi⟩ := exists_ge_dyadic_scale hr_pos hr_hi
  have hkm : k ≤ m := le_of_zpow_neg_le_two_mul hr_lo hk_hi
  let i := m - k
  have hiℓ : i ≤ ℓ := by omega
  have hmi : m - i = k := by omega
  have hcov := ball_subset_biUnion_nearbyDyadicCubes k x hk_hi.le
  have hcube_le : ∀ p : Fin d → ℤ,
      dyadicApproxMeasure E t m ℓ n (dyadicCubeSet k p) ≤ ENNReal.ofReal (r ^ t / M) := by
    intro p
    rw [dyadicApproxMeasure_dyadicCubeSet hE t m ℓ (hkm.trans hmn) p hM_pos,
      ← hmi, sum_dyadicLevelMass_coarse hE t m ℓ (hiℓ.trans hℓm) hmn p]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hM_pos.le)
    calc ∑ q₀ ∈ activeDescendantsAtBase E m i p, dyadicCappedWeight E t m ℓ q₀
        ≤ (2 : ℝ) ^ (-((m - i : ℕ) : ℝ) * t) := sum_dyadicCappedWeight_le E t hiℓ hℓm p
      _ = ((2 : ℝ) ^ (-(k : ℤ))) ^ t := by
          rw [hmi, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]; push_cast; rfl
      _ ≤ r ^ t := Real.rpow_le_rpow (by positivity) hk_lo ht.le
  calc dyadicApproxMeasure E t m ℓ n (Metric.ball x r)
      ≤ dyadicApproxMeasure E t m ℓ n
          (⋃ p ∈ nearbyDyadicCubes k x, dyadicCubeSet k p) := measure_mono hcov
    _ ≤ ∑ p ∈ nearbyDyadicCubes k x,
          dyadicApproxMeasure E t m ℓ n (dyadicCubeSet k p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ nearbyDyadicCubes k x, ENNReal.ofReal (r ^ t / M) :=
        Finset.sum_le_sum fun p _ ↦ hcube_le p
    _ = ENNReal.ofReal ((5 : ℝ) ^ d * (r ^ t / M)) := by
        simp [Finset.sum_const, card_nearbyDyadicCubes, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ d)]
    _ ≤ ENNReal.ofReal (((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * t) / ε) * r ^ t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hM_inv : 1 / M ≤ ((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) / ε := by
          rw [one_div, ← inv_div]; exact inv_anti₀ (by positivity) hM.le
        have h2t : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (2 * t) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have h1 : r ^ t / M ≤ (((d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * t)) / ε) * r ^ t := by
          calc r ^ t / M = (1 / M) * r ^ t := by ring
            _ ≤ (((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) / ε) * r ^ t :=
                mul_le_mul_of_nonneg_right hM_inv (by positivity)
            _ ≤ (((d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * t)) / ε) * r ^ t := by gcongr
        calc (5 : ℝ) ^ d * (r ^ t / M)
            ≤ (5 : ℝ) ^ d * ((((d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * t)) / ε) * r ^ t) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * t) / ε) * r ^ t := by ring

private lemma dyadicApproxMeasure_ball_le_fine {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E)
    {θ δ s t ε : ℝ} (hs : 0 < s) (hst : s ≤ t) (hε : 0 < ε)
    {m ℓ n' n : ℕ} (hmn' : m ≤ n') (hn'n : n' ≤ n)
    (hs_branch : ∀ k ≥ m, (2 : ℝ) ^ s ≤ (dyadicMinBranching E k : ℝ))
    (hM : ε / ((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) <
      ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀)
    (hm_lo : (2 : ℝ) ^ (-(m : ℤ)) ≤ δ ^ (1 / θ))
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr_lo : (2 : ℝ) ^ (-(n' : ℤ)) ≤ r) (hr_hi : r < 2 * (2 : ℝ) ^ (-(n' : ℤ))) :
    dyadicApproxMeasure E t m ℓ n (Metric.ball x r) ≤
      ENNReal.ofReal
        (((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (4 : ℝ) ^ t / ε) *
          (δ ^ (1 / θ)) ^ (t - s) * r ^ s) := by
  set M := ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀
  have hM_pos : 0 < M := lt_trans (by positivity) hM
  have ht_pos : 0 < t := lt_of_lt_of_le hs hst
  have hδ_pos : 0 < δ ^ (1 / θ) := lt_of_lt_of_le (by positivity) hm_lo
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lo
  have hcov := ball_subset_biUnion_nearbyDyadicCubes n' x hr_hi.le
  have hcube_le : ∀ p : Fin d → ℤ,
      dyadicApproxMeasure E t m ℓ n (dyadicCubeSet n' p) ≤
        ENNReal.ofReal ((δ ^ (1 / θ)) ^ (t - s) * r ^ s / M) := by
    intro p
    rw [dyadicApproxMeasure_dyadicCubeSet hE t m ℓ hn'n p hM_pos,
      sum_dyadicLevelMass_filter_dyadicAncestor hE t m ℓ hmn' hn'n p]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hM_pos.le)
    calc dyadicLevelMass E t m ℓ n' p
        ≤ dyadicLevelMass E t m 0 n' p := dyadicLevelMass_anti E t m (Nat.zero_le ℓ) n' p
      _ ≤ (2 : ℝ) ^ (-(m : ℝ) * t) / (2 : ℝ) ^ (s * ((n' - m : ℕ) : ℝ)) := by
          rw [dyadicLevelMass_def]
          split_ifs with hp
          · have hanc : dyadicAncestor (n' - m) p ∈ activeDyadicCubes E m := by
              simpa [Nat.sub_sub_self hmn'] using
                dyadicAncestor_mem_activeDyadicCubes hE (Nat.sub_le n' m) hp
            rw [dyadicCappedWeight_zero, dyadicInitWeight_def,
              ite_eq_left_iff.mpr (fun h ↦ (h hanc).elim)]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (rpow_le_dyadicBranchingProd hE hs_branch hmn' hp)
          · positivity
      _ = ((2 : ℝ) ^ (-(m : ℤ))) ^ (t - s) * ((2 : ℝ) ^ (-(n' : ℤ))) ^ s := by
          rw [← Real.rpow_sub two_pos, ← Real.rpow_intCast, ← Real.rpow_intCast,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
          congr 1; rw [Nat.cast_sub hmn']; push_cast; ring
      _ ≤ (δ ^ (1 / θ)) ^ (t - s) * r ^ s :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) hm_lo (sub_nonneg.mpr hst))
            (Real.rpow_le_rpow (by positivity) hr_lo hs.le) (by positivity) (by positivity)
  calc dyadicApproxMeasure E t m ℓ n (Metric.ball x r)
      ≤ dyadicApproxMeasure E t m ℓ n
          (⋃ p ∈ nearbyDyadicCubes n' x, dyadicCubeSet n' p) := measure_mono hcov
    _ ≤ ∑ p ∈ nearbyDyadicCubes n' x,
          dyadicApproxMeasure E t m ℓ n (dyadicCubeSet n' p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ nearbyDyadicCubes n' x,
          ENNReal.ofReal ((δ ^ (1 / θ)) ^ (t - s) * r ^ s / M) :=
        Finset.sum_le_sum fun p _ ↦ hcube_le p
    _ = ENNReal.ofReal ((5 : ℝ) ^ d * ((δ ^ (1 / θ)) ^ (t - s) * r ^ s / M)) := by
        simp [Finset.sum_const, card_nearbyDyadicCubes, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ d)]
    _ ≤ ENNReal.ofReal
          (((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (4 : ℝ) ^ t / ε) *
            (δ ^ (1 / θ)) ^ (t - s) * r ^ s) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hM_inv : 1 / M ≤ ((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) / ε := by
          rw [one_div, ← inv_div]; exact inv_anti₀ (by positivity) hM.le
        have h4t : (2 : ℝ) ^ t ≤ (4 : ℝ) ^ t :=
          Real.rpow_le_rpow zero_le_two (by norm_num) ht_pos.le
        have h1 :
            (δ ^ (1 / θ)) ^ (t - s) * r ^ s / M ≤
              (((d + 1 : ℝ) ^ d * (4 : ℝ) ^ t) / ε) * ((δ ^ (1 / θ)) ^ (t - s) * r ^ s) := by
          calc (δ ^ (1 / θ)) ^ (t - s) * r ^ s / M
              = (1 / M) * ((δ ^ (1 / θ)) ^ (t - s) * r ^ s) := by ring
            _ ≤ (((d + 1 : ℝ) ^ d * (2 : ℝ) ^ t) / ε) * ((δ ^ (1 / θ)) ^ (t - s) * r ^ s) :=
                mul_le_mul_of_nonneg_right hM_inv (by positivity)
            _ ≤ (((d + 1 : ℝ) ^ d * (4 : ℝ) ^ t) / ε) * ((δ ^ (1 / θ)) ^ (t - s) * r ^ s) := by
                gcongr
        calc (5 : ℝ) ^ d * ((δ ^ (1 / θ)) ^ (t - s) * r ^ s / M)
            ≤ (5 : ℝ) ^ d *
                ((((d + 1 : ℝ) ^ d * (4 : ℝ) ^ t) / ε) * ((δ ^ (1 / θ)) ^ (t - s) * r ^ s)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (4 : ℝ) ^ t / ε) *
                (δ ^ (1 / θ)) ^ (t - s) * r ^ s := by ring

private lemma support_subset_of_isClosed_of_compl_null {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsClosed E)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hnull : μ Eᶜ = 0) : μ.support ⊆ E :=
  Measure.support_subset_of_isClosed hE (mem_ae_iff.mpr hnull)

/-- **Single-scale intermediate Frostman measure existence at scale `δ`** (Proposition 1.1,
lines 96–106): if `0 < d`, `E ⊆ ℝ^d` is compact, `0 < θ ≤ 1`, `0 < s`,
`0 < ε`, `δ ∈ (0, 1]`, and every admissible `(δ, θ)`-intermediate cover `U` of `E` satisfies
`ε < coverDiamSum s U`, then there exists a Radon Borel probability measure `μ` supported on `E`
satisfying `IsIntermediateFrostmanMeasure E θ δ s`
`((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * s) / ε) μ`. -/
theorem exists_intermediateFrostmanMeasure_of_cover_lower_bound {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {θ δ s ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 < s) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcov : ∀ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
      IsIntermediateCover E θ δ U →
        Summable (fun i : I ↦ Metric.diam (U i) ^ s) → ε < coverDiamSum s U) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsIntermediateFrostmanMeasure E θ δ s
        ((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (2 : ℝ) ^ (2 * s) / ε) μ := by
  have hpow_pos : 0 < δ ^ (1 / θ) := Real.rpow_pos_of_pos hδ0 (1 / θ)
  have hpow_le_δ : δ ^ (1 / θ) ≤ δ :=
    (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 ((one_le_div hθ0).mpr hθ1)).trans_eq
      (Real.rpow_one δ)
  obtain ⟨m, _, hm_lo, hm_hi⟩ := exists_ge_dyadic_scale (m₀ := 0) hpow_pos
    (by simpa using hpow_le_δ.trans_lt (by linarith : δ < 2))
  obtain ⟨k, _, hk_lo, hk_hi⟩ := exists_ge_dyadic_scale (m₀ := 0) hδ0
    (by simpa using (by linarith : δ < 2))
  have hkm : k ≤ m := le_of_zpow_neg_le_two_mul (hm_lo.trans hpow_le_δ) hk_hi
  let ℓ := m - k
  have hℓm : ℓ ≤ m := Nat.sub_le m k
  have hmℓ : m - ℓ = k := Nat.sub_sub_self hkm
  have hM := div_lt_sum_dyadicCappedWeight_of_cover_lower_bound hd hE.isBounded hθ0 hs.le hℓm
    hpow_le_δ hm_hi.le (hmℓ ▸ hk_lo) hcov
  have hM_pos : 0 < ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E s m ℓ q₀ :=
    lt_trans (by positivity) hM
  let μ := dyadicApproxMeasure E s m ℓ m
  have hprob : IsProbabilityMeasure μ :=
    ⟨dyadicApproxMeasure_univ hE.isBounded s m ℓ le_rfl hM_pos⟩
  have hradon : MeasureTheory.IsRadonBorelMeasure μ :=
    MeasureTheory.isRadonBorelMeasure_iff.mpr ⟨inferInstance, inferInstance, inferInstance⟩
  have hnull : μ Eᶜ = 0 := dyadicApproxMeasure_compl_eq_zero hE.measurableSet s m ℓ m
  refine ⟨μ, isIntermediateFrostmanMeasure_iff.mpr ⟨hprob, hradon, hnull,
    support_subset_of_isClosed_of_compl_null hE.isClosed hnull, fun x _ r hr1 hr2 ↦ ?_⟩⟩
  exact dyadicApproxMeasure_ball_le_coarse hE.isBounded hs hε hℓm le_rfl hM x
    (hm_lo.trans hr1) (hr2.trans_lt (hmℓ ▸ hk_hi))

/-- **Two-scale `(δ, s, t)`-Frostman measure existence at scale `δ`** (Theorem 3.2, lines
208–393): if `0 < d`, `E ⊆ ℝ^d` is compact, `0 < θ ≤ 1`,
`0 < s ≤ t`, `0 < ε`, `∀ n ≥ N, 2^s ≤ \mathcal{N}_n(E)`, `δ ∈ (0, 1]` with `δ^{1/θ} ≤ 2^{-N}`,
and every admissible `(δ, θ)`-intermediate cover `U` of `E` satisfies `ε < coverDiamSum t U`, then
there exists a Radon Borel probability measure `μ` supported on `E` satisfying
`IsTwoScaleFrostmanMeasure E θ δ s t ((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (4 : ℝ) ^ t / ε) μ`. -/
theorem exists_twoScaleFrostmanMeasure_of_cover_lower_bound {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {θ δ s t ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 < s) (hst : s ≤ t) (hε : 0 < ε)
    {N : ℕ} (hN : ∀ n ≥ N, (2 : ℝ) ^ s ≤ (dyadicMinBranching E n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδN : δ ^ (1 / θ) ≤ (2 : ℝ) ^ (-(N : ℤ)))
    (hcov : ∀ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
      IsIntermediateCover E θ δ U →
        Summable (fun i : I ↦ Metric.diam (U i) ^ t) → ε < coverDiamSum t U) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsTwoScaleFrostmanMeasure E θ δ s t
        ((5 : ℝ) ^ d * (d + 1 : ℝ) ^ d * (4 : ℝ) ^ t / ε) μ := by
  have ht_pos : 0 < t := lt_of_lt_of_le hs hst
  have hpow_pos : 0 < δ ^ (1 / θ) := Real.rpow_pos_of_pos hδ0 (1 / θ)
  have hpow_le_δ : δ ^ (1 / θ) ≤ δ :=
    (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 ((one_le_div hθ0).mpr hθ1)).trans_eq
      (Real.rpow_one δ)
  obtain ⟨m, hNm, hm_lo, hm_hi⟩ := exists_ge_dyadic_scale (m₀ := N) hpow_pos
    (hδN.trans_lt (lt_two_mul_self (by positivity)))
  obtain ⟨k, _, hk_lo, hk_hi⟩ := exists_ge_dyadic_scale (m₀ := 0) hδ0
    (by simpa using (by linarith : δ < 2))
  have hkm : k ≤ m := le_of_zpow_neg_le_two_mul (hm_lo.trans hpow_le_δ) hk_hi
  let ℓ := m - k
  have hℓm : ℓ ≤ m := Nat.sub_le m k
  have hmℓ : m - ℓ = k := Nat.sub_sub_self hkm
  have hM := div_lt_sum_dyadicCappedWeight_of_cover_lower_bound hd hE.isBounded hθ0 ht_pos.le hℓm
    hpow_le_δ hm_hi.le (hmℓ ▸ hk_lo) hcov
  have hM_pos : 0 < ∑ q₀ ∈ activeDyadicCubes E m, dyadicCappedWeight E t m ℓ q₀ :=
    lt_trans (by positivity) hM
  have hs_branch : ∀ n ≥ m, (2 : ℝ) ^ s ≤ (dyadicMinBranching E n : ℝ) :=
    fun n hn ↦ hN n (hNm.trans hn)
  let μSeq : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ dyadicApproxMeasure E t m ℓ (m + j)
  have hprobSeq : ∀ j : ℕ, μSeq j univ = 1 := fun j ↦
    dyadicApproxMeasure_univ hE.isBounded t m ℓ (Nat.le_add_right m j) hM_pos
  have hfinSeq : ∀ j : ℕ, IsFiniteMeasure (μSeq j) := fun j ↦
    ⟨(hprobSeq j).trans_lt ENNReal.one_lt_top⟩
  let ν : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) := fun j ↦ ⟨μSeq j, hfinSeq j⟩
  let S : Set (FiniteMeasure (EuclideanSpace ℝ (Fin d))) := {μ | μ.mass ≤ 1 ∧ μ Eᶜ = 0}
  have hS_compact : IsCompact S := isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 hE
  have hν_mem : ∀ j : ℕ, ν j ∈ S := fun j ↦ by
    refine ⟨by change (μSeq j univ).toNNReal ≤ 1; simp [hprobSeq j], ?_⟩
    change (μSeq j Eᶜ).toNNReal = 0
    simp [μSeq, dyadicApproxMeasure_compl_eq_zero hE.measurableSet t m ℓ (m + j)]
  obtain ⟨μ_fin, hμ_mem, hcluster⟩ := hS_compact.exists_mapClusterPt_of_frequently
    (l := atTop) (Filter.Frequently.of_forall hν_mem)
  let L : Filter ℕ := atTop ⊓ comap ν (𝓝 μ_fin)
  have hL_neBot : L.NeBot := by
    have hmap' : (map ν atTop ⊓ 𝓝 μ_fin).NeBot := by rwa [inf_comm]
    rw [Filter.neBot_iff]; intro hbot
    have h2 : map ν L = map ν atTop ⊓ 𝓝 μ_fin := by dsimp only [L]; rw [Filter.push_pull]
    exact hmap'.ne (h2 ▸ by rw [hbot, Filter.map_bot])
  have hL_tendsto : Tendsto ν L (𝓝 μ_fin) := tendsto_comap.mono_left inf_le_right
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := μ_fin
  have hμ_compl : μ Eᶜ = 0 := (FiniteMeasure.null_iff_toMeasure_null μ_fin Eᶜ).mp hμ_mem.2
  have huniv_lim : Tendsto (fun j ↦ μSeq j univ) L (𝓝 (μ univ)) := by
    have h1 : Tendsto (fun j ↦ ((ν j).mass : ℝ≥0∞)) L (𝓝 (μ_fin.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hL_tendsto.mass
    have hfun : (fun j ↦ ((ν j).mass : ℝ≥0∞)) = fun j ↦ μSeq j univ := by
      ext j; exact FiniteMeasure.ennreal_mass (μ := ν j)
    rw [hfun, FiniteMeasure.ennreal_mass] at h1; exact h1
  have hprob : IsProbabilityMeasure μ :=
    ⟨tendsto_nhds_unique huniv_lim (by simpa only [hprobSeq] using tendsto_const_nhds)⟩
  have hradon : MeasureTheory.IsRadonBorelMeasure μ :=
    MeasureTheory.isRadonBorelMeasure_iff.mpr ⟨inferInstance, inferInstance, inferInstance⟩
  have hball_transfer :
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (B : ℝ≥0∞),
        (∀ᶠ j in L, μSeq j (Metric.ball x r) ≤ B) → μ (Metric.ball x r) ≤ B := by
    intro x r B hev
    have hlimsup : L.limsup (fun j ↦ μSeq j (Metric.ball x r)ᶜ) ≤ μ (Metric.ball x r)ᶜ :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hL_tendsto
        (isClosed_compl_iff.mpr Metric.isOpen_ball)
    have hev_le : ∀ᶠ j in L, μSeq j univ ≤ B + μSeq j (Metric.ball x r)ᶜ := by
      filter_upwards [hev] with j hj
      rw [← measure_add_measure_compl (μ := μSeq j) Metric.isOpen_ball.measurableSet]
      exact add_le_add_left hj _
    have hμ_univ_le : μ univ ≤ B + μ (Metric.ball x r)ᶜ := by
      calc μ univ = L.limsup (fun j ↦ μSeq j univ) := huniv_lim.limsup_eq.symm
        _ ≤ L.limsup (fun j ↦ B + μSeq j (Metric.ball x r)ᶜ) := limsup_le_limsup hev_le
        _ = B + L.limsup (fun j ↦ μSeq j (Metric.ball x r)ᶜ) := by
            have hcont : Continuous (fun u : ℝ≥0∞ ↦ B + u) := continuous_const.add continuous_id
            have hmono : Monotone (fun u : ℝ≥0∞ ↦ B + u) := fun _ _ h ↦ add_le_add_right h B
            exact (hmono.map_limsup_of_continuousAt (F := L) _ hcont.continuousAt).symm
        _ ≤ B + μ (Metric.ball x r)ᶜ := add_le_add_right hlimsup B
    rw [← measure_add_measure_compl (μ := μ) Metric.isOpen_ball.measurableSet] at hμ_univ_le
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hμ_univ_le
  refine ⟨μ, isTwoScaleFrostmanMeasure_iff.mpr ⟨hprob, hradon, hμ_compl,
    support_subset_of_isClosed_of_compl_null hE.isClosed hμ_compl, ?_, ?_⟩⟩
  · intro x _ r ⟨hr0, hr_lt⟩
    obtain ⟨n', hmn', hn'_lo, hn'_hi⟩ := exists_ge_dyadic_scale hr0 (hr_lt.trans hm_hi)
    refine hball_transfer x r _ ?_
    filter_upwards [(eventually_ge_atTop (n' - m)).filter_mono inf_le_left] with j hj
    exact dyadicApproxMeasure_ball_le_fine hE.isBounded hs hst hε hmn' (by omega)
      hs_branch hM hm_lo x hn'_lo hn'_hi
  · intro x _ r ⟨hr1, hr2⟩
    refine hball_transfer x r _ (Filter.Eventually.of_forall fun j ↦ ?_)
    rw [← show (2 : ℝ) ^ (2 * t) = (4 : ℝ) ^ t by rw [Real.rpow_mul zero_le_two]; norm_num]
    exact dyadicApproxMeasure_ball_le_coarse hE.isBounded ht_pos hε hℓm
      (Nat.le_add_right m j) hM x (hm_lo.trans hr1) (hr2.trans_lt (hmℓ ▸ hk_hi))

end Papers.arxiv_2511_04302

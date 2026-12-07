module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19923.ArbitraryDim
public import Papers.arxiv_2502_19923.PolytopeAndMortality
public import Papers.arxiv_2502_19923.TwoDimDichotomy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decidability of Maximum and Minimum Bellman Operator Reachability in Dimension Two

Formalization of `Theorem \ref{2d-efs}` (`2d-case.tex:170-172`) and `Theorem \ref{2d-bor-min}`
(`2d-case.tex:356-358`) of Varonka and Watanabe (`arXiv:2502.19923v3`), establishing full
decidability of the Bellman Operator Reachability (BOR) problem and its universal (mortality)
variant in dimension $d = 2$ (`Fintype.card M.NonSink = 2`) for arbitrary rational vectors
`sRat, tRat ∈ [0, 1]^{S_d}` and both Bellman objectives (`BellmanKind.max` and `BellmanKind.min`):
1. Construction of the two-dimensional substochastic product family `tightProductFamily2` from the
   tight actions at the rational fixed point `tRat = computeUniqueFixedPoint M kind`.
2. Exact local conjugacy on the tight-action neighborhood $U_\delta(t)$ between the shifted Bellman
   iterates $\Phi^n(\bm{x}) - t$ and the two-dimensional PFR operators `pfrMax2` and `pfrMin2`.
3. Combination of the two-step comparability-or-non-vanishing dichotomy (`Lemma \ref{2d-comp-soon}`,
   `Lemma \ref{2d-comp-soon-min}`), the decision procedure for comparable targets
   (`Theorem \ref{compar-decid}`), and the decision procedure for non-fixed-point targets
   (`Proposition \ref{t-not-fp}`) to obtain decidability of `max`-BOR (`Theorem \ref{2d-efs}`),
   `min`-BOR (`Theorem \ref{2d-bor-min}`), and two-dimensional BOR mortality.

## Main declarations

- `Papers.arxiv_2502_19923.tightProductFamily2`: two-dimensional substochastic product family
  induced by the tight actions at `computeUniqueFixedPoint M kind`.
- `Papers.arxiv_2502_19923.shift_iterate_bellmanOpRat_eq_pfrMax2`,
  `Papers.arxiv_2502_19923.shift_iterate_bellmanOpRat_eq_pfrMin2`: exact conjugacy between
  shifted Bellman trajectories inside $U_\delta(t)$ and `pfrMax2` / `pfrMin2` iterates.
- `Papers.arxiv_2502_19923.iterate_bellmanOpRat_dim2_dichotomy`: two-step comparability or
  non-vanishing dichotomy for two-dimensional Bellman trajectories inside $U_\delta(t)$.
- `Papers.arxiv_2502_19923.decidableMaxBOR_dim2`: decidability of `max`-BOR in dimension $d = 2$
  (`Theorem \ref{2d-efs}`).
- `Papers.arxiv_2502_19923.decidableMinBOR_dim2`: decidability of `min`-BOR in dimension $d = 2$
  (`Theorem \ref{2d-bor-min}`).
- `Papers.arxiv_2502_19923.decidableBOR_dim2`,
  `Papers.arxiv_2502_19923.decidableBORMortality_dim2`: unified two-dimensional decidability for
  point-to-point BOR and universal BOR mortality.

## Source correspondence

Corresponds to `2d-case.tex`:
- `2d-case.tex:167-172` (`Theorem \ref{2d-efs}`): `tightProductFamily2`,
  `shift_iterate_bellmanOpRat_eq_pfrMax2`, `decidableMaxBOR_dim2`.
- `2d-case.tex:353-358` (`Theorem \ref{2d-bor-min}`):
  `shift_iterate_bellmanOpRat_eq_pfrMin2`, `decidableMinBOR_dim2`, `decidableBOR_dim2`,
  `decidableBORMortality_dim2`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2502_19923

section TwoDimDecidability

variable {S : Type*} {Act : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]

/-! ### Private Tight-Action Row and Shifted-Trajectory Helpers -/

private def actionRow2 (M : ReachMDP S Act) (e : M.NonSink ≃ Fin 2)
    (s : M.NonSink) (a : Act s.1) : RowVec2 :=
  (M.prob s.1 a (e.symm 0).1, M.prob s.1 a (e.symm 1).1)

private lemma actionRow2_isSubstochasticRow2 (M : ReachMDP S Act) (e : M.NonSink ≃ Fin 2)
    (s : M.NonSink) (a : Act s.1) :
    IsSubstochasticRow2 (actionRow2 M e s a) := by
  rw [isSubstochasticRow2_iff]
  dsimp only [actionRow2]
  refine ⟨M.prob_nonneg s.1 a (e.symm 0).1, M.prob_nonneg s.1 a (e.symm 1).1, ?_⟩
  have hsum :
      M.prob s.1 a (e.symm 0).1 + M.prob s.1 a (e.symm 1).1 =
        ∑ s' : M.NonSink, M.prob s.1 a s'.1 := by
    rw [← Fin.sum_univ_two (fun i : Fin 2 ↦ M.prob s.1 a (e.symm i).1)]
    exact Equiv.sum_comp e.symm (fun s' : M.NonSink ↦ M.prob s.1 a s'.1)
  rw [hsum]
  exact M.sum_nonSink_prob_le_one s.1 a

private def tightActFinset (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (s : M.NonSink) : Finset (Act s.1) :=
  Finset.univ.filter fun a : Act s.1 ↦ IsTightActionRat M tRat s a

private def tightRowFinset2 (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (e : M.NonSink ≃ Fin 2) (s : M.NonSink) : Finset RowVec2 :=
  (tightActFinset M tRat s).image (actionRow2 M e s)

private lemma tightActFinset_nonempty (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (s : M.NonSink) :
    (tightActFinset M (computeUniqueFixedPoint M kind) s).Nonempty := by
  obtain ⟨a, ha⟩ := exists_actionVal_eq_bellmanOp M kind (uniqueFixedPoint M kind) s
  rw [bellmanOp_uniqueFixedPoint M hnec kind] at ha
  have htight_real : IsTightAction M (uniqueFixedPoint M kind) s a :=
    (isTightAction_iff M (uniqueFixedPoint M kind) s a).mpr ha
  rw [← computeUniqueFixedPoint_spec M hnec kind, isTightAction_toRealVec_iff] at htight_real
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, htight_real⟩⟩

private lemma tightRowFinset2_nonempty (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (e : M.NonSink ≃ Fin 2) (s : M.NonSink) :
    (tightRowFinset2 M (computeUniqueFixedPoint M kind) e s).Nonempty :=
  (tightActFinset_nonempty M hnec kind s).image (actionRow2 M e s)

private lemma actionVal_sub_eq_evalRow2_of_isTightAction (M : ReachMDP S Act)
    (e : M.NonSink ≃ Fin 2) {t : M.NonSink → ℝ} (x : M.NonSink → ℝ)
    (s : M.NonSink) (a : Act s.1) (htight : IsTightAction M t s a) :
    actionVal M s a x - t s =
      evalRow2 (actionRow2 M e s a) (fun i : Fin 2 ↦ x (e.symm i) - t (e.symm i)) := by
  have htight_eq : actionVal M s a t = t s := (isTightAction_iff M t s a).mp htight
  have hsum :
      ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - t s') =
        ∑ i : Fin 2, (M.prob s.1 a (e.symm i).1 : ℝ) * (x (e.symm i) - t (e.symm i)) :=
    (Equiv.sum_comp e.symm
      (fun s' : M.NonSink ↦ (M.prob s.1 a s'.1 : ℝ) * (x s' - t s'))).symm
  calc
    actionVal M s a x - t s
      = actionVal M s a x - actionVal M s a t := by rw [htight_eq]
    _ = ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - t s') := by
        simp only [actionVal_def, mul_sub, Finset.sum_sub_distrib]
        ring
    _ = ∑ i : Fin 2,
          (M.prob s.1 a (e.symm i).1 : ℝ) * (x (e.symm i) - t (e.symm i)) := hsum
    _ = evalRow2 (actionRow2 M e s a) (fun i : Fin 2 ↦ x (e.symm i) - t (e.symm i)) := by
        rw [Fin.sum_univ_two, evalRow2_apply]
        rfl

private lemma vecComparable_zero_shift_iff {M : ReachMDP S Act} (e : M.NonSink ≃ Fin 2)
    (xRat tRat : M.NonSink → ℚ) :
    VecComparable (0 : Fin 2 → ℝ)
      (fun i : Fin 2 ↦ toRealVec xRat (e.symm i) - toRealVec tRat (e.symm i)) ↔
    VecComparable xRat tRat := by
  rw [vecComparable_iff, vecComparable_iff]
  have hle_left :
      ((0 : Fin 2 → ℝ) ≤
        fun i : Fin 2 ↦ toRealVec xRat (e.symm i) - toRealVec tRat (e.symm i)) ↔
      tRat ≤ xRat := by
    refine ⟨fun h s ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h (e s)
      simp only [Pi.zero_apply, Equiv.symm_apply_apply, sub_nonneg, toRealVec_apply,
        Rat.cast_le] at hi
      exact hi
    · simp only [Pi.zero_apply, sub_nonneg, toRealVec_apply, Rat.cast_le]
      exact h (e.symm i)
  have hle_right :
      ((fun i : Fin 2 ↦ toRealVec xRat (e.symm i) - toRealVec tRat (e.symm i)) ≤
        (0 : Fin 2 → ℝ)) ↔
      xRat ≤ tRat := by
    refine ⟨fun h s ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h (e s)
      simp only [Pi.zero_apply, Equiv.symm_apply_apply, sub_nonpos, toRealVec_apply,
        Rat.cast_le] at hi
      exact hi
    · simp only [Pi.zero_apply, sub_nonpos, toRealVec_apply, Rat.cast_le]
      exact h (e.symm i)
  rw [hle_left, hle_right, or_comm]

/-! ### Tight-Action Product Family and Local Shifted Conjugacy -/

/-- Two-dimensional substochastic product family `tightProductFamily2` induced by the tight actions
at `tRat := computeUniqueFixedPoint M kind` for the two non-sink states `e.symm 0` and
`e.symm 1`. -/
def tightProductFamily2 (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (e : M.NonSink ≃ Fin 2) : ProductFamily2 where
  rows1 := tightRowFinset2 M (computeUniqueFixedPoint M kind) e (e.symm 0)
  rows2 := tightRowFinset2 M (computeUniqueFixedPoint M kind) e (e.symm 1)
  rows1_nonempty := tightRowFinset2_nonempty M hnec kind e (e.symm 0)
  rows2_nonempty := tightRowFinset2_nonempty M hnec kind e (e.symm 1)
  rows1_substoch := by
    intro r hr
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    exact actionRow2_isSubstochasticRow2 M e (e.symm 0) a
  rows2_substoch := by
    intro r hr
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    exact actionRow2_isSubstochasticRow2 M e (e.symm 1) a

/-- Membership characterization for `tightProductFamily2.rows1`. -/
@[simp, grind =]
lemma mem_tightProductFamily2_rows1_iff (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (e : M.NonSink ≃ Fin 2) (r : RowVec2) :
    r ∈ (tightProductFamily2 M hnec kind e).rows1 ↔
      ∃ a : Act (e.symm 0).1,
        IsTightActionRat M (computeUniqueFixedPoint M kind) (e.symm 0) a ∧
        (M.prob (e.symm 0).1 a (e.symm 0).1, M.prob (e.symm 0).1 a (e.symm 1).1) = r := by
  simp [tightProductFamily2, tightRowFinset2, tightActFinset, actionRow2]

/-- Membership characterization for `tightProductFamily2.rows2`. -/
@[simp, grind =]
lemma mem_tightProductFamily2_rows2_iff (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (e : M.NonSink ≃ Fin 2) (r : RowVec2) :
    r ∈ (tightProductFamily2 M hnec kind e).rows2 ↔
      ∃ a : Act (e.symm 1).1,
        IsTightActionRat M (computeUniqueFixedPoint M kind) (e.symm 1) a ∧
        (M.prob (e.symm 1).1 a (e.symm 0).1, M.prob (e.symm 1).1 a (e.symm 1).1) = r := by
  simp [tightProductFamily2, tightRowFinset2, tightActFinset, actionRow2]

/-- One-step local conjugacy for `.max`: inside the tight-action neighborhood around
`uniqueFixedPoint M .max`, `bellmanOp M .max x - μΦ_max` equals `pfrMax2 F (x - μΦ_max)`. -/
theorem maxBellmanOp_sub_eq_pfrMax2_in_nbhd (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (e : M.NonSink ≃ Fin 2) {x : M.NonSink → ℝ}
    (hx : linfDist x (uniqueFixedPoint M .max) <
      (tightActionThresholdRat M (computeUniqueFixedPoint M .max) : ℝ)) :
    (fun i : Fin 2 ↦
      bellmanOp M .max x (e.symm i) - uniqueFixedPoint M .max (e.symm i)) =
    pfrMax2 (tightProductFamily2 M hnec .max e)
      (fun i : Fin 2 ↦ x (e.symm i) - uniqueFixedPoint M .max (e.symm i)) := by
  let tRat := computeUniqueFixedPoint M .max
  have ht : toRealVec tRat = uniqueFixedPoint M .max := computeUniqueFixedPoint_spec M hnec .max
  have hfp : bellmanOp M .max (toRealVec tRat) = toRealVec tRat := by
    rw [ht, bellmanOp_uniqueFixedPoint M hnec .max]
  have hx' : linfDist x (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ) := by
    rw [ht]
    exact hx
  let eps : Fin 2 → ℝ := fun i ↦ x (e.symm i) - uniqueFixedPoint M .max (e.symm i)
  have hcoord : ∀ s : M.NonSink,
      bellmanOp M .max x s - uniqueFixedPoint M .max s =
        (tightRowFinset2 M tRat e s).sup'
          (tightRowFinset2_nonempty M hnec .max e s) (fun r ↦ evalRow2 r eps) := by
    intro s
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha_tight, ha_val⟩ :=
        exists_tight_action_of_linfDist_lt M .max tRat hfp hx' s
      rw [ht] at ha_tight
      have ha_rat : IsTightActionRat M tRat s a := by
        rw [← isTightAction_toRealVec_iff, ht]
        exact ha_tight
      have hr_mem : actionRow2 M e s a ∈ tightRowFinset2 M tRat e s :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_rat⟩, rfl⟩
      rw [ha_val, actionVal_sub_eq_evalRow2_of_isTightAction M e x s a ha_tight]
      exact Finset.le_sup' (fun r ↦ evalRow2 r eps) hr_mem
    · refine Finset.sup'_le (tightRowFinset2_nonempty M hnec .max e s) _ fun r hr ↦ ?_
      obtain ⟨a, ha_mem, rfl⟩ := Finset.mem_image.mp hr
      have ha_rat : IsTightActionRat M tRat s a := (Finset.mem_filter.mp ha_mem).2
      have ha_tight : IsTightAction M (uniqueFixedPoint M .max) s a := by
        rw [← ht, isTightAction_toRealVec_iff]
        exact ha_rat
      rw [← actionVal_sub_eq_evalRow2_of_isTightAction M e x s a ha_tight,
        bellmanOp_max, maxBellmanOp_apply]
      exact sub_le_sub_right
        (Finset.le_sup' (fun b ↦ actionVal M s b x) (Finset.mem_univ a)) _
  ext i
  fin_cases i
  · simpa [eps, tightProductFamily2] using hcoord (e.symm 0)
  · simpa [eps, tightProductFamily2] using hcoord (e.symm 1)

/-- One-step local conjugacy for `.min`: inside the tight-action neighborhood around
`uniqueFixedPoint M .min`, `bellmanOp M .min x - μΦ_min` equals `pfrMin2 F (x - μΦ_min)`. -/
theorem minBellmanOp_sub_eq_pfrMin2_in_nbhd (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (e : M.NonSink ≃ Fin 2) {x : M.NonSink → ℝ}
    (hx : linfDist x (uniqueFixedPoint M .min) <
      (tightActionThresholdRat M (computeUniqueFixedPoint M .min) : ℝ)) :
    (fun i : Fin 2 ↦
      bellmanOp M .min x (e.symm i) - uniqueFixedPoint M .min (e.symm i)) =
    pfrMin2 (tightProductFamily2 M hnec .min e)
      (fun i : Fin 2 ↦ x (e.symm i) - uniqueFixedPoint M .min (e.symm i)) := by
  let tRat := computeUniqueFixedPoint M .min
  have ht : toRealVec tRat = uniqueFixedPoint M .min := computeUniqueFixedPoint_spec M hnec .min
  have hfp : bellmanOp M .min (toRealVec tRat) = toRealVec tRat := by
    rw [ht, bellmanOp_uniqueFixedPoint M hnec .min]
  have hx' : linfDist x (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ) := by
    rw [ht]
    exact hx
  let eps : Fin 2 → ℝ := fun i ↦ x (e.symm i) - uniqueFixedPoint M .min (e.symm i)
  have hcoord : ∀ s : M.NonSink,
      bellmanOp M .min x s - uniqueFixedPoint M .min s =
        (tightRowFinset2 M tRat e s).inf'
          (tightRowFinset2_nonempty M hnec .min e s) (fun r ↦ evalRow2 r eps) := by
    intro s
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' (tightRowFinset2_nonempty M hnec .min e s) _ fun r hr ↦ ?_
      obtain ⟨a, ha_mem, rfl⟩ := Finset.mem_image.mp hr
      have ha_rat : IsTightActionRat M tRat s a := (Finset.mem_filter.mp ha_mem).2
      have ha_tight : IsTightAction M (uniqueFixedPoint M .min) s a := by
        rw [← ht, isTightAction_toRealVec_iff]
        exact ha_rat
      rw [← actionVal_sub_eq_evalRow2_of_isTightAction M e x s a ha_tight,
        bellmanOp_min, minBellmanOp_apply]
      exact sub_le_sub_right
        (Finset.inf'_le (fun b ↦ actionVal M s b x) (Finset.mem_univ a)) _
    · obtain ⟨a, ha_tight, ha_val⟩ :=
        exists_tight_action_of_linfDist_lt M .min tRat hfp hx' s
      rw [ht] at ha_tight
      have ha_rat : IsTightActionRat M tRat s a := by
        rw [← isTightAction_toRealVec_iff, ht]
        exact ha_tight
      have hr_mem : actionRow2 M e s a ∈ tightRowFinset2 M tRat e s :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_rat⟩, rfl⟩
      rw [ha_val, actionVal_sub_eq_evalRow2_of_isTightAction M e x s a ha_tight]
      exact Finset.inf'_le (fun r ↦ evalRow2 r eps) hr_mem
  ext i
  fin_cases i
  · simpa [eps, tightProductFamily2] using hcoord (e.symm 0)
  · simpa [eps, tightProductFamily2] using hcoord (e.symm 1)

/-- Multi-step local conjugacy for `.max` over `ℝ`: for every `x` in the tight-action neighborhood
around `uniqueFixedPoint M .max`, the shifted trajectory equals the `pfrMax2` orbit. -/
theorem shift_iterate_maxBellmanOp_eq_pfrMax2 (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (e : M.NonSink ≃ Fin 2) {x : M.NonSink → ℝ}
    (hx : linfDist x (uniqueFixedPoint M .max) <
      (tightActionThresholdRat M (computeUniqueFixedPoint M .max) : ℝ)) (n : ℕ) :
    (fun i : Fin 2 ↦
      ((bellmanOp M .max)^[n]) x (e.symm i) - uniqueFixedPoint M .max (e.symm i)) =
    ((pfrMax2 (tightProductFamily2 M hnec .max e))^[n])
      (fun i : Fin 2 ↦ x (e.symm i) - uniqueFixedPoint M .max (e.symm i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hn_nbhd : linfDist (((bellmanOp M .max)^[n]) x) (uniqueFixedPoint M .max) <
        (tightActionThresholdRat M (computeUniqueFixedPoint M .max) : ℝ) :=
      (antitone_linfDist_iterate_bellmanOp_uniqueFixedPoint M hnec .max x (Nat.zero_le n)).trans_lt
        hx
    rw [maxBellmanOp_sub_eq_pfrMax2_in_nbhd M hnec e hn_nbhd, ih]

/-- Multi-step local conjugacy for `.min` over `ℝ`: for every `x` in the tight-action neighborhood
around `uniqueFixedPoint M .min`, the shifted trajectory equals the `pfrMin2` orbit. -/
theorem shift_iterate_minBellmanOp_eq_pfrMin2 (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (e : M.NonSink ≃ Fin 2) {x : M.NonSink → ℝ}
    (hx : linfDist x (uniqueFixedPoint M .min) <
      (tightActionThresholdRat M (computeUniqueFixedPoint M .min) : ℝ)) (n : ℕ) :
    (fun i : Fin 2 ↦
      ((bellmanOp M .min)^[n]) x (e.symm i) - uniqueFixedPoint M .min (e.symm i)) =
    ((pfrMin2 (tightProductFamily2 M hnec .min e))^[n])
      (fun i : Fin 2 ↦ x (e.symm i) - uniqueFixedPoint M .min (e.symm i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hn_nbhd : linfDist (((bellmanOp M .min)^[n]) x) (uniqueFixedPoint M .min) <
        (tightActionThresholdRat M (computeUniqueFixedPoint M .min) : ℝ) :=
      (antitone_linfDist_iterate_bellmanOp_uniqueFixedPoint M hnec .min x (Nat.zero_le n)).trans_lt
        hx
    rw [minBellmanOp_sub_eq_pfrMin2_in_nbhd M hnec e hn_nbhd, ih]

/-- Rational shifted trajectory identity for `.max` inside the tight-action neighborhood around
`tRat := computeUniqueFixedPoint M .max`. -/
theorem shift_iterate_bellmanOpRat_eq_pfrMax2 (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (e : M.NonSink ≃ Fin 2) {xRat : M.NonSink → ℚ}
    (hx : linfDist (toRealVec xRat) (uniqueFixedPoint M .max) <
      (tightActionThresholdRat M (computeUniqueFixedPoint M .max) : ℝ)) (n : ℕ) :
    let tRat := computeUniqueFixedPoint M .max
    (fun i : Fin 2 ↦
      toRealVec (((bellmanOpRat M .max)^[n]) xRat) (e.symm i) - toRealVec tRat (e.symm i)) =
    ((pfrMax2 (tightProductFamily2 M hnec .max e))^[n])
      (fun i : Fin 2 ↦ toRealVec xRat (e.symm i) - toRealVec tRat (e.symm i)) := by
  dsimp only
  have ht : toRealVec (computeUniqueFixedPoint M .max) = uniqueFixedPoint M .max :=
    computeUniqueFixedPoint_spec M hnec .max
  simpa only [iterate_bellmanOp_toRealVec, ht] using
    shift_iterate_maxBellmanOp_eq_pfrMax2 M hnec e hx n

/-- Rational shifted trajectory identity for `.min` inside the tight-action neighborhood around
`tRat := computeUniqueFixedPoint M .min`. -/
theorem shift_iterate_bellmanOpRat_eq_pfrMin2 (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (e : M.NonSink ≃ Fin 2) {xRat : M.NonSink → ℚ}
    (hx : linfDist (toRealVec xRat) (uniqueFixedPoint M .min) <
      (tightActionThresholdRat M (computeUniqueFixedPoint M .min) : ℝ)) (n : ℕ) :
    let tRat := computeUniqueFixedPoint M .min
    (fun i : Fin 2 ↦
      toRealVec (((bellmanOpRat M .min)^[n]) xRat) (e.symm i) - toRealVec tRat (e.symm i)) =
    ((pfrMin2 (tightProductFamily2 M hnec .min e))^[n])
      (fun i : Fin 2 ↦ toRealVec xRat (e.symm i) - toRealVec tRat (e.symm i)) := by
  dsimp only
  have ht : toRealVec (computeUniqueFixedPoint M .min) = uniqueFixedPoint M .min :=
    computeUniqueFixedPoint_spec M hnec .min
  simpa only [iterate_bellmanOp_toRealVec, ht] using
    shift_iterate_minBellmanOp_eq_pfrMin2 M hnec e hx n

/-! ### Two-Dimensional Dichotomy and Decidability (`Theorem \ref{2d-efs}`, `\ref{2d-bor-min}`) -/

/-- Two-dimensional trajectory dichotomy inside the tight-action neighborhood around
`tRat := computeUniqueFixedPoint M kind`: either `((bellmanOpRat M kind)^[n]) xRat ≠ tRat` for
all `n : ℕ`, or `((bellmanOpRat M kind)^[2]) xRat` is componentwise comparable with `tRat`. -/
theorem iterate_bellmanOpRat_dim2_dichotomy (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (hd2 : Fintype.card M.NonSink = 2) (kind : BellmanKind) {xRat : M.NonSink → ℚ}
    (hx : linfDist (toRealVec xRat) (uniqueFixedPoint M kind) <
      (tightActionThresholdRat M (computeUniqueFixedPoint M kind) : ℝ)) :
    let tRat := computeUniqueFixedPoint M kind
    (∀ n : ℕ, ((bellmanOpRat M kind)^[n]) xRat ≠ tRat) ∨
      VecComparable (((bellmanOpRat M kind)^[2]) xRat) tRat := by
  dsimp only
  let e : M.NonSink ≃ Fin 2 := Fintype.equivFinOfCardEq hd2
  let tRat := computeUniqueFixedPoint M kind
  let F := tightProductFamily2 M hnec kind e
  let eps₀ : Fin 2 → ℝ := fun i ↦ toRealVec xRat (e.symm i) - toRealVec tRat (e.symm i)
  have hshift_zero : ∀ n : ℕ,
      ((fun i : Fin 2 ↦
        toRealVec (((bellmanOpRat M kind)^[n]) xRat) (e.symm i) - toRealVec tRat (e.symm i)) = 0) ↔
      ((bellmanOpRat M kind)^[n]) xRat = tRat := by
    intro n
    refine ⟨fun h ↦ toRealVec_inj (funext fun s ↦ ?_), fun h ↦ funext fun i ↦ ?_⟩
    · have hi := congrFun h (e s)
      simp only [Pi.zero_apply, Equiv.symm_apply_apply, sub_eq_zero] at hi
      exact hi
    · simp [h]
  cases kind
  · rcases pfrMax2_eventually_comparable_or_never_zero F eps₀ with hnever | hcomp2
    · left
      intro n hn
      apply hnever n
      rw [← shift_iterate_bellmanOpRat_eq_pfrMax2 M hnec e hx n]
      exact (hshift_zero n).mpr hn
    · right
      rw [← shift_iterate_bellmanOpRat_eq_pfrMax2 M hnec e hx 2] at hcomp2
      exact (vecComparable_zero_shift_iff e (((bellmanOpRat M .max)^[2]) xRat) tRat).mp hcomp2
  · rcases pfrMin2_eventually_comparable_or_never_zero F eps₀ with hnever | hcomp2
    · left
      intro n hn
      apply hnever n
      rw [← shift_iterate_bellmanOpRat_eq_pfrMin2 M hnec e hx n]
      exact (hshift_zero n).mpr hn
    · right
      rw [← shift_iterate_bellmanOpRat_eq_pfrMin2 M hnec e hx 2] at hcomp2
      exact (vecComparable_zero_shift_iff e (((bellmanOpRat M .min)^[2]) xRat) tRat).mp hcomp2

/-- Exact reachability characterization in dimension $d = 2$ when `tRat` is a rational fixed point
of `bellmanOpRat M kind` and `sRat ∈ [0, 1]^{S_d}`: either `tRat` is reached before step
`N + 2`, or `sN2 := (Φ^[N + 2])(sRat)` is comparable with `tRat` and reaches `tRat`. -/
theorem isBORYes_dim2_iff_of_fixedPoint (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (hd2 : Fintype.card M.NonSink = 2) (kind : BellmanKind) {sRat tRat : M.NonSink → ℚ}
    (hs : ∀ i, sRat i ∈ Set.Icc (0 : ℚ) 1)
    (hfpRat : bellmanOpRat M kind tRat = tRat) :
    let δ : ℚ := tightActionThresholdRat M tRat
    let N : ℕ := convergenceStepBoundRat M δ
    let sN2 : M.NonSink → ℚ := ((bellmanOpRat M kind)^[2]) (((bellmanOpRat M kind)^[N]) sRat)
    IsBORYes M kind sRat tRat ↔
      (∃ n < N + 2, ((bellmanOpRat M kind)^[n]) sRat = tRat) ∨
        (VecComparable sN2 tRat ∧ IsBORYes M kind sN2 tRat) := by
  dsimp only
  let δ : ℚ := tightActionThresholdRat M tRat
  let N : ℕ := convergenceStepBoundRat M δ
  let sN : M.NonSink → ℚ := ((bellmanOpRat M kind)^[N]) sRat
  let sN2 : M.NonSink → ℚ := ((bellmanOpRat M kind)^[2]) sN
  have ht_fp : toRealVec tRat = uniqueFixedPoint M kind := by
    apply eq_uniqueFixedPoint_of_bellmanOp_eq M hnec kind
    rw [bellmanOp_toRealVec, hfpRat]
  have ht_eq_comp : tRat = computeUniqueFixedPoint M kind :=
    toRealVec_inj (ht_fp.trans (computeUniqueFixedPoint_spec M hnec kind).symm)
  have hs_cube : toRealVec sRat ∈ unitCube M.NonSink := by
    rw [mem_unitCube_iff]
    intro i
    refine ⟨?_, ?_⟩
    · simpa only [toRealVec_apply] using Rat.cast_nonneg.mpr (hs i).1
    · simpa only [toRealVec_apply, Rat.cast_one] using Rat.cast_mono (K := ℝ) (hs i).2
  have hsN_nbhd :
      linfDist (toRealVec sN) (uniqueFixedPoint M kind) <
        (tightActionThresholdRat M (computeUniqueFixedPoint M kind) : ℝ) := by
    rw [← ht_eq_comp]
    dsimp only [sN, N, δ]
    rw [← iterate_bellmanOp_toRealVec]
    exact linfDist_iterate_convergenceStepBoundRat_lt M hnec kind
      (tightActionThresholdRat_pos M tRat) hs_cube
  have hsN2_eq : sN2 = ((bellmanOpRat M kind)^[N + 2]) sRat := by
    dsimp only [sN2, sN]
    rw [← Function.iterate_add_apply, add_comm]
  rw [isBORYes_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    by_cases hlt : n < N + 2
    · refine Or.inl ⟨n, hlt, toRealVec_inj ?_⟩
      rw [← iterate_bellmanOp_toRealVec, hn]
    · right
      have hge : N + 2 ≤ n := not_lt.mp hlt
      let m : ℕ := n - (N + 2)
      have hsplit : m + (N + 2) = n := Nat.sub_add_cancel hge
      have hm_eq : ((bellmanOpRat M kind)^[m]) sN2 = tRat := by
        apply toRealVec_inj
        rw [hsN2_eq, ← iterate_bellmanOp_toRealVec M kind m,
          ← iterate_bellmanOp_toRealVec M kind (N + 2), ← Function.iterate_add_apply, hsplit, hn]
      have hlate : IsBORYes M kind sN2 tRat := by
        rw [isBORYes_iff]
        exact ⟨m, by rw [iterate_bellmanOp_toRealVec, hm_eq]⟩
      have hm2_eq : ((bellmanOpRat M kind)^[m + 2]) sN = computeUniqueFixedPoint M kind := by
        rw [← ht_eq_comp, Function.iterate_add_apply]
        exact hm_eq
      have hcomp_raw :=
        iterate_bellmanOpRat_dim2_dichotomy M hnec hd2 kind hsN_nbhd
      dsimp only at hcomp_raw
      have hcomp : VecComparable sN2 tRat := by
        rcases hcomp_raw with hnever | hc
        · exact absurd hm2_eq (hnever (m + 2))
        · rwa [← ht_eq_comp] at hc
      exact ⟨hcomp, hlate⟩
  · rintro (⟨n, _, hn⟩ | ⟨_, hlate⟩)
    · exact ⟨n, by rw [iterate_bellmanOp_toRealVec, hn]⟩
    · rw [isBORYes_iff] at hlate
      obtain ⟨m, hm⟩ := hlate
      refine ⟨m + (N + 2), ?_⟩
      rw [Function.iterate_add_apply, iterate_bellmanOp_toRealVec, ← hsN2_eq, hm]

/-- Computable decision procedure for the Bellman Operator Reachability (BOR) problem in
dimension $d = 2$ (`Fintype.card M.NonSink = 2`) for any rational initial vector
`sRat ∈ [0, 1]^{S_d}`, rational target `tRat : M.NonSink → ℚ`, and `kind ∈ {.max, .min}`. -/
def decidableBOR_dim2 (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (hd2 : Fintype.card M.NonSink = 2) (kind : BellmanKind) {sRat tRat : M.NonSink → ℚ}
    (hs : ∀ i, sRat i ∈ Set.Icc (0 : ℚ) 1) :
    Decidable (IsBORYes M kind sRat tRat) :=
  let : DecidableEq (M.NonSink → ℚ) :=
    fun x y ↦ decidable_of_iff (∀ s, x s = y s) funext_iff.symm
  if hfpRat : bellmanOpRat M kind tRat = tRat then
    let δ : ℚ := tightActionThresholdRat M tRat
    let N : ℕ := convergenceStepBoundRat M δ
    let sN2 : M.NonSink → ℚ := ((bellmanOpRat M kind)^[2]) (((bellmanOpRat M kind)^[N]) sRat)
    have ht_fp : toRealVec tRat = uniqueFixedPoint M kind := by
      apply eq_uniqueFixedPoint_of_bellmanOp_eq M hnec kind
      rw [bellmanOp_toRealVec, hfpRat]
    have hiff := isBORYes_dim2_iff_of_fixedPoint M hnec hd2 kind hs hfpRat
    if hearly : ∃ n < N + 2, ((bellmanOpRat M kind)^[n]) sRat = tRat then
      isTrue (hiff.mpr (Or.inl hearly))
    else if hcomp : VecComparable sN2 tRat then
      @dite _ (IsBORYes M kind sN2 tRat)
        (decidableIsBORYes_of_comparable M hnec kind ht_fp hcomp)
        (fun hlate ↦ isTrue (hiff.mpr (Or.inr ⟨hcomp, hlate⟩)))
        (fun hlate ↦ isFalse fun h ↦ by
          rcases hiff.mp h with h1 | ⟨_, h2⟩
          · exact hearly h1
          · exact hlate h2)
    else
      isFalse fun h ↦ by
        rcases hiff.mp h with h1 | ⟨hc, _⟩
        · exact hearly h1
        · exact hcomp hc
  else
    have hne : toRealVec tRat ≠ uniqueFixedPoint M kind := by
      intro ht_eq
      apply hfpRat
      apply toRealVec_inj
      rw [← bellmanOp_toRealVec, ht_eq, bellmanOp_uniqueFixedPoint M hnec kind]
    decidableIsBORYes_of_ne_fixedPoint M hnec kind hs hne

/-- `Theorem \ref{2d-efs}` (`2d-case.tex:170-172`): decidability of the $\max$-BOR problem in
dimension $d = 2$ (`Fintype.card M.NonSink = 2`) for rational initial vector `sRat ∈ [0, 1]^{S_d}`
and arbitrary rational target `tRat`. -/
def decidableMaxBOR_dim2 (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (hd2 : Fintype.card M.NonSink = 2) {sRat tRat : M.NonSink → ℚ}
    (hs : ∀ i, sRat i ∈ Set.Icc (0 : ℚ) 1) :
    Decidable (IsBORYes M .max sRat tRat) :=
  decidableBOR_dim2 M hnec hd2 .max hs

/-- `Theorem \ref{2d-bor-min}` (`2d-case.tex:356-358`): decidability of the $\min$-BOR problem in
dimension $d = 2$ (`Fintype.card M.NonSink = 2`) for rational initial vector `sRat ∈ [0, 1]^{S_d}`
and arbitrary rational target `tRat`. -/
def decidableMinBOR_dim2 (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (hd2 : Fintype.card M.NonSink = 2) {sRat tRat : M.NonSink → ℚ}
    (hs : ∀ i, sRat i ∈ Set.Icc (0 : ℚ) 1) :
    Decidable (IsBORYes M .min sRat tRat) :=
  decidableBOR_dim2 M hnec hd2 .min hs

/-- Decidability of the universal Bellman Operator Reachability (mortality) problem in dimension
$d = 2$ (`Fintype.card M.NonSink = 2`) for any rational target `tRat : M.NonSink → ℚ` and either
objective `kind ∈ {.max, .min}`, obtained by combining `decidableBOR_dim2` at `0` and `1` with
`instDecidableIsBORMortalityYes`. -/
def decidableBORMortality_dim2 (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (hd2 : Fintype.card M.NonSink = 2) (kind : BellmanKind) (tRat : M.NonSink → ℚ) :
    Decidable (IsBORMortalityYes M kind tRat) :=
  @instDecidableIsBORMortalityYes _ _ _ _ _ M kind tRat
    (decidableBOR_dim2 M hnec hd2 kind (fun _ ↦ ⟨le_rfl, zero_le_one⟩))
    (decidableBOR_dim2 M hnec hd2 kind (fun _ ↦ ⟨zero_le_one, le_rfl⟩))

end TwoDimDecidability

end Papers.arxiv_2502_19923

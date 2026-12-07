module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Sven Leyffer, and Miles
   Bakenhus, "Augmentation Algorithms for Integer Programs with Total Variation-like
   Regularization", arXiv:2508.05822 (2025-08-20), https://arxiv.org/abs/2508.05822v2.
   Copyright © 2025 Dominic Yang, Sven Leyffer, Miles Bakenhus. Retained manuscript notice:
   created by UChicago Argonne, LLC, Operator of Argonne National Laboratory, under U.S. DOE
   Contract No. DE-AC02-06CH11357, with retained U.S. Government worldwide license.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/ (legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical definitions, statements, and proofs adapted and
   formalized in Lean 4; no endorsement by the original authors, Argonne National Laboratory, the
   U.S. Department of Energy, or arXiv is implied.
-/

public import PaperLib.Optimization.IntegerProgramming.GraverEdges
public import Papers.arxiv_2508_05822.Defs

/-!
# Local $k$-Optimality, 2-Opt Polishing, Penalty Approximations, and Continuous Rounding

This module formalizes $k$-optimality, 2-opt polishing (`\PolishTwoOpt`), initialization strategies,
the penalty-formulation conditional $p$-approximation (Proposition 12), and continuous-relaxation
integer rounding from Sections 3.1 and 3.3 of Dominic Yang, Sven Leyffer, and Miles Bakenhus,
*"Augmentation Algorithms for Integer Programs with Total Variation-like Regularization"*
(`arXiv:2508.05822`):

1. **Integer $\ell_1$ distance, $k$-optimality, and 2-opt polishing**:
   the integer $\ell_1$ metric `l1IntDist`, $k$-optimality `IsKOptimal`, exact characterizations of
   the radius-1 and radius-2 integer $\ell_1$ balls (`l1IntDist_le_one_iff`,
   `l1IntDist_le_two_iff`), equivalence with 1-step and pair-move local optimality
   (`isTwoOptimal_of_isOneOptimal_and_pair_moves`), and the terminating 2-opt polishing procedure
   `polishTwoOpt` with feasibility, descent, and 2-optimality guarantees.
2. **Minimal budget point and penalty-based initialization (Proposition 12)**:
   existence of a coordinatewise minimal-budget box point (`exists_coord_min_intBox`), feasibility
   threshold (`nonempty_tvFeasibleSet_iff_le_Δ`), penalized objective `tvPenaltyObjective` and
   optimality predicate `IsPenaltyOptimal`, reduction to an unconstrained convex total variation
   problem (`isPenaltyOptimal_iff_isUnconstrainedOptimal`), and Proposition 12
   (`penalty_form_approx`, `penalty_form_approx_of_pos_budget`).
3. **Continuous-relaxation integer rounding**:
   the continuous feasible region `tvContinuousFeasibleSet` and existence of a feasible
   floor/ceiling rounding (`exists_feasible_rounding_of_continuous`,
   `exists_feasible_rounding_of_continuous_on_Icc`) together with its trust-region and linear
   material-budget specializations (`exists_feasible_rounding_of_continuous_l1TrustRegion`,
   `exists_feasible_rounding_of_continuous_linearBudget`).

## Main declarations

- `l1IntDist`, `l1IntDist_le_one_iff`, `l1IntDist_le_two_iff`
- `IsKOptimal`, `isTwoOptimal_of_isOneOptimal_and_pair_moves`, `polishTwoOpt`, `polishTwoOpt_mem`,
  `polishTwoOpt_le`, `polishTwoOpt_isTwoOptimal`
- `exists_coord_min_intBox`, `nonempty_tvFeasibleSet_iff_le_Δ`
- `tvPenaltyObjective`, `IsPenaltyOptimal`, `isPenaltyOptimal_iff_isUnconstrainedOptimal`,
  `penalty_form_approx`, `penalty_form_approx_of_pos_budget`
- `tvContinuousFeasibleSet`, `exists_feasible_rounding_of_continuous`,
  `exists_feasible_rounding_of_continuous_l1TrustRegion`,
  `exists_feasible_rounding_of_continuous_on_Icc`,
  `exists_feasible_rounding_of_continuous_linearBudget`

## Source correspondence

Compiled source in `CoAP_submission.tex`:
- Section 3.1 (lines 991–995): `l1IntDist`, `IsKOptimal`, `l1IntDist_le_one_iff`.
- Section 3.3 (lines 1152–1177, Algorithm 4 `\PolishTwoOpt`): `l1IntDist_le_two_iff`,
  `isTwoOptimal_of_isOneOptimal_and_pair_moves`, `polishTwoOpt`, `polishTwoOpt_spec`,
  `polishTwoOpt_mem`, `polishTwoOpt_le`, `polishTwoOpt_isTwoOptimal`.
- Section 3.3.1 (lines 1183–1185): `exists_coord_min_intBox`, `nonempty_tvFeasibleSet_iff_le_Δ`.
- Section 3.3.1 (`\label{eq:penalty-formulation}`, lines 1186–1215):
  `tvPenaltyObjective`, `IsPenaltyOptimal`, `isPenaltyOptimal_iff_isUnconstrainedOptimal`,
  `penalty_form_approx`, `penalty_form_approx_of_pos_budget`.
- Section 3.3.1 (lines 1218–1221): `tvContinuousFeasibleSet`,
  `exists_feasible_rounding_of_continuous`,
  `exists_feasible_rounding_of_continuous_l1TrustRegion`,
  `exists_feasible_rounding_of_continuous_on_Icc`,
  `exists_feasible_rounding_of_continuous_linearBudget`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05822

/-! ### Integer $\ell_1$ distance, $k$-optimality, and 2-opt polishing -/

section KOptimalityAndPolishing
variable {V : Type*} [Fintype V]

/-- Integer $\ell_1$ distance $\|x - y\|_1 = \sum_{v \in V} |x_v - y_v|$ on `V → ℤ`. -/
def l1IntDist (x y : V → ℤ) : ℕ := ∑ v : V, (x v - y v).natAbs

lemma l1IntDist_def (x y : V → ℤ) : l1IntDist x y = ∑ v : V, (x v - y v).natAbs := by rfl

@[grind =] theorem l1IntDist_apply (x y : V → ℤ) :
    l1IntDist x y = ∑ v : V, (x v - y v).natAbs := by rfl

/-- The $\ell_1$ distance from `x` to itself is `0`. -/
@[simp] theorem l1IntDist_self (x : V → ℤ) : l1IntDist x x = 0 := by simp [l1IntDist_def]

/-- Symmetry of `l1IntDist`. -/
theorem l1IntDist_comm (x y : V → ℤ) : l1IntDist x y = l1IntDist y x := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- `l1IntDist x y = 0` if and only if `x = y`. -/
@[simp] theorem l1IntDist_eq_zero_iff {x y : V → ℤ} : l1IntDist x y = 0 ↔ x = y := by
  simp only [l1IntDist_def, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    Int.natAbs_eq_zero, sub_eq_zero, funext_iff]

/-- Real cast of `l1IntDist x y` equals `∑ v : V, |(x v : ℝ) - (y v : ℝ)|`. -/
theorem cast_l1IntDist_eq_sum_abs (x y : V → ℤ) :
    (l1IntDist x y : ℝ) = ∑ v : V, |(x v : ℝ) - (y v : ℝ)| := by
  simp only [l1IntDist_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]

/-- Adding `charVec {v}` changes `x` by $\ell_1$ distance `1`. -/
@[simp] theorem l1IntDist_add_charVec_singleton (x : V → ℤ) (v : V) :
    l1IntDist x (x + charVec {v}) = 1 := by
  classical
  rw [l1IntDist_def, Finset.sum_eq_single v]
  · simp [Pi.add_apply]
  · intro u _ huv
    rw [Pi.add_apply, charVec_of_notMem (Set.mem_singleton_iff.not.mpr huv), add_zero, sub_self]
    rfl
  · intro hnot
    exact (hnot (Finset.mem_univ v)).elim

private lemma sum_natAbs_eq_one_iff {f : V → ℕ} :
    ∑ v : V, f v = 1 ↔ ∃ v₀ : V, f v₀ = 1 ∧ ∀ u : V, u ≠ v₀ → f u = 0 := by
  classical
  constructor
  · intro hsum
    have hex : ∃ v₀ : V, f v₀ ≠ 0 := by
      by_contra hnone; push Not at hnone
      simp [hnone] at hsum
    obtain ⟨v₀, hv₀⟩ := hex
    have hsplit : f v₀ + ∑ u ∈ Finset.univ.erase v₀, f u = 1 := by
      rwa [Finset.add_sum_erase Finset.univ f (Finset.mem_univ v₀)]
    have hv0_eq : f v₀ = 1 := by omega
    have hrest0 : ∑ u ∈ Finset.univ.erase v₀, f u = 0 := by omega
    refine ⟨v₀, hv0_eq, fun u hu ↦ ?_⟩
    exact Finset.sum_eq_zero_iff.mp hrest0 u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
  · rintro ⟨v₀, hv₀, hrest⟩
    rw [Finset.sum_eq_single v₀ (fun u _ hu ↦ hrest u hu) (fun h ↦ (h (Finset.mem_univ v₀)).elim),
      hv₀]

private lemma sum_natAbs_eq_two_iff {f : V → ℕ} :
    ∑ v : V, f v = 2 ↔
      (∃ v₀ : V, f v₀ = 2 ∧ ∀ u : V, u ≠ v₀ → f u = 0) ∨
        ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ f v₁ = 1 ∧ f v₂ = 1 ∧ ∀ u : V, u ≠ v₁ → u ≠ v₂ → f u = 0 := by
  classical
  constructor
  · intro hsum
    have hex1 : ∃ v₁ : V, f v₁ ≠ 0 := by
      by_contra hnone; push Not at hnone; simp [hnone] at hsum
    obtain ⟨v₁, hv₁⟩ := hex1
    have hsplit1 : f v₁ + ∑ u ∈ Finset.univ.erase v₁, f u = 2 := by
      rwa [Finset.add_sum_erase Finset.univ f (Finset.mem_univ v₁)]
    by_cases hv1_eq2 : f v₁ = 2
    · left
      have hrest0 : ∑ u ∈ Finset.univ.erase v₁, f u = 0 := by omega
      exact ⟨v₁, hv1_eq2, fun u hu ↦
        Finset.sum_eq_zero_iff.mp hrest0 u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)⟩
    · right
      have hv1_eq1 : f v₁ = 1 := by omega
      have hrest1 : ∑ u ∈ Finset.univ.erase v₁, f u = 1 := by omega
      have hex2 : ∃ v₂ ∈ Finset.univ.erase v₁, f v₂ ≠ 0 := by
        by_contra hnone; push Not at hnone
        rw [Finset.sum_eq_zero hnone] at hrest1; omega
      obtain ⟨v₂, hv₂_mem, hv₂⟩ := hex2
      have hv12 : v₁ ≠ v₂ := (Finset.mem_erase.mp hv₂_mem).1.symm
      have hsplit2 : f v₂ + ∑ u ∈ (Finset.univ.erase v₁).erase v₂, f u = 1 := by
        rwa [Finset.add_sum_erase (Finset.univ.erase v₁) f hv₂_mem]
      have hv2_eq1 : f v₂ = 1 := by omega
      have hrest0 : ∑ u ∈ (Finset.univ.erase v₁).erase v₂, f u = 0 := by omega
      refine ⟨v₁, v₂, hv12, hv1_eq1, hv2_eq1, fun u hu1 hu2 ↦ ?_⟩
      exact Finset.sum_eq_zero_iff.mp hrest0 u
        (Finset.mem_erase.mpr ⟨hu2, Finset.mem_erase.mpr ⟨hu1, Finset.mem_univ u⟩⟩)
  · rintro (⟨v₀, hv₀, hrest⟩ | ⟨v₁, v₂, hv12, hv₁, hv₂, hrest⟩)
    · rw [Finset.sum_eq_single v₀ (fun u _ hu ↦ hrest u hu) (fun h ↦ (h (Finset.mem_univ v₀)).elim),
        hv₀]
    · rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v₁),
        ← Finset.add_sum_erase (Finset.univ.erase v₁) f
          (Finset.mem_erase.mpr ⟨hv12.symm, Finset.mem_univ v₂⟩),
        Finset.sum_eq_zero]
      · omega
      · intro u hu
        rcases Finset.mem_erase.mp hu with ⟨hu2, hu'⟩
        exact hrest u (Finset.mem_erase.mp hu').1 hu2

/-- Characterization of the integer $\ell_1$ ball of radius `1`: `l1IntDist x x' ≤ 1` if and only
if `x' = x` or `x' = x ± charVec {v}` for some vertex `v : V`. -/
theorem l1IntDist_le_one_iff (x x' : V → ℤ) :
    l1IntDist x x' ≤ 1 ↔ x' = x ∨ ∃ v : V, x' = x + charVec {v} ∨ x' = x - charVec {v} := by
  classical
  constructor
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have h0 : l1IntDist x x' = 0 := Nat.lt_one_iff.mp hlt
      exact Or.inl (l1IntDist_eq_zero_iff.mp h0).symm
    · right
      obtain ⟨v, hv1, hrest⟩ := sum_natAbs_eq_one_iff.mp heq
      refine ⟨v, ?_⟩
      rcases Int.natAbs_eq_iff.mp hv1 with hv_pos | hv_neg
      · right; ext u
        by_cases huv : u = v
        · subst huv; rw [Pi.sub_apply, charVec_of_mem (Set.mem_singleton u)]; omega
        · have hu0 := Int.natAbs_eq_zero.mp (hrest u huv)
          rw [Pi.sub_apply, charVec_of_notMem (Set.mem_singleton_iff.not.mpr huv)]; omega
      · left; ext u
        by_cases huv : u = v
        · subst huv; rw [Pi.add_apply, charVec_of_mem (Set.mem_singleton u)]; omega
        · have hu0 := Int.natAbs_eq_zero.mp (hrest u huv)
          rw [Pi.add_apply, charVec_of_notMem (Set.mem_singleton_iff.not.mpr huv)]; omega
  · rintro (rfl | ⟨v, rfl | rfl⟩)
    · simp
    · rw [l1IntDist_add_charVec_singleton]
    · rw [l1IntDist_def, Finset.sum_eq_single v]
      · simp [Pi.sub_apply]
      · intro u _ huv
        rw [Pi.sub_apply, charVec_of_notMem (Set.mem_singleton_iff.not.mpr huv), sub_zero, sub_self]
        rfl
      · intro hnot
        exact (hnot (Finset.mem_univ v)).elim

/-- Characterization of the integer $\ell_1$ ball of radius `2`: `l1IntDist x x' ≤ 2` if and only
if `l1IntDist x x' ≤ 1` or `x' = x + a • charVec {i} + b • charVec {j}` for some `i, j : V` and
`a, b ∈ {-1, 1}`. -/
theorem l1IntDist_le_two_iff (x x' : V → ℤ) :
    l1IntDist x x' ≤ 2 ↔
      l1IntDist x x' ≤ 1 ∨
        ∃ (i j : V) (a b : ℤ),
          (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ x' = x + a • charVec {i} + b • charVec {j} := by
  classical
  constructor
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (Nat.lt_succ_iff.mp hlt)
    · right
      rcases sum_natAbs_eq_two_iff.mp heq with ⟨v₀, hv₀, hrest⟩ | ⟨v₁, v₂, hv12, hv₁, hv₂, hrest⟩
      · rcases Int.natAbs_eq_iff.mp hv₀ with hpos | hneg
        · refine ⟨v₀, v₀, -1, -1, Or.inr rfl, Or.inr rfl, ?_⟩
          ext u
          by_cases huv : u = v₀
          · subst huv
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              charVec_of_mem (Set.mem_singleton u)]
            omega
          · have hu0 := Int.natAbs_eq_zero.mp (hrest u huv)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              charVec_of_notMem (Set.mem_singleton_iff.not.mpr huv)]
            omega
        · refine ⟨v₀, v₀, 1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
          ext u
          by_cases huv : u = v₀
          · subst huv
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              charVec_of_mem (Set.mem_singleton u)]
            omega
          · have hu0 := Int.natAbs_eq_zero.mp (hrest u huv)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              charVec_of_notMem (Set.mem_singleton_iff.not.mpr huv)]
            omega
      · have hsign : ∀ (z : ℤ), z.natAbs = 1 → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ z = s := fun z hz ↦ by
          rcases Int.natAbs_eq_iff.mp hz with h1 | hm1
          · exact ⟨1, Or.inl rfl, h1⟩
          · exact ⟨-1, Or.inr rfl, hm1⟩
        obtain ⟨s₁, hs₁, heq₁⟩ := hsign (x v₁ - x' v₁) hv₁
        obtain ⟨s₂, hs₂, heq₂⟩ := hsign (x v₂ - x' v₂) hv₂
        refine ⟨v₁, v₂, -s₁, -s₂, ?_, ?_, ?_⟩
        · rcases hs₁ with rfl | rfl <;> simp
        · rcases hs₂ with rfl | rfl <;> simp
        · ext u
          by_cases hu1 : u = v₁
          · subst hu1
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              charVec_of_mem (Set.mem_singleton u),
              charVec_of_notMem (Set.mem_singleton_iff.not.mpr hv12)]
            omega
          · by_cases hu2 : u = v₂
            · subst hu2
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                charVec_of_mem (Set.mem_singleton u),
                charVec_of_notMem (Set.mem_singleton_iff.not.mpr hv12.symm)]
              omega
            · have hu0 := Int.natAbs_eq_zero.mp (hrest u hu1 hu2)
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                charVec_of_notMem (Set.mem_singleton_iff.not.mpr hu1),
                charVec_of_notMem (Set.mem_singleton_iff.not.mpr hu2)]
              omega
  · rintro (hle1 | ⟨i, j, a, b, ha, hb, rfl⟩)
    · exact Nat.le_trans hle1 (by omega)
    · rw [l1IntDist_def]
      have hterm : ∀ v : V,
          (x v - (x + a • charVec {i} + b • charVec {j}) v).natAbs ≤
            (if v = i then 1 else 0) + (if v = j then 1 else 0) := fun v ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hvi : v = i <;> by_cases hvj : v = j
        · subst hvi hvj
          simp only [charVec_of_mem (Set.mem_singleton v), ↓reduceIte]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
        · subst hvi
          simp only [charVec_of_mem (Set.mem_singleton v),
            charVec_of_notMem (Set.mem_singleton_iff.not.mpr hvj), ↓reduceIte, ite_eq_right hvj]
          rcases ha with rfl | rfl <;> omega
        · subst hvj
          simp only [charVec_of_mem (Set.mem_singleton v),
            charVec_of_notMem (Set.mem_singleton_iff.not.mpr hvi), ↓reduceIte, ite_eq_right hvi]
          rcases hb with rfl | rfl <;> omega
        · simp only [charVec_of_notMem (Set.mem_singleton_iff.not.mpr hvi),
            charVec_of_notMem (Set.mem_singleton_iff.not.mpr hvj), ite_eq_right hvi,
            ite_eq_right hvj]
          omega
      calc
        ∑ v : V, (x v - (x + a • charVec {i} + b • charVec {j}) v).natAbs
            ≤ ∑ v : V, ((if v = i then 1 else 0) + (if v = j then 1 else 0)) :=
          Finset.sum_le_sum fun v _ ↦ hterm v
        _ = (∑ v : V, if v = i then 1 else 0) + ∑ v : V, if v = j then 1 else 0 :=
          Finset.sum_add_distrib
        _ = 2 := by simp

/-- $k$-optimality predicate: `x` is feasible for `tvFeasibleSet Q H Δ` and achieves objective
value at most `tvObjective D F G x'` for every feasible `x'` within integer $\ell_1$ distance
`k` of `x`. -/
def IsKOptimal (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ)
    (H : V → ℝ → ℝ) (Δ : ℝ) (k : ℕ) (x : V → ℤ) : Prop :=
  x ∈ tvFeasibleSet Q H Δ ∧
    ∀ x' ∈ tvFeasibleSet Q H Δ, l1IntDist x x' ≤ k → tvObjective D F G x ≤ tvObjective D F G x'

lemma isKOptimal_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) (k : ℕ) (x : V → ℤ) :
    IsKOptimal D Q F G H Δ k x =
      (x ∈ tvFeasibleSet Q H Δ ∧
        ∀ x' ∈ tvFeasibleSet Q H Δ, l1IntDist x x' ≤ k →
          tvObjective D F G x ≤ tvObjective D F G x') := by rfl

@[simp, grind =] theorem isKOptimal_iff {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ} {k : ℕ} {x : V → ℤ} :
    IsKOptimal D Q F G H Δ k x ↔
      x ∈ tvFeasibleSet Q H Δ ∧
        ∀ x' ∈ tvFeasibleSet Q H Δ, l1IntDist x x' ≤ k →
          tvObjective D F G x ≤ tvObjective D F G x' := by rfl

/-- Every $k$-optimal point is feasible in `tvFeasibleSet Q H Δ`. -/
theorem IsKOptimal.feasible {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ} {F : V → ℝ → ℝ}
    {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ} {k : ℕ} {x : V → ℤ}
    (hx : IsKOptimal D Q F G H Δ k x) : x ∈ tvFeasibleSet Q H Δ := hx.1

/-- $k$-optimality is downward monotone in `k`: if `k₁ ≤ k₂`, every $k_2$-optimal point is
$k_1$-optimal. -/
theorem IsKOptimal.mono {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ} {F : V → ℝ → ℝ}
    {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ} {k₁ k₂ : ℕ} {x : V → ℤ} (h : k₁ ≤ k₂)
    (hx : IsKOptimal D Q F G H Δ k₂ x) : IsKOptimal D Q F G H Δ k₁ x :=
  ⟨hx.1, fun x' hx' hdist ↦ hx.2 x' hx' (Nat.le_trans hdist h)⟩

/-- Every globally constrained-optimal point is $k$-optimal for every `k : ℕ`. -/
theorem IsConstrainedOptimal.isKOptimal {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ} {x : V → ℤ}
    (hx : IsConstrainedOptimal D Q F G H Δ x) (k : ℕ) : IsKOptimal D Q F G H Δ k x := by
  rw [isConstrainedOptimal_iff] at hx
  exact ⟨hx.1, fun x' hx' _ ↦ hx.2 x' hx'⟩

/-- Characterization of 2-optimality via 1-optimality and pair-vertex moves `a e_i + b e_j`
with `a, b ∈ {-1, 1}`. -/
theorem isTwoOptimal_of_isOneOptimal_and_pair_moves {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ} {x : V → ℤ}
    (h1 : IsKOptimal D Q F G H Δ 1 x)
    (hpair : ∀ (i j : V) (a b : ℤ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      x + a • charVec {i} + b • charVec {j} ∈ tvFeasibleSet Q H Δ →
      tvObjective D F G x ≤ tvObjective D F G (x + a • charVec {i} + b • charVec {j})) :
    IsKOptimal D Q F G H Δ 2 x := by
  refine ⟨h1.1, fun x' hx' hdist ↦ ?_⟩
  rcases (l1IntDist_le_two_iff x x').mp hdist with hle1 | ⟨i, j, a, b, ha, hb, rfl⟩
  · exact h1.2 x' hx' hle1
  · exact hpair i j a b ha hb hx'

/-- Iterated 2-opt polishing operator: starting from `x`, repeatedly moves to a strictly improving
feasible point `y ∈ tvFeasibleSet Q H Δ` with `l1IntDist x y ≤ 2` until no such move exists,
terminating by strict descent of
`{y ∈ tvFeasibleSet Q H Δ | tvObjective D F G y < tvObjective D F G x}.ncard`. -/
noncomputable def polishTwoOpt (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) (x : V → ℤ) : V → ℤ := by
  classical
  let reach : Set (V → ℤ) :=
    {y ∈ tvFeasibleSet Q H Δ | l1IntDist x y ≤ 2 ∧ tvObjective D F G y < tvObjective D F G x}
  exact if hne : reach.Nonempty then
    let hfin : reach.Finite := (finite_tvFeasibleSet Q H Δ).subset fun _ hy ↦ hy.1
    let hmin := Finset.exists_min_image hfin.toFinset (tvObjective D F G)
      (hfin.toFinset_nonempty.mpr hne)
    polishTwoOpt D Q F G H Δ (Classical.choose hmin)
  else
    x
termination_by {y ∈ tvFeasibleSet Q H Δ | tvObjective D F G y < tvObjective D F G x}.ncard
decreasing_by
  have hy_reach : Classical.choose hmin ∈ reach :=
    (Set.Finite.mem_toFinset hfin).mp (Classical.choose_spec hmin).1
  have hsub :
      {y ∈ tvFeasibleSet Q H Δ | tvObjective D F G y < tvObjective D F G (Classical.choose hmin)} ⊂
        {y ∈ tvFeasibleSet Q H Δ | tvObjective D F G y < tvObjective D F G x} :=
    ⟨fun y hy ↦ ⟨hy.1, lt_trans hy.2 hy_reach.2.2⟩,
      fun hle ↦ lt_irrefl _ (hle ⟨hy_reach.1, hy_reach.2.2⟩).2⟩
  exact Set.ncard_lt_ncard hsub ((finite_tvFeasibleSet Q H Δ).subset fun _ hy ↦ hy.1)

/-- Full specification of `polishTwoOpt D`: starting from any feasible `x ∈ tvFeasibleSet Q H Δ`,
`polishTwoOpt D Q F G H Δ x` returns a feasible 2-optimal point whose objective value is at most
`tvObjective D F G x`. -/
theorem polishTwoOpt_spec (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) {x : V → ℤ} (hx : x ∈ tvFeasibleSet Q H Δ) :
    let xTilde := polishTwoOpt D Q F G H Δ x
    IsKOptimal D Q F G H Δ 2 xTilde ∧ tvObjective D F G xTilde ≤ tvObjective D F G x := by
  classical
  induction hcard :
      {y ∈ tvFeasibleSet Q H Δ | tvObjective D F G y < tvObjective D F G x}.ncard
      using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [polishTwoOpt]
    set reach : Set (V → ℤ) :=
      {y ∈ tvFeasibleSet Q H Δ | l1IntDist x y ≤ 2 ∧ tvObjective D F G y < tvObjective D F G x}
    by_cases hne : reach.Nonempty
    · rw [dite_eq_left hne]
      set hfin : reach.Finite := (finite_tvFeasibleSet Q H Δ).subset fun _ hy ↦ hy.1
      set hmin := Finset.exists_min_image hfin.toFinset (tvObjective D F G)
        (hfin.toFinset_nonempty.mpr hne)
      set y₀ := Classical.choose hmin
      have hy_reach : y₀ ∈ reach := (Set.Finite.mem_toFinset hfin).mp (Classical.choose_spec hmin).1
      have hsub :
          {y ∈ tvFeasibleSet Q H Δ | tvObjective D F G y < tvObjective D F G y₀} ⊂
            {y ∈ tvFeasibleSet Q H Δ | tvObjective D F G y < tvObjective D F G x} :=
        ⟨fun y hy ↦ ⟨hy.1, lt_trans hy.2 hy_reach.2.2⟩,
          fun hle ↦ lt_irrefl _ (hle ⟨hy_reach.1, hy_reach.2.2⟩).2⟩
      have hlt_card :
          {y ∈ tvFeasibleSet Q H Δ | tvObjective D F G y < tvObjective D F G y₀}.ncard < k :=
        hcard ▸ Set.ncard_lt_ncard hsub ((finite_tvFeasibleSet Q H Δ).subset fun _ hy ↦ hy.1)
      obtain ⟨hopt, hle⟩ := ih _ hlt_card hy_reach.1 rfl
      exact ⟨hopt, le_trans hle hy_reach.2.2.le⟩
    · rw [dite_eq_right hne]
      refine ⟨⟨hx, fun x' hx' hdist ↦ ?_⟩, le_rfl⟩
      by_contra hlt; push Not at hlt
      exact hne ⟨x', hx', hdist, hlt⟩

/-- `polishTwoOpt D` preserves feasibility in `tvFeasibleSet Q H Δ`. -/
theorem polishTwoOpt_mem (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) {x : V → ℤ} (hx : x ∈ tvFeasibleSet Q H Δ) :
    polishTwoOpt D Q F G H Δ x ∈ tvFeasibleSet Q H Δ :=
  (polishTwoOpt_spec D Q F G H Δ hx).1.1

/-- `polishTwoOpt D` never increases the objective `tvObjective D F G`. -/
theorem polishTwoOpt_le (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) {x : V → ℤ} (hx : x ∈ tvFeasibleSet Q H Δ) :
    tvObjective D F G (polishTwoOpt D Q F G H Δ x) ≤ tvObjective D F G x :=
  (polishTwoOpt_spec D Q F G H Δ hx).2

/-- `polishTwoOpt D` produces a 2-optimal point in `tvFeasibleSet Q H Δ`. -/
theorem polishTwoOpt_isTwoOptimal (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) {x : V → ℤ} (hx : x ∈ tvFeasibleSet Q H Δ) :
    IsKOptimal D Q F G H Δ 2 (polishTwoOpt D Q F G H Δ x) :=
  (polishTwoOpt_spec D Q F G H Δ hx).1

end KOptimalityAndPolishing

/-! ### Minimal budget point, penalized formulation, and continuous rounding -/

section InitializationsAndPenalty
variable {V : Type*} [Fintype V]

/-- Existence of a coordinatewise minimal-budget point `x₀ ∈ intBox V Q` minimizing every
`H v` on `{0, ..., Q}` and hence minimizing `tvBudget H` over `intBox V Q`. -/
theorem exists_coord_min_intBox (Q : ℕ) (H : V → ℝ → ℝ) :
    ∃ x₀ ∈ intBox V Q,
      (∀ v : V, ∀ m : ℤ, 0 ≤ m → m ≤ (Q : ℤ) → H v (x₀ v : ℝ) ≤ H v (m : ℝ)) ∧
        ∀ y ∈ intBox V Q, tvBudget H x₀ ≤ tvBudget H y := by
  let S : Finset ℤ := Finset.Icc 0 (Q : ℤ)
  have hSne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg Q⟩⟩
  have hcoord : ∀ v : V, ∃ z : ℤ, z ∈ S ∧ ∀ m ∈ S, H v (z : ℝ) ≤ H v (m : ℝ) := fun v ↦
    Finset.exists_min_image S (fun m : ℤ ↦ H v (m : ℝ)) hSne
  choose x₀ hx₀_mem hx₀_min using hcoord
  have hx₀_box : x₀ ∈ intBox V Q := mem_intBox_iff.mpr fun v ↦ Finset.mem_Icc.mp (hx₀_mem v)
  have hcoord' : ∀ v : V, ∀ m : ℤ, 0 ≤ m → m ≤ (Q : ℤ) → H v (x₀ v : ℝ) ≤ H v (m : ℝ) :=
    fun v m hm0 hmQ ↦ hx₀_min v m (Finset.mem_Icc.mpr ⟨hm0, hmQ⟩)
  refine ⟨x₀, hx₀_box, hcoord', fun y hy ↦ ?_⟩
  rw [tvBudget_apply, tvBudget_apply]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hyv := (mem_intBox_iff.mp hy) v
  exact hcoord' v (y v) hyv.1 hyv.2

/-- For a minimal-budget point `x₀ ∈ intBox V Q`, the constrained feasible set `tvFeasibleSet Q H Δ`
is nonempty if and only if `tvBudget H x₀ ≤ Δ`. -/
theorem nonempty_tvFeasibleSet_iff_le_Δ {Q : ℕ} {H : V → ℝ → ℝ} {Δ : ℝ} {x₀ : V → ℤ}
    (hx₀ : x₀ ∈ intBox V Q) (hmin : ∀ y ∈ intBox V Q, tvBudget H x₀ ≤ tvBudget H y) :
    (tvFeasibleSet Q H Δ).Nonempty ↔ tvBudget H x₀ ≤ Δ := by
  simp only [Set.Nonempty, mem_tvFeasibleSet_iff]
  exact ⟨fun ⟨y, hy1, hy2⟩ ↦ le_trans (hmin y hy1) hy2, fun hle ↦ ⟨x₀, hx₀, hle⟩⟩

/-- Penalized total variation objective `tvObjective D F G x + μ * (tvBudget H x - Δ)` relaxing
the budget constraint with weight `μ`. -/
def tvPenaltyObjective (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ)
    (H : V → ℝ → ℝ) (Δ μ : ℝ) (x : V → ℤ) : ℝ :=
  tvObjective D F G x + μ * (tvBudget H x - Δ)

lemma tvPenaltyObjective_def (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ μ : ℝ) (x : V → ℤ) :
    tvPenaltyObjective D F G H Δ μ x = tvObjective D F G x + μ * (tvBudget H x - Δ) := by rfl

@[simp, grind =] theorem tvPenaltyObjective_apply (D : Digraph V) [DecidableRel D.Adj]
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ μ : ℝ) (x : V → ℤ) :
    tvPenaltyObjective D F G H Δ μ x = tvObjective D F G x + μ * (tvBudget H x - Δ) := by rfl

/-- Global optimality predicate for minimizing `tvPenaltyObjective D F G H Δ μ` over
`intBox V Q`. -/
def IsPenaltyOptimal (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ μ : ℝ) (xBar : V → ℤ) : Prop :=
  xBar ∈ intBox V Q ∧
    ∀ y ∈ intBox V Q, tvPenaltyObjective D F G H Δ μ xBar ≤ tvPenaltyObjective D F G H Δ μ y

lemma isPenaltyOptimal_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ μ : ℝ) (xBar : V → ℤ) :
    IsPenaltyOptimal D Q F G H Δ μ xBar =
      (xBar ∈ intBox V Q ∧
        ∀ y ∈ intBox V Q,
          tvPenaltyObjective D F G H Δ μ xBar ≤ tvPenaltyObjective D F G H Δ μ y) := by rfl

@[simp, grind =] theorem isPenaltyOptimal_iff {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ μ : ℝ} {xBar : V → ℤ} :
    IsPenaltyOptimal D Q F G H Δ μ xBar ↔
      xBar ∈ intBox V Q ∧
        ∀ y ∈ intBox V Q,
          tvPenaltyObjective D F G H Δ μ xBar ≤ tvPenaltyObjective D F G H Δ μ y := by rfl

/-- Minimizing the penalized objective `tvPenaltyObjective D F G H Δ μ` over `intBox V Q` is
equivalent to unconstrained minimization of `tvObjective D (fun v t ↦ F v t + μ * H v t) G`. -/
theorem isPenaltyOptimal_iff_isUnconstrainedOptimal (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ μ : ℝ) (xBar : V → ℤ) :
    IsPenaltyOptimal D Q F G H Δ μ xBar ↔
      IsUnconstrainedOptimal D Q (fun v t ↦ F v t + μ * H v t) G xBar := by
  have hshift : ∀ x : V → ℤ,
      tvPenaltyObjective D F G H Δ μ x =
        tvObjective D (fun v t ↦ F v t + μ * H v t) G x - μ * Δ := fun x ↦ by
    simp only [tvPenaltyObjective_apply, tvObjective_apply, tvBudget_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  simp only [isPenaltyOptimal_iff, isUnconstrainedOptimal_iff, hshift, sub_le_sub_iff_right]

/-- Conditional $p$-approximation bound for the penalized formulation: if `x₀ ∈ intBox V Q`
minimizes `tvBudget H` on `intBox V Q` with `tvBudget H x₀ = 0`, `xBar` minimizes the penalized
objective for `0 ≤ μ`, `xStar` is constrained-optimal on `tvFeasibleSet Q H Δ`, and
`p * Δ ≤ tvBudget H xBar` with `p ≤ 1`, then `tvObjective D F G xBar - tvObjective D F G x₀` is
at most `p * (tvObjective D F G xStar - tvObjective D F G x₀)`. -/
theorem penalty_form_approx {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ} {F : V → ℝ → ℝ}
    {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ μ p : ℝ} (hμ : 0 ≤ μ) (hp : p ≤ 1)
    {x₀ xBar xStar : V → ℤ} (hx₀_box : x₀ ∈ intBox V Q)
    (hx₀_min : ∀ y ∈ intBox V Q, tvBudget H x₀ ≤ tvBudget H y) (hx₀_zero : tvBudget H x₀ = 0)
    (hxBar : IsPenaltyOptimal D Q F G H Δ μ xBar)
    (hxStar : IsConstrainedOptimal D Q F G H Δ xStar) (hpΔ : p * Δ ≤ tvBudget H xBar) :
    tvObjective D F G xBar - tvObjective D F G x₀ ≤
      p * (tvObjective D F G xStar - tvObjective D F G x₀) := by
  rw [isConstrainedOptimal_iff, mem_tvFeasibleSet_iff] at hxStar
  have hopt_xStar := hxBar.2 xStar hxStar.1.1
  have hopt_x₀ := hxBar.2 x₀ hx₀_box
  simp only [tvPenaltyObjective_apply] at hopt_xStar hopt_x₀
  have hJ2 : tvObjective D F G xBar ≤ tvObjective D F G xStar + μ * (1 - p) * Δ := by
    have hbudget : tvBudget H xStar - tvBudget H xBar ≤ (1 - p) * Δ := by
      linarith [hxStar.1.2, hpΔ]
    have hmul := mul_le_mul_of_nonneg_left hbudget hμ
    linarith
  rcases eq_or_lt_of_le hp with rfl | hplt
  · linarith
  · have h1mp : 0 < 1 - p := sub_pos.mpr hplt
    by_cases hcase : tvObjective D F G xStar - tvObjective D F G x₀ ≤ -(μ * Δ)
    · have hmul :
          μ * (1 - p) * Δ ≤ (p - 1) * (tvObjective D F G xStar - tvObjective D F G x₀) := by
        nlinarith
      linarith
    · push Not at hcase
      have hxBar_nn : 0 ≤ tvBudget H xBar := hx₀_zero ▸ hx₀_min xBar hxBar.1
      have hJ_x₀ :
          tvObjective D F G xBar - tvObjective D F G x₀ ≤ -(μ * tvBudget H xBar) := by
        rw [hx₀_zero] at hopt_x₀
        linarith
      have hJ_le0 : tvObjective D F G xBar - tvObjective D F G x₀ ≤ 0 :=
        le_trans hJ_x₀ (neg_nonpos.mpr (mul_nonneg hμ hxBar_nn))
      rcases le_or_gt 0 p with hp0 | hp0
      · have hp_neg : -(μ * tvBudget H xBar) ≤ -(p * (μ * Δ)) := by
          have hmul := mul_le_mul_of_nonneg_left hpΔ hμ
          linarith
        have hmul_p :
            -(p * (μ * Δ)) ≤ p * (tvObjective D F G xStar - tvObjective D F G x₀) := by
          nlinarith
        linarith
      · have hx₀_Δ : tvBudget H x₀ ≤ Δ :=
          le_trans (hx₀_min xStar hxStar.1.1) hxStar.1.2
        have hxStar_le_x₀ : tvObjective D F G xStar ≤ tvObjective D F G x₀ :=
          hxStar.2 x₀ (mem_tvFeasibleSet_iff.mpr ⟨hx₀_box, hx₀_Δ⟩)
        have hrhs_nn : 0 ≤ p * (tvObjective D F G xStar - tvObjective D F G x₀) :=
          mul_nonneg_of_nonpos_of_nonpos hp0.le (sub_nonpos.mpr hxStar_le_x₀)
        exact le_trans hJ_le0 hrhs_nn

/-- Conditional $p$-approximation bound for a strictly positive budget `0 < Δ` without an explicit
`p ≤ 1` assumption, deduced from `p * Δ ≤ tvBudget H xBar ≤ Δ`. -/
theorem penalty_form_approx_of_pos_budget {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ μ p : ℝ} (hμ : 0 ≤ μ)
    (hΔ : 0 < Δ) {x₀ xBar xStar : V → ℤ} (hx₀_box : x₀ ∈ intBox V Q)
    (hx₀_min : ∀ y ∈ intBox V Q, tvBudget H x₀ ≤ tvBudget H y) (hx₀_zero : tvBudget H x₀ = 0)
    (hxBar : IsPenaltyOptimal D Q F G H Δ μ xBar)
    (hxStar : IsConstrainedOptimal D Q F G H Δ xStar)
    (hpΔ : p * Δ ≤ tvBudget H xBar) (hxBar_feas : tvBudget H xBar ≤ Δ) :
    tvObjective D F G xBar - tvObjective D F G x₀ ≤
      p * (tvObjective D F G xStar - tvObjective D F G x₀) := by
  have hp : p ≤ 1 := by
    have hmul : p * Δ ≤ 1 * Δ := le_trans hpΔ (by simpa using hxBar_feas)
    exact le_of_mul_le_mul_right hmul hΔ
  exact penalty_form_approx hμ hp hx₀_box hx₀_min hx₀_zero hxBar hxStar hpΔ

end InitializationsAndPenalty

/-! ### Continuous relaxation and convex integer rounding -/

section ContinuousRounding
variable {V : Type*} [Fintype V]

/-- Continuous relaxation feasible set
`{x : V → ℝ | (∀ v, 0 ≤ x v ∧ x v ≤ Q) ∧ ∑ v, H v (x v) ≤ Δ}` over the real box `[0, Q]^V`. -/
def tvContinuousFeasibleSet (Q : ℕ) (H : V → ℝ → ℝ) (Δ : ℝ) : Set (V → ℝ) :=
  {x | (∀ v : V, 0 ≤ x v ∧ x v ≤ (Q : ℝ)) ∧ ∑ v : V, H v (x v) ≤ Δ}

lemma tvContinuousFeasibleSet_def (Q : ℕ) (H : V → ℝ → ℝ) (Δ : ℝ) :
    tvContinuousFeasibleSet Q H Δ =
      {x | (∀ v : V, 0 ≤ x v ∧ x v ≤ (Q : ℝ)) ∧ ∑ v : V, H v (x v) ≤ Δ} := by rfl

@[simp, grind =] theorem mem_tvContinuousFeasibleSet_iff {Q : ℕ} {H : V → ℝ → ℝ} {Δ : ℝ}
    {x : V → ℝ} :
    x ∈ tvContinuousFeasibleSet Q H Δ ↔
      (∀ v : V, 0 ≤ x v ∧ x v ≤ (Q : ℝ)) ∧ ∑ v : V, H v (x v) ≤ Δ := by rfl

/-- If every budget component `H v` is convex on `ℝ` and attains its global minimum at an integer,
then every continuous feasible solution `x ∈ tvContinuousFeasibleSet Q H Δ` admits an integer
rounding `z ∈ tvFeasibleSet Q H Δ` with `z v ∈ {⌊x v⌋, ⌈x v⌉}` for all `v : V` and
`tvBudget H z ≤ ∑ v : V, H v (x v)`. -/
theorem exists_feasible_rounding_of_continuous {Q : ℕ} {H : V → ℝ → ℝ} {Δ : ℝ}
    (hH : ∀ v : V, ConvexOn ℝ Set.univ (H v))
    (hmin : ∀ v : V, ∃ m₀ : ℤ, ∀ s : ℝ, H v (m₀ : ℝ) ≤ H v s)
    {x : V → ℝ} (hx : x ∈ tvContinuousFeasibleSet Q H Δ) :
    ∃ z ∈ tvFeasibleSet Q H Δ, (∀ v : V, z v = ⌊x v⌋ ∨ z v = ⌈x v⌉) ∧
      tvBudget H z ≤ ∑ v : V, H v (x v) := by
  have hx_box : x ∈ Set.Icc (fun _ : V ↦ ((0 : ℤ) : ℝ)) (fun _ : V ↦ ((Q : ℤ) : ℝ)) :=
    ⟨fun v ↦ by simpa using (hx.1 v).1, fun v ↦ by simpa using (hx.1 v).2⟩
  obtain ⟨z, hz_box, hz_round, _, hz_sum⟩ := exists_int_round_mem_Icc_sum_le hH hmin hx_box
  have hz_intBox : z ∈ intBox V Q := mem_intBox_iff.mpr fun v ↦ ⟨hz_box.1 v, hz_box.2 v⟩
  have hz_budget : tvBudget H z ≤ ∑ v : V, H v (x v) := by simpa [tvBudget_apply] using hz_sum
  exact ⟨z, mem_tvFeasibleSet_iff.mpr ⟨hz_intBox, le_trans hz_budget hx.2⟩, hz_round, hz_budget⟩

/-- Specialization of `exists_feasible_rounding_of_continuous` to the $\ell_1$ trust-region budget
`l1TrustRegionTerm xHat` centered at an integer point `xHat : V → ℤ`. -/
theorem exists_feasible_rounding_of_continuous_l1TrustRegion {Q : ℕ} {xHat : V → ℤ} {Δ : ℝ}
    {x : V → ℝ} (hx : x ∈ tvContinuousFeasibleSet Q (l1TrustRegionTerm xHat) Δ) :
    ∃ z ∈ tvFeasibleSet Q (l1TrustRegionTerm xHat) Δ,
      (∀ v : V, z v = ⌊x v⌋ ∨ z v = ⌈x v⌉) ∧
      tvBudget (l1TrustRegionTerm xHat) z ≤ ∑ v : V, l1TrustRegionTerm xHat v (x v) :=
  exists_feasible_rounding_of_continuous (convexOn_l1TrustRegionTerm xHat)
    (fun v ↦ ⟨xHat v, fun _ ↦ by simp⟩) hx

/-- If every budget component `H v` is convex on `ℝ` and attains its minimum on `[0, Q]` at an
integer `m₀ ∈ {0, ..., Q}`, then every continuous feasible solution
`x ∈ tvContinuousFeasibleSet Q H Δ` admits an integer rounding `z ∈ tvFeasibleSet Q H Δ` with
`z v ∈ {⌊x v⌋, ⌈x v⌉}` for all `v : V` and `tvBudget H z ≤ ∑ v : V, H v (x v)`. -/
theorem exists_feasible_rounding_of_continuous_on_Icc {Q : ℕ} {H : V → ℝ → ℝ} {Δ : ℝ}
    (hH : ∀ v : V, ConvexOn ℝ Set.univ (H v))
    (hmin : ∀ v : V, ∃ m₀ : ℤ, 0 ≤ m₀ ∧ m₀ ≤ (Q : ℤ) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (Q : ℝ), H v (m₀ : ℝ) ≤ H v s)
    {x : V → ℝ} (hx : x ∈ tvContinuousFeasibleSet Q H Δ) :
    ∃ z ∈ tvFeasibleSet Q H Δ, (∀ v : V, z v = ⌊x v⌋ ∨ z v = ⌈x v⌉) ∧
      tvBudget H z ≤ ∑ v : V, H v (x v) := by
  have hcoord : ∀ v : V, ∃ zv : ℤ, (0 ≤ zv ∧ zv ≤ (Q : ℤ)) ∧
      (zv = ⌊x v⌋ ∨ zv = ⌈x v⌉) ∧ H v (zv : ℝ) ≤ H v (x v) := fun v ↦ by
    obtain ⟨hx0, hxQ⟩ := hx.1 v
    obtain ⟨m₀, _, _, hm₀⟩ := hmin v
    have hm₀_le_x : H v (m₀ : ℝ) ≤ H v (x v) := hm₀ (x v) ⟨hx0, hxQ⟩
    rcases le_or_gt (m₀ : ℝ) (x v) with hm₀_le | hm₀_gt
    · refine ⟨⌊x v⌋, ⟨Int.le_floor.mpr (by simpa using hx0),
          Int.cast_le.mp ((Int.floor_le (x v)).trans hxQ)⟩, Or.inl rfl, ?_⟩
      exact ((hH v).le_on_segment (Set.mem_univ _) (Set.mem_univ _)
        (segment_eq_Icc hm₀_le ▸
          ⟨by exact_mod_cast Int.le_floor.mpr hm₀_le, Int.floor_le (x v)⟩)).trans_eq
        (max_eq_right hm₀_le_x)
    · refine ⟨⌈x v⌉, ⟨Int.cast_le.mp ((by simpa using hx0 : ((0 : ℤ) : ℝ) ≤ x v).trans
          (Int.le_ceil (x v))), Int.ceil_le.mpr (by simpa using hxQ)⟩, Or.inr rfl, ?_⟩
      exact ((hH v).le_on_segment (Set.mem_univ _) (Set.mem_univ _)
        (segment_eq_Icc hm₀_gt.le ▸
          ⟨Int.le_ceil (x v), by exact_mod_cast Int.ceil_le.mpr hm₀_gt.le⟩)).trans_eq
        (max_eq_left hm₀_le_x)
  choose z hz_box hz_round hz_le using hcoord
  have hz_intBox : z ∈ intBox V Q := mem_intBox_iff.mpr hz_box
  have hz_budget : tvBudget H z ≤ ∑ v : V, H v (x v) := by
    rw [tvBudget_apply]
    exact Finset.sum_le_sum fun v _ ↦ hz_le v
  exact ⟨z, mem_tvFeasibleSet_iff.mpr ⟨hz_intBox, le_trans hz_budget hx.2⟩, hz_round, hz_budget⟩

/-- Specialization of `exists_feasible_rounding_of_continuous_on_Icc` to the linear material
budget `linearBudgetTerm` (`H_v(t) = t`), which is minimized on `[0, Q]` at `m₀ = 0`. -/
theorem exists_feasible_rounding_of_continuous_linearBudget {Q : ℕ} {Δ : ℝ}
    {x : V → ℝ} (hx : x ∈ tvContinuousFeasibleSet Q linearBudgetTerm Δ) :
    ∃ z ∈ tvFeasibleSet Q linearBudgetTerm Δ,
      (∀ v : V, z v = ⌊x v⌋ ∨ z v = ⌈x v⌉) ∧
      tvBudget linearBudgetTerm z ≤ ∑ v : V, linearBudgetTerm v (x v) :=
  exists_feasible_rounding_of_continuous_on_Icc convexOn_linearBudgetTerm
    (fun _ ↦ ⟨0, le_rfl, Int.natCast_nonneg Q, fun _ hs ↦ by simpa using hs.1⟩) hx

end ContinuousRounding

end Papers.arxiv_2508_05822

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova,
   "Nonsmooth Optimisation and neural networks", arXiv:2503.01860,
   https://arxiv.org/abs/2503.01860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01860.Defs
public import PaperLib.Optimization.Quasidifferential.Minimax

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Leaky ReLU Quasidifferential Optimality Conditions and Bisection Method

Formalization of Section 5.3 (`Leaky ReLU`, `Theorem 5.2`, `Corollary 5.1`) and the Appendix
(`Bisection method`) of Peiris and Sukhorukova (`arXiv:2503.01860`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_01860.leakySubgradSet`, `Papers.arxiv_2503_01860.leakySubgradSet_def`,
  `Papers.arxiv_2503_01860.subset_convexHull_leakySubgradSet`,
  `Papers.arxiv_2503_01860.hasQuasidifferentialAt_leakyPiece`: single-piece Leaky ReLU residual
  subdifferential set and quasidifferential.
- `Papers.arxiv_2503_01860.hasQuasidifferentialAt_maxDeviation_leakyRelu`,
  `Papers.arxiv_2503_01860.hasQuasidifferentialAt_maxDeviation_leakyRelu_of_pos`: exact and
  strict-sign active-set Demyanov–Rubinov quasidifferential of `maxDeviation (leakyRelu α) T f`.
- `Papers.arxiv_2503_01860.isInfStationaryAt_maxDeviation_leakyRelu_iff_zero_mem_cone_hull`,
  `Papers.arxiv_2503_01860.thm_leakyReLU`,
  `Papers.arxiv_2503_01860.thm_leakyReLU_of_pos_maxDeviation`,
  `Papers.arxiv_2503_01860.thm_leakyReLU_same_weights`:
  inf-stationarity characterization via active signed augmented feature hulls and active-set
  stationarity transfer (`Theorem 5.2`).
- `Papers.arxiv_2503_01860.bisectionFeasible`, `Papers.arxiv_2503_01860.leakyReluOrderIso`,
  `Papers.arxiv_2503_01860.bisectionFeasible_iff_inv_bounds_of_strictMono`,
  `Papers.arxiv_2503_01860.bisectionFeasible_iff_linear_bounds_of_strictMono_continuous`,
  `Papers.arxiv_2503_01860.bisectionFeasible_iff_inv_bounds`,
  `Papers.arxiv_2503_01860.bisectionBracket`,
  `Papers.arxiv_2503_01860.bisection_terminates_within_eps`,
  `Papers.arxiv_2503_01860.stepResidual`, `Papers.arxiv_2503_01860.cor_stepbystep_exact`,
  `Papers.arxiv_2503_01860.cor_stepbystep_residual_transfer`: bisection feasibility reformulation,
  interval invariants, finite `ε`-termination, and step-by-step residual inf-stationarity
  (`Corollary 5.1` and Appendix).
-/

public section

namespace Papers.arxiv_2503_01860

open Filter Set
open scoped BigOperators Pointwise RealInnerProductSpace Topology

/-! ### Private Set-Sum and Leaky-Subgradient Helpers -/

section Helpers

private lemma neg_finset_sum_set {E : Type*} [AddCommGroup E] {ι : Type*} (s : Finset ι)
    (F : ι → Set E) : -(∑ i ∈ s, F i) = ∑ i ∈ s, -F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, neg_add_rev, add_comm, ih]

private lemma mem_finset_sum_set_iff {E : Type*} [AddCommMonoid E] {ι : Type*} (s : Finset ι)
    (F : ι → Set E) (x : E) :
    x ∈ ∑ i ∈ s, F i ↔ ∃ c : ι → E, (∀ i ∈ s, c i ∈ F i) ∧ ∑ i ∈ s, c i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sum_empty, ← Set.singleton_zero, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨fun _ ↦ 0, by simp, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Set.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (ih z).1 hz
      refine ⟨Function.update c a y, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hit
        · simpa using hy
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hit hat)]
          exact hc i hit
      · rw [Finset.sum_insert hat, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hat)]
    · rintro ⟨c, hc, rfl⟩
      rw [Finset.sum_insert hat]
      refine ⟨c a, hc a (Finset.mem_insert_self a t), ∑ i ∈ t, c i, ?_, rfl⟩
      exact (ih _).2 ⟨c, fun i hi ↦ hc i (Finset.mem_insert_of_mem hi), rfl⟩

private lemma finset_sum_singleton_zero {E : Type*} [AddCommMonoid E] {ι : Type*} (s : Finset ι) :
    (∑ _i ∈ s, ({0} : Set E)) = {0} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Set.singleton_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, ih, Set.singleton_add_singleton, add_zero]

end Helpers

/-! ### Single-Piece Leaky ReLU Residual Quasidifferential -/

/-- Branch subdifferential set of the single-piece Leaky ReLU activation at parameter vector
`W ∈ ℝ^{d+1}` and input feature `t ∈ ℝ^d`: `{augFeature t}` when `(1 - α) * ⟪W, augFeature t⟫ > 0`,
`{α • augFeature t}` when `(1 - α) * ⟪W, augFeature t⟫ < 0`, and the closed segment
`convexHull ℝ {α • augFeature t, augFeature t}` on the kink hyperplane. -/
noncomputable def leakySubgradSet {d : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin (d + 1)))
    (t : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  if 0 < (1 - α) * ⟪W, augFeature t⟫ then {augFeature t}
  else if (1 - α) * ⟪W, augFeature t⟫ < 0 then {α • augFeature t}
  else convexHull ℝ {α • augFeature t, augFeature t}

/-- Definitional unfolding of `leakySubgradSet`. -/
theorem leakySubgradSet_def {d : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin (d + 1)))
    (t : EuclideanSpace ℝ (Fin d)) :
    leakySubgradSet α W t =
      if 0 < (1 - α) * ⟪W, augFeature t⟫ then {augFeature t}
      else if (1 - α) * ⟪W, augFeature t⟫ < 0 then {α • augFeature t}
      else convexHull ℝ {α • augFeature t, augFeature t} := by
  unfold leakySubgradSet; rfl

/-- Every branch subdifferential `leakySubgradSet α W t` is contained in the segment
`convexHull ℝ {α • augFeature t, augFeature t}`. -/
theorem subset_convexHull_leakySubgradSet {d : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin (d + 1)))
    (t : EuclideanSpace ℝ (Fin d)) :
    leakySubgradSet α W t ⊆ convexHull ℝ {α • augFeature t, augFeature t} := by
  rw [leakySubgradSet_def]
  split_ifs with h1 h2
  · exact Set.singleton_subset_iff.2 (subset_convexHull ℝ _ (by simp))
  · exact Set.singleton_subset_iff.2 (subset_convexHull ℝ _ (by simp))
  · exact Subset.rfl

private lemma leakySubgradSet_nonempty {d : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin (d + 1)))
    (t : EuclideanSpace ℝ (Fin d)) : (leakySubgradSet α W t).Nonempty := by
  rw [leakySubgradSet_def]
  split_ifs
  · exact Set.singleton_nonempty _
  · exact Set.singleton_nonempty _
  · exact (Set.insert_nonempty _ _).convexHull

private lemma isCompact_leakySubgradSet {d : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin (d + 1)))
    (t : EuclideanSpace ℝ (Fin d)) : IsCompact (leakySubgradSet α W t) := by
  rw [leakySubgradSet_def]
  split_ifs
  · exact isCompact_singleton
  · exact isCompact_singleton
  · exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

private lemma exists_smul_augFeature_of_mem_leakySubgradSet {d : ℕ} {α : ℝ}
    {W : EuclideanSpace ℝ (Fin (d + 1))} {t : EuclideanSpace ℝ (Fin d)}
    {μ : EuclideanSpace ℝ (Fin (d + 1))} (hμ : μ ∈ leakySubgradSet α W t) :
    ∃ s : ℝ, s ∈ Set.Icc (min α 1) (max α 1) ∧ μ = s • augFeature t := by
  have hhull := subset_convexHull_leakySubgradSet α W t hμ
  rw [convexHull_pair] at hhull
  rcases hhull with ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a * α + b, ⟨?_, ?_⟩, ?_⟩
  · have hmin : min α 1 = a * min α 1 + b * min α 1 := by
      calc min α 1 = (a + b) * min α 1 := by rw [hab, one_mul]
        _ = a * min α 1 + b * min α 1 := add_mul a b (min α 1)
    have ha' : a * min α 1 ≤ a * α := mul_le_mul_of_nonneg_left (min_le_left α 1) ha
    have hb' : b * min α 1 ≤ b * 1 := mul_le_mul_of_nonneg_left (min_le_right α 1) hb
    linarith
  · have hmax : a * max α 1 + b * max α 1 = max α 1 := by
      calc a * max α 1 + b * max α 1 = (a + b) * max α 1 := (add_mul a b (max α 1)).symm
        _ = max α 1 := by rw [hab, one_mul]
    have ha' : a * α ≤ a * max α 1 := mul_le_mul_of_nonneg_left (le_max_left α 1) ha
    have hb' : b * 1 ≤ b * max α 1 := mul_le_mul_of_nonneg_left (le_max_right α 1) hb
    linarith
  · rw [smul_smul, add_smul]

private lemma exists_pos_smul_augFeature_of_mem_leakySubgradSet {d : ℕ} {α : ℝ} (hα : 0 < α)
    {W : EuclideanSpace ℝ (Fin (d + 1))} {t : EuclideanSpace ℝ (Fin d)}
    {μ : EuclideanSpace ℝ (Fin (d + 1))} (hμ : μ ∈ leakySubgradSet α W t) :
    ∃ s : ℝ, 0 < s ∧ μ = s • augFeature t := by
  obtain ⟨s, hs, hμ_eq⟩ := exists_smul_augFeature_of_mem_leakySubgradSet hμ
  exact ⟨s, lt_of_lt_of_le (lt_min hα zero_lt_one) hs.1, hμ_eq⟩

/-- Exact Demyanov–Rubinov quasidifferential `[leakySubgradSet α W (T j), {0}]` of the single-piece
Leaky ReLU signed deviation `W' ↦ deviation (leakyRelu α) T f W' j` at `W`. -/
theorem hasQuasidifferentialAt_leakyPiece {N d : ℕ} (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    Optimization.HasQuasidifferentialAt Set.univ
      (fun W' ↦ deviation (leakyRelu α) T f W' j) W
      (leakySubgradSet α W (T j)) {0} := by
  have haff := Optimization.hasQuasidifferentialAt_affineLeakyRelu α (augFeature (T j)) 0 W
  have hcomm : ⟪augFeature (T j), W⟫ + 0 = ⟪W, augFeature (T j)⟫ := by
    rw [add_zero, real_inner_comm]
  rw [hcomm, ← leakySubgradSet_def] at haff
  have hsub :=
    haff.sub (Optimization.hasQuasidifferentialAt_const isOpen_univ (Set.mem_univ W) (f j))
  have hfun : (Optimization.affineLeakyRelu α (augFeature (T j)) 0 - fun _ ↦ f j) =
      fun W' ↦ deviation (leakyRelu α) T f W' j := by
    ext W'
    simp only [Pi.sub_apply, Optimization.affineLeakyRelu_apply, deviation_apply, leakyRelu_apply,
      add_zero, real_inner_comm]
  rw [hfun, Set.singleton_zero, sub_zero, sub_zero] at hsub
  exact hsub

/-! ### Exact and Simplified Quasidifferential of `maxDeviation (leakyRelu α) T f` -/

section MinimaxLeaky

private noncomputable def signedPieceObj {N d : ℕ} (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) :
    Fin N ⊕ Fin N → EuclideanSpace ℝ (Fin (d + 1)) → ℝ
  | Sum.inl j, W' => deviation (leakyRelu α) T f W' j
  | Sum.inr j, W' => -deviation (leakyRelu α) T f W' j

private noncomputable def signedPieceSub {N d : ℕ} (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (W : EuclideanSpace ℝ (Fin (d + 1))) :
    Fin N ⊕ Fin N → Set (EuclideanSpace ℝ (Fin (d + 1)))
  | Sum.inl j => leakySubgradSet α W (T j)
  | Sum.inr _ => {0}

private noncomputable def signedPieceSuper {N d : ℕ} (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (W : EuclideanSpace ℝ (Fin (d + 1))) :
    Fin N ⊕ Fin N → Set (EuclideanSpace ℝ (Fin (d + 1)))
  | Sum.inl _ => {0}
  | Sum.inr j => -leakySubgradSet α W (T j)

private lemma sup'_signedPieceObj_eq_maxDeviation {N d : ℕ} (hN : 0 < N) (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W' : EuclideanSpace ℝ (Fin (d + 1))) :
    (Finset.univ : Finset (Fin N ⊕ Fin N)).sup'
        (by have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; exact Finset.univ_nonempty)
        (fun idx ↦ signedPieceObj α T f idx W') =
      maxDeviation (leakyRelu α) T f W' := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [maxDeviation_eq_sup' hN]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun idx _ ↦ ?_
    cases idx with
    | inl j =>
      exact (le_abs_self _).trans
        (Finset.le_sup' (fun k ↦ |deviation (leakyRelu α) T f W' k|) (Finset.mem_univ j))
    | inr j =>
      exact (neg_le_abs _).trans
        (Finset.le_sup' (fun k ↦ |deviation (leakyRelu α) T f W' k|) (Finset.mem_univ j))
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rcases le_total 0 (deviation (leakyRelu α) T f W' j) with hj | hj
    · rw [abs_of_nonneg hj]
      exact Finset.le_sup' (fun idx ↦ signedPieceObj α T f idx W')
        (Finset.mem_univ (Sum.inl j))
    · rw [abs_of_nonpos hj]
      exact Finset.le_sup' (fun idx ↦ signedPieceObj α T f idx W')
        (Finset.mem_univ (Sum.inr j))

private lemma activeMaxSet_signedPieceObj_eq {N d : ℕ} (hN : 0 < N) (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    Optimization.activeMaxSet (Finset.univ : Finset (Fin N ⊕ Fin N))
        (by have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; exact Finset.univ_nonempty)
        (signedPieceObj α T f) W =
      (posActiveSet (leakyRelu α) T f W).disjSum (negActiveSet (leakyRelu α) T f W) := by
  ext idx
  rw [Optimization.mem_activeMaxSet_iff, sup'_signedPieceObj_eq_maxDeviation hN]
  cases idx with
  | inl j =>
    simp [signedPieceObj, Finset.inl_mem_disjSum, mem_posActiveSet_iff]
  | inr j =>
    simp [signedPieceObj, Finset.inr_mem_disjSum, mem_negActiveSet_iff]

private lemma sum_disjSum_signedPieceSuper {N d : ℕ} (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (W : EuclideanSpace ℝ (Fin (d + 1)))
    (P Q : Finset (Fin N)) :
    (∑ idx ∈ P.disjSum Q, signedPieceSuper α T W idx) =
      -∑ j ∈ Q, leakySubgradSet α W (T j) := by
  rw [Finset.sum_disjSum]
  simp only [signedPieceSuper, finset_sum_singleton_zero, Set.singleton_add,
    Set.image_id', zero_add, neg_finset_sum_set]

/-- Exact Demyanov–Rubinov quasidifferential of `maxDeviation (leakyRelu α) T f` at `W` obtained
via the finite pointwise maximum rule over `{deviation ... j, -deviation ... j}`. -/
theorem hasQuasidifferentialAt_maxDeviation_leakyRelu {N d : ℕ} (hN : 0 < N) (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    Optimization.HasQuasidifferentialAt Set.univ (maxDeviation (leakyRelu α) T f) W
      (convexHull ℝ
        ((⋃ i ∈ posActiveSet (leakyRelu α) T f W,
            (leakySubgradSet α W (T i) +
              ∑ j ∈ negActiveSet (leakyRelu α) T f W, leakySubgradSet α W (T j))) ∪
          (⋃ j₀ ∈ negActiveSet (leakyRelu α) T f W,
            ∑ j ∈ (negActiveSet (leakyRelu α) T f W).erase j₀, leakySubgradSet α W (T j))))
      (-∑ j ∈ negActiveSet (leakyRelu α) T f W, leakySubgradSet α W (T j)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hpiece : ∀ idx ∈ (Finset.univ : Finset (Fin N ⊕ Fin N)),
      Optimization.HasQuasidifferentialAt Set.univ (signedPieceObj α T f idx) W
        (signedPieceSub α T W idx) (signedPieceSuper α T W idx) := by
    intro idx _
    cases idx with
    | inl j => exact hasQuasidifferentialAt_leakyPiece α T f W j
    | inr j =>
      have hneg := (hasQuasidifferentialAt_leakyPiece α T f W j).neg
      rw [Set.neg_singleton, neg_zero] at hneg
      exact hneg
  have hsup := Optimization.HasQuasidifferentialAt.finset_sup'
    (Finset.univ : Finset (Fin N ⊕ Fin N)) Finset.univ_nonempty hpiece
  dsimp only at hsup
  have hfun : (fun W' ↦ (Finset.univ : Finset (Fin N ⊕ Fin N)).sup' Finset.univ_nonempty
      (fun idx ↦ signedPieceObj α T f idx W')) = maxDeviation (leakyRelu α) T f :=
    funext fun W' ↦ sup'_signedPieceObj_eq_maxDeviation hN α T f W'
  rw [hfun, activeMaxSet_signedPieceObj_eq hN] at hsup
  set P := posActiveSet (leakyRelu α) T f W
  set Q := negActiveSet (leakyRelu α) T f W
  rw [sum_disjSum_signedPieceSuper] at hsup
  have hunion : (⋃ idx ∈ P.disjSum Q,
      (signedPieceSub α T W idx - ∑ idx' ∈ (P.disjSum Q).erase idx, signedPieceSuper α T W idx')) =
      (⋃ i ∈ P, (leakySubgradSet α W (T i) + ∑ j ∈ Q, leakySubgradSet α W (T j))) ∪
        (⋃ j₀ ∈ Q, ∑ j ∈ Q.erase j₀, leakySubgradSet α W (T j)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, exists_prop, Sum.exists,
      Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
    constructor
    · rintro (⟨i, hiP, hx⟩ | ⟨j₀, hj₀Q, hx⟩)
      · left
        refine ⟨i, hiP, ?_⟩
        have her : (P.disjSum Q).erase (Sum.inl i) = (P.erase i).disjSum Q := by
          ext y; cases y <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
        rw [her, sum_disjSum_signedPieceSuper, signedPieceSub, sub_neg_eq_add] at hx
        exact hx
      · right
        refine ⟨j₀, hj₀Q, ?_⟩
        have her : (P.disjSum Q).erase (Sum.inr j₀) = P.disjSum (Q.erase j₀) := by
          ext y; cases y <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
        rw [her, sum_disjSum_signedPieceSuper, signedPieceSub, sub_neg_eq_add,
          Set.singleton_zero, zero_add] at hx
        exact hx
    · rintro (⟨i, hiP, hx⟩ | ⟨j₀, hj₀Q, hx⟩)
      · left
        refine ⟨i, hiP, ?_⟩
        have her : (P.disjSum Q).erase (Sum.inl i) = (P.erase i).disjSum Q := by
          ext y; cases y <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
        rw [her, sum_disjSum_signedPieceSuper, signedPieceSub, sub_neg_eq_add]
        exact hx
      · right
        refine ⟨j₀, hj₀Q, ?_⟩
        have her : (P.disjSum Q).erase (Sum.inr j₀) = P.disjSum (Q.erase j₀) := by
          ext y; cases y <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
        rw [her, sum_disjSum_signedPieceSuper, signedPieceSub, sub_neg_eq_add,
          Set.singleton_zero, zero_add]
        exact hx
  rwa [hunion] at hsup

/-- Strict-sign active-set quasidifferential representation when
`0 < maxDeviation (leakyRelu α) T f W`, rewriting `posActiveSet` and `negActiveSet` in terms of
`posActiveStrictSet` and `negActiveStrictSet`. -/
theorem hasQuasidifferentialAt_maxDeviation_leakyRelu_of_pos {N d : ℕ} (hN : 0 < N) (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1)))
    (hpos : 0 < maxDeviation (leakyRelu α) T f W) :
    Optimization.HasQuasidifferentialAt Set.univ (maxDeviation (leakyRelu α) T f) W
      (convexHull ℝ
        ((⋃ i ∈ posActiveStrictSet (leakyRelu α) T f W,
            (leakySubgradSet α W (T i) +
              ∑ j ∈ negActiveStrictSet (leakyRelu α) T f W, leakySubgradSet α W (T j))) ∪
          (⋃ j₀ ∈ negActiveStrictSet (leakyRelu α) T f W,
            ∑ j ∈ (negActiveStrictSet (leakyRelu α) T f W).erase j₀,
              leakySubgradSet α W (T j))))
      (-∑ j ∈ negActiveStrictSet (leakyRelu α) T f W, leakySubgradSet α W (T j)) := by
  rw [← posActiveSet_eq_posActiveStrictSet_of_pos (leakyRelu α) T f W hpos,
    ← negActiveSet_eq_negActiveStrictSet_of_pos (leakyRelu α) T f W hpos]
  exact hasQuasidifferentialAt_maxDeviation_leakyRelu hN α T f W

end MinimaxLeaky

/-! ### Necessary and Sufficient Inf-Stationarity Condition (Theorem 5.2) -/

/-- Inf-stationarity characterization for Leaky ReLU uniform approximation when `0 < N` and
`0 < α`: `W` is inf-stationary if and only if `0` lies in the convex hull of
`{augFeature (T i) | i ∈ posActiveSet} ∪ {-augFeature (T j) | j ∈ negActiveSet}`. -/
theorem isInfStationaryAt_maxDeviation_leakyRelu_iff_zero_mem_cone_hull {N d : ℕ}
    (hN : 0 < N) {α : ℝ} (hα : 0 < α) (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f) W ↔
      (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
        convexHull ℝ
          (((fun i ↦ augFeature (T i)) '' (posActiveSet (leakyRelu α) T f W : Set (Fin N))) ∪
            ((fun j ↦ -augFeature (T j)) '' (negActiveSet (leakyRelu α) T f W : Set (Fin N)))) := by
  have hq := hasQuasidifferentialAt_maxDeviation_leakyRelu hN α T f W
  set P := posActiveSet (leakyRelu α) T f W
  set Q := negActiveSet (leakyRelu α) T f W
  set E : Fin N → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦ augFeature (T k)
  set S : Fin N → Set (EuclideanSpace ℝ (Fin (d + 1))) := fun k ↦ leakySubgradSet α W (T k)
  set G : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    ((fun i ↦ E i) '' (P : Set (Fin N))) ∪ ((fun j ↦ -E j) '' (Q : Set (Fin N)))
  rw [hq.isInfStationaryAt_iff, neg_neg]
  constructor
  · intro hsub
    have hex_ν : ∀ j : Fin N, ∃ νj ∈ S j, ∀ y ∈ S j, y 0 ≤ νj 0 := by
      intro j
      exact (isCompact_leakySubgradSet α W (T j)).exists_isMaxOn
        (leakySubgradSet_nonempty α W (T j))
        ((PiLp.continuous_apply 2 _ 0).continuousOn)
    choose ν hν_mem hν_max using hex_ν
    have hex_sν : ∀ j : Fin N, ∃ s : ℝ, 0 < s ∧ ν j = s • E j :=
      fun j ↦ exists_pos_smul_augFeature_of_mem_leakySubgradSet hα (hν_mem j)
    choose sν hsν_pos hsν_eq using hex_sν
    have hsν_le : ∀ (j : Fin N) {y : EuclideanSpace ℝ (Fin (d + 1))},
        y ∈ S j → ∃ sy : ℝ, 0 < sy ∧ sy ≤ sν j ∧ y = sy • E j := by
      intro j y hy
      obtain ⟨sy, hsy_pos, rfl⟩ := exists_pos_smul_augFeature_of_mem_leakySubgradSet hα hy
      refine ⟨sy, hsy_pos, ?_, rfl⟩
      have h0 := hν_max j (sy • E j) hy
      rw [hsν_eq j] at h0
      simpa [E, PiLp.smul_apply, augFeature_zero] using h0
    set v : EuclideanSpace ℝ (Fin (d + 1)) := ∑ j ∈ Q, ν j
    have hv_sum : v ∈ ∑ j ∈ Q, S j :=
      (mem_finset_sum_set_iff Q S v).2 ⟨ν, fun j _ ↦ hν_mem j, rfl⟩
    have hvU := hsub hv_sum
    set AB : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      (⋃ i ∈ P, (S i + ∑ j ∈ Q, S j)) ∪ (⋃ j₀ ∈ Q, ∑ j ∈ Q.erase j₀, S j)
    let ConePos : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      {x | ∃ (a b : Fin N → ℝ),
        (∀ i ∈ P, 0 ≤ a i) ∧ (∀ j ∈ Q, 0 ≤ b j) ∧
        0 < (∑ i ∈ P, a i + ∑ j ∈ Q, b j) ∧
        x = ∑ i ∈ P, a i • E i + ∑ j ∈ Q, b j • (-E j)}
    have hCone_conv : Convex ℝ ConePos := by
      rintro x₁ ⟨a₁, b₁, ha₁, hb₁, hK₁, rfl⟩ x₂ ⟨a₂, b₂, ha₂, hb₂, hK₂, rfl⟩ θ₁ θ₂ hθ₁ hθ₂ hθ
      refine ⟨fun i ↦ θ₁ * a₁ i + θ₂ * a₂ i, fun j ↦ θ₁ * b₁ j + θ₂ * b₂ j, ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact add_nonneg (mul_nonneg hθ₁ (ha₁ i hi)) (mul_nonneg hθ₂ (ha₂ i hi))
      · intro j hj
        exact add_nonneg (mul_nonneg hθ₁ (hb₁ j hj)) (mul_nonneg hθ₂ (hb₂ j hj))
      · have hsum_eq : (∑ i ∈ P, (θ₁ * a₁ i + θ₂ * a₂ i)) +
            (∑ j ∈ Q, (θ₁ * b₁ j + θ₂ * b₂ j)) =
            θ₁ * (∑ i ∈ P, a₁ i + ∑ j ∈ Q, b₁ j) +
            θ₂ * (∑ i ∈ P, a₂ i + ∑ j ∈ Q, b₂ j) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        rw [hsum_eq]
        rcases eq_or_lt_of_le hθ₁ with rfl | hθ₁_pos
        · simp only [zero_mul, zero_add] at hθ ⊢
          rw [hθ, one_mul]
          exact hK₂
        · exact add_pos_of_pos_of_nonneg (mul_pos hθ₁_pos hK₁) (mul_nonneg hθ₂ hK₂.le)
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
        abel
    have hAB_sub : ((fun u ↦ u - v) '' AB) ⊆ ConePos := by
      rintro _ ⟨u, hu, rfl⟩
      rcases hu with huA | huB
      · simp only [Set.mem_iUnion, exists_prop] at huA
        obtain ⟨i₀, hi₀P, μ, hμ, w, hw, rfl⟩ := huA
        obtain ⟨s₀, hs₀, rfl⟩ := exists_pos_smul_augFeature_of_mem_leakySubgradSet hα hμ
        obtain ⟨c, hc_mem, rfl⟩ := (mem_finset_sum_set_iff Q S w).1 hw
        choose sc hsc_pos hsc_le hsc_eq using fun j (hj : j ∈ Q) ↦ hsν_le j (hc_mem j hj)
        let sc' : Fin N → ℝ := fun j ↦ if hj : j ∈ Q then sc j hj else 0
        let a : Fin N → ℝ := fun i ↦ if i = i₀ then s₀ else 0
        let b : Fin N → ℝ := fun j ↦ sν j - sc' j
        refine ⟨a, b, ?_, ?_, ?_, ?_⟩
        · intro i _
          simp only [a]
          split_ifs
          · exact hs₀.le
          · exact le_rfl
        · intro j hj
          simp only [b, sc', dite_eq_left_of_eq_true (eq_true hj)]
          linarith [hsc_le j hj]
        · have ha_sum : ∑ i ∈ P, a i = s₀ := by
            simp [a, Finset.sum_ite_eq', hi₀P]
          have hb_nonneg : 0 ≤ ∑ j ∈ Q, b j := Finset.sum_nonneg fun j hj ↦ by
            simp only [b, sc', dite_eq_left_of_eq_true (eq_true hj)]
            linarith [hsc_le j hj]
          linarith
        · have ha_vec : ∑ i ∈ P, a i • E i = s₀ • E i₀ := by
            simp [a, Finset.sum_ite_eq', hi₀P]
          have hb_vec : ∑ j ∈ Q, b j • (-E j) =
              (∑ j ∈ Q, c j) - ∑ j ∈ Q, ν j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [b, sc', dite_eq_left_of_eq_true (eq_true hj), hsc_eq j hj, hsν_eq j,
              smul_neg, sub_smul]
            abel
          rw [ha_vec, hb_vec]
          dsimp only [v]
          abel
      · simp only [Set.mem_iUnion, exists_prop] at huB
        obtain ⟨j₀, hj₀Q, hu⟩ := huB
        obtain ⟨c, hc_mem, rfl⟩ := (mem_finset_sum_set_iff (Q.erase j₀) S u).1 hu
        choose sc hsc_pos hsc_le hsc_eq using
          fun j (hj : j ∈ Q.erase j₀) ↦ hsν_le j (hc_mem j hj)
        let sc' : Fin N → ℝ := fun j ↦ if hj : j ∈ Q.erase j₀ then sc j hj else 0
        let b : Fin N → ℝ := fun j ↦ if j = j₀ then sν j₀ else sν j - sc' j
        refine ⟨fun _ ↦ 0, b, fun _ _ ↦ le_rfl, ?_, ?_, ?_⟩
        · intro j hj
          simp only [b]
          split_ifs with hjj₀
          · exact (hsν_pos j₀).le
          · simp only [sc', dite_eq_left_of_eq_true (eq_true (Finset.mem_erase.2 ⟨hjj₀, hj⟩))]
            linarith [hsc_le j (Finset.mem_erase.2 ⟨hjj₀, hj⟩)]
        · have ha_sum : ∑ i ∈ P, (0 : ℝ) = 0 := Finset.sum_const_zero
          have hb_pos : 0 < ∑ j ∈ Q, b j := by
            refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨j₀, hj₀Q, ?_⟩
            · simp only [b]
              split_ifs with hjj₀
              · exact (hsν_pos j₀).le
              · simp only [sc', dite_eq_left_of_eq_true (eq_true (Finset.mem_erase.2 ⟨hjj₀, hj⟩))]
                linarith [hsc_le j (Finset.mem_erase.2 ⟨hjj₀, hj⟩)]
            · simp [b, hsν_pos j₀]
          linarith
        · have ha_vec : ∑ i ∈ P, (0 : ℝ) • E i = 0 := by simp
          rw [ha_vec, zero_add]
          dsimp only [v]
          rw [← Finset.add_sum_erase Q ν hj₀Q, ← Finset.add_sum_erase Q (fun j ↦ b j • (-E j)) hj₀Q]
          have hb_j₀ : b j₀ • (-E j₀) = -ν j₀ := by
            simp [b, hsν_eq j₀, smul_neg]
          rw [hb_j₀]
          have her_eq : ∑ j ∈ Q.erase j₀, b j • (-E j) =
              (∑ j ∈ Q.erase j₀, c j) - ∑ j ∈ Q.erase j₀, ν j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            obtain ⟨hjj₀, _⟩ := Finset.mem_erase.1 hj
            simp only [b, hjj₀, ↓reduceIte, sc', dite_eq_left_of_eq_true (eq_true hj),
              hsc_eq j hj, hsν_eq j, smul_neg, sub_smul]
            abel
          rw [her_eq]
          abel
    have hzero_hull : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
        convexHull ℝ ((fun u ↦ u - v) '' AB) := by
      let fshift : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
        AffineMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))) - AffineMap.const ℝ _ v
      have hfshift_apply : ∀ u : EuclideanSpace ℝ (Fin (d + 1)), fshift u = u - v := fun _ ↦ rfl
      have htrans := AffineMap.image_convexHull fshift AB
      simp only [hfshift_apply] at htrans
      rw [← htrans]
      exact ⟨v, hvU, sub_self v⟩
    obtain ⟨a, b, ha, hb, hK, hcomb0⟩ := convexHull_min hAB_sub hCone_conv hzero_hull
    set K : ℝ := ∑ i ∈ P, a i + ∑ j ∈ Q, b j
    let sPQ : Finset (Fin N ⊕ Fin N) := P.disjSum Q
    let w : Fin N ⊕ Fin N → ℝ := Sum.elim (fun i ↦ a i / K) (fun j ↦ b j / K)
    let z : Fin N ⊕ Fin N → EuclideanSpace ℝ (Fin (d + 1)) := Sum.elim E (fun j ↦ -E j)
    have hw_nonneg : ∀ idx ∈ sPQ, 0 ≤ w idx := by
      intro idx hidx
      cases idx with
      | inl i =>
        rw [Finset.inl_mem_disjSum] at hidx
        exact div_nonneg (ha i hidx) hK.le
      | inr j =>
        rw [Finset.inr_mem_disjSum] at hidx
        exact div_nonneg (hb j hidx) hK.le
    have hw_sum : ∑ idx ∈ sPQ, w idx = 1 := by
      dsimp only [sPQ, w]
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.sum_div, ← add_div]
      exact div_self hK.ne'
    have hz_mem : ∀ idx ∈ sPQ, z idx ∈ convexHull ℝ G := by
      intro idx hidx
      refine subset_convexHull ℝ G ?_
      cases idx with
      | inl i =>
        rw [Finset.inl_mem_disjSum] at hidx
        exact Or.inl ⟨i, hidx, rfl⟩
      | inr j =>
        rw [Finset.inr_mem_disjSum] at hidx
        exact Or.inr ⟨j, hidx, rfl⟩
    have hsum_zero : ∑ idx ∈ sPQ, w idx • z idx = 0 := by
      dsimp only [sPQ, w, z]
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr, div_eq_inv_mul, mul_smul, ← Finset.smul_sum,
        ← smul_add]
      rw [← hcomb0, smul_zero]
    rw [← hsum_zero]
    exact (convex_convexHull ℝ G).sum_mem hw_nonneg hw_sum hz_mem
  · intro h0
    nth_rw 1 [← neg_neg (Q.sum S)]
    rw [Optimization.hasQuasidifferentialAt_neg_super_subset_sub_iff_dirSup_add_dirInf hq]
    intro g
    have hex_z : ∃ z ∈ G, 0 ≤ ⟪z, g⟫ := by
      by_contra hall
      push Not at hall
      let Hneg : Set (EuclideanSpace ℝ (Fin (d + 1))) := {y | ⟪y, g⟫ < 0}
      have hH_conv : Convex ℝ Hneg := by
        intro x hx y hy a b ha hb hab
        change ⟪a • x + b • y, g⟫ < 0
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_mul, zero_add] at hab ⊢
          rw [hab, one_mul]
          exact hy
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha_pos hx)
            (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
      have h0H : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ Hneg :=
        convexHull_min (fun z hz ↦ hall z hz) hH_conv h0
      change ⟪(0 : EuclideanSpace ℝ (Fin (d + 1))), g⟫ < 0 at h0H
      rw [inner_zero_left] at h0H
      exact lt_irrefl 0 h0H
    obtain ⟨z, hzG, hzg⟩ := hex_z
    obtain ⟨vmin, hvminV, hvmin_eq, _⟩ :=
      Optimization.exists_mem_inner_eq_dirInf hq.super_nonempty hq.isCompact_super g
    rw [← hvmin_eq]
    have hvmin_neg : -vmin ∈ ∑ j ∈ Q, S j := hvminV
    rcases hzG with ⟨i₀, hi₀P, rfl⟩ | ⟨j₀, hj₀Q, rfl⟩
    · obtain ⟨μ₀, hμ₀⟩ := leakySubgradSet_nonempty α W (T i₀)
      obtain ⟨s₀, hs₀, rfl⟩ := exists_pos_smul_augFeature_of_mem_leakySubgradSet hα hμ₀
      have hu_mem : s₀ • E i₀ + (-vmin) ∈
          convexHull ℝ
            ((⋃ i ∈ P, (S i + ∑ j ∈ Q, S j)) ∪ (⋃ j₀ ∈ Q, ∑ j ∈ Q.erase j₀, S j)) := by
        refine subset_convexHull ℝ _ (Or.inl ?_)
        rw [Set.mem_iUnion₂]
        exact ⟨i₀, hi₀P, Set.add_mem_add hμ₀ hvmin_neg⟩
      have hu_le : ⟪s₀ • E i₀ + (-vmin), g⟫ ≤
          Optimization.dirSup
            (convexHull ℝ
              ((⋃ i ∈ P, (S i + ∑ j ∈ Q, S j)) ∪ (⋃ j₀ ∈ Q, ∑ j ∈ Q.erase j₀, S j))) g :=
        le_csSup ((hq.isCompact_sub.image (continuous_id.inner continuous_const)).bddAbove)
          ⟨_, hu_mem, rfl⟩
      rw [inner_add_left, inner_neg_left, real_inner_smul_left] at hu_le
      have hpos_term : 0 ≤ s₀ * ⟪E i₀, g⟫ := mul_nonneg hs₀.le hzg
      linarith
    · obtain ⟨c, hc_mem, hc_eq⟩ := (mem_finset_sum_set_iff Q S (-vmin)).1 hvmin_neg
      set u : EuclideanSpace ℝ (Fin (d + 1)) := ∑ j ∈ Q.erase j₀, c j
      have hu_mem : u ∈
          convexHull ℝ
            ((⋃ i ∈ P, (S i + ∑ j ∈ Q, S j)) ∪ (⋃ j₀ ∈ Q, ∑ j ∈ Q.erase j₀, S j)) := by
        refine subset_convexHull ℝ _ (Or.inr ?_)
        rw [Set.mem_iUnion₂]
        refine ⟨j₀, hj₀Q, (mem_finset_sum_set_iff (Q.erase j₀) S u).2 ?_⟩
        exact ⟨c, fun j hj ↦ hc_mem j (Finset.mem_of_mem_erase hj), rfl⟩
      have hu_le : ⟪u, g⟫ ≤
          Optimization.dirSup
            (convexHull ℝ
              ((⋃ i ∈ P, (S i + ∑ j ∈ Q, S j)) ∪ (⋃ j₀ ∈ Q, ∑ j ∈ Q.erase j₀, S j))) g :=
        le_csSup ((hq.isCompact_sub.image (continuous_id.inner continuous_const)).bddAbove)
          ⟨u, hu_mem, rfl⟩
      obtain ⟨s₀, hs₀, hcj₀⟩ :=
        exists_pos_smul_augFeature_of_mem_leakySubgradSet hα (hc_mem j₀ hj₀Q)
      have hv_split : -vmin = c j₀ + u := by
        rw [← hc_eq, ← Finset.add_sum_erase Q c hj₀Q]
      have hinner_split : -⟪vmin, g⟫ = ⟪c j₀, g⟫ + ⟪u, g⟫ := by
        rw [← inner_neg_left, hv_split, inner_add_left]
      have hcj₀_nonpos : ⟪c j₀, g⟫ ≤ 0 := by
        rw [hcj₀, real_inner_smul_left]
        rw [inner_neg_left] at hzg
        nlinarith
      linarith

/-- **Theorem 5.2** (active-set equivalence of inf-stationarity for Leaky ReLU uniform
approximation): for `0 < N` and `0 < α`, if `W₁` and `W₂` have identical signed active index sets
`posActiveSet` and `negActiveSet` for targets `f₁` and `f₂`, then `W₁` is inf-stationary for
`f₁` if and only if `W₂` is inf-stationary for `f₂`. -/
theorem thm_leakyReLU {N d : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f₁ f₂ : Fin N → ℝ)
    (W₁ W₂ : EuclideanSpace ℝ (Fin (d + 1)))
    (hpos_eq : posActiveSet (leakyRelu α) T f₁ W₁ = posActiveSet (leakyRelu α) T f₂ W₂)
    (hneg_eq : negActiveSet (leakyRelu α) T f₁ W₁ = negActiveSet (leakyRelu α) T f₂ W₂) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₁) W₁ ↔
      Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₂) W₂ := by
  rw [isInfStationaryAt_maxDeviation_leakyRelu_iff_zero_mem_cone_hull hN hα T f₁ W₁,
    isInfStationaryAt_maxDeviation_leakyRelu_iff_zero_mem_cone_hull hN hα T f₂ W₂,
    hpos_eq, hneg_eq]

/-- Strict-sign active-set specialization of `thm_leakyReLU` when both maximal deviations are
strictly positive (`0 < maxDeviation`), where `posActiveSet` and `negActiveSet` coincide with
`posActiveStrictSet` and `negActiveStrictSet`. -/
theorem thm_leakyReLU_of_pos_maxDeviation {N d : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f₁ f₂ : Fin N → ℝ)
    (W₁ W₂ : EuclideanSpace ℝ (Fin (d + 1)))
    (hpos₁ : 0 < maxDeviation (leakyRelu α) T f₁ W₁)
    (hpos₂ : 0 < maxDeviation (leakyRelu α) T f₂ W₂)
    (hpos_eq : posActiveStrictSet (leakyRelu α) T f₁ W₁ =
      posActiveStrictSet (leakyRelu α) T f₂ W₂)
    (hneg_eq : negActiveStrictSet (leakyRelu α) T f₁ W₁ =
      negActiveStrictSet (leakyRelu α) T f₂ W₂) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₁) W₁ ↔
      Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₂) W₂ := by
  refine thm_leakyReLU hN hα T f₁ f₂ W₁ W₂ ?_ ?_
  · rwa [posActiveSet_eq_posActiveStrictSet_of_pos _ _ _ _ hpos₁,
      posActiveSet_eq_posActiveStrictSet_of_pos _ _ _ _ hpos₂]
  · rwa [negActiveSet_eq_negActiveStrictSet_of_pos _ _ _ _ hpos₁,
      negActiveSet_eq_negActiveStrictSet_of_pos _ _ _ _ hpos₂]

/-- Same-weights active-set invariance of inf-stationarity for ANY `α : ℝ` (including `α ≤ 0` and
`maxDeviation = 0`): when `f₁` and `f₂` share the same `posActiveSet` and `negActiveSet` at `W`,
`W` is inf-stationary for `f₁` if and only if `W` is inf-stationary for `f₂`. -/
theorem thm_leakyReLU_same_weights {N d : ℕ} (hN : 0 < N) (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f₁ f₂ : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1)))
    (hpos_eq : posActiveSet (leakyRelu α) T f₁ W = posActiveSet (leakyRelu α) T f₂ W)
    (hneg_eq : negActiveSet (leakyRelu α) T f₁ W = negActiveSet (leakyRelu α) T f₂ W) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₁) W ↔
      Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₂) W := by
  have hq₁ := hasQuasidifferentialAt_maxDeviation_leakyRelu hN α T f₁ W
  have hq₂ := hasQuasidifferentialAt_maxDeviation_leakyRelu hN α T f₂ W
  rw [hq₁.isInfStationaryAt_iff, hq₂.isInfStationaryAt_iff, hpos_eq, hneg_eq]

/-! ### Bisection Method and Step-by-Step Procedure (Appendix & Corollary 5.1) -/

/-- Sublevel feasibility predicate `∃ W, maxDeviation σ T f W ≤ L` for the bisection method. -/
def bisectionFeasible {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (L : ℝ) : Prop :=
  ∃ W : EuclideanSpace ℝ (Fin (d + 1)), maxDeviation σ T f W ≤ L

/-- Definitional unfolding of `bisectionFeasible`. -/
theorem bisectionFeasible_def {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (L : ℝ) :
    bisectionFeasible σ T f L =
      ∃ W : EuclideanSpace ℝ (Fin (d + 1)), maxDeviation σ T f W ≤ L := by
  unfold bisectionFeasible; rfl

/-- Logical characterization of `bisectionFeasible`. -/
@[simp, grind =]
theorem bisectionFeasible_iff {N d : ℕ} {σ : ℝ → ℝ} {T : Fin N → EuclideanSpace ℝ (Fin d)}
    {f : Fin N → ℝ} {L : ℝ} :
    bisectionFeasible σ T f L ↔
      ∃ W : EuclideanSpace ℝ (Fin (d + 1)), maxDeviation σ T f W ≤ L :=
  Iff.rfl

/-- Monotonicity of `bisectionFeasible` in the tolerance bound `L`. -/
theorem bisectionFeasible.mono {N d : ℕ} {σ : ℝ → ℝ} {T : Fin N → EuclideanSpace ℝ (Fin d)}
    {f : Fin N → ℝ} {L₁ L₂ : ℝ} (h : bisectionFeasible σ T f L₁) (hL : L₁ ≤ L₂) :
    bisectionFeasible σ T f L₂ :=
  let ⟨W, hW⟩ := h; ⟨W, hW.trans hL⟩

/-- Order isomorphism `ℝ ≃o ℝ` induced by `leakyRelu α` when `0 < α`. -/
noncomputable def leakyReluOrderIso {α : ℝ} (hα : 0 < α) : ℝ ≃o ℝ where
  toFun := leakyRelu α
  invFun y := min (y / α) y
  left_inv x := by
    simp only [leakyRelu_apply]
    rcases le_or_gt 0 x with hx | hx
    · rcases le_total α 1 with hα1 | h1α
      · have hax : α * x ≤ x := by nlinarith
        rw [max_eq_right hax]
        have hx_div : x ≤ x / α := (le_div_iff₀ hα).2 (by nlinarith)
        exact min_eq_right hx_div
      · have hax : x ≤ α * x := by nlinarith
        rw [max_eq_left hax, mul_div_cancel_left₀ x hα.ne']
        exact min_eq_left hax
    · rcases le_total α 1 with hα1 | h1α
      · have hax : x ≤ α * x := by nlinarith
        rw [max_eq_left hax, mul_div_cancel_left₀ x hα.ne']
        exact min_eq_left hax
      · have hax : α * x ≤ x := by nlinarith
        rw [max_eq_right hax]
        have hx_div : x ≤ x / α := (le_div_iff₀ hα).2 (by rw [mul_comm]; exact hax)
        exact min_eq_right hx_div
  right_inv y := by
    simp only [leakyRelu_apply]
    rcases le_total (y / α) y with hyα | hyα
    · rw [min_eq_left hyα, mul_div_cancel₀ y hα.ne']
      exact max_eq_left hyα
    · rw [min_eq_right hyα]
      have hmul : α * y ≤ y := by linarith [(le_div_iff₀ hα).1 hyα]
      exact max_eq_right hmul
  map_rel_iff' := (strictMono_leakyRelu hα).le_iff_le

/-- Forward evaluation of `leakyReluOrderIso`. -/
@[simp]
theorem leakyReluOrderIso_apply {α : ℝ} (hα : 0 < α) (x : ℝ) :
    leakyReluOrderIso hα x = leakyRelu α x := by
  unfold leakyReluOrderIso; rfl

/-- Inverse evaluation of `leakyReluOrderIso`. -/
@[simp]
theorem leakyReluOrderIso_symm_apply {α : ℝ} (hα : 0 < α) (y : ℝ) :
    (leakyReluOrderIso hα).symm y = min (y / α) y := by
  unfold leakyReluOrderIso; rfl

/-- General linear feasibility reformulation of `bisectionFeasible` (`main.tex:455-458`) for any
strictly increasing activation `σ : ℝ → ℝ` whenever the shifted targets `f j - L` and `f j + L`
lie in `Set.range σ` (e.g. for any unbounded strictly increasing `σ`, or for bounded sigmoids once
`f j ± L` enter the range of `σ`). -/
theorem bisectionFeasible_iff_inv_bounds_of_strictMono {N d : ℕ} {σ : ℝ → ℝ}
    (hσ : StrictMono σ) (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hrange : ∀ j : Fin N, f j - L ∈ Set.range σ ∧ f j + L ∈ Set.range σ) :
    bisectionFeasible σ T f L ↔
      ∃ W : EuclideanSpace ℝ (Fin (d + 1)),
        ∀ j : Fin N,
          Function.invFun σ (f j - L) ≤ ⟪W, augFeature (T j)⟫ ∧
            ⟪W, augFeature (T j)⟫ ≤ Function.invFun σ (f j + L) := by
  classical
  rw [bisectionFeasible_iff]
  refine exists_congr fun W ↦ ?_
  rw [maxDeviation_le_iff σ T f W hL]
  refine forall_congr' fun j ↦ ?_
  rw [deviation_apply, abs_le]
  have hlow : σ (Function.invFun σ (f j - L)) = f j - L :=
    Function.invFun_eq (hrange j).1
  have hhigh : σ (Function.invFun σ (f j + L)) = f j + L :=
    Function.invFun_eq (hrange j).2
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hσ.le_iff_le.1 ?_, hσ.le_iff_le.1 ?_⟩
    · rw [hlow]; linarith
    · rw [hhigh]; linarith
  · rintro ⟨h1, h2⟩
    have h1' : f j - L ≤ σ ⟪W, augFeature (T j)⟫ := by
      rw [← hlow]; exact hσ.monotone h1
    have h2' : σ ⟪W, augFeature (T j)⟫ ≤ f j + L := by
      rw [← hhigh]; exact hσ.monotone h2
    exact ⟨by linarith, by linarith⟩

/-- Unconditional linear feasibility reformulation of `bisectionFeasible` for ANY continuous
strictly increasing activation `σ : ℝ → ℝ` (covering both unbounded activations such as Leaky ReLU
and bounded smooth activations such as sigmoids from Section 4): feasibility holds if and only if
every target interval `[f j - L, f j + L]` meets `Set.range σ` (no shifted lower bound exceeds
`range σ` and no shifted upper bound falls below `range σ`) and there exists `W` satisfying all
active linear inequalities `σ⁻¹(f j - L) ≤ ⟪W, augFeature (T j)⟫` and
`⟪W, augFeature (T j)⟫ ≤ σ⁻¹(f j + L)` for bounds lying in `Set.range σ`. -/
theorem bisectionFeasible_iff_linear_bounds_of_strictMono_continuous {N d : ℕ} {σ : ℝ → ℝ}
    (hσ : StrictMono σ) (hcont : Continuous σ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    bisectionFeasible σ T f L ↔
      (∀ j : Fin N, (∃ x : ℝ, f j - L ≤ σ x) ∧ (∃ x : ℝ, σ x ≤ f j + L)) ∧
      ∃ W : EuclideanSpace ℝ (Fin (d + 1)),
        ∀ j : Fin N,
          (f j - L ∈ Set.range σ → Function.invFun σ (f j - L) ≤ ⟪W, augFeature (T j)⟫) ∧
            (f j + L ∈ Set.range σ →
              ⟪W, augFeature (T j)⟫ ≤ Function.invFun σ (f j + L)) := by
  classical
  rw [bisectionFeasible_iff]
  constructor
  · rintro ⟨W, hW⟩
    rw [maxDeviation_le_iff σ T f W hL] at hW
    refine ⟨fun j ↦ ?_, W, fun j ↦ ?_⟩
    · have hj := abs_le.1 (hW j)
      rw [deviation_apply] at hj
      exact ⟨⟨⟪W, augFeature (T j)⟫, by linarith⟩, ⟨⟪W, augFeature (T j)⟫, by linarith⟩⟩
    · have hj := abs_le.1 (hW j)
      rw [deviation_apply] at hj
      refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
      · have hlow : σ (Function.invFun σ (f j - L)) = f j - L := Function.invFun_eq hmem
        exact hσ.le_iff_le.1 (by rw [hlow]; linarith)
      · have hhigh : σ (Function.invFun σ (f j + L)) = f j + L := Function.invFun_eq hmem
        exact hσ.le_iff_le.1 (by rw [hhigh]; linarith)
  · rintro ⟨hrange_ok, W, hW⟩
    refine ⟨W, (maxDeviation_le_iff σ T f W hL).2 fun j ↦ ?_⟩
    rw [deviation_apply, abs_le]
    set z : ℝ := ⟪W, augFeature (T j)⟫
    have hlower : f j - L ≤ σ z := by
      by_cases hmem : f j - L ∈ Set.range σ
      · rw [← Function.invFun_eq hmem]
        exact hσ.monotone ((hW j).1 hmem)
      · obtain ⟨x, hx⟩ := (hrange_ok j).1
        by_contra hlt
        push Not at hlt
        rcases le_total z x with hzx | hxz
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hzx hcont.continuousOn ⟨hlt.le, hx⟩
          exact hmem ⟨c, hc⟩
        · have hx_lt : σ x ≤ σ z := hσ.monotone hxz
          linarith
    have hupper : σ z ≤ f j + L := by
      by_cases hmem : f j + L ∈ Set.range σ
      · rw [← Function.invFun_eq hmem]
        exact hσ.monotone ((hW j).2 hmem)
      · obtain ⟨x, hx⟩ := (hrange_ok j).2
        by_contra hlt
        push Not at hlt
        rcases le_total x z with hxz | hzx
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hxz hcont.continuousOn ⟨hx, hlt.le⟩
          exact hmem ⟨c, hc⟩
        · have hz_le : σ z ≤ σ x := hσ.monotone hzx
          linarith
    exact ⟨by linarith, by linarith⟩

/-- Linear feasibility reformulation of `bisectionFeasible` for any order-isomorphic activation
`σ : ℝ ≃o ℝ` and `0 ≤ L`: `maxDeviation σ T f W ≤ L` holds if and only if
`σ.symm (f j - L) ≤ ⟪W, augFeature (T j)⟫ ≤ σ.symm (f j + L)` for every `j : Fin N`. -/
theorem bisectionFeasible_iff_inv_bounds {N d : ℕ} (σ : ℝ ≃o ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    bisectionFeasible σ T f L ↔
      ∃ W : EuclideanSpace ℝ (Fin (d + 1)),
        ∀ j : Fin N,
          σ.symm (f j - L) ≤ ⟪W, augFeature (T j)⟫ ∧
            ⟪W, augFeature (T j)⟫ ≤ σ.symm (f j + L) := by
  rw [bisectionFeasible_iff]
  refine exists_congr fun W ↦ ?_
  rw [maxDeviation_le_iff σ T f W hL]
  refine forall_congr' fun j ↦ ?_
  rw [deviation_apply, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨σ.symm_apply_le.2 (by linarith), σ.le_symm_apply.2 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have h1' := σ.symm_apply_le.1 h1
    have h2' := σ.le_symm_apply.1 h2
    exact ⟨by linarith, by linarith⟩

/-- Recursive bisection bracket sequence `(l_k, u_k)` starting at `(0, maxDeviation σ T f 0)` and
halving via midpoint feasibility tests `bisectionFeasible σ T f ((l_k + u_k) / 2)`. -/
noncomputable def bisectionBracket {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, maxDeviation σ T f 0)
  | k + 1 => by
    classical
    let prev := bisectionBracket σ T f k
    let mid := (prev.1 + prev.2) / 2
    exact if bisectionFeasible σ T f mid then (prev.1, mid) else (mid, prev.2)

/-- Base case of `bisectionBracket`. -/
@[simp, grind =]
theorem bisectionBracket_zero {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) :
    bisectionBracket σ T f 0 = (0, maxDeviation σ T f 0) := by
  rw [bisectionBracket]

/-- Recursive step of `bisectionBracket`. -/
theorem bisectionBracket_succ {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (k : ℕ) :
    bisectionBracket σ T f (k + 1) =
      let prev := bisectionBracket σ T f k
      let mid := (prev.1 + prev.2) / 2
      @ite _ (bisectionFeasible σ T f mid) (Classical.propDecidable _)
        (prev.1, mid) (mid, prev.2) := by
  rw [bisectionBracket]

/-- The bisection bracket satisfies `l_k ≤ u_k` at every iteration `k : ℕ`. -/
theorem bisectionBracket_le {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (k : ℕ) :
    (bisectionBracket σ T f k).1 ≤ (bisectionBracket σ T f k).2 := by
  induction k with
  | zero =>
    rw [bisectionBracket_zero]
    exact maxDeviation_nonneg σ T f 0
  | succ k ih =>
    rw [bisectionBracket_succ]
    dsimp only
    split_ifs <;> linarith

/-- The upper endpoint `u_k` of `bisectionBracket` is feasible at every iteration `k : ℕ`. -/
theorem bisectionBracket_upper_feasible {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) (k : ℕ) :
    bisectionFeasible σ T f (bisectionBracket σ T f k).2 := by
  induction k with
  | zero =>
    rw [bisectionBracket_zero]
    exact ⟨0, le_rfl⟩
  | succ k ih =>
    rw [bisectionBracket_succ]
    dsimp only
    split_ifs with hfeas
    · exact hfeas
    · exact ih

/-- Every `L < l_k` strictly below the lower endpoint of `bisectionBracket` is infeasible. -/
theorem bisectionBracket_lower_infeasible {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) (k : ℕ) {L : ℝ}
    (hL : L < (bisectionBracket σ T f k).1) :
    ¬bisectionFeasible σ T f L := by
  induction k with
  | zero =>
    rw [bisectionBracket_zero] at hL
    rintro ⟨W, hW⟩
    linarith [maxDeviation_nonneg σ T f W]
  | succ k ih =>
    rw [bisectionBracket_succ] at hL
    dsimp only at hL
    split_ifs at hL with hfeas
    · exact ih hL
    · intro hL_feas
      exact hfeas (hL_feas.mono hL.le)

/-- Linear convergence of the bisection bracket width:
`(bisectionBracket σ T f k).2 - (bisectionBracket σ T f k).1 = maxDeviation σ T f 0 / 2 ^ k`. -/
theorem bisectionBracket_width {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (k : ℕ) :
    (bisectionBracket σ T f k).2 - (bisectionBracket σ T f k).1 =
      maxDeviation σ T f 0 / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bisectionBracket_succ]
    dsimp only
    split_ifs
    · calc ((bisectionBracket σ T f k).1 + (bisectionBracket σ T f k).2) / 2 -
            (bisectionBracket σ T f k).1
          = ((bisectionBracket σ T f k).2 - (bisectionBracket σ T f k).1) / 2 := by ring
        _ = (maxDeviation σ T f 0 / 2 ^ k) / 2 := by rw [ih]
        _ = maxDeviation σ T f 0 / 2 ^ (k + 1) := by rw [pow_succ]; ring
    · calc (bisectionBracket σ T f k).2 -
            ((bisectionBracket σ T f k).1 + (bisectionBracket σ T f k).2) / 2
          = ((bisectionBracket σ T f k).2 - (bisectionBracket σ T f k).1) / 2 := by ring
        _ = (maxDeviation σ T f 0 / 2 ^ k) / 2 := by rw [ih]
        _ = maxDeviation σ T f 0 / 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- Finite termination of the bisection method within any tolerance `ε > 0`: there exist an
iteration `k₀` with `u_{k₀} - l_{k₀} < ε` and a feasible weight vector `W` attaining
`maxDeviation σ T f W ≤ l_{k₀} + ε`. -/
theorem bisection_terminates_within_eps {N d : ℕ} (σ : ℝ → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ,
      (bisectionBracket σ T f k₀).2 - (bisectionBracket σ T f k₀).1 < ε ∧
      ∃ W : EuclideanSpace ℝ (Fin (d + 1)),
        maxDeviation σ T f W ≤ (bisectionBracket σ T f k₀).1 + ε := by
  set u₀ := maxDeviation σ T f 0
  have hu₀ : 0 ≤ u₀ := maxDeviation_nonneg σ T f 0
  have hlim : Tendsto (fun k : ℕ ↦ u₀ * (1 / 2 : ℝ) ^ k) atTop (𝓝 (u₀ * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at hlim
  have hev := (tendsto_order.1 hlim).2 ε hε
  obtain ⟨k₀, hk₀⟩ := hev.exists
  have hwidth : (bisectionBracket σ T f k₀).2 - (bisectionBracket σ T f k₀).1 < ε := by
    rw [bisectionBracket_width]
    have hdiv : u₀ / 2 ^ k₀ = u₀ * (1 / 2 : ℝ) ^ k₀ := by
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num
    rw [hdiv]
    exact hk₀
  obtain ⟨W, hW⟩ := bisectionBracket_upper_feasible σ T f k₀
  refine ⟨k₀, hwidth, W, ?_⟩
  linarith

/-- Step-by-step residual target `f_res j = f j - σ ⟪W, augFeature (T j)⟫` after fitting a single
piece with parameters `W`. -/
noncomputable def stepResidual {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) : ℝ :=
  f j - σ ⟪W, augFeature (T j)⟫

/-- Definitional unfolding of `stepResidual`. -/
theorem stepResidual_def {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) :
    stepResidual σ T f W = fun j ↦ f j - σ ⟪W, augFeature (T j)⟫ := by
  unfold stepResidual; rfl

/-- Evaluation formula for `stepResidual`. -/
@[simp, grind =]
theorem stepResidual_apply {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    stepResidual σ T f W j = f j - σ ⟪W, augFeature (T j)⟫ := by
  unfold stepResidual; rfl

/-- Two-piece additive decomposition of the residual deviation:
`deviation σ T (stepResidual σ T f W₁) W₂ j = σ ⟪W₂, E_j⟫ + σ ⟪W₁, E_j⟫ - f j`. -/
theorem deviation_stepResidual {N d : ℕ} (σ : ℝ → ℝ) (T : Fin N → EuclideanSpace ℝ (Fin d))
    (f : Fin N → ℝ) (W₁ W₂ : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin N) :
    deviation σ T (stepResidual σ T f W₁) W₂ j =
      σ ⟪W₂, augFeature (T j)⟫ + σ ⟪W₁, augFeature (T j)⟫ - f j := by
  simp only [deviation_apply, stepResidual_apply]
  ring

/-- Exact step-by-step termination inf-stationarity: if a single-piece Leaky ReLU step
terminates at a local minimizer `W₁` of `maxDeviation (leakyRelu α) T f₁`, then `W₁` is an
inf-stationary point of `maxDeviation (leakyRelu α) T f₁`. -/
theorem cor_stepbystep_exact {N d : ℕ} (hN : 0 < N) (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f₁ : Fin N → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin (d + 1)))
    (hmin : IsLocalMin (maxDeviation (leakyRelu α) T f₁) W₁) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₁) W₁ :=
  hmin.isInfStationaryAt
    (hasQuasidifferentialAt_maxDeviation_leakyRelu hN α T f₁ W₁).isQuasidifferentiableAt

/-- Same-point step-by-step residual transfer: if `W₁` is a local minimizer of
`maxDeviation (leakyRelu α) T f₁` and a subsequent target `f₂` shares the same signed active sets
`posActiveSet` and `negActiveSet` at `W₁`, then `W₁` is already inf-stationary for
`maxDeviation (leakyRelu α) T f₂`. -/
theorem cor_stepbystep_residual_transfer {N d : ℕ} (hN : 0 < N) (α : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f₁ f₂ : Fin N → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin (d + 1)))
    (hmin : IsLocalMin (maxDeviation (leakyRelu α) T f₁) W₁)
    (hpos_eq : posActiveSet (leakyRelu α) T f₁ W₁ = posActiveSet (leakyRelu α) T f₂ W₁)
    (hneg_eq : negActiveSet (leakyRelu α) T f₁ W₁ = negActiveSet (leakyRelu α) T f₂ W₁) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₂) W₁ :=
  (thm_leakyReLU_same_weights hN α T f₁ f₂ W₁ hpos_eq hneg_eq).1
    (cor_stepbystep_exact hN α T f₁ W₁ hmin)

/-- Positive-slope step-by-step residual transfer: for `0 < α`, if `W₁` is a local minimizer of
`maxDeviation (leakyRelu α) T f₁` and `W₂` has the same signed active sets for `f₂` as `W₁` has
for `f₁`, then `W₂` is inf-stationary for `maxDeviation (leakyRelu α) T f₂`. -/
theorem cor_stepbystep_residual_transfer_of_pos {N d : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f₁ f₂ : Fin N → ℝ)
    (W₁ W₂ : EuclideanSpace ℝ (Fin (d + 1)))
    (hmin : IsLocalMin (maxDeviation (leakyRelu α) T f₁) W₁)
    (hpos_eq : posActiveSet (leakyRelu α) T f₁ W₁ = posActiveSet (leakyRelu α) T f₂ W₂)
    (hneg_eq : negActiveSet (leakyRelu α) T f₁ W₁ = negActiveSet (leakyRelu α) T f₂ W₂) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₂) W₂ :=
  (thm_leakyReLU hN hα T f₁ f₂ W₁ W₂ hpos_eq hneg_eq).1
    (cor_stepbystep_exact hN α T f₁ W₁ hmin)

/-- Zero-initialized step-by-step residual stationarity: for `0 < α`, if `W₁` is a local
minimizer of `maxDeviation (leakyRelu α) T f₁`, then `0` is already an inf-stationary starting
point for the residual objective
`maxDeviation (leakyRelu α) T (stepResidual (leakyRelu α) T f₁ W₁)`. -/
theorem cor_stepbystep_zero_residual {N d : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f₁ : Fin N → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin (d + 1)))
    (hmin : IsLocalMin (maxDeviation (leakyRelu α) T f₁) W₁) :
    Optimization.IsInfStationaryAt Set.univ
      (maxDeviation (leakyRelu α) T (stepResidual (leakyRelu α) T f₁ W₁)) 0 := by
  have hdev : ∀ j : Fin N,
      deviation (leakyRelu α) T (stepResidual (leakyRelu α) T f₁ W₁) 0 j =
        deviation (leakyRelu α) T f₁ W₁ j := by
    intro j
    simp only [deviation_apply, stepResidual_apply, inner_zero_left, leakyRelu_apply, mul_zero,
      max_self, zero_sub, neg_sub]
  have hmax : maxDeviation (leakyRelu α) T (stepResidual (leakyRelu α) T f₁ W₁) 0 =
      maxDeviation (leakyRelu α) T f₁ W₁ := by
    rw [maxDeviation_def, maxDeviation_def]
    simp only [hdev]
  have hpos_eq : posActiveSet (leakyRelu α) T f₁ W₁ =
      posActiveSet (leakyRelu α) T (stepResidual (leakyRelu α) T f₁ W₁) 0 := by
    ext j
    simp only [mem_posActiveSet_iff, hdev, hmax]
  have hneg_eq : negActiveSet (leakyRelu α) T f₁ W₁ =
      negActiveSet (leakyRelu α) T (stepResidual (leakyRelu α) T f₁ W₁) 0 := by
    ext j
    simp only [mem_negActiveSet_iff, hdev, hmax]
  exact cor_stepbystep_residual_transfer_of_pos hN hα T f₁
    (stepResidual (leakyRelu α) T f₁ W₁) W₁ 0 hmin hpos_eq hneg_eq

end Papers.arxiv_2503_01860

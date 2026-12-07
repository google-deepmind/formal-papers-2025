module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Momin Abbas, Ali Falahati, Hossein Goli,
   Mohammad Mohammadi Amiri, "Medix: Out-of-Distribution Detection from Unlabeled Wild Data via
   Robust Gradient Statistics", arXiv:2510.06505 (v2), https://arxiv.org/abs/2510.06505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06505.Defs

/-!
# Greedy Leave-One-Out Medix Algorithm

Formalization of Algorithm 1 (`\label{alg:Medix}`) and Remark 4.6 (`\label{rem:approx}`) of
`arXiv:2510.06505v2`.

## Main declarations

- `Papers.«arxiv-2510.06505».leaveOneOutDrop`, `leaveOneOutDrop_le_iff`: EWM drop and equivalence.
- `Papers.«arxiv-2510.06505».topKDropIndices`, `topKDropIndices_subset`, `card_topKDropIndices`,
  `leaveOneOutDrop_ge_of_mem_topKDropIndices`: top-`k` drop index selection and ordering.
- `Papers.«arxiv-2510.06505».maxLeaveOneOutDrop`, `medixLoop`, `medixRun`, `medixDetectedOutliers`,
  `disjoint_medixRun`, `medixRun_union_eq_univ`, `card_medixDetectedOutliers_add_remaining`: loop.
- `Papers.«arxiv-2510.06505».greedyStep_one_optimal`, `isIdealEWMFilter_medixRun_zero_one`,
  `exists_greedy_outlier_separation_witness`: `k = 1` optimality and `Fin 3` witness.

## Source correspondence

From `main.tex` (`arXiv:2510.06505v2`):
- Algorithm 1 (`\label{alg:Medix}`, lines 354–385): `leaveOneOutDrop`, `topKDropIndices`,
  `maxLeaveOneOutDrop`, `medixLoop`, `medixRun`, `medixDetectedOutliers`.
- Remark 4.6 (`\label{rem:approx}`, lines 601–603): `greedyStep_one_optimal`,
  `isIdealEWMFilter_medixRun_zero_one`, `exists_greedy_outlier_separation_witness`.
-/

public section

namespace Papers.arxiv_2510_06505

open ProbabilityTheory

section GreedyAlgorithm

variable {m d : ℕ}

/-! ### Leave-One-Out EWM Distance Drop -/

/-- Leave-one-out EWM distance drop
`δ_i = ‖EWM(G_S) - g_bar‖_2 - ‖EWM(G_{S \ {i}}) - g_bar‖_2` (`\label{alg:Medix}`). -/
noncomputable def leaveOneOutDrop (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  ewmDeviation G g_bar S - ewmDeviation G g_bar (S.erase i)

/-- Unfolding lemma for `leaveOneOutDrop`. -/
lemma leaveOneOutDrop_def (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) (i : Fin m) :
    leaveOneOutDrop G g_bar S i =
      ewmDeviation G g_bar S - ewmDeviation G g_bar (S.erase i) := by rfl

@[simp, grind =]
lemma leaveOneOutDrop_apply (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) (i : Fin m) :
    leaveOneOutDrop G g_bar S i = ‖coordinateSampleMedian S G - g_bar‖ -
      ‖coordinateSampleMedian (S.erase i) G - g_bar‖ := by simp [leaveOneOutDrop_def]

/-- Maximizing leave-one-out drop is equivalent to minimizing post-removal EWM deviation. -/
theorem leaveOneOutDrop_le_iff (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) (i j : Fin m) :
    leaveOneOutDrop G g_bar S j ≤ leaveOneOutDrop G g_bar S i ↔
      ewmDeviation G g_bar (S.erase i) ≤ ewmDeviation G g_bar (S.erase j) := by
  rw [leaveOneOutDrop_def, leaveOneOutDrop_def]; exact sub_le_sub_iff_left _

/-! ### Top-`k` Drop Selection -/

private noncomputable def sortedDropList (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) : List (Fin m) :=
  (S.sort (· ≤ ·)).mergeSort (fun a b ↦
    @decide (leaveOneOutDrop G g_bar S b ≤ leaveOneOutDrop G g_bar S a) (Classical.propDecidable _))

private lemma pairwise_sortedDropList (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) :
    (sortedDropList G g_bar S).Pairwise
      (fun a b ↦ leaveOneOutDrop G g_bar S b ≤ leaveOneOutDrop G g_bar S a) := by
  classical
  have h := List.pairwise_mergeSort (le := fun a b ↦
    @decide (leaveOneOutDrop G g_bar S b ≤ leaveOneOutDrop G g_bar S a) (Classical.propDecidable _))
    (fun _ _ _ hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (S.sort (· ≤ ·))
  exact h.imp fun {a b} hab ↦ by simpa [decide_eq_true_eq] using hab

/-- Top-`k` indices in `S` ordered stably by nonincreasing leave-one-out EWM drop
(`\label{alg:Medix}`, line 379). -/
noncomputable def topKDropIndices (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) (k : ℕ) : Finset (Fin m) :=
  ((sortedDropList G g_bar S).take k).toFinset

/-- Unfolding lemma for `topKDropIndices`. -/
lemma topKDropIndices_def (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) (k : ℕ) :
    topKDropIndices G g_bar S k = ((S.sort (· ≤ ·)).mergeSort (fun a b ↦
      @decide (leaveOneOutDrop G g_bar S b ≤ leaveOneOutDrop G g_bar S a)
        (Classical.propDecidable _)) |>.take k).toFinset := by rfl

/-- Every index chosen by `topKDropIndices` belongs to `S`. -/
theorem topKDropIndices_subset (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) (k : ℕ) :
    topKDropIndices G g_bar S k ⊆ S := fun _ hi ↦ by
  rw [topKDropIndices, List.mem_toFinset] at hi
  exact (Finset.mem_sort (· ≤ ·)).mp
    ((List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take hi))

/-- `topKDropIndices` selects exactly `min k S.card` distinct indices. -/
theorem card_topKDropIndices (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) (k : ℕ) :
    (topKDropIndices G g_bar S k).card = min k S.card := by
  have hn : (sortedDropList G g_bar S).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (S.sort_nodup (· ≤ ·))
  rw [topKDropIndices, List.toFinset_card_of_nodup hn.take, List.length_take, sortedDropList,
    (List.mergeSort_perm _ _).length_eq, Finset.length_sort]

/-- Every selected index has drop at least as large as every unselected index in `S`. -/
theorem leaveOneOutDrop_ge_of_mem_topKDropIndices (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) {S : Finset (Fin m)} {k : ℕ} {i j : Fin m}
    (hi : i ∈ topKDropIndices G g_bar S k) (hj : j ∈ S \ topKDropIndices G g_bar S k) :
    leaveOneOutDrop G g_bar S j ≤ leaveOneOutDrop G g_bar S i := by
  rcases Finset.mem_sdiff.mp hj with ⟨hjS, hjNot⟩
  rw [topKDropIndices, List.mem_toFinset] at hi hjNot
  have hjL : j ∈ sortedDropList G g_bar S :=
    (List.mergeSort_perm _ _).mem_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hjS)
  have hsp := List.take_append_drop k (sortedDropList G g_bar S)
  have hjD : j ∈ (sortedDropList G g_bar S).drop k := by
    rw [← hsp, List.mem_append] at hjL; exact hjL.resolve_left hjNot
  have hpw := pairwise_sortedDropList G g_bar S; rw [← hsp, List.pairwise_append] at hpw
  exact hpw.2.2 i hi j hjD

/-- An element `i_star ∈ S` with strictly largest drop is the unique `topKDropIndices` choice. -/
theorem topKDropIndices_one_eq_singleton (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) {S : Finset (Fin m)} {i_star : Fin m} (hi : i_star ∈ S)
    (hstrict : ∀ j ∈ S, j ≠ i_star →
      leaveOneOutDrop G g_bar S j < leaveOneOutDrop G g_bar S i_star) :
    topKDropIndices G g_bar S 1 = {i_star} := by
  have hcard : (topKDropIndices G g_bar S 1).card = 1 := by
    rw [card_topKDropIndices]; exact min_eq_left (Finset.card_pos.mpr ⟨i_star, hi⟩)
  obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hcard
  have huMem : u ∈ topKDropIndices G g_bar S 1 := by rw [huEq]; simp
  by_cases hui : u = i_star
  · subst hui; exact huEq
  · have hnot : i_star ∉ topKDropIndices G g_bar S 1 := by
      rw [huEq, Finset.mem_singleton]; exact Ne.symm hui
    exfalso; linarith [leaveOneOutDrop_ge_of_mem_topKDropIndices G g_bar huMem
        (Finset.mem_sdiff.mpr ⟨hi, hnot⟩),
      hstrict u (topKDropIndices_subset G g_bar S 1 huMem) hui]

/-! ### Maximum Drop and Iterative Medix Loop -/

/-- Maximum leave-one-out EWM drop over `S` (`0` if empty) (`\label{alg:Medix}`, line 381). -/
noncomputable def maxLeaveOneOutDrop (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) : ℝ :=
  if hS : S.Nonempty then S.sup' hS (leaveOneOutDrop G g_bar S) else 0

/-- Unfolding lemma for `maxLeaveOneOutDrop`. -/
lemma maxLeaveOneOutDrop_def (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) :
    maxLeaveOneOutDrop G g_bar S =
      if hS : S.Nonempty then S.sup' hS (leaveOneOutDrop G g_bar S) else 0 := by rfl

/-- Evaluation of `maxLeaveOneOutDrop` on a nonempty subset `S`. -/
theorem maxLeaveOneOutDrop_of_nonempty (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) {S : Finset (Fin m)} (hS : S.Nonempty) :
    maxLeaveOneOutDrop G g_bar S = S.sup' hS (leaveOneOutDrop G g_bar S) := by
  simp [maxLeaveOneOutDrop_def, hS]

/-- Every element of `S` has leave-one-out drop bounded above by `maxLeaveOneOutDrop`. -/
theorem le_maxLeaveOneOutDrop (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) :
    leaveOneOutDrop G g_bar S i ≤ maxLeaveOneOutDrop G g_bar S := by
  rw [maxLeaveOneOutDrop_of_nonempty G g_bar ⟨i, hi⟩]; exact Finset.le_sup' _ hi

/-- Tail-recursive Medix loop (`\label{alg:Medix}`, lines 373–382): runs at most `fuel` steps
while `S.Nonempty`, skipping `|δ_max| ≤ ε` when `checkTol = false` (`δ_max = ∞` at `t = 0`), and
updating `(O ∪ I_k, S \ I_k)`. -/
noncomputable def medixLoop (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (k : ℕ) :
    ℕ → Bool → Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m)
  | 0, _, state => state
  | fuel + 1, checkTol, (O, S) => by
      classical
      exact if S.Nonempty then
        if checkTol = true ∧ |maxLeaveOneOutDrop G g_bar S| ≤ ε then (O, S)
        else let I_k := topKDropIndices G g_bar S k
          medixLoop G g_bar ε k fuel true (O ∪ I_k, S \ I_k)
      else (O, S)

/-- Full run of Algorithm 1 (`\label{alg:Medix}`) from `(∅, Finset.univ)` for at most `T + 1`
iterations, returning `(detectedOutliers, remainingSet)`. -/
noncomputable def medixRun (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ε : ℝ) (k : ℕ) :
    Finset (Fin m) × Finset (Fin m) :=
  medixLoop G g_bar ε k (T + 1) false (∅, Finset.univ)

/-- Unfolding lemma for `medixRun`. -/
lemma medixRun_def (G : Fin m → EuclideanSpace ℝ (Fin d)) (g_bar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ε : ℝ) (k : ℕ) :
    medixRun G g_bar T ε k = medixLoop G g_bar ε k (T + 1) false (∅, Finset.univ) := by rfl

/-- Candidate outlier set `S_hat_out` returned by Algorithm 1 (`\label{alg:Medix}`, line 383). -/
noncomputable def medixDetectedOutliers (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ε : ℝ) (k : ℕ) : Finset (Fin m) :=
  (medixRun G g_bar T ε k).1

/-- Unfolding lemma for `medixDetectedOutliers`. -/
lemma medixDetectedOutliers_def (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ε : ℝ) (k : ℕ) :
    medixDetectedOutliers G g_bar T ε k = (medixRun G g_bar T ε k).1 := by rfl

private lemma medixLoop_partition (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (k : ℕ) :
    ∀ (fuel : ℕ) (checkTol : Bool) (O S : Finset (Fin m)),
      Disjoint O S → O ∪ S = Finset.univ →
      Disjoint (medixLoop G g_bar ε k fuel checkTol (O, S)).1
          (medixLoop G g_bar ε k fuel checkTol (O, S)).2 ∧
        (medixLoop G g_bar ε k fuel checkTol (O, S)).1 ∪
          (medixLoop G g_bar ε k fuel checkTol (O, S)).2 = Finset.univ
  | 0, _, _, _, hdisj, huniv => ⟨hdisj, huniv⟩
  | fuel + 1, checkTol, O, S, hdisj, huniv => by
      classical
      rw [medixLoop]; split_ifs with hS htol
      · exact ⟨hdisj, huniv⟩
      · exact medixLoop_partition G g_bar ε k fuel true _ _
          (Finset.disjoint_union_left.mpr ⟨hdisj.mono_right Finset.sdiff_subset,
            Finset.disjoint_left.mpr fun _ hi hj ↦ (Finset.mem_sdiff.mp hj).2 hi⟩)
          (by rw [Finset.union_assoc,
            Finset.union_sdiff_of_subset (topKDropIndices_subset G g_bar S k), huniv])
      · exact ⟨hdisj, huniv⟩

/-- The detected outlier set and remaining set returned by `medixRun` are disjoint. -/
theorem disjoint_medixRun (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ε : ℝ) (k : ℕ) :
    Disjoint (medixRun G g_bar T ε k).1 (medixRun G g_bar T ε k).2 :=
  (medixLoop_partition G g_bar ε k (T + 1) false ∅ Finset.univ
    (Finset.disjoint_empty_left _) (Finset.empty_union _)).1

/-- The detected outlier set and remaining set returned by `medixRun` cover all wild indices. -/
theorem medixRun_union_eq_univ (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ε : ℝ) (k : ℕ) :
    (medixRun G g_bar T ε k).1 ∪ (medixRun G g_bar T ε k).2 = Finset.univ :=
  (medixLoop_partition G g_bar ε k (T + 1) false ∅ Finset.univ
    (Finset.disjoint_empty_left _) (Finset.empty_union _)).2

/-- Cardinality conservation for Algorithm 1: detected outliers and retained samples sum to `m`. -/
theorem card_medixDetectedOutliers_add_remaining (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ε : ℝ) (k : ℕ) :
    (medixDetectedOutliers G g_bar T ε k).card + (medixRun G g_bar T ε k).2.card = m := by
  rw [medixDetectedOutliers_def, ← Finset.card_union_of_disjoint (disjoint_medixRun G g_bar T ε k),
    medixRun_union_eq_univ, Finset.card_univ, Fintype.card_fin]

/-- When `T = 0` and `0 < m`, `medixRun` performs one greedy selection step on `Finset.univ`. -/
theorem medixRun_zero_eq (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (hm : 0 < m) (ε : ℝ) (k : ℕ) :
    medixRun G g_bar 0 ε k = (topKDropIndices G g_bar Finset.univ k,
      Finset.univ \ topKDropIndices G g_bar Finset.univ k) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [medixRun_def, medixLoop]; simp [hne, medixLoop]

/-- Early-stopping characterization: if after step `0`, `S₁ = Finset.univ \ I_k` is empty or
satisfies `|maxLeaveOneOutDrop G g_bar S₁| ≤ ε`, then `medixRun` stops in one step for all `T`. -/
theorem medixRun_eq_single_step_of_le_eps (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ε : ℝ) (k : ℕ) (hm : 0 < m)
    (hstop : let S₁ := Finset.univ \ topKDropIndices G g_bar Finset.univ k
      ¬ S₁.Nonempty ∨ |maxLeaveOneOutDrop G g_bar S₁| ≤ ε) :
    medixRun G g_bar T ε k = (topKDropIndices G g_bar Finset.univ k,
      Finset.univ \ topKDropIndices G g_bar Finset.univ k) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [medixRun_def, medixLoop]
  simp only [hne, ↓reduceIte, Bool.false_eq_true, false_and, Finset.empty_union]
  cases T
  · simp [medixLoop]
  · rw [medixLoop]; rcases hstop with hE | hT
    · simp [hE]
    · split_ifs with _ hcond <;> first | rfl | exact absurd ⟨rfl, hT⟩ hcond

/-! ### Single-Step Optimality (Remark 4.6) and Concrete Witness -/

private lemma subset_card_sub_one_eq_erase {S S' : Finset (Fin m)} (hS : S.Nonempty)
    (hsub : S' ⊆ S) (hcard : S'.card = S.card - 1) : ∃ j ∈ S, S' = S.erase j := by
  have h1 : (S \ S').card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard]; have := hS.card_pos; omega
  obtain ⟨j, hjEq⟩ := Finset.card_eq_one.mp h1
  rcases Finset.mem_sdiff.mp (by rw [hjEq]; exact Finset.mem_singleton_self j) with ⟨hjS, hjN⟩
  exact ⟨j, hjS, Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ Finset.mem_erase.mpr ⟨fun hxj ↦ hjN (hxj ▸ hx), hsub hx⟩)
    (by rw [Finset.card_erase_of_mem hjS, hcard])⟩

/-- Single-step exact greedy optimality for `k = 1` (`\label{rem:approx}`): on any nonempty
candidate set `S`, `i_star ∈ topKDropIndices G g_bar S 1` lies in `S` and minimizes
`ewmDeviation G g_bar (S.erase i)` over all `S' ⊆ S` with `S'.card = S.card - 1`. -/
theorem greedyStep_one_optimal (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) {S : Finset (Fin m)} (hS : S.Nonempty) {i_star : Fin m}
    (hi : i_star ∈ topKDropIndices G g_bar S 1) :
    i_star ∈ S ∧ ∀ S' ⊆ S, S'.card = S.card - 1 →
      ewmDeviation G g_bar (S.erase i_star) ≤ ewmDeviation G g_bar S' := by
  refine ⟨topKDropIndices_subset G g_bar S 1 hi, fun S' hsub hcard ↦ ?_⟩
  obtain ⟨j, hjS, rfl⟩ := subset_card_sub_one_eq_erase hS hsub hcard
  by_cases hji : j = i_star
  · subst hji; exact le_rfl
  · have hct : (topKDropIndices G g_bar S 1).card ≤ 1 := by
      rw [card_topKDropIndices]; exact min_le_left 1 S.card
    have hjN : j ∉ topKDropIndices G g_bar S 1 :=
      fun hm ↦ hji (Finset.card_le_one.mp hct j hm i_star hi)
    exact (leaveOneOutDrop_le_iff G g_bar S i_star j).mp
      (leaveOneOutDrop_ge_of_mem_topKDropIndices G g_bar hi (Finset.mem_sdiff.mpr ⟨hjS, hjN⟩))

/-- Connection between Algorithm 1 (`\label{alg:Medix}`) and the ideal EWM filter of Remark 4.6
(`\label{rem:approx}`): for `M_in = m - 1` (`0 < m`), one step with `T = 0, k = 1` produces a
remaining set satisfying `IsIdealEWMFilter G g_bar (m - 1)`. -/
theorem isIdealEWMFilter_medixRun_zero_one (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (hm : 0 < m) (ε : ℝ) :
    IsIdealEWMFilter G g_bar (m - 1) (medixRun G g_bar 0 ε 1).2 := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hcard1 : (topKDropIndices G g_bar Finset.univ 1).card = 1 := by
    rw [card_topKDropIndices, Finset.card_univ, Fintype.card_fin]; exact min_eq_left hm
  obtain ⟨i_star, hiEq⟩ := Finset.card_eq_one.mp hcard1
  have hopt := (greedyStep_one_optimal G g_bar hne
    (by rw [hiEq]; exact Finset.mem_singleton_self i_star)).2
  rw [show (medixRun G g_bar 0 ε 1).2 = Finset.univ.erase i_star from by
    rw [medixRun_zero_eq G g_bar hm ε 1, hiEq, Finset.sdiff_singleton_eq_erase],
    isIdealEWMFilter_iff]
  refine ⟨?_, fun S' hScard ↦ hopt S' (Finset.subset_univ S') ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · simpa [Finset.card_univ, Fintype.card_fin] using hScard

private lemma centralSampleMedian_congr_fin {p q : ℕ} [NeZero p] [NeZero q] (hpq : p = q)
    (y : Fin q → ℝ) : centralSampleMedian (fun k : Fin p ↦ y (finCongr hpq k)) =
    centralSampleMedian y := by subst hpq; rfl

private lemma finsetSampleMedian_pair {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (x : ι → ℝ) : finsetSampleMedian ({a, b} : Finset ι) x = (x a + x b) / 2 := by
  have hs : ({a, b} : Finset ι).Nonempty := ⟨a, Finset.mem_insert_self a {b}⟩
  have hc : ({a, b} : Finset ι).card = 2 := Finset.card_pair hab
  let e : Fin ({a, b} : Finset ι).card ≃ ({a, b} : Finset ι) := (finCongr hc).trans
    { toFun := fun k ↦ if k = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun i ↦ if i.1 = a then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hab.symm]
      right_inv := fun ⟨i, hi⟩ ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hbi
        · simp
        · obtain rfl := Finset.mem_singleton.mp hbi; simp [hab.symm] }
  rw [finsetSampleMedian_eq_centralSampleMedian hs x e]
  let _ : NeZero ({a, b} : Finset ι).card := ⟨Finset.card_ne_zero.mpr hs⟩
  have heq : (fun k ↦ x (e k)) = fun k ↦ (![x a, x b] : Fin 2 → ℝ) (finCongr hc k) := by
    ext k; rcases (by decide : ∀ z : Fin 2, z = 0 ∨ z = 1) (finCongr hc k) with h0 | h1 <;>
      simp [e, *]
  rw [heq, centralSampleMedian_congr_fin hc ![x a, x b], centralSampleMedian_fin_two]

private lemma finsetSampleMedian_univ_fin_three_eq {x : Fin 3 → ℝ} {v : ℝ} {i j : Fin 3}
    (hij : i ≠ j) (hi : x i ≤ v) (hj : x j ≤ v) {k : Fin 3} (hk : ∀ l : Fin 3, x l < v → l = k) :
    finsetSampleMedian (Finset.univ : Finset (Fin 3)) x = v := by
  have hc : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  let e : Fin (Finset.univ : Finset (Fin 3)).card ≃ (Finset.univ : Finset (Fin 3)) :=
    (finCongr hc).trans ⟨fun a ↦ ⟨a, Finset.mem_univ a⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [finsetSampleMedian_eq_centralSampleMedian Finset.univ_nonempty x e]
  let _ : NeZero (Finset.univ : Finset (Fin 3)).card := ⟨by decide⟩
  change centralSampleMedian (fun a ↦ x (finCongr hc a)) = v
  rw [centralSampleMedian_congr_fin hc x, centralSampleMedian_two_mul_add_one 1 x]
  refine le_antisymm ?_ (not_lt.mp fun h ↦ ?_)
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ.filter fun l : Fin 3 ↦ x l ≤ v := by
      intro l hl; rcases Finset.mem_insert.mp hl with rfl | hlj
      · simp [hi]
      · rw [Finset.mem_singleton.mp hlj]; simp [hj]
    exact lt_of_lt_of_le (by decide : (1 : ℕ) < 2)
      (by simpa [Finset.card_pair hij] using Finset.card_le_card hsub)
  · rw [TauCeti.orderStatistic_lt_iff] at h
    have hsub : (Finset.univ.filter fun l : Fin 3 ↦ x l < v) ⊆ {k} := fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl; simp [hk l hl]
    exact not_lt_of_ge (by simpa using Finset.card_le_card hsub) h

private lemma norm_toLp_pair_zero (a : ℝ) :
    ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]

private lemma ewmDev_pair_zero (G : Fin 3 → EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin 3))
    (a b : Fin 3) (hS : S = {a, b}) (hab : a ≠ b) (ha1 : (G a).ofLp 1 = 0)
    (hb1 : (G b).ofLp 1 = 0) : ewmDeviation G 0 S = |((G a).ofLp 0 + (G b).ofLp 0) / 2| := by
  have hmed : coordinateSampleMedian ({a, b} : Finset (Fin 3)) G =
      WithLp.toLp 2 ![((G a).ofLp 0 + (G b).ofLp 0) / 2, 0] := by
    ext j; rw [coordinateSampleMedian_ofLp, finsetSampleMedian_pair hab]
    fin_cases j <;> simp [ha1, hb1]
  rw [ewmDeviation_apply, sub_zero, hS, hmed, norm_toLp_pair_zero]

/-- Concrete verified separation witness on `Fin 3` in `ℝ^2`: for inliers `(-1, 0), (1, 0)` around
`g_bar = 0` and outlier `(10, 0)`, Algorithm 1 (`topKDropIndices` and `medixDetectedOutliers`)
identifies `{2}` cleanly on the first step and terminates immediately once `|δ_max| ≤ ε`. -/
theorem exists_greedy_outlier_separation_witness :
    ∃ G : Fin 3 → EuclideanSpace ℝ (Fin 2),
      ewmDeviation G 0 Finset.univ = 1 ∧ leaveOneOutDrop G 0 Finset.univ 2 = 1 ∧
        leaveOneOutDrop G 0 Finset.univ 1 = -(7 / 2) ∧
        leaveOneOutDrop G 0 Finset.univ 0 = -(9 / 2) ∧
        topKDropIndices G 0 Finset.univ 1 = {2} ∧ medixDetectedOutliers G 0 0 (1 / 2) 1 = {2} ∧
        (∀ T : ℕ, medixDetectedOutliers G 0 T (3 / 2) 1 = {2}) := by
  let G : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![10, 0]]
  have hmedU : coordinateSampleMedian (Finset.univ : Finset (Fin 3)) G =
      WithLp.toLp 2 ![1, 0] := by
    ext j; rw [coordinateSampleMedian_ofLp]
    fin_cases j <;> exact finsetSampleMedian_univ_fin_three_eq (i := 0) (j := 1) (k := 0)
      (by decide) (by norm_num [G]) (by norm_num [G]) fun l hl ↦ by
        fin_cases l <;> first | rfl | norm_num [G] at hl
  have hdU : ewmDeviation G 0 Finset.univ = 1 := by
    rw [ewmDeviation_apply, sub_zero, hmedU, norm_toLp_pair_zero]; norm_num
  have hdrop2 : leaveOneOutDrop G 0 Finset.univ 2 = 1 := by
    rw [leaveOneOutDrop_def, hdU, ewmDev_pair_zero G _ 0 1 (by decide) (by decide)
      (by simp [G]) (by simp [G])]; norm_num [G]
  have hdrop1 : leaveOneOutDrop G 0 Finset.univ 1 = -(7 / 2) := by
    rw [leaveOneOutDrop_def, hdU, ewmDev_pair_zero G _ 0 2 (by decide) (by decide)
      (by simp [G]) (by simp [G])]; norm_num [G]
  have hdrop0 : leaveOneOutDrop G 0 Finset.univ 0 = -(9 / 2) := by
    rw [leaveOneOutDrop_def, hdU, ewmDev_pair_zero G _ 1 2 (by decide) (by decide)
      (by simp [G]) (by simp [G])]; norm_num [G]
  have htop : topKDropIndices G 0 Finset.univ 1 = {2} := by
    refine topKDropIndices_one_eq_singleton G 0 (Finset.mem_univ 2) fun j _ hj ↦ ?_
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl <;>
      first | exact absurd rfl hj | linarith [hdrop0, hdrop1, hdrop2]
  refine ⟨G, hdU, hdrop2, hdrop1, hdrop0, htop, ?_, ?_⟩
  · rw [medixDetectedOutliers_def, medixRun_zero_eq G 0 (by decide), htop]
  · intro T
    have hd01 : ewmDeviation G 0 {0, 1} = 0 := by
      rw [ewmDev_pair_zero G {0, 1} 0 1 rfl (by decide) (by simp [G]) (by simp [G])]; norm_num [G]
    have hp : ∀ i ∈ ({0, 1} : Finset (Fin 3)), leaveOneOutDrop G 0 {0, 1} i = -1 := by
      intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi1
      · rw [leaveOneOutDrop_def, hd01, show ({0, 1} : Finset (Fin 3)).erase 0 = {1} from by
          decide]; simp [G, norm_toLp_pair_zero]
      · rw [Finset.mem_singleton.mp hi1, leaveOneOutDrop_def, hd01, show
          ({0, 1} : Finset (Fin 3)).erase 1 = {0} from by decide]; simp [G, norm_toLp_pair_zero]
    have hmax : maxLeaveOneOutDrop G 0 {0, 1} = -1 := le_antisymm
      (by rw [maxLeaveOneOutDrop_of_nonempty G 0 (by decide), Finset.sup'_le_iff]
          exact fun i hi ↦ (hp i hi).le)
      (by rw [← hp 0 (by decide)]; exact le_maxLeaveOneOutDrop G 0 (by decide))
    have hstop : let S₁ := Finset.univ \ topKDropIndices G 0 Finset.univ 1
        ¬ S₁.Nonempty ∨ |maxLeaveOneOutDrop G 0 S₁| ≤ (3 / 2 : ℝ) := Or.inr <| by
      rw [htop, show (Finset.univ : Finset (Fin 3)) \ {2} = {0, 1} from by decide, hmax]; norm_num
    rw [medixDetectedOutliers_def,
      medixRun_eq_single_step_of_le_eps G 0 T (3 / 2) 1 (by decide) hstop, htop]

end GreedyAlgorithm

end Papers.arxiv_2510_06505

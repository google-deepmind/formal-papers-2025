module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk between two arbitrary graphs with weakly connected bridge", arXiv:2511.12872
   (v2), https://arxiv.org/abs/2511.12872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12872.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Random Walk Perturbation Expansion on Bridge-Joined Graphs

Formalizes the first-order random walk perturbation expansion on `bridgeGraph H₁ H₂ ξ₁ ξ₂` for
`ε ≥ 0`:

1. **Random walk matrix and stationary vector**: `bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε`, its
   piecewise entrywise formula (with `x ≠ y` on bridge transitions, repairing the diagonal
   slip in `W(ε)`), and the stationary eigenvector `W(ε) *ᵥ 1 = 1` for all `ε ≥ 0`.
2. **First-order expansion and reduced operator**: `bridgeWalkZero` (`W^{(0)}`), `bridgeWalkOne`
   (`W^{(1)}`), the uniform `O(ε^2)` remainder bound `|W(ε) - (W^{(0)} + ε W^{(1)})| ≤ ε^2`,
   the unperturbed eigenprojection `bridgeProj` (`Π`), the rank-1 decomposition
   `reducedWalkOne = Π * W^{(1)} * Π = reducedWalkOneLeft ⬝ᵥᵀ stationaryDiffVec`, and the exact
   eigenpair of `reducedWalkOne` on `unperturbedDiffVec` with eigenvalue `-(1/|A₁| + 1/|A₂|)`.

## Main declarations

- `Papers.arxiv_2511_12872.bridgeWalkMatrix`, `Papers.arxiv_2511_12872.bridgeWalkMatrix_def`,
  `Papers.arxiv_2511_12872.bridgeWalkMatrix_apply`,
  `Papers.arxiv_2511_12872.bridgeWalkMatrix_eq_cases`,
  `Papers.arxiv_2511_12872.bridgeWalkMatrix_mulVec_one`.
- `Papers.arxiv_2511_12872.simpleWalkMatrix`, `Papers.arxiv_2511_12872.bridgeWalkZero`,
  `Papers.arxiv_2511_12872.bridgeWalkOne`,
  `Papers.arxiv_2511_12872.abs_bridgeWalkMatrix_sub_expansion_le`.
- `Papers.arxiv_2511_12872.stationaryDist`, `Papers.arxiv_2511_12872.sum_stationaryDist`,
  `Papers.arxiv_2511_12872.stationaryProj`, `Papers.arxiv_2511_12872.bridgeProj`,
  `Papers.arxiv_2511_12872.reducedWalkOne`,
  `Papers.arxiv_2511_12872.reducedWalkOneLeft`,
  `Papers.arxiv_2511_12872.stationaryDiffVec`,
  `Papers.arxiv_2511_12872.unperturbedDiffVec`,
  `Papers.arxiv_2511_12872.reducedWalkOne_eq_rankOne`,
  `Papers.arxiv_2511_12872.reducedWalkOne_mulVec_unperturbedDiffVec`,
  `Papers.arxiv_2511_12872.reducedWalkOne_eigenvalue_eq_of_ne_zero`.

## Source correspondence

Corresponds to Section 5 (Eq. `(\ref{eq: e_vec of epsilon})` through the rank-1 spectrum of
`W^{(1)}_tilde` before Lemma `\ref{lem: eigenpair of W}`) of
`main.tex` (`arXiv:2511.12872v2`).
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2511_12872

/-! ### 1. Random Walk Transition Matrix `W(ε)` and Stationary Vector -/

section RandomWalkMatrix

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

/-- Weighted random walk transition matrix `W(ε)` on `bridgeGraph H₁ H₂ ξ₁ ξ₂`. -/
noncomputable def bridgeWalkMatrix (ε : ℝ) : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedWalkMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)

/-- Definitional expansion of `bridgeWalkMatrix`. -/
theorem bridgeWalkMatrix_def (ε : ℝ) :
    bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε =
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedWalkMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) := rfl

/-- Entrywise evaluation of `bridgeWalkMatrix`. -/
@[simp, grind =]
theorem bridgeWalkMatrix_apply (ε : ℝ) (x y : V₁ ⊕ V₂) :
    bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε x y =
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedWalkMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) x y := rfl

/-- Explicit 4-branch entrywise formula for `W(ε)` (with bridge transitions supported strictly on
`(.inl ξ₁, .inr ξ₂)` and `(.inr ξ₂, .inl ξ₁)`). -/
theorem bridgeWalkMatrix_eq_cases (ε : ℝ) (x y : V₁ ⊕ V₂) :
    bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε x y =
      match x, y with
      | .inl u, .inl v =>
          if H₁.Adj u v then
            if u = ξ₁ then 1 / ((H₁.degree u : ℝ) + ε) else 1 / (H₁.degree u : ℝ)
          else 0
      | .inr w, .inr z =>
          if H₂.Adj w z then
            if w = ξ₂ then 1 / ((H₂.degree w : ℝ) + ε) else 1 / (H₂.degree w : ℝ)
          else 0
      | .inl u, .inr w =>
          if u = ξ₁ ∧ w = ξ₂ then ε / ((H₁.degree ξ₁ : ℝ) + ε) else 0
      | .inr w, .inl u =>
          if w = ξ₂ ∧ u = ξ₁ then ε / ((H₂.degree ξ₂ : ℝ) + ε) else 0 := by
  rw [bridgeWalkMatrix_apply, SimpleGraph.weightedWalkMatrix_apply]
  rw [Fintype.sum_equiv (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂) _
    (fun d ↦ if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm d).fst = x ∧
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm d).snd = y then
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm d) else 0)
    (fun a ↦ by simp only [(bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm_apply_apply])]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  rcases x with u | w <;> rcases y with v | z
  · have h2 :
        (∑ d₂ : H₂.Dart,
            if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).fst = .inl u ∧
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).snd = .inl v then
              (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)))
            else 0) = 0 :=
      Finset.sum_eq_zero fun d₂ _ ↦ by simp
    have hb :
        (if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true))).fst = .inl u ∧
            ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true))).snd = .inl v then
          (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
            ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true)))
        else 0) +
        (if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false))).fst = .inl u ∧
            ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false))).snd = .inl v then
          (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
            ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false)))
        else 0) = 0 := by simp
    rw [h2, hb, add_zero, add_zero]
    by_cases huv : H₁.Adj u v
    · let d₀ : H₁.Dart := ⟨(u, v), huv⟩
      rw [Finset.sum_eq_single d₀
        (fun d₁ _ hd ↦ by
          have hne : ¬ (d₁.fst = u ∧ d₁.snd = v) :=
            fun ⟨h1, h2'⟩ ↦ hd (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2'))
          simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp_rw [← bridgeTransProb_def]
      simp [d₀, huv]
      by_cases hu : u = ξ₁ <;> simp [hu]
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun d₁ _ ↦ ?_
      have hne : ¬ (d₁.fst = u ∧ d₁.snd = v) := fun ⟨h1, h2'⟩ ↦ huv (h1 ▸ h2' ▸ d₁.adj)
      simp [hne]
  · have h1 :
        (∑ d₁ : H₁.Dart,
            if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).fst = .inl u ∧
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).snd = .inr z then
              (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁))
            else 0) = 0 :=
      Finset.sum_eq_zero fun d₁ _ ↦ by simp
    have h2 :
        (∑ d₂ : H₂.Dart,
            if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).fst = .inl u ∧
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).snd = .inr z then
              (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)))
            else 0) = 0 :=
      Finset.sum_eq_zero fun d₂ _ ↦ by simp
    rw [h1, h2, zero_add, zero_add]
    simp_rw [← bridgeTransProb_def]
    simp [eq_comm]
  · have h1 :
        (∑ d₁ : H₁.Dart,
            if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).fst = .inr w ∧
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).snd = .inl v then
              (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁))
            else 0) = 0 :=
      Finset.sum_eq_zero fun d₁ _ ↦ by simp
    have h2 :
        (∑ d₂ : H₂.Dart,
            if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).fst = .inr w ∧
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).snd = .inl v then
              (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)))
            else 0) = 0 :=
      Finset.sum_eq_zero fun d₂ _ ↦ by simp
    rw [h1, h2, zero_add, zero_add]
    simp_rw [← bridgeTransProb_def]
    simp [eq_comm]
  · have h1 :
        (∑ d₁ : H₁.Dart,
            if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).fst = .inr w ∧
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).snd = .inr z then
              (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁))
            else 0) = 0 :=
      Finset.sum_eq_zero fun d₁ _ ↦ by simp
    have hb :
        (if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true))).fst = .inr w ∧
            ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true))).snd = .inr z then
          (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
            ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true)))
        else 0) +
        (if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false))).fst = .inr w ∧
            ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false))).snd = .inr z then
          (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
            ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false)))
        else 0) = 0 := by simp
    rw [h1, hb, zero_add, add_zero]
    by_cases hwz : H₂.Adj w z
    · let d₀ : H₂.Dart := ⟨(w, z), hwz⟩
      rw [Finset.sum_eq_single d₀
        (fun d₂ _ hd ↦ by
          have hne : ¬ (d₂.fst = w ∧ d₂.snd = z) :=
            fun ⟨h1', h2'⟩ ↦ hd (SimpleGraph.Dart.ext _ _ (Prod.ext h1' h2'))
          simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp_rw [← bridgeTransProb_def]
      simp [d₀, hwz]
      by_cases hw : w = ξ₂ <;> simp [hw]
    · simp only [hwz, ↓reduceIte]
      refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
      have hne : ¬ (d₂.fst = w ∧ d₂.snd = z) := fun ⟨h1', h2'⟩ ↦ hwz (h1' ▸ h2' ▸ d₂.adj)
      simp [hne]

/-- Eq. `(\ref{eq: e_vec of epsilon})`: for every `0 ≤ ε`, the all-ones vector lies in
`ker (W(ε) - I)`, i.e., `W(ε) *ᵥ 1 = 1`. -/
theorem bridgeWalkMatrix_mulVec_one
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 ≤ ε) :
    bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  have hm : ∀ x, (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedMeasure (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) x ≠ 0 := by
    rintro (u | w) <;> rw [← bridgeMeasure_def]
    · rw [bridgeMeasure_inl]
      have hdeg := hconn₁.degree_pos_of_two_le_card h2₁ u
      split_ifs <;> positivity
    · rw [bridgeMeasure_inr]
      have hdeg := hconn₂.degree_pos_of_two_le_card h2₂ w
      split_ifs <;> positivity
  exact (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedWalkMatrix_mulVec_one (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) hm

end RandomWalkMatrix

/-! ### 2. First-Order Perturbation Expansion and Reduced Operator `W^{(1)}_tilde` -/

section PerturbationExpansion

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

/-- Simple random walk transition matrix `W_H` on a single finite simple graph `H`. -/
noncomputable def simpleWalkMatrix {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if H.Adj u v then 1 / (H.degree u : ℝ) else 0

@[simp, grind =]
theorem simpleWalkMatrix_apply {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    simpleWalkMatrix H u v = if H.Adj u v then 1 / (H.degree u : ℝ) else 0 := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- Unperturbed block-diagonal random walk transition matrix
`W^{(0)} = fromBlocks W₁ 0 0 W₂`. -/
noncomputable def bridgeWalkZero : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  Matrix.fromBlocks (simpleWalkMatrix H₁) 0 0 (simpleWalkMatrix H₂)

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- Definitional expansion of `bridgeWalkZero`. -/
theorem bridgeWalkZero_def :
    bridgeWalkZero H₁ H₂ = Matrix.fromBlocks (simpleWalkMatrix H₁) 0 0 (simpleWalkMatrix H₂) := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeWalkZero_apply_inl_inl (u v : V₁) :
    bridgeWalkZero H₁ H₂ (.inl u) (.inl v) = if H₁.Adj u v then 1 / (H₁.degree u : ℝ) else 0 := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeWalkZero_apply_inl_inr (u : V₁) (w : V₂) :
    bridgeWalkZero H₁ H₂ (.inl u) (.inr w) = 0 := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeWalkZero_apply_inr_inl (w : V₂) (u : V₁) :
    bridgeWalkZero H₁ H₂ (.inr w) (.inl u) = 0 := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeWalkZero_apply_inr_inr (w z : V₂) :
    bridgeWalkZero H₁ H₂ (.inr w) (.inr z) = if H₂.Adj w z then 1 / (H₂.degree w : ℝ) else 0 := rfl

/-- First-order derivative matrix `W^{(1)} = d/dε|_{ε=0} W(ε)` supported at the boundary
vertices `ξ₁` and `ξ₂`. -/
noncomputable def bridgeWalkOne : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | .inl u, .inl v => if u = ξ₁ ∧ H₁.Adj u v then -(1 / (H₁.degree u : ℝ) ^ 2) else 0
    | .inr w, .inr z => if w = ξ₂ ∧ H₂.Adj w z then -(1 / (H₂.degree w : ℝ) ^ 2) else 0
    | .inl u, .inr w => if u = ξ₁ ∧ w = ξ₂ then 1 / (H₁.degree ξ₁ : ℝ) else 0
    | .inr w, .inl u => if w = ξ₂ ∧ u = ξ₁ then 1 / (H₂.degree ξ₂ : ℝ) else 0

/-- Definitional expansion of `bridgeWalkOne`. -/
theorem bridgeWalkOne_def :
    bridgeWalkOne H₁ H₂ ξ₁ ξ₂ =
      Matrix.of fun x y ↦
        match x, y with
        | .inl u, .inl v => if u = ξ₁ ∧ H₁.Adj u v then -(1 / (H₁.degree u : ℝ) ^ 2) else 0
        | .inr w, .inr z => if w = ξ₂ ∧ H₂.Adj w z then -(1 / (H₂.degree w : ℝ) ^ 2) else 0
        | .inl u, .inr w => if u = ξ₁ ∧ w = ξ₂ then 1 / (H₁.degree ξ₁ : ℝ) else 0
        | .inr w, .inl u => if w = ξ₂ ∧ u = ξ₁ then 1 / (H₂.degree ξ₂ : ℝ) else 0 := rfl

@[simp, grind =]
theorem bridgeWalkOne_apply (x y : V₁ ⊕ V₂) :
    bridgeWalkOne H₁ H₂ ξ₁ ξ₂ x y =
      match x, y with
      | .inl u, .inl v => if u = ξ₁ ∧ H₁.Adj u v then -(1 / (H₁.degree u : ℝ) ^ 2) else 0
      | .inr w, .inr z => if w = ξ₂ ∧ H₂.Adj w z then -(1 / (H₂.degree w : ℝ) ^ 2) else 0
      | .inl u, .inr w => if u = ξ₁ ∧ w = ξ₂ then 1 / (H₁.degree ξ₁ : ℝ) else 0
      | .inr w, .inl u => if w = ξ₂ ∧ u = ξ₁ then 1 / (H₂.degree ξ₂ : ℝ) else 0 := rfl

private lemma abs_inv_add_sub_le {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 ≤ ε) :
    |1 / (d + ε) - (1 / d + ε * -(1 / d ^ 2))| ≤ ε ^ 2 := by
  have hd_pos : 0 < d := by linarith
  have hde_pos : 0 < d + ε := by linarith
  have hdiff :
      1 / (d + ε) - (1 / d + ε * -(1 / d ^ 2)) = ε ^ 2 / (d ^ 2 * (d + ε)) := by
    field_simp [hd_pos.ne', hde_pos.ne']
    ring
  rw [hdiff, abs_of_nonneg (by positivity)]
  have hden : 1 ≤ d ^ 2 * (d + ε) := by nlinarith
  exact div_le_self (sq_nonneg ε) hden

private lemma abs_div_add_sub_le {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 ≤ ε) :
    |ε / (d + ε) - ε * (1 / d)| ≤ ε ^ 2 := by
  have hd_pos : 0 < d := by linarith
  have hde_pos : 0 < d + ε := by linarith
  have hdiff : ε / (d + ε) - ε * (1 / d) = -(ε ^ 2 / (d * (d + ε))) := by
    field_simp [hd_pos.ne', hde_pos.ne']
    ring
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  have hden : 1 ≤ d * (d + ε) := by nlinarith
  exact div_le_self (sq_nonneg ε) hden

/-- Uniform second-order remainder bound for the random walk perturbation expansion:
`|(W(ε) - (W^{(0)} + ε W^{(1)}))_{x, y}| ≤ ε^2` for all `0 ≤ ε` and all `x, y : V₁ ⊕ V₂`. -/
theorem abs_bridgeWalkMatrix_sub_expansion_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 ≤ ε) (x y : V₁ ⊕ V₂) :
    |bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε x y -
        (bridgeWalkZero H₁ H₂ x y + ε * bridgeWalkOne H₁ H₂ ξ₁ ξ₂ x y)| ≤ ε ^ 2 := by
  rw [bridgeWalkMatrix_eq_cases, bridgeWalkOne_apply]
  rcases x with u | w <;> rcases y with v | z
  · simp only [bridgeWalkZero_apply_inl_inl]
    have hd : (1 : ℝ) ≤ (H₁.degree u : ℝ) := by
      exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ u
    by_cases hadj : H₁.Adj u v
    · by_cases hu : u = ξ₁
      · subst hu
        simp only [hadj, ↓reduceIte]
        exact abs_inv_add_sub_le hd hε
      · simp [hadj, hu, sq_nonneg]
    · simp [hadj, sq_nonneg]
  · simp only [bridgeWalkZero_apply_inl_inr, zero_add]
    have hd : (1 : ℝ) ≤ (H₁.degree ξ₁ : ℝ) := by
      exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ ξ₁
    by_cases hcond : u = ξ₁ ∧ z = ξ₂
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [↓reduceIte, and_self]
      exact abs_div_add_sub_le hd hε
    · simp [hcond, sq_nonneg]
  · simp only [bridgeWalkZero_apply_inr_inl, zero_add]
    have hd : (1 : ℝ) ≤ (H₂.degree ξ₂ : ℝ) := by
      exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ ξ₂
    by_cases hcond : w = ξ₂ ∧ v = ξ₁
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [↓reduceIte, and_self]
      exact abs_div_add_sub_le hd hε
    · simp [hcond, sq_nonneg]
  · simp only [bridgeWalkZero_apply_inr_inr]
    have hd : (1 : ℝ) ≤ (H₂.degree w : ℝ) := by
      exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ w
    by_cases hadj : H₂.Adj w z
    · by_cases hw : w = ξ₂
      · subst hw
        simp only [hadj, ↓reduceIte]
        exact abs_inv_add_sub_le hd hε
      · simp [hadj, hw, sq_nonneg]
    · simp [hadj, sq_nonneg]

/-- Reversible stationary distribution `π_H(x) = deg_H(x) / |A(H)|` of simple random walk on
`H`. -/
noncomputable def stationaryDist {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) : ℝ :=
  (H.degree x : ℝ) / (Fintype.card H.Dart : ℝ)

@[simp, grind =]
theorem stationaryDist_apply {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    stationaryDist H x = (H.degree x : ℝ) / (Fintype.card H.Dart : ℝ) := rfl

/-- Sum of `stationaryDist H` over all vertices of a connected graph `H` (`2 ≤ |V|`) equals `1`.
-/
theorem sum_stationaryDist {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    ∑ x : V, stationaryDist H x = 1 := by
  classical
  simp_rw [stationaryDist_apply, ← Finset.sum_div]
  have hsum_deg : (∑ x : V, (H.degree x : ℝ)) = (Fintype.card H.Dart : ℝ) := by
    have hd (u : V) : (∑ d : H.Dart, if d.fst = u then (1 : ℝ) else 0) = (H.degree u : ℝ) := by
      simpa using H.weightedMeasure_one u
    simp_rw [← hd]
    rw [Finset.sum_comm]
    simp
  obtain ⟨v₀⟩ := hconn.nonempty
  have hdeg0 := hconn.degree_pos_of_two_le_card h2 v₀
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (H.card_neighborFinset_eq_degree v₀ ▸ hdeg0)
  have hpos : (0 : ℝ) < Fintype.card H.Dart := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      ⟨(⟨(v₀, w₀), (H.mem_neighborFinset v₀ w₀).mp hw₀⟩ : H.Dart)⟩
  rw [hsum_deg, div_self hpos.ne']

/-- Rank-1 stationary projection `Π_H = |1_V⟩⟨π_H|` on `V`. -/
noncomputable def stationaryProj {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Matrix V V ℝ :=
  Matrix.of fun _ y ↦ stationaryDist H y

@[simp, grind =]
theorem stationaryProj_apply {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V) :
    stationaryProj H x y = stationaryDist H y := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- Block-diagonal eigenprojection `Π = fromBlocks Π₁ 0 0 Π₂` onto `ker (W^{(0)} - I)`. -/
noncomputable def bridgeProj : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  Matrix.fromBlocks (stationaryProj H₁) 0 0 (stationaryProj H₂)

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- Definitional expansion of `bridgeProj`. -/
theorem bridgeProj_def :
    bridgeProj H₁ H₂ = Matrix.fromBlocks (stationaryProj H₁) 0 0 (stationaryProj H₂) := rfl

/-- Reduced first-order perturbation operator `W^{(1)}_tilde = Π * W^{(1)} * Π`. -/
noncomputable def reducedWalkOne : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  bridgeProj H₁ H₂ * bridgeWalkOne H₁ H₂ ξ₁ ξ₂ * bridgeProj H₁ H₂

/-- Definitional expansion of `reducedWalkOne`. -/
theorem reducedWalkOne_def :
    reducedWalkOne H₁ H₂ ξ₁ ξ₂ =
      bridgeProj H₁ H₂ * bridgeWalkOne H₁ H₂ ξ₁ ξ₂ * bridgeProj H₁ H₂ := rfl

private lemma card_dart_pos_of_connected {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    (0 : ℝ) < Fintype.card H.Dart := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hdeg0 := hconn.degree_pos_of_two_le_card h2 v₀
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (H.card_neighborFinset_eq_degree v₀ ▸ hdeg0)
  exact_mod_cast Fintype.card_pos_iff.mpr
    ⟨(⟨(v₀, w₀), (H.mem_neighborFinset v₀ w₀).mp hw₀⟩ : H.Dart)⟩

private lemma sum_proj_mul_walkOne_inl
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁) (u : V₁) (y : V₁ ⊕ V₂) :
    (∑ k : V₁ ⊕ V₂,
        bridgeProj H₁ H₂ (.inl u) k * bridgeWalkOne H₁ H₂ ξ₁ ξ₂ k y) =
      match y with
      | .inl v => if H₁.Adj ξ₁ v then -1 / ((Fintype.card H₁.Dart : ℝ) * H₁.degree ξ₁) else 0
      | .inr w => if w = ξ₂ then 1 / (Fintype.card H₁.Dart : ℝ) else 0 := by
  rw [Fintype.sum_sum_type]
  have h2_zero :
      (∑ w : V₂, bridgeProj H₁ H₂ (.inl u) (.inr w) * bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inr w) y) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ by simp [bridgeProj_def]
  rw [h2_zero, add_zero]
  have hdeg1 : (0 : ℝ) < H₁.degree ξ₁ := by
    exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ ξ₁
  have hcard1 : (0 : ℝ) < Fintype.card H₁.Dart := card_dart_pos_of_connected H₁ hconn₁ h2₁
  rcases y with v' | w'
  · have hsingle :
        (∑ v : V₁, bridgeProj H₁ H₂ (.inl u) (.inl v) *
            bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inl v) (.inl v')) =
          bridgeProj H₁ H₂ (.inl u) (.inl ξ₁) *
            bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inl ξ₁) (.inl v') := by
      refine Finset.sum_eq_single ξ₁ (fun v _ hv ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      simp [bridgeWalkOne_apply, hv]
    rw [hsingle, bridgeProj_def, Matrix.fromBlocks_apply₁₁, stationaryProj_apply,
      stationaryDist_apply, bridgeWalkOne_apply]
    by_cases hadj : H₁.Adj ξ₁ v'
    · simp only [hadj, and_self, ↓reduceIte]
      field_simp [hdeg1.ne', hcard1.ne']
    · simp [hadj]
  · have hsingle :
        (∑ v : V₁, bridgeProj H₁ H₂ (.inl u) (.inl v) *
            bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inl v) (.inr w')) =
          bridgeProj H₁ H₂ (.inl u) (.inl ξ₁) *
            bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inl ξ₁) (.inr w') := by
      refine Finset.sum_eq_single ξ₁ (fun v _ hv ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      simp [bridgeWalkOne_apply, hv]
    rw [hsingle, bridgeProj_def, Matrix.fromBlocks_apply₁₁, stationaryProj_apply,
      stationaryDist_apply, bridgeWalkOne_apply]
    by_cases hw : w' = ξ₂
    · simp only [hw, and_self, ↓reduceIte]
      field_simp [hdeg1.ne', hcard1.ne']
    · simp [hw]

private lemma sum_proj_mul_walkOne_inr
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) (w : V₂) (y : V₁ ⊕ V₂) :
    (∑ k : V₁ ⊕ V₂,
        bridgeProj H₁ H₂ (.inr w) k * bridgeWalkOne H₁ H₂ ξ₁ ξ₂ k y) =
      match y with
      | .inl v => if v = ξ₁ then 1 / (Fintype.card H₂.Dart : ℝ) else 0
      | .inr z => if H₂.Adj ξ₂ z then -1 / ((Fintype.card H₂.Dart : ℝ) * H₂.degree ξ₂) else 0 := by
  rw [Fintype.sum_sum_type]
  have h1_zero :
      (∑ v : V₁, bridgeProj H₁ H₂ (.inr w) (.inl v) * bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inl v) y) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp [bridgeProj_def]
  rw [h1_zero, zero_add]
  have hdeg2 : (0 : ℝ) < H₂.degree ξ₂ := by
    exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ ξ₂
  have hcard2 : (0 : ℝ) < Fintype.card H₂.Dart := card_dart_pos_of_connected H₂ hconn₂ h2₂
  rcases y with v' | z'
  · have hsingle :
        (∑ z : V₂, bridgeProj H₁ H₂ (.inr w) (.inr z) *
            bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inr z) (.inl v')) =
          bridgeProj H₁ H₂ (.inr w) (.inr ξ₂) *
            bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inr ξ₂) (.inl v') := by
      refine Finset.sum_eq_single ξ₂ (fun z _ hz ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      simp [bridgeWalkOne_apply, hz]
    rw [hsingle, bridgeProj_def, Matrix.fromBlocks_apply₂₂, stationaryProj_apply,
      stationaryDist_apply, bridgeWalkOne_apply]
    by_cases hv : v' = ξ₁
    · simp only [hv, and_self, ↓reduceIte]
      field_simp [hdeg2.ne', hcard2.ne']
    · simp [hv]
  · have hsingle :
        (∑ z : V₂, bridgeProj H₁ H₂ (.inr w) (.inr z) *
            bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inr z) (.inr z')) =
          bridgeProj H₁ H₂ (.inr w) (.inr ξ₂) *
            bridgeWalkOne H₁ H₂ ξ₁ ξ₂ (.inr ξ₂) (.inr z') := by
      refine Finset.sum_eq_single ξ₂ (fun z _ hz ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      simp [bridgeWalkOne_apply, hz]
    rw [hsingle, bridgeProj_def, Matrix.fromBlocks_apply₂₂, stationaryProj_apply,
      stationaryDist_apply, bridgeWalkOne_apply]
    by_cases hadj : H₂.Adj ξ₂ z'
    · simp only [hadj, and_self, ↓reduceIte]
      field_simp [hdeg2.ne', hcard2.ne']
    · simp [hadj]

/-- Left factor `(1/|A₁| ⋅ 1_{V₁}, -1/|A₂| ⋅ 1_{V₂})` of the rank-1 reduced operator
`W^{(1)}_tilde`. -/
noncomputable def reducedWalkOneLeft : V₁ ⊕ V₂ → ℝ :=
  Sum.elim (fun _ ↦ 1 / (Fintype.card H₁.Dart : ℝ))
    (fun _ ↦ -(1 / (Fintype.card H₂.Dart : ℝ)))

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem reducedWalkOneLeft_inl (u : V₁) :
    reducedWalkOneLeft H₁ H₂ (.inl u) = 1 / (Fintype.card H₁.Dart : ℝ) := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem reducedWalkOneLeft_inr (w : V₂) :
    reducedWalkOneLeft H₁ H₂ (.inr w) = -(1 / (Fintype.card H₂.Dart : ℝ)) := rfl

/-- Right factor `(-π₁, π₂)` of the rank-1 reduced operator `W^{(1)}_tilde`. -/
noncomputable def stationaryDiffVec : V₁ ⊕ V₂ → ℝ :=
  Sum.elim (fun u ↦ -stationaryDist H₁ u) (fun w ↦ stationaryDist H₂ w)

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem stationaryDiffVec_inl (u : V₁) :
    stationaryDiffVec H₁ H₂ (.inl u) = -stationaryDist H₁ u := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem stationaryDiffVec_inr (w : V₂) :
    stationaryDiffVec H₁ H₂ (.inr w) = stationaryDist H₂ w := rfl

/-- Unperturbed second eigenvector `u₀ = (-|A₂| ⋅ 1_{V₁}, |A₁| ⋅ 1_{V₂})` of `W^{(1)}_tilde`
in `Ran(Π)`. -/
noncomputable def unperturbedDiffVec : V₁ ⊕ V₂ → ℝ :=
  Sum.elim (fun _ ↦ -(Fintype.card H₂.Dart : ℝ)) (fun _ ↦ (Fintype.card H₁.Dart : ℝ))

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem unperturbedDiffVec_inl (u : V₁) :
    unperturbedDiffVec H₁ H₂ (.inl u) = -(Fintype.card H₂.Dart : ℝ) := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem unperturbedDiffVec_inr (w : V₂) :
    unperturbedDiffVec H₁ H₂ (.inr w) = (Fintype.card H₁.Dart : ℝ) := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- The all-ones vector lies in the range of `Π`: `Π *ᵥ 1 = 1`. -/
theorem bridgeProj_mulVec_one
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    bridgeProj H₁ H₂ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  classical
  ext x
  rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type]
  simp_rw [Matrix.row_apply]
  rcases x with u | w
  · have h2 : (∑ z : V₂, bridgeProj H₁ H₂ (.inl u) (.inr z) * 1) = 0 :=
      Finset.sum_eq_zero fun z _ ↦ by simp [bridgeProj_def]
    rw [h2, add_zero]
    simpa [bridgeProj_def] using sum_stationaryDist H₁ hconn₁ h2₁
  · have h1 : (∑ v : V₁, bridgeProj H₁ H₂ (.inr w) (.inl v) * 1) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by simp [bridgeProj_def]
    rw [h1, zero_add]
    simpa [bridgeProj_def] using sum_stationaryDist H₂ hconn₂ h2₂

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- `unperturbedDiffVec` lies in `Ran(Π)`: `Π *ᵥ u₀ = u₀`. -/
theorem bridgeProj_mulVec_unperturbedDiffVec
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    bridgeProj H₁ H₂ *ᵥ unperturbedDiffVec H₁ H₂ = unperturbedDiffVec H₁ H₂ := by
  classical
  ext x
  rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type]
  simp_rw [Matrix.row_apply]
  rcases x with u | w
  · have h2 : (∑ z : V₂, bridgeProj H₁ H₂ (.inl u) (.inr z) *
        unperturbedDiffVec H₁ H₂ (.inr z)) = 0 :=
      Finset.sum_eq_zero fun z _ ↦ by simp [bridgeProj_def]
    rw [h2, add_zero]
    simp only [bridgeProj_def, Matrix.fromBlocks_apply₁₁, stationaryProj_apply,
      unperturbedDiffVec_inl, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul,
      sum_stationaryDist H₁ hconn₁ h2₁, one_mul]
  · have h1 : (∑ v : V₁, bridgeProj H₁ H₂ (.inr w) (.inl v) *
        unperturbedDiffVec H₁ H₂ (.inl v)) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by simp [bridgeProj_def]
    rw [h1, zero_add]
    simp only [bridgeProj_def, Matrix.fromBlocks_apply₂₂, stationaryProj_apply,
      unperturbedDiffVec_inr, ← Finset.sum_mul, sum_stationaryDist H₂ hconn₂ h2₂, one_mul]

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- Idempotence of the eigenprojection `Π * Π = Π`. -/
theorem bridgeProj_mul_self
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    bridgeProj H₁ H₂ * bridgeProj H₁ H₂ = bridgeProj H₁ H₂ := by
  classical
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases x with u | w <;> rcases y with v | z
  · have h2 : (∑ k : V₂, bridgeProj H₁ H₂ (.inl u) (.inr k) *
        bridgeProj H₁ H₂ (.inr k) (.inl v)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [bridgeProj_def]
    rw [h2, add_zero]
    simp only [bridgeProj_def, Matrix.fromBlocks_apply₁₁, stationaryProj_apply, ← Finset.sum_mul,
      sum_stationaryDist H₁ hconn₁ h2₁, one_mul]
  · simp [bridgeProj_def]
  · simp [bridgeProj_def]
  · have h1 : (∑ k : V₁, bridgeProj H₁ H₂ (.inr w) (.inl k) *
        bridgeProj H₁ H₂ (.inl k) (.inr z)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [bridgeProj_def]
    rw [h1, zero_add]
    simp only [bridgeProj_def, Matrix.fromBlocks_apply₂₂, stationaryProj_apply, ← Finset.sum_mul,
      sum_stationaryDist H₂ hconn₂ h2₂, one_mul]

private lemma sum_adj_eq_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ξ : V) (c : ℝ) :
    (∑ v : V, (if H.Adj ξ v then c else 0)) = (H.degree ξ : ℝ) * c := by
  classical
  have hfilt : (Finset.univ.filter fun v : V ↦ H.Adj ξ v) = H.neighborFinset ξ := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, H.card_neighborFinset_eq_degree ξ, nsmul_eq_mul]

/-- Rank-1 outer-product formula for the reduced perturbation operator:
`W^{(1)}_tilde = reducedWalkOneLeft ⬝ᵥᵀ stationaryDiffVec` (Section 5 of `main.tex`). -/
theorem reducedWalkOne_eq_rankOne
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    reducedWalkOne H₁ H₂ ξ₁ ξ₂ =
      Matrix.vecMulVec (reducedWalkOneLeft H₁ H₂) (stationaryDiffVec H₁ H₂) := by
  have hdeg1 : (0 : ℝ) < H₁.degree ξ₁ := by
    exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ ξ₁
  have hdeg2 : (0 : ℝ) < H₂.degree ξ₂ := by
    exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ ξ₂
  have hcard1 : (0 : ℝ) < Fintype.card H₁.Dart := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have hcard2 : (0 : ℝ) < Fintype.card H₂.Dart := card_dart_pos_of_connected H₂ hconn₂ h2₂
  ext x y
  rw [reducedWalkOne_def, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hrow : ∀ k : V₁ ⊕ V₂,
      (bridgeProj H₁ H₂ * bridgeWalkOne H₁ H₂ ξ₁ ξ₂) x k =
        ∑ m : V₁ ⊕ V₂, bridgeProj H₁ H₂ x m * bridgeWalkOne H₁ H₂ ξ₁ ξ₂ m k := fun _ ↦ rfl
  simp_rw [hrow]
  rcases x with u | w
  · simp_rw [sum_proj_mul_walkOne_inl H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ u]
    rw [Fintype.sum_sum_type]
    rcases y with v' | w'
    · have h2 : (∑ k : V₂, (if k = ξ₂ then 1 / (Fintype.card H₁.Dart : ℝ) else 0) *
          bridgeProj H₁ H₂ (.inr k) (.inl v')) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [bridgeProj_def]
      rw [h2, add_zero]
      simp only [bridgeProj_def, Matrix.fromBlocks_apply₁₁, stationaryProj_apply,
        ← Finset.sum_mul, sum_adj_eq_degree H₁ ξ₁, reducedWalkOneLeft_inl, stationaryDiffVec_inl]
      field_simp [hdeg1.ne', hcard1.ne']
    · have h1 : (∑ k : V₁, (if H₁.Adj ξ₁ k then
          -1 / ((Fintype.card H₁.Dart : ℝ) * H₁.degree ξ₁) else 0) *
          bridgeProj H₁ H₂ (.inl k) (.inr w')) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [bridgeProj_def]
      rw [h1, zero_add]
      have hs : (∑ k : V₂, (if k = ξ₂ then 1 / (Fintype.card H₁.Dart : ℝ) else 0) *
          bridgeProj H₁ H₂ (.inr k) (.inr w')) =
          (1 / (Fintype.card H₁.Dart : ℝ)) * bridgeProj H₁ H₂ (.inr ξ₂) (.inr w') := by
        rw [Finset.sum_eq_single ξ₂ (fun k _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hs, bridgeProj_def, Matrix.fromBlocks_apply₂₂, stationaryProj_apply,
        reducedWalkOneLeft_inl, stationaryDiffVec_inr]
  · simp_rw [sum_proj_mul_walkOne_inr H₁ H₂ ξ₁ ξ₂ hconn₂ h2₂ w]
    rw [Fintype.sum_sum_type]
    rcases y with v' | w'
    · have h2 : (∑ k : V₂, (if H₂.Adj ξ₂ k then
          -1 / ((Fintype.card H₂.Dart : ℝ) * H₂.degree ξ₂) else 0) *
          bridgeProj H₁ H₂ (.inr k) (.inl v')) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [bridgeProj_def]
      rw [h2, add_zero]
      have hs : (∑ k : V₁, (if k = ξ₁ then 1 / (Fintype.card H₂.Dart : ℝ) else 0) *
          bridgeProj H₁ H₂ (.inl k) (.inl v')) =
          (1 / (Fintype.card H₂.Dart : ℝ)) * bridgeProj H₁ H₂ (.inl ξ₁) (.inl v') := by
        rw [Finset.sum_eq_single ξ₁ (fun k _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hs, bridgeProj_def, Matrix.fromBlocks_apply₁₁, stationaryProj_apply,
        reducedWalkOneLeft_inr, stationaryDiffVec_inl]
      ring
    · have h1 : (∑ k : V₁, (if k = ξ₁ then 1 / (Fintype.card H₂.Dart : ℝ) else 0) *
          bridgeProj H₁ H₂ (.inl k) (.inr w')) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [bridgeProj_def]
      rw [h1, zero_add]
      simp only [bridgeProj_def, Matrix.fromBlocks_apply₂₂, stationaryProj_apply,
        ← Finset.sum_mul, sum_adj_eq_degree H₂ ξ₂, reducedWalkOneLeft_inr, stationaryDiffVec_inr]
      field_simp [hdeg2.ne', hcard2.ne']

private lemma mulVec_vecMulVec {α : Type*} [Fintype α] (u v w : α → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext x
  simp only [Matrix.mulVec_apply, Matrix.row_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- The stationary all-ones vector lies in the kernel of `W^{(1)}_tilde`. -/
theorem reducedWalkOne_mulVec_one
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    reducedWalkOne H₁ H₂ ξ₁ ξ₂ *ᵥ (fun _ ↦ 1) = 0 := by
  rw [reducedWalkOne_eq_rankOne H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂, mulVec_vecMulVec]
  have hdot : stationaryDiffVec H₁ H₂ ⬝ᵥ (fun _ ↦ 1) = 0 := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [stationaryDiffVec_inl, stationaryDiffVec_inr, mul_one, Finset.sum_neg_distrib,
      sum_stationaryDist H₁ hconn₁ h2₁, sum_stationaryDist H₂ hconn₂ h2₂, neg_add_cancel]
  rw [hdot, zero_smul]

/-- `unperturbedDiffVec` is an exact eigenvector of the reduced operator `W^{(1)}_tilde` with
eigenvalue `-(1 / |A₁| + 1 / |A₂|)`. -/
theorem reducedWalkOne_mulVec_unperturbedDiffVec
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    reducedWalkOne H₁ H₂ ξ₁ ξ₂ *ᵥ unperturbedDiffVec H₁ H₂ =
      (-(1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ))) •
        unperturbedDiffVec H₁ H₂ := by
  have hcard1 : (0 : ℝ) < Fintype.card H₁.Dart := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have hcard2 : (0 : ℝ) < Fintype.card H₂.Dart := card_dart_pos_of_connected H₂ hconn₂ h2₂
  rw [reducedWalkOne_eq_rankOne H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂, mulVec_vecMulVec]
  have hdot :
      stationaryDiffVec H₁ H₂ ⬝ᵥ unperturbedDiffVec H₁ H₂ =
        (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [stationaryDiffVec_inl, stationaryDiffVec_inr, unperturbedDiffVec_inl,
      unperturbedDiffVec_inr, neg_mul, mul_neg, neg_neg, ← Finset.sum_mul,
      sum_stationaryDist H₁ hconn₁ h2₁, sum_stationaryDist H₂ hconn₂ h2₂, one_mul, add_comm]
  rw [hdot]
  ext (u | w)
  · simp only [Pi.smul_apply, smul_eq_mul, reducedWalkOneLeft_inl, unperturbedDiffVec_inl]
    field_simp [hcard1.ne', hcard2.ne']
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, reducedWalkOneLeft_inr, unperturbedDiffVec_inr]
    field_simp [hcard1.ne', hcard2.ne']
    ring

/-- The unique nonzero eigenvalue of `W^{(1)}_tilde` is `-(1 / |A₁| + 1 / |A₂|)`. -/
theorem reducedWalkOne_eigenvalue_eq_of_ne_zero
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {v : V₁ ⊕ V₂ → ℝ} (hv : v ≠ 0) {μ : ℝ} (hμ : μ ≠ 0)
    (heig : reducedWalkOne H₁ H₂ ξ₁ ξ₂ *ᵥ v = μ • v) :
    μ = -(1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ)) := by
  have hcard1 : (0 : ℝ) < Fintype.card H₁.Dart := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have hcard2 : (0 : ℝ) < Fintype.card H₂.Dart := card_dart_pos_of_connected H₂ hconn₂ h2₂
  rw [reducedWalkOne_eq_rankOne H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂, mulVec_vecMulVec] at heig
  set c : ℝ := stationaryDiffVec H₁ H₂ ⬝ᵥ v
  have hc_ne : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at heig
    exact hv ((smul_eq_zero.mp heig.symm).resolve_left hμ)
  have hdotL :
      stationaryDiffVec H₁ H₂ ⬝ᵥ reducedWalkOneLeft H₁ H₂ =
        -(1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ)) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [stationaryDiffVec_inl, stationaryDiffVec_inr, reducedWalkOneLeft_inl,
      reducedWalkOneLeft_inr, neg_mul, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul,
      sum_stationaryDist H₁ hconn₁ h2₁, sum_stationaryDist H₂ hconn₂ h2₂, one_mul]
    ring
  have hdot1 : c • μ = c * (stationaryDiffVec H₁ H₂ ⬝ᵥ reducedWalkOneLeft H₁ H₂) := by
    have hv_eq : v = (c / μ) • reducedWalkOneLeft H₁ H₂ := by
      ext x
      have hx := congrFun heig x
      simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      field_simp [hμ] at hx ⊢
      linarith
    calc c • μ = μ * (stationaryDiffVec H₁ H₂ ⬝ᵥ v) := by simp [c]; ring
      _ = μ * ((c / μ) * (stationaryDiffVec H₁ H₂ ⬝ᵥ reducedWalkOneLeft H₁ H₂)) := by
            conv_lhs => rw [hv_eq, dotProduct_smul, smul_eq_mul]
      _ = c * (stationaryDiffVec H₁ H₂ ⬝ᵥ reducedWalkOneLeft H₁ H₂) := by
            field_simp [hμ]
  rw [hdotL, smul_eq_mul] at hdot1
  exact mul_left_cancel₀ hc_ne hdot1

end PerturbationExpansion

end Papers.arxiv_2511_12872

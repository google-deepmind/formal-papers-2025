module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Xi Wang, "$p$-adic alternated Julia
   sets", arXiv:2507.02133, https://arxiv.org/abs/2507.02133v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02133.ComplexAlternated

/-!
# Escape-Time Visualization Algorithm and Connectivity Regime Witnesses

This module formalizes the complex alternated Julia-set escape-time visualization algorithm
(Subsection 3.3, Algorithm 1), its parity-swap discrepancy and parity-repaired loop, and explicit
distinct-parameter witnesses realizing all three topological connectivity regimes, proved under
standard Lean axioms:

- Pixel coordinate grid `alternatedGridPoint`, literal parity-branching inner step
  `alternatedAlgStep`, loop `alternatedAlgLoop`, iteration counter `alternatedEscapeIter`, and
  2D grid `alternatedEscapeImage`, proving that starting from `iter = 0` traces the swapped
  alternated sequence $P_{c_2 c_1}(z_0)$ and characterizes membership in $K_{c_2 c_1}$ above
  `alternatedEscapeThreshold`.
- Explicit counterexample at $(c_1, c_2) = (-1, 0)$ and initial point $z_0 = i$ (`Complex.I`):
  $i \in K_{0, -1}$ yet $i \notin K_{-1, 0}$
  (`complexAlternatedFilledJuliaSet_swap_ne_neg_one_zero`), so Algorithm 1 as written returns
  `maxIter` for every `maxIter : ℕ` even though $P_{-1, 0}(i)$ escapes to infinity
  (`alternatedEscapeIter_false_nonEscape_neg_one_zero`).
- Parity-repaired step `alternatedRepairedAlgStep`, loop `alternatedRepairedAlgLoop`, escape counter
  `alternatedRepairedEscapeIter`, and 2D grid `alternatedRepairedEscapeImage` (branching on even
  `iter % 2 = 0` for $z^2 + c_1$ and odd `iter` for $z^2 + c_2$), proving exact trace agreement with
  $P_{c_1 c_2}(z_0)$ and soundness/completeness for $K_{c_1 c_2}$
  (`mem_complexAlternatedFilledJuliaSet_iff_repairedEscapeIter`).
- Explicit distinct-parameter witnesses ($c_1 \ne c_2$) realizing connected ($(-1, 0)$), totally
  disconnected Cantor Fatou dust ($(2, 3)$), and disconnected yet not totally disconnected
  ($(-3, -9)$) complex alternated Julia sets
  (`exists_three_connectivity_regimes_complexAlternatedJuliaSet`).

## Main declarations

- `alternatedGridPoint`, `alternatedAlgStep`, `alternatedAlgLoop`, `alternatedEscapeIter`,
  `alternatedEscapeImage`, `alternatedEscapeThreshold`,
  `mem_complexAlternatedFilledJuliaSet_swap_iff_alternatedEscapeIter`.
- `complexAlternatedFilledJuliaSet_swap_ne_neg_one_zero`,
  `alternatedEscapeIter_false_nonEscape_neg_one_zero`.
- `alternatedRepairedAlgStep`, `alternatedRepairedAlgLoop`, `alternatedRepairedEscapeIter`,
  `alternatedRepairedEscapeImage`, `alternatedRepairedEscapeThreshold`,
  `mem_complexAlternatedFilledJuliaSet_iff_repairedEscapeIter`.
- `isConnected_complexAlternatedJuliaSet_neg_one_zero`,
  `isCantorSet_complexAlternatedJuliaSet_two_three`,
  `disconnected_not_totallyDisconnected_complexAlternatedJuliaSet`,
  `exists_three_connectivity_regimes_complexAlternatedJuliaSet`.

## Source correspondence

Corresponds to Subsection 3.3 (lines 427–478) of Rui-Xi Wang, *$p$-adic alternated Julia sets*,
`arXiv:2507.02133v2` (`Review.tex`):

- Algorithm 1 (`\label{alg:pseudocode}`, lines 430–457): `alternatedGridPoint`, `alternatedAlgStep`,
  `alternatedAlgLoop`, `alternatedEscapeIter`, `alternatedEscapeImage`,
  `alternatedAlgStep_complexAlternatedSeq_swap`, `alternatedAlgLoop_fst_eq`,
  `alternatedEscapeIter_eq_maxIter_iff`, `alternatedEscapeThreshold`,
  `mem_complexAlternatedFilledJuliaSet_swap_iff_alternatedEscapeIter`,
  `complexAlternatedFilledJuliaSet_swap_ne_neg_one_zero`,
  `alternatedEscapeIter_false_nonEscape_neg_one_zero`, `alternatedRepairedAlgStep`,
  `alternatedRepairedAlgLoop`, `alternatedRepairedEscapeIter`, `alternatedRepairedEscapeImage`,
  `alternatedRepairedEscapeThreshold`,
  `mem_complexAlternatedFilledJuliaSet_iff_repairedEscapeIter`.
- Distinct-parameter connectivity-regime witnesses ($c_1 \ne c_2$, lines 429 and 459–478; the three
  empirical Colab plot caption parameter pairs in Figures 2–4 lack `.eps` plot files in the arXiv
  source and are not numerically certified in Lean):
  `isConnected_complexAlternatedJuliaSet_neg_one_zero`,
  `isCantorSet_complexAlternatedJuliaSet_two_three`,
  `disconnected_not_totallyDisconnected_complexAlternatedJuliaSet`,
  `exists_three_connectivity_regimes_complexAlternatedJuliaSet`.

## Formalization Notes

1. **Algorithm 1 (`\label{alg:pseudocode}`, `arXiv:2507.02133v2`, `Review.tex`, lines 442–449)**:
   - Starting at `iter = 0` and branching `if iter is odd then z ← z^2 + c₁ else z ← z^2 + c₂`
     applies $z^2 + c_2$ at even `iter` and $z^2 + c_1$ at odd `iter`, tracing the swapped sequence
     $P_{c_2 c_1}(z_0)$ (`alternatedAlgStep_complexAlternatedSeq_swap`,
     `mem_complexAlternatedFilledJuliaSet_swap_iff_alternatedEscapeIter`) rather than
     $P_{c_1 c_2}(z_0)$.
   - For $(c_1, c_2) = (-1, 0)$ and $z_0 = i$, $P_{0, -1}(i)$ stays inside $\{i, -1, 0\}$ whereas
     $P_{-1, 0}(i)$ has $z_2 = 4$ and escapes to infinity, so $K_{0, -1} \ne K_{-1, 0}$ and
     Algorithm 1 as written fails to detect escape of $i \notin K_{-1, 0}$
     (`complexAlternatedFilledJuliaSet_swap_ne_neg_one_zero`,
     `alternatedEscapeIter_false_nonEscape_neg_one_zero`).
   - Branching on even `iter % 2 = 0` (`alternatedRepairedAlgStep`, `alternatedRepairedAlgLoop`,
     `alternatedRepairedEscapeIter`) traces $P_{c_1 c_2}(z_0)$ directly and characterizes
     membership in $K_{c_1 c_2}$ (`mem_complexAlternatedFilledJuliaSet_iff_repairedEscapeIter`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_02133

open Bornology Filter Function Metric Polynomial Set
open scoped Polynomial Topology

/-! ### Escape-time visualization algorithm, parity repair, and connectivity regime witnesses -/

section VisualizationAlgorithmAndRegimeWitnesses

private lemma not_isBounded_iterate_of_two_mul_le {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hesc : ∀ z : ℂ, R ≤ ‖z‖ → 2 * ‖z‖ ≤ ‖f z‖) {z₀ : ℂ} (hz₀ : R ≤ ‖z₀‖) :
    ¬ IsBounded (Set.range fun n : ℕ ↦ f^[n] z₀) := fun hbdd ↦ by
  have hgrow : ∀ n : ℕ, R * (2 : ℝ) ^ n ≤ ‖f^[n] z₀‖ := fun n ↦ by
    induction n with
    | zero => simpa using hz₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hkR : R ≤ ‖f^[k] z₀‖ := (by nlinarith : R ≤ R * 2 ^ k).trans ih
      calc R * (2 : ℝ) ^ (k + 1) = 2 * (R * 2 ^ k) := by ring
        _ ≤ 2 * ‖f^[k] z₀‖ := by linarith
        _ ≤ ‖f (f^[k] z₀)‖ := hesc _ hkR
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hR)
    (C + 1)).exists
  linarith [hC _ ⟨n, rfl⟩, hgrow n]

/-- Complex pixel coordinate initialization mapping pixel indices $(x, y)$ to $\mathbb{C}$. -/
def alternatedGridPoint (width height : ℕ) (zoom centerX centerY : ℝ) (x y : ℕ) : ℂ :=
  ((((x : ℝ) - (width : ℝ) / 2) * zoom + centerX : ℝ) : ℂ) +
    Complex.I * ((((y : ℝ) - (height : ℝ) / 2) * zoom + centerY : ℝ) : ℂ)
/-- Real and imaginary parts of `alternatedGridPoint`. -/
@[simp] lemma re_im_alternatedGridPoint (width height : ℕ) (zoom centerX centerY : ℝ) (x y : ℕ) :
    (alternatedGridPoint width height zoom centerX centerY x y).re =
        ((x : ℝ) - (width : ℝ) / 2) * zoom + centerX ∧
      (alternatedGridPoint width height zoom centerX centerY x y).im =
        ((y : ℝ) - (height : ℝ) / 2) * zoom + centerY := by
  simp [alternatedGridPoint]

/-- Single parity-dependent update of the visualization inner loop as written in Algorithm 1:
applies $z \mapsto z^2 + c_1$ when `iter` is odd and $z \mapsto z^2 + c_2$ when `iter` is even. -/
def alternatedAlgStep (c₁ c₂ : ℂ) (iter : ℕ) (z : ℂ) : ℂ :=
  if iter % 2 = 1 then z ^ 2 + c₁ else z ^ 2 + c₂
/-- Definitional unfolding of `alternatedAlgStep`. -/
lemma alternatedAlgStep_def (c₁ c₂ : ℂ) (iter : ℕ) (z : ℂ) :
    alternatedAlgStep c₁ c₂ iter z = if iter % 2 = 1 then z ^ 2 + c₁ else z ^ 2 + c₂ := by rfl
/-- Starting from `iter = 0`, `alternatedAlgStep c₁ c₂` advances the swapped alternated sequence
`complexAlternatedSeq c₂ c₁ z₀` at every step $k \ge 0$. -/
theorem alternatedAlgStep_complexAlternatedSeq_swap (c₁ c₂ z₀ : ℂ) (k : ℕ) :
    alternatedAlgStep c₁ c₂ k (complexAlternatedSeq c₂ c₁ z₀ k) =
      complexAlternatedSeq c₂ c₁ z₀ (k + 1) := by
  rw [alternatedAlgStep_def, complexAlternatedSeq_def, alternatedSeq_succ]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [ite_eq_right (by omega : k % 2 ≠ 1), ite_eq_left hk, Complex.quadraticMap_def]
  · rw [ite_eq_left hk, ite_eq_right (by omega : k % 2 ≠ 0), Complex.quadraticMap_def]

private def alternatedAlgLoopAux (c₁ c₂ : ℂ) (threshold : ℝ) : ℕ → ℂ → ℕ → ℂ × ℕ
  | 0, z, iter => (z, iter)
  | rem + 1, z, iter =>
    let _ := Classical.propDecidable (‖z‖ < threshold)
    if ‖z‖ < threshold then
      alternatedAlgLoopAux c₁ c₂ threshold rem (alternatedAlgStep c₁ c₂ iter z) (iter + 1)
    else
      (z, iter)

/-- Inner `while` loop of the alternated Julia set visualization algorithm, updating `(z, iter)` by
`alternatedAlgStep` while `iter < maxIter` and `‖z‖ < threshold`. -/
def alternatedAlgLoop (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z : ℂ) (iter : ℕ) : ℂ × ℕ :=
  alternatedAlgLoopAux c₁ c₂ threshold (maxIter - iter) z iter
/-- Termination case `¬ iter < maxIter` for `alternatedAlgLoop`. -/
lemma alternatedAlgLoop_of_not_lt_maxIter (c₁ c₂ : ℂ) {maxIter : ℕ} (threshold : ℝ) (z : ℂ)
    {iter : ℕ} (h : ¬ iter < maxIter) :
    alternatedAlgLoop c₁ c₂ maxIter threshold z iter = (z, iter) := by
  rw [alternatedAlgLoop, show maxIter - iter = 0 by omega, alternatedAlgLoopAux]
/-- Termination case `¬ ‖z‖ < threshold` for `alternatedAlgLoop`. -/
lemma alternatedAlgLoop_of_not_norm_lt (c₁ c₂ : ℂ) (maxIter : ℕ) {threshold : ℝ} {z : ℂ}
    (iter : ℕ) (h : ¬ ‖z‖ < threshold) :
    alternatedAlgLoop c₁ c₂ maxIter threshold z iter = (z, iter) := by
  rw [alternatedAlgLoop]
  rcases maxIter - iter with _ | rem
  · rfl
  · dsimp only [alternatedAlgLoopAux]; exact ite_eq_right h
/-- Continuation step of `alternatedAlgLoop` when `iter < maxIter` and `‖z‖ < threshold`. -/
lemma alternatedAlgLoop_step (c₁ c₂ : ℂ) {maxIter : ℕ} {threshold : ℝ} {z : ℂ} {iter : ℕ}
    (h₁ : iter < maxIter) (h₂ : ‖z‖ < threshold) :
    alternatedAlgLoop c₁ c₂ maxIter threshold z iter =
      alternatedAlgLoop c₁ c₂ maxIter threshold (alternatedAlgStep c₁ c₂ iter z) (iter + 1) := by
  rw [alternatedAlgLoop, show maxIter - iter = (maxIter - (iter + 1)) + 1 by omega]
  dsimp only [alternatedAlgLoopAux]
  rw [ite_eq_left h₂, ← alternatedAlgLoop]
/-- Escape iteration count returned for $z_0 \in \mathbb{C}$ by the inner loop from `iter = 0`. -/
def alternatedEscapeIter (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z₀ : ℂ) : ℕ :=
  (alternatedAlgLoop c₁ c₂ maxIter threshold z₀ 0).2
/-- 2D escape-time image grid `Fin height → Fin width → ℕ` produced by Algorithm 1 as written. -/
def alternatedEscapeImage (width height : ℕ) (zoom centerX centerY : ℝ) (c₁ c₂ : ℂ)
    (maxIter : ℕ) (threshold : ℝ) : Fin height → Fin width → ℕ :=
  fun y x ↦ alternatedEscapeIter c₁ c₂ maxIter threshold
    (alternatedGridPoint width height zoom centerX centerY x.1 y.1)

private lemma alternatedAlgLoop_invariant (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z₀ : ℂ) :
    ∀ (rem iter : ℕ), rem + iter = maxIter →
      (∀ j < iter, ‖complexAlternatedSeq c₂ c₁ z₀ j‖ < threshold) →
      let out := alternatedAlgLoop c₁ c₂ maxIter threshold (complexAlternatedSeq c₂ c₁ z₀ iter) iter
      out.1 = complexAlternatedSeq c₂ c₁ z₀ out.2 ∧
        iter ≤ out.2 ∧ out.2 ≤ maxIter ∧
        (∀ k < out.2, ‖complexAlternatedSeq c₂ c₁ z₀ k‖ < threshold) ∧
        (out.2 < maxIter → threshold ≤ ‖complexAlternatedSeq c₂ c₁ z₀ out.2‖)
  | 0, iter, hsum, hprev => by
    have hge : ¬ iter < maxIter := by omega
    have heq : iter = maxIter := by omega
    dsimp only
    rw [alternatedAlgLoop_of_not_lt_maxIter c₁ c₂ threshold _ hge]
    exact ⟨rfl, le_rfl, heq.le, hprev, fun hlt ↦ absurd hlt hge⟩
  | rem + 1, iter, hsum, hprev => by
    have hlt_max : iter < maxIter := by omega
    dsimp only
    by_cases hnorm : ‖complexAlternatedSeq c₂ c₁ z₀ iter‖ < threshold
    · rw [alternatedAlgLoop_step c₁ c₂ hlt_max hnorm, alternatedAlgStep_complexAlternatedSeq_swap]
      obtain ⟨hfst, hle1, hle2, hall, hstop⟩ :=
        alternatedAlgLoop_invariant c₁ c₂ maxIter threshold z₀ rem (iter + 1) (by omega)
          (fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hprev j) fun hjeq ↦ hjeq ▸ hnorm)
      exact ⟨hfst, Nat.le_of_succ_le hle1, hle2, hall, hstop⟩
    · rw [alternatedAlgLoop_of_not_norm_lt c₁ c₂ maxIter iter hnorm]
      exact ⟨rfl, le_rfl, hlt_max.le, hprev, fun _ ↦ not_lt.mp hnorm⟩

/-- Final complex state `z` of `alternatedAlgLoop` from `(z₀, 0)` equals the
`alternatedEscapeIter`-th term of `complexAlternatedSeq c₂ c₁ z₀`. -/
theorem alternatedAlgLoop_fst_eq (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z₀ : ℂ) :
    (alternatedAlgLoop c₁ c₂ maxIter threshold z₀ 0).1 =
      complexAlternatedSeq c₂ c₁ z₀ (alternatedEscapeIter c₁ c₂ maxIter threshold z₀) :=
  (alternatedAlgLoop_invariant c₁ c₂ maxIter threshold z₀ maxIter 0 (Nat.add_zero maxIter)
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))).1
/-- Upper bound `alternatedEscapeIter ≤ maxIter`. -/
theorem alternatedEscapeIter_le (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z₀ : ℂ) :
    alternatedEscapeIter c₁ c₂ maxIter threshold z₀ ≤ maxIter :=
  (alternatedAlgLoop_invariant c₁ c₂ maxIter threshold z₀ maxIter 0 (Nat.add_zero maxIter)
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))).2.2.1
/-- Every iterate strictly before `alternatedEscapeIter` has norm strictly below `threshold`. -/
theorem norm_lt_threshold_of_lt_alternatedEscapeIter {c₁ c₂ : ℂ} {maxIter : ℕ} {threshold : ℝ}
    {z₀ : ℂ} {k : ℕ} (hk : k < alternatedEscapeIter c₁ c₂ maxIter threshold z₀) :
    ‖complexAlternatedSeq c₂ c₁ z₀ k‖ < threshold :=
  (alternatedAlgLoop_invariant c₁ c₂ maxIter threshold z₀ maxIter 0 (Nat.add_zero maxIter)
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))).2.2.2.1 k hk
/-- Whenever `alternatedEscapeIter < maxIter`, the sequence reaches or exceeds `threshold` at step
`alternatedEscapeIter`. -/
theorem threshold_le_norm_of_alternatedEscapeIter_lt {c₁ c₂ : ℂ} {maxIter : ℕ} {threshold : ℝ}
    {z₀ : ℂ} (hlt : alternatedEscapeIter c₁ c₂ maxIter threshold z₀ < maxIter) :
    threshold ≤ ‖complexAlternatedSeq c₂ c₁ z₀
      (alternatedEscapeIter c₁ c₂ maxIter threshold z₀)‖ :=
  (alternatedAlgLoop_invariant c₁ c₂ maxIter threshold z₀ maxIter 0 (Nat.add_zero maxIter)
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))).2.2.2.2 hlt
/-- `alternatedEscapeIter = maxIter` iff `‖complexAlternatedSeq c₂ c₁ z₀ k‖ < threshold` for all
`k < maxIter`. -/
theorem alternatedEscapeIter_eq_maxIter_iff (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z₀ : ℂ) :
    alternatedEscapeIter c₁ c₂ maxIter threshold z₀ = maxIter ↔
      ∀ k < maxIter, ‖complexAlternatedSeq c₂ c₁ z₀ k‖ < threshold := by
  refine ⟨fun heq k hk ↦ norm_lt_threshold_of_lt_alternatedEscapeIter (heq ▸ hk), fun hall ↦ ?_⟩
  by_contra hne
  have hlt : alternatedEscapeIter c₁ c₂ maxIter threshold z₀ < maxIter :=
    lt_of_le_of_ne (alternatedEscapeIter_le c₁ c₂ maxIter threshold z₀) hne
  exact not_lt_of_ge (threshold_le_norm_of_alternatedEscapeIter_lt hlt) (hall _ hlt)
/-- Escape threshold $\max(R, R^2 + \|c_2\| + 1)$ (where $R$ is the escape radius of
`quarticAuxPoly c₂ c₁`) guaranteeing zero false escapes on $K_{c_2 c_1}$. -/
def alternatedEscapeThreshold (c₁ c₂ : ℂ) : ℝ :=
  max (quarticAuxPoly c₂ c₁).escapeRadius
    ((quarticAuxPoly c₂ c₁).escapeRadius ^ 2 + ‖c₂‖ + 1)
/-- **Swapped-set soundness and completeness of Algorithm 1 as written**: for
`threshold ≥ alternatedEscapeThreshold c₁ c₂`, $z_0 \in K_{c_2 c_1}$ iff
`alternatedEscapeIter c₁ c₂ maxIter threshold z₀ = maxIter` for every `maxIter : ℕ`. -/
theorem mem_complexAlternatedFilledJuliaSet_swap_iff_alternatedEscapeIter {c₁ c₂ : ℂ}
    {threshold : ℝ} (hth : alternatedEscapeThreshold c₁ c₂ ≤ threshold) (z₀ : ℂ) :
    z₀ ∈ complexAlternatedFilledJuliaSet c₂ c₁ ↔
      ∀ maxIter : ℕ, alternatedEscapeIter c₁ c₂ maxIter threshold z₀ = maxIter := by
  constructor
  · intro hz₀ maxIter
    rw [alternatedEscapeIter_eq_maxIter_iff]
    rw [complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly] at hz₀
    have hd : 2 ≤ (quarticAuxPoly c₂ c₁).natDegree := by simp
    set R : ℝ := (quarticAuxPoly c₂ c₁).escapeRadius
    have heven_lt : ∀ i : ℕ, ‖complexAlternatedSeq c₂ c₁ z₀ (2 * i)‖ < R := fun i ↦ by
      rw [complexAlternatedSeq_two_mul]
      have hmem : (quarticAuxPoly c₂ c₁).eval^[i] z₀ ∈ (quarticAuxPoly c₂ c₁).filledJuliaSet :=
        (mapsTo_complexFilledJuliaSet (quarticAuxPoly c₂ c₁).eval).iterate i hz₀
      exact mem_ball_zero_iff.mp ((quarticAuxPoly c₂ c₁).filledJuliaSet_subset_ball hd hmem)
    intro k _
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [show k = 2 * (k / 2) by omega]
      exact (heven_lt (k / 2)).trans_le ((le_max_left _ _).trans hth)
    · rw [show k = 2 * (k / 2) + 1 by omega, complexAlternatedSeq_swap_two_mul_add_one_step]
      have hi := heven_lt (k / 2)
      have hle_add : ‖(complexAlternatedSeq c₂ c₁ z₀ (2 * (k / 2))) ^ 2 + c₂‖ ≤
          ‖complexAlternatedSeq c₂ c₁ z₀ (2 * (k / 2))‖ ^ 2 + ‖c₂‖ :=
        (norm_add_le _ c₂).trans (by rw [norm_pow])
      have hsq : ‖(complexAlternatedSeq c₂ c₁ z₀ (2 * (k / 2))) ^ 2 + c₂‖ < R ^ 2 + ‖c₂‖ + 1 := by
        nlinarith [norm_nonneg (complexAlternatedSeq c₂ c₁ z₀ (2 * (k / 2)))]
      exact hsq.trans_le ((le_max_right _ _).trans hth)
  · intro hall
    rw [mem_complexAlternatedFilledJuliaSet_iff]
    refine isBounded_iff_forall_norm_le.mpr ⟨threshold, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : k < alternatedEscapeIter c₁ c₂ (k + 1) threshold z₀ := by
      rw [hall (k + 1)]; exact Nat.lt_succ_self k
    exact (norm_lt_threshold_of_lt_alternatedEscapeIter hk).le

/-- **Parity-swap asymmetry counterexample** ($(c_1, c_2) = (-1, 0)$ at $z_0 = i$):
$i \in K_{0, -1}$ (since $P_{0, -1}(i)$ stays inside $\{i, -1, 0\}$), whereas $i \notin K_{-1, 0}$
(since $z_2 = (i^2 - 1)^2 = 4$ and $F_{-1, 0}$ expands norm by at least $2$ for $\|z\| \ge 3$),
proving $K_{0, -1} \ne K_{-1, 0}$. -/
theorem complexAlternatedFilledJuliaSet_swap_ne_neg_one_zero :
    Complex.I ∈ complexAlternatedFilledJuliaSet 0 (-1) ∧
      Complex.I ∉ complexAlternatedFilledJuliaSet (-1) 0 ∧
      complexAlternatedFilledJuliaSet 0 (-1) ≠ complexAlternatedFilledJuliaSet (-1) 0 := by
  have hI_mem : Complex.I ∈ complexAlternatedFilledJuliaSet 0 (-1) := by
    rw [mem_complexAlternatedFilledJuliaSet_iff_even]
    have heven :
        ∀ k : ℕ, complexAlternatedSeq 0 (-1) Complex.I (2 * k) ∈ ({Complex.I, 0, -1} : Set ℂ) :=
      fun k ↦ by
        rw [complexAlternatedSeq_two_mul]
        induction k with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with hI | h0 | h1
          · rw [hI]; exact Or.inr (Or.inl (by simp [eval_quarticAuxPoly]))
          · rw [h0]
            exact Or.inr (Or.inr (mem_singleton_of_eq (by simp [eval_quarticAuxPoly])))
          · rw [mem_singleton_iff.mp h1]
            exact Or.inr (Or.inl (by simp [eval_quarticAuxPoly]))
    exact (({Complex.I, 0, -1} : Set ℂ).toFinite.isBounded).subset
      (by rintro _ ⟨k, rfl⟩; exact heven k)
  have hesc : ∀ z : ℂ, 3 ≤ ‖z‖ → 2 * ‖z‖ ≤ ‖(quarticAuxPoly (-1) 0).eval z‖ := fun z hz ↦ by
    rw [eval_quarticAuxPoly, add_zero, ← sub_eq_add_neg (z ^ 2) 1, norm_pow]
    have htri := norm_sub_norm_le (z ^ 2) 1
    rw [norm_pow, norm_one] at htri
    have hge8 : 8 ≤ ‖z ^ 2 - 1‖ := by nlinarith
    have hsq : 64 ≤ ‖z ^ 2 - 1‖ ^ 2 := by nlinarith
    have hpoly : 0 ≤ (‖z‖ - 3) * (‖z‖ ^ 3 + 3 * ‖z‖ ^ 2 + 7 * ‖z‖ + 19) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hI_notMem : Complex.I ∉ complexAlternatedFilledJuliaSet (-1) 0 := fun hmem ↦ by
    have hQ_I : IsBounded (quarticAuxOrbit (-1) 0 Complex.I) :=
      (isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit (-1) 0 Complex.I).mpr
        (mem_complexAlternatedFilledJuliaSet_iff.mp hmem)
    have hQ_4 : IsBounded (quarticAuxOrbit (-1) 0 4) := by
      have hev : (quarticAuxPoly (-1) 0).eval Complex.I = 4 := by norm_num [eval_quarticAuxPoly]
      rw [← hev]
      exact hQ_I.subset
        (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, (Function.iterate_succ_apply _ n Complex.I).symm⟩)
    exact not_isBounded_iterate_of_two_mul_le (by norm_num) hesc (z₀ := 4) (by norm_num) hQ_4
  exact ⟨hI_mem, hI_notMem, fun heq ↦ hI_notMem (heq ▸ hI_mem)⟩

/-- **Algorithm 1 parity-swap false non-escape counterexample**: for $(c_1, c_2) = (-1, 0)$ and
any `threshold ≥ alternatedEscapeThreshold (-1) 0`, $i \notin K_{-1, 0}$ escapes under $P_{-1, 0}$,
yet `alternatedEscapeIter (-1) 0 maxIter threshold Complex.I = maxIter` for every `maxIter : ℕ`. -/
theorem alternatedEscapeIter_false_nonEscape_neg_one_zero {threshold : ℝ}
    (hth : alternatedEscapeThreshold (-1) 0 ≤ threshold) :
    Complex.I ∉ complexAlternatedFilledJuliaSet (-1) 0 ∧
      (∀ maxIter : ℕ, alternatedEscapeIter (-1) 0 maxIter threshold Complex.I = maxIter) ∧
      ¬ (Complex.I ∈ complexAlternatedFilledJuliaSet (-1) 0 ↔
          ∀ maxIter : ℕ, alternatedEscapeIter (-1) 0 maxIter threshold Complex.I = maxIter) := by
  obtain ⟨hI_mem, hI_notMem, _⟩ := complexAlternatedFilledJuliaSet_swap_ne_neg_one_zero
  have hall : ∀ maxIter : ℕ, alternatedEscapeIter (-1) 0 maxIter threshold Complex.I = maxIter :=
    (mem_complexAlternatedFilledJuliaSet_swap_iff_alternatedEscapeIter hth Complex.I).mp hI_mem
  exact ⟨hI_notMem, hall, fun hiff ↦ hI_notMem (hiff.mpr hall)⟩

/-- Non-vacuity witness for the escape-threshold hypothesis in Algorithm 1. -/
theorem exists_alternatedEscapeThreshold_le :
    ∃ (c₁ c₂ _z₀ : ℂ) (threshold : ℝ), alternatedEscapeThreshold c₁ c₂ ≤ threshold :=
  ⟨-1, 0, Complex.I, alternatedEscapeThreshold (-1) 0, le_rfl⟩

/-- **Negation of Algorithm 1 escape-time soundness for $K_{c_1 c_2}$**: it is false that for
every $(c_1, c_2, z_0)$ and every `threshold ≥ alternatedEscapeThreshold c₁ c₂`, membership in
`complexAlternatedFilledJuliaSet c₁ c₂` agrees with `alternatedEscapeIter c₁ c₂ maxIter threshold z₀
= maxIter` for all `maxIter`. -/
theorem not_forall_mem_complexAlternatedFilledJuliaSet_iff_alternatedEscapeIter :
    ¬ (∀ (c₁ c₂ z₀ : ℂ) (threshold : ℝ),
        alternatedEscapeThreshold c₁ c₂ ≤ threshold →
          (z₀ ∈ complexAlternatedFilledJuliaSet c₁ c₂ ↔
            ∀ maxIter : ℕ, alternatedEscapeIter c₁ c₂ maxIter threshold z₀ = maxIter)) := by
  intro hall
  exact (alternatedEscapeIter_false_nonEscape_neg_one_zero (le_rfl)).2.2
    (hall (-1) 0 Complex.I (alternatedEscapeThreshold (-1) 0) le_rfl)

/-- **Parity-repaired visualization step**: applies $z \mapsto z^2 + c_1$ when `iter` is even
(`iter % 2 = 0`) and $z \mapsto z^2 + c_2$ when `iter` is odd, matching $P_{c_1 c_2}(z_0)$ starting
at `iter = 0`. -/
def alternatedRepairedAlgStep (c₁ c₂ : ℂ) (iter : ℕ) (z : ℂ) : ℂ :=
  if iter % 2 = 0 then z ^ 2 + c₁ else z ^ 2 + c₂
/-- Definitional unfolding of `alternatedRepairedAlgStep`. -/
lemma alternatedRepairedAlgStep_def (c₁ c₂ : ℂ) (iter : ℕ) (z : ℂ) :
    alternatedRepairedAlgStep c₁ c₂ iter z = if iter % 2 = 0 then z ^ 2 + c₁ else z ^ 2 + c₂ := by
  rfl
/-- `alternatedRepairedAlgStep c₁ c₂` coincides pointwise with `alternatedAlgStep c₂ c₁`. -/
lemma alternatedRepairedAlgStep_eq_swap (c₁ c₂ : ℂ) (iter : ℕ) (z : ℂ) :
    alternatedRepairedAlgStep c₁ c₂ iter z = alternatedAlgStep c₂ c₁ iter z := by
  rw [alternatedRepairedAlgStep_def, alternatedAlgStep_def]
  rcases Nat.mod_two_eq_zero_or_one iter with h0 | h1
  · rw [ite_eq_left h0, ite_eq_right (by omega : iter % 2 ≠ 1)]
  · rw [ite_eq_right (by omega : iter % 2 ≠ 0), ite_eq_left h1]
/-- Starting from `iter = 0`, `alternatedRepairedAlgStep c₁ c₂` advances the intended sequence
`complexAlternatedSeq c₁ c₂ z₀` at every step $k \ge 0$. -/
theorem alternatedRepairedAlgStep_complexAlternatedSeq (c₁ c₂ z₀ : ℂ) (k : ℕ) :
    alternatedRepairedAlgStep c₁ c₂ k (complexAlternatedSeq c₁ c₂ z₀ k) =
      complexAlternatedSeq c₁ c₂ z₀ (k + 1) := by
  rw [alternatedRepairedAlgStep_eq_swap, alternatedAlgStep_complexAlternatedSeq_swap]

private def alternatedRepairedAlgLoopAux (c₁ c₂ : ℂ) (threshold : ℝ) : ℕ → ℂ → ℕ → ℂ × ℕ
  | 0, z, iter => (z, iter)
  | rem + 1, z, iter =>
    let _ := Classical.propDecidable (‖z‖ < threshold)
    if ‖z‖ < threshold then
      alternatedRepairedAlgLoopAux c₁ c₂ threshold rem
        (alternatedRepairedAlgStep c₁ c₂ iter z) (iter + 1)
    else
      (z, iter)

private lemma alternatedRepairedAlgLoopAux_eq_swap (c₁ c₂ : ℂ) (threshold : ℝ) :
    ∀ (rem : ℕ) (z : ℂ) (iter : ℕ),
      alternatedRepairedAlgLoopAux c₁ c₂ threshold rem z iter =
        alternatedAlgLoopAux c₂ c₁ threshold rem z iter
  | 0, _, _ => rfl
  | rem + 1, z, iter => by
    dsimp only [alternatedRepairedAlgLoopAux, alternatedAlgLoopAux]
    by_cases h : ‖z‖ < threshold
    · rw [ite_eq_left h, ite_eq_left h, alternatedRepairedAlgStep_eq_swap,
        alternatedRepairedAlgLoopAux_eq_swap c₁ c₂ threshold rem _ (iter + 1)]
    · rw [ite_eq_right h, ite_eq_right h]

/-- Parity-repaired inner `while` loop updating `(z, iter)` by `alternatedRepairedAlgStep` while
`iter < maxIter` and `‖z‖ < threshold`. -/
def alternatedRepairedAlgLoop (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z : ℂ) (iter : ℕ) :
    ℂ × ℕ :=
  alternatedRepairedAlgLoopAux c₁ c₂ threshold (maxIter - iter) z iter
/-- Equivalence between `alternatedRepairedAlgLoop c₁ c₂` and `alternatedAlgLoop c₂ c₁`. -/
lemma alternatedRepairedAlgLoop_eq_swap (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z : ℂ)
    (iter : ℕ) :
    alternatedRepairedAlgLoop c₁ c₂ maxIter threshold z iter =
      alternatedAlgLoop c₂ c₁ maxIter threshold z iter :=
  alternatedRepairedAlgLoopAux_eq_swap c₁ c₂ threshold (maxIter - iter) z iter
/-- Escape iteration count returned for $z_0 \in \mathbb{C}$ by the parity-repaired loop from
`iter = 0`. -/
def alternatedRepairedEscapeIter (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z₀ : ℂ) : ℕ :=
  (alternatedRepairedAlgLoop c₁ c₂ maxIter threshold z₀ 0).2
/-- `alternatedRepairedEscapeIter c₁ c₂` equals `alternatedEscapeIter c₂ c₁`. -/
lemma alternatedRepairedEscapeIter_eq_swap (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z₀ : ℂ) :
    alternatedRepairedEscapeIter c₁ c₂ maxIter threshold z₀ =
      alternatedEscapeIter c₂ c₁ maxIter threshold z₀ :=
  congrArg Prod.snd (alternatedRepairedAlgLoop_eq_swap c₁ c₂ maxIter threshold z₀ 0)
/-- Final complex state `z` of `alternatedRepairedAlgLoop` from `(z₀, 0)` equals the
`alternatedRepairedEscapeIter`-th term of `complexAlternatedSeq c₁ c₂ z₀`. -/
theorem alternatedRepairedAlgLoop_fst_eq (c₁ c₂ : ℂ) (maxIter : ℕ) (threshold : ℝ) (z₀ : ℂ) :
    (alternatedRepairedAlgLoop c₁ c₂ maxIter threshold z₀ 0).1 =
      complexAlternatedSeq c₁ c₂ z₀ (alternatedRepairedEscapeIter c₁ c₂ maxIter threshold z₀) := by
  rw [alternatedRepairedAlgLoop_eq_swap, alternatedRepairedEscapeIter_eq_swap,
    alternatedAlgLoop_fst_eq]
/-- Parity-repaired 2D escape-time image grid `Fin height → Fin width → ℕ` visualizing
$K_{c_1 c_2}$. -/
def alternatedRepairedEscapeImage (width height : ℕ) (zoom centerX centerY : ℝ) (c₁ c₂ : ℂ)
    (maxIter : ℕ) (threshold : ℝ) : Fin height → Fin width → ℕ :=
  fun y x ↦ alternatedRepairedEscapeIter c₁ c₂ maxIter threshold
    (alternatedGridPoint width height zoom centerX centerY x.1 y.1)
/-- Escape threshold $\max(R, R^2 + \|c_1\| + 1)$ (where $R$ is the escape radius of
`quarticAuxPoly c₁ c₂`) guaranteeing zero false escapes on $K_{c_1 c_2}$. -/
def alternatedRepairedEscapeThreshold (c₁ c₂ : ℂ) : ℝ :=
  alternatedEscapeThreshold c₂ c₁
/-- **Soundness and completeness of the parity-repaired escape-time algorithm for $K_{c_1 c_2}$**:
for `threshold ≥ alternatedRepairedEscapeThreshold c₁ c₂`, $z_0 \in K_{c_1 c_2}$ iff
`alternatedRepairedEscapeIter c₁ c₂ maxIter threshold z₀ = maxIter` for every `maxIter : ℕ`. -/
theorem mem_complexAlternatedFilledJuliaSet_iff_repairedEscapeIter {c₁ c₂ : ℂ}
    {threshold : ℝ} (hth : alternatedRepairedEscapeThreshold c₁ c₂ ≤ threshold) (z₀ : ℂ) :
    z₀ ∈ complexAlternatedFilledJuliaSet c₁ c₂ ↔
      ∀ maxIter : ℕ, alternatedRepairedEscapeIter c₁ c₂ maxIter threshold z₀ = maxIter := by
  simpa only [alternatedRepairedEscapeIter_eq_swap] using
    mem_complexAlternatedFilledJuliaSet_swap_iff_alternatedEscapeIter hth z₀

/-- **Connected non-identical complex alternated Julia set witness** ($(c_1, c_2) = (-1, 0)$). -/
theorem isConnected_complexAlternatedJuliaSet_neg_one_zero :
    (-1 : ℂ) ≠ 0 ∧
      IsConnected (complexAlternatedJuliaSet (-1) 0) ∧
      IsConnected (complexAlternatedFilledJuliaSet (-1) 0) := by
  have h01 : ∀ i : ℕ, (quarticAuxPoly (-1) 0).eval^[i] 0 ∈ ({0, 1} : Set ℂ) := fun i ↦ by
    induction i with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp [eval_quarticAuxPoly]
  have h0_bdd : IsBounded (quarticAuxOrbit (-1) 0 0) :=
    (({0, 1} : Set ℂ).toFinite.isBounded).subset (by rintro _ ⟨i, rfl⟩; exact h01 i)
  have h1_bdd : IsBounded (quarticAuxOrbit (-1) 0 1) := by
    refine (({0, 1} : Set ℂ).toFinite.isBounded).subset ?_
    rintro _ ⟨_ | k, rfl⟩
    · exact Or.inr (mem_singleton 1)
    · dsimp only
      rw [Function.iterate_succ_apply, show (quarticAuxPoly (-1) 0).eval 1 = 0 by
        simp [eval_quarticAuxPoly]]
      exact h01 k
  have h0_alt := (isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit (-1) 0 0).mp h0_bdd
  have h1_alt := (isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit (-1) 0 1).mp h1_bdd
  have hconnJ : IsConnected (complexAlternatedJuliaSet (-1) 0) :=
    isConnected_complexAlternatedJuliaSet_of_bounded (w := 1) (by norm_num) h0_alt h1_alt
      ((isBounded_complexAlternatedOrbit_neg_iff (-1) 0 1).mpr h1_alt)
  exact ⟨by norm_num, hconnJ,
    (isConnected_complexAlternatedFilledJuliaSet_iff_juliaSet (-1) 0).mpr hconnJ⟩

/-- **Totally disconnected Cantor dust complex alternated Julia set witness** ($(c_1, c_2) =
(2, 3)$). -/
theorem isCantorSet_complexAlternatedJuliaSet_two_three :
    (2 : ℂ) ≠ 3 ∧
      Descriptive.IsCantorSet (complexAlternatedJuliaSet 2 3) ∧
      IsTotallyDisconnected (complexAlternatedJuliaSet 2 3) ∧
      IsTotallyDisconnected (complexAlternatedFilledJuliaSet 2 3) ∧
      ¬ IsConnected (complexAlternatedJuliaSet 2 3) := by
  have hesc : ∀ z : ℂ, 3 ≤ ‖z‖ → 2 * ‖z‖ ≤ ‖(quarticAuxPoly 2 3).eval z‖ := fun z hz ↦ by
    rw [eval_quarticAuxPoly]
    have htri1 := norm_add_le (z ^ 2 + 2) (-2)
    rw [add_neg_cancel_right, norm_pow, show ‖(-2 : ℂ)‖ = 2 by norm_num] at htri1
    have hge7 : 7 ≤ ‖z ^ 2 + 2‖ := by nlinarith
    have htri2 := norm_add_le ((z ^ 2 + 2) ^ 2 + 3) (-3)
    rw [add_neg_cancel_right, norm_pow, show ‖(-3 : ℂ)‖ = 3 by norm_num] at htri2
    have hsq1 : (‖z‖ ^ 2 - 2) ^ 2 ≤ ‖z ^ 2 + 2‖ ^ 2 := by nlinarith
    have hpoly : 0 ≤ (‖z‖ - 3) * (‖z‖ ^ 3 + 3 * ‖z‖ ^ 2 + 5 * ‖z‖ + 13) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hunbdd_ge3 : ∀ z₀ : ℂ, 3 ≤ ‖z₀‖ → ¬ IsBounded (quarticAuxOrbit 2 3 z₀) :=
    fun z₀ hz₀ ↦ not_isBounded_iterate_of_two_mul_le (by norm_num) hesc hz₀
  have h0_unbdd : ¬ IsBounded (complexAlternatedOrbit 2 3 0) := fun h0 ↦ by
    have hQ0 := (isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit 2 3 0).mpr h0
    have h7 : IsBounded (quarticAuxOrbit 2 3 7) := by
      have hev : (quarticAuxPoly 2 3).eval 0 = 7 := by norm_num [eval_quarticAuxPoly]
      rw [← hev]
      exact hQ0.subset
        (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, (Function.iterate_succ_apply _ n 0).symm⟩)
    exact hunbdd_ge3 7 (by norm_num) h7
  have hw_unbdd : ∀ w : ℂ, w ^ 2 = -2 → ¬ IsBounded (complexAlternatedOrbit 2 3 w) :=
    fun w hw hbdd ↦ hunbdd_ge3 3 (by norm_num)
      ((isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit 2 3 3).mpr
        ((isBounded_complexAlternatedOrbit_of_sq_eq_neg_iff hw).mp hbdd))
  obtain ⟨hcantor, _⟩ := isCantorSet_complexAlternatedJuliaSet_of_unbounded h0_unbdd hw_unbdd
  have htdJ := hcantor.isTotallyDisconnected
  exact ⟨by norm_num, hcantor, htdJ,
    (isTotallyDisconnected_complexAlternatedFilledJuliaSet_iff_juliaSet 2 3).mpr htdJ,
    (not_isConnected_complexAlternatedJuliaSet_iff 2 3).mpr (Or.inl h0_unbdd)⟩

/-- **Disconnected yet not totally disconnected complex alternated Julia set witness**
($(c_1, c_2) = (-3, -9)$): $0$ is a superattracting fixed point creating a nonempty interior disk
in $K_{-3, -9}$, while $\pm\sqrt{3}$ escape to infinity. -/
theorem disconnected_not_totallyDisconnected_complexAlternatedJuliaSet :
    (-3 : ℂ) ≠ -9 ∧
      ¬ IsConnected (complexAlternatedJuliaSet (-3) (-9)) ∧
      ¬ IsTotallyDisconnected (complexAlternatedJuliaSet (-3) (-9)) ∧
      ¬ IsConnected (complexAlternatedFilledJuliaSet (-3) (-9)) ∧
      ¬ IsTotallyDisconnected (complexAlternatedFilledJuliaSet (-3) (-9)) := by
  have hball_sub : closedBall (0 : ℂ) (1 / 10) ⊆ (quarticAuxPoly (-3) (-9)).filledJuliaSet := by
    intro z hz
    have hstep : ∀ u : ℂ, ‖u‖ ≤ 1 / 10 → ‖(quarticAuxPoly (-3) (-9)).eval u‖ ≤ 1 / 10 :=
      fun u hu ↦ by
        rw [show (quarticAuxPoly (-3) (-9)).eval u = u ^ 2 * (u ^ 2 - 6) by
          rw [eval_quarticAuxPoly]; ring, norm_mul, norm_pow]
        have h1 : ‖u ^ 2 - 6‖ ≤ ‖u‖ ^ 2 + 6 :=
          (norm_sub_le _ _).trans (by rw [norm_pow]; norm_num)
        have h2 : ‖u‖ ^ 2 ≤ 1 / 100 := by nlinarith [norm_nonneg u]
        nlinarith [norm_nonneg (u ^ 2 - 6)]
    have hiter : ∀ n : ℕ, ‖(quarticAuxPoly (-3) (-9)).eval^[n] z‖ ≤ 1 / 10 := fun n ↦ by
      induction n with
      | zero => exact mem_closedBall_zero_iff.mp hz
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    exact Polynomial.mem_filledJuliaSet_iff.mpr
      ((isBounded_closedBall (x := (0 : ℂ)) (r := 1 / 10)).subset
        (by rintro _ ⟨n, rfl⟩; exact mem_closedBall_zero_iff.mpr (hiter n)))
  have hint_ne : (interior (quarticAuxPoly (-3) (-9)).filledJuliaSet).Nonempty :=
    ⟨0, interior_maximal (ball_subset_closedBall.trans hball_sub) isOpen_ball
      (mem_ball_self (by norm_num))⟩
  have hntd_J : ¬ IsTotallyDisconnected (complexAlternatedJuliaSet (-3) (-9)) := by
    rw [complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly]
    exact not_isTotallyDisconnected_juliaSet_of_interior_nonempty (by simp) hint_ne
  have hesc9 : ∀ z : ℂ, 9 ≤ ‖z‖ → 2 * ‖z‖ ≤ ‖(quarticAuxPoly (-3) (-9)).eval z‖ := fun z hz ↦ by
    rw [eval_quarticAuxPoly, ← sub_eq_add_neg (z ^ 2) 3, ← sub_eq_add_neg _ 9]
    have htri1 := norm_sub_norm_le (z ^ 2) 3
    rw [norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num] at htri1
    have hge78 : 78 ≤ ‖z ^ 2 - 3‖ := by nlinarith
    have htri2 := norm_sub_norm_le ((z ^ 2 - 3) ^ 2) 9
    rw [norm_pow, show ‖(9 : ℂ)‖ = 9 by norm_num] at htri2
    have hsq1 : (‖z‖ ^ 2 - 3) ^ 2 ≤ ‖z ^ 2 - 3‖ ^ 2 := by nlinarith
    have hpoly : 0 ≤ (‖z‖ - 9) * (‖z‖ ^ 3 + 9 * ‖z‖ ^ 2 + 75 * ‖z‖ + 673) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  obtain ⟨w, hw⟩ := exists_sq_eq_neg (-3)
  have hw_unbdd : ¬ IsBounded (complexAlternatedOrbit (-3) (-9) w) := fun hbdd ↦
    not_isBounded_iterate_of_two_mul_le (by norm_num) hesc9 (z₀ := -9) (by norm_num)
      ((isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit (-3) (-9) (-9)).mpr
        ((isBounded_complexAlternatedOrbit_of_sq_eq_neg_iff hw).mp hbdd))
  have hnconn_J : ¬ IsConnected (complexAlternatedJuliaSet (-3) (-9)) :=
    not_isConnected_complexAlternatedJuliaSet_of_unbounded hw (Or.inr (Or.inl hw_unbdd))
  exact ⟨by norm_num, hnconn_J, hntd_J,
    (isConnected_complexAlternatedFilledJuliaSet_iff_juliaSet (-3) (-9)).not.mpr hnconn_J,
    (isTotallyDisconnected_complexAlternatedFilledJuliaSet_iff_juliaSet (-3) (-9)).not.mpr hntd_J⟩

/-- **Existence of all three connectivity regimes for complex alternated Julia sets**: distinct
parameter pairs $(c_1, c_2)$ with $c_1 \ne c_2$ realize connected, totally disconnected Cantor dust,
and disconnected yet not totally disconnected alternated Julia sets. -/
theorem exists_three_connectivity_regimes_complexAlternatedJuliaSet :
    (∃ c₁ c₂ : ℂ, c₁ ≠ c₂ ∧ IsConnected (complexAlternatedJuliaSet c₁ c₂)) ∧
      (∃ c₁ c₂ : ℂ, c₁ ≠ c₂ ∧ Descriptive.IsCantorSet (complexAlternatedJuliaSet c₁ c₂) ∧
        IsTotallyDisconnected (complexAlternatedJuliaSet c₁ c₂)) ∧
      (∃ c₁ c₂ : ℂ, c₁ ≠ c₂ ∧ ¬ IsConnected (complexAlternatedJuliaSet c₁ c₂) ∧
        ¬ IsTotallyDisconnected (complexAlternatedJuliaSet c₁ c₂)) :=
  ⟨⟨-1, 0, isConnected_complexAlternatedJuliaSet_neg_one_zero.1,
      isConnected_complexAlternatedJuliaSet_neg_one_zero.2.1⟩,
    ⟨2, 3, isCantorSet_complexAlternatedJuliaSet_two_three.1,
      isCantorSet_complexAlternatedJuliaSet_two_three.2.1,
      isCantorSet_complexAlternatedJuliaSet_two_three.2.2.1⟩,
    ⟨-3, -9, disconnected_not_totallyDisconnected_complexAlternatedJuliaSet.1,
      disconnected_not_totallyDisconnected_complexAlternatedJuliaSet.2.1,
      disconnected_not_totallyDisconnected_complexAlternatedJuliaSet.2.2.1⟩⟩

end VisualizationAlgorithmAndRegimeWitnesses

end Papers.arxiv_2507_02133

end

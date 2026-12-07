/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08157.ParticleODE

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional Projection Extrema, Kernel Lower Bounds, and Contraction Estimates

Projection invariance, uniform diameter/window bounds, kernel positivity on the trajectory ball,
and directional contraction estimates for the time-delayed Hegselmann--Krause leader-follower
particle system on `EuclideanSpace ℝ (Fin d)` (arXiv:2508.08157, Section 2):

1. **Directional projection extrema and invariance (`Lemma \ref{b}`)**:
   `projWindowMax`, `projWindowMin`,
   `leaderProjWindowMax`, `leaderProjWindowMin`,
   `inner_le_projWindowMax_of_isParticleSol`,
   `projWindowMin_le_inner_of_isParticleSol`,
   `leader_inner_le_projWindowMax`,
   `leaderProjWindowMin_le_leader_inner`.
2. **Uniform pairwise bounds, monotonicity, and kernel lower bounds (`Lemma \ref{3}`,
   `Remark \ref{2.3}`, `Remark \ref{2.5}`)**:
   `norm_sub_le_particleWindowDiam`, `particleWindowDiam_succ_le`,
   `antitone_particleWindowDiam`,
   `particleDiam_le_particleWindowDiam`,
   `ballKernelMin_le_particleWeights`,
   `kernelMinBound_le_particleWeights`, and the compiling Remark `\ref{2.5}` counterexample
   `not_remark25_psi_min_bound`.
3. **Directional contraction estimates (`Lemma \ref{5}`, `Remark \eqref{5D}`)**:
   `follower_inner_le_of_isParticleSol`,
   `le_follower_inner_of_isParticleSol`,
   `leader_inner_le_of_isParticleSol`,
   `le_leader_inner_of_isParticleSol`,
   `directional_contraction_of_isParticleSol`,
   `leader_directional_contraction_of_isParticleSol`.

## Main declarations

* `projWindowMax`, `projWindowMin`,
  `inner_le_projWindowMax_of_isParticleSol`,
  `projWindowMin_le_inner_of_isParticleSol`.
* `norm_sub_le_particleWindowDiam`, `antitone_particleWindowDiam`,
  `ballKernelMin_le_particleWeights`, `not_remark25_psi_min_bound`.
* `directional_contraction_of_isParticleSol`,
  `leader_directional_contraction_of_isParticleSol`.

## Source correspondence

* Section 2 (`\label{sec2}`): Lemma `\ref{b}` (`\eqref{eq1}`, `\eqref{eq2}`), Lemma `\ref{3}`
  (`\eqref{3A}`, `\eqref{3B}`, `\eqref{3C}`), Remark `\ref{2.3}`, Remark `\ref{2.5}`,
  Lemma `\ref{5}` (`\eqref{5A}`, `\eqref{5B}`, `\eqref{5C}`), and Remark `\eqref{5D}`.

## Formalization Notes

* Remark `\ref{2.5}` (`Notes_11_08_2025-v2.tex:602`, `arXiv:2508.08157v1`): the source writes
  `\phi_0 := \min_{|z_1|, |z_2| \le C_0} \psi(z_1, z_2)` instead of `\phi(z_1, z_2)`. Repaired in
  `ballKernelMin_le_particleWeights`; literal statement disproved in
  `not_remark25_psi_min_bound`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal Pointwise

/-! ### 1. Directional Projection Extrema and Invariance (`Lemma \ref{b}`) -/

section Projections

variable {d m N : ℕ}

/-- Maximal directional projection over `[T - τ, T]` across follower and leader trajectories. -/
def projWindowMax (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (sSup { r : ℝ | ∃ (j : Fin N) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (x j s) v })
      (sSup { r : ℝ | ∃ (i : Fin m) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (y i s) v })

/-- Definitional unfolding of `projWindowMax`. -/
theorem projWindowMax_def (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    projWindowMax y x T τ v =
      max
        (sSup { r : ℝ | ∃ (j : Fin N) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (x j s) v })
        (sSup { r : ℝ | ∃ (i : Fin m) (s : ℝ) (_ : s ∈ Icc (T - τ) T),
          r = inner ℝ (y i s) v }) :=
  rfl

/-- Minimal directional projection over `[T - τ, T]` across follower and leader trajectories. -/
def projWindowMin (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (sInf { r : ℝ | ∃ (j : Fin N) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (x j s) v })
      (sInf { r : ℝ | ∃ (i : Fin m) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (y i s) v })

/-- Definitional unfolding of `projWindowMin`. -/
theorem projWindowMin_def (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    projWindowMin y x T τ v =
      min
        (sInf { r : ℝ | ∃ (j : Fin N) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (x j s) v })
        (sInf { r : ℝ | ∃ (i : Fin m) (s : ℝ) (_ : s ∈ Icc (T - τ) T),
          r = inner ℝ (y i s) v }) :=
  rfl

/-- Maximal leader-only directional projection over `[T - τ, T]`. -/
def leaderProjWindowMax (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { r : ℝ | ∃ (i : Fin m) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (y i s) v }

/-- Definitional unfolding of `leaderProjWindowMax`. -/
theorem leaderProjWindowMax_def (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    leaderProjWindowMax y T τ v =
      sSup { r : ℝ | ∃ (i : Fin m) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (y i s) v } :=
  rfl

/-- Minimal leader-only directional projection over `[T - τ, T]`. -/
def leaderProjWindowMin (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf { r : ℝ | ∃ (i : Fin m) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (y i s) v }

/-- Definitional unfolding of `leaderProjWindowMin`. -/
theorem leaderProjWindowMin_def (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    leaderProjWindowMin y T τ v =
      sInf { r : ℝ | ∃ (i : Fin m) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (y i s) v } :=
  rfl

private def projWindowSet {α : Type*} (f : α → ℝ → EuclideanSpace ℝ (Fin d))
    (T τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  { r : ℝ | ∃ (i : α) (s : ℝ) (_ : s ∈ Icc (T - τ) T), r = inner ℝ (f i s) v }

private lemma isCompact_projWindowSet {α : Type*} [Finite α]
    {f : α → ℝ → EuclideanSpace ℝ (Fin d)} {T τ : ℝ}
    (hf : ∀ i, ContinuousOn (f i) (Icc (T - τ) T)) (v : EuclideanSpace ℝ (Fin d)) :
    IsCompact (projWindowSet f T τ v) := by
  have hset : projWindowSet f T τ v =
      ⋃ i : α, (fun s ↦ inner ℝ (f i s) v) '' Icc (T - τ) T := by
    ext r
    simp only [projWindowSet, mem_ofPred_eq, mem_iUnion, mem_image]
    exact ⟨fun ⟨i, s, hs, hr⟩ ↦ ⟨i, s, hs, hr.symm⟩, fun ⟨i, s, hs, hr⟩ ↦ ⟨i, s, hs, hr.symm⟩⟩
  rw [hset]
  refine isCompact_iUnion fun i ↦ isCompact_Icc.image_of_continuousOn ?_
  exact (hf i).inner continuousOn_const

private lemma projWindowSet_nonempty {α : Type*} [Nonempty α]
    (f : α → ℝ → EuclideanSpace ℝ (Fin d)) {T τ : ℝ} (hτ : 0 ≤ τ)
    (v : EuclideanSpace ℝ (Fin d)) : (projWindowSet f T τ v).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact ⟨inner ℝ (f i T) v, i, T, right_mem_Icc.2 (by linarith), rfl⟩

private lemma neg_projWindowSet {α : Type*} (f : α → ℝ → EuclideanSpace ℝ (Fin d))
    (T τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    -projWindowSet f T τ v = projWindowSet f T τ (-v) := by
  ext r
  simp only [Set.mem_neg, projWindowSet, mem_ofPred_eq, inner_neg_right]
  exact ⟨fun ⟨i, s, hs, hr⟩ ↦ ⟨i, s, hs, by linarith⟩,
    fun ⟨i, s, hs, hr⟩ ↦ ⟨i, s, hs, by linarith⟩⟩

/-- `projWindowMin` equals `-projWindowMax y x T τ (-v)`. -/
theorem projWindowMin_eq_neg_projWindowMax_neg (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    projWindowMin y x T τ v = -projWindowMax y x T τ (-v) := by
  rw [projWindowMin_def, projWindowMax_def]
  change min (sInf (projWindowSet x T τ v)) (sInf (projWindowSet y T τ v)) =
    -max (sSup (projWindowSet x T τ (-v))) (sSup (projWindowSet y T τ (-v)))
  rw [Real.sInf_def, Real.sInf_def, neg_projWindowSet, neg_projWindowSet]
  rcases le_total (sSup (projWindowSet x T τ (-v))) (sSup (projWindowSet y T τ (-v)))
    with h | h <;> simp [h]

/-- `leaderProjWindowMin` equals `-leaderProjWindowMax y T τ (-v)`. -/
theorem leaderProjWindowMin_eq_neg_leaderProjWindowMax_neg
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (T τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    leaderProjWindowMin y T τ v = -leaderProjWindowMax y T τ (-v) := by
  rw [leaderProjWindowMin_def, leaderProjWindowMax_def]
  change sInf (projWindowSet y T τ v) = -sSup (projWindowSet y T τ (-v))
  rw [Real.sInf_def, neg_projWindowSet]

/-- Upper bound on follower and leader directional projections over `[T - τ, T]`. -/
theorem le_projWindowMax {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {T τ : ℝ}
    (hx : ∀ j, ContinuousOn (x j) (Icc (T - τ) T))
    (hy : ∀ i, ContinuousOn (y i) (Icc (T - τ) T))
    (v : EuclideanSpace ℝ (Fin d)) :
    (∀ (j : Fin N) (s : ℝ), s ∈ Icc (T - τ) T → inner ℝ (x j s) v ≤ projWindowMax y x T τ v) ∧
    (∀ (i : Fin m) (s : ℝ), s ∈ Icc (T - τ) T → inner ℝ (y i s) v ≤ projWindowMax y x T τ v) := by
  rw [projWindowMax_def]
  exact ⟨fun j s hs ↦ le_max_of_le_left
      (le_csSup (isCompact_projWindowSet hx v).bddAbove ⟨j, s, hs, rfl⟩),
    fun i s hs ↦ le_max_of_le_right
      (le_csSup (isCompact_projWindowSet hy v).bddAbove ⟨i, s, hs, rfl⟩)⟩

/-- Lower bound on follower and leader directional projections over `[T - τ, T]`. -/
theorem projWindowMin_le {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {T τ : ℝ}
    (hx : ∀ j, ContinuousOn (x j) (Icc (T - τ) T))
    (hy : ∀ i, ContinuousOn (y i) (Icc (T - τ) T))
    (v : EuclideanSpace ℝ (Fin d)) :
    (∀ (j : Fin N) (s : ℝ), s ∈ Icc (T - τ) T → projWindowMin y x T τ v ≤ inner ℝ (x j s) v) ∧
    (∀ (i : Fin m) (s : ℝ), s ∈ Icc (T - τ) T → projWindowMin y x T τ v ≤ inner ℝ (y i s) v) := by
  rw [projWindowMin_def]
  exact ⟨fun j s hs ↦ min_le_of_left_le
      (csInf_le (isCompact_projWindowSet hx v).bddBelow ⟨j, s, hs, rfl⟩),
    fun i s hs ↦ min_le_of_right_le
      (csInf_le (isCompact_projWindowSet hy v).bddBelow ⟨i, s, hs, rfl⟩)⟩

/-- Upper bound on leader directional projections over `[T - τ, T]`. -/
theorem le_leaderProjWindowMax {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {T τ : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Icc (T - τ) T)) (v : EuclideanSpace ℝ (Fin d))
    {i : Fin m} {s : ℝ} (hs : s ∈ Icc (T - τ) T) :
    inner ℝ (y i s) v ≤ leaderProjWindowMax y T τ v := by
  rw [leaderProjWindowMax_def]
  exact le_csSup (isCompact_projWindowSet hy v).bddAbove ⟨i, s, hs, rfl⟩

/-- Lower bound on leader directional projections over `[T - τ, T]`. -/
theorem leaderProjWindowMin_le {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {T τ : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Icc (T - τ) T)) (v : EuclideanSpace ℝ (Fin d))
    {i : Fin m} {s : ℝ} (hs : s ∈ Icc (T - τ) T) :
    leaderProjWindowMin y T τ v ≤ inner ℝ (y i s) v := by
  rw [leaderProjWindowMin_def]
  exact csInf_le (isCompact_projWindowSet hy v).bddBelow ⟨i, s, hs, rfl⟩

/-- Projection spread `projWindowMax - projWindowMin` bounded by `particleWindowDiam * ‖v‖`. -/
theorem projWindowMax_sub_projWindowMin_le_mul_norm [NeZero m] [NeZero N]
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ)
    (hx : ∀ j, ContinuousOn (x j) (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
    (hy : ∀ i, ContinuousOn (y i) (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
    (v : EuclideanSpace ℝ (Fin d)) :
    projWindowMax y x ((n : ℝ) * τ) τ v - projWindowMin y x ((n : ℝ) * τ) τ v ≤
      particleWindowDiam τ y x n * ‖v‖ := by
  let T : ℝ := (n : ℝ) * τ
  let W : Set ℝ := Icc (T - τ) T
  let Sx := projWindowSet x T τ v
  let Sy := projWindowSet y T τ v
  have hSx_c : IsCompact Sx := isCompact_projWindowSet hx v
  have hSy_c : IsCompact Sy := isCompact_projWindowSet hy v
  obtain ⟨jx, sx, hsx, hrx⟩ := hSx_c.sSup_mem (projWindowSet_nonempty x hτ v)
  obtain ⟨iy, sy, hsy, hry⟩ := hSy_c.sSup_mem (projWindowSet_nonempty y hτ v)
  obtain ⟨kx, tx, htx, hlx⟩ := hSx_c.sInf_mem (projWindowSet_nonempty x hτ v)
  obtain ⟨ly, ty, hty, hly⟩ := hSy_c.sInf_mem (projWindowSet_nonempty y hτ v)
  have hmax' : (∃ (j : Fin N) (s : ℝ) (_ : s ∈ W),
        projWindowMax y x T τ v = inner ℝ (x j s) v) ∨
      (∃ (i : Fin m) (s : ℝ) (_ : s ∈ W),
        projWindowMax y x T τ v = inner ℝ (y i s) v) := by
    have hdef : projWindowMax y x T τ v = max (sSup Sx) (sSup Sy) := projWindowMax_def _ _ _ _ _
    rw [hdef]
    rcases le_total (sSup Sx) (sSup Sy) with hxy | hyx
    · rw [max_eq_right hxy]; exact Or.inr ⟨iy, sy, hsy, hry⟩
    · rw [max_eq_left hyx]; exact Or.inl ⟨jx, sx, hsx, hrx⟩
  have hmin' : (∃ (j : Fin N) (s : ℝ) (_ : s ∈ W),
        projWindowMin y x T τ v = inner ℝ (x j s) v) ∨
      (∃ (i : Fin m) (s : ℝ) (_ : s ∈ W),
        projWindowMin y x T τ v = inner ℝ (y i s) v) := by
    have hdef : projWindowMin y x T τ v = min (sInf Sx) (sInf Sy) := projWindowMin_def _ _ _ _ _
    rw [hdef]
    rcases le_total (sInf Sx) (sInf Sy) with hxy | hyx
    · rw [min_eq_left hxy]; exact Or.inl ⟨kx, tx, htx, hlx⟩
    · rw [min_eq_right hyx]; exact Or.inr ⟨ly, ty, hty, hly⟩
  have hpair (p q : EuclideanSpace ℝ (Fin d))
      (hpq : ‖p - q‖ ≤ particleWindowDiam τ y x n)
      (hM : projWindowMax y x T τ v = inner ℝ p v)
      (hm : projWindowMin y x T τ v = inner ℝ q v) :
      projWindowMax y x T τ v - projWindowMin y x T τ v ≤
        particleWindowDiam τ y x n * ‖v‖ := by
    rw [hM, hm, ← inner_sub_left]
    exact (real_inner_le_norm (p - q) v).trans (mul_le_mul_of_nonneg_right hpq (norm_nonneg v))
  rw [particleWindowDiam_def] at hpair ⊢
  rcases hmax' with ⟨j₁, s₁, hs₁, hM⟩ | ⟨i₁, s₁, hs₁, hM⟩ <;>
    rcases hmin' with ⟨j₂, s₂, hs₂, hm⟩ | ⟨i₂, s₂, hs₂, hm⟩
  · exact hpair _ _ (le_max_of_le_left (norm_sub_le_pairWindowDist hx hx hs₁ hs₂)) hM hm
  · exact hpair _ _ (by
      rw [norm_sub_rev]
      exact le_max_of_le_right (le_max_of_le_right (norm_sub_le_pairWindowDist hy hx hs₂ hs₁)))
      hM hm
  · exact hpair _ _ (le_max_of_le_right (le_max_of_le_right
      (norm_sub_le_pairWindowDist hy hx hs₁ hs₂))) hM hm
  · exact hpair _ _ (le_max_of_le_right (le_max_of_le_left
      (norm_sub_le_pairWindowDist hy hy hs₁ hs₂))) hM hm

/-- For `‖v‖ ≤ 1`, `projWindowMax - projWindowMin ≤ particleWindowDiam τ y x n`. -/
theorem projWindowMax_sub_projWindowMin_le_particleWindowDiam [NeZero m] [NeZero N]
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ)
    (hx : ∀ j, ContinuousOn (x j) (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
    (hy : ∀ i, ContinuousOn (y i) (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) :
    projWindowMax y x ((n : ℝ) * τ) τ v - projWindowMin y x ((n : ℝ) * τ) τ v ≤
      particleWindowDiam τ y x n :=
  (projWindowMax_sub_projWindowMin_le_mul_norm hτ n hx hy v).trans
    (mul_le_of_le_one_right (particleWindowDiam_nonneg _ _ _ _) hv)

/-- For `‖v‖ ≤ 1`, `leaderProjWindowMax - leaderProjWindowMin ≤ leaderWindowDiam τ y n`. -/
theorem leaderProjWindowMax_sub_leaderProjWindowMin_le_leaderWindowDiam [NeZero m]
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ)
    (hy : ∀ i, ContinuousOn (y i) (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) :
    leaderProjWindowMax y ((n : ℝ) * τ) τ v - leaderProjWindowMin y ((n : ℝ) * τ) τ v ≤
      leaderWindowDiam τ y n := by
  let Sy := projWindowSet y ((n : ℝ) * τ) τ v
  have hSy_c : IsCompact Sy := isCompact_projWindowSet hy v
  have hSy_ne : Sy.Nonempty := projWindowSet_nonempty y hτ v
  obtain ⟨i₁, s₁, hs₁, hr₁⟩ := hSy_c.sSup_mem hSy_ne
  obtain ⟨i₂, s₂, hs₂, hr₂⟩ := hSy_c.sInf_mem hSy_ne
  rw [leaderProjWindowMax_def, leaderProjWindowMin_def]
  change sSup Sy - sInf Sy ≤ _
  rw [hr₁, hr₂, ← inner_sub_left, leaderWindowDiam_def]
  refine (real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_pairWindowDist hy hy hs₁ hs₂)
    (norm_nonneg v)).trans ?_
  exact mul_le_of_le_one_right (pairWindowDist_nonneg _ _ _ _) hv

private lemma le_convex_comb_of_hasDerivAt {f f' : ℝ → ℝ} {a b r C : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, f' t ≤ r * (C - f t)) :
    f b ≤ Real.exp (-r * (b - a)) * f a + (1 - Real.exp (-r * (b - a))) * C := by
  let g : ℝ → ℝ := fun t ↦ (f t - C) * Real.exp (r * t)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (hcont.sub continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt g ((f' t + r * (f t - C)) * Real.exp (r * t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ f s - C) (f' t) t := (hderiv t ht).sub_const C
    have h2 : HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
    convert h1.mul h2 using 1
    ring
  have hanti : AntitoneOn g (Icc a b) := by
    have hIoo : interior (Icc a b) = Ioo a b := interior_Icc
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont
      (fun t ht ↦ (hg_deriv t (hIoo ▸ ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [hIoo] at ht
    rw [(hg_deriv t ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq t ht]) (Real.exp_pos _).le
  have hle : g b ≤ g a := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  dsimp [g] at hle
  have hdiv : f b - C ≤ (f a - C) * (Real.exp (r * a) / Real.exp (r * b)) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (Real.exp_pos _)).2 hle
  have hexp : Real.exp (r * a) / Real.exp (r * b) = Real.exp (-r * (b - a)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp] at hdiv
  linarith

private lemma eventually_lt_nhdsWithin_Ici {α : Type*} [Finite α]
    {f : α → ℝ → EuclideanSpace ℝ (Fin d)} {T₀ T M : ℝ} (hT : T₀ ≤ T)
    (hf : ∀ i, ContinuousOn (f i) (Ici T₀))
    (v : EuclideanSpace ℝ (Fin d)) (hM : ∀ i, inner ℝ (f i T) v < M) :
    ∃ δ > 0, ∀ s ∈ Ico T (T + δ), ∀ i, inner ℝ (f i s) v < M := by
  have hev : ∀ᶠ s in 𝓝[Ici T] T, ∀ i : α, inner ℝ (f i s) v < M := by
    rw [Filter.eventually_all]
    intro i
    have hcont : ContinuousWithinAt (fun s ↦ inner ℝ (f i s) v) (Ici T) T :=
      ((hf i T hT).mono (Ici_subset_Ici.2 hT)).inner continuousWithinAt_const
    exact hcont.eventually (gt_mem_nhds (hM i))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨δ, hδ, fun s hs i ↦ hball ⟨?_, hs.1⟩ i⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
  linarith [hs.2]

private lemma convex_comb_lt_add {x z M ε E : ℝ} (hε : 0 < ε) (hE : 0 < E)
    (hz : z ≤ M) (hx : x ≤ E * z + (1 - E) * (M + ε)) : x < M + ε := by
  have h1 : E * z ≤ E * M := mul_le_mul_of_nonneg_left hz hE.le
  have h2 : E * M + (1 - E) * (M + ε) = M + ε - E * ε := by ring
  have h3 : 0 < E * ε := mul_pos hE hε
  linarith

private lemma avg_kernel_mul_sub_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (a b : κ → ℝ) {c L U : ℝ} (hc_nn : 0 ≤ U - c)
    (ha0 : ∀ l, 0 ≤ a l) (haU : ∀ l, a l ≤ L) (hb : ∀ l, b l ≤ U) :
    ((Fintype.card κ : ℝ)⁻¹) * ∑ l : κ, a l * (b l - c) ≤ L * (U - c) := by
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∑ l : κ, a l * (b l - c) ≤ ∑ _l : κ, L * (U - c) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (hb l) c) (ha0 l)).trans
      (mul_le_mul_of_nonneg_right (haU l) hc_nn)
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard.le)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmul
  rwa [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul] at hmul

private lemma follower_inner_rhs_le [NeZero m] [NeZero N]
    {φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ) {K U : ℝ}
    (hφK : ∀ a b, φ a b ≤ K) (hρK : ∀ a b, ρ a b ≤ K)
    {τ₁ τ₂ : ℝ} {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin N} {t : ℝ}
    {v : EuclideanSpace ℝ (Fin d)}
    (hxi : inner ℝ (x i t) v ≤ U)
    (hx_del : ∀ l : Fin N, inner ℝ (x l (t - τ₂)) v ≤ U)
    (hy_del : ∀ l : Fin m, inner ℝ (y l (t - τ₁)) v ≤ U) :
    inner ℝ (particleFollowerRHS φ ρ τ₁ τ₂ y x i t) v ≤
      2 * K * (U - inner ℝ (x i t) v) := by
  have hgap : 0 ≤ U - inner ℝ (x i t) v := sub_nonneg.2 hxi
  rw [particleFollowerRHS_apply, inner_add_left, inner_smul_left, inner_smul_left,
    sum_inner, sum_inner]
  simp only [starRingEnd_apply, star_trivial, inner_smul_left, inner_sub_left]
  have h1 := avg_kernel_mul_sub_le (κ := Fin N)
    (fun l ↦ φ (x i t) (x l (t - τ₂))) (fun l ↦ inner ℝ (x l (t - τ₂)) v) hgap
    (fun l ↦ (hφ.pos _ _).le) (fun l ↦ hφK _ _) hx_del
  have h2 := avg_kernel_mul_sub_le (κ := Fin m)
    (fun l ↦ ρ (x i t) (y l (t - τ₁))) (fun l ↦ inner ℝ (y l (t - τ₁)) v) hgap
    (fun l ↦ (hρ.pos _ _).le) (fun l ↦ hρK _ _) hy_del
  simp only [Fintype.card_fin] at h1 h2
  linarith

private lemma leader_inner_rhs_le [NeZero m]
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) {K U : ℝ} (hψK : ∀ a b, ψ a b ≤ K)
    {τ₁ : ℝ} {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {j : Fin m} {t : ℝ}
    {v : EuclideanSpace ℝ (Fin d)}
    (hyj : inner ℝ (y j t) v ≤ U)
    (hy_del : ∀ l : Fin m, inner ℝ (y l (t - τ₁)) v ≤ U) :
    inner ℝ (particleLeaderRHS ψ τ₁ y j t) v ≤ K * (U - inner ℝ (y j t) v) := by
  have hgap : 0 ≤ U - inner ℝ (y j t) v := sub_nonneg.2 hyj
  rw [particleLeaderRHS_apply, inner_smul_left, sum_inner]
  simp only [starRingEnd_apply, star_trivial, inner_smul_left, inner_sub_left]
  have h1 := avg_kernel_mul_sub_le (κ := Fin m)
    (fun l ↦ ψ (y j t) (y l (t - τ₁))) (fun l ↦ inner ℝ (y l (t - τ₁)) v) hgap
    (fun l ↦ (hψ.pos _ _).le) (fun l ↦ hψK _ _) hy_del
  simpa only [Fintype.card_fin] using h1

private lemma finite_family_proj_invariance {ι : Type*} [Finite ι]
    {f f' : ι → ℝ → EuclideanSpace ℝ (Fin d)} {T₀ T τ M R : ℝ}
    (hT₀ : T₀ ≤ T - τ) (hτ : 0 ≤ τ)
    (hf_cont : ∀ i, ContinuousOn (f i) (Ici T₀))
    (hf_deriv : ∀ i, ∀ t > T, HasDerivAt (f i) (f' i t) t)
    (v : EuclideanSpace ℝ (Fin d))
    (hbase : ∀ t ∈ Icc (T - τ) T, ∀ i, inner ℝ (f i t) v ≤ M)
    (hineq : ∀ ε > 0, ∀ t > T,
      (∀ s : ℝ, T - τ ≤ s → s ≤ t → ∀ j, inner ℝ (f j s) v < M + ε) →
      ∀ i, inner ℝ (f' i t) v ≤ R * ((M + ε) - inner ℝ (f i t) v)) :
    ∀ {t : ℝ}, T - τ ≤ t → ∀ i, inner ℝ (f i t) v ≤ M := by
  have heps : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, T - τ ≤ t → ∀ i, inner ℝ (f i t) v < M + ε := by
    intro ε hε
    let S : Set ℝ := { u : ℝ | T < u ∧ ∀ s ∈ Ico T u, ∀ i, inner ℝ (f i s) v < M + ε }
    have hT_ge : T₀ ≤ T := hT₀.trans (by linarith)
    obtain ⟨δ, _, hloc⟩ := eventually_lt_nhdsWithin_Ici (M := M + ε) hT_ge hf_cont v
      (fun i ↦ by linarith [hbase T (right_mem_Icc.2 (by linarith)) i])
    have hS_ne : S.Nonempty := ⟨T + δ, by linarith, fun s hs ↦ hloc s hs⟩
    have hAll : ∀ u : ℝ, T ≤ u → ∀ i, inner ℝ (f i u) v < M + ε := by
      by_cases hbdd : BddAbove S
      · exfalso
        let U : ℝ := sSup S
        have hTU : T < U :=
          let ⟨u₀, hu₀⟩ := hS_ne
          hu₀.1.trans_le (le_csSup hbdd hu₀)
        have hIco : ∀ s ∈ Ico T U, ∀ i, inner ℝ (f i s) v < M + ε := by
          intro s hs
          rcases hs.1.eq_or_lt with rfl | hTs
          · exact fun i ↦ by linarith [hbase T (right_mem_Icc.2 (by linarith)) i]
          · obtain ⟨u, huS, hsu⟩ := exists_lt_of_lt_csSup hS_ne hs.2
            exact huS.2 s ⟨hs.1, hsu⟩
        have h_before : ∀ s : ℝ, T - τ ≤ s → s < U → ∀ i, inner ℝ (f i s) v < M + ε := by
          intro s hs1 hs2 i
          rcases lt_or_ge s T with hsT | _
          · linarith [hbase s ⟨hs1, hsT.le⟩ i]
          · exact hIco s ⟨by linarith, hs2⟩ i
        have hIcc_TU : Icc T U ⊆ Ici T₀ := fun _ hs ↦ mem_Ici.2 (hT_ge.trans hs.1)
        have hi_U : ∀ i, inner ℝ (f i U) v < M + ε := fun i ↦ by
          have hcomb := le_convex_comb_of_hasDerivAt hTU.le
            (((hf_cont i).mono hIcc_TU).inner continuousOn_const)
            (fun t ht ↦ by simpa using (hf_deriv i t ht.1).inner ℝ (hasDerivAt_const t v))
            (fun t ht ↦ hineq ε hε t ht.1
              (fun s hs1 hs2 ↦ h_before s hs1 (hs2.trans_lt ht.2)) i)
          exact convex_comb_lt_add hε (Real.exp_pos _)
            (hbase T (right_mem_Icc.2 (by linarith)) i) hcomb
        obtain ⟨δ₁, _, hloc1⟩ :=
          eventually_lt_nhdsWithin_Ici (M := M + ε) (hT_ge.trans hTU.le) hf_cont v hi_U
        have hmem_S : U + δ₁ ∈ S := ⟨by linarith, fun s hs ↦ by
          rcases lt_or_ge s U with hsU | hUs
          · exact hIco s ⟨hs.1, hsU⟩
          · exact hloc1 s ⟨hUs, hs.2⟩⟩
        linarith [le_csSup hbdd hmem_S]
      · intro u hu
        rcases hu.eq_or_lt with rfl | _
        · exact fun i ↦ by linarith [hbase T (right_mem_Icc.2 (by linarith)) i]
        · obtain ⟨w, hwS, huw⟩ := not_bddAbove_iff.1 hbdd u
          exact hwS.2 u ⟨hu, huw⟩
    intro t ht
    rcases lt_or_ge t T with htT | hTt
    · exact fun i ↦ by linarith [hbase t ⟨ht, htT.le⟩ i]
    · exact hAll t hTt
  intro t ht i
  exact le_of_forall_pos_lt_add fun ε hε ↦ heps ε hε t ht i

/-- Directional projections along any vector `v` remain bounded above by
`projWindowMax y x T (max τ₁ τ₂) v` for all `t ≥ T - max τ₁ τ₂`. -/
theorem inner_le_projWindowMax_of_isParticleSol [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) {T : ℝ} (hT : 0 ≤ T)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∀ {t : ℝ}, T - max τ₁ τ₂ ≤ t →
      (∀ i : Fin N, inner ℝ (x i t) v ≤ projWindowMax y x T (max τ₁ τ₂) v) ∧
      (∀ j : Fin m, inner ℝ (y j t) v ≤ projWindowMax y x T (max τ₁ τ₂) v) := by
  let τ : ℝ := max τ₁ τ₂
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  have hIcc_sub : Icc (T - τ) T ⊆ Ici (-τ) := fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT])
  have hbase : ∀ t ∈ Icc (T - τ) T, ∀ a : Fin N ⊕ Fin m,
      inner ℝ (Sum.elim x y a t) v ≤ projWindowMax y x T τ v := by
    intro t ht a
    have hmax := le_projWindowMax (fun i ↦ (hsol.2.1 i).mono hIcc_sub)
      (fun j ↦ (hsol.1 j).mono hIcc_sub) v
    cases a with
    | inl i => exact hmax.1 i t ht
    | inr j => exact hmax.2 j t ht
  have hmain : ∀ {t : ℝ}, T - τ ≤ t → ∀ a : Fin N ⊕ Fin m,
      inner ℝ (Sum.elim x y a t) v ≤ projWindowMax y x T τ v :=
    finite_family_proj_invariance (f := Sum.elim x y)
      (f' := Sum.elim (particleFollowerRHS φ ρ τ₁ τ₂ y x) (particleLeaderRHS ψ τ₁ y))
      (T₀ := -τ) (T := T) (τ := τ) (M := projWindowMax y x T τ v) (R := 2 * kernelBound ψ φ ρ)
      (by linarith) hτ
      (fun a ↦ match a with | .inl i => hsol.2.1 i | .inr j => hsol.1 j)
      (fun a t ht ↦ match a with
        | .inl i => hsol.2.2.2.1 i t (hT.trans_lt ht)
        | .inr j => hsol.2.2.1 j t (hT.trans_lt ht))
      v hbase fun ε _ t _ hbefore a ↦ by
        cases a with
        | inl i =>
          exact follower_inner_rhs_le hφ hρ (le_kernelBound_mid hφ) (le_kernelBound_right hρ)
            (hbefore t (by linarith) le_rfl (Sum.inl i)).le
            (fun l ↦ (hbefore (t - τ₂) (by linarith [le_max_right τ₁ τ₂])
              (by linarith [hτ₂]) (Sum.inl l)).le)
            (fun l ↦ (hbefore (t - τ₁) (by linarith [le_max_left τ₁ τ₂])
              (by linarith [hτ₁]) (Sum.inr l)).le)
        | inr j =>
          have h1 := leader_inner_rhs_le hψ (le_kernelBound_left (φ := φ) (ρ := ρ) hψ) (τ₁ := τ₁)
            (hbefore t (by linarith) le_rfl (Sum.inr j)).le
            (fun l ↦ (hbefore (t - τ₁) (by linarith [le_max_left τ₁ τ₂])
              (by linarith [hτ₁]) (Sum.inr l)).le)
          have hgap : 0 ≤ projWindowMax y x T τ v + ε - inner ℝ (y j t) v :=
            sub_nonneg.2 (hbefore t (by linarith) le_rfl (Sum.inr j)).le
          exact h1.trans (mul_le_mul_of_nonneg_right
            (by linarith [(kernelBound_pos (φ := φ) (ρ := ρ) hψ).le]) hgap)
  intro t ht
  exact ⟨fun i ↦ hmain ht (Sum.inl i), fun j ↦ hmain ht (Sum.inr j)⟩

/-- Directional projections along any vector `v` remain bounded below by
`projWindowMin y x T (max τ₁ τ₂) v` for all `t ≥ T - max τ₁ τ₂`. -/
theorem projWindowMin_le_inner_of_isParticleSol [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) {T : ℝ} (hT : 0 ≤ T)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∀ {t : ℝ}, T - max τ₁ τ₂ ≤ t →
      (∀ i : Fin N, projWindowMin y x T (max τ₁ τ₂) v ≤ inner ℝ (x i t) v) ∧
      (∀ j : Fin m, projWindowMin y x T (max τ₁ τ₂) v ≤ inner ℝ (y j t) v) := by
  intro t ht
  have hneg := inner_le_projWindowMax_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol hT (-v) ht
  rw [projWindowMin_eq_neg_projWindowMax_neg]
  exact ⟨fun i ↦ neg_le.1 (by simpa only [inner_neg_right] using hneg.1 i),
    fun j ↦ neg_le.1 (by simpa only [inner_neg_right] using hneg.2 j)⟩

/-- Leader-only directional projection upper bound along `v` depending solely on `ψ`. -/
theorem leader_inner_le_projWindowMax [NeZero m]
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) {τ₁ τ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ)
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy_cont : ∀ i, ContinuousOn (y i) (Ici (-τ)))
    (hy_deriv : ∀ i, ∀ t > 0, HasDerivAt (y i) (particleLeaderRHS ψ τ₁ y i t) t)
    {T : ℝ} (hT : 0 ≤ T) (v : EuclideanSpace ℝ (Fin d)) :
    ∀ {t : ℝ}, T - τ ≤ t → ∀ i : Fin m, inner ℝ (y i t) v ≤ leaderProjWindowMax y T τ v := by
  have hIcc_sub : Icc (T - τ) T ⊆ Ici (-τ) := fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT])
  have hbase : ∀ t ∈ Icc (T - τ) T, ∀ j : Fin m,
      inner ℝ (y j t) v ≤ leaderProjWindowMax y T τ v :=
    fun t ht _ ↦ le_leaderProjWindowMax (fun i ↦ (hy_cont i).mono hIcc_sub) v ht
  intro t ht i
  exact finite_family_proj_invariance (f := y) (f' := particleLeaderRHS ψ τ₁ y)
    (T₀ := -τ) (T := T) (τ := τ) (M := leaderProjWindowMax y T τ v) (R := kernelInfNorm ψ)
    (by linarith) (hτ₁.trans hτ) hy_cont (fun j s hs ↦ hy_deriv j s (hT.trans_lt hs))
    v hbase (fun _ _ s _ hbefore j ↦
      leader_inner_rhs_le hψ (fun a b ↦ (le_abs_self _).trans (abs_le_kernelInfNorm hψ a b))
        (τ₁ := τ₁) (hbefore s (by linarith) le_rfl j).le
        (fun l ↦ (hbefore (s - τ₁) (by linarith [hτ]) (by linarith [hτ₁]) l).le)) ht i

/-- Leader-only directional projection lower bound (companion to
`leader_inner_le_projWindowMax`). -/
theorem leaderProjWindowMin_le_leader_inner [NeZero m]
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) {τ₁ τ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ)
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy_cont : ∀ i, ContinuousOn (y i) (Ici (-τ)))
    (hy_deriv : ∀ i, ∀ t > 0, HasDerivAt (y i) (particleLeaderRHS ψ τ₁ y i t) t)
    {T : ℝ} (hT : 0 ≤ T) (v : EuclideanSpace ℝ (Fin d)) :
    ∀ {t : ℝ}, T - τ ≤ t → ∀ i : Fin m, leaderProjWindowMin y T τ v ≤ inner ℝ (y i t) v := by
  intro t ht i
  rw [leaderProjWindowMin_eq_neg_leaderProjWindowMax_neg]
  exact neg_le.1 (by
    simpa only [inner_neg_right] using
      leader_inner_le_projWindowMax hψ hτ₁ hτ hy_cont hy_deriv hT (-v) ht i)

end Projections

/-! ### 2. Uniform Pairwise Bounds, Window Monotonicity, and Kernel Lower Bounds -/

section UniformBounds

variable {d m N : ℕ}

private lemma norm_sub_le_particleWindowDiam_aux [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (n : ℕ) {p q : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ v, inner ℝ p v ≤ projWindowMax y x ((n : ℝ) * max τ₁ τ₂) (max τ₁ τ₂) v)
    (hq : ∀ v, projWindowMin y x ((n : ℝ) * max τ₁ τ₂) (max τ₁ τ₂) v ≤ inner ℝ q v) :
    ‖p - q‖ ≤ particleWindowDiam (max τ₁ τ₂) y x n := by
  let τ : ℝ := max τ₁ τ₂
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  by_cases h0 : p - q = 0
  · rw [h0, norm_zero]
    exact particleWindowDiam_nonneg _ _ _ _
  · have hpos : 0 < ‖p - q‖ := norm_pos_iff.2 h0
    have hIcc_sub : Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ⊆ Ici (-τ) := fun _ hs ↦ by
      have hn : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
      exact mem_Ici.2 (by linarith [hs.1])
    have hsq : ‖p - q‖ ^ 2 ≤ particleWindowDiam τ y x n * ‖p - q‖ := by
      calc ‖p - q‖ ^ 2 = inner ℝ (p - q) (p - q) := (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ p (p - q) - inner ℝ q (p - q) := inner_sub_left _ _ _
        _ ≤ projWindowMax y x ((n : ℝ) * τ) τ (p - q) -
              projWindowMin y x ((n : ℝ) * τ) τ (p - q) := sub_le_sub (hp _) (hq _)
        _ ≤ particleWindowDiam τ y x n * ‖p - q‖ :=
              projWindowMax_sub_projWindowMin_le_mul_norm hτ n
                (fun j ↦ (hsol.2.1 j).mono hIcc_sub)
                (fun i ↦ (hsol.1 i).mono hIcc_sub) (p - q)
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos

/-- All pairwise follower-follower, leader-leader, and leader-follower distances at times
`s, t ≥ n * max τ₁ τ₂ - max τ₁ τ₂` are bounded by `particleWindowDiam (max τ₁ τ₂) y x n`. -/
theorem norm_sub_le_particleWindowDiam [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (n : ℕ) {s t : ℝ}
    (hs : (n : ℝ) * max τ₁ τ₂ - max τ₁ τ₂ ≤ s)
    (ht : (n : ℝ) * max τ₁ τ₂ - max τ₁ τ₂ ≤ t) :
    (∀ i j : Fin N, ‖x i s - x j t‖ ≤ particleWindowDiam (max τ₁ τ₂) y x n) ∧
    (∀ i j : Fin m, ‖y i s - y j t‖ ≤ particleWindowDiam (max τ₁ τ₂) y x n) ∧
    (∀ (i : Fin m) (j : Fin N), ‖y i s - x j t‖ ≤ particleWindowDiam (max τ₁ τ₂) y x n) := by
  have hT : 0 ≤ (n : ℝ) * max τ₁ τ₂ := mul_nonneg (Nat.cast_nonneg n) (le_max_of_le_left hτ₁)
  have hU := fun v ↦ inner_le_projWindowMax_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol hT v hs
  have hL := fun v ↦ projWindowMin_le_inner_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol hT v ht
  refine ⟨fun i j ↦ norm_sub_le_particleWindowDiam_aux hτ₁ hsol n
      (fun v ↦ (hU v).1 i) (fun v ↦ (hL v).1 j),
    fun i j ↦ norm_sub_le_particleWindowDiam_aux hτ₁ hsol n
      (fun v ↦ (hU v).2 i) (fun v ↦ (hL v).2 j),
    fun i j ↦ norm_sub_le_particleWindowDiam_aux hτ₁ hsol n
      (fun v ↦ (hU v).2 i) (fun v ↦ (hL v).1 j)⟩

/-- One-step monotonicity of the window diameters: `particleWindowDiam τ y x (n + 1) ≤
particleWindowDiam τ y x n`. -/
theorem particleWindowDiam_succ_le [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (n : ℕ) :
    particleWindowDiam (max τ₁ τ₂) y x (n + 1) ≤ particleWindowDiam (max τ₁ τ₂) y x n := by
  let τ : ℝ := max τ₁ τ₂
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  have hD_nn : 0 ≤ particleWindowDiam τ y x n := particleWindowDiam_nonneg _ _ _ _
  have hshift {s : ℝ} (hs : s ∈ Icc (((n + 1 : ℕ) : ℝ) * τ - τ) (((n + 1 : ℕ) : ℝ) * τ)) :
      (n : ℝ) * τ - τ ≤ s := by
    push_cast at hs
    linarith [hs.1, hτ]
  rw [particleWindowDiam_def]
  refine max_le (Real.sSup_le ?_ hD_nn) (max_le (Real.sSup_le ?_ hD_nn) (Real.sSup_le ?_ hD_nn))
  · rintro _ ⟨i, j, s, hs, t, ht, rfl⟩
    exact (norm_sub_le_particleWindowDiam hψ hφ hρ hτ₁ hτ₂ hsol n (hshift hs) (hshift ht)).1 i j
  · rintro _ ⟨i, j, s, hs, t, ht, rfl⟩
    exact (norm_sub_le_particleWindowDiam hψ hφ hρ hτ₁ hτ₂ hsol n (hshift hs) (hshift ht)).2.1 i j
  · rintro _ ⟨i, j, s, hs, t, ht, rfl⟩
    exact (norm_sub_le_particleWindowDiam hψ hφ hρ hτ₁ hτ₂ hsol n (hshift hs) (hshift ht)).2.2 i j

/-- Antitonicity of the sequence `n ↦ particleWindowDiam (max τ₁ τ₂) y x n` on `ℕ`. -/
theorem antitone_particleWindowDiam [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) :
    Antitone (particleWindowDiam (max τ₁ τ₂) y x) :=
  antitone_nat_of_succ_le (particleWindowDiam_succ_le hψ hφ hρ hτ₁ hτ₂ hsol)

/-- Instantaneous diameter `particleDiam y x t` is bounded by `D_n` whenever `t ≥ n * τ - τ`. -/
theorem particleDiam_le_particleWindowDiam [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (n : ℕ) {t : ℝ}
    (ht : (n : ℝ) * max τ₁ τ₂ - max τ₁ τ₂ ≤ t) :
    particleDiam y x t ≤ particleWindowDiam (max τ₁ τ₂) y x n := by
  have hD_nn : 0 ≤ particleWindowDiam (max τ₁ τ₂) y x n := particleWindowDiam_nonneg _ _ _ _
  have hbd := norm_sub_le_particleWindowDiam hψ hφ hρ hτ₁ hτ₂ hsol n ht ht
  rw [particleDiam_def]
  refine max_le (Real.sSup_le ?_ hD_nn) (max_le (Real.sSup_le ?_ hD_nn) (Real.sSup_le ?_ hD_nn))
  · rintro _ ⟨i, j, rfl⟩; exact hbd.1 i j
  · rintro _ ⟨i, j, rfl⟩; exact hbd.2.1 i j
  · rintro _ ⟨i, j, rfl⟩; exact hbd.2.2 i j

/-- Uniform strictly positive lower bounds `ballKernelMin ψ C₀`, `ballKernelMin φ C₀`, and
`ballKernelMin ρ C₀` on the particle interaction weights for all `t ≥ 0`. -/
theorem ballKernelMin_le_particleWeights
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) {t : ℝ} (ht : 0 ≤ t) :
    let C₀ := particleInitRadius (max τ₁ τ₂) y₀ x₀
    (0 < ballKernelMin ψ C₀ ∧ ∀ i j : Fin m, ballKernelMin ψ C₀ ≤ ψ (y i t) (y j (t - τ₁))) ∧
    (0 < ballKernelMin φ C₀ ∧ ∀ i j : Fin N, ballKernelMin φ C₀ ≤ φ (x i t) (x j (t - τ₂))) ∧
    (0 < ballKernelMin ρ C₀ ∧
      ∀ (i : Fin N) (j : Fin m), ballKernelMin ρ C₀ ≤ ρ (x i t) (y j (t - τ₁))) := by
  let τ : ℝ := max τ₁ τ₂
  let C₀ : ℝ := particleInitRadius τ y₀ x₀
  have hC₀ : 0 ≤ C₀ := particleInitRadius_nonneg _ _ _
  have hbt := norm_le_particleInitRadius_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol t
    (by linarith [le_max_left τ₁ τ₂])
  have hbt1 := norm_le_particleInitRadius_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol (t - τ₁)
    (by linarith [le_max_left τ₁ τ₂])
  have hbt2 := norm_le_particleInitRadius_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol (t - τ₂)
    (by linarith [le_max_right τ₁ τ₂])
  exact ⟨⟨ballKernelMin_pos hψ hC₀, fun i j ↦ ballKernelMin_le hψ (hbt.1 i) (hbt1.1 j)⟩,
    ⟨ballKernelMin_pos hφ hC₀, fun i j ↦ ballKernelMin_le hφ (hbt.2 i) (hbt2.2 j)⟩,
    ⟨ballKernelMin_pos hρ hC₀, fun i j ↦ ballKernelMin_le hρ (hbt.2 i) (hbt1.1 j)⟩⟩

/-- Uniform combined lower bound `0 < kernelMinBound ψ φ ρ C₀` on all three particle interaction
weights for `t ≥ 0`. -/
theorem kernelMinBound_le_particleWeights
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) {t : ℝ} (ht : 0 ≤ t) :
    let Λ := kernelMinBound ψ φ ρ (particleInitRadius (max τ₁ τ₂) y₀ x₀)
    0 < Λ ∧
    (∀ i j : Fin m, Λ ≤ ψ (y i t) (y j (t - τ₁))) ∧
    (∀ i j : Fin N, Λ ≤ φ (x i t) (x j (t - τ₂))) ∧
    (∀ (i : Fin N) (j : Fin m), Λ ≤ ρ (x i t) (y j (t - τ₁))) := by
  have hmin := ballKernelMin_le_particleWeights hψ hφ hρ hτ₁ hτ₂ hsol ht
  have hC₀ : 0 ≤ particleInitRadius (max τ₁ τ₂) y₀ x₀ := particleInitRadius_nonneg _ _ _
  refine ⟨kernelMinBound_pos hψ hφ hρ hC₀, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [kernelMinBound_def]
    exact (min_le_left _ _).trans (hmin.1.2 i j)
  · rw [kernelMinBound_def]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hmin.2.1.2 i j)
  · rw [kernelMinBound_def]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hmin.2.2.2 i j)

/-- Counterexample showing that `ballKernelMin ψ C₀` need not bound the follower interaction
kernel `φ (x i t) (x j (t - τ₂))` from below even under `2 ≤ m < N`, `0 < τ₁`, `0 < τ₂`, and
Lipschitz weight kernels. -/
theorem not_remark25_psi_min_bound :
    ¬ ∀ {d m N : ℕ} [NeZero m] [NeZero N]
        {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        {Lψ Lφ Lρ : ℝ≥0}
        {τ₁ τ₂ : ℝ} {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
        {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
        {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
        {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)},
        IsLipWeightKernel ψ Lψ → IsLipWeightKernel φ Lφ → IsLipWeightKernel ρ Lρ →
        0 < τ₁ → 0 < τ₂ → 2 ≤ m → m < N →
        IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x →
        ∀ (i j : Fin N) (t : ℝ), 0 ≤ t →
          ballKernelMin ψ (particleInitRadius (max τ₁ τ₂) y₀ x₀) ≤ φ (x i t) (x j (t - τ₂)) := by
  intro H
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 2
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  let ρ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  let y : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e₀
  let x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e₀
  have hψ : IsLipWeightKernel ψ 0 :=
    ⟨LipschitzWith.const 2, fun _ _ ↦ by norm_num, ⟨2, fun _ _ ↦ le_rfl⟩⟩
  have hφ : IsLipWeightKernel φ 0 :=
    ⟨LipschitzWith.const 1, fun _ _ ↦ zero_lt_one, ⟨1, fun _ _ ↦ le_rfl⟩⟩
  have hsol : IsParticleSol ψ φ ρ 1 1 y x y x := by
    refine ⟨fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const, fun i t _ ↦ ?_,
      fun i t _ ↦ ?_, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    · rw [show particleLeaderRHS ψ 1 y i t = 0 by simp [particleLeaderRHS_apply, y]]
      exact hasDerivAt_const t e₀
    · rw [show particleFollowerRHS φ ρ 1 1 y x i t = 0 by
        simp [particleFollowerRHS_apply, y, x]]
      exact hasDerivAt_const t e₀
  have hbad := H hψ hφ hφ zero_lt_one zero_lt_one le_rfl (by decide) hsol 0 0 0 le_rfl
  have hC₀_nn : 0 ≤ particleInitRadius (max (1 : ℝ) 1) y x := particleInitRadius_nonneg _ _ _
  have hball : ballKernelMin ψ (particleInitRadius (max (1 : ℝ) 1) y x) = 2 := by
    rw [ballKernelMin_def]
    have him : uncurry ψ '' (closedBall 0 (particleInitRadius (max (1 : ℝ) 1) y x) ×ˢ
        closedBall 0 (particleInitRadius (max (1 : ℝ) 1) y x)) = {(2 : ℝ)} := by
      ext r; simp only [mem_image, mem_prod, mem_singleton_iff, ψ]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦
        ⟨(0, 0), ⟨mem_closedBall_self hC₀_nn, mem_closedBall_self hC₀_nn⟩, hr.symm⟩⟩
    rw [him, csInf_singleton]
  dsimp [φ] at hbad
  linarith

end UniformBounds

/-! ### 3. Directional Contraction Estimates (`Lemma \ref{5}` and `Remark \eqref{5D}`) -/

section DirectionalContraction

variable {d m N : ℕ}

/-- Single-follower directional upper bound along `v` over `[t₀, t]` with `t₀ ≥ n * max τ₁ τ₂`. -/
theorem follower_inner_le_of_isParticleSol [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (n : ℕ)
    {t₀ t : ℝ} (ht₀ : (n : ℝ) * max τ₁ τ₂ ≤ t₀) (ht : t₀ ≤ t)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    inner ℝ (x i t) v ≤
      Real.exp (-2 * kernelBound ψ φ ρ * (t - t₀)) * inner ℝ (x i t₀) v +
        (1 - Real.exp (-2 * kernelBound ψ φ ρ * (t - t₀))) *
          projWindowMax y x ((n : ℝ) * max τ₁ τ₂) (max τ₁ τ₂) v := by
  let τ : ℝ := max τ₁ τ₂
  let K : ℝ := kernelBound ψ φ ρ
  let M : ℝ := projWindowMax y x ((n : ℝ) * τ) τ v
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  have hT : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  have hIcc : Icc t₀ t ⊆ Ici (-τ) := fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT, ht₀, hτ])
  have hU (s : ℝ) (hs : (n : ℝ) * τ - τ ≤ s) :=
    inner_le_projWindowMax_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol hT v (t := s) hs
  have hineq : ∀ s ∈ Ioo t₀ t,
      inner ℝ (particleFollowerRHS φ ρ τ₁ τ₂ y x i s) v ≤ 2 * K * (M - inner ℝ (x i s) v) :=
    fun s hs ↦ follower_inner_rhs_le hφ hρ (le_kernelBound_mid hφ) (le_kernelBound_right hρ)
      ((hU s (by linarith [hs.1, ht₀, hτ])).1 i)
      (fun l ↦ (hU (s - τ₂) (by linarith [hs.1, ht₀, le_max_right τ₁ τ₂])).1 l)
      (fun l ↦ (hU (s - τ₁) (by linarith [hs.1, ht₀, le_max_left τ₁ τ₂])).2 l)
  have hcomb := le_convex_comb_of_hasDerivAt ht (((hsol.2.1 i).mono hIcc).inner continuousOn_const)
    (fun s hs ↦ by
      simpa using (hsol.2.2.2.1 i s (by linarith [hs.1, ht₀, hT])).inner ℝ (hasDerivAt_const s v))
    hineq
  rwa [show -(2 * K) * (t - t₀) = -2 * K * (t - t₀) by ring] at hcomb

/-- Single-leader directional upper bound along `v` over `[t₀, t]` with `t₀ ≥ n * max τ₁ τ₂`. -/
theorem leader_inner_le_of_isParticleSol [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (n : ℕ)
    {t₀ t : ℝ} (ht₀ : (n : ℝ) * max τ₁ τ₂ ≤ t₀) (ht : t₀ ≤ t)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    inner ℝ (y i t) v ≤
      Real.exp (-2 * kernelBound ψ φ ρ * (t - t₀)) * inner ℝ (y i t₀) v +
        (1 - Real.exp (-2 * kernelBound ψ φ ρ * (t - t₀))) *
          projWindowMax y x ((n : ℝ) * max τ₁ τ₂) (max τ₁ τ₂) v := by
  let τ : ℝ := max τ₁ τ₂
  let K : ℝ := kernelBound ψ φ ρ
  let M : ℝ := projWindowMax y x ((n : ℝ) * τ) τ v
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  have hT : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  have hIcc : Icc t₀ t ⊆ Ici (-τ) := fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT, ht₀, hτ])
  have hU (s : ℝ) (hs : (n : ℝ) * τ - τ ≤ s) :=
    (inner_le_projWindowMax_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol hT v (t := s) hs).2
  have hineq : ∀ s ∈ Ioo t₀ t,
      inner ℝ (particleLeaderRHS ψ τ₁ y i s) v ≤ 2 * K * (M - inner ℝ (y i s) v) := by
    intro s hs
    have h1 := leader_inner_rhs_le hψ (le_kernelBound_left (φ := φ) (ρ := ρ) hψ) (τ₁ := τ₁)
      (hU s (by linarith [hs.1, ht₀, hτ]) i)
      (fun l ↦ hU (s - τ₁) (by linarith [hs.1, ht₀, le_max_left τ₁ τ₂]) l)
    have hgap : 0 ≤ M - inner ℝ (y i s) v := sub_nonneg.2 (hU s (by linarith [hs.1, ht₀, hτ]) i)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by linarith [(kernelBound_pos (φ := φ) (ρ := ρ) hψ).le]) hgap)
  have hcomb := le_convex_comb_of_hasDerivAt ht (((hsol.1 i).mono hIcc).inner continuousOn_const)
    (fun s hs ↦ by
      simpa using (hsol.2.2.1 i s (by linarith [hs.1, ht₀, hT])).inner ℝ (hasDerivAt_const s v))
    hineq
  rwa [show -(2 * K) * (t - t₀) = -2 * K * (t - t₀) by ring] at hcomb

/-- Single-follower directional lower bound along `v` over `[t₀, t]` with `t₀ ≥ n * max τ₁ τ₂`. -/
theorem le_follower_inner_of_isParticleSol [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (n : ℕ)
    {t₀ t : ℝ} (ht₀ : (n : ℝ) * max τ₁ τ₂ ≤ t₀) (ht : t₀ ≤ t)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    Real.exp (-2 * kernelBound ψ φ ρ * (t - t₀)) * inner ℝ (x j t₀) v +
        (1 - Real.exp (-2 * kernelBound ψ φ ρ * (t - t₀))) *
          projWindowMin y x ((n : ℝ) * max τ₁ τ₂) (max τ₁ τ₂) v ≤
      inner ℝ (x j t) v := by
  have h := follower_inner_le_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n ht₀ ht (-v) j
  rw [projWindowMin_eq_neg_projWindowMax_neg]
  simp only [inner_neg_right] at h
  linarith

/-- Single-leader directional lower bound along `v` over `[t₀, t]` with `t₀ ≥ n * max τ₁ τ₂`. -/
theorem le_leader_inner_of_isParticleSol [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) (n : ℕ)
    {t₀ t : ℝ} (ht₀ : (n : ℝ) * max τ₁ τ₂ ≤ t₀) (ht : t₀ ≤ t)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    Real.exp (-2 * kernelBound ψ φ ρ * (t - t₀)) * inner ℝ (y j t₀) v +
        (1 - Real.exp (-2 * kernelBound ψ φ ρ * (t - t₀))) *
          projWindowMin y x ((n : ℝ) * max τ₁ τ₂) (max τ₁ τ₂) v ≤
      inner ℝ (y j t) v := by
  have h := leader_inner_le_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n ht₀ ht (-v) j
  rw [projWindowMin_eq_neg_projWindowMax_neg]
  simp only [inner_neg_right] at h
  linarith

/-- Directional projection contraction for follower-follower, leader-leader, and follower-leader
pairs along any unit vector `v` for `t ≥ t₀ ≥ n * max τ₁ τ₂`. -/
theorem directional_contraction_of_isParticleSol [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (n : ℕ) {t₀ t : ℝ}
    (ht₀ : (n : ℝ) * max τ₁ τ₂ ≤ t₀) (ht : t₀ ≤ t) :
    let τ := max τ₁ τ₂
    let K := kernelBound ψ φ ρ
    let D := particleWindowDiam τ y x n
    (∀ i j : Fin N,
      inner ℝ (x i t - x j t) v ≤
        Real.exp (-2 * K * (t - t₀)) * inner ℝ (x i t₀ - x j t₀) v +
          (1 - Real.exp (-2 * K * (t - t₀))) * D) ∧
    (∀ i j : Fin m,
      inner ℝ (y i t - y j t) v ≤
        Real.exp (-2 * K * (t - t₀)) * inner ℝ (y i t₀ - y j t₀) v +
          (1 - Real.exp (-2 * K * (t - t₀))) * D) ∧
    (∀ (i : Fin N) (j : Fin m),
      inner ℝ (x i t - y j t) v ≤
        Real.exp (-2 * K * (t - t₀)) * inner ℝ (x i t₀ - y j t₀) v +
          (1 - Real.exp (-2 * K * (t - t₀))) * D) := by
  let τ : ℝ := max τ₁ τ₂
  let K : ℝ := kernelBound ψ φ ρ
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  have hT : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  have hIcc_sub : Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ⊆ Ici (-τ) :=
    fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT])
  have hspread := projWindowMax_sub_projWindowMin_le_particleWindowDiam hτ n
    (fun k ↦ (hsol.2.1 k).mono hIcc_sub) (fun k ↦ (hsol.1 k).mono hIcc_sub) hv.le
  have hcoeff_nn : 0 ≤ 1 - Real.exp (-2 * K * (t - t₀)) := by
    have hK_nn : 0 ≤ K := (kernelBound_pos hψ).le
    linarith [Real.exp_le_one_iff.2 (by nlinarith [sub_nonneg.2 ht] : -2 * K * (t - t₀) ≤ 0)]
  have hcombine (a b a₀ b₀ : ℝ)
      (ha : a ≤ Real.exp (-2 * K * (t - t₀)) * a₀ +
        (1 - Real.exp (-2 * K * (t - t₀))) * projWindowMax y x ((n : ℝ) * τ) τ v)
      (hb : Real.exp (-2 * K * (t - t₀)) * b₀ +
        (1 - Real.exp (-2 * K * (t - t₀))) * projWindowMin y x ((n : ℝ) * τ) τ v ≤ b) :
      a - b ≤ Real.exp (-2 * K * (t - t₀)) * (a₀ - b₀) +
        (1 - Real.exp (-2 * K * (t - t₀))) * particleWindowDiam τ y x n := by
    have hmul := mul_le_mul_of_nonneg_left hspread hcoeff_nn
    linarith
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [inner_sub_left]
    exact hcombine _ _ _ _
      (follower_inner_le_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n ht₀ ht v i)
      (le_follower_inner_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n ht₀ ht v j)
  · simp only [inner_sub_left]
    exact hcombine _ _ _ _
      (leader_inner_le_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n ht₀ ht v i)
      (le_leader_inner_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n ht₀ ht v j)
  · simp only [inner_sub_left]
    exact hcombine _ _ _ _
      (follower_inner_le_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n ht₀ ht v i)
      (le_leader_inner_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol n ht₀ ht v j)

/-- Sharper leader-only directional projection contraction along any unit vector `v` with rate
`kernelBound ψ φ ρ` and `leaderWindowDiam (max τ₁ τ₂) y n`. -/
theorem leader_directional_contraction_of_isParticleSol [NeZero m]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (n : ℕ) {t₀ t : ℝ}
    (ht₀ : (n : ℝ) * max τ₁ τ₂ ≤ t₀) (ht : t₀ ≤ t) :
    let τ := max τ₁ τ₂
    let K := kernelBound ψ φ ρ
    ∀ i j : Fin m,
      inner ℝ (y i t - y j t) v ≤
        Real.exp (-K * (t - t₀)) * inner ℝ (y i t₀ - y j t₀) v +
          (1 - Real.exp (-K * (t - t₀))) * leaderWindowDiam τ y n := by
  let τ : ℝ := max τ₁ τ₂
  let K : ℝ := kernelBound ψ φ ρ
  have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  have hT : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  have hIcc_sub : Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ⊆ Ici (-τ) :=
    fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT])
  have hIcc : Icc t₀ t ⊆ Ici (-τ) := fun _ hs ↦ mem_Ici.2 (by linarith [hs.1, hT, ht₀])
  have hupper : ∀ (w : EuclideanSpace ℝ (Fin d)) (i : Fin m),
      inner ℝ (y i t) w ≤
        Real.exp (-K * (t - t₀)) * inner ℝ (y i t₀) w +
          (1 - Real.exp (-K * (t - t₀))) * leaderProjWindowMax y ((n : ℝ) * τ) τ w := by
    intro w i
    have hU : ∀ s : ℝ, (n : ℝ) * τ - τ ≤ s → ∀ l : Fin m,
        inner ℝ (y l s) w ≤ leaderProjWindowMax y ((n : ℝ) * τ) τ w :=
      fun s hs l ↦ leader_inner_le_projWindowMax hψ hτ₁ (le_max_left τ₁ τ₂) hsol.1
        hsol.2.2.1 hT w hs l
    have hineq : ∀ s ∈ Ioo t₀ t,
        inner ℝ (particleLeaderRHS ψ τ₁ y i s) w ≤
          K * (leaderProjWindowMax y ((n : ℝ) * τ) τ w - inner ℝ (y i s) w) := fun s hs ↦
      leader_inner_rhs_le hψ (le_kernelBound_left (φ := φ) (ρ := ρ) hψ) (τ₁ := τ₁)
        (hU s (by linarith [hs.1, ht₀]) i)
        (fun l ↦ hU (s - τ₁) (by linarith [hs.1, ht₀, le_max_left τ₁ τ₂]) l)
    have hcomb := le_convex_comb_of_hasDerivAt ht (((hsol.1 i).mono hIcc).inner continuousOn_const)
      (fun s hs ↦ by
        simpa using (hsol.2.2.1 i s (by linarith [hs.1, ht₀, hT])).inner ℝ (hasDerivAt_const s w))
      hineq
    rwa [show -(K) * (t - t₀) = -K * (t - t₀) by ring] at hcomb
  have hspread := leaderProjWindowMax_sub_leaderProjWindowMin_le_leaderWindowDiam hτ n
    (fun k ↦ (hsol.1 k).mono hIcc_sub) hv.le
  have hcoeff_nn : 0 ≤ 1 - Real.exp (-K * (t - t₀)) := by
    have harg : -K * (t - t₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (kernelBound_pos (φ := φ) (ρ := ρ) hψ).le) (sub_nonneg.2 ht)
    linarith [Real.exp_le_one_iff.2 harg]
  dsimp only
  intro i j
  have hi := hupper v i
  have hj := hupper (-v) j
  have hj' : Real.exp (-K * (t - t₀)) * inner ℝ (y j t₀) v +
      (1 - Real.exp (-K * (t - t₀))) * leaderProjWindowMin y ((n : ℝ) * τ) τ v ≤
      inner ℝ (y j t) v := by
    rw [leaderProjWindowMin_eq_neg_leaderProjWindowMax_neg]
    simp only [inner_neg_right] at hj
    linarith
  have hmul := mul_le_mul_of_nonneg_left hspread hcoeff_nn
  simp only [inner_sub_left]
  linarith

end DirectionalContraction

end Papers.arxiv_2508_08157

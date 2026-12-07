/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13742.BPointRealizationBase

import PaperLib.Analysis.OperatorDilation.SchurAglerRealization

/-!
# Weak-to-Norm Model Convergence at a `B`-Point

Formalizes Lemma 4.5 and Proposition 4.6 from Section 4 of
Agler--Evans--Lykova--Young, *Boundary behavior of functions in the Schur-Agler class of the
polydisc* (`arXiv:2508.13742v2`), under standard Lean axioms:

* `\label{ujnotxj}` (Lemma 4.5): `exists_subseq_norm_sq_sub_re_inner_ge_pos`,
  `exists_subseq_norm_sq_sub_re_inner_nonneg`.
* `\label{prop5.8cara}` (Proposition 4.6): `tendsto_norm_of_weak_on_ntSeq`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2508_13742

universe u v

/-! ### Private Algebraic and Convergence Helpers -/

section Helpers
variable {d : ℕ}

private lemma tendsto_finset_sum_bpr {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma star_mul_self_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) : star ω * ω = 1 := by
  have h : star ω * ω = ((‖ω‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.star_def, RCLike.conj_mul]
  rw [h, hω, one_pow, Complex.ofReal_one]

private lemma norm_one_sub_star_mul_eq {ω z : ℂ} (hω : ‖ω‖ = 1) :
    ‖1 - star ω * z‖ = ‖z - ω‖ := by
  have h : 1 - star ω * z = star ω * (ω - z) := by
    rw [mul_sub, star_mul_self_eq_one hω]
  rw [h, norm_mul, norm_star, hω, one_mul, norm_sub_rev]

private lemma inner_proj_proj_right {M : Type v} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] (od : OrthogonalDecomp d M) (j : Fin d) (x y : M) :
    ⟪od.P j x, od.P j y⟫_ℂ = ⟪od.P j x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, od.adjoint_eq, ← ContinuousLinearMap.comp_apply,
    od.idem]

private lemma norm_one_sub_star_omega_phi_le' {φ : (Fin d → ℂ) → ℂ} {M : Type v}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (m : PolydiscAglerDecomp φ M) {τ : Fin d → ℂ} {x : M} {ω : ℂ}
    (hmod : ∀ w ∈ polydisc d, 1 - star ω * φ w =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
        (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ)
    {w : Fin d → ℂ} (hw : w ∈ polydisc d) :
    ‖1 - star ω * φ w‖ ≤ ‖w - τ‖ * ‖x‖ * ‖m.v w‖ := by
  let S := Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)
  have h1 : ‖1 - star ω * φ w‖ ≤
      ‖w - τ‖ * ∑ j ∈ S, ‖m.decomp.P j x‖ * ‖m.decomp.P j (m.v w)‖ := by
    rw [hmod w hw, Finset.mul_sum]
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hτj : ‖τ j‖ = 1 := (Finset.mem_filter.mp hj).2
    rw [norm_mul, norm_one_sub_star_mul_eq hτj]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (m.decomp.P j x) (m.decomp.P j (m.v w))
    have hcoord : ‖w j - τ j‖ ≤ ‖w - τ‖ := norm_le_pi_norm (w - τ) j
    calc ‖w j - τ j‖ * ‖⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ‖
        ≤ ‖w j - τ j‖ * (‖m.decomp.P j x‖ * ‖m.decomp.P j (m.v w)‖) :=
          mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
      _ ≤ ‖w - τ‖ * (‖m.decomp.P j x‖ * ‖m.decomp.P j (m.v w)‖) :=
          mul_le_mul_of_nonneg_right hcoord (by positivity)
  have hcs_sum : ∑ j ∈ S, ‖m.decomp.P j x‖ * ‖m.decomp.P j (m.v w)‖ ≤ ‖x‖ * ‖m.v w‖ := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
    calc (∑ j ∈ S, ‖m.decomp.P j x‖ * ‖m.decomp.P j (m.v w)‖) ^ 2
        ≤ (∑ j ∈ S, ‖m.decomp.P j x‖ ^ 2) * (∑ j ∈ S, ‖m.decomp.P j (m.v w)‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq S _ _
      _ ≤ (∑ j : Fin d, ‖m.decomp.P j x‖ ^ 2) * (∑ j : Fin d, ‖m.decomp.P j (m.v w)‖ ^ 2) :=
          mul_le_mul (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (‖x‖ * ‖m.v w‖) ^ 2 := by
          rw [← m.decomp.norm_sq_eq_sum x, ← m.decomp.norm_sq_eq_sum (m.v w), mul_pow]
  calc ‖1 - star ω * φ w‖ ≤ ‖w - τ‖ * ∑ j ∈ S, ‖m.decomp.P j x‖ * ‖m.decomp.P j (m.v w)‖ := h1
    _ ≤ ‖w - τ‖ * (‖x‖ * ‖m.v w‖) := mul_le_mul_of_nonneg_left hcs_sum (norm_nonneg _)
    _ = ‖w - τ‖ * ‖x‖ * ‖m.v w‖ := by ring

private lemma tendsto_norm_zero_of_sq {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    (h : Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 0)) : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n ↦ √(‖u n‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_proj_zero_of_norm_lt_one {M : Type u} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] {φ : (Fin d → ℂ) → ℂ} (m : PolydiscAglerDecomp φ M)
    {z : ℕ → Fin d → ℂ} {τ : Fin d → ℂ} (hz_pol : ∀ n, z n ∈ polydisc d)
    (hz_lim : Tendsto z atTop (𝓝 τ)) (hφ_lim : Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1))
    {j : Fin d} (hlt : ‖τ j‖ < 1) :
    Tendsto (fun n ↦ m.decomp.P j (m.v (z n))) atTop (𝓝 0) := by
  have hden_pos : 0 < 1 - ‖τ j‖ ^ 2 := by nlinarith [norm_nonneg (τ j)]
  have hden_lim : Tendsto (fun n ↦ 1 - ‖z n j‖ ^ 2) atTop (𝓝 (1 - ‖τ j‖ ^ 2)) :=
    tendsto_const_nhds.sub ((((continuous_apply j).tendsto τ).comp hz_lim).norm.pow 2)
  have hnum_lim : Tendsto (fun n ↦ 1 - ‖φ (z n)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hφ_lim.pow 2)
  have hsq0 : Tendsto (fun n ↦ ‖m.decomp.P j (m.v (z n))‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n ↦ (1 - ‖φ (z n)‖ ^ 2) / (1 - ‖z n j‖ ^ 2)) atTop (𝓝 0) by
        simpa [Pi.div_def] using hnum_lim.div hden_lim hden_pos.ne')
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have hpos : 0 < 1 - ‖z n j‖ ^ 2 := by
      have := mem_polydisc.mp (hz_pol n) j; nlinarith [norm_nonneg (z n j)]
    rw [le_div_iff₀ hpos, mul_comm]; exact m.norm_proj_sq_le (hz_pol n) j
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_zero_of_sq hsq0)

private lemma bdd_juliaQuotient_of_isBPoint_ntApproach {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurAgler.{u} φ) {τ : Fin d → ℂ} (hB : IsBPoint φ τ)
    {S : Set (Fin d → ℂ)} (hS : IsNTApproach S τ) :
    ∃ M : ℝ, ∀ w ∈ S, juliaQuotient φ w ≤ M := by
  have h13 : IsBPoint φ τ ↔ ∀ S : Set (Fin d → ℂ), IsNTApproach S τ →
      ∃ M : ℝ, ∀ w ∈ S, juliaQuotient φ w ≤ M :=
    (isBPoint_tfae hφ (isBPoint_iff.mp hB).2.1).out 1 3
  exact h13.mp hB S hS

end Helpers

/-! ### Lemma 4.5 and Proposition 4.6 -/

section WeakToStrong
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {M : Type v}
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

/-- **Lemma 4.5 (`\label{ujnotxj}`, quantitative form).** If `m.v (z n) → x` weakly in `M` and the
`j`-th component `P_j (m.v (z n))` fails to converge in norm to `P_j x`, then there exist `c > 0`
and a strictly increasing `σ : ℕ → ℕ` such that
`c ≤ ‖P_j (m.v (z (σ k)))‖^2 - Re ⟪P_j x, P_j (m.v (z (σ k)))⟫` for all `k`. -/
theorem exists_subseq_norm_sq_sub_re_inner_ge_pos (m : PolydiscAglerDecomp φ M)
    {z : ℕ → Fin d → ℂ} {x : M}
    (hweak : ∀ y : M, Tendsto (fun n ↦ ⟪y, m.v (z n)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ))
    {j : Fin d} (hnot : ¬ Tendsto (fun n ↦ m.decomp.P j (m.v (z n))) atTop (𝓝 (m.decomp.P j x))) :
    ∃ (c : ℝ) (σ : ℕ → ℕ), 0 < c ∧ StrictMono σ ∧
      ∀ k, c ≤ ‖m.decomp.P j (m.v (z (σ k)))‖ ^ 2 -
        (⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ k)))⟫_ℂ).re := by
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, ε ≤ dist (m.decomp.P j (m.v (z n))) (m.decomp.P j x) :=
    Filter.frequently_atTop.mpr hfreq
  obtain ⟨σ₁, hσ₁_mono, hσ₁_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hin : Tendsto (fun k ↦ (⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ₁ k)))⟫_ℂ).re) atTop
      (𝓝 (‖m.decomp.P j x‖ ^ 2)) := by
    have h1 := (Complex.continuous_re.tendsto _).comp
      ((hweak (m.decomp.P j x)).comp hσ₁_mono.tendsto_atTop)
    have hlim : (⟪m.decomp.P j x, x⟫_ℂ).re = ‖m.decomp.P j x‖ ^ 2 := by
      rw [← inner_proj_proj_right]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [hlim] at h1
    exact h1.congr fun k ↦ congrArg Complex.re
      (inner_proj_proj_right m.decomp j x (m.v (z (σ₁ k)))).symm
  have hc_pos : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hin (ε ^ 2 / 2) hc_pos
  refine ⟨ε ^ 2 / 2, fun k ↦ σ₁ (k + N₀), hc_pos,
    hσ₁_mono.comp fun _ _ h ↦ Nat.add_lt_add_right h N₀, fun k ↦ ?_⟩
  have hdist := hσ₁_ge (k + N₀)
  rw [dist_eq_norm] at hdist
  have hsq : ε ^ 2 ≤ ‖m.decomp.P j (m.v (z (σ₁ (k + N₀)))) - m.decomp.P j x‖ ^ 2 :=
    (sq_le_sq₀ hε.le (norm_nonneg _)).mpr hdist
  have hexp : ‖m.decomp.P j (m.v (z (σ₁ (k + N₀)))) - m.decomp.P j x‖ ^ 2 =
      ‖m.decomp.P j (m.v (z (σ₁ (k + N₀))))‖ ^ 2 -
        2 * (⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ₁ (k + N₀))))⟫_ℂ).re +
        ‖m.decomp.P j x‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    have hre : RCLike.re ⟪m.decomp.P j (m.v (z (σ₁ (k + N₀)))), m.decomp.P j x⟫_ℂ =
        (⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ₁ (k + N₀))))⟫_ℂ).re := by
      change (⟪m.decomp.P j (m.v (z (σ₁ (k + N₀)))), m.decomp.P j x⟫_ℂ).re = _
      rw [← Complex.conj_re, inner_conj_symm]
    rw [hre]
  have hclose := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  rw [Real.dist_eq, abs_lt] at hclose
  linarith

/-- **Lemma 4.5.** Under the hypotheses of
`exists_subseq_norm_sq_sub_re_inner_ge_pos`, there exists a strictly increasing subsequence `σ`
along which `0 ≤ ‖P_j (m.v (z (σ k)))‖^2 - Re ⟪P_j x, P_j (m.v (z (σ k)))⟫`. -/
theorem exists_subseq_norm_sq_sub_re_inner_nonneg (m : PolydiscAglerDecomp φ M)
    {z : ℕ → Fin d → ℂ} {x : M}
    (hweak : ∀ y : M, Tendsto (fun n ↦ ⟪y, m.v (z n)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ))
    {j : Fin d} (hnot : ¬ Tendsto (fun n ↦ m.decomp.P j (m.v (z n))) atTop (𝓝 (m.decomp.P j x))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ k, 0 ≤ ‖m.decomp.P j (m.v (z (σ k)))‖ ^ 2 -
        (⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ k)))⟫_ℂ).re := by
  obtain ⟨c, σ, hc, hσ, hge⟩ := exists_subseq_norm_sq_sub_re_inner_ge_pos m hweak hnot
  exact ⟨σ, hσ, fun k ↦ hc.le.trans (hge k)⟩

private lemma exists_subseq_split_finset (m : PolydiscAglerDecomp φ M)
    {z : ℕ → Fin d → ℂ} {x : M}
    (hweak : ∀ y : M, Tendsto (fun n ↦ ⟪y, m.v (z n)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ))
    (T : Finset (Fin d)) :
    ∃ (σ : ℕ → ℕ) (G : Finset (Fin d)), StrictMono σ ∧ G ⊆ T ∧
      (∀ j ∈ G, Tendsto (fun k ↦ m.decomp.P j (m.v (z (σ k)))) atTop (𝓝 (m.decomp.P j x))) ∧
      (∀ j ∈ T \ G, ∀ k, 0 ≤ ‖m.decomp.P j (m.v (z (σ k)))‖ ^ 2 -
        (⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ k)))⟫_ℂ).re) := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨id, ∅, strictMono_id, Finset.Subset.rfl, by simp, by simp⟩
  | @insert j T hj ih =>
    obtain ⟨σ₁, G₁, hσ₁, hG₁sub, hG₁conv, hG₁nonneg⟩ := ih
    by_cases hconv : Tendsto (fun k ↦ m.decomp.P j (m.v (z (σ₁ k)))) atTop (𝓝 (m.decomp.P j x))
    · refine ⟨σ₁, insert j G₁, hσ₁, Finset.insert_subset_insert j hG₁sub, fun i hi ↦ ?_,
        fun i hi k ↦ ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hconv
        · exact hG₁conv i hi'
      · have hiT : i ∈ T \ G₁ := by
          rw [Finset.mem_sdiff] at hi ⊢
          rcases Finset.mem_insert.mp hi.1 with rfl | hi'
          · exact (hi.2 (Finset.mem_insert_self i G₁)).elim
          · exact ⟨hi', fun h ↦ hi.2 (Finset.mem_insert_of_mem h)⟩
        exact hG₁nonneg i hiT k
    · have hweak₁ : ∀ y : M, Tendsto (fun k ↦ ⟪y, m.v ((z ∘ σ₁) k)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ) :=
        fun y ↦ (hweak y).comp hσ₁.tendsto_atTop
      obtain ⟨σ₂, hσ₂, hnonneg₂⟩ :=
        exists_subseq_norm_sq_sub_re_inner_nonneg m (z := z ∘ σ₁) hweak₁ hconv
      refine ⟨σ₁ ∘ σ₂, G₁, hσ₁.comp hσ₂, hG₁sub.trans (Finset.subset_insert j T),
        fun i hi ↦ (hG₁conv i hi).comp hσ₂.tendsto_atTop, fun i hi k ↦ ?_⟩
      rw [Finset.mem_sdiff] at hi
      rcases Finset.mem_insert.mp hi.1 with rfl | hi'
      · exact hnonneg₂ k
      · exact hG₁nonneg i (Finset.mem_sdiff.mpr ⟨hi', hi.2⟩) (σ₂ k)

private lemma prop46_weighted_sum_identity (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} {x : M} {ω : ℂ} (hω1 : ‖ω‖ = 1)
    (hmod : ∀ w ∈ polydisc d, 1 - star ω * φ w =
      ∑ j : Fin d, (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ)
    {w : Fin d → ℂ} (hw : w ∈ polydisc d) :
    ∑ j : Fin d, (1 - ‖w j‖ ^ 2) *
        (‖m.decomp.P j (m.v w)‖ ^ 2 - (⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ).re) =
      -‖1 - star ω * φ w‖ ^ 2 +
      ∑ j : Fin d, (1 - 2 * star (τ j) * w j + ((‖w j‖ ^ 2 : ℝ) : ℂ)).re * ‖m.decomp.P j x‖ ^ 2 +
      ∑ j : Fin d, ((1 - 2 * star (τ j) * w j + ((‖w j‖ ^ 2 : ℝ) : ℂ)) *
        ⟪m.decomp.P j x, m.decomp.P j (m.v w) - m.decomp.P j x⟫_ℂ).re := by
  have h1 : 1 - ‖φ w‖ ^ 2 - 2 * (1 - star ω * φ w).re = -‖1 - star ω * φ w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq (1 - star ω * φ w), Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_mul, RCLike.star_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hω1, one_pow, one_mul, one_mul, Complex.sub_re, Complex.one_re,
      Complex.conj_re]
    ring
  have h2 : ∑ j : Fin d, (1 - ‖w j‖ ^ 2) * ‖m.decomp.P j (m.v w)‖ ^ 2 -
      2 * (1 - star ω * φ w).re = -‖1 - star ω * φ w‖ ^ 2 := by
    rw [← model_diag_identity m hw]; exact h1
  have h3 : (1 - star ω * φ w).re =
      ∑ j : Fin d, ((1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ).re := by
    rw [hmod w hw, Complex.re_sum]
  have hterm : ∀ j : Fin d,
      2 * ((1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ).re -
        (1 - ‖w j‖ ^ 2) * (⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ).re =
      (1 - 2 * star (τ j) * w j + ((‖w j‖ ^ 2 : ℝ) : ℂ)).re * ‖m.decomp.P j x‖ ^ 2 +
      ((1 - 2 * star (τ j) * w j + ((‖w j‖ ^ 2 : ℝ) : ℂ)) *
        ⟪m.decomp.P j x, m.decomp.P j (m.v w) - m.decomp.P j x⟫_ℂ).re := fun j ↦ by
    set c : ℂ := 1 - 2 * star (τ j) * w j + ((‖w j‖ ^ 2 : ℝ) : ℂ)
    set u : ℂ := ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ
    have hlhs : 2 * ((1 - star (τ j) * w j) * u).re - (1 - ‖w j‖ ^ 2) * u.re = (c * u).re := by
      have hc_eq : c = ((2 : ℝ) : ℂ) * (1 - star (τ j) * w j) - ((1 - ‖w j‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [c]; push_cast; ring
      conv_rhs =>
        rw [hc_eq, sub_mul, Complex.sub_re, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hsplit : u = ((‖m.decomp.P j x‖ ^ 2 : ℝ) : ℂ) +
        ⟪m.decomp.P j x, m.decomp.P j (m.v w) - m.decomp.P j x⟫_ℂ := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K]
      simp [u]
    rw [hlhs, hsplit, mul_add, Complex.add_re, mul_comm c ((‖m.decomp.P j x‖ ^ 2 : ℝ) : ℂ),
      Complex.re_ofReal_mul, mul_comm]
  calc ∑ j : Fin d, (1 - ‖w j‖ ^ 2) *
          (‖m.decomp.P j (m.v w)‖ ^ 2 - (⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ).re)
      = (∑ j : Fin d, (1 - ‖w j‖ ^ 2) * ‖m.decomp.P j (m.v w)‖ ^ 2 - 2 * (1 - star ω * φ w).re) +
          ∑ j : Fin d, (2 * ((1 - star (τ j) * w j) *
            ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ).re -
            (1 - ‖w j‖ ^ 2) * (⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ).re) := by
        simp_rw [mul_sub]
        rw [h3, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    _ = -‖1 - star ω * φ w‖ ^ 2 +
          ∑ j : Fin d, ((1 - 2 * star (τ j) * w j + ((‖w j‖ ^ 2 : ℝ) : ℂ)).re *
            ‖m.decomp.P j x‖ ^ 2 +
          ((1 - 2 * star (τ j) * w j + ((‖w j‖ ^ 2 : ℝ) : ℂ)) *
            ⟪m.decomp.P j x, m.decomp.P j (m.v w) - m.decomp.P j x⟫_ℂ).re) := by
        rw [h2]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = -‖1 - star ω * φ w‖ ^ 2 +
          ∑ j : Fin d, (1 - 2 * star (τ j) * w j + ((‖w j‖ ^ 2 : ℝ) : ℂ)).re *
            ‖m.decomp.P j x‖ ^ 2 +
          ∑ j : Fin d, ((1 - 2 * star (τ j) * w j + ((‖w j‖ ^ 2 : ℝ) : ℂ)) *
            ⟪m.decomp.P j x, m.decomp.P j (m.v w) - m.decomp.P j x⟫_ℂ).re := by
        rw [Finset.sum_add_distrib, add_assoc]

private lemma re_one_sub_two_star_mul_add_norm_sq {a b : ℂ} (ha : ‖a‖ = 1) :
    (1 - 2 * star a * b + ((‖b‖ ^ 2 : ℝ) : ℂ)).re = ‖b - a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq (b - a), Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, ha, one_pow]
  have h1 : (2 * star a * b).re = 2 * (b * starRingEnd ℂ a).re := by
    rw [mul_assoc, mul_comm (star a) b, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul]; rfl
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, h1]
  ring

private lemma norm_one_sub_two_star_mul_add_norm_sq_le {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) :
    ‖1 - 2 * star a * b + ((‖b‖ ^ 2 : ℝ) : ℂ)‖ ≤ 2 * ‖b - a‖ := by
  have h1 : 1 - 2 * star a * b + ((‖b‖ ^ 2 : ℝ) : ℂ) =
      star a * (a - b) + (star b - star a) * b := by
    have ha1 : star a * a = 1 := star_mul_self_eq_one ha
    have hb1 : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.star_def, RCLike.conj_mul]
    rw [← ha1, ← hb1]; ring
  rw [h1]
  calc ‖star a * (a - b) + (star b - star a) * b‖
      ≤ ‖star a * (a - b)‖ + ‖(star b - star a) * b‖ := norm_add_le _ _
    _ = ‖b - a‖ + ‖b - a‖ * ‖b‖ := by
        rw [norm_mul, norm_star, ha, one_mul, norm_sub_rev a b, norm_mul, ← star_sub, norm_star]
    _ ≤ 2 * ‖b - a‖ := by nlinarith [norm_nonneg (b - a)]

/-- **Proposition 4.6.** For any separable Agler model `m` of `φ`, any
`B`-point `τ ∈ ∂𝔻^d` of `φ`, and any NT sequence `z` at `τ`, weak convergence `m.v (z n) → x`
implies norm convergence `m.v (z n) → x`. -/
theorem tendsto_norm_of_weak_on_ntSeq [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hB : IsBPoint φ τ) {z : ℕ → Fin d → ℂ} (hz : IsNTSeq z τ) {x : M}
    (hweak : ∀ y : M, Tendsto (fun n ↦ ⟪y, m.v (z n)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ)) :
    Tendsto (fun n ↦ m.v (z n)) atTop (𝓝 x) := by
  have hτ : τ ∈ polydiscBoundary d := (isBPoint_iff.mp hB).2.1
  have hτ1 : ‖τ‖ = 1 := norm_eq_one_of_mem_polydiscBoundary hτ
  obtain ⟨hz_pol, hz_lim, c, hc, hz_nt⟩ := isNTSeq_iff.mp hz
  have hφ : IsSchurAgler.{0} φ := m.isSchurAgler
  obtain ⟨C, hC⟩ := bdd_juliaQuotient_of_isBPoint_ntApproach hφ hB hz.isNTApproach_range
  have hC' : ∀ n, juliaQuotient φ (z n) ≤ C := fun n ↦ hC _ ⟨n, rfl⟩
  have hx_mem : x ∈ modelClusterSet m τ :=
    mem_modelClusterSet.mpr ⟨z, C, hz_pol, hz_lim, hC', hweak⟩
  obtain ⟨ω, ⟨hω1, hmod_all⟩, _⟩ := exists_unique_unimodular_modelClusterSet_eq m hB
  let S₁ : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)
  have hproj0 : ∀ j : Fin d, ‖τ j‖ < 1 → m.decomp.P j x = 0 := fun j hj ↦
    proj_eq_zero_of_mem_modelClusterSet m hτ hx_mem hj
  have hmod_full : ∀ w ∈ polydisc d, 1 - star ω * φ w =
      ∑ j : Fin d, (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ :=
    fun w hw ↦ (hmod_all x hx_mem w hw).trans <|
      Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ by
        have hlt : ‖τ j‖ < 1 :=
          ((mem_polydiscBoundary.mp hτ).1 j).lt_of_ne (by simpa [Finset.mem_filter] using hnot)
        rw [hproj0 j hlt, inner_zero_left, mul_zero]
  have hφ_lim : Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) :=
    tendsto_norm_phi_one_of_juliaQuotient_bdd_seq hφ hB hz_pol hz_lim ⟨C, hC'⟩
  obtain ⟨B, hB_bd⟩ := isBounded_iff_forall_norm_le.mp
    (bdd_model_of_bdd_juliaQuotient_seq m hz_pol ⟨C, hC'⟩)
  let B' : ℝ := max B 0
  have hB' : ∀ n, ‖m.v (z n)‖ ≤ B' := fun n ↦ (hB_bd _ ⟨n, rfl⟩).trans (le_max_left _ _)
  have hdist_pos : ∀ n, 0 < ‖z n - τ‖ := fun n ↦ by
    have h1 : 1 - ‖z n‖ ≤ ‖z n - τ‖ := by
      have h := norm_sub_norm_le τ (z n); rwa [hτ1, norm_sub_rev] at h
    exact (sub_pos.mpr (norm_lt_one_of_mem_polydisc (hz_pol n))).trans_le h1
  have hdist_zero : Tendsto (fun n ↦ ‖z n - τ‖) atTop (𝓝 0) := by
    simpa using (hz_lim.sub (tendsto_const_nhds (x := τ))).norm
  have hweighted_zero : Tendsto (fun n ↦ (c / ‖z n - τ‖) *
      ∑ j : Fin d, (1 - ‖z n j‖ ^ 2) *
        (‖m.decomp.P j (m.v (z n))‖ ^ 2 - (⟪m.decomp.P j x, m.decomp.P j (m.v (z n))⟫_ℂ).re))
      atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun n ↦ -‖1 - star ω * φ (z n)‖ ^ 2 / ‖z n - τ‖) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (show Tendsto (fun n ↦ ‖z n - τ‖ * (‖x‖ * B') ^ 2) atTop (𝓝 0) by
            simpa using hdist_zero.mul_const ((‖x‖ * B') ^ 2))
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (hdist_pos n), div_le_iff₀ (hdist_pos n)]
      have h1 : ‖1 - star ω * φ (z n)‖ ≤ ‖z n - τ‖ * (‖x‖ * B') := by
        calc ‖1 - star ω * φ (z n)‖ ≤ ‖z n - τ‖ * ‖x‖ * ‖m.v (z n)‖ :=
              norm_one_sub_star_omega_phi_le' m (hmod_all x hx_mem) (hz_pol n)
          _ ≤ ‖z n - τ‖ * ‖x‖ * B' :=
              mul_le_mul_of_nonneg_left (hB' n) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖z n - τ‖ * (‖x‖ * B') := by ring
      have hsq : ‖1 - star ω * φ (z n)‖ ^ 2 ≤ (‖z n - τ‖ * (‖x‖ * B')) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (le_max_right B 0)))).mpr h1
      rw [mul_pow] at hsq; linarith
    have hterm2 : Tendsto (fun n ↦ (∑ j : Fin d,
        (1 - 2 * star (τ j) * z n j + ((‖z n j‖ ^ 2 : ℝ) : ℂ)).re * ‖m.decomp.P j x‖ ^ 2) /
        ‖z n - τ‖) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n ↦ ∑ j : Fin d,
          (1 - 2 * star (τ j) * z n j + ((‖z n j‖ ^ 2 : ℝ) : ℂ)).re * ‖m.decomp.P j x‖ ^ 2 /
          ‖z n - τ‖) atTop (𝓝 (∑ _j : Fin d, (0 : ℝ))) := by
        refine tendsto_finset_sum_bpr Finset.univ fun j _ ↦ ?_
        by_cases hj1 : ‖τ j‖ = 1
        · refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (show Tendsto (fun n ↦ ‖z n - τ‖ * ‖m.decomp.P j x‖ ^ 2) atTop (𝓝 0) by
                simpa using hdist_zero.mul_const (‖m.decomp.P j x‖ ^ 2))
              (fun _ ↦ norm_nonneg _) fun n ↦ ?_
          rw [re_one_sub_two_star_mul_add_norm_sq hj1, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (hdist_pos n).le), div_le_iff₀ (hdist_pos n)]
          have hcoord : ‖z n j - τ j‖ ^ 2 ≤ ‖z n - τ‖ ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm (z n - τ) j)
          nlinarith [sq_nonneg ‖m.decomp.P j x‖]
        · have hlt : ‖τ j‖ < 1 := ((mem_polydiscBoundary.mp hτ).1 j).lt_of_ne hj1
          simp [hproj0 j hlt]
      rw [Finset.sum_const_zero] at hsum
      exact hsum.congr fun n ↦ (Finset.sum_div _ _ _).symm
    have hterm3 : Tendsto (fun n ↦ (∑ j : Fin d,
        ((1 - 2 * star (τ j) * z n j + ((‖z n j‖ ^ 2 : ℝ) : ℂ)) *
          ⟪m.decomp.P j x, m.decomp.P j (m.v (z n)) - m.decomp.P j x⟫_ℂ).re) /
        ‖z n - τ‖) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n ↦ ∑ j : Fin d,
          ((1 - 2 * star (τ j) * z n j + ((‖z n j‖ ^ 2 : ℝ) : ℂ)) *
            ⟪m.decomp.P j x, m.decomp.P j (m.v (z n)) - m.decomp.P j x⟫_ℂ).re /
          ‖z n - τ‖) atTop (𝓝 (∑ _j : Fin d, (0 : ℝ))) := by
        refine tendsto_finset_sum_bpr Finset.univ fun j _ ↦ ?_
        by_cases hj1 : ‖τ j‖ = 1
        · have hin0 : Tendsto (fun n ↦ ‖⟪m.decomp.P j x,
              m.decomp.P j (m.v (z n)) - m.decomp.P j x⟫_ℂ‖) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n ↦ ⟪m.decomp.P j x, m.v (z n)⟫_ℂ - ⟪m.decomp.P j x, x⟫_ℂ)
                atTop (𝓝 0) := by
              simpa using (hweak (m.decomp.P j x)).sub
                (tendsto_const_nhds (x := ⟪m.decomp.P j x, x⟫_ℂ))
            exact (tendsto_zero_iff_norm_tendsto_zero.mp h1).congr fun n ↦ by
              congr 1; rw [inner_sub_right, inner_proj_proj_right, inner_proj_proj_right]
          refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (show Tendsto (fun n ↦ 2 * ‖⟪m.decomp.P j x,
                  m.decomp.P j (m.v (z n)) - m.decomp.P j x⟫_ℂ‖) atTop (𝓝 0) by
                simpa using hin0.const_mul 2)
              (fun _ ↦ norm_nonneg _) fun n ↦ ?_
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (hdist_pos n), div_le_iff₀ (hdist_pos n)]
          calc |((1 - 2 * star (τ j) * z n j + ((‖z n j‖ ^ 2 : ℝ) : ℂ)) *
                  ⟪m.decomp.P j x, m.decomp.P j (m.v (z n)) - m.decomp.P j x⟫_ℂ).re|
              ≤ ‖1 - 2 * star (τ j) * z n j + ((‖z n j‖ ^ 2 : ℝ) : ℂ)‖ *
                  ‖⟪m.decomp.P j x, m.decomp.P j (m.v (z n)) - m.decomp.P j x⟫_ℂ‖ :=
                (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
            _ ≤ (2 * ‖z n - τ‖) *
                  ‖⟪m.decomp.P j x, m.decomp.P j (m.v (z n)) - m.decomp.P j x⟫_ℂ‖ :=
                mul_le_mul_of_nonneg_right
                  ((norm_one_sub_two_star_mul_add_norm_sq_le hj1
                    (mem_polydisc.mp (hz_pol n) j)).trans
                    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (z n - τ) j) zero_le_two))
                  (norm_nonneg _)
            _ = 2 * ‖⟪m.decomp.P j x, m.decomp.P j (m.v (z n)) - m.decomp.P j x⟫_ℂ‖ *
                  ‖z n - τ‖ := by ring
        · have hlt : ‖τ j‖ < 1 := ((mem_polydiscBoundary.mp hτ).1 j).lt_of_ne hj1
          simp [hproj0 j hlt]
      rw [Finset.sum_const_zero] at hsum
      exact hsum.congr fun n ↦ (Finset.sum_div _ _ _).symm
    have hcomb := ((hterm1.add hterm2).add hterm3).const_mul c
    rw [add_zero, add_zero, mul_zero] at hcomb
    refine hcomb.congr fun n ↦ ?_
    rw [prop46_weighted_sum_identity m hω1 hmod_full (hz_pol n)]; ring
  have hcoord_conv : ∀ j : Fin d,
      Tendsto (fun n ↦ m.decomp.P j (m.v (z n))) atTop (𝓝 (m.decomp.P j x)) := by
    intro j₀; by_contra hnot
    have hj₀_mem : j₀ ∈ S₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ?_⟩
      by_contra hne
      have hlt : ‖τ j₀‖ < 1 := ((mem_polydiscBoundary.mp hτ).1 j₀).lt_of_ne hne
      exact hnot (by
        rw [hproj0 j₀ hlt]
        exact tendsto_proj_zero_of_norm_lt_one m hz_pol hz_lim hφ_lim hlt)
    obtain ⟨c₀, σ₀, hc₀, hσ₀, hge₀⟩ := exists_subseq_norm_sq_sub_re_inner_ge_pos m hweak hnot
    have hweak₀ : ∀ y : M, Tendsto (fun k ↦ ⟪y, m.v ((z ∘ σ₀) k)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ) :=
      fun y ↦ (hweak y).comp hσ₀.tendsto_atTop
    obtain ⟨σ₁, G, hσ₁, hGsub, hGconv, hGnonneg⟩ :=
      exists_subseq_split_finset m (z := z ∘ σ₀) hweak₀ (S₁.erase j₀)
    let σ : ℕ → ℕ := σ₀ ∘ σ₁
    have hσ_mono : StrictMono σ := hσ₀.comp hσ₁
    let f : Fin d → ℕ → ℝ := fun j k ↦
      ‖m.decomp.P j (m.v (z (σ k)))‖ ^ 2 - (⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ k)))⟫_ℂ).re
    let w : Fin d → ℕ → ℝ := fun j k ↦ (c / ‖z (σ k) - τ‖) * (1 - ‖z (σ k) j‖ ^ 2)
    have hw_ge_one : ∀ j k, 1 ≤ w j k := fun j k ↦ by
      dsimp [w]
      rw [mul_comm, mul_div_assoc', one_le_div (hdist_pos (σ k))]
      have h1 : 1 - ‖z (σ k)‖ ≤ 1 - ‖z (σ k) j‖ ^ 2 := by
        have hj : ‖z (σ k) j‖ ≤ ‖z (σ k)‖ := norm_le_pi_norm (z (σ k)) j
        have hlt : ‖z (σ k)‖ < 1 := norm_lt_one_of_mem_polydisc (hz_pol (σ k))
        nlinarith [norm_nonneg (z (σ k) j), norm_nonneg (z (σ k))]
      calc ‖z (σ k) - τ‖ ≤ c * (1 - ‖z (σ k)‖) := hz_nt (σ k)
        _ ≤ c * (1 - ‖z (σ k) j‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hc.le
        _ = (1 - ‖z (σ k) j‖ ^ 2) * c := mul_comm _ _
    have hG_zero : Tendsto (fun k ↦ ∑ j ∈ G, w j k * f j k) atTop (𝓝 0) := by
      have hsum : Tendsto (fun k ↦ ∑ j ∈ G, w j k * f j k) atTop (𝓝 (∑ _j ∈ G, (0 : ℝ))) := by
        refine tendsto_finset_sum_bpr G fun j hj ↦ ?_
        have hτj : ‖τ j‖ = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hGsub hj))).2
        have hf0 : Tendsto (f j) atTop (𝓝 0) := by
          have hn := (hGconv j hj).norm.pow 2
          have hi := (Complex.continuous_re.tendsto _).comp
            ((tendsto_const_nhds (x := m.decomp.P j x)).inner (hGconv j hj))
          have hlim : (⟪m.decomp.P j x, m.decomp.P j x⟫_ℂ).re = ‖m.decomp.P j x‖ ^ 2 :=
            (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
          rw [hlim] at hi
          have hsub : Tendsto (fun k ↦ ‖m.decomp.P j (m.v (z (σ k)))‖ ^ 2 -
              (⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ k)))⟫_ℂ).re) atTop (𝓝 0) := by
            simpa [σ] using hn.sub hi
          exact hsub
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (show Tendsto (fun k ↦ (2 * c) * ‖f j k‖) atTop (𝓝 0) by
              simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hf0).const_mul (2 * c))
            (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hw_ge_one j k))]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp [w]
        rw [mul_comm, mul_div_assoc', div_le_iff₀ (hdist_pos (σ k))]
        have hzj : ‖z (σ k) j‖ < 1 := mem_polydisc.mp (hz_pol (σ k)) j
        have h1 : 1 - ‖z (σ k) j‖ ^ 2 ≤ 2 * ‖z (σ k) - τ‖ := by
          have htri := norm_sub_norm_le (τ j) (z (σ k) j)
          rw [hτj, norm_sub_rev] at htri
          have hcoord := htri.trans (norm_le_pi_norm (z (σ k) - τ) j)
          nlinarith [norm_nonneg (z (σ k) j)]
        nlinarith
      simpa using hsum
    have htotal_zero : Tendsto (fun k ↦ ∑ j : Fin d, w j k * f j k) atTop (𝓝 0) :=
      (hweighted_zero.comp hσ_mono.tendsto_atTop).congr fun k ↦ by
        simp only [Function.comp_apply, Finset.mul_sum, w, f, mul_assoc]
    have hle : ∀ k, c₀ + ∑ j ∈ G, w j k * f j k ≤ ∑ j : Fin d, w j k * f j k := fun k ↦ by
      have hj₀_notG : j₀ ∉ G := fun h ↦ (Finset.notMem_erase j₀ S₁) (hGsub h)
      have hsub_ins : insert j₀ G ⊆ Finset.univ := Finset.subset_univ _
      have hrest : 0 ≤ ∑ j ∈ Finset.univ \ insert j₀ G, w j k * f j k := by
        refine Finset.sum_nonneg fun j hj ↦ mul_nonneg (zero_le_one.trans (hw_ge_one j k)) ?_
        by_cases hjS₁ : j ∈ S₁
        · have hj_mem : j ∈ S₁.erase j₀ \ G := by
            rw [Finset.mem_sdiff] at hj ⊢
            refine ⟨Finset.mem_erase.mpr
              ⟨fun h ↦ hj.2 (by rw [h]; exact Finset.mem_insert_self _ _), hjS₁⟩,
              fun h ↦ hj.2 (Finset.mem_insert_of_mem h)⟩
          exact hGnonneg j hj_mem k
        · have hlt : ‖τ j‖ < 1 := ((mem_polydiscBoundary.mp hτ).1 j).lt_of_ne
            (by simpa [S₁, Finset.mem_filter] using hjS₁)
          simp [f, hproj0 j hlt]
      have hsplit : ∑ j : Fin d, w j k * f j k =
          (w j₀ k * f j₀ k + ∑ j ∈ G, w j k * f j k) +
          ∑ j ∈ Finset.univ \ insert j₀ G, w j k * f j k := by
        rw [← Finset.sum_sdiff hsub_ins, Finset.sum_insert hj₀_notG, add_comm]
      have hj₀_ge : c₀ ≤ w j₀ k * f j₀ k := by
        calc c₀ = 1 * c₀ := (one_mul c₀).symm
          _ ≤ w j₀ k * f j₀ k := mul_le_mul (hw_ge_one j₀ k) (hge₀ (σ₁ k)) hc₀.le
              (zero_le_one.trans (hw_ge_one j₀ k))
      linarith
    have hcontra : c₀ ≤ 0 := le_of_tendsto_of_tendsto
      (by simpa using tendsto_const_nhds.add hG_zero) htotal_zero (Eventually.of_forall hle)
    linarith
  have hnorm_sq : Tendsto (fun n ↦ ‖m.v (z n) - x‖ ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ j : Fin d, ‖m.decomp.P j (m.v (z n)) - m.decomp.P j x‖ ^ 2)
        atTop (𝓝 (∑ _j : Fin d, (0 : ℝ))) :=
      tendsto_finset_sum_bpr Finset.univ fun j _ ↦ by
        simpa using ((hcoord_conv j).sub (tendsto_const_nhds (x := m.decomp.P j x))).norm.pow 2
    rw [Finset.sum_const_zero] at hsum
    exact hsum.congr fun n ↦ by
      rw [m.decomp.norm_sq_eq_sum (m.v (z n) - x)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_norm_zero_of_sq hnorm_sq)

end WeakToStrong

end Papers.arxiv_2508_13742

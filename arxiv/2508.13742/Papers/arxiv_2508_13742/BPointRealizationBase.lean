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

public import Papers.arxiv_2508_13742.BoundaryBehavior

import PaperLib.Analysis.OperatorDilation.SchurAglerRealization

/-!
# `B`-Points and Agler Model Boundedness on the Polydisc

Formalizes Lemma 4.1, Proposition 4.2, Remark 4.3, and Corollary 4.4 from Section 4 of
Agler--Evans--Lykova--Young, *Boundary behavior of functions
in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`), under standard Lean axioms:

* `\label{limit-mod}` (Lemma 4.1): `tendsto_norm_phi_one_of_juliaQuotient_bdd_seq`,
  `tendsto_norm_phi_one_on_ntApproach`.
* `\label{prop5.2cara}` (Proposition 4.2): `bdd_model_of_bdd_juliaQuotient_seq`,
  `bdd_juliaQuotient_of_bdd_model_on_ntSeq_torus`,
  `bdd_juliaQuotient_of_bdd_model_on_ntSeq_boundary`, `prop_ntSeq_bpoint_tfae_nonTorus`,
  `prop_ntSeq_bpoint_tfae_torus`.
* Remark 4.3 (`singularitiesSAd.tex:652-664`): `remark_coord1_bounded_model_not_bpoint`.
* `\label{coro5.7cara}` (Corollary 4.4): `coro_model_bpoint_tfae_nonTorus`,
  `coro_model_bpoint_tfae_torus`.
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

private lemma inner_proj_proj_left' {M : Type v} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] (od : OrthogonalDecomp d M) (j : Fin d) (x y : M) :
    ⟪od.P j x, od.P j y⟫_ℂ = ⟪x, od.P j y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, od.adjoint_eq, ← ContinuousLinearMap.comp_apply,
    od.idem]

private lemma tendsto_norm_phi_one_of_schur_seq {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurOn (polydisc d) φ) {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d)
    {z : ℕ → Fin d → ℂ} (hz_pol : ∀ n, z n ∈ polydisc d) (hz_lim : Tendsto z atTop (𝓝 τ))
    (hM : ∃ M : ℝ, ∀ n, juliaQuotient φ (z n) ≤ M) :
    Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) := by
  obtain ⟨M, hM⟩ := hM
  have hzn : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
    simpa [norm_eq_one_of_mem_polydiscBoundary hτ] using hz_lim.norm
  have hdiff : Tendsto (fun n ↦ 1 - ‖φ (z n)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n ↦ max M 0 * (1 - ‖z n‖)) atTop (𝓝 0) by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hzn).const_mul (max M 0))
      (fun n ↦ sub_nonneg.mpr (hφ.norm_le_one (hz_pol n))) (fun n ↦ ?_)
    have h1z : 0 < 1 - ‖z n‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc (hz_pol n))
    have hle : juliaQuotient φ (z n) ≤ max M 0 := (hM n).trans (le_max_left _ _)
    rwa [juliaQuotient_apply, div_le_iff₀ h1z] at hle
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff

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

end Helpers

/-! ### Lemma 4.1: Boundary Modulus Limit at a `B`-Point -/

section Lemma41
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ}

/-- **Lemma 4.1(i).** Along any sequence `z n ∈ 𝔻^d` converging to a
`B`-point `τ ∈ ∂𝔻^d` with bounded Julia quotients, `‖φ (z n)‖ → 1`. -/
theorem tendsto_norm_phi_one_of_juliaQuotient_bdd_seq (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hB : IsBPoint φ τ) {z : ℕ → Fin d → ℂ}
    (hz_pol : ∀ n, z n ∈ polydisc d) (hz_lim : Tendsto z atTop (𝓝 τ))
    (hM : ∃ M : ℝ, ∀ n, juliaQuotient φ (z n) ≤ M) :
    Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) :=
  tendsto_norm_phi_one_of_schur_seq hφ.isSchurOn_polydisc (isBPoint_iff.mp hB).2.1 hz_pol hz_lim hM

private lemma bdd_juliaQuotient_of_isBPoint_ntApproach (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hB : IsBPoint φ τ) {S : Set (Fin d → ℂ)} (hS : IsNTApproach S τ) :
    ∃ M : ℝ, ∀ w ∈ S, juliaQuotient φ w ≤ M := by
  have h13 : IsBPoint φ τ ↔ ∀ S : Set (Fin d → ℂ), IsNTApproach S τ →
      ∃ M : ℝ, ∀ w ∈ S, juliaQuotient φ w ≤ M :=
    (isBPoint_tfae hφ (isBPoint_iff.mp hB).2.1).out 1 3
  exact h13.mp hB S hS

/-- **Lemma 4.1(ii).** On every subset `S ⊆ 𝔻^d` approaching a `B`-point
`τ ∈ ∂𝔻^d` non-tangentially, `‖φ z‖ → 1` along `𝓝[S] τ`. -/
theorem tendsto_norm_phi_one_on_ntApproach (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hB : IsBPoint φ τ) {S : Set (Fin d → ℂ)} (hS : IsNTApproach S τ) :
    Tendsto (fun z ↦ ‖φ z‖) (𝓝[S] τ) (𝓝 1) := by
  have hτ : τ ∈ polydiscBoundary d := (isBPoint_iff.mp hB).2.1
  have hSsub : S ⊆ polydisc d := (isNTApproach_iff.mp hS).1
  obtain ⟨M, hM⟩ := bdd_juliaQuotient_of_isBPoint_ntApproach hφ hB hS
  have hzn : Tendsto (fun z : Fin d → ℂ ↦ ‖z‖) (𝓝[S] τ) (𝓝 1) := by
    have ht : Tendsto (fun z : Fin d → ℂ ↦ ‖z‖) (𝓝[S] τ) (𝓝 ‖τ‖) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).norm
    rwa [norm_eq_one_of_mem_polydiscBoundary hτ] at ht
  have hdiff : Tendsto (fun z : Fin d → ℂ ↦ 1 - ‖φ z‖) (𝓝[S] τ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun z : Fin d → ℂ ↦ max M 0 * (1 - ‖z‖)) (𝓝[S] τ) (𝓝 0) by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hzn).const_mul (max M 0))
      (by filter_upwards [self_mem_nhdsWithin] with w hw
          exact sub_nonneg.mpr (hφ.isSchurOn_polydisc.norm_le_one (hSsub hw)))
      (by filter_upwards [self_mem_nhdsWithin] with w hw
          have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc (hSsub hw))
          have hle : juliaQuotient φ w ≤ max M 0 := (hM w hw).trans (le_max_left _ _)
          rwa [juliaQuotient_apply, div_le_iff₀ h1w] at hle)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff

end Lemma41

/-! ### Proposition 4.2: Model Boundedness on NT Sequences -/

section Proposition42
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ}

/-- If the Julia quotients of `φ` are bounded along a sequence `z n ∈ 𝔻^d`, then every Agler model
`m` of `φ` is bounded along `z`. -/
theorem bdd_model_of_bdd_juliaQuotient_seq {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] (m : PolydiscAglerDecomp φ M)
    {z : ℕ → Fin d → ℂ} (hz_pol : ∀ n, z n ∈ polydisc d)
    (hM : ∃ C : ℝ, ∀ n, juliaQuotient φ (z n) ≤ C) :
    Bornology.IsBounded (Set.range (m.v ∘ z)) := by
  obtain ⟨C, hC⟩ := hM
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (2 * max C 0), ?_⟩
  rintro _ ⟨n, rfl⟩
  refine Real.le_sqrt_of_sq_le ?_
  have hz1 : ‖z n‖ < 1 := norm_lt_one_of_mem_polydisc (hz_pol n)
  have h1z : 0 < 1 - ‖z n‖ := sub_pos.mpr hz1
  have hle1 : (1 - ‖z n‖) * ‖m.v (z n)‖ ^ 2 ≤ 1 - ‖φ (z n)‖ ^ 2 := by
    rw [model_diag_identity m (hz_pol n), m.decomp.norm_sq_eq_sum (m.v (z n)), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hj : ‖z n j‖ ≤ ‖z n‖ := norm_le_pi_norm (z n) j
    nlinarith [norm_nonneg (z n j), norm_nonneg (z n)]
  have hle2 : 1 - ‖φ (z n)‖ ^ 2 ≤ 2 * (1 - ‖φ (z n)‖) := by
    have hφ1 : ‖φ (z n)‖ ≤ 1 := m.isSchurOn.norm_le_one (hz_pol n)
    nlinarith [norm_nonneg (φ (z n))]
  have hle3 : 1 - ‖φ (z n)‖ ≤ max C 0 * (1 - ‖z n‖) := by
    have h := (hC n).trans (le_max_left C 0)
    rwa [juliaQuotient_apply, div_le_iff₀ h1z] at h
  have hcomb : (1 - ‖z n‖) * ‖m.v (z n)‖ ^ 2 ≤ (1 - ‖z n‖) * (2 * max C 0) := by nlinarith
  exact le_of_mul_le_mul_left hcomb h1z

/-- **Proposition 4.2(ii), `(2) ⇒ (1)` (model-specific form).** At a distinguished-torus point
`τ ∈ 𝕋^d`, boundedness of any Agler model `m` along an NT sequence `z` implies boundedness of the
Julia quotient along `z`. -/
theorem bdd_juliaQuotient_of_bdd_model_on_ntSeq_torus {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) {z : ℕ → Fin d → ℂ} (hz : IsNTSeq z τ)
    (hbd : Bornology.IsBounded (Set.range (m.v ∘ z))) :
    ∃ C : ℝ, ∀ n, juliaQuotient φ (z n) ≤ C := by
  obtain ⟨hz_pol, _, c, hc, hz_nt⟩ := isNTSeq_iff.mp hz
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbd
  let B' : ℝ := max B 0
  have hB' : ∀ n, ‖m.v (z n)‖ ≤ B' := fun n ↦ (hB _ ⟨n, rfl⟩).trans (le_max_left _ _)
  refine ⟨2 * c * B' ^ 2, fun n ↦ ?_⟩
  have h1z : 0 < 1 - ‖z n‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc (hz_pol n))
  rw [juliaQuotient_apply, div_le_iff₀ h1z]
  have h1φ : 1 - ‖φ (z n)‖ ≤ 1 - ‖φ (z n)‖ ^ 2 := by
    have hφ1 : ‖φ (z n)‖ ≤ 1 := m.isSchurOn.norm_le_one (hz_pol n)
    nlinarith [norm_nonneg (φ (z n))]
  have hsum : 1 - ‖φ (z n)‖ ^ 2 ≤ 2 * c * (1 - ‖z n‖) * ‖m.v (z n)‖ ^ 2 := by
    rw [model_diag_identity m (hz_pol n), m.decomp.norm_sq_eq_sum (m.v (z n)), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hzj : ‖z n j‖ < 1 := mem_polydisc.mp (hz_pol n) j
    have h1zj : 1 - ‖z n j‖ ^ 2 ≤ 2 * (1 - ‖z n j‖) := by nlinarith [norm_nonneg (z n j)]
    have hτj : ‖τ j‖ = 1 := mem_distinguishedTorus.mp hτ j
    have hdiff : 1 - ‖z n j‖ ≤ ‖z n - τ‖ := by
      have htri := norm_sub_norm_le (τ j) (z n j)
      rw [hτj, norm_sub_rev] at htri
      exact htri.trans (norm_le_pi_norm (z n - τ) j)
    have hnt := hz_nt n
    nlinarith
  have hvsq : ‖m.v (z n)‖ ^ 2 ≤ B' ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (le_max_right B 0)).mpr (hB' n)
  calc 1 - ‖φ (z n)‖ ≤ 2 * c * (1 - ‖z n‖) * ‖m.v (z n)‖ ^ 2 := h1φ.trans hsum
    _ ≤ 2 * c * (1 - ‖z n‖) * B' ^ 2 :=
        mul_le_mul_of_nonneg_left hvsq (mul_nonneg (by positivity) h1z.le)
    _ = 2 * c * B' ^ 2 * (1 - ‖z n‖) := by ring

/-- **Proposition 4.2(i), `(2) ⇒ (1)` (model-specific form).** At any boundary point `τ ∈ ∂𝔻^d`,
if a separable Agler model `m` is bounded along an NT sequence `z` and `‖φ (z n)‖ → 1`, then the
Julia quotient is bounded along `z`. -/
theorem bdd_juliaQuotient_of_bdd_model_on_ntSeq_boundary {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {z : ℕ → Fin d → ℂ} (hz : IsNTSeq z τ)
    (hφ_lim : Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1))
    (hbd : Bornology.IsBounded (Set.range (m.v ∘ z))) :
    ∃ C : ℝ, ∀ n, juliaQuotient φ (z n) ≤ C := by
  obtain ⟨hz_pol, hz_lim, c, hc, hz_nt⟩ := isNTSeq_iff.mp hz
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbd
  let B' : ℝ := max B 0
  have hB' : ∀ n, ‖m.v (z n)‖ ≤ B' := fun n ↦ (hB _ ⟨n, rfl⟩).trans (le_max_left _ _)
  have hmem : ∀ n, φ (z n) ∈ closedBall (0 : ℂ) 1 := fun n ↦
    mem_closedBall_zero_iff.mpr (m.isSchurOn.norm_le_one (hz_pol n))
  obtain ⟨ω, _, σ₁, hσ₁_mono, hω_lim₁⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
  have hω1 : ‖ω‖ = 1 :=
    tendsto_nhds_unique hω_lim₁.norm (hφ_lim.comp hσ₁_mono.tendsto_atTop)
  obtain ⟨x, σ₂, hσ₂_mono, _, hweak⟩ :=
    exists_subseq_weaklyConvergent_of_bounded (u := fun k ↦ m.v (z (σ₁ k))) (fun k ↦ hB' (σ₁ k))
  let σ : ℕ → ℕ := σ₁ ∘ σ₂
  have hσ_mono : StrictMono σ := hσ₁_mono.comp hσ₂_mono
  have hω_lim : Tendsto (fun k ↦ φ (z (σ k))) atTop (𝓝 ω) := hω_lim₁.comp hσ₂_mono.tendsto_atTop
  have hzσ_lim : Tendsto (fun k ↦ z (σ k)) atTop (𝓝 τ) := hz_lim.comp hσ_mono.tendsto_atTop
  have hmod_full : ∀ w ∈ polydisc d, 1 - star ω * φ w =
      ∑ j : Fin d, (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ := by
    intro w hw
    have hlhs : Tendsto (fun k ↦ 1 - star (φ (z (σ k))) * φ w) atTop (𝓝 (1 - star ω * φ w)) :=
      tendsto_const_nhds.sub (hω_lim.star.mul_const (φ w))
    have hrhs : Tendsto (fun k ↦ ∑ j : Fin d, (1 - star (z (σ k) j) * w j) *
        ⟪m.decomp.P j (m.v (z (σ k))), m.decomp.P j (m.v w)⟫_ℂ) atTop
        (𝓝 (∑ j : Fin d, (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ)) := by
      refine tendsto_finset_sum_bpr Finset.univ fun j _ ↦ ?_
      have hzj : Tendsto (fun k ↦ z (σ k) j) atTop (𝓝 (τ j)) :=
        ((continuous_apply j).tendsto τ).comp hzσ_lim
      have hc' : Tendsto (fun k ↦ 1 - star (z (σ k) j) * w j) atTop (𝓝 (1 - star (τ j) * w j)) :=
        tendsto_const_nhds.sub (hzj.star.mul_const (w j))
      have hin : Tendsto (fun k ↦ ⟪m.decomp.P j (m.v (z (σ k))), m.decomp.P j (m.v w)⟫_ℂ) atTop
          (𝓝 ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ) := by
        have hcon : Tendsto (fun k ↦ star ⟪m.decomp.P j (m.v w), m.v (z (σ k))⟫_ℂ) atTop
            (𝓝 (star ⟪m.decomp.P j (m.v w), x⟫_ℂ)) := (hweak (m.decomp.P j (m.v w))).star
        have hlim :
            star ⟪m.decomp.P j (m.v w), x⟫_ℂ = ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ := by
          rw [RCLike.star_def, inner_conj_symm, inner_proj_proj_left']
        rw [hlim] at hcon
        exact hcon.congr fun k ↦ by rw [RCLike.star_def, inner_conj_symm, inner_proj_proj_left']
      exact hc'.mul hin
    have heq : (fun k ↦ 1 - star (φ (z (σ k))) * φ w) = fun k ↦ ∑ j : Fin d,
        (1 - star (z (σ k) j) * w j) * ⟪m.decomp.P j (m.v (z (σ k))), m.decomp.P j (m.v w)⟫_ℂ := by
      ext k; exact m.kernel_sum_eq (hz_pol (σ k)) hw
    exact tendsto_nhds_unique hlhs (heq ▸ hrhs)
  have hproj : ∀ j : Fin d, ‖τ j‖ < 1 → m.decomp.P j x = 0 := fun j hj ↦ by
    have hP0 : Tendsto (fun k ↦ m.decomp.P j (m.v (z (σ k)))) atTop (𝓝 0) :=
      (tendsto_proj_zero_of_norm_lt_one m hz_pol hz_lim hφ_lim hj).comp hσ_mono.tendsto_atTop
    have h0 : Tendsto (fun k ↦ ⟪m.decomp.P j x, m.v (z (σ k))⟫_ℂ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ k)))⟫_ℂ) atTop
          (𝓝 ⟪m.decomp.P j x, 0⟫_ℂ) := (tendsto_const_nhds (x := m.decomp.P j x)).inner hP0
      rw [inner_zero_right] at h1
      exact h1.congr fun k ↦ inner_proj_proj_right m.decomp j x (m.v (z (σ k)))
    have hzero : ⟪m.decomp.P j x, x⟫_ℂ = 0 := tendsto_nhds_unique (hweak (m.decomp.P j x)) h0
    rw [← inner_proj_proj_right] at hzero
    exact inner_self_eq_zero.mp hzero
  have hmod : ∀ w ∈ polydisc d, 1 - star ω * φ w =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
        (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ := fun w hw ↦ by
    rw [hmod_full w hw]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_).symm
    have hlt : ‖τ j‖ < 1 :=
      ((mem_polydiscBoundary.mp hτ).1 j).lt_of_ne (by simpa [Finset.mem_filter] using hnot)
    rw [hproj j hlt, inner_zero_left, mul_zero]
  refine ⟨c * ‖x‖ * B', fun n ↦ ?_⟩
  have h1z : 0 < 1 - ‖z n‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc (hz_pol n))
  rw [juliaQuotient_apply, div_le_iff₀ h1z]
  have htri : 1 - ‖φ (z n)‖ ≤ ‖1 - star ω * φ (z n)‖ := by
    rw [norm_one_sub_star_mul_eq hω1, norm_sub_rev]
    have h := norm_sub_norm_le ω (φ (z n)); rwa [hω1] at h
  calc 1 - ‖φ (z n)‖ ≤ ‖1 - star ω * φ (z n)‖ := htri
    _ ≤ ‖z n - τ‖ * ‖x‖ * ‖m.v (z n)‖ := norm_one_sub_star_omega_phi_le' m hmod (hz_pol n)
    _ ≤ (c * (1 - ‖z n‖)) * ‖x‖ * B' := by
        have h1 : ‖z n - τ‖ * ‖x‖ ≤ c * (1 - ‖z n‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hz_nt n) (norm_nonneg x)
        exact mul_le_mul h1 (hB' n) (norm_nonneg _) (by positivity)
    _ = c * ‖x‖ * B' * (1 - ‖z n‖) := by ring

/-- **Proposition 4.2(i).** For `φ ∈ SA_d`, `τ ∈ ∂𝔻^d` (in particular
`τ ∈ ∂𝔻^d \ 𝕋^d`), and an NT sequence `z` at `τ`, boundedness of the Julia quotient along `z` is
equivalent to `‖φ (z n)‖ → 1` together with boundedness along `z` of some (equivalently, every)
separable Agler model of `φ`. -/
theorem prop_ntSeq_bpoint_tfae_nonTorus (hφ : IsSchurAgler.{u} φ) {τ : Fin d → ℂ}
    (hτ : τ ∈ polydiscBoundary d) {z : ℕ → Fin d → ℂ} (hz : IsNTSeq z τ) :
    List.TFAE [
      ∃ M : ℝ, ∀ n, juliaQuotient φ (z n) ≤ M,
      Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) ∧
        ∃ (M : Type u) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M)
          (_ : CompleteSpace M), SeparableSpace M ∧
          ∃ (m : PolydiscAglerDecomp φ M), Bornology.IsBounded (Set.range (m.v ∘ z)),
      Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) ∧
        ∀ (M : Type u) [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
          [SeparableSpace M] (m : PolydiscAglerDecomp φ M),
          Bornology.IsBounded (Set.range (m.v ∘ z))
    ] := by
  tfae_have 1 → 3 := fun hM ↦
    ⟨tendsto_norm_phi_one_of_schur_seq hφ.isSchurOn_polydisc hτ (isNTSeq_iff.mp hz).1
        (isNTSeq_iff.mp hz).2.1 hM,
      fun _ _ _ _ _ m ↦ bdd_model_of_bdd_juliaQuotient_seq m (isNTSeq_iff.mp hz).1 hM⟩
  tfae_have 3 → 2 := fun ⟨hlim, hall⟩ ↦ by
    obtain ⟨M, iN, iI, iC, hsep, ⟨m⟩⟩ :=
      (isSchurAgler_iff_exists_separable_polydiscAglerDecomp.{u, u}
        (pos_of_mem_polydiscBoundary hτ)).mp hφ
    exact ⟨hlim, M, iN, iI, iC, hsep, m, hall M m⟩
  tfae_have 2 → 1 := fun ⟨hlim, _, _, _, _, _, m, hbd⟩ ↦
    bdd_juliaQuotient_of_bdd_model_on_ntSeq_boundary m hτ hz hlim hbd
  tfae_finish

/-- **Proposition 4.2(ii).** For `φ ∈ SA_d`, `τ ∈ ∂𝔻^d ∩ 𝕋^d`, and an NT
sequence `z` at `τ`, boundedness of the Julia quotient along `z` is equivalent to boundedness along
`z` of some (equivalently, every) separable Agler model of `φ`. -/
theorem prop_ntSeq_bpoint_tfae_torus (hφ : IsSchurAgler.{u} φ) {τ : Fin d → ℂ}
    (hτ : τ ∈ polydiscBoundary d) (hτT : τ ∈ distinguishedTorus d) {z : ℕ → Fin d → ℂ}
    (hz : IsNTSeq z τ) :
    List.TFAE [
      ∃ M : ℝ, ∀ n, juliaQuotient φ (z n) ≤ M,
      ∃ (M : Type u) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M)
        (_ : CompleteSpace M), SeparableSpace M ∧
        ∃ (m : PolydiscAglerDecomp φ M), Bornology.IsBounded (Set.range (m.v ∘ z)),
      ∀ (M : Type u) [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
        [SeparableSpace M] (m : PolydiscAglerDecomp φ M),
        Bornology.IsBounded (Set.range (m.v ∘ z))
    ] := by
  tfae_have 1 → 3 := fun hM _ _ _ _ _ m ↦
    bdd_model_of_bdd_juliaQuotient_seq m (isNTSeq_iff.mp hz).1 hM
  tfae_have 3 → 2 := fun hall ↦ by
    obtain ⟨M, iN, iI, iC, hsep, ⟨m⟩⟩ :=
      (isSchurAgler_iff_exists_separable_polydiscAglerDecomp.{u, u}
        (pos_of_mem_polydiscBoundary hτ)).mp hφ
    exact ⟨M, iN, iI, iC, hsep, m, hall M m⟩
  tfae_have 2 → 1 := fun ⟨_, _, _, _, _, m, hbd⟩ ↦
    bdd_juliaQuotient_of_bdd_model_on_ntSeq_torus m hτT hz hbd
  tfae_finish

end Proposition42

/-! ### Remark 4.3 (`singularitiesSAd.tex:652-664`): Non-Torus Counterexample -/

section Remark43

/-- **Remark 4.3 (`singularitiesSAd.tex:652-664`).** For `φ(z₀, z₁) = z₁` on `𝔻²`, there is a
separable Agler model `(ℂ, m)` with `P₀ = 0`, `P₁ = 1`, and constant vector map `m.v z = 1` (hence
bounded on `𝔻²`), while `τ = (1, 0) ∈ ∂𝔻² \ 𝕋²` is not a `B`-point for `φ`. -/
theorem remark_coord1_bounded_model_not_bpoint :
    let φ : (Fin 2 → ℂ) → ℂ := fun z ↦ z 1
    let τ : Fin 2 → ℂ := ![1, 0]
    ∃ m : PolydiscAglerDecomp φ ℂ,
      m.decomp.P 0 = 0 ∧ m.decomp.P 1 = 1 ∧ (∀ z, m.v z = 1) ∧
      Bornology.IsBounded (Set.range m.v) ∧
      τ ∈ polydiscBoundary 2 \ distinguishedTorus 2 ∧ ¬ IsBPoint φ τ := by
  intro φ τ
  let P : Fin 2 → (ℂ →L[ℂ] ℂ) := ![0, 1]
  have hP0 : P 0 = 0 := rfl
  have hP1 : P 1 = 1 := rfl
  let od : OrthogonalDecomp 2 ℂ :=
    { P := P
      isSelfAdjoint := fun j ↦ by
        fin_cases j
        · exact IsSelfAdjoint.zero _
        · exact IsSelfAdjoint.one _
      idem := fun j ↦ by
        fin_cases j
        · simp [P]
        · ext; rfl
      orthog := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simp [P]
        · simp [P]
        · exact (hij rfl).elim
      sum_eq_one := by simp [Fin.sum_univ_two, P] }
  let m : PolydiscAglerDecomp φ ℂ :=
    { decomp := od
      v := fun _ ↦ 1
      differentiableOn_v := differentiableOn_const 1
      model_eq := fun μ _ z _ ↦ by
        rw [od.inner_one_sub_aglerTupleOp μ z 1 1, Fin.sum_univ_two]
        simp [φ, od, P] }
  have hτ_bd : τ ∈ polydiscBoundary 2 := by
    refine mem_polydiscBoundary.mpr ⟨fun j ↦ ?_, ⟨0, by simp [τ]⟩⟩
    fin_cases j <;> simp [τ]
  have hτ_notT : τ ∉ distinguishedTorus 2 := fun hT ↦ by
    have h1 := mem_distinguishedTorus.mp hT 1
    simp [τ] at h1
  refine ⟨m, hP0, hP1, fun _ ↦ rfl,
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, rfl⟩; simp [m]⟩,
    ⟨hτ_bd, hτ_notT⟩, fun hB ↦ ?_⟩
  obtain ⟨hschur, _, z, M, hz_pol, hz_lim, hM⟩ := isBPoint_iff.mp hB
  have hlim1 : Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) :=
    tendsto_norm_phi_one_of_schur_seq hschur hτ_bd hz_pol hz_lim ⟨M, hM⟩
  have hlim0 : Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ z n 1) atTop (𝓝 (τ 1)) :=
      ((continuous_apply (1 : Fin 2)).tendsto τ).comp hz_lim
    simpa [φ, τ] using h1.norm
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

end Remark43

/-! ### Corollary 4.4: Model Characterization of `B`-Points -/

section Corollary44
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {M : Type v}
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

/-- **Corollary 4.4(i).** For any separable Agler model `m` of `φ` and
`τ ∈ ∂𝔻^d` (in particular `τ ∈ ∂𝔻^d \ 𝕋^d`), the four function-theoretic and model-theoretic
characterizations of `τ` being a `B`-point are equivalent. -/
theorem coro_model_bpoint_tfae_nonTorus [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) :
    List.TFAE [
      IsBPoint φ τ,
      ∃ z : ℕ → Fin d → ℂ, IsNTSeq z τ ∧ Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) ∧
        Bornology.IsBounded (Set.range (m.v ∘ z)),
      ∀ S : Set (Fin d → ℂ), IsNTApproach S τ → ∃ C : ℝ, ∀ w ∈ S, juliaQuotient φ w ≤ C,
      ∀ S : Set (Fin d → ℂ), IsNTApproach S τ →
        Tendsto (fun w ↦ ‖φ w‖) (𝓝[S] τ) (𝓝 1) ∧ Bornology.IsBounded (m.v '' S)
    ] := by
  have hφ : IsSchurAgler.{0} φ := m.isSchurAgler
  tfae_have 1 ↔ 3 := (isBPoint_tfae hφ hτ).out 1 3
  tfae_have 1 → 4 := fun hB S hS ↦
    ⟨tendsto_norm_phi_one_on_ntApproach hφ hB hS,
      (isBPointOfModel_iff.mp (isBPointOfModel_of_isBPoint m hB)).2 S hS⟩
  tfae_have 4 → 2 := fun h4 ↦ by
    let z : ℕ → Fin d → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) • τ
    have hz : IsNTSeq z τ := isNTSeq_radial hτ
    obtain ⟨hlim, hbd⟩ := h4 (Set.range z) hz.isNTApproach_range
    refine ⟨z, hz, ?_, ?_⟩
    · exact hlim.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(isNTSeq_iff.mp hz).2.1, Eventually.of_forall Set.mem_range_self⟩)
    · rwa [Set.range_comp]
  tfae_have 2 → 1 := fun ⟨z, hz, hlim, hbd⟩ ↦ by
    obtain ⟨C, hC⟩ := bdd_juliaQuotient_of_bdd_model_on_ntSeq_boundary m hτ hz hlim hbd
    exact isBPoint_iff.mpr ⟨m.isSchurOn, hτ, z, C, (isNTSeq_iff.mp hz).1,
      (isNTSeq_iff.mp hz).2.1, hC⟩
  tfae_finish

/-- **Corollary 4.4(ii).** For any separable Agler model `m` of `φ` and
`τ ∈ ∂𝔻^d ∩ 𝕋^d`, `IsBPoint φ τ` is equivalent to model boundedness on some NT sequence, Julia
quotient boundedness on every NT approach set, and `IsBPointOfModel m τ`. -/
theorem coro_model_bpoint_tfae_torus [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) (hτT : τ ∈ distinguishedTorus d) :
    List.TFAE [
      IsBPoint φ τ,
      ∃ z : ℕ → Fin d → ℂ, IsNTSeq z τ ∧ Bornology.IsBounded (Set.range (m.v ∘ z)),
      ∀ S : Set (Fin d → ℂ), IsNTApproach S τ → ∃ C : ℝ, ∀ w ∈ S, juliaQuotient φ w ≤ C,
      IsBPointOfModel m τ
    ] := by
  have hφ : IsSchurAgler.{0} φ := m.isSchurAgler
  tfae_have 1 ↔ 3 := (isBPoint_tfae hφ hτ).out 1 3
  tfae_have 1 → 4 := isBPointOfModel_of_isBPoint m
  tfae_have 4 → 2 := fun hBm ↦ by
    let z : ℕ → Fin d → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) • τ
    have hz : IsNTSeq z τ := isNTSeq_radial hτ
    have hbd := (isBPointOfModel_iff.mp hBm).2 (Set.range z) hz.isNTApproach_range
    exact ⟨z, hz, by rwa [Set.range_comp]⟩
  tfae_have 2 → 1 := fun ⟨z, hz, hbd⟩ ↦ by
    obtain ⟨C, hC⟩ := bdd_juliaQuotient_of_bdd_model_on_ntSeq_torus m hτT hz hbd
    exact isBPoint_iff.mpr ⟨m.isSchurOn, hτ, z, C, (isNTSeq_iff.mp hz).1,
      (isNTSeq_iff.mp hz).2.1, hC⟩
  tfae_finish

end Corollary44

end Papers.arxiv_2508_13742

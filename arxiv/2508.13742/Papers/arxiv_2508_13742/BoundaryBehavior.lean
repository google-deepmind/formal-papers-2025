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

public import Papers.arxiv_2508_13742.Defs

import PaperLib.Analysis.OperatorDilation.SchurAglerRealization
import Mathlib.Analysis.Complex.AbsMax

/-!
# Boundary Behavior of Schur--Agler Functions on the Polydisc

Formalizes Section 3 (`singularitiesSAd.tex:180-445`) of Agler--Evans--Lykova--Young,
*Boundary behavior of functions in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`),
under standard Lean axioms:

* `\label{prop4.2generalized}` (Proposition 3.1): `exists_mem_modelClusterSet_norm_sq_le_of_seq`,
  `exists_mem_modelClusterSet_norm_sq_le`, `exists_mem_modelClusterSet_norm_sq_le_toReal`,
  `proj_eq_zero_of_mem_modelClusterSet`, `tendsto_phi_eq_of_mem_modelClusterSet`,
  `exists_unique_unimodular_modelClusterSet_eq`, `prop_modelClusterSet`.
* `\label{theorem4.9generalized}` (Theorem 3.2, polydisc Julia inequality):
  `julia_inequality_mul_polydisc`, `julia_inequality_polydisc`.
* `\label{prop5.4}` (Proposition 3.3): `norm_model_le_on_ntApproach`,
  `isBPointOfModel_of_isBPoint`.
* `\label{phi-nt-omega}` (Proposition 3.4): `hasNTLimit_of_modelClusterSet_eq`,
  `exists_ntLimit_of_isBPoint`.
* `\label{horocycle}` & `\label{horocycleequaltoadisc}` (Definition 3.5): `horocycle`,
  `horosphere`, `horocycle_eq_ball`.
* `\label{horocyclecorollary}` (Corollary 3.6 + literal counterexample & repairs):
  `horocyclecorollary_literal_counterexample`, `mapsTo_horosphere_horocycle`,
  `mapsTo_horosphere_insert_horocycle`.
* `\label{coro4.14cara}` & `\label{equationforcorollary4.14}` (Corollary 3.7): `isBPoint_tfae`,
  `tendsto_juliaQuotient_radial_eq_juliaLiminf`, `tendsto_radial_quotient_eq_juliaLiminf`.

Compiled-source discrepancy (`singularitiesSAd.tex:373-384`,
`arXiv:2508.13742v2`): for the unimodular constant `φ ≡ 1 ∈ SA_d` (`α = 0`), `horocycle ω 0 = ∅`
whereas `φ(horosphere τ R) = {1}` is nonempty (`horocyclecorollary_literal_counterexample`). The
sharp repair holds under `0 < α` (`mapsTo_horosphere_horocycle`), and unconditionally with
`insert ω (horocycle ω (α * R))` (`mapsTo_horosphere_insert_horocycle`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2508_13742

universe u v

/-! ### Preliminary Polydisc Boundary and Model Helpers -/

section Prelims
variable {d : ℕ}

/-- Every point of `polydiscBoundary d` forces positive dimension `0 < d`. -/
theorem pos_of_mem_polydiscBoundary {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) : 0 < d := by
  obtain ⟨_, j, _⟩ := mem_polydiscBoundary.mp hτ
  exact Fin.pos j

/-- Every point of `polydiscBoundary d` has at least one unimodular coordinate. -/
theorem nonempty_filter_norm_eq_one {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) :
    (Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)).Nonempty := by
  obtain ⟨_, j, hj⟩ := mem_polydiscBoundary.mp hτ
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

private lemma tendsto_finset_sum' {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma star_mul_self_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) : star ω * ω = 1 := by
  have h : star ω * ω = ((‖ω‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.star_def, RCLike.conj_mul]
  rw [h, hω, one_pow, Complex.ofReal_one]

private lemma norm_one_sub_star_mul {ω z : ℂ} (hω : ‖ω‖ = 1) : ‖1 - star ω * z‖ = ‖z - ω‖ := by
  have h : 1 - star ω * z = star ω * (ω - z) := by
    rw [mul_sub, star_mul_self_of_norm_eq_one hω]
  rw [h, norm_mul, norm_star, hω, one_mul, norm_sub_rev]

private lemma inner_proj_proj {M : Type v} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] (od : OrthogonalDecomp d M) (j : Fin d) (x y : M) :
    ⟪od.P j x, od.P j y⟫_ℂ = ⟪od.P j x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, od.adjoint_eq, ← ContinuousLinearMap.comp_apply,
    od.idem]

private lemma inner_proj_proj_left {M : Type v} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] (od : OrthogonalDecomp d M) (j : Fin d) (x y : M) :
    ⟪od.P j x, od.P j y⟫_ℂ = ⟪x, od.P j y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, od.adjoint_eq, ← ContinuousLinearMap.comp_apply,
    od.idem]

private lemma one_sub_norm_sq_mul_model_sq_le {φ : (Fin d → ℂ) → ℂ} {M : Type v}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (m : PolydiscAglerDecomp φ M) {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    (1 - ‖z‖ ^ 2) * ‖m.v z‖ ^ 2 ≤ 1 - ‖φ z‖ ^ 2 := by
  rw [model_diag_identity m hz, m.decomp.norm_sq_eq_sum (m.v z), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hj : ‖z j‖ ≤ ‖z‖ := norm_le_pi_norm z j
  nlinarith [norm_nonneg (z j), norm_nonneg z]

private lemma model_norm_sq_le_div {φ : (Fin d → ℂ) → ℂ} {M : Type v}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (m : PolydiscAglerDecomp φ M) {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    ‖m.v z‖ ^ 2 ≤ juliaQuotient φ z * ((1 + ‖φ z‖) / (1 + ‖z‖)) := by
  have hz1 : ‖z‖ < 1 := norm_lt_one_of_mem_polydisc hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have h1zp : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hle : ‖m.v z‖ ^ 2 ≤ (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
    rw [le_div_iff₀ h1z2, mul_comm]; exact one_sub_norm_sq_mul_model_sq_le m hz
  refine hle.trans_eq ?_
  rw [juliaQuotient_apply]
  have hne1 : 1 - ‖z‖ ≠ 0 := h1z.ne'
  have hne2 : 1 + ‖z‖ ≠ 0 := h1zp.ne'
  have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
  rw [hfac]; field_simp [hne1, hne2]; ring

private lemma tendsto_norm_phi_one_of_juliaQuotient_bdd {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurOn (polydisc d) φ) {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d)
    {z : ℕ → Fin d → ℂ} {C : ℝ} (hz_pol : ∀ n, z n ∈ polydisc d)
    (hz_lim : Tendsto z atTop (𝓝 τ)) (hC : ∀ n, juliaQuotient φ (z n) ≤ C) :
    Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) := by
  have hzn : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
    simpa [norm_eq_one_of_mem_polydiscBoundary hτ] using hz_lim.norm
  have hdiff : Tendsto (fun n ↦ 1 - ‖φ (z n)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n ↦ max C 0 * (1 - ‖z n‖)) atTop (𝓝 0) by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hzn).const_mul (max C 0))
      (fun n ↦ sub_nonneg.mpr (hφ.norm_le_one (hz_pol n))) (fun n ↦ ?_)
    have h1z : 0 < 1 - ‖z n‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc (hz_pol n))
    have hle : juliaQuotient φ (z n) ≤ max C 0 := (hC n).trans (le_max_left _ _)
    rw [juliaQuotient_apply, div_le_iff₀ h1z] at hle
    exact hle
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff

private lemma weak_norm_sq_le_of_tendsto {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] {u : ℕ → M} {x : M} {b : ℕ → ℝ} {α : ℝ}
    (hweak : ∀ y : M, Tendsto (fun n ↦ ⟪y, u n⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ))
    (hub : ∀ n, ‖u n‖ ^ 2 ≤ b n) (hb : Tendsto b atTop (𝓝 α)) : ‖x‖ ^ 2 ≤ α := by
  by_cases hx : ‖x‖ = 0
  · rw [hx, zero_pow two_ne_zero]
    exact ge_of_tendsto' hb fun n ↦ (sq_nonneg ‖u n‖).trans (hub n)
  · have hlim1 : Tendsto (fun n ↦ ‖⟪x, u n⟫_ℂ‖ ^ 2) atTop (𝓝 (‖⟪x, x⟫_ℂ‖ ^ 2)) :=
      ((hweak x).norm).pow 2
    have hlim2 : Tendsto (fun n ↦ ‖x‖ ^ 2 * b n) atTop (𝓝 (‖x‖ ^ 2 * α)) := hb.const_mul (‖x‖ ^ 2)
    have hle : ‖⟪x, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 * α :=
      le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun n ↦ by
        have hcs : ‖⟪x, u n⟫_ℂ‖ ≤ ‖x‖ * ‖u n‖ := norm_inner_le_norm x (u n)
        have hsq : ‖⟪x, u n⟫_ℂ‖ ^ 2 ≤ (‖x‖ * ‖u n‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hcs
        rw [mul_pow] at hsq
        exact hsq.trans (mul_le_mul_of_nonneg_left (hub n) (sq_nonneg _)))
    have hxx : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [hxx] at hle
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero hx
    nlinarith

private lemma convex_polydisc (d : ℕ) : Convex ℝ (polydisc d) := by
  have hpol : polydisc d = Set.univ.pi fun _ : Fin d ↦ ball (0 : ℂ) 1 := by
    ext z; simp [mem_polydisc]
  rw [hpol]
  exact convex_pi fun _ _ ↦ convex_ball (0 : ℂ) 1

private lemma norm_lt_one_of_pos_juliaQuotient_limit {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurOn (polydisc d) φ) {z : ℕ → Fin d → ℂ} {α : ℝ}
    (hz_pol : ∀ n, z n ∈ polydisc d)
    (hJ_lim : Tendsto (fun n ↦ juliaQuotient φ (z n)) atTop (𝓝 α)) (hα : 0 < α)
    {w : Fin d → ℂ} (hw : w ∈ polydisc d) : ‖φ w‖ < 1 := by
  refine (hφ.norm_le_one hw).lt_of_ne fun heq ↦ ?_
  have hconst : Set.EqOn φ (Function.const (Fin d → ℂ) (φ w)) (polydisc d) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_polydisc d).isPreconnected
      (isOpen_polydisc d) hφ.differentiableOn hw fun u hu ↦ (hφ.norm_le_one hu).trans_eq heq.symm
  have hzero : (fun n ↦ juliaQuotient φ (z n)) = fun _ ↦ (0 : ℝ) := by
    ext n; rw [juliaQuotient_apply, hconst (hz_pol n), Function.const_apply, heq, sub_self,
      zero_div]
  rw [hzero] at hJ_lim
  exact hα.ne' (tendsto_nhds_unique hJ_lim tendsto_const_nhds)

end Prelims

/-! ### Proposition 3.1: Model Cluster Set -/

section Proposition31
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {M : Type v}
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

/-- **Proposition 3.1(1) (sequence form).** Along any sequence `z n ∈ 𝔻^d` converging to
`τ ∈ ∂𝔻^d` whose Julia quotient converges to `α`, the model cluster set `modelClusterSet m τ`
contains a vector `x` with `‖x‖ ^ 2 ≤ α`. -/
theorem exists_mem_modelClusterSet_norm_sq_le_of_seq [SeparableSpace M]
    (m : PolydiscAglerDecomp φ M) {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d)
    {z : ℕ → Fin d → ℂ} {α : ℝ} (hz_pol : ∀ n, z n ∈ polydisc d)
    (hz_lim : Tendsto z atTop (𝓝 τ))
    (hJ_lim : Tendsto (fun n ↦ juliaQuotient φ (z n)) atTop (𝓝 α)) :
    ∃ x ∈ modelClusterSet m τ, ‖x‖ ^ 2 ≤ α := by
  obtain ⟨C, hC⟩ := hJ_lim.bddAbove_range
  have hC' : ∀ n, juliaQuotient φ (z n) ≤ C := fun n ↦ hC ⟨n, rfl⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hbd_norm : ∀ n, ‖m.v (z n)‖ ≤ Real.sqrt (2 * max C 0) := fun n ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := model_norm_sq_le_div m (hz_pol n)
    have hfac : (1 + ‖φ (z n)‖) / (1 + ‖z n‖) ≤ 2 := by
      rw [div_le_iff₀ (by linarith [norm_nonneg (z n)])]
      linarith [m.isSchurOn.norm_le_one (hz_pol n), norm_nonneg (z n)]
    have hJnn : 0 ≤ juliaQuotient φ (z n) := juliaQuotient_nonneg m.isSchurOn (hz_pol n)
    calc ‖m.v (z n)‖ ^ 2 ≤ juliaQuotient φ (z n) * ((1 + ‖φ (z n)‖) / (1 + ‖z n‖)) := h1
      _ ≤ juliaQuotient φ (z n) * 2 := mul_le_mul_of_nonneg_left hfac hJnn
      _ ≤ max C 0 * 2 := by nlinarith [hC' n, le_max_left C 0]
      _ = 2 * max C 0 := mul_comm _ _
  obtain ⟨x, σ, hσ_mono, _, hweak⟩ := exists_subseq_weaklyConvergent_of_bounded hbd_norm
  have hx_mem : x ∈ modelClusterSet m τ := mem_modelClusterSet.mpr
    ⟨z ∘ σ, C, fun n ↦ hz_pol (σ n), hz_lim.comp hσ_mono.tendsto_atTop, fun n ↦ hC' (σ n), hweak⟩
  have hzn : Tendsto (fun n ↦ ‖z (σ n)‖) atTop (𝓝 1) := by
    simpa [norm_eq_one_of_mem_polydiscBoundary hτ] using (hz_lim.comp hσ_mono.tendsto_atTop).norm
  have hφn : Tendsto (fun n ↦ ‖φ (z (σ n))‖) atTop (𝓝 1) :=
    tendsto_norm_phi_one_of_juliaQuotient_bdd m.isSchurOn hτ (fun n ↦ hz_pol (σ n))
      (hz_lim.comp hσ_mono.tendsto_atTop) (fun n ↦ hC' (σ n))
  have hratio : Tendsto (fun n ↦ (1 + ‖φ (z (σ n))‖) / (1 + ‖z (σ n)‖)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hφn).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hzn) (by norm_num)
    simpa [Pi.div_def] using h
  have hb_lim : Tendsto
      (fun n ↦ juliaQuotient φ (z (σ n)) * ((1 + ‖φ (z (σ n))‖) / (1 + ‖z (σ n)‖)))
      atTop (𝓝 α) := by
    simpa using (hJ_lim.comp hσ_mono.tendsto_atTop).mul hratio
  exact ⟨x, hx_mem, weak_norm_sq_le_of_tendsto hweak (fun n ↦ model_norm_sq_le_div m (hz_pol (σ n)))
    hb_lim⟩

/-- **Proposition 3.1(1).** If `juliaLiminf φ τ = α` at
`τ ∈ ∂𝔻^d`, then there exists `x ∈ modelClusterSet m τ` with `‖x‖ ^ 2 ≤ α`. -/
theorem exists_mem_modelClusterSet_norm_sq_le [SeparableSpace M]
    (m : PolydiscAglerDecomp φ M) {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {α : ℝ}
    (hα : juliaLiminf φ τ = (α : EReal)) :
    ∃ x ∈ modelClusterSet m τ, ‖x‖ ^ 2 ≤ α := by
  have hcara : IsCarapoint φ τ :=
    isCarapoint_iff.mpr ⟨m.isSchurOn, hτ, hα.symm ▸ EReal.coe_lt_top α⟩
  obtain ⟨α', z, _, hα', hz_pol, hz_lim, hJ_lim⟩ := hcara.exists_seq_tendsto_juliaLiminf
  have heq : α' = α := EReal.coe_injective (hα'.symm.trans hα)
  exact exists_mem_modelClusterSet_norm_sq_le_of_seq m hτ hz_pol hz_lim (heq ▸ hJ_lim)

/-- **Proposition 3.1(1) (`toReal` form).** At any `B`-point `τ` for `φ`, there exists
`x ∈ modelClusterSet m τ` with `‖x‖ ^ 2 ≤ (juliaLiminf φ τ).toReal`. -/
theorem exists_mem_modelClusterSet_norm_sq_le_toReal [SeparableSpace M]
    (m : PolydiscAglerDecomp φ M) {τ : Fin d → ℂ} (hB : IsBPoint φ τ) :
    ∃ x ∈ modelClusterSet m τ, ‖x‖ ^ 2 ≤ (juliaLiminf φ τ).toReal := by
  obtain ⟨α, _, _, hα, _, _, _⟩ := (isCarapoint_iff_isBPoint.mpr hB).exists_seq_tendsto_juliaLiminf
  simpa [hα] using exists_mem_modelClusterSet_norm_sq_le m (isBPoint_iff.mp hB).2.1 hα

private lemma exists_unimodular_model_eq_for_cluster {m : PolydiscAglerDecomp φ M}
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {x : M} (hx : x ∈ modelClusterSet m τ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ (∀ j : Fin d, ‖τ j‖ < 1 → m.decomp.P j x = 0) ∧
      ∀ w ∈ polydisc d, 1 - star ω * φ w =
        ∑ j : Fin d, (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ := by
  obtain ⟨z, C, hz_pol, hz_lim, hC, hweak⟩ := mem_modelClusterSet.mp hx
  have hmem : ∀ n, φ (z n) ∈ closedBall (0 : ℂ) 1 := fun n ↦
    mem_closedBall_zero_iff.mpr (m.isSchurOn.norm_le_one (hz_pol n))
  obtain ⟨ω, _, σ, hσ_mono, hω_lim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
  have hφn : Tendsto (fun n ↦ ‖φ (z (σ n))‖) atTop (𝓝 1) :=
    tendsto_norm_phi_one_of_juliaQuotient_bdd m.isSchurOn hτ (fun n ↦ hz_pol (σ n))
      (hz_lim.comp hσ_mono.tendsto_atTop) (fun n ↦ hC (σ n))
  have hω1 : ‖ω‖ = 1 := tendsto_nhds_unique hω_lim.norm hφn
  have hweaks : ∀ y : M, Tendsto (fun n ↦ ⟪y, m.v (z (σ n))⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ) := fun y ↦
    (hweak y).comp hσ_mono.tendsto_atTop
  have hmod : ∀ w ∈ polydisc d, 1 - star ω * φ w =
      ∑ j : Fin d, (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ := by
    intro w hw
    have hlhs : Tendsto (fun n ↦ 1 - star (φ (z (σ n))) * φ w) atTop (𝓝 (1 - star ω * φ w)) :=
      tendsto_const_nhds.sub (hω_lim.star.mul_const (φ w))
    have hrhs : Tendsto (fun n ↦ ∑ j : Fin d, (1 - star (z (σ n) j) * w j) *
        ⟪m.decomp.P j (m.v (z (σ n))), m.decomp.P j (m.v w)⟫_ℂ) atTop
        (𝓝 (∑ j : Fin d, (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ)) := by
      refine tendsto_finset_sum' Finset.univ fun j _ ↦ ?_
      have hzj : Tendsto (fun n ↦ z (σ n) j) atTop (𝓝 (τ j)) :=
        ((continuous_apply j).tendsto τ).comp (hz_lim.comp hσ_mono.tendsto_atTop)
      have hc : Tendsto (fun n ↦ 1 - star (z (σ n) j) * w j) atTop (𝓝 (1 - star (τ j) * w j)) :=
        tendsto_const_nhds.sub (hzj.star.mul_const (w j))
      have hin : Tendsto (fun n ↦ ⟪m.decomp.P j (m.v (z (σ n))), m.decomp.P j (m.v w)⟫_ℂ) atTop
          (𝓝 ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ) := by
        have hcon : Tendsto (fun n ↦ star ⟪m.decomp.P j (m.v w), m.v (z (σ n))⟫_ℂ) atTop
            (𝓝 (star ⟪m.decomp.P j (m.v w), x⟫_ℂ)) := (hweaks (m.decomp.P j (m.v w))).star
        have hlim :
            star ⟪m.decomp.P j (m.v w), x⟫_ℂ = ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ := by
          rw [RCLike.star_def, inner_conj_symm, inner_proj_proj_left]
        rw [hlim] at hcon
        exact hcon.congr fun n ↦ by rw [RCLike.star_def, inner_conj_symm, inner_proj_proj_left]
      exact hc.mul hin
    have heq : (fun n ↦ 1 - star (φ (z (σ n))) * φ w) = fun n ↦ ∑ j : Fin d,
        (1 - star (z (σ n) j) * w j) * ⟪m.decomp.P j (m.v (z (σ n))), m.decomp.P j (m.v w)⟫_ℂ := by
      ext n; exact m.kernel_sum_eq (hz_pol (σ n)) hw
    exact tendsto_nhds_unique hlhs (heq ▸ hrhs)
  have hproj : ∀ j : Fin d, ‖τ j‖ < 1 → m.decomp.P j x = 0 := by
    have hlhs : Tendsto (fun n ↦ (1 - star ω * φ (z (σ n))).re) atTop (𝓝 0) := by
      have h0 : (1 - star ω * ω).re = 0 := by
        rw [star_mul_self_of_norm_eq_one hω1, sub_self, zero_re]
      exact h0 ▸ (Complex.continuous_re.tendsto _).comp
        (tendsto_const_nhds.sub (hω_lim.const_mul (star ω)))
    have hrhs : Tendsto (fun n ↦ (∑ j : Fin d, (1 - star (τ j) * z (σ n) j) *
        ⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ n)))⟫_ℂ).re) atTop
        (𝓝 (∑ j : Fin d, (1 - ‖τ j‖ ^ 2) * ‖m.decomp.P j x‖ ^ 2)) := by
      have hsum : Tendsto (fun n ↦ ∑ j : Fin d, (1 - star (τ j) * z (σ n) j) *
          ⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ n)))⟫_ℂ) atTop
          (𝓝 (∑ j : Fin d, ((1 - ‖τ j‖ ^ 2 : ℝ) : ℂ) * ((‖m.decomp.P j x‖ ^ 2 : ℝ) : ℂ))) := by
        refine tendsto_finset_sum' Finset.univ fun j _ ↦ ?_
        have hzj : Tendsto (fun n ↦ z (σ n) j) atTop (𝓝 (τ j)) :=
          ((continuous_apply j).tendsto τ).comp (hz_lim.comp hσ_mono.tendsto_atTop)
        have hc : Tendsto (fun n ↦ 1 - star (τ j) * z (σ n) j) atTop
            (𝓝 ((1 - ‖τ j‖ ^ 2 : ℝ) : ℂ)) := by
          have hst : 1 - star (τ j) * τ j = ((1 - ‖τ j‖ ^ 2 : ℝ) : ℂ) := by
            have h1 : star (τ j) * τ j = ((‖τ j‖ ^ 2 : ℝ) : ℂ) := by
              simp [RCLike.star_def, RCLike.conj_mul]
            rw [h1]; push_cast; rfl
          exact hst ▸ tendsto_const_nhds.sub (hzj.const_mul (star (τ j)))
        have hin : Tendsto (fun n ↦ ⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ n)))⟫_ℂ) atTop
            (𝓝 ((‖m.decomp.P j x‖ ^ 2 : ℝ) : ℂ)) := by
          have h1 := hweaks (m.decomp.P j x)
          have hlim : ⟪m.decomp.P j x, x⟫_ℂ = ((‖m.decomp.P j x‖ ^ 2 : ℝ) : ℂ) := by
            rw [← inner_proj_proj, inner_self_eq_norm_sq_to_K]; push_cast; rfl
          rw [hlim] at h1
          exact h1.congr fun n ↦ (inner_proj_proj m.decomp j x (m.v (z (σ n)))).symm
        exact hc.mul hin
      have hre := (Complex.continuous_re.tendsto _).comp hsum
      have hval : (∑ j : Fin d, ((1 - ‖τ j‖ ^ 2 : ℝ) : ℂ) * ((‖m.decomp.P j x‖ ^ 2 : ℝ) : ℂ)).re =
          ∑ j : Fin d, (1 - ‖τ j‖ ^ 2) * ‖m.decomp.P j x‖ ^ 2 := by
        simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact hval ▸ hre
    have heq : (fun n ↦ (1 - star ω * φ (z (σ n))).re) = fun n ↦ (∑ j : Fin d,
        (1 - star (τ j) * z (σ n) j) * ⟪m.decomp.P j x, m.decomp.P j (m.v (z (σ n)))⟫_ℂ).re := by
      ext n; exact congrArg Complex.re (hmod (z (σ n)) (hz_pol (σ n)))
    have hsum0 : ∑ j : Fin d, (1 - ‖τ j‖ ^ 2) * ‖m.decomp.P j x‖ ^ 2 = 0 :=
      tendsto_nhds_unique hrhs (heq ▸ hlhs)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (by
      have hj : ‖τ j‖ ≤ 1 := (mem_polydiscBoundary.mp hτ).1 j
      nlinarith [norm_nonneg (τ j)]) (sq_nonneg _)).mp hsum0
    intro j hj
    have hterm := hall j (Finset.mem_univ j)
    have hpos : 0 < 1 - ‖τ j‖ ^ 2 := by nlinarith [norm_nonneg (τ j)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hpos.ne'))
  exact ⟨ω, hω1, hproj, hmod⟩

/-- **Proposition 3.1(2).** For every `x ∈ modelClusterSet m τ`
and coordinate `j` with `‖τ j‖ < 1`, the `j`-th component `m.decomp.P j x` vanishes. -/
theorem proj_eq_zero_of_mem_modelClusterSet (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {x : M} (hx : x ∈ modelClusterSet m τ)
    {j : Fin d} (hj : ‖τ j‖ < 1) : m.decomp.P j x = 0 :=
  (exists_unimodular_model_eq_for_cluster hτ hx).choose_spec.2.1 j hj

private lemma filter_sum_eq_full_sum_of_mem_modelClusterSet (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {x : M} (hx : x ∈ modelClusterSet m τ)
    (w : Fin d → ℂ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
      (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ =
    ∑ j : Fin d, (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
  have hlt : ‖τ j‖ < 1 :=
    ((mem_polydiscBoundary.mp hτ).1 j).lt_of_ne (by simpa [Finset.mem_filter] using hnot)
  rw [proj_eq_zero_of_mem_modelClusterSet m hτ hx hlt, inner_zero_left, mul_zero]

private lemma tendsto_phi_of_model_eq_and_weak {m : PolydiscAglerDecomp φ M}
    {τ : Fin d → ℂ} {ω : ℂ} (hω : ‖ω‖ = 1) {x y : M}
    (hmod : ∀ w ∈ polydisc d, 1 - star ω * φ w =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
        (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ)
    {z : ℕ → Fin d → ℂ} (hz_pol : ∀ n, z n ∈ polydisc d)
    (hz_lim : Tendsto z atTop (𝓝 τ))
    (hweak : ∀ u : M, Tendsto (fun n ↦ ⟪u, m.v (z n)⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ)) :
    Tendsto (fun n ↦ φ (z n)) atTop (𝓝 ω) := by
  have h0 : Tendsto (fun n ↦ 1 - star ω * φ (z n)) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
        (1 - star (τ j) * z n j) * ⟪m.decomp.P j x, m.decomp.P j (m.v (z n))⟫_ℂ) atTop (𝓝 0) := by
      have hzero : (0 : ℂ) = ∑ _j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1), (0 : ℂ) := by
        simp
      rw [hzero]
      refine tendsto_finset_sum' _ fun j hj ↦ ?_
      have hτj : ‖τ j‖ = 1 := (Finset.mem_filter.mp hj).2
      have hzj : Tendsto (fun n ↦ z n j) atTop (𝓝 (τ j)) :=
        ((continuous_apply j).tendsto τ).comp hz_lim
      have hc : Tendsto (fun n ↦ 1 - star (τ j) * z n j) atTop (𝓝 0) := by
        have h1 : 1 - star (τ j) * τ j = 0 := by rw [star_mul_self_of_norm_eq_one hτj, sub_self]
        exact h1 ▸ tendsto_const_nhds.sub (hzj.const_mul (star (τ j)))
      have hin : Tendsto (fun n ↦ ⟪m.decomp.P j x, m.decomp.P j (m.v (z n))⟫_ℂ) atTop
          (𝓝 ⟪m.decomp.P j x, y⟫_ℂ) :=
        (hweak (m.decomp.P j x)).congr fun n ↦ (inner_proj_proj m.decomp j x (m.v (z n))).symm
      simpa using hc.mul hin
    exact hrhs.congr fun n ↦ (hmod (z n) (hz_pol n)).symm
  have hmul : Tendsto (fun n ↦ ω - ω * (1 - star ω * φ (z n))) atTop (𝓝 ω) := by
    simpa using tendsto_const_nhds.sub (h0.const_mul ω)
  refine hmul.congr fun n ↦ ?_
  have h1 : ω * star ω = 1 := by rw [mul_comm]; exact star_mul_self_of_norm_eq_one hω
  calc ω - ω * (1 - star ω * φ (z n)) = ω - ω + (ω * star ω) * φ (z n) := by ring
    _ = φ (z n) := by rw [sub_self, zero_add, h1, one_mul]

/-- Along any sequence witnessing membership in `modelClusterSet m τ`, `φ (z n)` converges to
the unique unimodular value `ω` satisfying the boundary model identity. -/
theorem tendsto_phi_eq_of_mem_modelClusterSet (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} {ω : ℂ} (hω : ‖ω‖ = 1) {x y : M}
    (hmod : ∀ w ∈ polydisc d, 1 - star ω * φ w =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
        (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ)
    {z : ℕ → Fin d → ℂ} (hz_pol : ∀ n, z n ∈ polydisc d)
    (hz_lim : Tendsto z atTop (𝓝 τ))
    (hweak : ∀ u : M, Tendsto (fun n ↦ ⟪u, m.v (z n)⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ)) :
    Tendsto (fun n ↦ φ (z n)) atTop (𝓝 ω) :=
  tendsto_phi_of_model_eq_and_weak hω hmod hz_pol hz_lim hweak

/-- **Proposition 3.1(3).** There exists a unique unimodular
`ω ∈ ℂ` (`‖ω‖ = 1`) such that for all `x ∈ modelClusterSet m τ` and `z ∈ polydisc d`,
`1 - star ω * φ z = ∑_{‖τ j‖ = 1} (1 - star (τ j) * z j) * ⟪P_j x, P_j (v z)⟫_ℂ`. -/
theorem exists_unique_unimodular_modelClusterSet_eq [SeparableSpace M]
    (m : PolydiscAglerDecomp φ M) {τ : Fin d → ℂ} (hB : IsBPoint φ τ) :
    ∃! ω : ℂ, ‖ω‖ = 1 ∧ ∀ x ∈ modelClusterSet m τ, ∀ z ∈ polydisc d,
      1 - star ω * φ z = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
        (1 - star (τ j) * z j) * ⟪m.decomp.P j x, m.decomp.P j (m.v z)⟫_ℂ := by
  have hτ : τ ∈ polydiscBoundary d := (isBPoint_iff.mp hB).2.1
  obtain ⟨x₀, hx₀, _⟩ := exists_mem_modelClusterSet_norm_sq_le_toReal m hB
  obtain ⟨ω₀, hω₀1, _, hmod₀⟩ := exists_unimodular_model_eq_for_cluster hτ hx₀
  have hmod₀' : ∀ z ∈ polydisc d, 1 - star ω₀ * φ z =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
        (1 - star (τ j) * z j) * ⟪m.decomp.P j x₀, m.decomp.P j (m.v z)⟫_ℂ := fun z hz ↦
    (hmod₀ z hz).trans (filter_sum_eq_full_sum_of_mem_modelClusterSet m hτ hx₀ z).symm
  refine ⟨ω₀, ⟨hω₀1, fun x hx z hz ↦ ?_⟩, fun ω ⟨hω1, hmod⟩ ↦ ?_⟩
  · obtain ⟨ωx, hωx1, _, hmodx⟩ := exists_unimodular_model_eq_for_cluster hτ hx
    have hmodx' : ∀ w ∈ polydisc d, 1 - star ωx * φ w =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
          (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ := fun w hw ↦
      (hmodx w hw).trans (filter_sum_eq_full_sum_of_mem_modelClusterSet m hτ hx w).symm
    obtain ⟨μ, _, hμ_pol, hμ_lim, _, hμ_weak⟩ := mem_modelClusterSet.mp hx
    have hlim1 := tendsto_phi_of_model_eq_and_weak hω₀1 hmod₀' hμ_pol hμ_lim hμ_weak
    have hlim2 := tendsto_phi_of_model_eq_and_weak hωx1 hmodx' hμ_pol hμ_lim hμ_weak
    have heq : ω₀ = ωx := tendsto_nhds_unique hlim1 hlim2
    exact heq ▸ hmodx' z hz
  · obtain ⟨μ, _, hμ_pol, hμ_lim, _, hμ_weak⟩ := mem_modelClusterSet.mp hx₀
    have hlim1 := tendsto_phi_of_model_eq_and_weak hω1 (hmod x₀ hx₀) hμ_pol hμ_lim hμ_weak
    have hlim2 := tendsto_phi_of_model_eq_and_weak hω₀1 hmod₀' hμ_pol hμ_lim hμ_weak
    exact tendsto_nhds_unique hlim1 hlim2

/-- **Proposition 3.1 (`\label{prop4.2generalized}`, bundled).** Combines parts (1)--(3) for a
separable Agler model `m : PolydiscAglerDecomp φ M` at a `B`-point `τ ∈ ∂𝔻^d` with
`juliaLiminf φ τ = α`. -/
theorem prop_modelClusterSet [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {α : ℝ}
    (hα : juliaLiminf φ τ = (α : EReal)) :
    (∃ x ∈ modelClusterSet m τ, ‖x‖ ^ 2 ≤ α) ∧
    (∀ x ∈ modelClusterSet m τ, ∀ j : Fin d, ‖τ j‖ < 1 → m.decomp.P j x = 0) ∧
    (∃! ω : ℂ, ‖ω‖ = 1 ∧ ∀ x ∈ modelClusterSet m τ, ∀ z ∈ polydisc d,
      1 - star ω * φ z =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
          (1 - star (τ j) * z j) * ⟪m.decomp.P j x, m.decomp.P j (m.v z)⟫_ℂ ∧
      1 - star ω * φ z =
        ∑ j : Fin d, (1 - star (τ j) * z j) * ⟪m.decomp.P j x, m.decomp.P j (m.v z)⟫_ℂ) := by
  have hB : IsBPoint φ τ := isCarapoint_iff_isBPoint.mp
    (isCarapoint_iff.mpr ⟨m.isSchurOn, hτ, hα.symm ▸ EReal.coe_lt_top α⟩)
  refine ⟨exists_mem_modelClusterSet_norm_sq_le m hτ hα,
    fun x hx j hj ↦ proj_eq_zero_of_mem_modelClusterSet m hτ hx hj, ?_⟩
  obtain ⟨ω, ⟨hω1, hmod⟩, huniq⟩ := exists_unique_unimodular_modelClusterSet_eq m hB
  refine ⟨ω, ⟨hω1, fun x hx z hz ↦ ⟨hmod x hx z hz,
      (hmod x hx z hz).trans (filter_sum_eq_full_sum_of_mem_modelClusterSet m hτ hx z)⟩⟩,
    fun ω' ⟨hω'1, hmod'⟩ ↦ huniq ω' ⟨hω'1, fun x hx z hz ↦ (hmod' x hx z hz).1⟩⟩

end Proposition31

/-! ### Theorem 3.2: Polydisc Julia Inequality -/

section Theorem32
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ}

private lemma julia_inequality_mul_of_model {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {x : M} {ω : ℂ} (hω : ‖ω‖ = 1)
    {α : ℝ} (hx_norm : ‖x‖ ^ 2 ≤ α)
    (hmod : ∀ w ∈ polydisc d, 1 - star ω * φ w =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
        (1 - star (τ j) * w j) * ⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ)
    {w : Fin d → ℂ} (hw : w ∈ polydisc d) :
    ‖φ w - ω‖ ^ 2 ≤ α * ((Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)).sup'
      (nonempty_filter_norm_eq_one hτ) (fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2))) *
      (1 - ‖φ w‖ ^ 2) := by
  let S := Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)
  let hne : S.Nonempty := nonempty_filter_norm_eq_one hτ
  let Mw := S.sup' hne (fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2))
  have h1 : ‖φ w - ω‖ ≤ ∑ j ∈ S, (‖w j - τ j‖ * ‖m.decomp.P j (m.v w)‖) * ‖m.decomp.P j x‖ := by
    rw [← norm_one_sub_star_mul hω, hmod w hw]
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hτj : ‖τ j‖ = 1 := (Finset.mem_filter.mp hj).2
    rw [norm_mul, norm_one_sub_star_mul hτj]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (m.decomp.P j x) (m.decomp.P j (m.v w))
    calc ‖w j - τ j‖ * ‖⟪m.decomp.P j x, m.decomp.P j (m.v w)⟫_ℂ‖
        ≤ ‖w j - τ j‖ * (‖m.decomp.P j x‖ * ‖m.decomp.P j (m.v w)‖) :=
          mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
      _ = (‖w j - τ j‖ * ‖m.decomp.P j (m.v w)‖) * ‖m.decomp.P j x‖ := by ring
  have h2 : ‖φ w - ω‖ ^ 2 ≤ (∑ j ∈ S, (‖w j - τ j‖ * ‖m.decomp.P j (m.v w)‖) ^ 2) *
      (∑ j ∈ S, ‖m.decomp.P j x‖ ^ 2) := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr h1
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq S
      (fun j ↦ ‖w j - τ j‖ * ‖m.decomp.P j (m.v w)‖) (fun j ↦ ‖m.decomp.P j x‖))
  have hx_sum : ∑ j ∈ S, ‖m.decomp.P j x‖ ^ 2 ≤ α :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
      ((m.decomp.norm_sq_eq_sum x).symm.le.trans hx_norm)
  have hv_sum : ∑ j ∈ S, (‖w j - τ j‖ * ‖m.decomp.P j (m.v w)‖) ^ 2 ≤ Mw * (1 - ‖φ w‖ ^ 2) := by
    rw [model_diag_identity m hw, Finset.mul_sum]
    have hle1 : ∑ j ∈ S, (‖w j - τ j‖ * ‖m.decomp.P j (m.v w)‖) ^ 2 ≤
        ∑ j ∈ S, Mw * ((1 - ‖w j‖ ^ 2) * ‖m.decomp.P j (m.v w)‖ ^ 2) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hwj : ‖w j‖ < 1 := mem_polydisc.mp hw j
      have hpos : 0 < 1 - ‖w j‖ ^ 2 := by nlinarith [norm_nonneg (w j)]
      have hsup : ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2) ≤ Mw :=
        Finset.le_sup' (f := fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2)) hj
      have hmul : ‖w j - τ j‖ ^ 2 ≤ Mw * (1 - ‖w j‖ ^ 2) := (div_le_iff₀ hpos).mp hsup
      rw [mul_pow]
      calc ‖w j - τ j‖ ^ 2 * ‖m.decomp.P j (m.v w)‖ ^ 2
          ≤ (Mw * (1 - ‖w j‖ ^ 2)) * ‖m.decomp.P j (m.v w)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = Mw * ((1 - ‖w j‖ ^ 2) * ‖m.decomp.P j (m.v w)‖ ^ 2) := by ring
    refine hle1.trans (Finset.sum_le_univ_sum_of_nonneg fun j ↦ ?_)
    have hMw : 0 ≤ Mw := by
      obtain ⟨j₀, hj₀⟩ := hne
      have hwj₀ : ‖w j₀‖ < 1 := mem_polydisc.mp hw j₀
      exact (div_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg (w j₀)])).trans
        (Finset.le_sup' (f := fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2)) hj₀)
    have hwj : ‖w j‖ < 1 := mem_polydisc.mp hw j
    exact mul_nonneg hMw (mul_nonneg (by nlinarith [norm_nonneg (w j)]) (sq_nonneg _))
  have h1_nn : 0 ≤ ∑ j ∈ S, (‖w j - τ j‖ * ‖m.decomp.P j (m.v w)‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_nn : 0 ≤ ∑ j ∈ S, ‖m.decomp.P j x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hα_nn : 0 ≤ α := h2_nn.trans hx_sum
  calc ‖φ w - ω‖ ^ 2
      ≤ (∑ j ∈ S, (‖w j - τ j‖ * ‖m.decomp.P j (m.v w)‖) ^ 2) *
          (∑ j ∈ S, ‖m.decomp.P j x‖ ^ 2) := h2
    _ ≤ (Mw * (1 - ‖φ w‖ ^ 2)) * α := mul_le_mul hv_sum hx_sum h2_nn (h1_nn.trans hv_sum)
    _ = α * Mw * (1 - ‖φ w‖ ^ 2) := by ring

/-- **Theorem 3.2 (`\label{theorem4.9generalized}`, multiplicative form).** If `φ ∈ SA_d`,
`τ ∈ ∂𝔻^d`, and `juliaQuotient φ (z n) → α` along a sequence `z n ∈ 𝔻^d` converging to `τ`, then
there exists `ω ∈ ℂ` with `‖ω‖ = 1` such that for all `w ∈ 𝔻^d`,
`‖φ w - ω‖ ^ 2 ≤ α * max_{‖τ j‖ = 1} (‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2)) * (1 - ‖φ w‖ ^ 2)`. -/
theorem julia_inequality_mul_polydisc (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {z : ℕ → Fin d → ℂ} {α : ℝ}
    (hz_pol : ∀ n, z n ∈ polydisc d) (hz_lim : Tendsto z atTop (𝓝 τ))
    (hJ_lim : Tendsto (fun n ↦ juliaQuotient φ (z n)) atTop (𝓝 α)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ w ∈ polydisc d,
      ‖φ w - ω‖ ^ 2 ≤ α * ((Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)).sup'
        (nonempty_filter_norm_eq_one hτ) (fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2))) *
        (1 - ‖φ w‖ ^ 2) := by
  obtain ⟨L, _, _, _, hsep, ⟨m⟩⟩ :=
    hφ.exists_separable_polydiscAglerDecomp (pos_of_mem_polydiscBoundary hτ)
  obtain ⟨C, hC⟩ := hJ_lim.bddAbove_range
  have hB : IsBPoint φ τ :=
    isBPoint_iff.mpr ⟨m.isSchurOn, hτ, z, C, hz_pol, hz_lim, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨x, hx, hx_norm⟩ := exists_mem_modelClusterSet_norm_sq_le_of_seq m hτ hz_pol hz_lim hJ_lim
  obtain ⟨ω, ⟨hω1, hmod⟩, _⟩ := exists_unique_unimodular_modelClusterSet_eq m hB
  exact ⟨ω, hω1, fun w hw ↦ julia_inequality_mul_of_model m hτ hω1 hx_norm (hmod x hx) hw⟩

/-- **Theorem 3.2 (`\label{theorem4.9generalized}`, Julia inequality on the polydisc).** Under the
hypotheses of `julia_inequality_mul_polydisc`, there exists `ω ∈ ℂ` with `‖ω‖ = 1` such that for
every `w ∈ 𝔻^d`, `‖φ w‖ = 1 → φ w = ω` and
`‖φ w - ω‖ ^ 2 / (1 - ‖φ w‖ ^ 2) ≤ α * max_{‖τ j‖ = 1} (‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2))`. -/
theorem julia_inequality_polydisc (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {z : ℕ → Fin d → ℂ} {α : ℝ}
    (hz_pol : ∀ n, z n ∈ polydisc d) (hz_lim : Tendsto z atTop (𝓝 τ))
    (hJ_lim : Tendsto (fun n ↦ juliaQuotient φ (z n)) atTop (𝓝 α)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ w ∈ polydisc d,
      (‖φ w‖ = 1 → φ w = ω) ∧
      ‖φ w - ω‖ ^ 2 / (1 - ‖φ w‖ ^ 2) ≤
        α * ((Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)).sup'
          (nonempty_filter_norm_eq_one hτ) (fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2))) := by
  obtain ⟨ω, hω1, hmul⟩ := julia_inequality_mul_polydisc hφ hτ hz_pol hz_lim hJ_lim
  have hα0 : 0 ≤ α := ge_of_tendsto' hJ_lim fun n ↦ juliaQuotient_nonneg hφ.isSchurOn_polydisc
    (hz_pol n)
  refine ⟨ω, hω1, fun w hw ↦ ?_⟩
  have hmw := hmul w hw
  have h1 : ‖φ w‖ = 1 → φ w = ω := fun heq ↦ by
    rw [heq, one_pow, sub_self, mul_zero] at hmw
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hmw (sq_nonneg _))))
  refine ⟨h1, ?_⟩
  rcases (hφ.isSchurOn_polydisc.norm_le_one hw).lt_or_eq with hlt | heq
  · exact (div_le_iff₀ (by nlinarith [norm_nonneg (φ w)])).mpr hmw
  · rw [heq, one_pow, sub_self, div_zero]
    obtain ⟨j₀, hj₀⟩ := nonempty_filter_norm_eq_one hτ
    have hwj₀ : ‖w j₀‖ < 1 := mem_polydisc.mp hw j₀
    have hsup0 : 0 ≤ (Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)).sup'
        (nonempty_filter_norm_eq_one hτ) (fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2)) :=
      (div_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg (w j₀)])).trans
        (Finset.le_sup' (f := fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2)) hj₀)
    exact mul_nonneg hα0 hsup0

end Theorem32

/-! ### Proposition 3.3 and Proposition 3.4 -/

section Proposition33And34
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {M : Type v}
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

private lemma norm_one_sub_star_omega_phi_le {m : PolydiscAglerDecomp φ M}
    {τ : Fin d → ℂ} {x : M} {ω : ℂ}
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
    rw [norm_mul, norm_one_sub_star_mul hτj]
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

/-- **Proposition 3.3.** For any separable Agler model `m` of `φ`, any
`B`-point `τ ∈ ∂𝔻^d` with `juliaLiminf φ τ = α`, and any set `S ⊆ 𝔻^d` satisfying
`‖w - τ‖ ≤ c * (1 - ‖w‖)` (`c > 0`), we have `‖m.v w‖ ≤ 2 * c * √α` for all `w ∈ S`. -/
theorem norm_model_le_on_ntApproach [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {α c : ℝ}
    (hα : juliaLiminf φ τ = (α : EReal)) {S : Set (Fin d → ℂ)}
    (hsub : S ⊆ polydisc d) (hc : 0 < c) (hS : ∀ w ∈ S, ‖w - τ‖ ≤ c * (1 - ‖w‖))
    {w : Fin d → ℂ} (hw : w ∈ S) : ‖m.v w‖ ≤ 2 * c * Real.sqrt α := by
  have hB : IsBPoint φ τ := isCarapoint_iff_isBPoint.mp
    (isCarapoint_iff.mpr ⟨m.isSchurOn, hτ, hα.symm ▸ EReal.coe_lt_top α⟩)
  obtain ⟨x, hx, hx_norm⟩ := exists_mem_modelClusterSet_norm_sq_le m hτ hα
  obtain ⟨ω, ⟨hω1, hmod⟩, _⟩ := exists_unique_unimodular_modelClusterSet_eq m hB
  have hw_pol : w ∈ polydisc d := hsub hw
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc hw_pol)
  have h1w_le : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1φ : 1 - ‖φ w‖ ^ 2 ≤ 2 * ‖1 - star ω * φ w‖ := by
    have htri : 1 - ‖φ w‖ ≤ ‖1 - star ω * φ w‖ := by
      rw [norm_one_sub_star_mul hω1, norm_sub_rev]
      have h := norm_sub_norm_le ω (φ w); rwa [hω1] at h
    have hφ1 : ‖φ w‖ ≤ 1 := m.isSchurOn.norm_le_one hw_pol
    nlinarith [norm_nonneg (φ w)]
  have hx_le : ‖x‖ ≤ Real.sqrt α := Real.le_sqrt_of_sq_le hx_norm
  have hsq : (1 - ‖w‖) * ‖m.v w‖ ^ 2 ≤ (1 - ‖w‖) * (2 * c * Real.sqrt α * ‖m.v w‖) :=
    calc (1 - ‖w‖) * ‖m.v w‖ ^ 2
        ≤ (1 - ‖w‖ ^ 2) * ‖m.v w‖ ^ 2 := mul_le_mul_of_nonneg_right h1w_le (sq_nonneg _)
      _ ≤ 1 - ‖φ w‖ ^ 2 := one_sub_norm_sq_mul_model_sq_le m hw_pol
      _ ≤ 2 * ‖1 - star ω * φ w‖ := h1φ
      _ ≤ 2 * (‖w - τ‖ * ‖x‖ * ‖m.v w‖) :=
          mul_le_mul_of_nonneg_left (norm_one_sub_star_omega_phi_le (hmod x hx) hw_pol) zero_le_two
      _ ≤ 2 * (c * (1 - ‖w‖) * Real.sqrt α * ‖m.v w‖) := by
          have hstep1 : ‖w - τ‖ * ‖x‖ ≤ c * (1 - ‖w‖) * Real.sqrt α :=
            mul_le_mul (hS w hw) hx_le (norm_nonneg x) (mul_nonneg hc.le h1w.le)
          nlinarith [norm_nonneg (m.v w)]
      _ = (1 - ‖w‖) * (2 * c * Real.sqrt α * ‖m.v w‖) := by ring
  have hsq' : ‖m.v w‖ ^ 2 ≤ 2 * c * Real.sqrt α * ‖m.v w‖ := le_of_mul_le_mul_left hsq h1w
  by_cases hv : ‖m.v w‖ = 0
  · rw [hv]; positivity
  · have hvpos : 0 < ‖m.v w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    nlinarith

/-- **Corollary to Proposition 3.3.** Every `B`-point of `φ` is a `B`-point of every separable
Agler model `m` of `φ`. -/
theorem isBPointOfModel_of_isBPoint [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hB : IsBPoint φ τ) : IsBPointOfModel m τ := by
  have hτ : τ ∈ polydiscBoundary d := (isBPoint_iff.mp hB).2.1
  obtain ⟨α, _, _, hα, _, _, _⟩ := (isCarapoint_iff_isBPoint.mpr hB).exists_seq_tendsto_juliaLiminf
  refine isBPointOfModel_iff.mpr ⟨hτ, fun S hS ↦ ?_⟩
  obtain ⟨hsub, _, c, hc, hbd⟩ := isNTApproach_iff.mp hS
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * c * Real.sqrt α, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact norm_model_le_on_ntApproach m hτ hα hsub hc hbd hw

/-- The unique unimodular scalar `ω` from Proposition 3.1(3) is the non-tangential limit of `φ`
at `τ`. -/
theorem hasNTLimit_of_modelClusterSet_eq [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    {τ : Fin d → ℂ} (hB : IsBPoint φ τ) {ω : ℂ} (hω1 : ‖ω‖ = 1)
    (hmod : ∀ x ∈ modelClusterSet m τ, ∀ z ∈ polydisc d,
      1 - star ω * φ z = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
        (1 - star (τ j) * z j) * ⟪m.decomp.P j x, m.decomp.P j (m.v z)⟫_ℂ) :
    HasNTLimit φ τ ω := by
  have hτ : τ ∈ polydiscBoundary d := (isBPoint_iff.mp hB).2.1
  obtain ⟨α, _, hα0, hα, _, _, _⟩ :=
    (isCarapoint_iff_isBPoint.mpr hB).exists_seq_tendsto_juliaLiminf
  obtain ⟨x, hx, hx_norm⟩ := exists_mem_modelClusterSet_norm_sq_le m hτ hα
  have hx_le : ‖x‖ ≤ Real.sqrt α := Real.le_sqrt_of_sq_le hx_norm
  refine hasNTLimit_iff.mpr fun S hS ↦ ?_
  obtain ⟨hsub, _, c, hc, hbd⟩ := isNTApproach_iff.mp hS
  have hnorm_zero : Tendsto (fun w : Fin d → ℂ ↦ ‖φ w - ω‖) (𝓝[S] τ) (𝓝 0) := by
    have hupper : Tendsto (fun w : Fin d → ℂ ↦ 2 * c * α * ‖w - τ‖) (𝓝[S] τ) (𝓝 0) := by
      have hwt : Tendsto (fun w : Fin d → ℂ ↦ ‖w - τ‖) (𝓝[S] τ) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 τ).mono_left nhdsWithin_le_nhds).sub
          (tendsto_const_nhds (x := τ))).norm
      simpa using hwt.const_mul (2 * c * α)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hv : ‖m.v w‖ ≤ 2 * c * Real.sqrt α :=
      norm_model_le_on_ntApproach m hτ hα hsub hc hbd hw
    calc ‖φ w - ω‖ = ‖1 - star ω * φ w‖ := (norm_one_sub_star_mul hω1).symm
      _ ≤ ‖w - τ‖ * ‖x‖ * ‖m.v w‖ := norm_one_sub_star_omega_phi_le (hmod x hx) (hsub hw)
      _ ≤ ‖w - τ‖ * Real.sqrt α * (2 * c * Real.sqrt α) := by
          have h1 : ‖w - τ‖ * ‖x‖ ≤ ‖w - τ‖ * Real.sqrt α :=
            mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
          exact mul_le_mul h1 hv (norm_nonneg _) (by positivity)
      _ = 2 * c * (Real.sqrt α * Real.sqrt α) * ‖w - τ‖ := by ring
      _ = 2 * c * α * ‖w - τ‖ := by rw [Real.mul_self_sqrt hα0]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero

/-- **Proposition 3.4.** If `φ ∈ SA_d` and `τ ∈ ∂𝔻^d` is a `B`-point
for `φ`, then `φ` has a unimodular non-tangential limit `ω` at `τ`. -/
theorem exists_ntLimit_of_isBPoint (hφ : IsSchurAgler.{u} φ) {τ : Fin d → ℂ}
    (hB : IsBPoint φ τ) : ∃ ω : ℂ, ‖ω‖ = 1 ∧ HasNTLimit φ τ ω := by
  obtain ⟨L, _, _, _, hsep, ⟨m⟩⟩ :=
    hφ.exists_separable_polydiscAglerDecomp (pos_of_mem_polydiscBoundary (isBPoint_iff.mp hB).2.1)
  obtain ⟨ω, ⟨hω1, hmod⟩, _⟩ := exists_unique_unimodular_modelClusterSet_eq m hB
  exact ⟨ω, hω1, hasNTLimit_of_modelClusterSet_eq m hB hω1 hmod⟩

end Proposition33And34

/-! ### Definition 3.5: Horocycles and Horospheres -/

section Horocycles
variable {d : ℕ}

/-- **Horocycle** `E(τ, R)` in `𝔻` (Definition 3.5). -/
def horocycle (τ : ℂ) (R : ℝ) : Set ℂ :=
  if ‖τ‖ = 1 then {w ∈ ball (0 : ℂ) 1 | ‖w - τ‖ ^ 2 / (1 - ‖w‖ ^ 2) < R} else ball (0 : ℂ) 1

/-- Evaluation of `horocycle τ R` when `‖τ‖ = 1`. -/
theorem horocycle_of_norm_eq_one {τ : ℂ} (hτ : ‖τ‖ = 1) (R : ℝ) :
    horocycle τ R = {w ∈ ball (0 : ℂ) 1 | ‖w - τ‖ ^ 2 / (1 - ‖w‖ ^ 2) < R} := by
  dsimp only [horocycle]; exact ite_eq_left_iff.mpr fun h ↦ (h hτ).elim

/-- Evaluation of `horocycle τ R` when `‖τ‖ ≠ 1`. -/
theorem horocycle_of_norm_ne_one {τ : ℂ} (hτ : ‖τ‖ ≠ 1) (R : ℝ) :
    horocycle τ R = ball (0 : ℂ) 1 := by
  dsimp only [horocycle]; exact ite_eq_right_iff.mpr fun h ↦ (hτ h).elim

/-- Membership in `horocycle τ R` when `‖τ‖ = 1`. -/
theorem mem_horocycle_of_norm_eq_one {τ w : ℂ} {R : ℝ} (hτ : ‖τ‖ = 1) :
    w ∈ horocycle τ R ↔ ‖w‖ < 1 ∧ ‖w - τ‖ ^ 2 / (1 - ‖w‖ ^ 2) < R := by
  rw [horocycle_of_norm_eq_one hτ]; simp

/-- Membership in `horocycle τ R` when `‖τ‖ < 1`. -/
@[simp] theorem mem_horocycle_of_norm_lt_one {τ w : ℂ} {R : ℝ} (hτ : ‖τ‖ < 1) :
    w ∈ horocycle τ R ↔ ‖w‖ < 1 := by
  rw [horocycle_of_norm_ne_one hτ.ne]; simp

/-- Every horocycle is contained in the open unit disc `ball 0 1`. -/
theorem horocycle_subset_ball (τ : ℂ) (R : ℝ) : horocycle τ R ⊆ ball (0 : ℂ) 1 := by
  dsimp only [horocycle]; split_ifs
  · exact fun _ h ↦ h.1
  · exact Subset.rfl

/-- **Horosphere** `E(τ, R) = E(τ₁, R) × ⋯ × E(τ_d, R)` in `𝔻^d` (Definition 3.5). -/
def horosphere {d : ℕ} (τ : Fin d → ℂ) (R : ℝ) : Set (Fin d → ℂ) :=
  {w : Fin d → ℂ | ∀ j, w j ∈ horocycle (τ j) R}

/-- Membership characterization of `horosphere`. -/
theorem mem_horosphere {τ w : Fin d → ℂ} {R : ℝ} :
    w ∈ horosphere τ R ↔ ∀ j, w j ∈ horocycle (τ j) R := Iff.rfl

/-- Every horosphere is contained in `polydisc d`. -/
theorem horosphere_subset_polydisc (τ : Fin d → ℂ) (R : ℝ) : horosphere τ R ⊆ polydisc d :=
  fun _ hw ↦ mem_polydisc.mpr fun j ↦
    mem_ball_zero_iff.mp (horocycle_subset_ball (τ j) R (mem_horosphere.mp hw j))

/-- **Equation `\label{horocycleequaltoadisc}`.** For `‖τ‖ = 1` and `R > 0`, the horocycle
`E(τ, R)` is the Euclidean disc `ball (τ / (R + 1)) (R / (R + 1))`. -/
theorem horocycle_eq_ball {τ : ℂ} (hτ : ‖τ‖ = 1) {R : ℝ} (hR : 0 < R) :
    horocycle τ R = ball (τ / ((R + 1 : ℝ) : ℂ)) (R / (R + 1)) := by
  have hR1 : 0 < R + 1 := by linarith
  have hR1c : ((R + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR1.ne'
  have hid : ∀ w : ℂ, ‖((R + 1 : ℝ) : ℂ) * w - τ‖ ^ 2 - R ^ 2 =
      (R + 1) * (‖w - τ‖ ^ 2 - R * (1 - ‖w‖ ^ 2)) := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hτ, one_pow]
    have hre : (((R + 1 : ℝ) : ℂ) * w * (starRingEnd ℂ) τ).re =
        (R + 1) * (w * (starRingEnd ℂ) τ).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [hre]; ring
  have hnorm_scale : ∀ w : ℂ,
      ‖w - τ / ((R + 1 : ℝ) : ℂ)‖ = ‖((R + 1 : ℝ) : ℂ) * w - τ‖ / (R + 1) := fun w ↦ by
    rw [show w - τ / ((R + 1 : ℝ) : ℂ) = (((R + 1 : ℝ) : ℂ) * w - τ) / ((R + 1 : ℝ) : ℂ) by
        field_simp [hR1c],
      norm_div, Complex.norm_real, Real.norm_of_nonneg hR1.le]
  ext w
  rw [mem_horocycle_of_norm_eq_one hτ, mem_ball, dist_eq_norm, hnorm_scale]
  constructor
  · rintro ⟨hw1, hlt⟩
    have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hlt' : ‖w - τ‖ ^ 2 < R * (1 - ‖w‖ ^ 2) := (div_lt_iff₀ hpos).mp hlt
    have hsq : ‖((R + 1 : ℝ) : ℂ) * w - τ‖ ^ 2 < R ^ 2 := by nlinarith [hid w]
    have hlt2 : ‖((R + 1 : ℝ) : ℂ) * w - τ‖ < R :=
      (sq_lt_sq₀ (norm_nonneg _) hR.le).mp hsq
    exact div_lt_div_of_pos_right hlt2 hR1
  · intro hball
    have hlt2 : ‖((R + 1 : ℝ) : ℂ) * w - τ‖ < R := (div_lt_div_iff_of_pos_right hR1).mp hball
    have hw1 : ‖w‖ < 1 := by
      have htri : ‖w‖ ≤ ‖τ / ((R + 1 : ℝ) : ℂ)‖ + ‖w - τ / ((R + 1 : ℝ) : ℂ)‖ :=
        norm_le_insert' w (τ / ((R + 1 : ℝ) : ℂ))
      have hc : ‖τ / ((R + 1 : ℝ) : ℂ)‖ = 1 / (R + 1) := by
        rw [norm_div, hτ, Complex.norm_real, Real.norm_of_nonneg hR1.le]
      rw [hnorm_scale, hc] at htri
      have hsum : R / (R + 1) + 1 / (R + 1) = 1 := by field_simp [hR1.ne']
      linarith
    have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hsq : ‖((R + 1 : ℝ) : ℂ) * w - τ‖ ^ 2 < R ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hlt2
    have hlt' : ‖w - τ‖ ^ 2 < R * (1 - ‖w‖ ^ 2) := by nlinarith [hid w]
    exact ⟨hw1, (div_lt_iff₀ hpos).mpr hlt'⟩

end Horocycles

/-! ### Corollary 3.6: Horosphere Mapping & Counterexample -/

section Corollary36
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ}

/-- **Literal counterexample for Corollary 3.6 (`\label{horocyclecorollary}`,
`singularitiesSAd.tex:373-384`).** For the unimodular constant `φ ≡ 1 ∈ SA_d` (`d > 0`) and
`τ = (1, …, 1) ∈ ∂𝔻^d`, the Julia quotient vanishes identically (`α = 0`), yet for every `R > 0`
and every unimodular `ω`, `φ(horosphere τ R) = {1}` is not contained in `horocycle ω (0 * R) = ∅`.
-/
theorem horocyclecorollary_literal_counterexample (hd : 0 < d) :
    let φ : (Fin d → ℂ) → ℂ := fun _ ↦ (1 : ℂ)
    let τ : Fin d → ℂ := fun _ ↦ (1 : ℂ)
    let z : ℕ → Fin d → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) • τ
    IsSchurAgler.{u} φ ∧ τ ∈ polydiscBoundary d ∧
    (∀ n, z n ∈ polydisc d) ∧ Tendsto z atTop (𝓝 τ) ∧
    Tendsto (fun n ↦ juliaQuotient φ (z n)) atTop (𝓝 0) ∧
    ∀ ω : ℂ, ‖ω‖ = 1 → ∀ R : ℝ, 0 < R → ¬ MapsTo φ (horosphere τ R) (horocycle ω (0 * R)) := by
  intro φ τ z
  let m : PolydiscAglerDecomp φ (PiLp 2 (fun _ : Fin d ↦ ℂ)) :=
    { decomp := OrthogonalDecomp.piLp (fun _ : Fin d ↦ ℂ)
      v := fun _ ↦ 0
      differentiableOn_v := differentiableOn_const 0
      model_eq := fun _ _ _ _ ↦ by simp [φ] }
  have hτ : τ ∈ polydiscBoundary d :=
    mem_polydiscBoundary.mpr ⟨fun _ ↦ by simp [τ], ⟨0, hd⟩, by simp [τ]⟩
  obtain ⟨hz_pol, hz_lim, _⟩ := isNTSeq_iff.mp (isNTSeq_radial hτ)
  refine ⟨m.isSchurAgler, hτ, hz_pol, hz_lim, ?_, fun ω hω R hR hmaps ↦ ?_⟩
  · have hzero : (fun n ↦ juliaQuotient φ (z n)) = fun _ ↦ (0 : ℝ) := by
      ext n; simp [juliaQuotient_apply, φ]
    rw [hzero]; exact tendsto_const_nhds
  · let w : Fin d → ℂ := fun _ ↦ ((1 / (R + 1) : ℝ) : ℂ)
    have hw : w ∈ horosphere τ R := mem_horosphere.mpr fun j ↦ by
      rw [horocycle_eq_ball (by simp [τ] : ‖τ j‖ = 1) hR, mem_ball, dist_eq_norm]
      have heq : w j = τ j / ((R + 1 : ℝ) : ℂ) := by simp [w, τ]
      rw [heq, sub_self, norm_zero]
      exact div_pos hR (by linarith)
    have hmem := hmaps hw
    rw [mem_horocycle_of_norm_eq_one hω] at hmem
    simp [φ] at hmem

/-- **Corollary 3.6 (`\label{horocyclecorollary}`, sharp repair for `0 < α`).** Under the
hypotheses of Theorem 3.2 with `0 < α`, there exists `ω ∈ ℂ` (`‖ω‖ = 1`) such that
`φ(E(τ, R)) ⊆ E(ω, α R)` for every `R > 0`. -/
theorem mapsTo_horosphere_horocycle (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {z : ℕ → Fin d → ℂ} {α : ℝ}
    (hz_pol : ∀ n, z n ∈ polydisc d) (hz_lim : Tendsto z atTop (𝓝 τ))
    (hJ_lim : Tendsto (fun n ↦ juliaQuotient φ (z n)) atTop (𝓝 α)) (hα : 0 < α) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ R : ℝ, 0 < R → MapsTo φ (horosphere τ R) (horocycle ω (α * R)) := by
  obtain ⟨ω, hω1, hjulia⟩ := julia_inequality_polydisc hφ hτ hz_pol hz_lim hJ_lim
  refine ⟨ω, hω1, fun R _ w hw ↦ ?_⟩
  have hw_pol : w ∈ polydisc d := horosphere_subset_polydisc τ R hw
  have hφw1 : ‖φ w‖ < 1 :=
    norm_lt_one_of_pos_juliaQuotient_limit hφ.isSchurOn_polydisc hz_pol hJ_lim hα hw_pol
  rw [mem_horocycle_of_norm_eq_one hω1]
  refine ⟨hφw1, (hjulia w hw_pol).2.trans_lt (mul_lt_mul_of_pos_left ?_ hα)⟩
  rw [Finset.sup'_lt_iff]
  intro j hj
  exact ((mem_horocycle_of_norm_eq_one (Finset.mem_filter.mp hj).2).mp
    (mem_horosphere.mp hw j)).2

/-- **Corollary 3.6 (`\label{horocyclecorollary}`, unconditional form).** Under the hypotheses of
Theorem 3.2 (allowing `α = 0`), there exists `ω ∈ ℂ` (`‖ω‖ = 1`) such that
`φ(E(τ, R)) ⊆ {ω} ∪ E(ω, α R)` for every `R > 0`. -/
theorem mapsTo_horosphere_insert_horocycle (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {z : ℕ → Fin d → ℂ} {α : ℝ}
    (hz_pol : ∀ n, z n ∈ polydisc d) (hz_lim : Tendsto z atTop (𝓝 τ))
    (hJ_lim : Tendsto (fun n ↦ juliaQuotient φ (z n)) atTop (𝓝 α)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      ∀ R : ℝ, 0 < R → MapsTo φ (horosphere τ R) (insert ω (horocycle ω (α * R))) := by
  have hα0 : 0 ≤ α := ge_of_tendsto' hJ_lim fun n ↦ juliaQuotient_nonneg hφ.isSchurOn_polydisc
    (hz_pol n)
  rcases hα0.lt_or_eq with hpos | hzero
  · obtain ⟨ω, hω1, hmaps⟩ := mapsTo_horosphere_horocycle hφ hτ hz_pol hz_lim hJ_lim hpos
    exact ⟨ω, hω1, fun R hR w hw ↦ Or.inr (hmaps R hR hw)⟩
  · obtain ⟨ω, hω1, hmul⟩ := julia_inequality_mul_polydisc hφ hτ hz_pol hz_lim hJ_lim
    refine ⟨ω, hω1, fun R _ w hw ↦ Or.inl ?_⟩
    have hmw := hmul w (horosphere_subset_polydisc τ R hw)
    rw [← hzero, zero_mul, zero_mul] at hmw
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hmw (sq_nonneg _))))

end Corollary36

/-! ### Corollary 3.7: Radial Test and Limit Equality -/

section Corollary37
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ}

/-- **Corollary 3.7 (`\label{coro4.14cara}`, equivalences).** For `φ ∈ SA_d` and `τ ∈ ∂𝔻^d`,
being a `B`-point is equivalent to boundedness of the Julia quotient on the open radius
`{r • τ | r ∈ (0, 1)}`, and to boundedness on every non-tangential approach set at `τ`. -/
theorem isBPoint_tfae (hφ : IsSchurAgler.{u} φ) {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) :
    List.TFAE [
      IsBPoint φ τ,
      ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, juliaQuotient φ ((r : ℂ) • τ) ≤ M,
      ∀ S : Set (Fin d → ℂ), IsNTApproach S τ → ∃ M : ℝ, ∀ w ∈ S, juliaQuotient φ w ≤ M
    ] := by
  tfae_have 3 → 2 := fun h3 ↦ by
    obtain ⟨M, hM⟩ := h3 _ (isNTApproach_radial hτ)
    exact ⟨M, fun r hr ↦ hM _ ⟨r, hr, rfl⟩⟩
  tfae_have 2 → 1 := fun ⟨M, hM⟩ ↦ by
    obtain ⟨hz_pol, hz_lim, _⟩ := isNTSeq_iff.mp (isNTSeq_radial hτ)
    refine isBPoint_iff.mpr ⟨hφ.isSchurOn_polydisc, hτ, _, M, hz_pol, hz_lim, fun n ↦ hM _ ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith [one_div_pos.mpr hpos]⟩
  tfae_have 1 → 3 := fun hB S hS ↦ by
    obtain ⟨hsub, _, c, hc, hbd⟩ := isNTApproach_iff.mp hS
    obtain ⟨α, z, hα0, _, hz_pol, hz_lim, hJ_lim⟩ :=
      (isCarapoint_iff_isBPoint.mpr hB).exists_seq_tendsto_juliaLiminf
    obtain ⟨ω, hω1, hmul⟩ := julia_inequality_mul_polydisc hφ hτ hz_pol hz_lim hJ_lim
    refine ⟨2 * α * c ^ 2, fun w hw ↦ ?_⟩
    have hw_pol : w ∈ polydisc d := hsub hw
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc hw_pol)
    have h1φ_nn : 0 ≤ 1 - ‖φ w‖ := sub_nonneg.mpr (hφ.isSchurOn_polydisc.norm_le_one hw_pol)
    have hsup_le : (Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)).sup'
        (nonempty_filter_norm_eq_one hτ) (fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2)) ≤
        c ^ 2 * (1 - ‖w‖) := by
      rw [Finset.sup'_le_iff]
      intro j _
      have hwj : ‖w j‖ < 1 := mem_polydisc.mp hw_pol j
      have h1wj : 0 < 1 - ‖w j‖ ^ 2 := by nlinarith [norm_nonneg (w j)]
      rw [div_le_iff₀ h1wj]
      have hcoord : ‖w j - τ j‖ ≤ c * (1 - ‖w‖) :=
        (norm_le_pi_norm (w - τ) j).trans (hbd w hw)
      have hsq : ‖w j - τ j‖ ^ 2 ≤ c ^ 2 * (1 - ‖w‖) ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le h1w.le)).mpr hcoord
      have hden : 1 - ‖w‖ ≤ 1 - ‖w j‖ ^ 2 := by
        have hle : ‖w j‖ ≤ ‖w‖ := norm_le_pi_norm w j
        nlinarith [norm_nonneg (w j), norm_nonneg w]
      calc ‖w j - τ j‖ ^ 2 ≤ c ^ 2 * (1 - ‖w‖) ^ 2 := hsq
        _ = c ^ 2 * (1 - ‖w‖) * (1 - ‖w‖) := by ring
        _ ≤ c ^ 2 * (1 - ‖w‖) * (1 - ‖w j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hden (mul_nonneg (sq_nonneg c) h1w.le)
    have htri : 1 - ‖φ w‖ ≤ ‖φ w - ω‖ := by
      rw [norm_sub_rev]; have h := norm_sub_norm_le ω (φ w); rwa [hω1] at h
    have h1φ_sq : 1 - ‖φ w‖ ^ 2 ≤ 2 * (1 - ‖φ w‖) := by
      have hle : ‖φ w‖ ≤ 1 := hφ.isSchurOn_polydisc.norm_le_one hw_pol
      nlinarith [norm_nonneg (φ w)]
    have hcomb : (1 - ‖φ w‖) ^ 2 ≤ (2 * α * c ^ 2 * (1 - ‖w‖)) * (1 - ‖φ w‖) :=
      calc (1 - ‖φ w‖) ^ 2 ≤ ‖φ w - ω‖ ^ 2 :=
            (sq_le_sq₀ h1φ_nn (norm_nonneg _)).mpr htri
        _ ≤ α * ((Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)).sup'
              (nonempty_filter_norm_eq_one hτ) (fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2))) *
              (1 - ‖φ w‖ ^ 2) := hmul w hw_pol
        _ ≤ α * (c ^ 2 * (1 - ‖w‖)) * (2 * (1 - ‖φ w‖)) := by
            have h1 : α * ((Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)).sup'
                (nonempty_filter_norm_eq_one hτ) (fun j ↦ ‖w j - τ j‖ ^ 2 / (1 - ‖w j‖ ^ 2))) ≤
                α * (c ^ 2 * (1 - ‖w‖)) := mul_le_mul_of_nonneg_left hsup_le hα0
            have h0 : 0 ≤ 1 - ‖φ w‖ ^ 2 := by
              nlinarith [hφ.isSchurOn_polydisc.norm_le_one hw_pol, norm_nonneg (φ w)]
            exact mul_le_mul h1 h1φ_sq h0 (by positivity)
        _ = (2 * α * c ^ 2 * (1 - ‖w‖)) * (1 - ‖φ w‖) := by ring
    rw [juliaQuotient_apply, div_le_iff₀ h1w]
    rcases h1φ_nn.eq_or_lt with hzero | hpos
    · rw [← hzero]; positivity
    · nlinarith
  tfae_finish

/-- **Corollary 3.7.** At any `B`-point `τ ∈ ∂𝔻^d` of
`φ ∈ SA_d`, the radial limit of the Julia quotient as `r → 1⁻` equals `juliaLiminf φ τ`. -/
theorem tendsto_juliaQuotient_radial_eq_juliaLiminf (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hB : IsBPoint φ τ) {α : ℝ} (hα : juliaLiminf φ τ = (α : EReal)) :
    Tendsto (fun r : ℝ ↦ juliaQuotient φ ((r : ℂ) • τ)) (𝓝[<] 1) (𝓝 α) := by
  have hτ : τ ∈ polydiscBoundary d := (isBPoint_iff.mp hB).2.1
  obtain ⟨α', z, hα'0, hα', hz_pol, hz_lim, hJ_lim⟩ :=
    (isCarapoint_iff_isBPoint.mpr hB).exists_seq_tendsto_juliaLiminf
  have heq : α' = α := EReal.coe_injective (hα'.symm.trans hα)
  subst heq
  obtain ⟨ω, hω1, hmul⟩ := julia_inequality_mul_polydisc hφ hτ hz_pol hz_lim hJ_lim
  have hrad_lim : Tendsto (fun r : ℝ ↦ (r : ℂ) • τ) (𝓝[<] (1 : ℝ)) (𝓝[polydisc d] τ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).smul_const τ
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact smul_mem_polydisc_of_mem_polydiscBoundary hτ hr.1.le hr.2
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt : (a : EReal) < juliaLiminf φ τ := by rw [hα]; exact_mod_cast ha
    have hev := hrad_lim.eventually (eventually_lt_of_lt_juliaLiminf hlt)
    exact hev.mono fun r hr ↦ by exact_mod_cast hr
  · have hupper : Tendsto (fun r : ℝ ↦ 2 * α' / (1 + r)) (𝓝[<] (1 : ℝ)) (𝓝 α') := by
      have hden : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] (1 : ℝ)) (𝓝 (1 + 1)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id (x := 𝓝 (1 : ℝ)).mono_left
          nhdsWithin_le_nhds)
      have hdiv := (tendsto_const_nhds (x := 2 * α')).div hden (by norm_num : (1 : ℝ) + 1 ≠ 0)
      have hval : 2 * α' / (1 + 1) = α' := by ring
      simpa [Pi.div_def, hval] using hdiv
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hupper.eventually (Iio_mem_nhds hb)] with r hr hlt
    have hw_pol : (r : ℂ) • τ ∈ polydisc d :=
      smul_mem_polydisc_of_mem_polydiscBoundary hτ hr.1.le hr.2
    have hnorm_w : ‖(r : ℂ) • τ‖ = r := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        norm_eq_one_of_mem_polydiscBoundary hτ, mul_one]
    have hsup : (Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1)).sup'
        (nonempty_filter_norm_eq_one hτ)
        (fun j ↦ ‖((r : ℂ) • τ) j - τ j‖ ^ 2 / (1 - ‖((r : ℂ) • τ) j‖ ^ 2)) =
        (1 - r) / (1 + r) := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ (le_of_eq ?_)) ?_
      · have hτj : ‖τ j‖ = 1 := (Finset.mem_filter.mp hj).2
        have h1 : ‖((r : ℂ) • τ) j‖ = r := by
          simp [Pi.smul_apply, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hτj]
        have h2 : ‖((r : ℂ) • τ) j - τ j‖ = 1 - r := by
          rw [Pi.smul_apply, smul_eq_mul,
            show (r : ℂ) * τ j - τ j = -(((1 - r : ℝ) : ℂ) * τ j) by push_cast; ring,
            norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.2]),
            hτj, mul_one]
        rw [h1, h2]
        have h1r : 1 - r ≠ 0 := by linarith [hr.2]
        have h1rp : 1 + r ≠ 0 := by linarith [hr.1]
        have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
        rw [hfac]; field_simp [h1r, h1rp]
      · obtain ⟨j₀, hj₀⟩ := nonempty_filter_norm_eq_one hτ
        have hτj : ‖τ j₀‖ = 1 := (Finset.mem_filter.mp hj₀).2
        have h1 : ‖((r : ℂ) • τ) j₀‖ = r := by
          simp [Pi.smul_apply, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hτj]
        have h2 : ‖((r : ℂ) • τ) j₀ - τ j₀‖ = 1 - r := by
          rw [Pi.smul_apply, smul_eq_mul,
            show (r : ℂ) * τ j₀ - τ j₀ = -(((1 - r : ℝ) : ℂ) * τ j₀) by push_cast; ring,
            norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.2]),
            hτj, mul_one]
        have heq0 : ‖((r : ℂ) • τ) j₀ - τ j₀‖ ^ 2 / (1 - ‖((r : ℂ) • τ) j₀‖ ^ 2) =
            (1 - r) / (1 + r) := by
          rw [h1, h2]
          have h1r : 1 - r ≠ 0 := by linarith [hr.2]
          have h1rp : 1 + r ≠ 0 := by linarith [hr.1]
          have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
          rw [hfac]; field_simp [h1r, h1rp]
        exact heq0 ▸ Finset.le_sup'
          (f := fun j ↦ ‖((r : ℂ) • τ) j - τ j‖ ^ 2 / (1 - ‖((r : ℂ) • τ) j‖ ^ 2)) hj₀
    have hmw := hmul ((r : ℂ) • τ) hw_pol
    rw [hsup] at hmw
    have h1φ_nn : 0 ≤ 1 - ‖φ ((r : ℂ) • τ)‖ :=
      sub_nonneg.mpr (hφ.isSchurOn_polydisc.norm_le_one hw_pol)
    have htri : 1 - ‖φ ((r : ℂ) • τ)‖ ≤ ‖φ ((r : ℂ) • τ) - ω‖ := by
      rw [norm_sub_rev]; have h := norm_sub_norm_le ω (φ ((r : ℂ) • τ)); rwa [hω1] at h
    have h1φ_sq : 1 - ‖φ ((r : ℂ) • τ)‖ ^ 2 ≤ 2 * (1 - ‖φ ((r : ℂ) • τ)‖) := by
      have hle : ‖φ ((r : ℂ) • τ)‖ ≤ 1 := hφ.isSchurOn_polydisc.norm_le_one hw_pol
      nlinarith [norm_nonneg (φ ((r : ℂ) • τ))]
    have hcomb : (1 - ‖φ ((r : ℂ) • τ)‖) ^ 2 ≤
        (2 * α' / (1 + r) * (1 - r)) * (1 - ‖φ ((r : ℂ) • τ)‖) :=
      calc (1 - ‖φ ((r : ℂ) • τ)‖) ^ 2 ≤ ‖φ ((r : ℂ) • τ) - ω‖ ^ 2 :=
            (sq_le_sq₀ h1φ_nn (norm_nonneg _)).mpr htri
        _ ≤ α' * ((1 - r) / (1 + r)) * (1 - ‖φ ((r : ℂ) • τ)‖ ^ 2) := hmw
        _ ≤ α' * ((1 - r) / (1 + r)) * (2 * (1 - ‖φ ((r : ℂ) • τ)‖)) :=
            mul_le_mul_of_nonneg_left h1φ_sq
              (mul_nonneg hα'0 (div_nonneg (by linarith [hr.2]) (by linarith [hr.1])))
        _ = (2 * α' / (1 + r) * (1 - r)) * (1 - ‖φ ((r : ℂ) • τ)‖) := by ring
    have hJ_le : juliaQuotient φ ((r : ℂ) • τ) ≤ 2 * α' / (1 + r) := by
      rw [juliaQuotient_apply, hnorm_w, div_le_iff₀ (sub_pos.mpr hr.2)]
      rcases h1φ_nn.eq_or_lt with hzero | hpos
      · rw [← hzero]; exact mul_nonneg (div_nonneg (by linarith) (by linarith [hr.1]))
          (sub_nonneg.mpr hr.2.le)
      · nlinarith
    exact hJ_le.trans_lt hlt

/-- **Corollary 3.7 (`\label{equationforcorollary4.14}`, explicit radial quotient form).** At any
`B`-point `τ ∈ ∂𝔻^d` of `φ ∈ SA_d` with `juliaLiminf φ τ = α`,
`lim_{r → 1⁻} (1 - ‖φ (r • τ)‖) / (1 - r) = α`. -/
theorem tendsto_radial_quotient_eq_juliaLiminf (hφ : IsSchurAgler.{u} φ)
    {τ : Fin d → ℂ} (hB : IsBPoint φ τ) {α : ℝ} (hα : juliaLiminf φ τ = (α : EReal)) :
    Tendsto (fun r : ℝ ↦ (1 - ‖φ ((r : ℂ) • τ)‖) / (1 - r)) (𝓝[<] 1) (𝓝 α) := by
  refine (tendsto_juliaQuotient_radial_eq_juliaLiminf hφ hB hα).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [juliaQuotient_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
    norm_eq_one_of_mem_polydiscBoundary (isBPoint_iff.mp hB).2.1, mul_one]

end Corollary37

end Papers.arxiv_2508_13742

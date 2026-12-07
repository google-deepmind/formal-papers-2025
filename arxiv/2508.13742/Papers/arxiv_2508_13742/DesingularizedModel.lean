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

public import Papers.arxiv_2508_13742.BPointRealization
public import Papers.arxiv_2508_13742.DesingularizationCore

import PaperLib.Analysis.OperatorDilation.SchurAglerRealization

/-!
# Existence of Desingularized Models, Unitary Realizations, and Bidisc Comparison

Formalizes the main existence theorems and bidisc specialization of Agler--Evans--Lykova--Young,
*Boundary behavior of functions in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`),
all under standard Lean axioms:

* `isCPointOfModel_desingGeneralizedModel`: `τ ∈ 𝕋^d` is a `C`-point of `desingGeneralizedModel`.
* `\label{generalizedrealizationcorollary}`: `exists_desingularized_unitaryRealization` constructs a
  separable nontrivial Hilbert space `M`, positive partition `Y`, inner desingularized generalized
  model `(M, u, I)` with `I = desingInnerOp Y τ` extending analytically and unitarily off `τ`, and
  a unitary generalized realization `(a, β, γ, D)` with `ker (1 - D) = ⊥` and transfer formula.
* `\label{generalizedmodeltheorem}` / `\label{mainExistence-intro}`:
  `exists_desingularizedModel_of_isCarapoint`.
* `\label{case-d=2}`: `bidisc_desingModel_eq_aty` and `bidisc_exists_desingularizedModel_eq_aty`
  showing that for `d = 2` the positive partition commutes and `desingInnerOp` reduces to
  `atyInnerOp`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2508_13742

universe u

private lemma isNTSeq_comp_strictMono' {d : ℕ} {z : ℕ → Fin d → ℂ} {τ : Fin d → ℂ}
    (hz : IsNTSeq z τ) {σ : ℕ → ℕ} (hσ : StrictMono σ) : IsNTSeq (z ∘ σ) τ := by
  obtain ⟨hpol, hlim, c, hc, hbd⟩ := isNTSeq_iff.mp hz
  exact isNTSeq_iff.mpr
    ⟨fun k ↦ hpol (σ k), hlim.comp hσ.tendsto_atTop, c, hc, fun k ↦ hbd (σ k)⟩

private lemma tendsto_one_sub_D_aglerTupleOp_apply {d : ℕ} {φ : (Fin d → ℂ) → ℂ}
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp φ L) (r : PolydiscRealization m)
    {w : ℕ → Fin d → ℂ} {τ : Fin d → ℂ} {x : L}
    (hw : Tendsto w atTop (𝓝 τ)) (hv : Tendsto (fun k ↦ m.v (w k)) atTop (𝓝 x)) :
    Tendsto (fun k ↦
      ((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P (w k)) (m.v (w k)))
      atTop (𝓝 (((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P τ) x)) := by
  have hag : Continuous (fun z : Fin d → ℂ ↦ aglerTupleOp m.decomp.P z) := by
    have hfun : (fun z : Fin d → ℂ ↦ aglerTupleOp m.decomp.P z) =
        fun z ↦ ∑ j : Fin d, z j • m.decomp.P j := by
      ext z y; simp [aglerTupleOp_def]
    rw [hfun]
    suffices ∀ s : Finset (Fin d),
        Continuous (fun z : Fin d → ℂ ↦ ∑ j ∈ s, z j • m.decomp.P j) from this Finset.univ
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_apply a).smul continuous_const).add ih
  have hop : Tendsto (fun k ↦ (1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P (w k)) atTop
      (𝓝 ((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P τ)) :=
    (continuous_const.sub ((ContinuousLinearMap.compL ℂ L L L r.D).continuous.comp hag)).tendsto τ
      |>.comp hw
  set A0 := (1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P τ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k ↦
          ‖((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P (w k)) - A0‖ * ‖m.v (w k)‖ +
          ‖A0‖ * ‖m.v (w k) - x‖) atTop (𝓝 0) by
        simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hop).mul hv.norm).add
          ((tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul ‖A0‖))
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  set Ak := (1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P (w k)
  have hdecomp : Ak (m.v (w k)) - A0 x = (Ak - A0) (m.v (w k)) + A0 (m.v (w k) - x) := by
    rw [sub_apply Ak A0, map_sub]; abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add (le_opNorm _ _) (le_opNorm _ _))

/-- If `τ ∈ 𝕋^d` is a carapoint of `φ` and `r.γ ∈ (desingKer m r.D τ)ᗮ`, then `τ` is a
`C`-point of the desingularized generalized model `desingGeneralizedModel m r hτ hγ`. -/
theorem isCPointOfModel_desingGeneralizedModel {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] [SeparableSpace L]
    (m : PolydiscAglerDecomp φ L) (r : PolydiscRealization m) {τ : Fin d → ℂ}
    (hτ : τ ∈ distinguishedTorus d) (hcara : IsCarapoint φ τ)
    (hγ : r.γ ∈ (desingKer m r.D τ)ᗮ) :
    IsCPointOfModel (desingGeneralizedModel m r hτ hγ) τ := by
  let _ : CompleteSpace (desingKer m r.D τ) := completeSpace_desingKer m r.D τ
  let N := desingKer m r.D τ
  have hB : IsBPoint φ τ := isCarapoint_iff_isBPoint.mp hcara
  have hτ_bd : τ ∈ polydiscBoundary d := (isBPoint_iff.mp hB).2.1
  obtain ⟨uτ_L, ⟨huτ_eq, huτ_orth⟩, _⟩ := exists_unique_radial_limit_of_realization m r hB
  have huτ_mem : uτ_L ∈ Nᗮ := by simpa only [N, desingKer_def] using huτ_orth
  let uτ : Nᗮ := ⟨uτ_L, huτ_mem⟩
  rw [isCPointOfModel_iff]
  refine ⟨hτ_bd, uτ, hasNTLimit_iff_forall_isNTSeq.mpr fun z hz ↦ ?_⟩
  rw [desingGeneralizedModel_u]
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let σ₀ : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ prev ↦ (hfreq (prev + 1)).choose
  have hσ₀_step : ∀ k : ℕ, σ₀ k < σ₀ (k + 1) := fun k ↦
    Nat.lt_of_succ_le (hfreq (σ₀ k + 1)).choose_spec.1
  have hσ₀ : StrictMono σ₀ := strictMono_nat_of_lt_succ hσ₀_step
  have hσ₀_dist : ∀ k : ℕ, ε ≤ dist (Nᗮ.orthogonalProjectionOnto (m.v (z (σ₀ k)))) uτ := by
    intro k
    cases k with
    | zero => exact (hfreq 0).choose_spec.2
    | succ k => exact (hfreq (σ₀ k + 1)).choose_spec.2
  have hz₀ : IsNTSeq (z ∘ σ₀) τ := isNTSeq_comp_strictMono' hz hσ₀
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp <|
    (isBPointOfModel_iff.mp (isBPointOfModel_of_isBPoint m hB)).2
      (Set.range (z ∘ σ₀)) hz₀.isNTApproach_range
  obtain ⟨x, σ₁, hσ₁, _, hweak⟩ :=
    exists_subseq_weaklyConvergent_of_bounded (u := fun k ↦ m.v ((z ∘ σ₀) k))
      (fun k ↦ hC _ ⟨(z ∘ σ₀) k, ⟨k, rfl⟩, rfl⟩)
  let σ : ℕ → ℕ := σ₀ ∘ σ₁
  have hσ : StrictMono σ := hσ₀.comp hσ₁
  have hx_lim : Tendsto (fun k ↦ m.v (z (σ k))) atTop (𝓝 x) :=
    tendsto_norm_of_weak_on_ntSeq m hB (isNTSeq_comp_strictMono' hz hσ) hweak
  have hx_eq : ((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P τ) x = r.γ := by
    have hconst : (fun k ↦
        ((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp m.decomp.P (z (σ k))) (m.v (z (σ k)))) =
        fun _ ↦ r.γ := funext fun k ↦ r.one_sub_apply_v ((isNTSeq_iff.mp hz).1 (σ k))
    have happ := tendsto_one_sub_D_aglerTupleOp_apply m r
      ((isNTSeq_iff.mp hz).2.1.comp hσ.tendsto_atTop) hx_lim
    exact tendsto_nhds_unique (hconst ▸ happ) tendsto_const_nhds
  have hdiff_N : x - uτ_L ∈ N := by
    dsimp only [N]
    rw [desingKer_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hx_eq, huτ_eq,
      sub_self]
  have hproj_sub : Nᗮ.orthogonalProjectionOnto (x - uτ_L) = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (Submodule.le_orthogonal_orthogonal N hdiff_N)
  have hproj_eq : Nᗮ.orthogonalProjectionOnto x = uτ := by
    have hsub0 : Nᗮ.orthogonalProjectionOnto x - Nᗮ.orthogonalProjectionOnto uτ_L = 0 := by
      rw [← map_sub, hproj_sub]
    have hpu : Nᗮ.orthogonalProjectionOnto uτ_L = uτ :=
      Nᗮ.orthogonalProjectionOnto_mem_subspace_eq_self uτ
    exact (sub_eq_zero.mp hsub0).trans hpu
  have hproj_lim : Tendsto (fun k ↦ Nᗮ.orthogonalProjectionOnto (m.v (z (σ k)))) atTop (𝓝 uτ) :=
    hproj_eq ▸ ((Nᗮ.orthogonalProjectionOnto.continuous.tendsto x).comp hx_lim)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hproj_lim ε hε
  exact not_lt_of_ge (hσ₀_dist (σ₁ K)) (hK K le_rfl)

/-- **Existence of a desingularized unitary realization**: for any `φ ∈ SA_d` and carapoint `τ ∈
𝕋^d` of `φ`,
there exist a separable nontrivial complex
Hilbert space `M`, a positive partition of unity `Y`, an inner desingularized generalized model
`gm` with `gm.I = desingInnerOp Y τ` extending analytically and unitarily to all `ζ ∈ 𝕋^d` with
`∀ j, ζ j ≠ τ j`, and a unitary generalized realization `r` of `gm` satisfying `ker (1 - r.D) = ⊥`
and the transfer-function formula on `polydisc d`. -/
theorem exists_desingularized_unitaryRealization {d : ℕ} {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurAgler.{u} φ) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hcara : IsCarapoint φ τ) :
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M) (_ : CompleteSpace M)
      (_ : SeparableSpace M) (_ : Nontrivial M)
      (Y : Fin d → (M →L[ℂ] M)) (_ : IsPositivePartition Y)
      (gm : GeneralizedModel φ M) (r : GeneralizedUnitaryRealization gm),
      gm.I = desingInnerOp Y τ ∧
      IsDesingularizedModel gm τ ∧
      (∀ ζ ∈ distinguishedTorus d, (∀ j, ζ j ≠ τ j) →
        ExtendsAnalyticallyAt gm.I ζ ∧
        (gm.I ζ)† ∘L gm.I ζ = 1 ∧ gm.I ζ ∘L (gm.I ζ)† = 1 ∧ ‖gm.I ζ‖ = 1) ∧
      LinearMap.ker (((1 : M →L[ℂ] M) - r.D).toLinearMap) = ⊥ ∧
      ‖r.D‖ ≤ 1 ∧
      ∀ z ∈ polydisc d,
        r.γ = ((1 : M →L[ℂ] M) - r.D ∘L gm.I z) (gm.u z) ∧
        φ z = r.a + ⟪r.β, gm.I z (gm.u z)⟫_ℂ ∧
        φ z = r.a + ⟪r.β, gm.I z
          (Ring.inverse ((1 : M →L[ℂ] M) - r.D ∘L gm.I z) r.γ)⟫_ℂ := by
  have hτ_bd : τ ∈ polydiscBoundary d := (isCarapoint_iff.mp hcara).2.1
  have hd : 0 < d := pos_of_mem_polydiscBoundary hτ_bd
  have hB : IsBPoint φ τ := isCarapoint_iff_isBPoint.mp hcara
  obtain ⟨L, _, _, _, _, m, ⟨u⟩⟩ := hφ.exists_separable_unitaryRealization hd
  have hrange : u.toPolydiscRealization.γ ∈ LinearMap.range (((1 : L →L[ℂ] L) -
      u.toPolydiscRealization.D ∘L aglerTupleOp m.decomp.P τ).toLinearMap) :=
    (isBPoint_iff_mem_range_torus m u.toPolydiscRealization hτ_bd hτ).mp hB
  have hγ : u.γ ∈ (desingKer m u.D τ)ᗮ :=
    gamma_mem_desingKer_orth_of_mem_range u.toPolydiscRealization hτ hrange
  let _ : CompleteSpace (desingKer m u.toPolydiscRealization.D τ) :=
    completeSpace_desingKer m u.toPolydiscRealization.D τ
  let N := desingKer m u.toPolydiscRealization.D τ
  let db := DecompBlocks.canonical m.decomp N
  let Y₀ : Fin d → (Nᗮ →L[ℂ] Nᗮ) := db.Y
  have hY₀ : IsPositivePartition Y₀ := db.isPositivePartition_Y
  let gm₀ := desingGeneralizedModel m u.toPolydiscRealization hτ hγ
  let r₀ := desingUnitaryRealization m u hτ hγ
  have hI₀ : gm₀.I = desingInnerOp Y₀ τ :=
    desingGeneralizedModel_I m u.toPolydiscRealization hτ hγ
  have hC₀ : IsCPointOfModel gm₀ τ :=
    isCPointOfModel_desingGeneralizedModel m u.toPolydiscRealization hτ hcara hγ
  have hker₀ : LinearMap.ker (((1 : Nᗮ →L[ℂ] Nᗮ) - r₀.D).toLinearMap) = ⊥ := by
    rw [desingUnitaryRealization_D]
    exact ker_one_sub_desingStateOp_eq_bot u.toPolydiscRealization hτ
  let M := WithLp 2 (Nᗮ × ℂ)
  have hM_nontriv : Nontrivial M :=
    ⟨⟨WithLp.toLp 2 (0, (0 : ℂ)), WithLp.toLp 2 (0, (1 : ℂ)), fun h ↦ by
      have h1 := congrArg (fun p : M ↦ p.snd) h
      simp at h1⟩⟩
  let Y := padPartition hd Y₀
  have hY : IsPositivePartition Y := isPositivePartition_padPartition hd hY₀
  let gm := padGeneralizedModel hd gm₀ Y₀ hY₀ hτ hI₀
  let r := padGeneralizedUnitaryRealization hd r₀ Y₀ hY₀ hτ hI₀
  have hI : gm.I = desingInnerOp Y τ := padGeneralizedModel_I hd gm₀ Y₀ hY₀ hτ hI₀
  have hdesing : IsDesingularizedModel gm τ := by
    rw [isDesingularizedModel_iff]
    refine ⟨isCPointOfModel_padGeneralizedModel hd hY₀ hτ hI₀ hC₀, ?_, ?_, ?_⟩
    · rw [hI]; exact isOpCarapoint_desingInnerOp hY hτ
    · rw [hI]; exact hasNTLimit_desingInnerOp_one hY hτ
    · rw [GeneralizedModel.isInner_iff, hI]; exact isOperatorInner_desingInnerOp hY hτ
  have hker : LinearMap.ker (((1 : M →L[ℂ] M) - r.D).toLinearMap) = ⊥ := by
    dsimp only [r]
    rw [padGeneralizedUnitaryRealization_D]
    exact ker_one_sub_padOp_neg_one_eq_bot hker₀
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, hM_nontriv,
    Y, hY, gm, r, hI, hdesing, fun ζ hζ hne ↦ ?_, hker,
    by simpa using r.toGeneralizedRealization.norm_D_le_one, fun z hz ↦ ?_⟩
  · rw [hI]
    exact ⟨extendsAnalyticallyAt_desingInnerOp_of_ne hY hτ hζ hne,
      adjoint_comp_desingInnerOp_eq_one hY hτ hζ hne,
      desingInnerOp_comp_adjoint_eq_one hY hτ hζ hne,
      norm_desingInnerOp_eq_one_of_ne hY hτ hζ hne⟩
  · exact ⟨by simpa only [GeneralizedUnitaryRealization.toGeneralizedRealization_γ,
          GeneralizedUnitaryRealization.toGeneralizedRealization_D] using
        (r.toGeneralizedRealization.one_sub_apply_u hz).symm,
      by simpa only [GeneralizedUnitaryRealization.toGeneralizedRealization_a,
          GeneralizedUnitaryRealization.toGeneralizedRealization_β] using
        r.toGeneralizedRealization.phi_eq_inner hz,
      by simpa only [GeneralizedUnitaryRealization.toGeneralizedRealization_a,
          GeneralizedUnitaryRealization.toGeneralizedRealization_β,
          GeneralizedUnitaryRealization.toGeneralizedRealization_γ,
          GeneralizedUnitaryRealization.toGeneralizedRealization_D] using
        r.toGeneralizedRealization.transfer_eq hz⟩

/-- **Existence of a desingularized generalized model**: every Schur--Agler function `φ` with a
carapoint `τ ∈ 𝕋^d`
admits a desingularized generalized model `(M, u, I)` with `I = desingInnerOp Y τ` for a positive
partition of unity `Y` on a separable nontrivial complex Hilbert space `M`, extending analytically
and unitarily to every point `ζ ∈ 𝕋^d` with `∀ j, ζ j ≠ τ j`. -/
theorem exists_desingularizedModel_of_isCarapoint {d : ℕ} {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurAgler.{u} φ) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hcara : IsCarapoint φ τ) :
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M) (_ : CompleteSpace M)
      (_ : SeparableSpace M) (_ : Nontrivial M)
      (Y : Fin d → (M →L[ℂ] M)) (_ : IsPositivePartition Y) (gm : GeneralizedModel φ M),
      gm.I = desingInnerOp Y τ ∧
      IsDesingularizedModel gm τ ∧
      (∀ ζ ∈ distinguishedTorus d, (∀ j, ζ j ≠ τ j) →
        ExtendsAnalyticallyAt gm.I ζ ∧
        (gm.I ζ)† ∘L gm.I ζ = 1 ∧ gm.I ζ ∘L (gm.I ζ)† = 1 ∧ ‖gm.I ζ‖ = 1) := by
  obtain ⟨M, iN, iI, iC, iS, iNt, Y, hY, gm, _, hI, hdes, hbd, _⟩ :=
    exists_desingularized_unitaryRealization hφ hτ hcara
  exact ⟨M, iN, iI, iC, iS, iNt, Y, hY, gm, hI, hdes, hbd⟩

/-- **Remark 8.4, operator comparison on the bidisc:** for any positive
partition `Y : Fin 2 → (M →L[ℂ] M)`, the two operators `Y 0` and `Y 1` commute and
`desingInnerOp Y τ` coincides with the Agler--Tully-Doyle--Young inner operator `atyInnerOp Y τ`
on `polydisc 2`. -/
theorem bidisc_desingModel_eq_aty {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] {Y : Fin 2 → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin 2 → ℂ} (hτ : τ ∈ distinguishedTorus 2) (hz : z ∈ polydisc 2) :
    Y 0 ∘L Y 1 = Y 1 ∘L Y 0 ∧ desingInnerOp Y τ z = atyInnerOp Y τ z :=
  ⟨isPositivePartition_two_comm hY, desingInnerOp_two_eq_atyInnerOp hY hτ hz⟩

/-- **Remark 8.4, bidisc desingularized realization:** any Schur function
`φ` on `polydisc 2` with a carapoint `τ ∈ 𝕋^2` admits a desingularized unitary realization whose
positive partition `(Y 0, Y 1)` commutes and whose inner operator `gm.I` equals `atyInnerOp Y τ`
on `polydisc 2`. -/
theorem bidisc_exists_desingularizedModel_eq_aty {φ : (Fin 2 → ℂ) → ℂ}
    (hφ : IsSchurOn (polydisc 2) φ) {τ : Fin 2 → ℂ} (hτ : τ ∈ distinguishedTorus 2)
    (hcara : IsCarapoint φ τ) :
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M) (_ : CompleteSpace M)
      (_ : SeparableSpace M) (_ : Nontrivial M)
      (Y : Fin 2 → (M →L[ℂ] M)) (_ : IsPositivePartition Y)
      (gm : GeneralizedModel φ M) (r : GeneralizedUnitaryRealization gm),
      IsDesingularizedModel gm τ ∧
      Y 0 ∘L Y 1 = Y 1 ∘L Y 0 ∧
      (∀ z ∈ polydisc 2, gm.I z = atyInnerOp Y τ z) ∧
      LinearMap.ker (((1 : M →L[ℂ] M) - r.D).toLinearMap) = ⊥ ∧
      ‖r.D‖ ≤ 1 := by
  obtain ⟨M, iN, iI, iC, iS, iNt, Y, hY, gm, r, hI, hdes, _, hker, hD, _⟩ :=
    exists_desingularized_unitaryRealization hφ.isSchurAgler_two.{0} hτ hcara
  exact ⟨M, iN, iI, iC, iS, iNt, Y, hY, gm, r, hdes, isPositivePartition_two_comm hY,
    fun z hz ↦ by rw [hI, desingInnerOp_two_eq_atyInnerOp hY hτ hz], hker, hD⟩

end Papers.arxiv_2508_13742

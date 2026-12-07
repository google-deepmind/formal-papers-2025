module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Alan, Bart De Schutter, "Uniform
   Feasibility For Smoothed Backup Control Barrier Functions", arXiv:2511.13499,
   https://arxiv.org/abs/2511.13499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13499.ConverseSafety
public import PaperLib.Optimization.Control.BackupControlBarrier

import TauCeti.Analysis.ODE.InitialCondition

/-!
# Backup Flows, Continuous-Time Backup Safe Sets, and Backward Reachability

Formalization of the backup-flow foundations from Section II.C and Section IV (Lemma 2) of Anil
Alan and Bart De Schutter, "Uniform Feasibility For Smoothed Backup Control Barrier Functions"
(`arXiv:2511.13499v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Two-sided flows on `[-T, T]`**: `IsFlowOn`, ODE uniqueness on intervals containing `0`, the
   local semigroup identity `IsFlowOn.semigroup`, and two-sided inversion `IsFlowOn.cancel_right`.
2. **`C¹` dependence on initial states and Lie-derivative pushforward**: `IsFlowOn.contDiff_apply`
   and `IsFlowOn.lieDeriv_comp`.
3. **Continuous-time backup barrier and safe set**: `continuousBackupBarrier` ($h_T$),
   `continuousBackupSafeSet` ($\mathcal{S}_T$), `isSafe_continuousBackupSafeSet` (local safety of
   $\mathcal{S}_T$ when $\mathcal{S}_b \subseteq \mathcal{S}$ is locally safe under $F_b$), and
   `isForwardInvariant_continuousBackupSafeSet` (forward invariance recall from
   `PaperLib.Optimization.Control.BackupControlBarrier`).
4. **Backward-reachable set semigroup lemma**: `backwardReachableSet` ($\mathcal{B}_N$) and
   `semigroup_backwardSet` (compactness and strict safety of $\mathcal{B}_N$).

## Main declarations

* `Papers.arxiv_2511_13499.IsFlowOn`, `Papers.arxiv_2511_13499.IsFlowOn.semigroup`,
  `Papers.arxiv_2511_13499.IsFlowOn.cancel_right`.
* `Papers.arxiv_2511_13499.IsFlowOn.contDiff_apply`,
  `Papers.arxiv_2511_13499.IsFlowOn.lieDeriv_comp`.
* `Papers.arxiv_2511_13499.continuousBackupBarrier`,
  `Papers.arxiv_2511_13499.continuousBackupSafeSet`,
  `Papers.arxiv_2511_13499.isSafe_continuousBackupSafeSet`,
  `Papers.arxiv_2511_13499.isForwardInvariant_continuousBackupSafeSet`.
* `Papers.arxiv_2511_13499.backwardReachableSet`,
  `Papers.arxiv_2511_13499.semigroup_backwardSet`.

## Source correspondence

* Source file: `ECC2025.tex`.
* Section II.C (lines 272–293): `continuousBackupBarrier`, `continuousBackupSafeSet`,
  `isSafe_continuousBackupSafeSet`.
* Section IV (lines 802–832): `backwardReachableSet`,
  `semigroup_backwardSet`, together with `IsFlowOn.contDiff_apply` and `IsFlowOn.lieDeriv_comp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13499

open Filter Metric Set Topology

/-! ## 1. Two-Sided Flows, Uniqueness, and Semigroup Laws -/

section FlowDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `ϕ : E → ℝ → E` is a two-sided flow on `[-T, T]` for `F : E → E` if for every
initial state `x`, `ϕ x 0 = x` and `τ ↦ ϕ x τ` solves `ẋ = F (x)` on `[-T, T]`. -/
public abbrev IsFlowOn := @Dynamics.IsFlowOn

/-- Defining equality for `IsFlowOn`. -/
theorem isFlowOn_def (F : E → E) (T : ℝ) (ϕ : E → ℝ → E) :
    IsFlowOn F T ϕ =
      (∀ x : E, ϕ x 0 = x ∧ ∀ τ ∈ Icc (-T) T,
        HasDerivWithinAt (ϕ x) (F (ϕ x τ)) (Icc (-T) T) τ) :=
  Dynamics.isFlowOn_def F T ϕ

/-- Characterization of `IsFlowOn`. -/
theorem isFlowOn_iff {F : E → E} {T : ℝ} {ϕ : E → ℝ → E} :
    IsFlowOn F T ϕ ↔
      ∀ x : E, ϕ x 0 = x ∧ ∀ τ ∈ Icc (-T) T,
        HasDerivWithinAt (ϕ x) (F (ϕ x τ)) (Icc (-T) T) τ :=
  Dynamics.isFlowOn_iff

namespace IsFlowOn

variable {F : E → E} {T : ℝ} {ϕ : E → ℝ → E}

/-- Evaluation at time `0` of a two-sided flow returns the initial state. -/
theorem apply_zero (hϕ : IsFlowOn F T ϕ) (x : E) : ϕ x 0 = x :=
  Dynamics.IsFlowOn.apply_zero hϕ x

/-- Along `[-T, T]`, `τ ↦ ϕ x τ` solves `ẋ = F (x)`. -/
theorem hasDerivWithinAt (hϕ : IsFlowOn F T ϕ) (x : E) {τ : ℝ} (hτ : τ ∈ Icc (-T) T) :
    HasDerivWithinAt (ϕ x) (F (ϕ x τ)) (Icc (-T) T) τ :=
  Dynamics.IsFlowOn.hasDerivWithinAt hϕ x hτ

/-- Continuity of the flow trajectory `τ ↦ ϕ x τ` on `[-T, T]`. -/
theorem continuousOn (hϕ : IsFlowOn F T ϕ) (x : E) : ContinuousOn (ϕ x) (Icc (-T) T) :=
  Dynamics.IsFlowOn.continuousOn hϕ x

/-- At interior times `τ ∈ (-T, T)`, `τ ↦ ϕ x τ` has two-sided derivative `F (ϕ x τ)`. -/
theorem hasDerivAt (hϕ : IsFlowOn F T ϕ) (x : E) {τ : ℝ} (hτ : τ ∈ Ioo (-T) T) :
    HasDerivAt (ϕ x) (F (ϕ x τ)) τ :=
  Dynamics.IsFlowOn.hasDerivAt hϕ x hτ

/-- Restriction of a two-sided flow on `[-T, T]` to a subinterval `[-T', T']` with `T' ≤ T`. -/
theorem mono (hϕ : IsFlowOn F T ϕ) {T' : ℝ} (hT' : T' ≤ T) : IsFlowOn F T' ϕ := fun x ↦
  ⟨hϕ.apply_zero x, fun _ hτ ↦
    (hϕ.hasDerivWithinAt x ⟨(neg_le_neg hT').trans hτ.1, hτ.2.trans hT'⟩).mono
      (Icc_subset_Icc (neg_le_neg hT') hT')⟩

/-- On `[0, T]` with `0 ≤ T`, the flow curve `ϕ x` is a local forward ODE solution of `F` in
`Set.univ`. -/
theorem isLocalForwardODESol (hϕ : IsFlowOn F T ϕ) (hT : 0 ≤ T) (x : E) :
    ODE.IsLocalForwardODESol F univ x T (ϕ x) :=
  Dynamics.IsFlowOn.isLocalForwardODESol hϕ hT x

/-- Any global flow `φ : Flow ℝ E` generated by `F` induces a two-sided flow on `[-T, T]`. -/
theorem of_isFlowOf {φ : Flow ℝ E} (hφ : Dynamics.IsFlowOf φ F) (T : ℝ) :
    IsFlowOn F T (fun x τ ↦ φ τ x) :=
  Dynamics.IsFlowOn.of_isFlowOf hφ T

end IsFlowOn

end FlowDef

section UniquenessAndSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two-sided flow uniqueness**: any ODE solution of `F` on `[-T, T]` starting at `x` coincides
with `ϕ x` on `[-T, T]`. -/
theorem IsFlowOn.eq_of_hasDerivWithinAt {F : E → E} {T : ℝ} {ϕ : E → ℝ → E}
    (hϕ : IsFlowOn F T ϕ) (hF : ContDiff ℝ 1 F) (hT : 0 ≤ T) (x : E) {γ : ℝ → E}
    (hγ0 : γ 0 = x) (hγ : ∀ τ ∈ Icc (-T) T, HasDerivWithinAt γ (F (γ τ)) (Icc (-T) T) τ) :
    EqOn γ (ϕ x) (Icc (-T) T) :=
  Dynamics.IsFlowOn.eq_of_hasDerivWithinAt hϕ hF hT x hγ0 hγ

/-- **Local semigroup identity**: for a `C¹` field `F` and a flow `ϕ` on `[-T, T]`, whenever
`s, t, s + t ∈ [-T, T]`, we have `ϕ (ϕ x s) t = ϕ x (s + t)`. -/
theorem IsFlowOn.semigroup {F : E → E} {T : ℝ} {ϕ : E → ℝ → E}
    (hϕ : IsFlowOn F T ϕ) (hF : ContDiff ℝ 1 F) (hT : 0 ≤ T) (x : E) {s t : ℝ}
    (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) (hst : s + t ∈ Icc (-T) T) :
    ϕ (ϕ x s) t = ϕ x (s + t) :=
  Dynamics.IsFlowOn.semigroup hϕ hF hT x hs ht hst

/-- **Two-sided flow cancellation** at `±τ` for any `τ ∈ [-T, T]`. -/
theorem IsFlowOn.cancel_neg {F : E → E} {T : ℝ} {ϕ : E → ℝ → E}
    (hϕ : IsFlowOn F T ϕ) (hF : ContDiff ℝ 1 F) (hT : 0 ≤ T) (x : E) {τ : ℝ}
    (hτ : τ ∈ Icc (-T) T) : ϕ (ϕ x τ) (-τ) = x :=
  Dynamics.IsFlowOn.cancel_neg hϕ hF hT x hτ

/-- **Endpoint flow cancellation**: `ϕ (ϕ x T) (-T) = x` and `ϕ (ϕ y (-T)) T = y`. -/
theorem IsFlowOn.cancel_right {F : E → E} {T : ℝ} {ϕ : E → ℝ → E}
    (hϕ : IsFlowOn F T ϕ) (hF : ContDiff ℝ 1 F) (hT : 0 ≤ T) (x y : E) :
    ϕ (ϕ x T) (-T) = x ∧ ϕ (ϕ y (-T)) T = y :=
  Dynamics.IsFlowOn.cancel_right hϕ hF hT x y

end UniquenessAndSemigroup

/-! ## 2. `C¹` Regularity in Initial States and Lie-Derivative Pushforward -/

section FlowRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth dependence on initial states**: for a `C¹` vector field `F` on a finite-dimensional
inner product space and a two-sided flow `ϕ` on `[-T, T]`, each time-`τ` map `x ↦ ϕ x τ` is
`C¹`. -/
theorem IsFlowOn.contDiff_apply {F : E → E} {T : ℝ} {ϕ : E → ℝ → E}
    (hϕ : IsFlowOn F T ϕ) (hF : ContDiff ℝ 1 F) (hT : 0 ≤ T) {τ : ℝ}
    (hτ : τ ∈ Icc (-T) T) : ContDiff ℝ 1 (fun x ↦ ϕ x τ) :=
  Dynamics.IsFlowOn.contDiff_apply hϕ hF hT hτ

/-- **Lie-derivative pushforward along a `C¹` flow**: for `0 < T`, `C¹` vector field `F`, `C¹`
observable `g`, flow `ϕ` on `[-T, T]`, and `τ ∈ [-T, T]`,
`L_F (g ∘ ϕ(·, τ))(x) = (L_F g)(ϕ(x, τ))`. -/
theorem IsFlowOn.lieDeriv_comp {F : E → E} {T : ℝ} {ϕ : E → ℝ → E} {g : E → ℝ}
    (hϕ : IsFlowOn F T ϕ) (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (hT : 0 < T)
    {τ : ℝ} (hτ : τ ∈ Icc (-T) T) (x : E) :
    lieDeriv (fun y ↦ g (ϕ y τ)) (F x) x = lieDeriv g (F (ϕ x τ)) (ϕ x τ) :=
  Dynamics.IsFlowOn.lieDeriv_comp hϕ hF hg hT hτ x

end FlowRegularity

/-! ## 3. Continuous-Time Backup Barrier and Safe Set -/

section ContinuousBackup

variable {E : Type*}

/-- Continuous-time backup barrier `h_T x = min (inf_{τ ∈ [0, T]} h (ϕ x τ)) (h_b (ϕ x T))`. -/
public noncomputable abbrev continuousBackupBarrier := @Dynamics.continuousBackupBarrier

/-- Defining equality for `continuousBackupBarrier`. -/
theorem continuousBackupBarrier_def (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) (x : E) :
    continuousBackupBarrier h h_b ϕ T x =
      min (sInf ((fun τ ↦ h (ϕ x τ)) '' Icc 0 T)) (h_b (ϕ x T)) :=
  Dynamics.continuousBackupBarrier_def h h_b ϕ T x

/-- Evaluation rule for `continuousBackupBarrier`. -/
theorem continuousBackupBarrier_apply (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) (x : E) :
    continuousBackupBarrier h h_b ϕ T x =
      min (sInf ((fun τ ↦ h (ϕ x τ)) '' Icc 0 T)) (h_b (ϕ x T)) :=
  Dynamics.continuousBackupBarrier_apply h h_b ϕ T x

/-- Continuous-time backup safe set `S_T = {x | 0 ≤ h_T x}`. -/
public noncomputable abbrev continuousBackupSafeSet := @Dynamics.continuousBackupSafeSet

/-- Defining equality for `continuousBackupSafeSet`. -/
theorem continuousBackupSafeSet_def (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) :
    continuousBackupSafeSet h h_b ϕ T = safeSet (continuousBackupBarrier h h_b ϕ T) :=
  Dynamics.continuousBackupSafeSet_def h h_b ϕ T

/-- Membership characterization for `continuousBackupSafeSet`. -/
theorem mem_continuousBackupSafeSet_iff {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ} {x : E} :
    x ∈ continuousBackupSafeSet h h_b ϕ T ↔
      0 ≤ sInf ((fun τ ↦ h (ϕ x τ)) '' Icc 0 T) ∧ 0 ≤ h_b (ϕ x T) :=
  Dynamics.mem_continuousBackupSafeSet_iff

/-- Pointwise trajectory characterization of `continuousBackupSafeSet` when `0 ≤ T`, `h` is
continuous, and `ϕ x` is continuous on `[0, T]`. -/
theorem mem_continuousBackupSafeSet_iff_forall [TopologicalSpace E] {h h_b : E → ℝ}
    {ϕ : E → ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hh : Continuous h) {x : E}
    (hϕx : ContinuousOn (ϕ x) (Icc 0 T)) :
    x ∈ continuousBackupSafeSet h h_b ϕ T ↔
      (∀ τ ∈ Icc 0 T, 0 ≤ h (ϕ x τ)) ∧ 0 ≤ h_b (ϕ x T) :=
  Dynamics.mem_continuousBackupSafeSet_iff_forall hT hh hϕx

end ContinuousBackup

section ContinuousBackupSafety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Safety of the continuous-time backup safe set (`ECC2025.tex`, Section II.C)**: if
`safeSet h_b ⊆ safeSet h` and `safeSet h_b` is safe under a locally Lipschitz backup vector field
`F_b` admitting forward trajectories `ϕ x` on `[0, T]` from every `x : E`, then
`continuousBackupSafeSet h h_b ϕ T` is safe under `F_b`. -/
theorem isSafe_continuousBackupSafeSet {F_b : E → E} {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hF : LocallyLipschitz F_b) (hh : Continuous h) (hsub : safeSet h_b ⊆ safeSet h)
    (hϕ : ∀ x : E, ODE.IsLocalForwardODESol F_b univ x T (ϕ x))
    (hsafe : IsSafe F_b (safeSet h_b)) :
    IsSafe F_b (continuousBackupSafeSet h h_b ϕ T) := by
  intro x₀ hx₀
  obtain ⟨hx₀_h, hx₀_hb⟩ :=
    (mem_continuousBackupSafeSet_iff_forall hT hh (hϕ x₀).continuousOn).mp hx₀
  obtain ⟨δ, hδ, y, hy0, hy_traj⟩ :=
    hsafe (ϕ x₀ T) (by rw [mem_safeSet_iff]; exact hx₀_hb)
  let z : ℝ → E := ODE.glueForward T (ϕ x₀) y
  have hz_left : EqOn z (ϕ x₀) (Icc 0 T) := fun _ hs ↦ ODE.glueForward_of_le _ _ hs.2
  have hz_right : EqOn z (fun s ↦ y (s - T)) (Ici T) :=
    fun _ hs ↦ ODE.glueForward_eq_right hy0 hs
  have hz_deriv : ∀ t ∈ Ico 0 (T + δ), HasDerivWithinAt z (F_b (z t)) (Ici 0) t := by
    intro t ht
    rcases lt_trichotomy t T with hlt | rfl | hgt
    · have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t :=
        mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt))
          fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      have hd := (hϕ x₀).hasDerivWithinAt ⟨ht.1, hlt.le⟩
      rw [hz_left ⟨ht.1, hlt.le⟩]
      exact (hd.congr hz_left (hz_left ⟨ht.1, hlt.le⟩)).mono_of_mem_nhdsWithin hnhds
    · have hd_l : HasDerivWithinAt z (F_b (z t)) (Icc 0 t) t := by
        rw [hz_left ⟨hT, le_rfl⟩]
        exact ((hϕ x₀).hasDerivWithinAt ⟨hT, le_rfl⟩).congr
          hz_left (hz_left ⟨hT, le_rfl⟩)
      have hmaps : MapsTo (fun s : ℝ ↦ s - t) (Ico t (t + δ)) (Ici 0) :=
        fun _ hs ↦ sub_nonneg.mpr hs.1
      have hd_r : HasDerivWithinAt z (F_b (z t)) (Ico t (t + δ)) t := by
        have hy0_d' : HasDerivWithinAt y (F_b (y (t + -t))) (Ici 0) (t + -t) := by
          simpa only [add_neg_cancel, hy0] using (hy_traj 0 ⟨le_rfl, hδ⟩).1
        have hadd_t : HasDerivWithinAt (fun s : ℝ ↦ s + -t) 1 (Ico t (t + δ)) t := by
          simpa using ((hasDerivAt_id' t).add_const (-t)).hasDerivWithinAt
        have hcomp : HasDerivWithinAt (fun s ↦ y (s - t)) (F_b (y (t + -t))) (Ico t (t + δ)) t := by
          simp_rw [sub_eq_add_neg]
          simpa only [Function.comp_def, one_smul] using hy0_d'.scomp t hadd_t hmaps
        have hzt : z t = y (t + -t) := by rw [hz_right le_rfl]; simp
        rw [hzt]
        exact hcomp.congr (fun _ hs ↦ hz_right hs.1) hzt
      have hunion : HasDerivWithinAt z (F_b (z t)) (Ico 0 (t + δ)) t := by
        rw [← Icc_union_Ico_eq_Ico hT (by linarith)]
        exact hd_l.union hd_r
      exact hunion.mono_of_mem_nhdsWithin (mem_of_superset
        (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith))) fun _ hs ↦ ⟨hs.1, hs.2⟩)
    · have hmaps : MapsTo (fun s : ℝ ↦ s - T) (Ico T (T + δ)) (Ici 0) :=
        fun _ hs ↦ sub_nonneg.mpr hs.1
      have hd_y := (hy_traj (t - T) ⟨sub_nonneg.mpr hgt.le, by linarith [ht.2]⟩).1
      have hsub_T : HasDerivWithinAt (fun s : ℝ ↦ s - T) 1 (Ico T (T + δ)) t := by
        simpa using ((hasDerivAt_id' t).sub_const T).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun s ↦ y (s - T)) (F_b (y (t - T))) (Ico T (T + δ)) t := by
        simpa only [Function.comp_def, one_smul] using hd_y.scomp t hsub_T hmaps
      have hnhds : Ico T (T + δ) ∈ 𝓝[Ici 0] t := mem_nhdsWithin_of_mem_nhds
        (mem_of_superset (Ioo_mem_nhds hgt ht.2) Ioo_subset_Ico_self)
      rw [hz_right hgt.le]
      exact (hcomp.congr (fun _ hs ↦ hz_right hs.1)
        (hz_right hgt.le)).mono_of_mem_nhdsWithin hnhds
  refine ⟨δ, hδ, z, by rw [hz_left ⟨le_rfl, hT⟩, (hϕ x₀).apply_zero], fun t ht ↦
    ⟨hz_deriv t ⟨ht.1, by linarith [ht.2]⟩, ?_⟩⟩
  have hshift_sol : ODE.IsLocalForwardODESol F_b univ (z t) T (fun u ↦ z (u + t)) := by
    refine ⟨hT, by simp, fun _ _ ↦ mem_univ _, fun u hu ↦ ?_⟩
    have hmaps : MapsTo (fun v : ℝ ↦ v + t) (Icc 0 T) (Ici 0) := fun _ hv ↦ add_nonneg hv.1 ht.1
    have hd := hz_deriv (u + t) ⟨add_nonneg hu.1 ht.1, by linarith [hu.2, ht.2]⟩
    simpa only [Function.comp_def, one_smul] using
      hd.scomp u ((hasDerivAt_id' u).add_const t).hasDerivWithinAt hmaps
  have h_eq : EqOn (ϕ (z t)) (fun u ↦ z (u + t)) (Icc 0 T) :=
    ODE.eqOn_Icc_of_locallyLipschitzOn hF.locallyLipschitzOn (hϕ (z t)) hshift_sol
  refine (mem_continuousBackupSafeSet_iff_forall hT hh (hϕ (z t)).continuousOn).mpr
    ⟨fun τ hτ ↦ ?_, ?_⟩
  · rw [h_eq hτ]
    dsimp only
    rcases le_or_gt (τ + t) T with hle | hgt
    · rw [hz_left ⟨add_nonneg hτ.1 ht.1, hle⟩]
      exact hx₀_h (τ + t) ⟨add_nonneg hτ.1 ht.1, hle⟩
    · rw [hz_right hgt.le]
      have hmem := hsub (hy_traj (τ + t - T) ⟨by linarith, by linarith [hτ.2, ht.2]⟩).2
      rw [mem_safeSet_iff] at hmem
      exact hmem
  · rw [h_eq ⟨hT, le_rfl⟩]
    dsimp only
    rw [hz_right (le_add_of_nonneg_right ht.1)]
    dsimp only
    rw [add_sub_cancel_left]
    have hmem := (hy_traj t ht).2
    rw [mem_safeSet_iff] at hmem
    exact hmem

/-- **Forward invariance of the continuous-time backup safe set**: if `safeSet h_b ⊆ safeSet h` and
`safeSet h_b` is forward invariant under a locally Lipschitz backup vector field `F_b` admitting
forward trajectories `ϕ x` on `[0, T]` from every `x : E`, then
`continuousBackupSafeSet h h_b ϕ T` is forward invariant under `F_b`. -/
theorem isForwardInvariant_continuousBackupSafeSet {F_b : E → E} {h h_b : E → ℝ} {ϕ : E → ℝ → E}
    {T : ℝ} (hT : 0 ≤ T) (hF : LocallyLipschitz F_b) (hh : Continuous h)
    (hsub : safeSet h_b ⊆ safeSet h)
    (hϕ : ∀ x : E, ODE.IsLocalForwardODESol F_b univ x T (ϕ x))
    (hsafe : ODE.IsForwardInvariant F_b (safeSet h_b)) :
    ODE.IsForwardInvariant F_b (continuousBackupSafeSet h h_b ϕ T) :=
  Dynamics.isSafe_continuousBackupSafeSet hT hF hh hsub hϕ hsafe

end ContinuousBackupSafety

/-! ## 4. Backward-Reachable Set and Lemma 2 (`semigroup_backwardSet`) -/

section BackwardReachable

variable {E : Type*}

/-- Backward-reachable set `B_N = {x | 0 ≤ h_b (ϕ x T)}` of `safeSet h_b` under `ϕ` at time
`T`. -/
public abbrev backwardReachableSet := @Dynamics.terminalBackwardSet

/-- Defining equality for `backwardReachableSet`. -/
theorem backwardReachableSet_def (h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) :
    backwardReachableSet h_b ϕ T = {x | 0 ≤ h_b (ϕ x T)} :=
  Dynamics.terminalBackwardSet_def h_b ϕ T

/-- Membership characterization for `backwardReachableSet`. -/
theorem mem_backwardReachableSet_iff {h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ} {x : E} :
    x ∈ backwardReachableSet h_b ϕ T ↔ 0 ≤ h_b (ϕ x T) :=
  Dynamics.mem_terminalBackwardSet_iff

/-- Membership in `backwardReachableSet h_b ϕ T` is equivalent to `ϕ x T ∈ safeSet h_b`. -/
theorem mem_backwardReachableSet_iff_mem_safeSet {h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ} {x : E} :
    x ∈ backwardReachableSet h_b ϕ T ↔ ϕ x T ∈ safeSet h_b :=
  Iff.rfl

end BackwardReachable

section SemigroupLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 2 (`ECC2025.tex`, lines 808–812)**: if `F_b, h_b ∈ C¹`, `safeSet h_b` is compact,
`0` is a regular value of `h_b`, `ϕ` is a two-sided flow of `F_b` on `[-T, T]` (`0 ≤ T`), and
`F_b` is strictly safe with respect to `safeSet h_b`, then `backwardReachableSet h_b ϕ T` is
compact and `F_b` is strictly safe with respect to `backwardReachableSet h_b ϕ T`. -/
theorem semigroup_backwardSet {F_b : E → E} {h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hF : ContDiff ℝ 1 F_b) (hh : ContDiff ℝ 1 h_b) (hcomp : IsCompact (safeSet h_b))
    (hreg : RegularValue h_b 0) (hϕ : IsFlowOn F_b T ϕ) (hss : IsStrictlySafe F_b (safeSet h_b)) :
    IsCompact (backwardReachableSet h_b ϕ T) ∧
      IsStrictlySafe F_b (backwardReachableSet h_b ϕ T) :=
  Dynamics.semigroup_terminalBackwardSet hT hF hh hcomp hreg hϕ hss

end SemigroupLemma

end Papers.arxiv_2511_13499

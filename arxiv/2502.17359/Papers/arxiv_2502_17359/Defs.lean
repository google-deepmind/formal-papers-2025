module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri, Thomas
   Kjær Rasmussen, Otto Anker Nielsen, "Travel Time Reliability in Stochastic Kinematic Flow
   Models", arXiv:2502.17359 (v2), https://arxiv.org/abs/2502.17359v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TrafficNetwork.ConcaveFlux
public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions for Travel Time Reliability in Stochastic Kinematic Wave Models

Core structures and mathematical definitions for Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, and Otto Anker Nielsen,
*Travel Time Reliability in Stochastic Kinematic Wave Models* (`arXiv:2502.17359v2`).
-/

namespace Papers.arxiv_2502_17359

noncomputable section

public section

/-- Concave bell-shaped fundamental flow-density diagram `q : ℝ → ℝ` on `[0, kj]`
(`Reliability_KinematicFlow.tex:96, 270, 820`): `0 < kj`, `q` is continuous and concave on
`[0, kj]`, vanishes at `0` and `kj`, and attains a strictly positive flow. This encompasses both
smooth strictly concave diagrams (Sections 2-3) and piecewise-linear triangular diagrams
(Section 4). -/
@[expose] def IsConcaveDiagramFlux (kj : ℝ) (q : ℝ → ℝ) : Prop :=
  0 < kj ∧
    ContinuousOn q (Set.Icc 0 kj) ∧
    ConcaveOn ℝ (Set.Icc 0 kj) q ∧
    q 0 = 0 ∧ q kj = 0 ∧
    ∃ k ∈ Set.Icc 0 kj, 0 < q k

theorem isConcaveDiagramFlux_iff {kj : ℝ} {q : ℝ → ℝ} :
    IsConcaveDiagramFlux kj q ↔
      0 < kj ∧
        ContinuousOn q (Set.Icc 0 kj) ∧
        ConcaveOn ℝ (Set.Icc 0 kj) q ∧
        q 0 = 0 ∧ q kj = 0 ∧
        ∃ k ∈ Set.Icc 0 kj, 0 < q k :=
  Iff.rfl

/-- Every strictly concave `TrafficNetwork.IsConcaveTrafficFlux` is an `IsConcaveDiagramFlux`. -/
theorem isConcaveDiagramFlux_of_isConcaveTrafficFlux {kj : ℝ} {q : ℝ → ℝ}
    (hf : TrafficNetwork.IsConcaveTrafficFlux kj q) : IsConcaveDiagramFlux kj q :=
  ⟨hf.pos, hf.continuousOn, hf.strictConcaveOn.concaveOn, hf.map_zero, hf.map_max,
    ⟨TrafficNetwork.fluxMaximizer q kj, hf.fluxMaximizer_mem_Icc, hf.apply_fluxMaximizer_pos⟩⟩

namespace IsConcaveDiagramFlux

variable {kj : ℝ} {q : ℝ → ℝ}

theorem pos (hf : IsConcaveDiagramFlux kj q) : 0 < kj := hf.1
theorem continuousOn (hf : IsConcaveDiagramFlux kj q) : ContinuousOn q (Set.Icc 0 kj) := hf.2.1
theorem concaveOn (hf : IsConcaveDiagramFlux kj q) : ConcaveOn ℝ (Set.Icc 0 kj) q := hf.2.2.1
theorem map_zero (hf : IsConcaveDiagramFlux kj q) : q 0 = 0 := hf.2.2.2.1
theorem map_max (hf : IsConcaveDiagramFlux kj q) : q kj = 0 := hf.2.2.2.2.1
theorem exists_pos (hf : IsConcaveDiagramFlux kj q) : ∃ k ∈ Set.Icc 0 kj, 0 < q k := hf.2.2.2.2.2

theorem nonneg_of_mem_Icc (hf : IsConcaveDiagramFlux kj q) {k : ℝ} (hk : k ∈ Set.Icc 0 kj) :
    0 ≤ q k := by
  let t : ℝ := k / kj
  have ht0 : 0 ≤ t := div_nonneg hk.1 hf.pos.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hf.pos).mpr hk.2)
  have hcomb : (1 - t) • (0 : ℝ) + t • kj = k := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    exact div_mul_cancel₀ k hf.pos.ne'
  have hc := hf.concaveOn.2 ⟨le_rfl, hf.pos.le⟩ ⟨hf.pos.le, le_rfl⟩ ht1 ht0 (sub_add_cancel 1 t)
  rw [hcomb, hf.map_zero, hf.map_max, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero] at hc
  exact hc

theorem pos_of_mem_Ioo (hf : IsConcaveDiagramFlux kj q) {k : ℝ} (hk : k ∈ Set.Ioo 0 kj) :
    0 < q k := by
  obtain ⟨k₀, hk₀_mem, hk₀_pos⟩ := hf.exists_pos
  have hk₀_pos_k : 0 < k₀ := lt_of_le_of_ne hk₀_mem.1 fun h ↦ by
    rw [← h, hf.map_zero] at hk₀_pos; exact lt_irrefl 0 hk₀_pos
  have hk₀_lt_kj : k₀ < kj := lt_of_le_of_ne hk₀_mem.2 fun h ↦ by
    rw [h, hf.map_max] at hk₀_pos; exact lt_irrefl 0 hk₀_pos
  rcases lt_trichotomy k k₀ with hlt | rfl | hgt
  · let t : ℝ := k / k₀
    have ht0 : 0 < t := div_pos hk.1 hk₀_pos_k
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hk₀_pos_k).mpr hlt.le)
    have hcomb : (1 - t) • (0 : ℝ) + t • k₀ = k := by
      simp only [smul_eq_mul, mul_zero, zero_add, t]
      exact div_mul_cancel₀ k hk₀_pos_k.ne'
    have hc := hf.concaveOn.2 ⟨le_rfl, hf.pos.le⟩ hk₀_mem ht1 ht0.le (sub_add_cancel 1 t)
    rw [hcomb, hf.map_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hc
    exact (mul_pos ht0 hk₀_pos).trans_le hc
  · exact hk₀_pos
  · let t : ℝ := (k - k₀) / (kj - k₀)
    have hden : 0 < kj - k₀ := sub_pos.mpr hk₀_lt_kj
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hgt.le) hden.le
    have h1mt : 0 < 1 - t := sub_pos.mpr ((div_lt_one hden).mpr (by linarith [hk.2]))
    have hcomb : (1 - t) • k₀ + t • kj = k := by
      simp only [smul_eq_mul, t]
      field_simp [hden.ne']
      ring
    have hc := hf.concaveOn.2 hk₀_mem ⟨hf.pos.le, le_rfl⟩ h1mt.le ht0 (sub_add_cancel 1 t)
    rw [hcomb, hf.map_max, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hc
    exact (mul_pos h1mt hk₀_pos).trans_le hc

end IsConcaveDiagramFlux

/-- Homogeneous freeway corridor with concave fundamental diagram `q : ℝ → ℝ` on `[0, kj]`
and downstream bottleneck capacity `qbn` (`Reliability_KinematicFlow.tex:92-130, 270`). -/
structure FundamentalDiagramData where
  /-- Jam density `k_j > 0`. -/
  kj : ℝ
  /-- Fundamental flow-density diagram `Q(k)`. -/
  q : ℝ → ℝ
  /-- Concavity, continuity, boundary conditions `Q(0) = Q(k_j) = 0`, and positive capacity. -/
  hk : IsConcaveDiagramFlux kj q
  /-- Corridor length `l > 0`. -/
  l : ℝ
  hl : 0 < l
  /-- Downstream bottleneck capacity `q_{bn} > 0`. -/
  qbn : ℝ
  hqbn : 0 < qbn

/-- Critical density `k_crit = inf (argmax_{k ∈ [0, k_j]} Q(k))`
(`Reliability_KinematicFlow.tex:102`). -/
@[expose] def FundamentalDiagramData.kCrit (D : FundamentalDiagramData) : ℝ :=
  sInf { σ : ℝ | σ ∈ Set.Icc 0 D.kj ∧ IsMaxOn D.q (Set.Icc 0 D.kj) σ }

@[simp]
theorem FundamentalDiagramData.kCrit_def (D : FundamentalDiagramData) :
    D.kCrit = sInf { σ : ℝ | σ ∈ Set.Icc 0 D.kj ∧ IsMaxOn D.q (Set.Icc 0 D.kj) σ } := rfl

/-- Maximum capacity flow `q_max = Q(k_crit)`. -/
@[expose] def FundamentalDiagramData.qMax (D : FundamentalDiagramData) : ℝ :=
  D.q D.kCrit

@[simp]
theorem FundamentalDiagramData.qMax_def (D : FundamentalDiagramData) :
    D.qMax = D.q D.kCrit := rfl

/-- Uncongested inverse density `k(q)` on `[0, k_crit]` (`Reliability_KinematicFlow.tex:928`). -/
@[expose] def FundamentalDiagramData.freeFlowDensity (D : FundamentalDiagramData) (γ : ℝ) : ℝ :=
  Classical.epsilon fun ρ ↦ ρ ∈ Set.Icc 0 D.kCrit ∧ D.q ρ = γ

@[simp]
theorem FundamentalDiagramData.freeFlowDensity_def (D : FundamentalDiagramData) (γ : ℝ) :
    D.freeFlowDensity γ = Classical.epsilon fun ρ ↦ ρ ∈ Set.Icc 0 D.kCrit ∧ D.q ρ = γ := rfl

theorem FundamentalDiagramData.kCrit_spec (D : FundamentalDiagramData) :
    D.kCrit ∈ Set.Icc 0 D.kj ∧ IsMaxOn D.q (Set.Icc 0 D.kj) D.kCrit := by
  let M : Set ℝ := { σ : ℝ | σ ∈ Set.Icc 0 D.kj ∧ IsMaxOn D.q (Set.Icc 0 D.kj) σ }
  obtain ⟨σ₀, hσ₀_mem, hσ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, D.hk.pos.le⟩ D.hk.continuousOn
  have hne : M.Nonempty := ⟨σ₀, hσ₀_mem, hσ₀_max⟩
  have hbdd : BddBelow M := ⟨0, fun _ h ↦ h.1.1⟩
  have hM_eq : M = Set.Icc 0 D.kj ∩ D.q ⁻¹' {D.q σ₀} := by
    ext σ
    simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨hmem, hmax⟩ ↦ ⟨hmem, le_antisymm (hσ₀_max hmem) (hmax hσ₀_mem)⟩,
      fun ⟨hmem, heq⟩ ↦ ⟨hmem, fun x hx ↦ heq ▸ hσ₀_max hx⟩⟩
  have hclosed : IsClosed M := by
    rw [hM_eq]
    exact D.hk.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact hclosed.csInf_mem hne hbdd

theorem FundamentalDiagramData.kCrit_mem_Icc (D : FundamentalDiagramData) :
    D.kCrit ∈ Set.Icc 0 D.kj :=
  D.kCrit_spec.1

theorem FundamentalDiagramData.isMaxOn_kCrit (D : FundamentalDiagramData) :
    IsMaxOn D.q (Set.Icc 0 D.kj) D.kCrit :=
  D.kCrit_spec.2

theorem FundamentalDiagramData.le_qMax (D : FundamentalDiagramData) {k : ℝ}
    (hk : k ∈ Set.Icc 0 D.kj) : D.q k ≤ D.qMax :=
  D.isMaxOn_kCrit hk

theorem FundamentalDiagramData.qMax_pos (D : FundamentalDiagramData) : 0 < D.qMax := by
  obtain ⟨k₀, hk₀_mem, hk₀_pos⟩ := D.hk.exists_pos
  exact hk₀_pos.trans_le (D.le_qMax hk₀_mem)

theorem FundamentalDiagramData.kCrit_mem_Ioo (D : FundamentalDiagramData) :
    D.kCrit ∈ Set.Ioo 0 D.kj := by
  have hmem := D.kCrit_mem_Icc
  have hqpos := D.qMax_pos
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, lt_of_le_of_ne hmem.2 fun hkj ↦ ?_⟩
  · have : D.qMax = 0 := by rw [FundamentalDiagramData.qMax_def, ← h0]; exact D.hk.map_zero
    linarith
  · have : D.qMax = 0 := by rw [FundamentalDiagramData.qMax_def, hkj]; exact D.hk.map_max
    linarith

theorem FundamentalDiagramData.strictMonoOn_freeFlow (D : FundamentalDiagramData) :
    StrictMonoOn D.q (Set.Icc 0 D.kCrit) := by
  intro x hx y hy hxy
  have hkc_mem := D.kCrit_mem_Icc
  have hx_lt_kc : x < D.kCrit := hxy.trans_le hy.2
  have hx_not_max : ¬ IsMaxOn D.q (Set.Icc 0 D.kj) x := by
    intro hmax
    let M : Set ℝ := { σ : ℝ | σ ∈ Set.Icc 0 D.kj ∧ IsMaxOn D.q (Set.Icc 0 D.kj) σ }
    have hbdd : BddBelow M := ⟨0, fun _ h ↦ h.1.1⟩
    have hle := csInf_le hbdd (⟨⟨hx.1, hx.2.trans hkc_mem.2⟩, hmax⟩ : x ∈ M)
    change D.kCrit ≤ x at hle
    linarith
  have hqx_lt_max : D.q x < D.q D.kCrit :=
    lt_of_le_of_ne (D.isMaxOn_kCrit ⟨hx.1, hx.2.trans hkc_mem.2⟩) fun heq ↦
      hx_not_max fun z hz ↦ heq ▸ D.isMaxOn_kCrit hz
  rcases hy.2.eq_or_lt with rfl | hy_lt_kc
  · exact hqx_lt_max
  · let t : ℝ := (y - x) / (D.kCrit - x)
    have hden : 0 < D.kCrit - x := sub_pos.mpr hx_lt_kc
    have ht0 : 0 < t := div_pos (sub_pos.mpr hxy) hden
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
    have hcomb : (1 - t) • x + t • D.kCrit = y := by
      simp only [smul_eq_mul, t]
      field_simp [hden.ne']
      ring
    have hx_full : x ∈ Set.Icc 0 D.kj := ⟨hx.1, hx.2.trans hkc_mem.2⟩
    have hc := D.hk.concaveOn.2 hx_full hkc_mem ht1 ht0.le (sub_add_cancel 1 t)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    have hlt : D.q x < (1 - t) * D.q x + t * D.q D.kCrit := by
      nlinarith
    exact hlt.trans_le hc

theorem FundamentalDiagramData.exists_freeFlow_eq (D : FundamentalDiagramData) {γ : ℝ}
    (hγ : γ ∈ Set.Icc 0 D.qMax) :
    ∃ ρ ∈ Set.Icc 0 D.kCrit, D.q ρ = γ := by
  have hcont : ContinuousOn D.q (Set.Icc 0 D.kCrit) :=
    D.hk.continuousOn.mono fun _ hx ↦ ⟨hx.1, hx.2.trans D.kCrit_mem_Icc.2⟩
  have hiv := intermediate_value_Icc D.kCrit_mem_Icc.1 hcont
  rw [D.hk.map_zero] at hiv
  exact hiv hγ

theorem FundamentalDiagramData.freeFlowDensity_spec (D : FundamentalDiagramData) {γ : ℝ}
    (hγ : γ ∈ Set.Icc 0 D.qMax) :
    D.freeFlowDensity γ ∈ Set.Icc 0 D.kCrit ∧ D.q (D.freeFlowDensity γ) = γ :=
  Classical.epsilon_spec (D.exists_freeFlow_eq hγ)

theorem FundamentalDiagramData.freeFlowDensity_mem_Icc (D : FundamentalDiagramData) {γ : ℝ}
    (hγ : γ ∈ Set.Icc 0 D.qMax) :
    D.freeFlowDensity γ ∈ Set.Icc 0 D.kCrit :=
  (D.freeFlowDensity_spec hγ).1

theorem FundamentalDiagramData.apply_freeFlowDensity (D : FundamentalDiagramData) {γ : ℝ}
    (hγ : γ ∈ Set.Icc 0 D.qMax) :
    D.q (D.freeFlowDensity γ) = γ :=
  (D.freeFlowDensity_spec hγ).2

theorem FundamentalDiagramData.freeFlowDensity_apply (D : FundamentalDiagramData) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 D.kCrit) :
    D.freeFlowDensity (D.q ρ) = ρ := by
  have hγ : D.q ρ ∈ Set.Icc 0 D.qMax :=
    ⟨D.hk.nonneg_of_mem_Icc ⟨hρ.1, hρ.2.trans D.kCrit_mem_Icc.2⟩,
      D.le_qMax ⟨hρ.1, hρ.2.trans D.kCrit_mem_Icc.2⟩⟩
  exact D.strictMonoOn_freeFlow.injOn (D.freeFlowDensity_mem_Icc hγ) hρ
    (D.apply_freeFlowDensity hγ)

theorem FundamentalDiagramData.kCrit_eq_fluxMaximizer (D : FundamentalDiagramData)
    (hf : TrafficNetwork.IsConcaveTrafficFlux D.kj D.q) :
    D.kCrit = TrafficNetwork.fluxMaximizer D.q D.kj :=
  hf.eq_fluxMaximizer_of_isMaxOn D.kCrit_mem_Icc D.isMaxOn_kCrit

theorem FundamentalDiagramData.freeFlowDensity_eq_freeFlowInv (D : FundamentalDiagramData)
    (hf : TrafficNetwork.IsConcaveTrafficFlux D.kj D.q) {γ : ℝ}
    (hγ : γ ∈ Set.Icc 0 D.qMax) :
    D.freeFlowDensity γ = TrafficNetwork.freeFlowInv D.q D.kj γ := by
  have hmem : D.freeFlowDensity γ ∈ Set.Icc 0 (TrafficNetwork.fluxMaximizer D.q D.kj) := by
    rw [← D.kCrit_eq_fluxMaximizer hf]
    exact D.freeFlowDensity_mem_Icc hγ
  have happ := hf.freeFlowInv_apply hmem
  rw [D.apply_freeFlowDensity hγ] at happ
  exact happ.symm

/-- Space-mean speed `v(k) = Q(k) / k` (`Reliability_KinematicFlow.tex:125`). -/
@[expose] def FundamentalDiagramData.avgSpeed (D : FundamentalDiagramData) (k : ℝ) : ℝ :=
  D.q k / k

@[simp]
theorem FundamentalDiagramData.avgSpeed_def (D : FundamentalDiagramData) (k : ℝ) :
    D.avgSpeed k = D.q k / k := rfl

theorem FundamentalDiagramData.antitoneOn_avgSpeed (D : FundamentalDiagramData) :
    AntitoneOn D.avgSpeed (Set.Ioo 0 D.kj) := by
  intro x hx y hy hxy
  let t : ℝ := x / y
  have ht0 : 0 ≤ t := (div_pos hx.1 hy.1).le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hy.1).mpr hxy)
  have hcomb : (1 - t) • (0 : ℝ) + t • y = x := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    exact div_mul_cancel₀ x hy.1.ne'
  have hc := D.hk.concaveOn.2 ⟨le_rfl, D.hk.pos.le⟩ ⟨hy.1.le, hy.2.le⟩ ht1 ht0
    (sub_add_cancel 1 t)
  rw [hcomb, D.hk.map_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hc
  rw [FundamentalDiagramData.avgSpeed_def, FundamentalDiagramData.avgSpeed_def]
  have hle : D.q y * x ≤ D.q x * y := by
    have hmul : (t * D.q y) * y ≤ D.q x * y := mul_le_mul_of_nonneg_right hc hy.1.le
    have heq : (t * D.q y) * y = D.q y * x := by
      dsimp only [t]
      field_simp [hy.1.ne']
    linarith
  exact (div_le_div_iff₀ hy.1 hx.1).mpr hle

/-- Aggressive driving behavior on the uncongested branch: `v''(k) ≤ 0` on `(0, k_crit)`
(`Reliability_KinematicFlow.tex:125, 204, 246`). -/
@[expose] def IsAggressiveDriving (D : FundamentalDiagramData) : Prop :=
  ContDiffOn ℝ 2 D.avgSpeed (Set.Ioo 0 D.kCrit) ∧
    ∀ k ∈ Set.Ioo 0 D.kCrit, iteratedDeriv 2 D.avgSpeed k ≤ 0

@[simp]
theorem isAggressiveDriving_iff (D : FundamentalDiagramData) :
    IsAggressiveDriving D ↔
      ContDiffOn ℝ 2 D.avgSpeed (Set.Ioo 0 D.kCrit) ∧
        ∀ k ∈ Set.Ioo 0 D.kCrit, iteratedDeriv 2 D.avgSpeed k ≤ 0 :=
  Iff.rfl

/-- Change in cumulative count per unit distance `dN/dx = q / q'(k) - k` along a characteristic
carrying flow `q` and density `k` (`Reliability_KinematicFlow.tex:352`). -/
@[expose] def charFluxChange (qVal kVal qDeriv : ℝ) : ℝ :=
  qVal / qDeriv - kVal

@[simp]
theorem charFluxChange_apply (qVal kVal qDeriv : ℝ) :
    charFluxChange qVal kVal qDeriv = qVal / qDeriv - kVal := rfl

/-- Change in cumulative count per unit distance `dN/dx(q) = q k'(q) - k(q)` written in terms
of the inverse density function `k(q)` (`Reliability_KinematicFlow.tex:352`). -/
@[expose] def charFluxChangeInv (kInv kInvDeriv : ℝ → ℝ) (qVal : ℝ) : ℝ :=
  qVal * kInvDeriv qVal - kInv qVal

@[simp]
theorem charFluxChangeInv_apply (kInv kInvDeriv : ℝ → ℝ) (qVal : ℝ) :
    charFluxChangeInv kInv kInvDeriv qVal = qVal * kInvDeriv qVal - kInv qVal := rfl

/-- Denormalization residual travel-time function `Λ(q, τ)` defined in Eq. (10)
(`Reliability_KinematicFlow.tex:747-750`). -/
@[expose] def denormResidual (kInv kInvDeriv : ℝ → ℝ) (qb qVal tau : ℝ) : ℝ :=
  kInvDeriv (qVal + qb) - kInvDeriv qVal -
    ((charFluxChangeInv kInv kInvDeriv (qVal + qb) - charFluxChangeInv kInv kInvDeriv qVal -
      qb * (kInvDeriv qVal - tau)) / (qVal + qb)) + tau

@[simp]
theorem denormResidual_apply (kInv kInvDeriv : ℝ → ℝ) (qb qVal tau : ℝ) :
    denormResidual kInv kInvDeriv qb qVal tau =
      kInvDeriv (qVal + qb) - kInvDeriv qVal -
        ((charFluxChangeInv kInv kInvDeriv (qVal + qb) - charFluxChangeInv kInv kInvDeriv qVal -
          qb * (kInvDeriv qVal - tau)) / (qVal + qb)) + tau := rfl

/-- Differential cumulative flow bound `E` defined in the unnumbered display
(`Reliability_KinematicFlow.tex:592-595`):
`E := [k'(q_{B,c}^{+*})(q_{B,c}^+ - q̄^*) - k'(q_{B,c}^+)(q_{B,c}^+ - q̄)] - [k(q̄^*) - k(q̄)]`. -/
@[expose] def fluxDiffE (kInv kInvDeriv : ℝ → ℝ) (qBc qBcStar qBar qBarStar : ℝ) : ℝ :=
  (kInvDeriv qBcStar * (qBc - qBarStar) - kInvDeriv qBc * (qBc - qBar)) -
    (kInv qBarStar - kInv qBar)

@[simp]
theorem fluxDiffE_apply (kInv kInvDeriv : ℝ → ℝ) (qBc qBcStar qBar qBarStar : ℝ) :
    fluxDiffE kInv kInvDeriv qBc qBcStar qBar qBarStar =
      (kInvDeriv qBcStar * (qBc - qBarStar) - kInvDeriv qBc * (qBc - qBar)) -
        (kInv qBarStar - kInv qBar) := rfl

/-- Parameters of the trapezoidal upstream boundary demand profile
(`Reliability_KinematicFlow.tex:135-144`). -/
structure TrapezoidalDemandParams where
  /-- Initial pre-peak flow `q_b ≥ 0`. -/
  qb : ℝ
  hqb : 0 ≤ qb
  /-- Post-peak end flow `q_e ≥ 0`. -/
  qe : ℝ
  hqe : 0 ≤ qe
  /-- End time of peak plateau `t_{pe} ≥ 0`. -/
  tpe : ℝ
  htpe : 0 ≤ tpe
  /-- Auxiliary offset parameter `t_e` appearing in literal Eq. (9). -/
  te : ℝ
  /-- Ramp-up rate `a > 0`. -/
  a : ℝ
  ha : 0 < a
  /-- Ramp-down rate `b > 0`. -/
  b : ℝ
  hb : 0 < b

/-- Literal 4-branch upstream boundary flow formula written in Eq. (9)
(`Reliability_KinematicFlow.tex:135-142`). -/
@[expose] def eq9LiteralInflow (P : TrapezoidalDemandParams) (qp t : ℝ) : ℝ :=
  if t ≤ (qp - P.qb) / P.a then
    P.qb + P.a * t
  else if t ≤ P.tpe then
    qp
  else if t ≤ qp / (P.qe * P.b) + P.tpe then
    qp - P.b * (P.te - t)
  else
    P.qe

@[simp]
theorem eq9LiteralInflow_apply (P : TrapezoidalDemandParams) (qp t : ℝ) :
    eq9LiteralInflow P qp t =
      if t ≤ (qp - P.qb) / P.a then
        P.qb + P.a * t
      else if t ≤ P.tpe then
        qp
      else if t ≤ qp / (P.qe * P.b) + P.tpe then
        qp - P.b * (P.te - t)
      else
        P.qe := rfl

/-- Repaired continuous trapezoidal upstream boundary flow `q(0, t)` for `t ≥ 0`,
extended by `q_b` for `t < 0` (`Reliability_KinematicFlow.tex:135-144`, see `README.md`). -/
@[expose] def repairedTrapezoidalInflow (P : TrapezoidalDemandParams) (qp t : ℝ) : ℝ :=
  if t ≤ 0 then
    P.qb
  else if t ≤ (qp - P.qb) / P.a then
    P.qb + P.a * t
  else if t ≤ P.tpe then
    qp
  else if t ≤ P.tpe + (qp - P.qe) / P.b then
    qp - P.b * (t - P.tpe)
  else
    P.qe

@[simp]
theorem repairedTrapezoidalInflow_apply (P : TrapezoidalDemandParams) (qp t : ℝ) :
    repairedTrapezoidalInflow P qp t =
      if t ≤ 0 then
        P.qb
      else if t ≤ (qp - P.qb) / P.a then
        P.qb + P.a * t
      else if t ≤ P.tpe then
        qp
      else if t ≤ P.tpe + (qp - P.qe) / P.b then
        qp - P.b * (t - P.tpe)
      else
        P.qe := rfl

/-- Exact cumulative upstream inflow `N(0, t) = ∫_0^t q(0, s) ds` for the repaired
trapezoidal inflow profile when `q_b ≤ q_p`, `(q_p - q_b)/a ≤ t_{pe}`, and `q_e ≤ q_p`. -/
@[expose] def repairedCumInflow (P : TrapezoidalDemandParams) (qp t : ℝ) : ℝ :=
  let t1 := (qp - P.qb) / P.a
  let t2 := P.tpe + (qp - P.qe) / P.b
  if t ≤ 0 then
    P.qb * t
  else if t ≤ t1 then
    P.qb * t + P.a * t ^ 2 / 2
  else if t ≤ P.tpe then
    P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (t - t1)
  else if t ≤ t2 then
    P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
      qp * (t - P.tpe) - P.b * (t - P.tpe) ^ 2 / 2
  else
    P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
      qp * (t2 - P.tpe) - P.b * (t2 - P.tpe) ^ 2 / 2 + P.qe * (t - t2)

@[simp]
theorem repairedCumInflow_apply (P : TrapezoidalDemandParams) (qp t : ℝ) :
    repairedCumInflow P qp t =
      let t1 := (qp - P.qb) / P.a
      let t2 := P.tpe + (qp - P.qe) / P.b
      if t ≤ 0 then
        P.qb * t
      else if t ≤ t1 then
        P.qb * t + P.a * t ^ 2 / 2
      else if t ≤ P.tpe then
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (t - t1)
      else if t ≤ t2 then
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
          qp * (t - P.tpe) - P.b * (t - P.tpe) ^ 2 / 2
      else
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
          qp * (t2 - P.tpe) - P.b * (t2 - P.tpe) ^ 2 / 2 + P.qe * (t - t2) := rfl

/-- Legendre-Fenchel rate `R(w) = sup_{k ∈ [0, 1]} (k(1 - k) - w k)` (for `w ≥ -1`) in the
normalized Greenshields fundamental diagram `Q(k) = k(1 - k)`. -/
@[expose] def greenshieldsLegendreFlux (w : ℝ) : ℝ :=
  if w ≤ 1 then (1 - w) ^ 2 / 4 else 0

@[simp]
theorem greenshieldsLegendreFlux_apply (w : ℝ) :
    greenshieldsLegendreFlux w = if w ≤ 1 then (1 - w) ^ 2 / 4 else 0 := rfl

/-- Newell-Lax-Hopf candidate cumulative count `N(0, s) + (t - s) R(x / (t - s))`
emanating from upstream time `s < t` to `(x, t)` (`Reliability_KinematicFlow.tex:154-157`). -/
@[expose] def newellCharCount (N0 : ℝ → ℝ) (x t s : ℝ) : ℝ :=
  N0 s + (t - s) * greenshieldsLegendreFlux (x / (t - s))

@[simp]
theorem newellCharCount_apply (N0 : ℝ → ℝ) (x t s : ℝ) :
    newellCharCount N0 x t s = N0 s + (t - s) * greenshieldsLegendreFlux (x / (t - s)) := rfl

/-- Newell-Lax-Hopf variational cumulative count `N(x, t)` at spacetime point `(x, t)`
(`Reliability_KinematicFlow.tex:154-157`, Lemma 2.1). -/
@[expose] def newellVariationalCount (N0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sInf { y : ℝ | ∃ s < t, y = newellCharCount N0 x t s }

@[simp]
theorem newellVariationalCount_apply (N0 : ℝ → ℝ) (x t : ℝ) :
    newellVariationalCount N0 x t = sInf { y : ℝ | ∃ s < t, y = newellCharCount N0 x t s } := rfl

/-- Vehicle travel time `τ(t) = inf { T ≥ 0 : N(l, t + T) > N(0, t) }` from Eq. (8)
(`Reliability_KinematicFlow.tex:128-130`). -/
@[expose] def vehicleTravelTime (N0 Ndown : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf { T : ℝ | 0 ≤ T ∧ N0 t < Ndown (t + T) }

@[simp]
theorem vehicleTravelTime_apply (N0 Ndown : ℝ → ℝ) (t : ℝ) :
    vehicleTravelTime N0 Ndown t = sInf { T : ℝ | 0 ≤ T ∧ N0 t < Ndown (t + T) } := rfl

end

end

end Papers.arxiv_2502_17359

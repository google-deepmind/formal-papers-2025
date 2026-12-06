module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, "Semantics of Instability in Networked
Control", arXiv:2501.13226 (v1), https://arxiv.org/abs/2501.13226. Original paper copyright (c)
2025 Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_13226.SystemModel
public import TauCeti.Probability.Process.MarkovChain

/-!
# Causal Scheduling Policies, Path Law, and Long-Run Average Cost

This module formalizes Section II.C (Eq. (1)) of Kriouile, Assaad, and Soleymani
(`arXiv:2501.13226v1`): causal scheduling policies `CausalSchedulingPolicy`, the induced
Ionescu–Tulcea trajectory measure `aosiTrajLaw` on `ℕ → ℕ`, its coincidence with
`TauCeti.Probability.markovChainLaw` for stationary policies, finite-horizon expected average cost
`expectedFiniteAvgCost`, and infinite-horizon `liminf` average cost `longRunAvgCost`.

## Main declarations

* `Papers.arxiv_2501_13226.CausalSchedulingPolicy`,
  `Papers.arxiv_2501_13226.stationaryCausalPolicy`.
* `Papers.arxiv_2501_13226.aosiStepKernel`, `Papers.arxiv_2501_13226.aosiTrajLaw`,
  `Papers.arxiv_2501_13226.aosiTrajLaw_stationaryCausalPolicy_eq_markovChainLaw`.
* `Papers.arxiv_2501_13226.integral_eval_zero_aosiTrajLaw`,
  `Papers.arxiv_2501_13226.integral_eval_succ_aosiTrajLaw`,
  `Papers.arxiv_2501_13226.integral_state_le_aosiTrajLaw`.
* `Papers.arxiv_2501_13226.expectedFiniteAvgCost`,
  `Papers.arxiv_2501_13226.longRunAvgCost`,
  `Papers.arxiv_2501_13226.longRunAvgCost_nonneg`,
  `Papers.arxiv_2501_13226.longRunAvgCost_le`,
  `Papers.arxiv_2501_13226.tendsto_longRunAvgCost_eq`.

## Source correspondence

`arXiv:2501.13226v1` (`main_appendix_conf.tex`), Section II.C (Eq. (1)).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13226

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Topology

/-! ### Causal Scheduling Policies and Trajectory Measure -/

/-- A causal (history-dependent) deterministic scheduling policy chooses an action `Fin 3` at each
time `t : ℕ` as a function of the observed AoSI history on `Finset.Iic t`. -/
@[nolint defsWithUnderscore]
abbrev CausalSchedulingPolicy : Type := (t : ℕ) → ((i : Finset.Iic t) → ℕ) → Fin 3

/-- Embedding of a stationary state-feedback policy `σ : ℕ → Fin 3` into
`CausalSchedulingPolicy` by evaluating `σ` at the current state at time `t`. -/
@[nolint defsWithUnderscore]
def stationaryCausalPolicy (σ : ℕ → Fin 3) : CausalSchedulingPolicy :=
  fun t h ↦ σ (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)

theorem stationaryCausalPolicy_def (σ : ℕ → Fin 3) :
    stationaryCausalPolicy σ = fun t h ↦ σ (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) := by
  unfold stationaryCausalPolicy; rfl

@[simp, grind =] theorem stationaryCausalPolicy_apply (σ : ℕ → Fin 3) (t : ℕ)
    (h : (i : Finset.Iic t) → ℕ) :
    stationaryCausalPolicy σ t h = σ (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) := by
  unfold stationaryCausalPolicy; rfl

theorem stationaryCausalPolicy_frestrictLe (σ : ℕ → Fin 3) (t : ℕ) (ω : ℕ → ℕ) :
    stationaryCausalPolicy σ t (Preorder.frestrictLe t ω) = σ (ω t) := by
  unfold stationaryCausalPolicy; rfl

section PathLaw
variable (r₀ r₁ ρ p q : ℝ) (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1)
  (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)

/-- Time-`t` history-dependent Markov transition kernel driving the Ionescu–Tulcea trajectory
measure under causal scheduling policy `π`. -/
@[nolint defsWithUnderscore]
def aosiStepKernel (π : CausalSchedulingPolicy) (t : ℕ) : Kernel ((i : Finset.Iic t) → ℕ) ℕ :=
  Kernel.ofPMF (fun h ↦
    aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
      (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (π t h))

/-- `aosiStepKernel` is a Markov kernel at every time `t`. -/
instance instIsMarkovKernelAosiStepKernel (π : CausalSchedulingPolicy) (t : ℕ) :
    IsMarkovKernel (aosiStepKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ π t) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Ionescu–Tulcea probability law on AoSI trajectories `ℕ → ℕ` started deterministically at `s₀`
under causal scheduling policy `π`. -/
@[nolint defsWithUnderscore]
def aosiTrajLaw (s₀ : ℕ) (π : CausalSchedulingPolicy) : Measure (ℕ → ℕ) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ ℕ) (Measure.dirac s₀)
    (aosiStepKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ π)

/-- `aosiTrajLaw` is a probability measure on path space `ℕ → ℕ`. -/
instance instIsProbabilityMeasureAosiTrajLaw (s₀ : ℕ) (π : CausalSchedulingPolicy) :
    IsProbabilityMeasure
      (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) :=
  inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure _ _))
end PathLaw

section PathLawLemmas
variable {r₀ r₁ ρ p q : ℝ} {hr₀ : 0 ≤ r₀} {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁₁ : r₁ ≤ 1}
  {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1}

theorem aosiStepKernel_apply (π : CausalSchedulingPolicy) (t : ℕ) (h : (i : Finset.Iic t) → ℕ) :
    aosiStepKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ π t h =
      (aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
        (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (π t h)).toMeasure := Kernel.ofPMF_apply _ h

theorem aosiTrajLaw_def (s₀ : ℕ) (π : CausalSchedulingPolicy) :
    aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π =
      Kernel.trajMeasure (X := fun _ : ℕ ↦ ℕ) (Measure.dirac s₀)
        (aosiStepKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ π) := by
  unfold aosiTrajLaw; rfl

/-- Time-zero marginal of `aosiTrajLaw` is `Measure.dirac s₀`. -/
@[simp] theorem aosiTrajLaw_map_eval_zero (s₀ : ℕ) (π : CausalSchedulingPolicy) :
    (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π).map
      (fun ω ↦ ω 0) = Measure.dirac s₀ := by
  have hid : (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → ℕ) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ ℕ).symm = id := by
    funext a; simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  have hfrestrict : (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π).map
      (Preorder.frestrictLe 0) =
      (Measure.dirac s₀).map
        (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ ℕ).symm := by
    rw [aosiTrajLaw_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hcomp_eq : (fun ω : ℕ → ℕ ↦ ω 0) =
      (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → ℕ) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  rw [hcomp_eq, ← Measure.map_map
      (g := fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → ℕ) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩)
      (by fun_prop) (Preorder.measurable_frestrictLe 0), hfrestrict,
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hid, Measure.map_id]

private def iicEquivFinNat (n : ℕ) : ((_ : ↥(Finset.Iic n)) → ℕ) ≃ᵐ (Fin (n + 1) → ℕ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.Iic n) ↦ ℕ)
    ((Finset.Iic n).orderIsoOfFin (k := n + 1) (by simp))).symm

private theorem coe_orderIsoIicNat_apply (n : ℕ) (i : Fin (n + 1)) :
    (((Finset.Iic n).orderIsoOfFin (k := n + 1) (by simp) i : ↥(Finset.Iic n)) : ℕ) = i := by
  rw [Finset.coe_orderIsoOfFin_apply]
  exact (congrFun (Finset.orderEmbOfFin_unique (by simp)
    (fun j ↦ Finset.mem_Iic.2 (Nat.le_of_lt_succ j.2)) Fin.val_strictMono) i).symm

private theorem iicEquivFinNat_apply (n : ℕ) (u : (_ : ↥(Finset.Iic n)) → ℕ) (i : Fin (n + 1)) :
    iicEquivFinNat n u i = u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩ := by
  change u ((Finset.Iic n).orderIsoOfFin (k := n + 1) (by simp) i) = _
  congr 1; ext; exact coe_orderIsoIicNat_apply n i

/-- Under `stationaryCausalPolicy σ`, `aosiTrajLaw` coincides with
`TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (aosiPolicyKernel ... σ)`. -/
theorem aosiTrajLaw_stationaryCausalPolicy_eq_markovChainLaw (s₀ : ℕ) (σ : ℕ → Fin 3) :
    aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
      (stationaryCausalPolicy σ) =
      TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
        (aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ) := by
  refine Measure.eq_markovChainLaw (Measure.dirac s₀)
    (aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ)
    (aosiTrajLaw_map_eval_zero s₀ (stationaryCausalPolicy σ)) fun n ↦ ?_
  let μ := aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
    (stationaryCausalPolicy σ)
  let κ := aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ
  have he : Measurable (iicEquivFinNat n) := (iicEquivFinNat n).measurable
  have hmap : Measurable (Prod.map (iicEquivFinNat n) (id : ℕ → ℕ)) := he.prodMap measurable_id
  have hstep :
      aosiStepKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
          (stationaryCausalPolicy σ) n =
        (κ.comap (fun w : Fin (n + 1) → ℕ ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).comap (iicEquivFinNat n) he := by
    ext u s hs
    simp [aosiStepKernel_apply, κ, aosiPolicyKernel_apply, Kernel.comap_apply,
      iicEquivFinNat_apply]
  have htraj :
      (μ.map (Preorder.frestrictLe n)) ⊗ₘ
          aosiStepKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
            (stationaryCausalPolicy σ) n =
        μ.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
    dsimp only [μ]
    rw [aosiTrajLaw_def, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
  calc
    μ.map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1)))
        = (μ.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))).map
            (Prod.map (iicEquivFinNat n) id) := by
          rw [Measure.map_map hmap (by fun_prop)]
          congr 1; funext x; apply Prod.ext
          · funext i; simp [Preorder.frestrictLe_apply, iicEquivFinNat_apply]
          · rfl
    _ = ((μ.map (Preorder.frestrictLe n)) ⊗ₘ
          aosiStepKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
            (stationaryCausalPolicy σ) n).map (Prod.map (iicEquivFinNat n) id) := by rw [htraj]
    _ = (μ.map (Preorder.frestrictLe n)).map (iicEquivFinNat n) ⊗ₘ
          κ.comap (fun w : Fin (n + 1) → ℕ ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
          rw [hstep]; exact Measure.map_prodMap_compProd_comap _ _ he
    _ = (μ.map fun x (i : Fin (n + 1)) ↦ x i.1) ⊗ₘ
          κ.comap (fun w : Fin (n + 1) → ℕ ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
          rw [Measure.map_map he (Preorder.measurable_frestrictLe n)]
          congr 2; funext x i; exact iicEquivFinNat_apply n (Preorder.frestrictLe n x) i

/-- Almost surely under `aosiTrajLaw`, the trajectory starts at `s₀`. -/
theorem ae_eval_zero_aosiTrajLaw (s₀ : ℕ) (π : CausalSchedulingPolicy) :
    ∀ᵐ ω ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π),
      ω 0 = s₀ := by
  rw [ae_iff]
  change (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π)
    ((fun ω ↦ ω 0) ⁻¹' ({s₀}ᶜ)) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton s₀).compl,
    aosiTrajLaw_map_eval_zero, Measure.dirac_apply' _ (measurableSet_singleton s₀).compl]
  simp

/-- Almost surely under `aosiTrajLaw`, `ω (t + 1) ≤ ω t + 1` at every time `t`. -/
theorem ae_eval_succ_le_aosiTrajLaw (s₀ : ℕ) (π : CausalSchedulingPolicy) (t : ℕ) :
    ∀ᵐ ω ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π),
      ω (t + 1) ≤ ω t + 1 := by
  let S : Set (((i : Finset.Iic t) → ℕ) × ℕ) :=
    {z | ¬ (z.2 ≤ z.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩ + 1)}
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  rw [ae_iff]
  have hpre : {ω : ℕ → ℕ | ¬ (ω (t + 1) ≤ ω t + 1)} =
      (fun ω : ℕ → ℕ ↦ (Preorder.frestrictLe t ω, ω (t + 1))) ⁻¹' S := rfl
  change (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π)
    {ω | ¬ (ω (t + 1) ≤ ω t + 1)} = 0
  rw [hpre, ← Measure.map_apply (by fun_prop) hS, aosiTrajLaw_def,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, Measure.compProd_apply hS]
  have hnull : ∀ h : (i : Finset.Iic t) → ℕ,
      aosiStepKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ π t h
        (Prod.mk h ⁻¹' S) = 0 := by
    intro h
    rw [aosiStepKernel_apply, aosiStepPMF_toMeasure_eq]
    have hmem₁ : h ⟨t, Finset.mem_Iic.2 le_rfl⟩ + 1 ∉ Prod.mk h ⁻¹' S := by simp [S]
    have hmem₀ : 0 ∉ Prod.mk h ⁻¹' S := by simp [S]
    simp [hmem₁, hmem₀]
  simp_rw [hnull, lintegral_zero]

/-- Almost surely under `aosiTrajLaw`, the AoSI at time `t` satisfies `ω t ≤ s₀ + t`. -/
theorem ae_eval_le_add_aosiTrajLaw (s₀ : ℕ) (π : CausalSchedulingPolicy) (t : ℕ) :
    ∀ᵐ ω ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π),
      ω t ≤ s₀ + t := by
  induction t with
  | zero => filter_upwards [ae_eval_zero_aosiTrajLaw s₀ π] with ω hω; simp [hω]
  | succ t ih =>
    filter_upwards [ih, ae_eval_succ_le_aosiTrajLaw s₀ π t] with ω hω₁ hω₂; omega

/-- Universal integrability of `ω ↦ f (ω t)` at every finite time `t` for any `f : ℕ → ℝ`. -/
theorem integrable_eval_aosiTrajLaw (s₀ : ℕ) (π : CausalSchedulingPolicy)
    (f : ℕ → ℝ) (t : ℕ) :
    Integrable (fun ω ↦ f (ω t))
      (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) := by
  have hm : AEStronglyMeasurable (fun ω ↦ f (ω t))
      (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) :=
    ((measurable_of_countable f).comp (measurable_pi_apply t)).aestronglyMeasurable
  refine Integrable.of_bound hm (∑ k ∈ Finset.range (s₀ + t + 1), ‖f k‖) ?_
  filter_upwards [ae_eval_le_add_aosiTrajLaw s₀ π t] with ω hω
  exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (f k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hω))

/-- Universal integrability of `ω ↦ g (ω t) (π t (Preorder.frestrictLe t ω))` at time `t`. -/
theorem integrable_eval_action_aosiTrajLaw (s₀ : ℕ) (π : CausalSchedulingPolicy)
    (g : ℕ → Fin 3 → ℝ) (t : ℕ) :
    Integrable (fun ω ↦ g (ω t) (π t (Preorder.frestrictLe t ω)))
      (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) := by
  have hm : AEStronglyMeasurable (fun ω ↦ g (ω t) (π t (Preorder.frestrictLe t ω)))
      (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) := by
    have hpair : Measurable (fun ω : ℕ → ℕ ↦ (ω t, π t (Preorder.frestrictLe t ω))) :=
      (measurable_pi_apply t).prodMk
        ((measurable_of_countable (π t)).comp (Preorder.measurable_frestrictLe t))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      ((measurable_of_countable (Function.uncurry g)).comp hpair).aestronglyMeasurable
  refine Integrable.of_bound hm
    (∑ k ∈ Finset.range (s₀ + t + 1), ∑ δ : Fin 3, ‖g k δ‖) ?_
  filter_upwards [ae_eval_le_add_aosiTrajLaw s₀ π t] with ω hω
  exact (Finset.single_le_sum (fun δ _ ↦ norm_nonneg (g (ω t) δ)) (Finset.mem_univ _)).trans
    (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun δ _ ↦ norm_nonneg (g k δ))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hω)))

/-- Time-zero expectation under `aosiTrajLaw` for any `f : ℕ → ℝ`. -/
@[simp] theorem integral_eval_zero_aosiTrajLaw (s₀ : ℕ) (π : CausalSchedulingPolicy) (f : ℕ → ℝ) :
    ∫ ω, f (ω 0)
      ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) = f s₀ := by
  have hcongr : (fun ω : ℕ → ℕ ↦ f (ω 0)) =ᵐ[
      aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π]
      fun _ ↦ f s₀ := by
    filter_upwards [ae_eval_zero_aosiTrajLaw s₀ π] with ω hω; rw [hω]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- One-step expectation recursion under `aosiTrajLaw` for any `f : ℕ → ℝ` and `t : ℕ`. -/
theorem integral_eval_succ_aosiTrajLaw (s₀ : ℕ) (π : CausalSchedulingPolicy)
    (f : ℕ → ℝ) (t : ℕ) :
    ∫ ω, f (ω (t + 1))
      ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) =
      ∫ ω, (aosiIncrementProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) * f (ω t + 1) +
        aosiResetProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) * f 0)
      ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) := by
  let μ := aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π
  let κ := aosiStepKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ π t
  have hpair_meas : Measurable (fun ω : ℕ → ℕ ↦ (Preorder.frestrictLe t ω, ω (t + 1))) :=
    (Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  have hcomp_eq : μ.map (fun ω : ℕ → ℕ ↦ (Preorder.frestrictLe t ω, ω (t + 1))) =
      (μ.map (Preorder.frestrictLe t)) ⊗ₘ κ := by
    dsimp only [μ, κ]
    rw [aosiTrajLaw_def, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
  have hint_snd : Integrable (fun p : ((i : Finset.Iic t) → ℕ) × ℕ ↦ f p.2)
      ((μ.map (Preorder.frestrictLe t)) ⊗ₘ κ) := by
    rw [← hcomp_eq, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      hpair_meas.aemeasurable]
    exact integrable_eval_aosiTrajLaw s₀ π f (t + 1)
  have h1 : ∫ ω, f (ω (t + 1)) ∂μ =
      ∫ p : ((i : Finset.Iic t) → ℕ) × ℕ, f p.2 ∂((μ.map (Preorder.frestrictLe t)) ⊗ₘ κ) := by
    rw [← hcomp_eq, integral_map hpair_meas.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [h1, Measure.integral_compProd hint_snd]
  have hkernel_int : ∀ h : (i : Finset.Iic t) → ℕ,
      ∫ s', f s' ∂(κ h) =
        aosiIncrementProb r₀ r₁ ρ p q (h ⟨t, Finset.mem_Iic.2 le_rfl⟩) (π t h) *
          f (h ⟨t, Finset.mem_Iic.2 le_rfl⟩ + 1) +
        aosiResetProb r₀ r₁ ρ p q (h ⟨t, Finset.mem_Iic.2 le_rfl⟩) (π t h) * f 0 := by
    intro h; rw [aosiStepKernel_apply]
    exact integral_aosiStepPMF (h ⟨t, Finset.mem_Iic.2 le_rfl⟩) (π t h) f
  simp_rw [hkernel_int]
  let ψ : ((i : Finset.Iic t) → ℕ) → ℝ := fun h ↦
    aosiIncrementProb r₀ r₁ ρ p q (h ⟨t, Finset.mem_Iic.2 le_rfl⟩) (π t h) *
      f (h ⟨t, Finset.mem_Iic.2 le_rfl⟩ + 1) +
    aosiResetProb r₀ r₁ ρ p q (h ⟨t, Finset.mem_Iic.2 le_rfl⟩) (π t h) * f 0
  have hψ_int : Integrable ψ (μ.map (Preorder.frestrictLe t)) :=
    (integrable_map_measure (g := ψ) (measurable_of_countable ψ).aestronglyMeasurable
      (Preorder.measurable_frestrictLe t).aemeasurable).mpr
      (integrable_eval_action_aosiTrajLaw s₀ π
        (fun s δ ↦ aosiIncrementProb r₀ r₁ ρ p q s δ * f (s + 1) +
          aosiResetProb r₀ r₁ ρ p q s δ * f 0) t)
  change ∫ h, ψ h ∂(μ.map (Preorder.frestrictLe t)) = _
  rw [integral_map (Preorder.measurable_frestrictLe t).aemeasurable hψ_int.aestronglyMeasurable]
  rfl

/-- Uniform upper bound on the expected AoSI at every finite time `t` under `1 ≤ r₀ + r₁` and
`r₁ < 1`. -/
theorem integral_state_le_aosiTrajLaw (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    (s₀ : ℕ) (π : CausalSchedulingPolicy) (t : ℕ) :
    ∫ ω, (ω t : ℝ)
      ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) ≤
      (s₀ : ℝ) + r₁ / (1 - r₁) := by
  let μ := aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π
  have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁lt
  induction t with
  | zero =>
    rw [integral_eval_zero_aosiTrajLaw s₀ π (fun n ↦ (n : ℝ))]
    exact le_add_of_nonneg_right (div_nonneg hr₁ h1r₁.le)
  | succ t ih =>
    rw [integral_eval_succ_aosiTrajLaw s₀ π (fun n ↦ (n : ℝ)) t]
    have hpt : ∀ ω : ℕ → ℕ,
        aosiIncrementProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) *
            ((ω t + 1 : ℕ) : ℝ) +
          aosiResetProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) * ((0 : ℕ) : ℝ) ≤
          r₁ * ((ω t : ℝ) + 1) := by
      intro ω
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right
        (aosiIncrementProb_le hr₀₁ hr₁ hsum hρ₀ hp₀ hq₀ _ _) (by positivity)
    have h_lhs_int : Integrable (fun ω : ℕ → ℕ ↦
        aosiIncrementProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) *
            ((ω t + 1 : ℕ) : ℝ) +
          aosiResetProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) * ((0 : ℕ) : ℝ)) μ :=
      integrable_eval_action_aosiTrajLaw s₀ π
        (fun s δ ↦ aosiIncrementProb r₀ r₁ ρ p q s δ * ((s + 1 : ℕ) : ℝ) +
          aosiResetProb r₀ r₁ ρ p q s δ * ((0 : ℕ) : ℝ)) t
    have h_eval_int : Integrable (fun ω : ℕ → ℕ ↦ (ω t : ℝ)) μ :=
      integrable_eval_aosiTrajLaw s₀ π (fun n ↦ (n : ℝ)) t
    have hmono : ∫ ω, (aosiIncrementProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) *
          ((ω t + 1 : ℕ) : ℝ) +
        aosiResetProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) * ((0 : ℕ) : ℝ)) ∂μ ≤
        ∫ ω, r₁ * ((ω t : ℝ) + 1) ∂μ :=
      integral_mono h_lhs_int ((h_eval_int.add (integrable_const 1)).const_mul r₁) hpt
    have hcalc : ∫ ω, r₁ * ((ω t : ℝ) + 1) ∂μ = r₁ * ((∫ ω, (ω t : ℝ) ∂μ) + 1) := by
      rw [integral_const_mul, integral_add h_eval_int (integrable_const 1), integral_const,
        probReal_univ, one_smul]
    have halg : r₁ * (((s₀ : ℝ) + r₁ / (1 - r₁)) + 1) ≤ (s₀ : ℝ) + r₁ / (1 - r₁) := by
      have hid : r₁ * (r₁ / (1 - r₁) + 1) = r₁ / (1 - r₁) := by field_simp [h1r₁.ne']; ring
      have hs₀_le : r₁ * (s₀ : ℝ) ≤ (s₀ : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg s₀) hr₁₁
      calc
        r₁ * (((s₀ : ℝ) + r₁ / (1 - r₁)) + 1) = r₁ * (s₀ : ℝ) + r₁ * (r₁ / (1 - r₁) + 1) := by
          ring
        _ = r₁ * (s₀ : ℝ) + r₁ / (1 - r₁) := by rw [hid]
        _ ≤ (s₀ : ℝ) + r₁ / (1 - r₁) := add_le_add_left hs₀_le _
    refine hmono.trans ?_; rw [hcalc]
    exact (mul_le_mul_of_nonneg_left (add_le_add ih le_rfl) hr₁).trans halg
end PathLawLemmas

/-! ### Finite-Horizon and Long-Run Average Cost Objective -/

section CostObjective
variable (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1)
  (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
  (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)

/-- Finite-horizon expected average cost over horizon `T` under causal scheduling policy `π`
started at AoSI state `s₀`. Evaluates to `0` at `T = 0`. -/
@[nolint defsWithUnderscore]
def expectedFiniteAvgCost (s₀ : ℕ) (π : CausalSchedulingPolicy) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) *
    ∫ ω, (∑ t ∈ Finset.range T,
        aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)))
      ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π)

/-- Infinite-horizon long-run average cost `liminf_{T → ∞} expectedFiniteAvgCost ... T` under
causal scheduling policy `π` started at `s₀`. -/
@[nolint defsWithUnderscore]
def longRunAvgCost (s₀ : ℕ) (π : CausalSchedulingPolicy) : ℝ :=
  Filter.liminf
    (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) Filter.atTop
end CostObjective

section CostObjectiveLemmas
variable {r₀ r₁ ρ p q lam₁ lam₂ : ℝ} {hr₀ : 0 ≤ r₀} {hr₀₁ : r₀ ≤ 1}
  {hr₁ : 0 ≤ r₁} {hr₁₁ : r₁ ≤ 1} {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1}
  {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1}

theorem expectedFiniteAvgCost_def (s₀ : ℕ) (π : CausalSchedulingPolicy) (T : ℕ) :
    expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂ hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
        s₀ π T =
      (1 / (T : ℝ)) *
        ∫ ω, (∑ t ∈ Finset.range T,
            aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)))
          ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) := by
  unfold expectedFiniteAvgCost; rfl

@[simp, grind =] theorem expectedFiniteAvgCost_zero (s₀ : ℕ) (π : CausalSchedulingPolicy) :
    expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂ hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
      s₀ π 0 = 0 := by simp [expectedFiniteAvgCost]

@[simp, grind =] theorem expectedFiniteAvgCost_one (s₀ : ℕ) (π : CausalSchedulingPolicy) :
    expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂ hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
        s₀ π 1 = aosiStageCost lam₁ lam₂ s₀ (π 0 (fun _ ↦ s₀)) := by
  have hcongr :
      (fun ω : ℕ → ℕ ↦ aosiStageCost lam₁ lam₂ (ω 0) (π 0 (Preorder.frestrictLe 0 ω))) =ᵐ[
        aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π]
      fun _ ↦ aosiStageCost lam₁ lam₂ s₀ (π 0 (fun _ ↦ s₀)) := by
    filter_upwards [ae_eval_zero_aosiTrajLaw s₀ π] with ω hω
    have hfr : Preorder.frestrictLe 0 ω = (fun _ : Finset.Iic 0 ↦ s₀) := by
      funext ⟨i, hi⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hi)
      subst hi0; exact hω
    rw [hω, hfr]
  simp only [expectedFiniteAvgCost, Nat.cast_one, div_one, one_mul, Finset.range_one,
    Finset.sum_singleton]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- Sum-of-expectations expansion of `expectedFiniteAvgCost`. -/
theorem expectedFiniteAvgCost_eq_sum_integral (s₀ : ℕ) (π : CausalSchedulingPolicy) (T : ℕ) :
    expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂ hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
        s₀ π T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω))
          ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) := by
  rw [expectedFiniteAvgCost_def, integral_finsetSum]
  intro t _
  exact integrable_eval_action_aosiTrajLaw s₀ π (fun s δ ↦ aosiStageCost lam₁ lam₂ s δ) t

/-- Nonnegativity of `expectedFiniteAvgCost` when `0 ≤ lam₁` and `0 ≤ lam₂`. -/
theorem expectedFiniteAvgCost_nonneg (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {s₀ : ℕ} {π : CausalSchedulingPolicy} {T : ℕ} :
    0 ≤ expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π T := by
  rw [expectedFiniteAvgCost_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T)) (integral_nonneg fun ω ↦ ?_)
  exact Finset.sum_nonneg fun t _ ↦ aosiStageCost_nonneg hlam₁ hlam₂ _ _

/-- Uniform upper bound on `expectedFiniteAvgCost` under `1 ≤ r₀ + r₁`, `r₁ < 1`, `0 ≤ lam₁`,
and `0 ≤ lam₂`. -/
theorem expectedFiniteAvgCost_le (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {s₀ : ℕ} {π : CausalSchedulingPolicy} {T : ℕ} :
    expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂ hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
        s₀ π T ≤ (s₀ : ℝ) + r₁ / (1 - r₁) + max lam₁ lam₂ := by
  have h1r₁ : 0 ≤ 1 - r₁ := sub_nonneg.mpr hr₁lt.le
  have hbound_nonneg : 0 ≤ (s₀ : ℝ) + r₁ / (1 - r₁) + max lam₁ lam₂ :=
    add_nonneg (add_nonneg (Nat.cast_nonneg s₀) (div_nonneg hr₁ h1r₁)) (le_max_of_le_left hlam₁)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [expectedFiniteAvgCost_zero]; exact hbound_nonneg
  · let μ := aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π
    have hterm : ∀ t ∈ Finset.range T,
        ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ ≤
          (s₀ : ℝ) + r₁ / (1 - r₁) + max lam₁ lam₂ := by
      intro t _
      have hs_int : Integrable (fun ω : ℕ → ℕ ↦ (ω t : ℝ)) μ :=
        integrable_eval_aosiTrajLaw s₀ π (fun n ↦ (n : ℝ)) t
      have ha_int : Integrable (fun ω : ℕ → ℕ ↦
          actionEnergy lam₁ lam₂ (π t (Preorder.frestrictLe t ω))) μ :=
        integrable_eval_action_aosiTrajLaw s₀ π (fun _ δ ↦ actionEnergy lam₁ lam₂ δ) t
      have ha_le : ∫ ω, actionEnergy lam₁ lam₂ (π t (Preorder.frestrictLe t ω)) ∂μ ≤
          max lam₁ lam₂ :=
        (integral_mono ha_int (integrable_const _)
          fun ω ↦ actionEnergy_le_max hlam₁ hlam₂ _).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      have hs_le : ∫ ω, (ω t : ℝ) ∂μ ≤ (s₀ : ℝ) + r₁ / (1 - r₁) :=
        integral_state_le_aosiTrajLaw hsum hr₁lt s₀ π t
      have hsplit : ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ =
          (∫ ω, (ω t : ℝ) ∂μ) +
            ∫ ω, actionEnergy lam₁ lam₂ (π t (Preorder.frestrictLe t ω)) ∂μ := by
        simpa only [aosiStageCost_apply] using integral_add hs_int ha_int
      rw [hsplit]; exact add_le_add hs_le ha_le
    rw [expectedFiniteAvgCost_eq_sum_integral]
    have hsum_le : ∑ t ∈ Finset.range T,
        ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ ≤
        (T : ℝ) * ((s₀ : ℝ) + r₁ / (1 - r₁) + max lam₁ lam₂) :=
      (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    exact (mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hTpos.le)).trans_eq (by
      rw [← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul])

theorem longRunAvgCost_def (s₀ : ℕ) (π : CausalSchedulingPolicy) :
    longRunAvgCost r₀ r₁ ρ p q lam₁ lam₂ hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π =
      Filter.liminf (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) Filter.atTop := by
  unfold longRunAvgCost; rfl

/-- Upper boundedness of `expectedFiniteAvgCost` along `Filter.atTop`. -/
theorem isBoundedUnder_le_expectedFiniteAvgCost (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {s₀ : ℕ} {π : CausalSchedulingPolicy} :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) :=
  Filter.isBoundedUnder_of_eventually_le
    (Filter.Eventually.of_forall fun _ ↦ expectedFiniteAvgCost_le hsum hr₁lt hlam₁ hlam₂)

/-- Lower boundedness of `expectedFiniteAvgCost` along `Filter.atTop`. -/
theorem isBoundedUnder_ge_expectedFiniteAvgCost (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {s₀ : ℕ} {π : CausalSchedulingPolicy} :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) :=
  Filter.isBoundedUnder_of_eventually_ge
    (Filter.Eventually.of_forall fun _ ↦ expectedFiniteAvgCost_nonneg hlam₁ hlam₂)

/-- Upper coboundedness of `expectedFiniteAvgCost` along `Filter.atTop`. -/
theorem isCoboundedUnder_le_expectedFiniteAvgCost (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {s₀ : ℕ} {π : CausalSchedulingPolicy} :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ expectedFiniteAvgCost_nonneg hlam₁ hlam₂

/-- Lower coboundedness of `expectedFiniteAvgCost` along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_expectedFiniteAvgCost (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {s₀ : ℕ} {π : CausalSchedulingPolicy} :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop
    fun _ ↦ expectedFiniteAvgCost_le hsum hr₁lt hlam₁ hlam₂

/-- Nonnegativity of `longRunAvgCost` under `1 ≤ r₀ + r₁`, `r₁ < 1`, `0 ≤ lam₁`, and `0 ≤ lam₂`. -/
theorem longRunAvgCost_nonneg (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {s₀ : ℕ} {π : CausalSchedulingPolicy} :
    0 ≤ longRunAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_expectedFiniteAvgCost hsum hr₁lt hlam₁ hlam₂)
    (Filter.Eventually.of_forall fun _ ↦ expectedFiniteAvgCost_nonneg hlam₁ hlam₂)

/-- Uniform upper bound on `longRunAvgCost` under `1 ≤ r₀ + r₁`, `r₁ < 1`, `0 ≤ lam₁`, and
`0 ≤ lam₂`. -/
theorem longRunAvgCost_le (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {s₀ : ℕ} {π : CausalSchedulingPolicy} :
    longRunAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π ≤
      (s₀ : ℝ) + r₁ / (1 - r₁) + max lam₁ lam₂ :=
  (Filter.liminf_le_limsup
    (isBoundedUnder_le_expectedFiniteAvgCost hsum hr₁lt hlam₁ hlam₂)
    (isBoundedUnder_ge_expectedFiniteAvgCost hlam₁ hlam₂)).trans
    (Filter.limsup_le_of_le (isCoboundedUnder_le_expectedFiniteAvgCost hlam₁ hlam₂)
      (Filter.Eventually.of_forall fun _ ↦ expectedFiniteAvgCost_le hsum hr₁lt hlam₁ hlam₂))

/-- When the finite-horizon expected average cost converges to `L`, `longRunAvgCost` equals `L`. -/
theorem tendsto_longRunAvgCost_eq {s₀ : ℕ} {π : CausalSchedulingPolicy} {L : ℝ}
    (h : Filter.Tendsto (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) Filter.atTop (𝓝 L)) :
    longRunAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π = L := h.liminf_eq

end CostObjectiveLemmas

end Papers.arxiv_2501_13226

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Paolo Dai Pra, Ida
   Germana Minelli, "Reinforced dynamics for interacting agents in competitive or cooperative
   environments", arXiv:2509.13493, https://arxiv.org/abs/2509.13493, DOI:
   https://doi.org/10.1214/26-ecp799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_13493.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Martingale-Difference Innovations, Vector-Form Updates, and Bipartite Gauge Flip

This module develops the scalar and `EuclideanSpace ℝ V`-valued martingale-difference innovations
`ΔM_{n+1}`, the vector-form stochastic approximation equations for competitive, cooperative, and
forced reinforced systems, and the bipartite gauge transformation `bipartiteFlip` reducing
competitive dynamics on a bipartite interaction graph to cooperative dynamics under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2509_13493.scalarInnovation`, `Papers.arxiv_2509_13493.vecInnovation`,
  `Papers.arxiv_2509_13493.vecState`: scalar and `EuclideanSpace ℝ V` martingale-difference
  innovations and state vectors.
- `Papers.arxiv_2509_13493.isMartingaleDifference_scalarInnovation`,
  `Papers.arxiv_2509_13493.isMartingaleDifference_vecInnovation`,
  `Papers.arxiv_2509_13493.memLp_two_and_integral_norm_sq_vecInnovation_le`:
  martingale-difference properties and uniform `L²` / a.e. bounds.
- `Papers.arxiv_2509_13493.ae_vecState_succ_competitive`,
  `Papers.arxiv_2509_13493.ae_vecState_succ_cooperative`,
  `Papers.arxiv_2509_13493.ae_vecState_succ_competitiveForcing`,
  `Papers.arxiv_2509_13493.ae_vecState_succ_cooperativeForcing`:
  almost-sure vector-form stochastic approximation update equations for competitive and cooperative
  systems with and without external forcing.
- `Papers.arxiv_2509_13493.bipartiteFlip`,
  `Papers.arxiv_2509_13493.isCooperativeDynamics_bipartiteFlip`,
  `Papers.arxiv_2509_13493.isCondUncorrelated_bipartiteFlip`:
  the bipartite spin-flip reduction from competitive to cooperative dynamics.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Section `\label{sec:irred}`
  equation `\eqref{equation2}` at lines 211–216, bipartite reduction in the proof of Theorem
  `\label{convergence}` at lines 320–337, Section `\label{sec:competitiveforce}` equation
  `\eqref{equation5}` at lines 386–390, and Remark `\label{THMQcooperative}` at lines 413–416).

## Formalization Notes

None in this module.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2509_13493

/-! ### 1. Scalar and Euclidean Vector Innovations -/

section ScalarInnovation

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

/-- Scalar martingale-difference innovation `ΔM_{n+1}(i) = Y_{n+1}(i) - E[Y_{n+1}(i) | ℱ_n]`. -/
noncomputable def scalarInnovation (Y : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (n : ℕ) (ω : Ω) (i : V) : ℝ :=
  Y (n + 1) ω i - P[fun ω' ↦ Y (n + 1) ω' i | ℱ n] ω

/-- Definitional expansion of `scalarInnovation`. -/
theorem scalarInnovation_def (Y : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    scalarInnovation Y ℱ P = fun n ω i ↦ Y (n + 1) ω i - P[fun ω' ↦ Y (n + 1) ω' i | ℱ n] ω := by
  rfl

/-- Pointwise evaluation of `scalarInnovation`. -/
@[simp, grind =]
theorem scalarInnovation_apply (Y : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (n : ℕ) (ω : Ω) (i : V) :
    scalarInnovation Y ℱ P n ω i =
      Y (n + 1) ω i - P[fun ω' ↦ Y (n + 1) ω' i | ℱ n] ω := by rfl

/-- For a `{0, 1}`-valued adapted innovation `Y (n + 1)`, the scalar innovation
`scalarInnovation Y ℱ P · · i` is a martingale difference sequence. -/
theorem isMartingaleDifference_scalarInnovation {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (h : IsReinforcedBase r ℱ Z Y) (i : V) :
    IsMartingaleDifference (fun n ω ↦ scalarInnovation Y ℱ P n ω i) ℱ P := by
  obtain ⟨_, hY_m, _, hY_01, _⟩ := (isReinforcedBase_iff r ℱ Z Y).mp h
  have hY_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y (n + 1) ω i) := fun n ↦ hY_m n i
  have hY_int : ∀ n, Integrable (fun ω ↦ Y (n + 1) ω i) P := fun n ↦
    Integrable.of_bound ((hY_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        rcases hY_01 n ω i with h0 | h1
        · simp [h0]
        · simp [h1])
  have hcond_meas : ∀ n, StronglyMeasurable[ℱ n] (P[fun ω' ↦ Y (n + 1) ω' i | ℱ n]) := fun _ ↦
    @stronglyMeasurable_condExp Ω ℝ _ mΩ P _ _ _
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ (hY_meas n).sub ((hcond_meas n).mono (ℱ.mono (Nat.le_succ n))),
    fun n ↦ (hY_int n).sub integrable_condExp, fun n ↦ ?_⟩
  change P[(fun ω ↦ Y (n + 1) ω i) - P[fun ω' ↦ Y (n + 1) ω' i | ℱ n] | ℱ n] =ᵐ[P] 0
  filter_upwards [condExp_sub (hY_int n) integrable_condExp (ℱ n),
    condExp_condExp_of_le (le_refl (ℱ n)) (ℱ.le n) (f := fun ω' ↦ Y (n + 1) ω' i)] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
  rw [h1, h2, sub_self]

/-- Uniform a.e. bound `|ΔM_{n+1}(i)| ≤ 1` for `scalarInnovation`. -/
theorem ae_abs_scalarInnovation_le_one {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (h : IsReinforcedBase r ℱ Z Y)
    (n : ℕ) (i : V) :
    ∀ᵐ ω ∂P, |scalarInnovation Y ℱ P n ω i| ≤ 1 := by
  obtain ⟨_, hY_m, _, hY_01, _⟩ := (isReinforcedBase_iff r ℱ Z Y).mp h
  have hY_meas : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y (n + 1) ω i) := hY_m n i
  have hY_int : Integrable (fun ω ↦ Y (n + 1) ω i) P :=
    Integrable.of_bound (hY_meas.mono (ℱ.le (n + 1))).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        rcases hY_01 n ω i with h0 | h1
        · simp [h0]
        · simp [h1])
  have h0 : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ Y (n + 1) ω i :=
    ae_of_all P fun ω ↦ (h.Y_mem_Icc n ω i).1
  have h1 : (fun ω ↦ Y (n + 1) ω i) ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
    ae_of_all P fun ω ↦ (h.Y_mem_Icc n ω i).2
  have hc0 : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω ↦ Y (n + 1) ω i | ℱ n] :=
    condExp_nonneg h0
  have hc1 : P[fun ω ↦ Y (n + 1) ω i | ℱ n] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
    have hle := condExp_mono (m := ℱ n) hY_int (integrable_const (1 : ℝ)) h1
    simpa only [condExp_const (ℱ.le n) (1 : ℝ)] using hle
  filter_upwards [hc0, hc1] with ω hω0 hω1
  simp only [Pi.zero_apply] at hω0
  have hY_mem := h.Y_mem_Icc n ω i
  rw [scalarInnovation_apply, abs_le]
  exact ⟨by linarith [hY_mem.1], by linarith [hY_mem.2]⟩

/-- If `E[Y_{n+1}(i) | ℱ n] =ᵐ p n · i` for a process `p`, then `Z (n + 1) ω i` decomposes almost
everywhere as `Z n ω i + r n * ((p n ω i - Z n ω i) + ΔM_{n+1}(i))`. -/
theorem ae_Z_succ_sub_eq_of_condExp_eq [Countable V] {P : Measure Ω} {r : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (h : IsReinforcedBase r ℱ Z Y)
    {p : ℕ → Ω → V → ℝ} (hp : ∀ n i, P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P] fun ω ↦ p n ω i) :
    ∀ᵐ ω ∂P, ∀ n i,
      Z (n + 1) ω i =
        Z n ω i + r n * ((p n ω i - Z n ω i) + scalarInnovation Y ℱ P n ω i) := by
  have hZ_succ := ((isReinforcedBase_iff r ℱ Z Y).mp h).2.2.2.2
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦ hp n i] with ω hω n i
  rw [hZ_succ n ω i, scalarInnovation_apply, hω n i]
  ring

end ScalarInnovation

section VecInnovation

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

/-- Vector state `Z_n(ω)` in `EuclideanSpace ℝ V`. -/
noncomputable def vecState (Z : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ V :=
  (WithLp.equiv 2 (V → ℝ)).symm (Z n ω)

/-- Definitional expansion of `vecState`. -/
theorem vecState_def (Z : ℕ → Ω → V → ℝ) :
    vecState Z = fun n ω ↦ (WithLp.equiv 2 (V → ℝ)).symm (Z n ω) := by rfl

/-- Coordinate evaluation of `vecState`. -/
@[simp, grind =]
theorem vecState_apply (Z : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) (i : V) :
    vecState Z n ω i = Z n ω i := by rfl

/-- Vector-valued innovation `ΔM_{n+1}` in `EuclideanSpace ℝ V`. -/
noncomputable def vecInnovation (Y : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ V :=
  (WithLp.equiv 2 (V → ℝ)).symm (scalarInnovation Y ℱ P n ω)

/-- Definitional expansion of `vecInnovation`. -/
theorem vecInnovation_def (Y : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    vecInnovation Y ℱ P =
      fun n ω ↦ (WithLp.equiv 2 (V → ℝ)).symm (scalarInnovation Y ℱ P n ω) := by rfl

/-- Coordinate evaluation of `vecInnovation`. -/
@[simp, grind =]
theorem vecInnovation_apply (Y : ℕ → Ω → V → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (n : ℕ) (ω : Ω) (i : V) :
    vecInnovation Y ℱ P n ω i = scalarInnovation Y ℱ P n ω i := by rfl

/-- Coordinatewise `EuclideanSpace ℝ V` strong measurability from coordinate strong
measurability. -/
theorem stronglyMeasurable_euclideanSpace_iff [Finite V] {m : MeasurableSpace Ω}
    (f : Ω → EuclideanSpace ℝ V) :
    StronglyMeasurable[m] f ↔ ∀ i : V, StronglyMeasurable[m] (fun ω ↦ f ω i) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : MeasurableSpace Ω := m
  refine ⟨fun hf i ↦ (PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) i).comp_stronglyMeasurable hf,
    fun hcoord ↦ ?_⟩
  have hsum : f = fun ω ↦ ∑ i : V, f ω i • EuclideanSpace.single i (1 : ℝ) := by
    ext ω j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (hcoord i).smul stronglyMeasurable_const

/-- `vecState Z n` is strongly `ℱ n`-measurable under `IsReinforcedBase`. -/
theorem IsReinforcedBase.stronglyMeasurable_vecState [Finite V] {r : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (h : IsReinforcedBase r ℱ Z Y) (n : ℕ) :
    StronglyMeasurable[ℱ n] (vecState Z n) :=
  (stronglyMeasurable_euclideanSpace_iff _).mpr fun i ↦ h.stronglyMeasurable_Z n i

/-- Uniform Euclidean norm bound `‖vecState Z n ω‖ ≤ √|V|` under `IsReinforcedBase`. -/
theorem IsReinforcedBase.norm_vecState_le [Fintype V] {r : ℕ → ℝ} (hr : IsStepSize r)
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (h : IsReinforcedBase r ℱ Z Y)
    (n : ℕ) (ω : Ω) :
    ‖vecState Z n ω‖ ≤ Real.sqrt (Fintype.card V) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hsq : ∑ i : V, ‖vecState Z n ω i‖ ^ 2 ≤ ∑ _i : V, (1 : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hz := h.Z_mem_Icc hr n ω i
    rw [vecState_apply, Real.norm_eq_abs, abs_of_nonneg hz.1]
    nlinarith [hz.1, hz.2]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hsq

/-- If `f : Ω → EuclideanSpace ℝ V` is `P`-integrable, its conditional expectation commutes with
coordinate evaluation `· i`. -/
theorem condExp_euclideanSpace_apply [Fintype V] {P : Measure Ω}
    (m : MeasurableSpace Ω) {f : Ω → EuclideanSpace ℝ V} (hf : Integrable f P) (i : V) :
    (fun ω ↦ P[f | m] ω i) =ᵐ[P] P[fun ω ↦ f ω i | m] := by
  simpa [Function.comp_def] using
    ContinuousLinearMap.comp_condExp_comm (m := m) hf (EuclideanSpace.proj i)

/-- Uniform a.e. Euclidean norm bound `‖vecInnovation Y ℱ P n ω‖ ≤ √|V|`. -/
theorem ae_norm_vecInnovation_le [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (h : IsReinforcedBase r ℱ Z Y) (n : ℕ) :
    ∀ᵐ ω ∂P, ‖vecInnovation Y ℱ P n ω‖ ≤ Real.sqrt (Fintype.card V) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_abs_scalarInnovation_le_one (P := P) h n i] with ω hω
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hsq : ∑ i : V, ‖vecInnovation Y ℱ P n ω i‖ ^ 2 ≤ ∑ _i : V, (1 : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [vecInnovation_apply, Real.norm_eq_abs]
    nlinarith [abs_nonneg (scalarInnovation Y ℱ P n ω i), hω i]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hsq

/-- The vector innovation `vecInnovation Y ℱ P` is a martingale-difference sequence in
`EuclideanSpace ℝ V`. -/
theorem isMartingaleDifference_vecInnovation [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (h : IsReinforcedBase r ℱ Z Y) :
    IsMartingaleDifference (vecInnovation Y ℱ P) ℱ P := by
  have hcoord : ∀ i,
      IsMartingaleDifference (fun m ω ↦ scalarInnovation Y ℱ P m ω i) ℱ P :=
    fun i ↦ isMartingaleDifference_scalarInnovation h i
  have hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (vecInnovation Y ℱ P n) := fun n ↦
    (stronglyMeasurable_euclideanSpace_iff _).2 fun i ↦
      (hcoord i).stronglyMeasurable_succ n
  have hint : ∀ n, Integrable (vecInnovation Y ℱ P n) P := fun n ↦
    Integrable.of_bound ((hmeas n).mono (ℱ.le (n + 1))).aestronglyMeasurable
      (Real.sqrt (Fintype.card V)) (ae_norm_vecInnovation_le h n)
  rw [isMartingaleDifference_iff]
  refine ⟨hmeas, hint, fun n ↦ ?_⟩
  have hcomp : ∀ i : V, (fun ω ↦ P[vecInnovation Y ℱ P n | ℱ n] ω i) =ᵐ[P] 0 := fun i ↦
    (condExp_euclideanSpace_apply (ℱ n) (hint n) i).trans ((hcoord i).condExp_ae_eq_zero n)
  filter_upwards [ae_all_iff.mpr hcomp] with ω hω
  ext i
  exact hω i

/-- Uniform `L²` bound and `MemLp 2` for `vecInnovation Y ℱ P`. -/
theorem memLp_two_and_integral_norm_sq_vecInnovation_le [Fintype V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (h : IsReinforcedBase r ℱ Z Y) :
    (∀ n, MemLp (vecInnovation Y ℱ P n) 2 P) ∧
      ∃ C : ℝ, ∀ n, ∫ ω, ‖vecInnovation Y ℱ P n ω‖ ^ 2 ∂P ≤ C := by
  have hmd := isMartingaleDifference_vecInnovation (P := P) h
  have hae := fun n ↦ ae_norm_vecInnovation_le (P := P) h n
  refine ⟨fun n ↦ MemLp.of_bound
      ((hmd.stronglyMeasurable_succ n).mono (ℱ.le (n + 1))).aestronglyMeasurable
      (Real.sqrt (Fintype.card V)) (hae n), Fintype.card V, fun n ↦ ?_⟩
  have hint_sq : Integrable (fun ω ↦ ‖vecInnovation Y ℱ P n ω‖ ^ 2) P :=
    (MemLp.of_bound ((hmd.stronglyMeasurable_succ n).mono (ℱ.le (n + 1))).aestronglyMeasurable
      (Real.sqrt (Fintype.card V)) (hae n)).integrable_norm_pow two_ne_zero
  calc
    ∫ ω, ‖vecInnovation Y ℱ P n ω‖ ^ 2 ∂P ≤ ∫ _ : Ω, (Fintype.card V : ℝ) ∂P := by
      refine integral_mono_ae hint_sq (integrable_const _) ?_
      filter_upwards [hae n] with ω hω
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hω 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    _ = Fintype.card V := by simp

end VecInnovation

/-! ### 2. Vector-Form Stochastic Approximation Equations -/

section VectorFormUpdates

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V]

/-- Vector-form update for competitive reinforced dynamics with external forcing:
`Z_{n+1} = Z_n + r_n (K Z_n + c_n + ΔM_{n+1})` almost surely. -/
theorem ae_vecState_succ_competitiveForcing [DecidableEq V] {P : Measure Ω} {r : ℕ → ℝ}
    {A : Matrix V V ℝ} {q : ℕ → Ω → V → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCompetitiveForcingDynamics r A q ℱ P Z Y) :
    ∀ᵐ ω ∂P, ∀ n,
      vecState Z (n + 1) ω =
        vecState Z n ω + r n •
          ((WithLp.equiv 2 (V → ℝ)).symm
              (competitiveK A *ᵥ Z n ω + competitiveForcingC A (q n ω)) +
            vecInnovation Y ℱ P n ω) := by
  obtain ⟨hbase, _, _, hcond⟩ := (isCompetitiveForcingDynamics_iff r A q ℱ P Z Y).mp hdyn
  filter_upwards [ae_Z_succ_sub_eq_of_condExp_eq hbase hcond] with ω hω n
  ext i
  simp only [vecState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.equiv_symm_apply, vecInnovation_apply]
  have hrew := competitiveK_mulVec_add_forcingC A (Z n ω) (q n ω) i
  rw [hω n i, ← hrew]
  simp only [Pi.add_apply]
  ring

/-- Vector-form update for competitive reinforced dynamics without external forcing:
`Z_{n+1} = Z_n + r_n (K Z_n + c + ΔM_{n+1})` almost surely when `A` is row-stochastic. -/
theorem ae_vecState_succ_competitive [DecidableEq V] {P : Measure Ω} {r : ℕ → ℝ}
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCompetitiveDynamics r A ℱ P Z Y) :
    ∀ᵐ ω ∂P, ∀ n,
      vecState Z (n + 1) ω =
        vecState Z n ω + r n •
          ((WithLp.equiv 2 (V → ℝ)).symm (competitiveK A *ᵥ Z n ω + competitiveC A) +
            vecInnovation Y ℱ P n ω) := by
  obtain ⟨hbase, hcond⟩ := (isCompetitiveDynamics_iff r A ℱ P Z Y).mp hdyn
  filter_upwards [ae_Z_succ_sub_eq_of_condExp_eq hbase hcond] with ω hω n
  ext i
  simp only [vecState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.equiv_symm_apply, vecInnovation_apply]
  have hrew := competitiveK_mulVec_add_forcingC A (Z n ω) 0 i
  simp only [Pi.add_apply, Pi.zero_apply, mul_zero, add_zero] at hrew
  rw [competitiveForcingC_eq_competitiveC_of_rowSum 0 (hA.row_sum i)] at hrew
  rw [hω n i, ← hrew]
  simp only [Pi.add_apply]
  ring

/-- Vector-form update for cooperative reinforced dynamics with external forcing:
`Z_{n+1} = Z_n + r_n ((A - I) Z_n + c_n + ΔM_{n+1})` almost surely. -/
theorem ae_vecState_succ_cooperativeForcing [DecidableEq V] {P : Measure Ω} {r : ℕ → ℝ}
    {A : Matrix V V ℝ} {q : ℕ → Ω → V → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCooperativeForcingDynamics r A q ℱ P Z Y) :
    ∀ᵐ ω ∂P, ∀ n,
      vecState Z (n + 1) ω =
        vecState Z n ω + r n •
          ((WithLp.equiv 2 (V → ℝ)).symm
              (cooperativeK A *ᵥ Z n ω + cooperativeForcingC A (q n ω)) +
            vecInnovation Y ℱ P n ω) := by
  obtain ⟨hbase, _, _, hcond⟩ := (isCooperativeForcingDynamics_iff r A q ℱ P Z Y).mp hdyn
  filter_upwards [ae_Z_succ_sub_eq_of_condExp_eq hbase hcond] with ω hω n
  ext i
  simp only [vecState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.equiv_symm_apply, vecInnovation_apply]
  have hrew := cooperativeK_mulVec_add_forcingC A (Z n ω) (q n ω) i
  rw [hω n i, ← hrew]
  simp only [Pi.add_apply]
  ring

/-- Vector-form update for cooperative reinforced dynamics without forcing:
`Z_{n+1} = Z_n + r_n ((A - I) Z_n + ΔM_{n+1})` almost surely. -/
theorem ae_vecState_succ_cooperative [DecidableEq V] {P : Measure Ω} {r : ℕ → ℝ}
    {A : Matrix V V ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCooperativeDynamics r A ℱ P Z Y) :
    ∀ᵐ ω ∂P, ∀ n,
      vecState Z (n + 1) ω =
        vecState Z n ω + r n •
          ((WithLp.equiv 2 (V → ℝ)).symm (cooperativeK A *ᵥ Z n ω) +
            vecInnovation Y ℱ P n ω) := by
  obtain ⟨hbase, hcond⟩ := (isCooperativeDynamics_iff r A ℱ P Z Y).mp hdyn
  filter_upwards [ae_Z_succ_sub_eq_of_condExp_eq hbase hcond] with ω hω n
  ext i
  simp only [vecState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.equiv_symm_apply, vecInnovation_apply]
  rw [hω n i, cooperativeK_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Matrix.mulVec, dotProduct]

end VectorFormUpdates

/-! ### 3. Bipartite Spin-Flip Gauge Reduction -/

section BipartiteFlip

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

/-- Bipartite gauge flip on `J : Set V`: leaves coordinates outside `J` unchanged and maps
`X n ω i ↦ 1 - X n ω i` for `i ∈ J`. -/
noncomputable def bipartiteFlip (J : Set V) (X : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) (i : V) : ℝ :=
  by classical exact if i ∈ J then 1 - X n ω i else X n ω i

/-- Definitional expansion of `bipartiteFlip`. -/
theorem bipartiteFlip_def (J : Set V) (X : ℕ → Ω → V → ℝ) :
    bipartiteFlip J X = fun n ω i ↦
      by classical exact if i ∈ J then 1 - X n ω i else X n ω i := by rfl

/-- Evaluation of `bipartiteFlip` on `i ∈ J`. -/
@[simp]
theorem bipartiteFlip_of_mem {J : Set V} (X : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) {i : V}
    (hi : i ∈ J) :
    bipartiteFlip J X n ω i = 1 - X n ω i := by
  simp [bipartiteFlip_def, hi]

/-- Evaluation of `bipartiteFlip` on `i ∉ J`. -/
@[simp]
theorem bipartiteFlip_of_notMem {J : Set V} (X : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) {i : V}
    (hi : i ∉ J) :
    bipartiteFlip J X n ω i = X n ω i := by
  simp [bipartiteFlip_def, hi]

/-- `bipartiteFlip J` is an involution. -/
@[simp]
theorem bipartiteFlip_bipartiteFlip (J : Set V) (X : ℕ → Ω → V → ℝ) :
    bipartiteFlip J (bipartiteFlip J X) = X := by
  ext n ω i
  by_cases hi : i ∈ J
  · simp [hi]
  · simp [hi]

/-- `IsReinforcedBase` is preserved under `bipartiteFlip J` on both `Z` and `Y`. -/
theorem IsReinforcedBase.bipartiteFlip (J : Set V) {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (h : IsReinforcedBase r ℱ Z Y) :
    IsReinforcedBase r ℱ (Papers.arxiv_2509_13493.bipartiteFlip J Z)
      (Papers.arxiv_2509_13493.bipartiteFlip J Y) := by
  rw [isReinforcedBase_iff] at h ⊢
  refine ⟨fun i ↦ ?_, fun n i ↦ ?_, fun ω i ↦ ?_, fun n ω i ↦ ?_, fun n ω i ↦ ?_⟩
  · by_cases hi : i ∈ J
    · simp only [bipartiteFlip_of_mem _ _ _ hi]
      exact stronglyMeasurable_const.sub (h.1 i)
    · simpa [hi] using h.1 i
  · by_cases hi : i ∈ J
    · simp only [bipartiteFlip_of_mem _ _ _ hi]
      exact stronglyMeasurable_const.sub (h.2.1 n i)
    · simpa [hi] using h.2.1 n i
  · by_cases hi : i ∈ J
    · have hz := h.2.2.1 ω i
      simp only [bipartiteFlip_of_mem _ _ _ hi, Set.mem_Icc]
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    · simpa [hi] using h.2.2.1 ω i
  · by_cases hi : i ∈ J
    · rcases h.2.2.2.1 n ω i with h0 | h1
      · right; simp [hi, h0]
      · left; simp [hi, h1]
    · simpa [hi] using h.2.2.2.1 n ω i
  · by_cases hi : i ∈ J
    · simp only [bipartiteFlip_of_mem _ _ _ hi, h.2.2.2.2 n ω i]
      ring
    · simp [hi, h.2.2.2.2 n ω i]

/-- **Bipartite competitive-to-cooperative reduction**: if `A` is row-stochastic and
`(interactionGraph A)` is bipartite with vertex partition `(I, J)` (`Disjoint I J`,
`I ∪ J = Set.univ`), then flipping states and innovations on `J` transforms
`IsCompetitiveDynamics r A ℱ P Z Y` into `IsCooperativeDynamics r A ℱ P Z̃ Ỹ`. -/
theorem isCooperativeDynamics_bipartiteFlip [Fintype V] [DecidableEq V]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ} {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {I J : Set V} (hdisj : Disjoint I J)
    (huniv : I ∪ J = Set.univ) (hbip : (interactionGraph A).IsBipartiteWith I J)
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCompetitiveDynamics r A ℱ P Z Y) :
    IsCooperativeDynamics r A ℱ P (bipartiteFlip J Z) (bipartiteFlip J Y) := by
  obtain ⟨hbase, hcond_dyn⟩ := (isCompetitiveDynamics_iff r A ℱ P Z Y).mp hdyn
  obtain ⟨_, hY_m, _, hY_01, _⟩ := (isReinforcedBase_iff r ℱ Z Y).mp hbase
  rw [isCooperativeDynamics_iff]
  refine ⟨hbase.bipartiteFlip J, fun n i ↦ ?_⟩
  have hY_int : Integrable (fun ω ↦ Y (n + 1) ω i) P :=
    Integrable.of_bound ((hY_m n i).mono (ℱ.le (n + 1))).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        rcases hY_01 n ω i with h0 | h1 <;> simp [*])
  have hpart : i ∈ I ∨ i ∈ J := by
    have : i ∈ I ∪ J := huniv.symm ▸ Set.mem_univ i
    exact this
  rcases hpart with hiI | hiJ
  · have hi_notJ : i ∉ J := Set.disjoint_left.mp hdisj hiI
    have hY_eq : (fun ω ↦ bipartiteFlip J Y (n + 1) ω i) = fun ω ↦ Y (n + 1) ω i := by
      ext ω; exact bipartiteFlip_of_notMem Y (n + 1) ω hi_notJ
    rw [hY_eq]
    refine (hcond_dyn n i).trans (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * bipartiteFlip J Z n ω j)
      (Finset.mem_univ i), bipartiteFlip_of_notMem Z n ω hi_notJ]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    by_cases hAij : A i j = 0
    · simp [hAij]
    · rcases not_mem_same_part_of_ne_of_apply_ne_zero hbip hji hAij with ⟨_, hjJ⟩ | ⟨hiJ', _⟩
      · rw [bipartiteFlip_of_mem Z n ω hjJ]
      · exact False.elim (hi_notJ hiJ')
  · have hi_notI : i ∉ I := Set.disjoint_right.mp hdisj hiJ
    have hY_eq : (fun ω ↦ bipartiteFlip J Y (n + 1) ω i) =
        (fun _ ↦ (1 : ℝ)) - fun ω ↦ Y (n + 1) ω i := by
      ext ω; exact bipartiteFlip_of_mem Y (n + 1) ω hiJ
    rw [hY_eq]
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hY_int (ℱ n), hcond_dyn n i] with
      ω hsub hcond
    simp only [Pi.sub_apply, condExp_const (ℱ.le n) (1 : ℝ)] at hsub
    rw [hsub, hcond]
    have hrow : 1 = A i i + ∑ j ∈ Finset.univ.erase i, A i j := by
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i),
        hA.row_sum i]
    have hoff_eq : ∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j) =
        ∑ j ∈ Finset.univ.erase i, A i j * (1 - bipartiteFlip J Z n ω j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      by_cases hAij : A i j = 0
      · simp [hAij]
      · rcases not_mem_same_part_of_ne_of_apply_ne_zero hbip hji hAij with ⟨hiI', _⟩ | ⟨_, hjI⟩
        · exact False.elim (hi_notI hiI')
        · have hj_notJ : j ∉ J := Set.disjoint_left.mp hdisj hjI
          rw [bipartiteFlip_of_notMem Z n ω hj_notJ]
    have hsum_flip : ∑ j, A i j * bipartiteFlip J Z n ω j =
        A i i * (1 - Z n ω i) + ∑ j ∈ Finset.univ.erase i, A i j * bipartiteFlip J Z n ω j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * bipartiteFlip J Z n ω j)
        (Finset.mem_univ i), bipartiteFlip_of_mem Z n ω hiJ]
    have hsum_diff : (∑ j ∈ Finset.univ.erase i, A i j) -
        (∑ j ∈ Finset.univ.erase i, A i j * (1 - bipartiteFlip J Z n ω j)) =
        ∑ j ∈ Finset.univ.erase i, A i j * bipartiteFlip J Z n ω j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith

/-- `IsCondUncorrelated` is preserved under `bipartiteFlip J` for bounded `{0, 1}` innovations. -/
theorem isCondUncorrelated_bipartiteFlip {P : Measure Ω} [IsProbabilityMeasure P]
    (J : Set V) {r : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hbase : IsReinforcedBase r ℱ Z Y) (huncorr : IsCondUncorrelated Y ℱ P) :
    IsCondUncorrelated (bipartiteFlip J Y) ℱ P := by
  obtain ⟨_, hY_m, _, hY_01, _⟩ := (isReinforcedBase_iff r ℱ Z Y).mp hbase
  rw [isCondUncorrelated_iff] at huncorr ⊢
  intro n i j hij
  have hint_k : ∀ k, Integrable (fun ω ↦ Y (n + 1) ω k) P := fun k ↦
    Integrable.of_bound ((hY_m n k).mono (ℱ.le (n + 1))).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by rcases hY_01 n ω k with h0 | h1 <;> simp [*])
  have hflip_innov : ∀ k, ∀ᵐ ω ∂P,
      bipartiteFlip J Y (n + 1) ω k - P[fun ω' ↦ bipartiteFlip J Y (n + 1) ω' k | ℱ n] ω =
        (by classical exact if k ∈ J then -1 else (1 : ℝ)) * scalarInnovation Y ℱ P n ω k := by
    intro k
    by_cases hk : k ∈ J
    · have hfn : (fun ω' ↦ bipartiteFlip J Y (n + 1) ω' k) =
          (fun _ ↦ (1 : ℝ)) - fun ω' ↦ Y (n + 1) ω' k := by
        ext ω'; exact bipartiteFlip_of_mem Y (n + 1) ω' hk
      filter_upwards [condExp_sub (integrable_const (1 : ℝ)) (hint_k k) (ℱ n)] with ω hsub
      simp only [Pi.sub_apply, condExp_const (ℱ.le n) (1 : ℝ)] at hsub
      rw [bipartiteFlip_of_mem Y (n + 1) ω hk]
      have hsub' : P[fun ω' ↦ bipartiteFlip J Y (n + 1) ω' k | ℱ n] ω =
          1 - P[fun ω' ↦ Y (n + 1) ω' k | ℱ n] ω := by
        rw [hfn]
        exact hsub
      rw [hsub']
      simp only [hk, ↓reduceIte, scalarInnovation_apply]
      ring
    · have hfn : (fun ω' ↦ bipartiteFlip J Y (n + 1) ω' k) = fun ω' ↦ Y (n + 1) ω' k := by
        ext ω'; exact bipartiteFlip_of_notMem Y (n + 1) ω' hk
      refine ae_of_all P fun ω ↦ ?_
      rw [bipartiteFlip_of_notMem Y (n + 1) ω hk, hfn]
      simp [hk, scalarInnovation_apply]
  let s_ij : ℝ := (by classical exact if i ∈ J then -1 else 1) *
    (by classical exact if j ∈ J then -1 else 1)
  have hae_prod :
      (fun ω ↦ (bipartiteFlip J Y (n + 1) ω i -
          P[fun ω' ↦ bipartiteFlip J Y (n + 1) ω' i | ℱ n] ω) *
        (bipartiteFlip J Y (n + 1) ω j -
          P[fun ω' ↦ bipartiteFlip J Y (n + 1) ω' j | ℱ n] ω)) =ᵐ[P]
      fun ω ↦ s_ij • (scalarInnovation Y ℱ P n ω i * scalarInnovation Y ℱ P n ω j) := by
    filter_upwards [hflip_innov i, hflip_innov j] with ω hi hj
    rw [hi, hj, smul_eq_mul]
    dsimp only [s_ij]
    ring
  refine (condExp_congr_ae hae_prod).trans ?_
  refine (condExp_smul s_ij (fun ω' ↦ scalarInnovation Y ℱ P n ω' i *
    scalarInnovation Y ℱ P n ω' j) (ℱ n)).trans ?_
  filter_upwards [huncorr n i j hij] with ω h0
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
  rw [scalarInnovation_def, h0, mul_zero]

end BipartiteFlip

end Papers.arxiv_2509_13493

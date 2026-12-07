module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.EnergySetup

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Topology.ContinuousMap.Ascoli
import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
import Papers.arxiv_2508_14736.LogLipschitz

/-!
# Uniform Equicontinuity, Arzelà–Ascoli Precompactness, and Singular Alt–Phillips Limits

This module formalizes Remark 3.1 (lines 461–467) and the uniform compactness consequences of
Proposition 3.2 (`\label{log lipschitz regularity}`) in Section 3 of *Borderline regularity in
singular free boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean
axioms.

From the interior Log-Lipschitz bounds of `LogLipschitz`, we prove uniform equicontinuity and
Arzelà–Ascoli subsequential uniform precompactness on every concentric ball `closedBall 0 R`
(`0 < R < 1`) across families of bounded-potential local energy minimizers, and specialize via
two-sided Stampacchia clamping (`TauCeti.W1p.clamp`) to bounded local minimizers of the two-phase
Alt–Phillips functional uniformly in the singular exponent `γ ∈ (0, 1)` (in particular as
`γ → 0⁺`).

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `Papers.«arxiv-2508.14736».equicontinuousOn_closedBall_of_isLocalEnergyMinimizer`,
  `Papers.«arxiv-2508.14736».exists_subseq_tendstoUniformlyOn_closedBall_of_isLocalEnergyMinimizer`:
  uniform equicontinuity and Arzelà–Ascoli sequential uniform precompactness on `closedBall 0 R`.
* `Papers.«arxiv-2508.14736».altPhillipsPotential`,
  `Papers.«arxiv-2508.14736».clampedAltPhillipsPotential`,
  `Papers.«arxiv-2508.14736».abs_clampedAltPhillipsPotential_le`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_clampedAltPhillipsPotential_of_ae_abs_le`:
  two-phase Alt–Phillips potential and Stampacchia clamping reduction for `L^∞`-bounded minimizers.
* `Papers.«arxiv-2508.14736».exists_logLipschitz_closedBall_half_altPhillips`,
  `Papers.«arxiv-2508.14736».exists_subseq_tendstoUniformlyOn_closedBall_half_altPhillips`:
  uniform `γ`-independent Log-Lipschitz bounds and subsequential uniform precompactness for bounded
  Alt–Phillips local minimizers across `γ_k ∈ (0, 1)`.

## Source correspondence

Corresponds to Section 3, Remark 3.1 (`lines 461–467`) and the compactness input to Section 4,
Lemma 4.1 (`lines 527–541`) of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Topology

section UniformPrecompactness

variable {n : ℕ}

private def logModulus (t : ℝ) : ℝ :=
  Real.log 4 * |t| - |t| * Real.log |t|

private theorem continuous_logModulus : Continuous logModulus :=
  (continuous_const.mul continuous_abs).sub (Real.Continuous.mul_log continuous_abs)

private theorem logModulus_zero : logModulus 0 = 0 := by
  simp [logModulus]

private theorem mul_log_four_div_eq_logModulus {t : ℝ} (ht : 0 < t) :
    t * Real.log (4 / t) = logModulus t := by
  rw [logModulus, abs_of_pos ht, Real.log_div (by norm_num) ht.ne']
  ring

private theorem dist_preciseRepresentative_le_logModulus
    {C N R : ℝ} {uRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hbound : ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, x ≠ y →
      |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (4 / ‖x - y‖))
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.closedBall 0 R) (hy : y ∈ Metric.closedBall 0 R) :
    dist (uRep x) (uRep y) ≤ C * N * logModulus (dist x y) := by
  by_cases hxy : x = y
  · simp [hxy, logModulus_zero]
  · rw [Real.dist_eq, dist_eq_norm, ← mul_log_four_div_eq_logModulus (norm_sub_pos_iff.2 hxy),
      ← mul_assoc]
    exact hbound x hx y hy hxy

/-- **Uniform equicontinuity on `closedBall 0 R` (`0 < R < 1`)** for any family of local energy
minimizers on `B_1(0)` with uniformly bounded `L²` norms and potentials. -/
theorem equicontinuousOn_closedBall_of_isLocalEnergyMinimizer {ι : Type*}
    {R L M : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {σ : ι → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {u : ι → W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hσ_meas : ∀ i, Measurable (Function.uncurry (σ i)))
    (hσ_bdd : ∀ i x t, |σ i x t| ≤ M)
    (hu : ∀ i, IsLocalEnergyMinimizer (σ i) (u i))
    (hul2 : ∀ i, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      W1p.value (u i) y ^ 2 ≤ L ^ 2) :
    EquicontinuousOn
      (fun i ↦ TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u i)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R) := by
  obtain ⟨C, hC, hreg⟩ := exists_logLipschitz_closedBall_of_isLocalEnergyMinimizer n hR0 hR1
  rw [← equicontinuous_restrict_iff]
  have hc : Continuous (fun t ↦ C * (L + √M) * logModulus t) :=
    continuous_const.mul continuous_logModulus
  have hlim : Tendsto (fun t ↦ C * (L + √M) * logModulus t) (𝓝 0) (𝓝 0) := by
    simpa [logModulus_zero, mul_zero] using hc.tendsto 0
  refine Metric.equicontinuous_of_continuity_modulus
    (fun t ↦ C * (L + √M) * logModulus t) hlim _ fun x y i ↦ ?_
  let uRep_i := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u i))
  let N_i := √(∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    W1p.value (u i) z ^ 2) + √M
  have hNi_le : N_i ≤ L + √M := by
    dsimp [N_i]
    exact add_le_add ((Real.sqrt_le_sqrt (hul2 i)).trans_eq (Real.sqrt_sq hL)) le_rfl
  have hdist := dist_preciseRepresentative_le_logModulus
    (hreg hM (hσ_meas i) (hσ_bdd i) (hu i)).2 x.2 y.2
  have hmod_nn : 0 ≤ logModulus (dist (x : EuclideanSpace ℝ (Fin (n + 1))) y) := by
    by_cases hxy : (x : EuclideanSpace ℝ (Fin (n + 1))) = y
    · simp [hxy, logModulus_zero]
    · rw [dist_eq_norm, ← mul_log_four_div_eq_logModulus (norm_sub_pos_iff.2 hxy)]
      have hx' := x.2; have hy' := y.2
      rw [Metric.mem_closedBall, dist_zero_right] at hx' hy'
      exact mul_nonneg (norm_nonneg _) ((Real.log_pos one_lt_two).le.trans
        (Real.log_le_log zero_lt_two ((le_div_iff₀ (norm_sub_pos_iff.2 hxy)).2
          (by linarith [norm_sub_le (x : EuclideanSpace ℝ (Fin (n + 1))) y]))))
  change dist (uRep_i x) (uRep_i y) ≤ C * (L + √M) * logModulus (dist x y)
  rw [Subtype.dist_eq]
  exact hdist.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hNi_le hC.le) hmod_nn)

/-- **Sequential uniform precompactness on `closedBall 0 R` (`0 < R < 1`).**
Any sequence `(u_k, σ_k)` of local energy minimizers on `B_1(0)` with `∫_{B_1} u_k² ≤ L²` and
`|σ_k(x, t)| ≤ M` admits a subsequence whose precise representatives converge uniformly on
`closedBall 0 R` to a continuous function inheriting the interior `L^∞` and Log-Lipschitz bounds. -/
theorem exists_subseq_tendstoUniformlyOn_closedBall_of_isLocalEnergyMinimizer
    {R L M : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {σ : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {u : ℕ → W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hσ_meas : ∀ k, Measurable (Function.uncurry (σ k)))
    (hσ_bdd : ∀ k x t, |σ k x t| ≤ M)
    (hu : ∀ k, IsLocalEnergyMinimizer (σ k) (u k))
    (hul2 : ∀ k, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      W1p.value (u k) y ^ 2 ≤ L ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ u₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        ContinuousOn u₀ (Metric.closedBall 0 R) ∧
        TendstoUniformlyOn
          (fun k ↦ TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u (ψ k))))
          u₀ atTop (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.closedBall 0 R, |u₀ x| ≤ C * (L + √M)) ∧
        (∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, x ≠ y →
          |u₀ x - u₀ y| ≤ C * (L + √M) * ‖x - y‖ * Real.log (4 / ‖x - y‖)) := by
  let K_R : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.closedBall 0 R
  let _ : CompactSpace K_R := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  obtain ⟨C, hC, hreg⟩ := exists_logLipschitz_closedBall_of_isLocalEnergyMinimizer n hR0 hR1
  let F : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun k ↦ TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u k))
  have hcont : ∀ k, ContinuousOn (F k) K_R := fun k ↦
    (continuousOn_preciseRepresentative_ball_one hM (hσ_meas k) (hσ_bdd k)
      (hu k)).mono (Metric.closedBall_subset_ball hR1)
  let f : ℕ → C(K_R, ℝ) := fun k ↦ ⟨K_R.domRestrict (F k), (hcont k).domRestrict⟩
  have hequi : Equicontinuous fun k ↦ ⇑(f k) :=
    (equicontinuous_restrict_iff _).2
      (equicontinuousOn_closedBall_of_isLocalEnergyMinimizer hR0 hR1 hL hM hσ_meas hσ_bdd hu hul2)
  have hNk : ∀ k, √(∫ y in Metric.ball 0 1, W1p.value (u k) y ^ 2) + √M ≤ L + √M := fun k ↦
    add_le_add ((Real.sqrt_le_sqrt (hul2 k)).trans_eq (Real.sqrt_sq hL)) le_rfl
  have hpt : ∀ x : K_R, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ k, f k x ∈ Q := fun x ↦ by
    refine ⟨Set.Icc (-(C * (L + √M))) (C * (L + √M)), isCompact_Icc, fun k ↦ ?_⟩
    rw [Set.mem_Icc, ← abs_le]
    exact ((hreg hM (hσ_meas k) (hσ_bdd k) (hu k)).1 x.1 x.2).trans
      (mul_le_mul_of_nonneg_left (hNk k) hC.le)
  obtain ⟨g, -, ψ, hψ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt).tendsto_subseq
      (fun k ↦ subset_closure (Set.mem_range_self k))
  have hunif : TendstoUniformly (fun k ↦ ⇑(f (ψ k))) ⇑g atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  classical
  let u₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ if hx : x ∈ K_R then g ⟨x, hx⟩ else 0
  have hu₀_eq : ∀ x : K_R, u₀ x.1 = g x :=
    fun x ↦ dite_eq_left x.2
  have hunif_on : TendstoUniformlyOn (fun k ↦ F (ψ k)) u₀ atTop K_R := by
    have hgeq : (u₀ ∘ Subtype.val : K_R → ℝ) = ⇑g := funext hu₀_eq
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, hgeq]
    exact hunif
  have hu₀_cont : ContinuousOn u₀ K_R := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun x ↦ (hu₀_eq x).symm
  refine ⟨C, hC, ψ, hψ, u₀, hu₀_cont, hunif_on, fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
  · have htx : Tendsto (fun k ↦ |F (ψ k) x|) atTop (𝓝 |u₀ x|) :=
      (hunif_on.tendsto_at hx).abs
    exact le_of_tendsto htx (Eventually.of_forall fun k ↦
      ((hreg hM (hσ_meas (ψ k)) (hσ_bdd (ψ k)) (hu (ψ k))).1 x hx).trans
        (mul_le_mul_of_nonneg_left (hNk (ψ k)) hC.le))
  · have htxy : Tendsto (fun k ↦ |F (ψ k) x - F (ψ k) y|) atTop (𝓝 |u₀ x - u₀ y|) :=
      ((hunif_on.tendsto_at hx).sub (hunif_on.tendsto_at hy)).abs
    have hln_nn : 0 ≤ ‖x - y‖ * Real.log (4 / ‖x - y‖) := by
      have hx' := hx; have hy' := hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx' hy'
      exact mul_nonneg (norm_nonneg _) ((Real.log_pos one_lt_two).le.trans
        (Real.log_le_log zero_lt_two ((le_div_iff₀ (norm_sub_pos_iff.2 hne)).2
          (by linarith [norm_sub_le x y]))))
    exact le_of_tendsto htxy (Eventually.of_forall fun k ↦ by
      calc |F (ψ k) x - F (ψ k) y|
          ≤ C * (√(∫ z in Metric.ball 0 1, W1p.value (u (ψ k)) z ^ 2) + √M) *
              (‖x - y‖ * Real.log (4 / ‖x - y‖)) := by
              linarith [(hreg hM (hσ_meas (ψ k)) (hσ_bdd (ψ k)) (hu (ψ k))).2 x hx y hy hne]
        _ ≤ C * (L + √M) * (‖x - y‖ * Real.log (4 / ‖x - y‖)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hNk (ψ k)) hC.le) hln_nn
        _ = C * (L + √M) * ‖x - y‖ * Real.log (4 / ‖x - y‖) := by ring)

/-- The two-phase Alt–Phillips potential `Λ₁ (t⁻)^γ + Λ₂ (t⁺)^γ`. -/
def altPhillipsPotential (Λ₁ Λ₂ γ t : ℝ) : ℝ :=
  Λ₁ * max (-t) 0 ^ γ + Λ₂ * max t 0 ^ γ

/-- Defining formula for `altPhillipsPotential`. -/
theorem altPhillipsPotential_def (Λ₁ Λ₂ γ t : ℝ) :
    altPhillipsPotential Λ₁ Λ₂ γ t = Λ₁ * max (-t) 0 ^ γ + Λ₂ * max t 0 ^ γ := by rfl

/-- The two-phase Alt–Phillips potential clamped to `[-B, B]`. -/
def clampedAltPhillipsPotential (Λ₁ Λ₂ γ B t : ℝ) : ℝ :=
  altPhillipsPotential Λ₁ Λ₂ γ (min (max t (-B)) B)

/-- Defining formula for `clampedAltPhillipsPotential`. -/
theorem clampedAltPhillipsPotential_def (Λ₁ Λ₂ γ B t : ℝ) :
    clampedAltPhillipsPotential Λ₁ Λ₂ γ B t =
      altPhillipsPotential Λ₁ Λ₂ γ (min (max t (-B)) B) := by rfl

private theorem measurable_altPhillipsPotential (Λ₁ Λ₂ γ : ℝ) :
    Measurable (altPhillipsPotential Λ₁ Λ₂ γ) :=
  (measurable_const.mul ((measurable_id.neg.max measurable_const).pow_const γ)).add
    (measurable_const.mul ((measurable_id.max measurable_const).pow_const γ))

private theorem measurable_clampedAltPhillipsPotential (Λ₁ Λ₂ γ B : ℝ) :
    Measurable (clampedAltPhillipsPotential Λ₁ Λ₂ γ B) :=
  (measurable_altPhillipsPotential Λ₁ Λ₂ γ).comp
    ((measurable_id.max measurable_const).min measurable_const)

/-- Uniform `γ`-independent bound on `clampedAltPhillipsPotential` for `γ ∈ [0, 1]`. -/
theorem abs_clampedAltPhillipsPotential_le {Λ₁ Λ₂ γ B : ℝ}
    (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hB : 0 ≤ B) (t : ℝ) :
    |clampedAltPhillipsPotential Λ₁ Λ₂ γ B t| ≤ (Λ₁ + Λ₂) * max B 1 := by
  let s : ℝ := min (max t (-B)) B
  have hs_le : s ≤ B := min_le_right _ _
  have hs_ge : -B ≤ s := le_min (le_max_right _ _) (by linarith)
  have hneg_le : max (-s) 0 ≤ max B 1 :=
    max_le ((neg_le.2 hs_ge).trans (le_max_left B 1)) (zero_le_one.trans (le_max_right B 1))
  have hpos_le : max s 0 ≤ max B 1 :=
    max_le (hs_le.trans (le_max_left B 1)) (zero_le_one.trans (le_max_right B 1))
  have hrpow_le : ∀ x : ℝ, 0 ≤ x → x ≤ max B 1 → x ^ γ ≤ max B 1 := fun x hx0 hx1 ↦
    calc x ^ γ ≤ max B 1 ^ γ := Real.rpow_le_rpow hx0 hx1 hγ0
      _ ≤ max B 1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_right B 1) hγ1
      _ = max B 1 := Real.rpow_one _
  have hnn : 0 ≤ clampedAltPhillipsPotential Λ₁ Λ₂ γ B t := by
    rw [clampedAltPhillipsPotential_def, altPhillipsPotential_def]
    exact add_nonneg (mul_nonneg hΛ₁ (Real.rpow_nonneg (le_max_right _ _) _))
      (mul_nonneg hΛ₂ (Real.rpow_nonneg (le_max_right _ _) _))
  rw [abs_of_nonneg hnn, clampedAltPhillipsPotential_def, altPhillipsPotential_def]
  calc Λ₁ * max (-s) 0 ^ γ + Λ₂ * max s 0 ^ γ
      ≤ Λ₁ * max B 1 + Λ₂ * max B 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hrpow_le _ (le_max_right _ _) hneg_le) hΛ₁)
          (mul_le_mul_of_nonneg_left (hrpow_le _ (le_max_right _ _) hpos_le) hΛ₂)
    _ = (Λ₁ + Λ₂) * max B 1 := by ring

private theorem clamp_add_sub_mem_w1p0_of_ae_abs_le {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {B : ℝ} (hB : 0 ≤ B) {u₀ φ : W1p volume U 2}
    (hu₀ : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      |W1p.value u₀ x| ≤ B)
    (hφ : φ ∈ w1p0Submodule volume U 2) :
    W1p.clamp (by norm_num) (neg_nonpos.2 hB) hB (u₀ + φ) - u₀ ∈ w1p0Submodule volume U 2 := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have ha : -B ≤ 0 := neg_nonpos.2 hB
  have hclosed : IsClosed {ψ : W1p volume U 2 |
      W1p.clamp hp ha hB (u₀ + ψ) - u₀ ∈ w1p0Submodule volume U 2} :=
    (w1p0Submodule volume U 2).isClosed.preimage
      (((W1p.continuous_clamp hp ha hB).comp (continuous_const.add continuous_id)).sub
        continuous_const)
  refine w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ ?_) hφ
  let vφ := W1p.ofTestFunctionₗ volume U 2 phi
  refine W1p.mem_w1p0Submodule_of_isCompact hp phi.hasCompactSupport phi.tsupport_subset ?_
  filter_upwards [W1p.value_sub_ae (W1p.clamp hp ha hB (u₀ + vφ)) u₀,
    W1p.value_clamp_ae hp ha hB (u₀ + vφ),
    W1p.value_add_ae u₀ vφ,
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) phi, hu₀] with x hsub hcl hadd hphi hb hxK
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  rw [hsub, Pi.sub_apply, hcl, hadd, Pi.add_apply, hphi,
    image_eq_zero_of_notMem_tsupport hxK, add_zero, max_eq_left h1, min_eq_left h2, sub_self]

private theorem integrableOn_altPhillipsPotential_value
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : U ≤ ballOpen 0 1) {Λ₁ Λ₂ γ : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v : W1p volume U 2) :
    IntegrableOn (fun x ↦ altPhillipsPotential Λ₁ Λ₂ γ (W1p.value v x))
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
  have hU_fin : volume (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ :=
    ((isBounded_ballOpen 0 1).subset (SetLike.coe_subset_coe.2 hU)).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hU_fin
  have hmeas : AEStronglyMeasurable (fun x ↦ altPhillipsPotential Λ₁ Λ₂ γ (W1p.value v x))
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    ((measurable_altPhillipsPotential Λ₁ Λ₂ γ).comp_aemeasurable
      (Lp.aestronglyMeasurable (W1p.value v)).aemeasurable).aestronglyMeasurable
  have hdom : Integrable (fun x ↦ (Λ₁ + Λ₂) * (|W1p.value v x| + 1))
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (((Lp.memLp (W1p.value v)).integrable one_le_two).norm.add (integrable_const 1)).const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hrpow : ∀ s : ℝ, 0 ≤ s → s ≤ |W1p.value v x| → s ^ γ ≤ |W1p.value v x| + 1 :=
    fun s hs0 hs_le ↦ by
      rcases le_or_gt s 1 with hs1 | hs1
      · calc s ^ γ ≤ (1 : ℝ) ^ γ := Real.rpow_le_rpow hs0 hs1 hγ0
          _ = 1 := Real.one_rpow γ
          _ ≤ |W1p.value v x| + 1 := le_add_of_nonneg_left (abs_nonneg _)
      · calc s ^ γ ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le hγ1
          _ = s := Real.rpow_one s
          _ ≤ |W1p.value v x| + 1 := by linarith
  have hnn : 0 ≤ altPhillipsPotential Λ₁ Λ₂ γ (W1p.value v x) :=
    add_nonneg (mul_nonneg hΛ₁ (Real.rpow_nonneg (le_max_right _ _) _))
      (mul_nonneg hΛ₂ (Real.rpow_nonneg (le_max_right _ _) _))
  rw [Real.norm_of_nonneg hnn, altPhillipsPotential_def]
  have h1 := hrpow _ (le_max_right _ _) (max_le (neg_le_abs _) (abs_nonneg _))
  have h2 := hrpow _ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _))
  calc Λ₁ * max (-W1p.value v x) 0 ^ γ + Λ₂ * max (W1p.value v x) 0 ^ γ
      ≤ Λ₁ * (|W1p.value v x| + 1) + Λ₂ * (|W1p.value v x| + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hΛ₁) (mul_le_mul_of_nonneg_left h2 hΛ₂)
    _ = (Λ₁ + Λ₂) * (|W1p.value v x| + 1) := by ring

/-- **Stampacchia clamping reduction for bounded Alt–Phillips local minimizers.**
Any local energy minimizer `u ∈ W^{1,2}(B_1(0))` of the unclamped two-phase Alt–Phillips potential
with `|u| ≤ B` almost everywhere on `B_1(0)` is also a local energy minimizer of
`clampedAltPhillipsPotential Λ₁ Λ₂ γ B`. -/
theorem isLocalEnergyMinimizer_clampedAltPhillipsPotential_of_ae_abs_le
    {Λ₁ Λ₂ γ B : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hB : 0 ≤ B)
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hu_bdd : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ B)
    (hu_min : IsLocalEnergyMinimizer (fun _ t ↦ altPhillipsPotential Λ₁ Λ₂ γ t) u) :
    IsLocalEnergyMinimizer (fun _ t ↦ clampedAltPhillipsPotential Λ₁ Λ₂ γ B t) u := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [isLocalEnergyMinimizer_iff]
  intro U hU
  rw [isEnergyMinimizer_iff]
  intro w hw
  let u_U : W1p volume U 2 := W1p.restrictL hU u
  have huU_bdd : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      |W1p.value u_U x| ≤ B := by
    filter_upwards [W1p.value_restrictL_ae hU u,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU) hu_bdd] with x hx hb
    rwa [hx]
  let w_B : W1p volume U 2 := W1p.clamp hp (neg_nonpos.2 hB) hB w
  have hwB_adm : w_B - u_U ∈ w1p0Submodule volume U 2 := by
    have hw_eq : w = u_U + (w - u_U) := (add_sub_cancel u_U w).symm
    change W1p.clamp hp (neg_nonpos.2 hB) hB w - u_U ∈ w1p0Submodule volume U 2
    rw [hw_eq]
    exact clamp_add_sub_mem_w1p0_of_ae_abs_le hB huU_bdd hw
  rw [isLocalEnergyMinimizer_iff] at hu_min
  have hmin_U := hu_min U hU
  rw [isEnergyMinimizer_iff] at hmin_U
  have hmin_step := hmin_U w_B hwB_adm
  have huU_eq : dirichletPotentialEnergy (fun _ t ↦ clampedAltPhillipsPotential Λ₁ Λ₂ γ B t) u_U =
      dirichletPotentialEnergy (fun _ t ↦ altPhillipsPotential Λ₁ Λ₂ γ t) u_U := by
    rw [dirichletPotentialEnergy_def, dirichletPotentialEnergy_def]
    refine integral_congr_ae ?_
    filter_upwards [huU_bdd] with x hb
    obtain ⟨h1, h2⟩ := abs_le.1 hb
    rw [clampedAltPhillipsPotential_def, max_eq_left h1, min_eq_left h2]
  have hU_fin : volume (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ :=
    ((isBounded_ballOpen 0 1).subset (SetLike.coe_subset_coe.2 hU)).measure_lt_top.ne
  have hint_wB : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ‖W1p.gradient w_B x‖ ^ 2 +
        altPhillipsPotential Λ₁ Λ₂ γ (W1p.value w_B x))
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    ((integrable_norm_gradient_sq w_B).const_mul _).add
      (integrableOn_altPhillipsPotential_value hU hΛ₁ hΛ₂ hγ0 hγ1 w_B)
  have hint_w : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ‖W1p.gradient w x‖ ^ 2 +
        clampedAltPhillipsPotential Λ₁ Λ₂ γ B (W1p.value w x))
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
    ((integrable_norm_gradient_sq w).const_mul _).add
      (integrableOn_potential_of_bound_const (measurable_clampedAltPhillipsPotential Λ₁ Λ₂ γ B)
        (abs_clampedAltPhillipsPotential_le hΛ₁ hΛ₂ hγ0 hγ1 hB) hU_fin w)
  have hwB_le_w : dirichletPotentialEnergy (fun _ t ↦ altPhillipsPotential Λ₁ Λ₂ γ t) w_B ≤
      dirichletPotentialEnergy (fun _ t ↦ clampedAltPhillipsPotential Λ₁ Λ₂ γ B t) w := by
    rw [dirichletPotentialEnergy_def, dirichletPotentialEnergy_def]
    refine integral_mono_ae hint_wB hint_w ?_
    filter_upwards [W1p.value_clamp_ae hp (neg_nonpos.2 hB) hB w,
      W1p.gradient_clamp_ae hp (neg_nonpos.2 hB) hB w] with x hv hg
    have hg_le : ‖W1p.gradient w_B x‖ ^ 2 ≤ ‖W1p.gradient w x‖ ^ 2 := by
      have h1 : ‖W1p.gradient w_B x‖ ≤ ‖W1p.gradient w x‖ :=
        hg ▸ norm_indicator_le_norm_self _ _
      exact sq_le_sq' (by linarith [norm_nonneg (W1p.gradient w_B x)]) h1
    have hp_eq : altPhillipsPotential Λ₁ Λ₂ γ (W1p.value w_B x) =
        clampedAltPhillipsPotential Λ₁ Λ₂ γ B (W1p.value w x) := by
      rw [hv, clampedAltPhillipsPotential_def]
    linarith
  exact huU_eq.le.trans (hmin_step.trans hwB_le_w)

private theorem setIntegral_sq_le_of_ae_abs_le {B : ℝ}
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hu_bdd : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ B) :
    ∫ x in Metric.ball 0 1, W1p.value u x ^ 2 ≤
      (√(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * B) ^ 2 := by
  have hω : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    measureReal_nonneg
  have hint_u : IntegrableOn (fun x ↦ W1p.value u x ^ 2) (Metric.ball 0 1) volume :=
    (Lp.memLp (W1p.value u)).integrable_sq
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
  calc ∫ x in Metric.ball 0 1, W1p.value u x ^ 2
      ≤ ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, B ^ 2 :=
        integral_mono_ae hint_u (integrable_const _) (hu_bdd.mono fun x hx ↦ by
          dsimp only; rw [← sq_abs (W1p.value u x)]
          exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
    _ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * B ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
    _ = (√(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hω]

/-- **Uniform `γ`-independent Log-Lipschitz estimate for bounded Alt–Phillips minimizers.**
There exists `C > 0` depending only on `n` such that for any `0 ≤ Λ₁, Λ₂`, `0 ≤ B`, `γ ∈ (0, 1)`,
and any local energy minimizer `u` of `altPhillipsPotential Λ₁ Λ₂ γ` on `B_1(0)` with `|u| ≤ B`
almost everywhere, its precise representative satisfies uniform `L^∞` and Log-Lipschitz bounds on
`closedBall 0 (1 / 2)` independent of `γ`. -/
theorem exists_logLipschitz_closedBall_half_altPhillips (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Λ₁ Λ₂ γ B : ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ Λ₁ → 0 ≤ Λ₂ → γ ∈ Set.Ioo 0 1 → 0 ≤ B →
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ B) →
        IsLocalEnergyMinimizer (fun _ t ↦ altPhillipsPotential Λ₁ Λ₂ γ t) u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let K := √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * B +
          √((Λ₁ + Λ₂) * max B 1)
        (∀ x ∈ Metric.closedBall 0 (1 / 2), |uRep x| ≤ C * K) ∧
        (∀ x ∈ Metric.closedBall 0 (1 / 2), ∀ y ∈ Metric.closedBall 0 (1 / 2), x ≠ y →
          |uRep x - uRep y| ≤ C * K * ‖x - y‖ * Real.log (2 / ‖x - y‖)) := by
  obtain ⟨C, hC, hhalf⟩ := exists_logLipschitz_closedBall_half_two_div_autonomous n
  refine ⟨C, hC, fun {Λ₁ Λ₂ γ B u} hΛ₁ hΛ₂ hγ hB hu_bdd hu_min ↦ ?_⟩
  let M : ℝ := (Λ₁ + Λ₂) * max B 1
  have hM : 0 ≤ M := mul_nonneg (add_nonneg hΛ₁ hΛ₂) (zero_le_one.trans (le_max_right B 1))
  have hcl_min := isLocalEnergyMinimizer_clampedAltPhillipsPotential_of_ae_abs_le
    hΛ₁ hΛ₂ hγ.1.le hγ.2.le hB hu_bdd hu_min
  obtain ⟨hpt, hlip⟩ := hhalf hM (measurable_clampedAltPhillipsPotential Λ₁ Λ₂ γ B)
    (abs_clampedAltPhillipsPotential_le hΛ₁ hΛ₂ hγ.1.le hγ.2.le hB) hcl_min
  have hL_nn : 0 ≤ √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * B :=
    by positivity
  have hN_le : √(∫ y in Metric.ball 0 1, W1p.value u y ^ 2) + √M ≤
      √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * B + √M :=
    add_le_add
      ((Real.sqrt_le_sqrt (setIntegral_sq_le_of_ae_abs_le hu_bdd)).trans_eq
        (Real.sqrt_sq hL_nn)) le_rfl
  refine ⟨fun x hx ↦ (hpt x hx).trans (mul_le_mul_of_nonneg_left hN_le hC.le),
    fun x hx y hy hne ↦ ?_⟩
  have hln_nn : 0 ≤ ‖x - y‖ * Real.log (2 / ‖x - y‖) := by
    have hx' := hx; have hy' := hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx' hy'
    exact mul_nonneg (norm_nonneg _) ((Real.log_pos one_lt_two).le.trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ (norm_sub_pos_iff.2 hne)).2
        (by linarith [norm_sub_le x y]))))
  calc |TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x -
          TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) y|
      ≤ C * (√(∫ z in Metric.ball 0 1, W1p.value u z ^ 2) + √M) *
          (‖x - y‖ * Real.log (2 / ‖x - y‖)) := by linarith [hlip x hx y hy hne]
    _ ≤ C * (√(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * B + √M) *
          (‖x - y‖ * Real.log (2 / ‖x - y‖)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le hC.le) hln_nn
    _ = _ := by ring

/-- **Uniform subsequential precompactness on `closedBall 0 (1 / 2)` for bounded Alt–Phillips
minimizers across exponents `γ_k ∈ (0, 1)` (in particular as `γ_k → 0⁺`).** -/
theorem exists_subseq_tendstoUniformlyOn_closedBall_half_altPhillips
    {Λ₁ Λ₂ B : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂) (hB : 0 ≤ B)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Ioo 0 1)
    {u : ℕ → W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hu_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value (u k) x| ≤ B)
    (hu_min : ∀ k, IsLocalEnergyMinimizer (fun _ t ↦ altPhillipsPotential Λ₁ Λ₂ (γ k) t) (u k)) :
    ∃ C : ℝ, 0 < C ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ u₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        let K := √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * B +
          √((Λ₁ + Λ₂) * max B 1)
        ContinuousOn u₀ (Metric.closedBall 0 (1 / 2)) ∧
        TendstoUniformlyOn
          (fun k ↦ TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u (ψ k))))
          u₀ atTop (Metric.closedBall 0 (1 / 2)) ∧
        (∀ x ∈ Metric.closedBall 0 (1 / 2), |u₀ x| ≤ C * K) ∧
        (∀ x ∈ Metric.closedBall 0 (1 / 2), ∀ y ∈ Metric.closedBall 0 (1 / 2), x ≠ y →
          |u₀ x - u₀ y| ≤ C * K * ‖x - y‖ * Real.log (2 / ‖x - y‖)) := by
  let L : ℝ := √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * B
  let M : ℝ := (Λ₁ + Λ₂) * max B 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := mul_nonneg (add_nonneg hΛ₁ hΛ₂) (zero_le_one.trans (le_max_right B 1))
  let σ_cl : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ :=
    fun k _ t ↦ clampedAltPhillipsPotential Λ₁ Λ₂ (γ k) B t
  have hσ_meas : ∀ k, Measurable (Function.uncurry (σ_cl k)) := fun k ↦
    (measurable_clampedAltPhillipsPotential Λ₁ Λ₂ (γ k) B).comp measurable_snd
  have hσ_bdd : ∀ k x t, |σ_cl k x t| ≤ M := fun k _ t ↦
    abs_clampedAltPhillipsPotential_le hΛ₁ hΛ₂ (hγ k).1.le (hγ k).2.le hB t
  have hcl_min : ∀ k, IsLocalEnergyMinimizer (σ_cl k) (u k) := fun k ↦
    isLocalEnergyMinimizer_clampedAltPhillipsPotential_of_ae_abs_le
      hΛ₁ hΛ₂ (hγ k).1.le (hγ k).2.le hB (hu_bdd k) (hu_min k)
  have hul2 : ∀ k, ∫ y in Metric.ball 0 1, W1p.value (u k) y ^ 2 ≤ L ^ 2 := fun k ↦
    setIntegral_sq_le_of_ae_abs_le (hu_bdd k)
  obtain ⟨_, -, ψ, hψ, u₀, hu₀_cont, hunif, -, -⟩ :=
    exists_subseq_tendstoUniformlyOn_closedBall_of_isLocalEnergyMinimizer
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hL hM hσ_meas hσ_bdd hcl_min hul2
  obtain ⟨C, hC, hAP⟩ := exists_logLipschitz_closedBall_half_altPhillips n
  refine ⟨C, hC, ψ, hψ, u₀, hu₀_cont, hunif, fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
  · exact le_of_tendsto (hunif.tendsto_at hx).abs (Eventually.of_forall fun k ↦
      (hAP hΛ₁ hΛ₂ (hγ (ψ k)) hB (hu_bdd (ψ k)) (hu_min (ψ k))).1 x hx)
  · exact le_of_tendsto (((hunif.tendsto_at hx).sub (hunif.tendsto_at hy)).abs)
      (Eventually.of_forall fun k ↦
        (hAP hΛ₁ hΛ₂ (hγ (ψ k)) hB (hu_bdd (ψ k)) (hu_min (ψ k))).2 x hx y hy hne)

end UniformPrecompactness

end Papers.arxiv_2508_14736

end

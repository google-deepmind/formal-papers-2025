module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.ConsensusBased.Basic
public import PaperLib.Optimization.InputConvexNetwork.Partial

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Consensus-Based Optimization Dynamics and Variance Contraction

Formalization of the finite-particle Consensus-Based Optimization (CBO) scheme, Gibbs–Boltzmann
consensus weights, Gaussian moment identities, and the dimension-free variance contraction
condition $2\lambda > \tilde{\sigma}^2$ from Section 3 of De Deyn, Herty, and Samaey,
*Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based Optimization*
(`arXiv:2511.21466v3`). All results are proved under standard Lean axioms.

## Main declarations

* `cboWeights`, `cboConsensusPoint`, `cboConsensusPoint_eq_softminPoint`,
  `cboConsensusPoint_eq_empirical_ratio`, `cboConsensusPoint_weighted_sq_identity`:
  Gibbs–Boltzmann weights and empirical consensus point.
* `cboParticleStep`, `cboStep`, `cboIterates`: anisotropic Euler–Maruyama CBO particle updates and
  ensemble trajectories (using `Optimization.hadamard`).
* `expected_cboParticleStep`, `expected_coord_mul_cboParticleStep_sub`,
  `expected_norm_sq_cboParticleStep_sub`, `stdGaussian_coord_moments`: first- and second-moment
  identities under centered uncorrelated unit-variance and standard Gaussian noise.
* `cbo_contraction_factor_lt_one_iff`, `exists_dt_cbo_contraction`,
  `ensembleVariance`, `ensembleVariance_le_avg_sq_dist`, `expected_ensembleVariance_cboStep_le`:
  dimension-free variance contraction bound relative to `ConsensusBased.empiricalMean`.

## Source correspondence

* Anisotropic CBO discretization `\eqref{cbo:sde}`, empirical consensus point
  `\eqref{cbo:consensus_point}`, and Carrillo et al. (2021) consensus condition
  $2\lambda > \tilde{\sigma}^2$: `cboWeights`, `cboConsensusPoint`, `cboParticleStep`, `cboStep`,
  `expected_norm_sq_cboParticleStep_sub`, `exists_dt_cbo_contraction`,
  `expected_ensembleVariance_cboStep_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### Consensus-Based Optimization Dynamics and Contraction -/

section ConsensusBasedOptimization

/-- Gibbs–Boltzmann particle weight `β(θ_n) = exp(-α R(θ_n)) / ∑_{m} exp(-α R(θ_m))` for
inverse temperature `α` and objective `R`. -/
noncomputable def cboWeights {Θ : Type*} {N : ℕ} (α : ℝ) (R : Θ → ℝ)
    (θ : Fin N → Θ) (n : Fin N) : ℝ :=
  Real.exp (-α * R (θ n)) / ∑ m : Fin N, Real.exp (-α * R (θ m))

lemma cboWeights_def {Θ : Type*} {N : ℕ} (α : ℝ) (R : Θ → ℝ) (θ : Fin N → Θ) (n : Fin N) :
    cboWeights α R θ n = Real.exp (-α * R (θ n)) / ∑ m : Fin N, Real.exp (-α * R (θ m)) := rfl
theorem cboWeights_eq_softmax {Θ : Type*} {N : ℕ} (α : ℝ) (R : Θ → ℝ)
    (θ : Fin N → Θ) (n : Fin N) :
    cboWeights α R θ n = Finset.univ.softmax (fun m : Fin N ↦ -α * R (θ m)) n := rfl
theorem cboWeights_nonneg {Θ : Type*} {N : ℕ} (α : ℝ) (R : Θ → ℝ) (θ : Fin N → Θ) (n : Fin N) :
    0 ≤ cboWeights α R θ n := by
  rw [cboWeights_eq_softmax]; exact Finset.softmax_nonneg Finset.univ _ n
theorem cboWeights_pos {Θ : Type*} {N : ℕ} (hN : 0 < N) (α : ℝ) (R : Θ → ℝ)
    (θ : Fin N → Θ) (n : Fin N) : 0 < cboWeights α R θ n := by
  rw [cboWeights_eq_softmax]; exact Finset.softmax_pos ⟨⟨0, hN⟩, Finset.mem_univ _⟩ _ n
theorem cboWeights_le_one {Θ : Type*} {N : ℕ} (α : ℝ) (R : Θ → ℝ) (θ : Fin N → Θ) (n : Fin N) :
    cboWeights α R θ n ≤ 1 := by
  rw [cboWeights_eq_softmax]; exact Finset.softmax_le_one _ (Finset.mem_univ n)
theorem sum_cboWeights_eq_one {Θ : Type*} {N : ℕ} (hN : 0 < N) (α : ℝ) (R : Θ → ℝ)
    (θ : Fin N → Θ) : ∑ n : Fin N, cboWeights α R θ n = 1 := by
  simp_rw [cboWeights_eq_softmax]; exact Finset.sum_softmax ⟨⟨0, hN⟩, Finset.mem_univ _⟩ _
theorem isSimplexWeightOn_cboWeights {Θ : Type*} {N : ℕ} (hN : 0 < N) (α : ℝ) (R : Θ → ℝ)
    (θ : Fin N → Θ) : Finset.univ.IsSimplexWeightOn (cboWeights α R θ) :=
  ⟨fun n _ ↦ cboWeights_nonneg α R θ n, sum_cboWeights_eq_one hN α R θ⟩

theorem cboWeights_add_const {Θ : Type*} {N : ℕ} (α : ℝ) (R : Θ → ℝ) (c : ℝ)
    (θ : Fin N → Θ) : cboWeights α (fun x ↦ R x + c) θ = cboWeights α R θ := by
  have hshift : (fun m : Fin N ↦ -α * (R (θ m) + c)) = fun m ↦ (-α * R (θ m)) + (-α * c) :=
    funext fun m ↦ by ring
  ext n; rw [cboWeights_eq_softmax, hshift, Finset.softmax_add_const, ← cboWeights_eq_softmax]

/-- Empirical CBO consensus point `V = ∑_{n} β(θ_n) • θ_n` in `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def cboConsensusPoint {D N : ℕ} (α : ℝ) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  ∑ n : Fin N, cboWeights α R θ n • θ n

lemma cboConsensusPoint_def {D N : ℕ} (α : ℝ) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) :
    cboConsensusPoint α R θ = ∑ n : Fin N, cboWeights α R θ n • θ n := rfl

theorem cboConsensusPoint_eq_softminPoint {D N : ℕ} (α : ℝ) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) :
    cboConsensusPoint α R θ = ConsensusBased.softminPoint R α θ := by
  rw [cboConsensusPoint_def, ConsensusBased.softminPoint_def]
  have hpot : (fun m : Fin N ↦ -α * R (θ m)) = fun m ↦ -(α * R (θ m)) := funext fun m ↦ by ring
  exact Finset.sum_congr rfl fun n _ ↦ by rw [cboWeights_eq_softmax, hpot]

theorem cboConsensusPoint_eq_empirical_ratio {D N : ℕ} (hN : 0 < N) (α : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin D)) :
    cboConsensusPoint α R θ =
      ((N : ℝ)⁻¹ * ∑ m : Fin N, Real.exp (-α * R (θ m)))⁻¹ •
        ((N : ℝ)⁻¹ • ∑ n : Fin N, Real.exp (-α * R (θ n)) • θ n) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [cboConsensusPoint_def, smul_smul, mul_inv, inv_inv,
    mul_right_comm (N : ℝ) _ (N : ℝ)⁻¹, mul_inv_cancel₀ hN_ne, one_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [cboWeights_def, div_eq_inv_mul, smul_smul]

theorem cboConsensusPoint_add_const {D N : ℕ} (α : ℝ) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (c : ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin D)) :
    cboConsensusPoint α (fun x ↦ R x + c) θ = cboConsensusPoint α R θ := by
  simp_rw [cboConsensusPoint_def, cboWeights_add_const]

theorem cboConsensusPoint_mem_convexHull {D N : ℕ} (hN : 0 < N) (α : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin D)) :
    cboConsensusPoint α R θ ∈ convexHull ℝ (Set.range θ) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  rw [cboConsensusPoint_eq_softminPoint]
  exact ConsensusBased.softminPoint_mem_convexHull R α θ

/-- Weighted Fréchet-mean characterization of `cboConsensusPoint`: for `0 < N` and any `v`,
`∑ n, β(θ_n) ‖v - θ_n‖^2 = ‖v - V‖^2 + ∑ n, β(θ_n) ‖V - θ_n‖^2`. -/
theorem cboConsensusPoint_weighted_sq_identity {D N : ℕ} (hN : 0 < N) (α : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin D))
    (v : EuclideanSpace ℝ (Fin D)) :
    ∑ n : Fin N, cboWeights α R θ n * ‖v - θ n‖ ^ 2 =
      ‖v - cboConsensusPoint α R θ‖ ^ 2 +
        ∑ n : Fin N, cboWeights α R θ n * ‖cboConsensusPoint α R θ - θ n‖ ^ 2 := by
  set w : Fin N → ℝ := cboWeights α R θ
  set V : EuclideanSpace ℝ (Fin D) := cboConsensusPoint α R θ
  have hw1 : ∑ n : Fin N, w n = 1 := sum_cboWeights_eq_one hN α R θ
  have hmean : ∑ n : Fin N, w n • (V - θ n) = 0 := by
    rw [Finset.sum_congr rfl fun n _ ↦ smul_sub (w n) V (θ n), Finset.sum_sub_distrib,
      ← Finset.sum_smul, hw1, one_smul]
    exact sub_self V
  have hcross : ∑ n : Fin N, w n * ⟪v - V, V - θ n⟫ = 0 := by
    have hinner :
        ∑ n : Fin N, w n * ⟪v - V, V - θ n⟫ = ⟪v - V, ∑ n : Fin N, w n • (V - θ n)⟫ := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun n _ ↦ (real_inner_smul_right _ _ _).symm
    rw [hinner, hmean, inner_zero_right]
  have hexp : ∀ n : Fin N,
      w n * ‖v - θ n‖ ^ 2 =
        w n * ‖v - V‖ ^ 2 + 2 * (w n * ⟪v - V, V - θ n⟫) + w n * ‖V - θ n‖ ^ 2 := by
    intro n
    have hsub : v - θ n = (v - V) + (V - θ n) := by abel
    rw [hsub, norm_add_sq_real]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, ← Finset.mul_sum,
    hcross, mul_zero, add_zero]

/-- Single-particle discretized anisotropic CBO update
`θ' = θ - λ Δt (θ - V) + σ √Δt (θ - V) ⊙ ξ`. -/
noncomputable def cboParticleStep {D : ℕ} (dt lam sigma : ℝ)
    (θ V ξ : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  θ - (lam * dt) • (θ - V) +
    (sigma * Real.sqrt dt) • WithLp.toLp 2 (Optimization.hadamard (θ - V).ofLp ξ.ofLp)

lemma cboParticleStep_def {D : ℕ} (dt lam sigma : ℝ) (θ V ξ : EuclideanSpace ℝ (Fin D)) :
    cboParticleStep dt lam sigma θ V ξ =
      θ - (lam * dt) • (θ - V) +
        (sigma * Real.sqrt dt) • WithLp.toLp 2 (Optimization.hadamard (θ - V).ofLp ξ.ofLp) := rfl
@[simp, grind =] lemma cboParticleStep_apply {D : ℕ} (dt lam sigma : ℝ)
    (θ V ξ : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    cboParticleStep dt lam sigma θ V ξ i =
      θ i - lam * dt * (θ i - V i) + sigma * Real.sqrt dt * ((θ i - V i) * ξ i) := by
  simp [cboParticleStep_def, mul_assoc]
@[simp] theorem cboParticleStep_self {D : ℕ} (dt lam sigma : ℝ) (θ ξ : EuclideanSpace ℝ (Fin D)) :
    cboParticleStep dt lam sigma θ θ ξ = θ := by
  ext i
  simp [cboParticleStep_def, Optimization.hadamard_apply]

theorem cboParticleStep_eq_eulerMaruyamaStep {D : ℕ} (dt lam sigma : ℝ)
    (θ V ξ : EuclideanSpace ℝ (Fin D)) :
    cboParticleStep dt lam sigma θ V ξ =
      ConsensusBased.eulerMaruyamaStep dt lam sigma id
        ConsensusBased.anisotropicDiffusionMatrix θ V (-ξ) := by
  ext i
  simp [cboParticleStep_apply, ConsensusBased.eulerMaruyamaStep_apply,
    ConsensusBased.anisotropicDiffusionMatrix_def, Matrix.mulVec_diagonal]
  ring

/-- Ensemble CBO update step `cboStep` for `N` particles in `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def cboStep {D N : ℕ} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) : EuclideanSpace ℝ (Fin D) :=
  cboParticleStep dt lam sigma (θ n) (cboConsensusPoint α R θ) (ξ n)

lemma cboStep_def {D N : ℕ} (α dt lam sigma : ℝ) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ ξ : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    cboStep α dt lam sigma R θ ξ n =
      cboParticleStep dt lam sigma (θ n) (cboConsensusPoint α R θ) (ξ n) := rfl

/-- Multi-step CBO particle ensemble trajectory `k ↦ Fin N → EuclideanSpace ℝ (Fin D)`. -/
noncomputable def cboIterates {D N : ℕ} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) : ℕ → Fin N → EuclideanSpace ℝ (Fin D)
  | 0 => θ₀
  | k + 1 => cboStep α dt lam sigma R (cboIterates α dt lam sigma R θ₀ ξ k) (ξ k)

@[simp] lemma cboIterates_zero {D N : ℕ} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) :
    cboIterates α dt lam sigma R θ₀ ξ 0 = θ₀ := rfl
@[simp] lemma cboIterates_succ {D N : ℕ} (α dt lam sigma : ℝ)
    (R : EuclideanSpace ℝ (Fin D) → ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    cboIterates α dt lam sigma R θ₀ ξ (k + 1) =
      cboStep α dt lam sigma R (cboIterates α dt lam sigma R θ₀ ξ k) (ξ k) := rfl

private lemma euclidean_eq_sum_single {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) :
    u = ∑ i : Fin D, u i • EuclideanSpace.single i (1 : ℝ) := by
  classical
  ext j
  have horth := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin D))
  have h1 : ⟪EuclideanSpace.single j (1 : ℝ), u⟫ =
      ⟪EuclideanSpace.single j (1 : ℝ), ∑ i : Fin D, u i • EuclideanSpace.single i (1 : ℝ)⟫ := by
    rw [inner_sum]
    simp_rw [real_inner_smul_right, horth]
    simp [EuclideanSpace.inner_single_left]
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h1

/-- **Expectation of a single CBO step**: under centered noise (`E[ξ_i] = 0`), the expected
position after one CBO step is `(1 - λ Δt) θ + λ Δt V`. -/
theorem expected_cboParticleStep {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (dt lam sigma : ℝ) (θ V : EuclideanSpace ℝ (Fin D))
    {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    (hξ_int : ∀ i : Fin D, Integrable (fun ω ↦ ξ ω i) P)
    (hξ_mean : ∀ i : Fin D, ∫ ω, ξ ω i ∂P = 0) :
    ∫ ω, cboParticleStep dt lam sigma θ V (ξ ω) ∂P =
      (1 - lam * dt) • θ + (lam * dt) • V := by
  have hdecomp : ∀ ω : Ω,
      cboParticleStep dt lam sigma θ V (ξ ω) =
        ((1 - lam * dt) • θ + (lam * dt) • V) +
          ∑ i : Fin D, (sigma * Real.sqrt dt * (θ i - V i) * ξ ω i) •
            EuclideanSpace.single i (1 : ℝ) := fun ω ↦ by
    have hdet : θ - (lam * dt) • (θ - V) = (1 - lam * dt) • θ + (lam * dt) • V := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hnoise :
        (sigma * Real.sqrt dt) • WithLp.toLp 2 (Optimization.hadamard (θ - V).ofLp (ξ ω).ofLp) =
        ∑ i : Fin D, (sigma * Real.sqrt dt * (θ i - V i) * ξ ω i) •
          EuclideanSpace.single i (1 : ℝ) := by
      conv_lhs =>
        rw [euclidean_eq_sum_single (WithLp.toLp 2 (Optimization.hadamard (θ - V).ofLp (ξ ω).ofLp)),
          Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [PiLp.toLp_apply, Optimization.hadamard_apply, PiLp.sub_apply, smul_smul]; ring_nf
    rw [cboParticleStep_def, hdet, hnoise]
  simp_rw [hdecomp]
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin D)),
      Integrable (fun ω ↦ (sigma * Real.sqrt dt * (θ i - V i) * ξ ω i) •
        EuclideanSpace.single i (1 : ℝ)) P :=
    fun i _ ↦ ((hξ_int i).const_mul _).smul_const _
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ hint_i),
    integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ hint_i]
  have hzero : ∑ i : Fin D, ∫ ω,
      (sigma * Real.sqrt dt * (θ i - V i) * ξ ω i) • EuclideanSpace.single i (1 : ℝ) ∂P = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_smul_const, integral_const_mul, hξ_mean i, mul_zero, zero_smul]
  rw [hzero, add_zero]

/-- Coordinatewise second-moment and off-diagonal covariance of `cboParticleStep - V` under
centered uncorrelated unit-variance noise (`E[ξ_i] = 0`, `E[ξ_i ξ_j] = δ_{ij}`). -/
theorem expected_coord_mul_cboParticleStep_sub {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {dt : ℝ} (hdt : 0 ≤ dt) (lam sigma : ℝ)
    (θ V : EuclideanSpace ℝ (Fin D)) {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    (hξ_int : ∀ i : Fin D, Integrable (fun ω ↦ ξ ω i) P)
    (hξ_prod_int : ∀ i j : Fin D, Integrable (fun ω ↦ ξ ω i * ξ ω j) P)
    (hξ_mean : ∀ i : Fin D, ∫ ω, ξ ω i ∂P = 0)
    (hξ_cov : ∀ i j : Fin D, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0) (i j : Fin D) :
    ∫ ω, (cboParticleStep dt lam sigma θ V (ξ ω) i - V i) *
      (cboParticleStep dt lam sigma θ V (ξ ω) j - V j) ∂P =
      ((1 - lam * dt) ^ 2 + if i = j then sigma ^ 2 * dt else 0) * (θ i - V i) * (θ j - V j) := by
  have hexp : ∀ ω : Ω,
      (cboParticleStep dt lam sigma θ V (ξ ω) i - V i) *
        (cboParticleStep dt lam sigma θ V (ξ ω) j - V j) =
        ((1 - lam * dt) ^ 2 * (θ i - V i) * (θ j - V j)) +
          ((1 - lam * dt) * sigma * Real.sqrt dt * (θ i - V i) * (θ j - V j)) * ξ ω j +
          ((1 - lam * dt) * sigma * Real.sqrt dt * (θ i - V i) * (θ j - V j)) * ξ ω i +
          (sigma ^ 2 * (Real.sqrt dt ^ 2) * (θ i - V i) * (θ j - V j)) * (ξ ω i * ξ ω j) :=
    fun ω ↦ by rw [cboParticleStep_apply, cboParticleStep_apply]; ring
  simp_rw [hexp]
  rw [integral_add, integral_add, integral_add]
  · rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, hξ_mean j, hξ_mean i, hξ_cov i j, Real.sq_sqrt hdt]
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]
  · exact integrable_const _
  · exact (hξ_int j).const_mul _
  · exact (integrable_const _).add ((hξ_int j).const_mul _)
  · exact (hξ_int i).const_mul _
  · exact ((integrable_const _).add ((hξ_int j).const_mul _)).add ((hξ_int i).const_mul _)
  · exact (hξ_prod_int i j).const_mul _

/-- **Expected squared distance to consensus after one CBO step**: under centered unit-variance
noise (`E[ξ_i] = 0`, `E[ξ_i^2] = 1`) and `0 ≤ Δt`,
`E[‖θ' - V‖^2] = ((1 - λ Δt)^2 + σ^2 Δt) ‖θ - V‖^2`. -/
theorem expected_norm_sq_cboParticleStep_sub {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {dt : ℝ} (hdt : 0 ≤ dt) (lam sigma : ℝ)
    (θ V : EuclideanSpace ℝ (Fin D)) {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    (hξ_int : ∀ i : Fin D, Integrable (fun ω ↦ ξ ω i) P)
    (hξ_sq : ∀ i : Fin D, Integrable (fun ω ↦ ξ ω i ^ 2) P)
    (hξ_mean : ∀ i : Fin D, ∫ ω, ξ ω i ∂P = 0)
    (hξ_var : ∀ i : Fin D, ∫ ω, ξ ω i ^ 2 ∂P = 1) :
    ∫ ω, ‖cboParticleStep dt lam sigma θ V (ξ ω) - V‖ ^ 2 ∂P =
      ((1 - lam * dt) ^ 2 + sigma ^ 2 * dt) * ‖θ - V‖ ^ 2 := by
  have hexp : ∀ ω : Ω,
      ‖cboParticleStep dt lam sigma θ V (ξ ω) - V‖ ^ 2 =
        ∑ i : Fin D,
          (((1 - lam * dt) ^ 2 * (θ i - V i) ^ 2) +
            (2 * (1 - lam * dt) * sigma * Real.sqrt dt * (θ i - V i) ^ 2) * ξ ω i +
            (sigma ^ 2 * dt * (θ i - V i) ^ 2) * (ξ ω i ^ 2)) := fun ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, cboParticleStep_apply]
    have hsq_dt : Real.sqrt dt ^ 2 = dt := Real.sq_sqrt hdt
    calc
      (θ i - lam * dt * (θ i - V i) + sigma * Real.sqrt dt * ((θ i - V i) * ξ ω i) - V i) ^ 2
        = (1 - lam * dt) ^ 2 * (θ i - V i) ^ 2 +
            2 * (1 - lam * dt) * sigma * Real.sqrt dt * (θ i - V i) ^ 2 * ξ ω i +
            sigma ^ 2 * (Real.sqrt dt ^ 2) * (θ i - V i) ^ 2 * (ξ ω i ^ 2) := by ring
      _ = _ := by rw [hsq_dt]
  simp_rw [hexp]
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin D)), Integrable (fun ω ↦
      ((1 - lam * dt) ^ 2 * (θ i - V i) ^ 2) +
        (2 * (1 - lam * dt) * sigma * Real.sqrt dt * (θ i - V i) ^ 2) * ξ ω i +
        (sigma ^ 2 * dt * (θ i - V i) ^ 2) * (ξ ω i ^ 2)) P := fun i _ ↦
    ((integrable_const _).add ((hξ_int i).const_mul _)).add ((hξ_sq i).const_mul _)
  rw [integral_finsetSum Finset.univ hint_i]
  have hterm : ∀ i : Fin D,
      (∫ ω, (((1 - lam * dt) ^ 2 * (θ i - V i) ^ 2) +
        (2 * (1 - lam * dt) * sigma * Real.sqrt dt * (θ i - V i) ^ 2) * ξ ω i +
        (sigma ^ 2 * dt * (θ i - V i) ^ 2) * (ξ ω i ^ 2)) ∂P) =
        ((1 - lam * dt) ^ 2 + sigma ^ 2 * dt) * (θ i - V i) ^ 2 := fun i ↦ by
    rw [integral_add, integral_add]
    · rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        hξ_mean i, hξ_var i]; ring
    · exact integrable_const _
    · exact (hξ_int i).const_mul _
    · exact (integrable_const _).add ((hξ_int i).const_mul _)
    · exact (hξ_sq i).const_mul _
  simp_rw [hterm, ← Finset.mul_sum, ← PiLp.sub_apply, ← EuclideanSpace.real_norm_sq_eq]

/-- **Standard multivariate Gaussian noise satisfies the CBO moment and covariance conditions**:
under `stdGaussian (EuclideanSpace ℝ (Fin D))`, coordinates have mean `0`, variance `1`, and zero
off-diagonal covariance. -/
theorem stdGaussian_coord_moments {D : ℕ} (i j : Fin D) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ x i)
      (stdGaussian (EuclideanSpace ℝ (Fin D))) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ x i * x j)
      (stdGaussian (EuclideanSpace ℝ (Fin D))) ∧
    (∫ x : EuclideanSpace ℝ (Fin D), x i ∂stdGaussian (EuclideanSpace ℝ (Fin D)) = 0) ∧
    (∫ x : EuclideanSpace ℝ (Fin D), x i * x j ∂stdGaussian (EuclideanSpace ℝ (Fin D)) =
      if i = j then 1 else 0) := by
  let P := stdGaussian (EuclideanSpace ℝ (Fin D))
  let L : Fin D → StrongDual ℝ (EuclideanSpace ℝ (Fin D)) :=
    fun k ↦ innerSL ℝ (EuclideanSpace.single k (1 : ℝ))
  have hL_eval : ∀ k : Fin D, (fun x : EuclideanSpace ℝ (Fin D) ↦ x k) = L k ∘ id := by
    intro k; ext x; simp [L, EuclideanSpace.inner_single_left]
  have hint_i : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ x i) P := by
    rw [hL_eval i]; exact (L i).integrable_comp IsGaussian.integrable_id
  have hmem_i : MemLp (fun x : EuclideanSpace ℝ (Fin D) ↦ x i) 2 P := by
    rw [hL_eval i]; exact (L i).comp_memLp' IsGaussian.memLp_two_id
  have hmem_j : MemLp (fun x : EuclideanSpace ℝ (Fin D) ↦ x j) 2 P := by
    rw [hL_eval j]; exact (L j).comp_memLp' IsGaussian.memLp_two_id
  have hint_prod : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ x i * x j) P :=
    hmem_i.integrable_mul hmem_j
  have hmean_i : ∫ x : EuclideanSpace ℝ (Fin D), x i ∂P = 0 := by
    rw [hL_eval i]; exact integral_strongDual_stdGaussian (L i)
  have hmean_j : ∫ x : EuclideanSpace ℝ (Fin D), x j ∂P = 0 := by
    rw [hL_eval j]; exact integral_strongDual_stdGaussian (L j)
  have hcov : ∫ x : EuclideanSpace ℝ (Fin D), x i * x j ∂P = if i = j then 1 else 0 := by
    have h1 := covariance_eval_multivariateGaussian (μ := 0) (S := (1 : Matrix (Fin D) (Fin D) ℝ))
      Matrix.PosSemidef.one i j
    rw [multivariateGaussian_zero_one, covariance_eq_sub hmem_i hmem_j] at h1
    simp only [hmean_i, hmean_j, mul_zero, sub_zero, Matrix.one_apply] at h1
    exact h1
  exact ⟨hint_i, hint_prod, hmean_i, hcov⟩

theorem cbo_contraction_factor_lt_one_iff {dt lam sigma : ℝ} (hdt : 0 < dt) :
    (1 - lam * dt) ^ 2 + sigma ^ 2 * dt < 1 ↔ lam ^ 2 * dt < 2 * lam - sigma ^ 2 := by
  have hid : (1 - lam * dt) ^ 2 + sigma ^ 2 * dt - 1 =
      dt * (lam ^ 2 * dt - (2 * lam - sigma ^ 2)) := by ring
  constructor
  · intro hlt
    have hfac := (mul_neg_iff.mp
      (by linarith : dt * (lam ^ 2 * dt - (2 * lam - sigma ^ 2)) < 0)).resolve_right
      (fun h ↦ not_lt.mpr hdt.le h.1)
    linarith [hfac.2]
  · intro hlt
    have hneg : dt * (lam ^ 2 * dt - (2 * lam - sigma ^ 2)) < 0 :=
      mul_neg_of_pos_of_neg hdt (by linarith)
    linarith

/-- **Dimension-free Carrillo et al. (2021) consensus condition**: whenever `0 < λ` and
`σ^2 < 2 λ` (independent of dimension `D`), there exists `Δt₀ > 0` such that for all
`0 < Δt < Δt₀`, the CBO variance contraction factor satisfies `0 ≤ (1 - λ Δt)^2 + σ^2 Δt < 1`. -/
theorem exists_dt_cbo_contraction {lam sigma : ℝ} (hlam : 0 < lam) (hcond : sigma ^ 2 < 2 * lam) :
    ∃ dt₀ > 0, ∀ dt : ℝ, 0 < dt → dt < dt₀ →
      0 ≤ (1 - lam * dt) ^ 2 + sigma ^ 2 * dt ∧ (1 - lam * dt) ^ 2 + sigma ^ 2 * dt < 1 := by
  refine ⟨(2 * lam - sigma ^ 2) / lam ^ 2, div_pos (sub_pos.mpr hcond) (sq_pos_of_pos hlam),
    fun dt hdt hdt_lt ↦ ⟨add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hdt.le), ?_⟩⟩
  rw [cbo_contraction_factor_lt_one_iff hdt]
  exact (lt_div_iff₀' (sq_pos_of_pos hlam)).mp hdt_lt

/-- Unweighted particle ensemble variance `Var(θ) = N⁻¹ ∑_{n} ‖θ_n - θ̄‖^2` around
`ConsensusBased.empiricalMean θ`. -/
noncomputable def ensembleVariance {D N : ℕ} (θ : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, ‖θ n - ConsensusBased.empiricalMean θ‖ ^ 2

lemma ensembleVariance_def {D N : ℕ} (θ : Fin N → EuclideanSpace ℝ (Fin D)) :
    ensembleVariance θ = (N : ℝ)⁻¹ * ∑ n : Fin N, ‖θ n - ConsensusBased.empiricalMean θ‖ ^ 2 :=
  rfl

theorem ensembleVariance_le_avg_sq_dist {D N : ℕ} (hN : 0 < N)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) (V : EuclideanSpace ℝ (Fin D)) :
    ensembleVariance θ ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, ‖θ n - V‖ ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set m := ConsensusBased.empiricalMean θ
  have hmean : ∑ n : Fin N, (θ n - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [m]
    rw [ConsensusBased.empiricalMean_def, smul_smul, mul_inv_cancel₀ hN_ne, one_smul, sub_self]
  have hcross : ∑ n : Fin N, ⟪θ n - m, m - V⟫ = 0 := by
    rw [← sum_inner, hmean, inner_zero_left]
  have hexp : ∀ n : Fin N,
      ‖θ n - V‖ ^ 2 = ‖θ n - m‖ ^ 2 + 2 * ⟪θ n - m, m - V⟫ + ‖m - V‖ ^ 2 := fun n ↦ by
    have hsub : θ n - V = (θ n - m) + (m - V) := by abel
    rw [hsub, norm_add_sq_real]
  rw [ensembleVariance_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Ensemble variance contraction bound for one CBO step**: under centered unit-variance noise
for each particle and `0 ≤ Δt`, the expected ensemble variance after one CBO step is at most
`((1 - λ Δt)^2 + σ^2 Δt)` times the average squared distance to `V^k`. -/
theorem expected_ensembleVariance_cboStep_le {D N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hN : 0 < N) (α : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (lam sigma : ℝ) (R : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin D)) {ξ : Ω → Fin N → EuclideanSpace ℝ (Fin D)}
    (hξ_int : ∀ (n : Fin N) (i : Fin D), Integrable (fun ω ↦ ξ ω n i) P)
    (hξ_sq : ∀ (n : Fin N) (i : Fin D), Integrable (fun ω ↦ ξ ω n i ^ 2) P)
    (hξ_mean : ∀ (n : Fin N) (i : Fin D), ∫ ω, ξ ω n i ∂P = 0)
    (hξ_var : ∀ (n : Fin N) (i : Fin D), ∫ ω, ξ ω n i ^ 2 ∂P = 1) :
    ∫ ω, ensembleVariance (cboStep α dt lam sigma R θ (ξ ω)) ∂P ≤
      ((1 - lam * dt) ^ 2 + sigma ^ 2 * dt) *
        ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖θ n - cboConsensusPoint α R θ‖ ^ 2) := by
  set V := cboConsensusPoint α R θ
  have hint_n : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ ‖cboParticleStep dt lam sigma (θ n) V (ξ ω n) - V‖ ^ 2) P := by
    intro n _
    have hexp : (fun ω ↦ ‖cboParticleStep dt lam sigma (θ n) V (ξ ω n) - V‖ ^ 2) =
        fun ω ↦ ∑ i : Fin D,
          (((1 - lam * dt) ^ 2 * (θ n i - V i) ^ 2) +
            (2 * (1 - lam * dt) * sigma * Real.sqrt dt * (θ n i - V i) ^ 2) * ξ ω n i +
            (sigma ^ 2 * dt * (θ n i - V i) ^ 2) * (ξ ω n i ^ 2)) := by
      ext ω; rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, cboParticleStep_apply]
      have hsq_dt : Real.sqrt dt ^ 2 = dt := Real.sq_sqrt hdt
      calc
        (θ n i - lam * dt * (θ n i - V i) +
            sigma * Real.sqrt dt * ((θ n i - V i) * ξ ω n i) - V i) ^ 2
          = (1 - lam * dt) ^ 2 * (θ n i - V i) ^ 2 +
              2 * (1 - lam * dt) * sigma * Real.sqrt dt * (θ n i - V i) ^ 2 * ξ ω n i +
              sigma ^ 2 * (Real.sqrt dt ^ 2) * (θ n i - V i) ^ 2 * (ξ ω n i ^ 2) := by ring
        _ = _ := by rw [hsq_dt]
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_const _).add ((hξ_int n i).const_mul _)).add ((hξ_sq n i).const_mul _)
  have hint_var : Integrable (fun ω ↦ ensembleVariance (cboStep α dt lam sigma R θ (ξ ω))) P := by
    have haes_c : ∀ (n : Fin N) (i : Fin D),
        AEStronglyMeasurable (fun ω ↦ cboStep α dt lam sigma R θ (ξ ω) n i) P := by
      intro n i
      have heq : (fun ω ↦ cboStep α dt lam sigma R θ (ξ ω) n i) =
          fun ω ↦ (θ n i - lam * dt * (θ n i - V i)) +
            (sigma * Real.sqrt dt * (θ n i - V i)) * ξ ω n i := by
        ext ω; dsimp only [V]; rw [cboStep_def, cboParticleStep_apply]; ring
      rw [heq]
      exact aestronglyMeasurable_const.add ((hξ_int n i).aestronglyMeasurable.const_mul _)
    have hint_sq_c : ∀ (n : Fin N) (i : Fin D),
        Integrable (fun ω ↦ (cboStep α dt lam sigma R θ (ξ ω) n i) ^ 2) P := by
      intro n i
      have heq : (fun ω ↦ (cboStep α dt lam sigma R θ (ξ ω) n i) ^ 2) =
          fun ω ↦ ((θ n i - lam * dt * (θ n i - V i)) ^ 2) +
            (2 * (θ n i - lam * dt * (θ n i - V i)) *
              (sigma * Real.sqrt dt * (θ n i - V i))) * ξ ω n i +
            ((sigma * Real.sqrt dt * (θ n i - V i)) ^ 2) * (ξ ω n i ^ 2) := by
        ext ω; dsimp only [V]; rw [cboStep_def, cboParticleStep_apply]; ring
      rw [heq]
      exact ((integrable_const _).add ((hξ_int n i).const_mul _)).add ((hξ_sq n i).const_mul _)
    have hexp_var : (fun ω ↦ ensembleVariance (cboStep α dt lam sigma R θ (ξ ω))) =
        fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, ∑ i : Fin D,
          (cboStep α dt lam sigma R θ (ξ ω) n i -
            (N : ℝ)⁻¹ * ∑ m : Fin N, cboStep α dt lam sigma R θ (ξ ω) m i) ^ 2 := by
      ext ω; rw [ensembleVariance_def]
      refine congrArg _ (Finset.sum_congr rfl fun n _ ↦ ?_)
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [ConsensusBased.empiricalMean_def, Finset.sum_apply]
    rw [hexp_var]
    refine (integrable_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    have hmean_aes : AEStronglyMeasurable
        (fun ω ↦ (N : ℝ)⁻¹ * ∑ m : Fin N, cboStep α dt lam sigma R θ (ξ ω) m i) P := by
      have hs : Integrable (fun ω ↦ ∑ m ∈ (Finset.univ : Finset (Fin N)),
          cboStep α dt lam sigma R θ (ξ ω) m i) P :=
        integrable_finsetSum Finset.univ fun m _ ↦
          ((integrable_const (1 : ℝ)).add (hint_sq_c m i)).mono' (haes_c m i)
            (ae_of_all P fun ω ↦ by
              simp only [Pi.add_apply, Real.norm_eq_abs]
              nlinarith [sq_nonneg (|cboStep α dt lam sigma R θ (ξ ω) m i| - 1),
                sq_abs (cboStep α dt lam sigma R θ (ξ ω) m i)])
      exact (hs.const_mul _).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ 2 * (cboStep α dt lam sigma R θ (ξ ω) n i) ^ 2 +
        2 * ((N : ℝ)⁻¹ ^ 2 *
          ((N : ℝ) * ∑ m : Fin N, (cboStep α dt lam sigma R θ (ξ ω) m i) ^ 2))) P :=
      ((hint_sq_c n i).const_mul 2).add
        ((((integrable_finsetSum Finset.univ fun m _ ↦
          hint_sq_c m i).const_mul _).const_mul _).const_mul 2)
    refine hdom.mono' (((haes_c n i).sub hmean_aes).pow 2) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun m ↦ cboStep α dt lam sigma R θ (ξ ω) m i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq1 : (cboStep α dt lam sigma R θ (ξ ω) n i -
        (N : ℝ)⁻¹ * ∑ m : Fin N, cboStep α dt lam sigma R θ (ξ ω) m i) ^ 2 ≤
        2 * (cboStep α dt lam sigma R θ (ξ ω) n i) ^ 2 +
          2 * ((N : ℝ)⁻¹ * ∑ m : Fin N, cboStep α dt lam sigma R θ (ξ ω) m i) ^ 2 := by
      nlinarith [sq_nonneg (cboStep α dt lam sigma R θ (ξ ω) n i +
        (N : ℝ)⁻¹ * ∑ m : Fin N, cboStep α dt lam sigma R θ (ξ ω) m i)]
    have hsq2 : ((N : ℝ)⁻¹ * ∑ m : Fin N, cboStep α dt lam sigma R θ (ξ ω) m i) ^ 2 ≤
        (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ m : Fin N, (cboStep α dt lam sigma R θ (ξ ω) m i) ^ 2) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    linarith
  calc
    ∫ ω, ensembleVariance (cboStep α dt lam sigma R θ (ξ ω)) ∂P
      ≤ ∫ ω, ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖cboStep α dt lam sigma R θ (ξ ω) n - V‖ ^ 2) ∂P := by
          refine integral_mono hint_var
            ((integrable_finsetSum Finset.univ hint_n).const_mul _) fun ω ↦ ?_
          exact ensembleVariance_le_avg_sq_dist hN _ V
    _ = (N : ℝ)⁻¹ *
          ∑ n : Fin N, ∫ ω, ‖cboParticleStep dt lam sigma (θ n) V (ξ ω n) - V‖ ^ 2 ∂P := by
          have heq :
              (fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, ‖cboStep α dt lam sigma R θ (ξ ω) n - V‖ ^ 2) =
              fun ω ↦
                (N : ℝ)⁻¹ * ∑ n : Fin N, ‖cboParticleStep dt lam sigma (θ n) V (ξ ω n) - V‖ ^ 2 :=
            rfl
          rw [heq, integral_const_mul, integral_finsetSum Finset.univ hint_n]
    _ = ((1 - lam * dt) ^ 2 + sigma ^ 2 * dt) * ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖θ n - V‖ ^ 2) := by
          have hn : ∀ n : Fin N,
              ∫ ω, ‖cboParticleStep dt lam sigma (θ n) V (ξ ω n) - V‖ ^ 2 ∂P =
                ((1 - lam * dt) ^ 2 + sigma ^ 2 * dt) * ‖θ n - V‖ ^ 2 := fun n ↦
            expected_norm_sq_cboParticleStep_sub P hdt lam sigma (θ n) V
              (hξ_int n) (hξ_sq n) (hξ_mean n) (hξ_var n)
          simp_rw [hn, ← Finset.mul_sum]; ring

end ConsensusBasedOptimization

end Papers.arxiv_2511_21466

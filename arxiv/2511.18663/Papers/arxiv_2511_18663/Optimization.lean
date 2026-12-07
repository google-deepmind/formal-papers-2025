module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, H. R. Carvajal Mora, F. J. López-Martínez, "Understanding the Role of
   Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces", arXiv:2511.18663
   (v1), https://arxiv.org/abs/2511.18663. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2511_18663.EpsoAlgorithm
public import Papers.arxiv_2511_18663.SystemModel

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Problem Formulation and Distributed Alternating Optimization for Fluid RIS

Formalization of Section 3.1 (Problem (P1)) and Section 3.2.2 (Problem (P2) and Algorithm 2;
Section 3.2.1 E-PSO position optimization is formalized in
`Papers.«arxiv-2511.18663».EpsoAlgorithm`) of J. D. Vega-Sánchez, V. H. Garzón Pacheco,
N. V. Orozco Garzón, H. R. Carvajal Mora, and F. J. López-Martínez, *Understanding the Role of
Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces*
(`main.tex`, `arXiv:2511.18663v1`), proved in Lean with standard
axioms.

## Main declarations

* **Problem (P1) — Spatial Position Selection**:
  - `Papers.«arxiv-2511.18663».feasiblePositionConfigs`,
    `Papers.«arxiv-2511.18663».mem_feasiblePositionConfigs_iff`,
    `Papers.«arxiv-2511.18663».finite_feasiblePositionConfig`: finite set and finiteness of
    feasible `M`-element FRIS configurations subject to subarea containment and minimum spacing `D`.
  - `Papers.«arxiv-2511.18663».exists_global_max_positionConfig`,
    `Papers.«arxiv-2511.18663».conventionalRisConfig_le_of_isGlobalMax`,
    `Papers.«arxiv-2511.18663».exists_global_max_subareaGrid`,
    `Papers.«arxiv-2511.18663».exists_global_max_receivedSNR_subareaGrid`,
    `Papers.«arxiv-2511.18663».epsoFullAlgorithm_le_of_isGlobalMax`: existence of a
    global maximizer for Problem (P1) whenever the feasible set is nonempty, dominance over the
    fixed Conventional RIS benchmark, and optimality bound for Algorithm 1's output.
* **Problem (P2) & Distributed Alternating Optimization (Algorithm 2)**:
  - `Papers.«arxiv-2511.18663».optimalPhaseShift`,
    `Papers.«arxiv-2511.18663».wrapPhase2Pi`,
    `Papers.«arxiv-2511.18663».optimalPhaseShiftMod2Pi`,
    `Papers.«arxiv-2511.18663».effectiveChannel_optimalPhaseShift`,
    `Papers.«arxiv-2511.18663».receivedSNR_optimalPhaseShift`,
    `Papers.«arxiv-2511.18663».receivedSNR_le_optimalPhaseShift`: closed-form coherent phase shift
    design, `[0, 2π)` modular wrapping preserving `exp(i φ_m)`, and global phase optimality for
    fixed transmit beamforming.
  - `Papers.«arxiv-2511.18663».coupledChannelVec`,
    `Papers.«arxiv-2511.18663».mrtBeamformer`,
    `Papers.«arxiv-2511.18663».sum_norm_sq_mrtBeamformer_le`,
    `Papers.«arxiv-2511.18663».receivedSNR_mrtBeamformer`,
    `Papers.«arxiv-2511.18663».receivedSNR_le_mrtBeamformer`,
    `Papers.«arxiv-2511.18663».mrtBeamformer_eq_sqrt_smul_one`,
    `Papers.«arxiv-2511.18663».receivedSNR_mrtBeamformer_eq_mul_one`: maximal ratio transmission
    (MRT) beamformer, transmit power constraint `‖w‖² ≤ P_max`, global beamforming optimality via
    Cauchy–Schwarz for fixed phase shifts, and exact `√P_max` power scaling.
  - `Papers.«arxiv-2511.18663».altOptInitW`,
    `Papers.«arxiv-2511.18663».altOptStep`,
    `Papers.«arxiv-2511.18663».altOptIter`,
    `Papers.«arxiv-2511.18663».altOptIter_power_le_one`,
    `Papers.«arxiv-2511.18663».altOptIter_snr_monotone`,
    `Papers.«arxiv-2511.18663».altOptIter_snr_le_frobenius`,
    `Papers.«arxiv-2511.18663».altOptIter_snr_tendsto`,
    `Papers.«arxiv-2511.18663».altOptFractionalIncrease`,
    `Papers.«arxiv-2511.18663».altOptIsConverged`,
    `Papers.«arxiv-2511.18663».altOptIter_fractionalIncrease_eventually_lt`,
    `Papers.«arxiv-2511.18663».altOptIter_exists_isConverged`,
    `Papers.«arxiv-2511.18663».receivedSNR_siso_global_max`: distributed alternating optimization
    algorithm, monotone SNR ascent, Frobenius channel upper bound, monotone convergence,
    fractional-increase stopping criterion and termination, and exact closed-form global
    optimality for single-antenna (`L = 1`) transmitters.

## Source correspondence

* `main.tex` (`arXiv:2511.18663v1`):
  - Section 3.1, Eq. (4): `feasiblePositionConfigs`,
    `finite_feasiblePositionConfig`, `exists_global_max_positionConfig`,
    `conventionalRisConfig_le_of_isGlobalMax`, `exists_global_max_subareaGrid`.
  - Section 3.2.2, Eq. (7) and Algorithm 2:
    `optimalPhaseShift`, `optimalPhaseShiftMod2Pi`, `receivedSNR_le_optimalPhaseShift`,
    `coupledChannelVec`, `mrtBeamformer`, `receivedSNR_le_mrtBeamformer`, `altOptInitW`,
    `altOptStep`, `altOptIter`, `altOptIter_snr_monotone`, `altOptIter_snr_le_frobenius`,
    `altOptIter_snr_tendsto`, `altOptFractionalIncrease`, `altOptIsConverged`,
    `altOptIter_fractionalIncrease_eventually_lt`, `receivedSNR_siso_global_max`.

## Formalization notes

* Section 3.2.2, Problem (P2) (Eq. (7b), `main.tex:298`) vs. Algorithm 2
  (`main.tex:334, 342`): Problem (P2) formulates the transmit power
  budget as `‖w‖² ≤ P_max`, whereas Algorithm 2 initializes `w^{(1)} = 1_L / √L` and normalizes
  `w^{(k+1)}` to unit Euclidean norm (`P_max = 1`), violating `‖w‖² ≤ P_max` when `P_max < 1`
  (`altOptInitW_not_feasible_of_lt_one`) and achieving strictly lower SNR than `mrtBeamformer P_max`
  when `P_max > 1` (`receivedSNR_mrtBeamformer_one_lt_of_one_lt`). General power budgets
  `P_max ≥ 0` are recovered via `w ↦ √P_max · w`, which scales received SNR by `P_max`
  (`altOptIter_scaled_snr_eq`).
* Section 3.2.1, Eq. (6) (`main.tex:259`): additive Gaussian mutation
  `ℰ(z) = z + ξ` is written after projection `𝒵(·)`, which can exit subarea `𝒮_m` when `ξ ≠ 0`
  (`exists_mutation_not_mem_subarea`) unless followed by a feasibility projection
  (`epsoFeasiblePositionUpdate`) and inter-element spacing repair (`epsoSequentialSelect`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18663

open Filter Topology
open scoped Matrix

/-! ### 1. Problem (P1) — Spatial Position Selection -/

/-- The finite set of all feasible `M`-element FRIS position configurations `P : Fin M → ℝ²`
satisfying subarea containment `P m ∈ S m` and pairwise minimum spacing `D ≤ dist (P m₁) (P m₂)`
for `m₁ ≠ m₂`. -/
def feasiblePositionConfigs {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))) (D : ℝ) :
    Finset (Fin M → EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Fintype.piFinset S).filter fun P ↦ ∀ m₁ m₂, m₁ ≠ m₂ → D ≤ dist (P m₁) (P m₂)

/-- Membership in `feasiblePositionConfigs S D` is equivalent to `IsFeasiblePositionConfig S D`. -/
@[simp, grind =]
theorem mem_feasiblePositionConfigs_iff {M : ℕ}
    {S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} :
    P ∈ feasiblePositionConfigs S D ↔ IsFeasiblePositionConfig S D P := by
  classical
  rw [feasiblePositionConfigs, Finset.mem_filter, Fintype.mem_piFinset,
    isFeasiblePositionConfig_iff]

/-- The subtype of feasible FRIS position configurations `{P // IsFeasiblePositionConfig S D P}`
is finite, via injective embedding into the finite dependent product `∀ m, (S m : Set ℝ²)`. -/
theorem finite_feasiblePositionConfig {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))) (D : ℝ) :
    Finite {P : Fin M → EuclideanSpace ℝ (Fin 2) // IsFeasiblePositionConfig S D P} := by
  have hfin : ∀ m : Fin M, Finite (S m : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun m ↦ (S m).finite_toSet
  refine Finite.of_injective
    (fun P : {P : Fin M → EuclideanSpace ℝ (Fin 2) // IsFeasiblePositionConfig S D P} ↦
      fun m : Fin M ↦ (⟨P.1 m, (isFeasiblePositionConfig_iff.mp P.2).1 m⟩ :
        (S m : Set (EuclideanSpace ℝ (Fin 2))))) ?_
  intro P₁ P₂ heq
  exact Subtype.ext (funext fun m ↦ congrArg Subtype.val (congrFun heq m))

/-- Nonemptiness of `feasiblePositionConfigs S D` is equivalent to existence of a feasible
configuration. -/
theorem feasiblePositionConfigs_nonempty_iff {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))) (D : ℝ) :
    (feasiblePositionConfigs S D).Nonempty ↔ ∃ P₀, IsFeasiblePositionConfig S D P₀ := by
  simp only [Finset.Nonempty, mem_feasiblePositionConfigs_iff]

/-- Existence of a global maximizer for Problem (P1): for any objective function `γ`, if at least
one feasible position configuration exists, then some feasible configuration `P_star` attains the
global maximum of `γ` over all feasible configurations. -/
theorem exists_global_max_positionConfig {M : ℕ}
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (γ : (Fin M → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (hfeas : ∃ P₀, IsFeasiblePositionConfig S D P₀) :
    ∃ P_star, IsFeasiblePositionConfig S D P_star ∧
      ∀ P, IsFeasiblePositionConfig S D P → γ P ≤ γ P_star := by
  obtain ⟨P₀, hP₀⟩ := hfeas
  have hne : (feasiblePositionConfigs S D).Nonempty :=
    ⟨P₀, mem_feasiblePositionConfigs_iff.mpr hP₀⟩
  obtain ⟨P_star, hmem, hmax⟩ := Finset.exists_max_image (feasiblePositionConfigs S D) γ hne
  exact ⟨P_star, mem_feasiblePositionConfigs_iff.mp hmem,
    fun P hP ↦ hmax P (mem_feasiblePositionConfigs_iff.mpr hP)⟩

/-- Conventional RIS dominance: whenever `conventionalRisConfig Mh Mv qh qv dH dV` is feasible
for `(S, D)`, any global maximizer `P_star` of Problem (P1) achieves objective value at least
`γ (conventionalRisConfig Mh Mv qh qv dH dV)`. -/
theorem conventionalRisConfig_le_of_isGlobalMax {Mh Mv qh qv : ℕ} {dH dV D : ℝ}
    {S : Fin (Mh * Mv) → Finset (EuclideanSpace ℝ (Fin 2))}
    {γ : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → ℝ}
    {P_star : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)}
    (hconv : IsFeasiblePositionConfig S D (conventionalRisConfig Mh Mv qh qv dH dV))
    (hmax : ∀ P, IsFeasiblePositionConfig S D P → γ P ≤ γ P_star) :
    γ (conventionalRisConfig Mh Mv qh qv dH dV) ≤ γ P_star :=
  hmax (conventionalRisConfig Mh Mv qh qv dH dV) hconv

/-- Global optimality and Conventional RIS dominance on the `(qh * Mh) × (qv * Mv)` FRIS subarea
grid: under positive grid parameters and `D ≤ min (qh * dH) (qv * dV)`, Problem (P1) admits a
global maximizer `P_star` whose elements form an `(Mh * Mv)`-element subset of the candidate
grid and whose objective dominates `conventionalRisConfig`. -/
theorem exists_global_max_subareaGrid {Mh Mv qh qv : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV))
    (γ : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → ℝ) :
    ∃ P_star, IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D P_star ∧
      (∀ m, P_star m ∈ surfaceCandidateGrid (qh * Mh) (qv * Mv) dH dV) ∧
      (∀ [DecidableEq (EuclideanSpace ℝ (Fin 2))],
        (Finset.univ.image P_star).card = Mh * Mv) ∧
      γ (conventionalRisConfig Mh Mv qh qv dH dV) ≤ γ P_star ∧
      ∀ P, IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D P → γ P ≤ γ P_star := by
  have hconv := isFeasiblePositionConfig_conventionalRisConfig
    (Mh := Mh) (Mv := Mv) hqh hqv hdH hdV hD
  obtain ⟨P_star, hfeas, hmax⟩ := exists_global_max_positionConfig
    (subareaByIndex Mh Mv qh qv dH dV) D γ ⟨conventionalRisConfig Mh Mv qh qv dH dV, hconv⟩
  refine ⟨P_star, hfeas, fun m ↦ ?_, fun {_} ↦ ?_,
    conventionalRisConfig_le_of_isGlobalMax hconv hmax, hmax⟩
  · exact subareaByIndex_subset_surfaceCandidateGrid m (hfeas.mem_subarea m)
  · exact hfeas.card_image_eq_of_pairwiseDisjoint (pairwise_disjoint_subareaByIndex hdH hdV)

/-- Specialization of `exists_global_max_subareaGrid` to the instantaneous received SNR objective
`P ↦ receivedSNR γBar (h P) (φ P) (G P) (w P)` of the FRIS position-selection problem. -/
theorem exists_global_max_receivedSNR_subareaGrid {Mh Mv qh qv L : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV)) (γBar : ℝ)
    (h : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → Fin (Mh * Mv) → ℂ)
    (φ : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → Fin (Mh * Mv) → ℝ)
    (G : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin (Mh * Mv)) (Fin L) ℂ)
    (w : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → Fin L → ℂ) :
    ∃ P_star, IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D P_star ∧
      receivedSNR γBar (h (conventionalRisConfig Mh Mv qh qv dH dV))
        (φ (conventionalRisConfig Mh Mv qh qv dH dV))
        (G (conventionalRisConfig Mh Mv qh qv dH dV))
        (w (conventionalRisConfig Mh Mv qh qv dH dV)) ≤
      receivedSNR γBar (h P_star) (φ P_star) (G P_star) (w P_star) ∧
      ∀ P, IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D P →
        receivedSNR γBar (h P) (φ P) (G P) (w P) ≤
          receivedSNR γBar (h P_star) (φ P_star) (G P_star) (w P_star) := by
  obtain ⟨P_star, hfeas, _, _, hdom, hmax⟩ := exists_global_max_subareaGrid hqh hqv hdH hdV hD
    (fun P ↦ receivedSNR γBar (h P) (φ P) (G P) (w P))
  exact ⟨P_star, hfeas, hdom, hmax⟩

/-- Any global maximizer `P_star` of Problem (P1) achieves objective value at least that of
Algorithm 1's output `epsoFullAlgorithm` whenever `D ≤
  min (((qh + 1) / 2) * dH) (((qv + 1) / 2) * dV)`. -/
theorem epsoFullAlgorithm_le_of_isGlobalMax {Mh Mv qh qv S_particles : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) (hS : 0 < S_particles)
    {dH dV D : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((((qh + 1) / 2 : ℕ) : ℝ) * dH) ((((qv + 1) / 2 : ℕ) : ℝ) * dV))
    (T : ℕ) (fit : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (δ c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin S_particles → ℝ)
    (ξ : ℕ → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    (p₀ v₀ : Fin (Mh * Mv) → Fin S_particles → EuclideanSpace ℝ (Fin 2))
    {γ : (Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)) → ℝ}
    {P_star : Fin (Mh * Mv) → EuclideanSpace ℝ (Fin 2)}
    (hmax : ∀ P, IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D P → γ P ≤ γ P_star) :
    γ (epsoFullAlgorithm hqh hqv hS dH dV D T fit δ c₁ c₂ r₁ r₂ ξ p₀ v₀) ≤ γ P_star :=
  hmax _ (epsoFullAlgorithm_isFeasible hqh hqv hS hdH hdV hD T fit δ c₁ c₂ r₁ r₂ ξ p₀ v₀)

/-! ### 2. Problem (P2) & Distributed Alternating Optimization (Algorithm 2) -/

/-- Closed-form coherent phase shift `φ_m = -∠ h_m^H - ∠ (g_m w)` aligning the `m`-th reflected
path at the user. -/
def optimalPhaseShift {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) : ℝ :=
  -Complex.arg (star (h m)) - Complex.arg ((G *ᵥ w) m)

/-- Definitional unfolding of `optimalPhaseShift`. -/
lemma optimalPhaseShift_def {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    optimalPhaseShift h G w =
      fun m ↦ -Complex.arg (star (h m)) - Complex.arg ((G *ᵥ w) m) := by
  rfl

/-- Evaluation of `optimalPhaseShift` at index `m`. -/
@[simp, grind =]
lemma optimalPhaseShift_apply {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) :
    optimalPhaseShift h G w m = -Complex.arg (star (h m)) - Complex.arg ((G *ᵥ w) m) := by
  rfl

/-- Modular reduction of a phase angle `φ : ℝ` into `[0, 2π)` via `Int.fract (φ / (2π)) * 2π`. -/
def wrapPhase2Pi (φ : ℝ) : ℝ :=
  Int.fract (φ / (2 * Real.pi)) * (2 * Real.pi)

/-- Definitional unfolding of `wrapPhase2Pi`. -/
lemma wrapPhase2Pi_def (φ : ℝ) :
    wrapPhase2Pi φ = Int.fract (φ / (2 * Real.pi)) * (2 * Real.pi) := by
  rfl

/-- `wrapPhase2Pi φ` is always nonnegative. -/
theorem wrapPhase2Pi_nonneg (φ : ℝ) : 0 ≤ wrapPhase2Pi φ :=
  mul_nonneg (Int.fract_nonneg _) (by positivity)

/-- `wrapPhase2Pi φ` is strictly less than `2π`. -/
theorem wrapPhase2Pi_lt_two_pi (φ : ℝ) : wrapPhase2Pi φ < 2 * Real.pi := by
  have hpi : 0 < 2 * Real.pi := by positivity
  simpa [wrapPhase2Pi] using mul_lt_mul_of_pos_right (Int.fract_lt_one (φ / (2 * Real.pi))) hpi

/-- `wrapPhase2Pi φ` lies in `Set.Ico 0 (2 * Real.pi)`. -/
theorem wrapPhase2Pi_mem_Ico (φ : ℝ) : wrapPhase2Pi φ ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨wrapPhase2Pi_nonneg φ, wrapPhase2Pi_lt_two_pi φ⟩

/-- `wrapPhase2Pi` preserves angles already in `[0, 2π)`. -/
theorem wrapPhase2Pi_eq_self {φ : ℝ} (h0 : 0 ≤ φ) (h2pi : φ < 2 * Real.pi) :
    wrapPhase2Pi φ = φ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv0 : 0 ≤ φ / (2 * Real.pi) := div_nonneg h0 hpi.le
  have hdiv1 : φ / (2 * Real.pi) < 1 := (div_lt_one hpi).mpr h2pi
  rw [wrapPhase2Pi, Int.fract_eq_self.mpr ⟨hdiv0, hdiv1⟩, div_mul_cancel₀ _ hpi.ne']

/-- Modular reduction by `2π` preserves `Complex.exp (Complex.I * φ)`. -/
theorem exp_I_mul_wrapPhase2Pi (φ : ℝ) :
    Complex.exp (Complex.I * (wrapPhase2Pi φ : ℂ)) = Complex.exp (Complex.I * (φ : ℂ)) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let k : ℤ := ⌊φ / (2 * Real.pi)⌋
  have hreal : wrapPhase2Pi φ = φ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [wrapPhase2Pi, Int.fract, sub_mul, div_mul_cancel₀ _ hpi]
    simp [k, sub_eq_add_neg]
  have hcomplex : Complex.I * (wrapPhase2Pi φ : ℂ) =
      Complex.I * (φ : ℂ) + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hreal]
    push_cast
    ring
  rw [hcomplex, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-k), mul_one]

/-- Optimal phase shift wrapped into `[0, 2π)` to satisfy the phase-range constraint of
Problem (P2). -/
def optimalPhaseShiftMod2Pi {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) : ℝ :=
  wrapPhase2Pi (optimalPhaseShift h G w m)

/-- Definitional unfolding of `optimalPhaseShiftMod2Pi`. -/
lemma optimalPhaseShiftMod2Pi_def {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) :
    optimalPhaseShiftMod2Pi h G w m = wrapPhase2Pi (optimalPhaseShift h G w m) := by
  rfl

/-- `optimalPhaseShiftMod2Pi` satisfies the lower phase bound `0 ≤ φ_m`. -/
theorem optimalPhaseShiftMod2Pi_nonneg {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) :
    0 ≤ optimalPhaseShiftMod2Pi h G w m :=
  wrapPhase2Pi_nonneg _

/-- `optimalPhaseShiftMod2Pi` satisfies the strict upper phase bound `φ_m < 2π`. -/
theorem optimalPhaseShiftMod2Pi_lt_two_pi {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) :
    optimalPhaseShiftMod2Pi h G w m < 2 * Real.pi :=
  wrapPhase2Pi_lt_two_pi _

/-- `optimalPhaseShiftMod2Pi` lies in `Set.Ico 0 (2 * Real.pi)`. -/
theorem optimalPhaseShiftMod2Pi_mem_Ico {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) :
    optimalPhaseShiftMod2Pi h G w m ∈ Set.Ico 0 (2 * Real.pi) :=
  wrapPhase2Pi_mem_Ico _

/-- `optimalPhaseShiftMod2Pi` induces the exact same complex phase factor as
`optimalPhaseShift`. -/
theorem exp_I_mul_optimalPhaseShiftMod2Pi {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) :
    Complex.exp (Complex.I * (optimalPhaseShiftMod2Pi h G w m : ℂ)) =
      Complex.exp (Complex.I * (optimalPhaseShift h G w m : ℂ)) :=
  exp_I_mul_wrapPhase2Pi _

/-- `phaseShiftMatrix` is invariant under replacing `optimalPhaseShift` by
`optimalPhaseShiftMod2Pi`. -/
theorem phaseShiftMatrix_optimalPhaseShiftMod2Pi {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    phaseShiftMatrix (optimalPhaseShiftMod2Pi h G w) =
      phaseShiftMatrix (optimalPhaseShift h G w) := by
  rw [phaseShiftMatrix_def, phaseShiftMatrix_def]
  congr 1
  ext m
  exact exp_I_mul_optimalPhaseShiftMod2Pi h G w m

/-- `effectiveChannel` is invariant under replacing `optimalPhaseShift` by
`optimalPhaseShiftMod2Pi`. -/
theorem effectiveChannel_optimalPhaseShiftMod2Pi {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h (optimalPhaseShiftMod2Pi h G w) G w =
      effectiveChannel h (optimalPhaseShift h G w) G w := by
  rw [effectiveChannel_def, effectiveChannel_def, phaseShiftMatrix_optimalPhaseShiftMod2Pi]

/-- `receivedSNR` is invariant under replacing `optimalPhaseShift` by `optimalPhaseShiftMod2Pi`. -/
theorem receivedSNR_optimalPhaseShiftMod2Pi {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR γBar h (optimalPhaseShiftMod2Pi h G w) G w =
      receivedSNR γBar h (optimalPhaseShift h G w) G w := by
  rw [receivedSNR_def, receivedSNR_def, effectiveChannel_optimalPhaseShiftMod2Pi]

private lemma star_mul_exp_optimalPhaseShift_mul {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) :
    star (h m) * Complex.exp (Complex.I * (optimalPhaseShift h G w m : ℂ)) * (G *ᵥ w) m =
      ((‖h m‖ * ‖(G *ᵥ w) m‖ : ℝ) : ℂ) := by
  let a : ℂ := star (h m)
  let b : ℂ := (G *ᵥ w) m
  have ha : (‖h m‖ : ℂ) * Complex.exp ((Complex.arg a : ℂ) * Complex.I) = a := by
    simpa [a, norm_star] using Complex.norm_mul_exp_arg_mul_I a
  have hb : (‖b‖ : ℂ) * Complex.exp ((Complex.arg b : ℂ) * Complex.I) = b :=
    Complex.norm_mul_exp_arg_mul_I b
  have hexp_split :
      Complex.exp (Complex.I * (optimalPhaseShift h G w m : ℂ)) =
        Complex.exp (-((Complex.arg a : ℂ) * Complex.I)) *
          Complex.exp (-((Complex.arg b : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [optimalPhaseShift, a, b, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  have hexp_a :
      Complex.exp ((Complex.arg a : ℂ) * Complex.I) *
        Complex.exp (-((Complex.arg a : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp_b :
      Complex.exp ((Complex.arg b : ℂ) * Complex.I) *
        Complex.exp (-((Complex.arg b : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hlhs : a * Complex.exp (Complex.I * (optimalPhaseShift h G w m : ℂ)) * b =
      ((‖h m‖ : ℂ) * Complex.exp ((Complex.arg a : ℂ) * Complex.I)) *
        (Complex.exp (-((Complex.arg a : ℂ) * Complex.I)) *
          Complex.exp (-((Complex.arg b : ℂ) * Complex.I))) *
        ((‖b‖ : ℂ) * Complex.exp ((Complex.arg b : ℂ) * Complex.I)) := by
    rw [hexp_split]
    exact congrArg₂ (· * ·) (congrArg (· * _) ha.symm) hb.symm
  calc a * Complex.exp (Complex.I * (optimalPhaseShift h G w m : ℂ)) * b
      = ((‖h m‖ : ℂ) * Complex.exp ((Complex.arg a : ℂ) * Complex.I)) *
          (Complex.exp (-((Complex.arg a : ℂ) * Complex.I)) *
            Complex.exp (-((Complex.arg b : ℂ) * Complex.I))) *
          ((‖b‖ : ℂ) * Complex.exp ((Complex.arg b : ℂ) * Complex.I)) := hlhs
    _ = (‖h m‖ : ℂ) *
          (Complex.exp ((Complex.arg a : ℂ) * Complex.I) *
            Complex.exp (-((Complex.arg a : ℂ) * Complex.I))) *
          (‖b‖ : ℂ) *
          (Complex.exp ((Complex.arg b : ℂ) * Complex.I) *
            Complex.exp (-((Complex.arg b : ℂ) * Complex.I))) := by ring
    _ = ((‖h m‖ * ‖b‖ : ℝ) : ℂ) := by
        rw [hexp_a, hexp_b, mul_one, mul_one, Complex.ofReal_mul]

/-- Exact coherent phase alignment: under `optimalPhaseShift h G w`, all `M` reflected terms in
`effectiveChannel` add constructively in phase. -/
theorem effectiveChannel_optimalPhaseShift {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h (optimalPhaseShift h G w) G w =
      ∑ m : Fin M, ((‖h m‖ * ‖(G *ᵥ w) m‖ : ℝ) : ℂ) := by
  rw [effectiveChannel_eq_single_sum]
  exact Finset.sum_congr rfl fun m _ ↦ star_mul_exp_optimalPhaseShift_mul h G w m

/-- Exact coherent phase alignment for the `[0, 2π)`-wrapped `optimalPhaseShiftMod2Pi`. -/
theorem effectiveChannel_optimalPhaseShiftMod2Pi_eq_sum {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h (optimalPhaseShiftMod2Pi h G w) G w =
      ∑ m : Fin M, ((‖h m‖ * ‖(G *ᵥ w) m‖ : ℝ) : ℂ) := by
  rw [effectiveChannel_optimalPhaseShiftMod2Pi, effectiveChannel_optimalPhaseShift]

/-- Exact received SNR achieved by `optimalPhaseShift`. -/
theorem receivedSNR_optimalPhaseShift {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR γBar h (optimalPhaseShift h G w) G w =
      γBar * (∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖) ^ 2 := by
  rw [receivedSNR_def, effectiveChannel_optimalPhaseShift, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _)
      (norm_nonneg _))]

/-- Exact received SNR achieved by `optimalPhaseShiftMod2Pi`. -/
theorem receivedSNR_optimalPhaseShiftMod2Pi_eq {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR γBar h (optimalPhaseShiftMod2Pi h G w) G w =
      γBar * (∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖) ^ 2 := by
  rw [receivedSNR_optimalPhaseShiftMod2Pi, receivedSNR_optimalPhaseShift]

/-- Global phase optimality for fixed transmit beamforming `w`: `optimalPhaseShift h G w`
maximizes `receivedSNR` over all phase vectors `φ : Fin M → ℝ` whenever `0 ≤ γ̄`. -/
theorem receivedSNR_le_optimalPhaseShift {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR γBar h φ G w ≤ receivedSNR γBar h (optimalPhaseShift h G w) G w :=
  (receivedSNR_le_of_phase_alignment hγ h φ G w).trans_eq
    (receivedSNR_optimalPhaseShift γBar h G w).symm

/-- Global phase optimality of the `[0, 2π)`-wrapped `optimalPhaseShiftMod2Pi` over all `φ`. -/
theorem receivedSNR_le_optimalPhaseShiftMod2Pi {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR γBar h φ G w ≤ receivedSNR γBar h (optimalPhaseShiftMod2Pi h G w) G w := by
  rw [receivedSNR_optimalPhaseShiftMod2Pi]
  exact receivedSNR_le_optimalPhaseShift hγ h φ G w

/-- Coupled end-to-end channel row vector `v^T = h^H Ψ G ∈ ℂ^{1 × L}` for fixed phase shifts `φ`. -/
def coupledChannelVec {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) : Fin L → ℂ :=
  fun l ↦ ∑ m : Fin M, star (h m) * Complex.exp (Complex.I * (φ m : ℂ)) * G m l

/-- Definitional unfolding of `coupledChannelVec`. -/
lemma coupledChannelVec_def {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) :
    coupledChannelVec h φ G =
      fun l ↦ ∑ m : Fin M, star (h m) * Complex.exp (Complex.I * (φ m : ℂ)) * G m l := by
  rfl

/-- Entry evaluation of `coupledChannelVec`. -/
@[simp, grind =]
lemma coupledChannelVec_apply {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (l : Fin L) :
    coupledChannelVec h φ G l =
      ∑ m : Fin M, star (h m) * Complex.exp (Complex.I * (φ m : ℂ)) * G m l := by
  rfl

/-- `effectiveChannel h φ G w` equals the inner product `∑ l, coupledChannelVec h φ G l * w l`. -/
theorem effectiveChannel_eq_sum_coupledChannelVec {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h φ G w = ∑ l : Fin L, coupledChannelVec h φ G l * w l := by
  rw [effectiveChannel_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [coupledChannelVec, Finset.sum_mul]

/-- Scaling the beamforming vector `w` by `c : ℂ` scales `effectiveChannel` by `c`. -/
theorem effectiveChannel_smul_w {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (c : ℂ) (w : Fin L → ℂ) :
    effectiveChannel h φ G (c • w) = c * effectiveChannel h φ G w := by
  rw [effectiveChannel_eq_sum_coupledChannelVec, effectiveChannel_eq_sum_coupledChannelVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Scaling `w` by a real factor `a : ℝ` scales `receivedSNR` by `a ^ 2`. -/
theorem receivedSNR_real_smul_w {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (a : ℝ) (w : Fin L → ℂ) :
    receivedSNR γBar h φ G ((a : ℂ) • w) = a ^ 2 * receivedSNR γBar h φ G w := by
  rw [receivedSNR_def, receivedSNR_def, effectiveChannel_smul_w, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- `coupledChannelVec` is invariant under replacing `optimalPhaseShift` by
`optimalPhaseShiftMod2Pi`. -/
theorem coupledChannelVec_optimalPhaseShiftMod2Pi {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    coupledChannelVec h (optimalPhaseShiftMod2Pi h G w) G =
      coupledChannelVec h (optimalPhaseShift h G w) G := by
  ext l
  simp only [coupledChannelVec_apply, exp_I_mul_optimalPhaseShiftMod2Pi]

/-- Maximal Ratio Transmission (MRT) beamforming vector scaled to transmit power budget `P_max`:
`w = √P_max · (h^H Ψ G)^H / ‖h^H Ψ G‖` when `h^H Ψ G ≠ 0`, and `0` otherwise. -/
def mrtBeamformer {M L : ℕ} (P_max : ℝ) (h : Fin M → ℂ)
    (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) : Fin L → ℂ := by
  classical
  exact if ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 = 0 then 0
    else fun l ↦
      ((Real.sqrt P_max / Real.sqrt (∑ j : Fin L, ‖coupledChannelVec h φ G j‖ ^ 2) : ℝ) : ℂ) *
        star (coupledChannelVec h φ G l)

/-- Definitional unfolding of `mrtBeamformer`. -/
lemma mrtBeamformer_def {M L : ℕ} (P_max : ℝ) (h : Fin M → ℂ)
    (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    mrtBeamformer P_max h φ G =
      @ite (Fin L → ℂ) (∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 = 0)
        (Classical.propDecidable _) 0
        (fun l ↦
          ((Real.sqrt P_max /
            Real.sqrt (∑ j : Fin L, ‖coupledChannelVec h φ G j‖ ^ 2) : ℝ) : ℂ) *
          star (coupledChannelVec h φ G l)) := by
  rfl

/-- When the coupled channel norm vanishes, `mrtBeamformer` is zero. -/
theorem mrtBeamformer_of_sum_norm_sq_eq_zero {M L : ℕ} (P_max : ℝ) (h : Fin M → ℂ)
    (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ)
    (hzero : ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 = 0) :
    mrtBeamformer P_max h φ G = 0 := by
  classical
  dsimp only [mrtBeamformer]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd hzero hne

/-- Explicit coordinate formula for `mrtBeamformer` when the coupled channel norm is nonzero. -/
theorem mrtBeamformer_of_sum_norm_sq_ne_zero {M L : ℕ} (P_max : ℝ) (h : Fin M → ℂ)
    (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ)
    (hne : ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 ≠ 0) (l : Fin L) :
    mrtBeamformer P_max h φ G l =
      ((Real.sqrt P_max /
        Real.sqrt (∑ j : Fin L, ‖coupledChannelVec h φ G j‖ ^ 2) : ℝ) : ℂ) *
        star (coupledChannelVec h φ G l) := by
  classical
  dsimp only [mrtBeamformer]
  rw [ite_eq_right_iff.mpr fun hzero ↦ absurd hzero hne]

/-- `mrtBeamformer P_max` is the `√P_max` scalar multiple of the unit-power beamformer
`mrtBeamformer 1`. -/
theorem mrtBeamformer_eq_sqrt_smul_one {M L : ℕ} (P_max : ℝ)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    mrtBeamformer P_max h φ G = ((Real.sqrt P_max : ℝ) : ℂ) • mrtBeamformer 1 h φ G := by
  ext l
  by_cases hzero : ∑ j : Fin L, ‖coupledChannelVec h φ G j‖ ^ 2 = 0
  · simp [mrtBeamformer_of_sum_norm_sq_eq_zero _ h φ G hzero]
  · rw [Pi.smul_apply, smul_eq_mul,
      mrtBeamformer_of_sum_norm_sq_ne_zero P_max h φ G hzero l,
      mrtBeamformer_of_sum_norm_sq_ne_zero 1 h φ G hzero l,
      Real.sqrt_one]
    push_cast
    ring

/-- `mrtBeamformer` is invariant under replacing `optimalPhaseShift` by
`optimalPhaseShiftMod2Pi`. -/
theorem mrtBeamformer_optimalPhaseShiftMod2Pi {M L : ℕ} (P_max : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    mrtBeamformer P_max h (optimalPhaseShiftMod2Pi h G w) G =
      mrtBeamformer P_max h (optimalPhaseShift h G w) G := by
  classical
  simp only [mrtBeamformer, coupledChannelVec_optimalPhaseShiftMod2Pi]

/-- When `0 ≤ P_max` and the coupled channel is nonzero, `mrtBeamformer` uses exact transmit
power `P_max`. -/
theorem sum_norm_sq_mrtBeamformer_eq_of_ne_zero {M L : ℕ} {P_max : ℝ} (hP : 0 ≤ P_max)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ)
    (hne : ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 ≠ 0) :
    ∑ l : Fin L, ‖mrtBeamformer P_max h φ G l‖ ^ 2 = P_max := by
  set S : ℝ := ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm (l : Fin L) :
      ‖mrtBeamformer P_max h φ G l‖ ^ 2 = (P_max / S) * ‖coupledChannelVec h φ G l‖ ^ 2 := by
    rw [mrtBeamformer_of_sum_norm_sq_ne_zero P_max h φ G hne l, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_star, mul_pow, sq_abs, div_pow, Real.sq_sqrt hP,
      Real.sq_sqrt hS_nonneg]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ P_max hne

/-- `mrtBeamformer` always satisfies the transmit power constraint `∑ l, ‖w l‖² ≤ P_max`
whenever `0 ≤ P_max`. -/
theorem sum_norm_sq_mrtBeamformer_le {M L : ℕ} {P_max : ℝ} (hP : 0 ≤ P_max)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    ∑ l : Fin L, ‖mrtBeamformer P_max h φ G l‖ ^ 2 ≤ P_max := by
  by_cases hzero : ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 = 0
  · rw [mrtBeamformer_of_sum_norm_sq_eq_zero P_max h φ G hzero]
    simp [hP]
  · exact (sum_norm_sq_mrtBeamformer_eq_of_ne_zero hP h φ G hzero).le

/-- Effective channel scalar achieved by `mrtBeamformer`. -/
theorem effectiveChannel_mrtBeamformer {M L : ℕ} (P_max : ℝ)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    effectiveChannel h φ G (mrtBeamformer P_max h φ G) =
      ((Real.sqrt P_max * Real.sqrt (∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2) : ℝ) : ℂ) := by
  set S : ℝ := ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hzero : S = 0
  · rw [mrtBeamformer_of_sum_norm_sq_eq_zero P_max h φ G hzero,
      effectiveChannel_eq_sum_coupledChannelVec]
    simp [hzero]
  · rw [effectiveChannel_eq_sum_coupledChannelVec]
    have hsum :
        (∑ l : Fin L, coupledChannelVec h φ G l * mrtBeamformer P_max h φ G l) =
          ((Real.sqrt P_max / Real.sqrt S : ℝ) : ℂ) * (S : ℂ) := by
      have hterm (l : Fin L) :
          coupledChannelVec h φ G l * mrtBeamformer P_max h φ G l =
            ((Real.sqrt P_max / Real.sqrt S : ℝ) : ℂ) *
              ((‖coupledChannelVec h φ G l‖ ^ 2 : ℝ) : ℂ) := by
        rw [mrtBeamformer_of_sum_norm_sq_ne_zero P_max h φ G hzero l]
        have hconj : coupledChannelVec h φ G l * star (coupledChannelVec h φ G l) =
            ((‖coupledChannelVec h φ G l‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        calc coupledChannelVec h φ G l *
              (((Real.sqrt P_max / Real.sqrt S : ℝ) : ℂ) * star (coupledChannelVec h φ G l))
            = ((Real.sqrt P_max / Real.sqrt S : ℝ) : ℂ) *
                (coupledChannelVec h φ G l * star (coupledChannelVec h φ G l)) := by ring
          _ = ((Real.sqrt P_max / Real.sqrt S : ℝ) : ℂ) *
                ((‖coupledChannelVec h φ G l‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [hsum, ← Complex.ofReal_mul]
    congr 1
    have hsqrt_ne : Real.sqrt S ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne hS_nonneg (Ne.symm hzero))).ne'
    calc Real.sqrt P_max / Real.sqrt S * S
        = Real.sqrt P_max / Real.sqrt S * (Real.sqrt S * Real.sqrt S) := by
          rw [Real.mul_self_sqrt hS_nonneg]
      _ = Real.sqrt P_max * Real.sqrt S := by
          rw [← mul_assoc, div_mul_cancel₀ _ hsqrt_ne]

/-- Exact received SNR achieved by `mrtBeamformer` for `0 ≤ P_max`. -/
theorem receivedSNR_mrtBeamformer {M L : ℕ} (γBar : ℝ) {P_max : ℝ} (hP : 0 ≤ P_max)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    receivedSNR γBar h φ G (mrtBeamformer P_max h φ G) =
      γBar * P_max * ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 := by
  set S : ℝ := ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [receivedSNR_def, effectiveChannel_mrtBeamformer P_max, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt hP, Real.sq_sqrt hS_nonneg, mul_assoc]

/-- Received SNR of `mrtBeamformer P_max` equals `P_max` times the received SNR of unit-power
`mrtBeamformer 1` whenever `0 ≤ P_max`. -/
theorem receivedSNR_mrtBeamformer_eq_mul_one {M L : ℕ} (γBar : ℝ) {P_max : ℝ} (hP : 0 ≤ P_max)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    receivedSNR γBar h φ G (mrtBeamformer P_max h φ G) =
      P_max * receivedSNR γBar h φ G (mrtBeamformer 1 h φ G) := by
  rw [mrtBeamformer_eq_sqrt_smul_one P_max, receivedSNR_real_smul_w, Real.sq_sqrt hP]

/-- When `0 < γ̄`, `1 < P_max`, and the coupled channel is nonzero, the unit-power beamformer
`mrtBeamformer 1` achieves strictly smaller SNR than `mrtBeamformer P_max`. -/
theorem receivedSNR_mrtBeamformer_one_lt_of_one_lt {M L : ℕ} {γBar P_max : ℝ}
    (hγ : 0 < γBar) (hP : 1 < P_max) (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ)
    (hne : ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 ≠ 0) :
    receivedSNR γBar h φ G (mrtBeamformer 1 h φ G) <
      receivedSNR γBar h φ G (mrtBeamformer P_max h φ G) := by
  have hS_pos : 0 < ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hne)
  have hγS : 0 < γBar * ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 := mul_pos hγ hS_pos
  rw [receivedSNR_mrtBeamformer γBar zero_le_one h φ G,
    receivedSNR_mrtBeamformer γBar (zero_le_one.trans hP.le) h φ G]
  calc γBar * 1 * ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2
      = 1 * (γBar * ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2) := by ring
    _ < P_max * (γBar * ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2) :=
        mul_lt_mul_of_pos_right hP hγS
    _ = γBar * P_max * ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 := by ring

/-- Global beamforming optimality of `mrtBeamformer` via Cauchy–Schwarz: for fixed phase shifts `φ`
and `0 ≤ γ̄`, any beamforming vector `w` satisfying `∑ l, ‖w l‖² ≤ P_max` achieves SNR at most
that of `mrtBeamformer P_max h φ G`. -/
theorem receivedSNR_le_mrtBeamformer {M L : ℕ} {γBar P_max : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ)
    {w : Fin L → ℂ} (hw : ∑ l : Fin L, ‖w l‖ ^ 2 ≤ P_max) :
    receivedSNR γBar h φ G w ≤ receivedSNR γBar h φ G (mrtBeamformer P_max h φ G) := by
  have hP : 0 ≤ P_max := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hw
  rw [receivedSNR_def, receivedSNR_mrtBeamformer γBar hP h φ G, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  have hcs :
      ‖effectiveChannel h φ G w‖ ^ 2 ≤
        (∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2) * (∑ l : Fin L, ‖w l‖ ^ 2) := by
    rw [effectiveChannel_eq_sum_coupledChannelVec]
    have htri : ‖∑ l : Fin L, coupledChannelVec h φ G l * w l‖ ≤
        ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ * ‖w l‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul]
    calc ‖∑ l : Fin L, coupledChannelVec h φ G l * w l‖ ^ 2
        ≤ (∑ l : Fin L, ‖coupledChannelVec h φ G l‖ * ‖w l‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2) * (∑ l : Fin L, ‖w l‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  calc ‖effectiveChannel h φ G w‖ ^ 2
      ≤ (∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2) * (∑ l : Fin L, ‖w l‖ ^ 2) := hcs
    _ ≤ (∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2) * P_max :=
        mul_le_mul_of_nonneg_left hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = P_max * ∑ l : Fin L, ‖coupledChannelVec h φ G l‖ ^ 2 := mul_comm _ _

/-- Universal Frobenius-norm upper bound on `receivedSNR`: for any phase vector `φ` and any
beamforming vector `w` with `∑ l, ‖w l‖² ≤ P_max`, the received SNR is bounded above by
`γ̄ · P_max · (∑ m, ‖h m‖²) · (∑ m, ∑ l, ‖G m l‖²)`. -/
theorem receivedSNR_le_frobenius {M L : ℕ} {γBar P_max : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ)
    {w : Fin L → ℂ} (hw : ∑ l : Fin L, ‖w l‖ ^ 2 ≤ P_max) :
    receivedSNR γBar h φ G w ≤
      γBar * P_max * (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2) := by
  have h1 := receivedSNR_le_of_phase_alignment hγ h φ G w
  have h2 :
      (∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖) ^ 2 ≤
        (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ‖(G *ᵥ w) m‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hrow (m : Fin M) :
      ‖(G *ᵥ w) m‖ ^ 2 ≤ (∑ l : Fin L, ‖G m l‖ ^ 2) * P_max := by
    have htri : ‖(G *ᵥ w) m‖ ≤ ∑ l : Fin L, ‖G m l‖ * ‖w l‖ := by
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul]
    calc ‖(G *ᵥ w) m‖ ^ 2
        ≤ (∑ l : Fin L, ‖G m l‖ * ‖w l‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ l : Fin L, ‖G m l‖ ^ 2) * (∑ l : Fin L, ‖w l‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ l : Fin L, ‖G m l‖ ^ 2) * P_max :=
          mul_le_mul_of_nonneg_left hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h3 :
      ∑ m : Fin M, ‖(G *ᵥ w) m‖ ^ 2 ≤ (∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2) * P_max := by
    calc ∑ m : Fin M, ‖(G *ᵥ w) m‖ ^ 2
        ≤ ∑ m : Fin M, (∑ l : Fin L, ‖G m l‖ ^ 2) * P_max :=
          Finset.sum_le_sum fun m _ ↦ hrow m
      _ = (∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2) * P_max :=
          (Finset.sum_mul _ _ _).symm
  have hprod :
      (∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖) ^ 2 ≤
        P_max * (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2) := by
    calc (∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖) ^ 2
        ≤ (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ‖(G *ᵥ w) m‖ ^ 2) := h2
      _ ≤ (∑ m : Fin M, ‖h m‖ ^ 2) * ((∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2) * P_max) :=
          mul_le_mul_of_nonneg_left h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = P_max * (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2) := by ring
  calc receivedSNR γBar h φ G w
      ≤ γBar * (∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖) ^ 2 := h1
    _ ≤ γBar * (P_max * (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod hγ
    _ = γBar * P_max * (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2) := by
        ring

/-- Initial uniform beamforming vector `w^{(0)} = 1_L / √L` (Algorithm 2, line 2). -/
def altOptInitW (L : ℕ) : Fin L → ℂ :=
  fun _ ↦ ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ)

/-- Definitional unfolding of `altOptInitW`. -/
lemma altOptInitW_def (L : ℕ) :
    altOptInitW L = fun _ ↦ ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) := by
  rfl

/-- For `L > 0`, `altOptInitW L` has exact unit transmit power `∑ l, ‖altOptInitW L l‖² = 1`. -/
theorem sum_norm_sq_altOptInitW_eq_one {L : ℕ} (hL : 0 < L) :
    ∑ l : Fin L, ‖altOptInitW L l‖ ^ 2 = 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  simp only [altOptInitW, Complex.norm_real, Real.norm_eq_abs, one_div, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hL_pos.le,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hL_pos.ne'

/-- When `0 < L` and `P_max < 1`, the unit-norm initialization `altOptInitW L` violates
Problem (P2)'s power constraint `‖w‖² ≤ P_max`. -/
theorem altOptInitW_not_feasible_of_lt_one {L : ℕ} (hL : 0 < L) {P_max : ℝ} (hP : P_max < 1) :
    P_max < ∑ l : Fin L, ‖altOptInitW L l‖ ^ 2 := by
  rwa [sum_norm_sq_altOptInitW_eq_one hL]

/-- For all `L : ℕ`, `altOptInitW L` satisfies the unit power constraint `∑ l, ‖w l‖² ≤ 1`. -/
theorem sum_norm_sq_altOptInitW_le_one (L : ℕ) :
    ∑ l : Fin L, ‖altOptInitW L l‖ ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · exact (sum_norm_sq_altOptInitW_eq_one hL).le

/-- Single alternating optimization step (Algorithm 2, lines 4–5, for normalized power `P_max = 1`):
update the phase shift vector via `optimalPhaseShiftMod2Pi` with `w` fixed, then update the
beamforming vector via `mrtBeamformer 1` with the updated phase shifts fixed. -/
def altOptStep {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (state : (Fin M → ℝ) × (Fin L → ℂ)) : (Fin M → ℝ) × (Fin L → ℂ) :=
  let φ' := optimalPhaseShiftMod2Pi h G state.2
  let w' := mrtBeamformer 1 h φ' G
  (φ', w')

/-- Definitional unfolding of `altOptStep`. -/
lemma altOptStep_def {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (state : (Fin M → ℝ) × (Fin L → ℂ)) :
    altOptStep h G state =
      (optimalPhaseShiftMod2Pi h G state.2,
        mrtBeamformer 1 h (optimalPhaseShiftMod2Pi h G state.2) G) := by
  rfl

/-- Iterated distributed alternating optimization trajectory `k ↦ (φ^{(k)}, w^{(k)})`
initialized at `(0, altOptInitW L)`. -/
def altOptIter {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    ℕ → (Fin M → ℝ) × (Fin L → ℂ)
  | 0 => (0, altOptInitW L)
  | k + 1 => altOptStep h G (altOptIter h G k)

/-- Step 0 state of `altOptIter`. -/
@[simp, grind =]
lemma altOptIter_zero {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    altOptIter h G 0 = (0, altOptInitW L) := by
  rfl

/-- Step `k + 1` transition of `altOptIter`. -/
@[simp, grind =]
lemma altOptIter_succ {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) (k : ℕ) :
    altOptIter h G (k + 1) = altOptStep h G (altOptIter h G k) := by
  rfl

/-- At every iteration `k`, all phase shifts `(altOptIter h G k).1 m` lie in `[0, 2π)`. -/
theorem altOptIter_phase_mem_Ico {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (k : ℕ) (m : Fin M) :
    (altOptIter h G k).1 m ∈ Set.Ico 0 (2 * Real.pi) := by
  cases k with
  | zero => exact ⟨le_rfl, by positivity⟩
  | succ k => exact optimalPhaseShiftMod2Pi_mem_Ico h G (altOptIter h G k).2 m

/-- At every iteration `k`, the beamforming vector `(altOptIter h G k).2` satisfies the unit
transmit power constraint `∑ l, ‖w^{(k)}_l‖² ≤ 1`. -/
theorem altOptIter_power_le_one {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (k : ℕ) :
    ∑ l : Fin L, ‖(altOptIter h G k).2 l‖ ^ 2 ≤ 1 := by
  cases k with
  | zero => exact sum_norm_sq_altOptInitW_le_one L
  | succ k => exact sum_norm_sq_mrtBeamformer_le zero_le_one h _ G

/-- Power-budget scaling for `altOptIter`: for any `0 ≤ P_max`, scaling `(altOptIter h G k).2`
by `√P_max` satisfies `∑ l, ‖w l‖² ≤ P_max` and scales `receivedSNR` by `P_max`. -/
theorem altOptIter_scaled_snr_eq {M L : ℕ} (γBar : ℝ) {P_max : ℝ} (hP : 0 ≤ P_max)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) (k : ℕ) :
    let w_scaled : Fin L → ℂ := ((Real.sqrt P_max : ℝ) : ℂ) • (altOptIter h G k).2
    (∑ l : Fin L, ‖w_scaled l‖ ^ 2 ≤ P_max) ∧
      receivedSNR γBar h (altOptIter h G k).1 G w_scaled =
        P_max * receivedSNR γBar h (altOptIter h G k).1 G (altOptIter h G k).2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hterm (l : Fin L) :
        ‖(((Real.sqrt P_max : ℝ) : ℂ) • (altOptIter h G k).2) l‖ ^ 2 =
          P_max * ‖(altOptIter h G k).2 l‖ ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, Real.sq_sqrt hP]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    calc P_max * ∑ l : Fin L, ‖(altOptIter h G k).2 l‖ ^ 2
        ≤ P_max * 1 := mul_le_mul_of_nonneg_left (altOptIter_power_le_one h G k) hP
      _ = P_max := mul_one P_max
  · rw [receivedSNR_real_smul_w, Real.sq_sqrt hP]

/-- One-step SNR monotonicity of `altOptStep` for any power-feasible state `∑ l, ‖w l‖² ≤ 1`. -/
theorem receivedSNR_le_altOptStep {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (state : (Fin M → ℝ) × (Fin L → ℂ))
    (hw : ∑ l : Fin L, ‖state.2 l‖ ^ 2 ≤ 1) :
    receivedSNR γBar h state.1 G state.2 ≤
      receivedSNR γBar h (altOptStep h G state).1 G (altOptStep h G state).2 := by
  dsimp only [altOptStep]
  exact (receivedSNR_le_optimalPhaseShiftMod2Pi hγ h state.1 G state.2).trans
    (receivedSNR_le_mrtBeamformer hγ h (optimalPhaseShiftMod2Pi h G state.2) G hw)

/-- Monotone non-decreasing received SNR along the alternating optimization trajectory
`altOptIter`. -/
theorem altOptIter_snr_monotone {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    Monotone (fun k ↦ receivedSNR γBar h (altOptIter h G k).1 G (altOptIter h G k).2) :=
  monotone_nat_of_le_succ fun k ↦
    receivedSNR_le_altOptStep hγ h G (altOptIter h G k) (altOptIter_power_le_one h G k)

/-- Universal Frobenius upper bound on the received SNR along `altOptIter`. -/
theorem altOptIter_snr_le_frobenius {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) (k : ℕ) :
    receivedSNR γBar h (altOptIter h G k).1 G (altOptIter h G k).2 ≤
      γBar * (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2) := by
  simpa using receivedSNR_le_frobenius hγ h (altOptIter h G k).1 G (altOptIter_power_le_one h G k)

/-- Monotone convergence of the received SNR sequence generated by `altOptIter`: there exists a
finite limit `γ_lim` such that `receivedSNR` converges to `γ_lim` as `k → ∞`. -/
theorem altOptIter_snr_tendsto {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    ∃ γ_lim, Filter.Tendsto
      (fun k ↦ receivedSNR γBar h (altOptIter h G k).1 G (altOptIter h G k).2)
      Filter.atTop (nhds γ_lim) := by
  refine ⟨_, tendsto_atTop_ciSup (altOptIter_snr_monotone hγ h G) ?_⟩
  refine ⟨γBar * (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ∑ l : Fin L, ‖G m l‖ ^ 2), ?_⟩
  rintro y ⟨k, rfl⟩
  exact altOptIter_snr_le_frobenius hγ h G k

/-- Fractional increase `(γ^{(k)} - γ^{(k-1)}) / γ^{(k-1)}` of received SNR at step `k` of
Algorithm 2 (line 7). -/
def altOptFractionalIncrease {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (k : ℕ) : ℝ :=
  let γ_prev := receivedSNR γBar h (altOptIter h G (k - 1)).1 G (altOptIter h G (k - 1)).2
  let γ_curr := receivedSNR γBar h (altOptIter h G k).1 G (altOptIter h G k).2
  (γ_curr - γ_prev) / γ_prev

/-- Definitional unfolding of `altOptFractionalIncrease`. -/
lemma altOptFractionalIncrease_def {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (k : ℕ) :
    altOptFractionalIncrease γBar h G k =
      let γ_prev := receivedSNR γBar h (altOptIter h G (k - 1)).1 G (altOptIter h G (k - 1)).2
      let γ_curr := receivedSNR γBar h (altOptIter h G k).1 G (altOptIter h G k).2
      (γ_curr - γ_prev) / γ_prev := by
  rfl

/-- `altOptFractionalIncrease` is nonnegative at every iteration `k` when `0 ≤ γ̄`. -/
theorem altOptFractionalIncrease_nonneg {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) (k : ℕ) :
    0 ≤ altOptFractionalIncrease γBar h G k := by
  dsimp only [altOptFractionalIncrease]
  have hle := altOptIter_snr_monotone hγ h G (Nat.sub_le k 1)
  have hnonneg := receivedSNR_nonneg hγ h (altOptIter h G (k - 1)).1 G (altOptIter h G (k - 1)).2
  exact div_nonneg (sub_nonneg.mpr hle) hnonneg

/-- Termination predicate of Algorithm 2 (line 7): iteration `k` terminates if either the maximum
iteration count `K_max` is reached (`K_max ≤ k`) or (`1 ≤ k` and) either the SNR is zero or the
fractional SNR increase is strictly below tolerance `ε`. -/
def altOptIsConverged {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (ε : ℝ) (K_max k : ℕ) : Prop :=
  K_max ≤ k ∨
    (1 ≤ k ∧
      (receivedSNR γBar h (altOptIter h G k).1 G (altOptIter h G k).2 = 0 ∨
        (0 < receivedSNR γBar h (altOptIter h G (k - 1)).1 G (altOptIter h G (k - 1)).2 ∧
          altOptFractionalIncrease γBar h G k < ε)))

/-- Unfolding lemma for `altOptIsConverged`. -/
lemma altOptIsConverged_iff {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (ε : ℝ) (K_max k : ℕ) :
    altOptIsConverged γBar h G ε K_max k ↔
      (K_max ≤ k ∨
        (1 ≤ k ∧
          (receivedSNR γBar h (altOptIter h G k).1 G (altOptIter h G k).2 = 0 ∨
            (0 < receivedSNR γBar h (altOptIter h G (k - 1)).1 G (altOptIter h G (k - 1)).2 ∧
              altOptFractionalIncrease γBar h G k < ε)))) := by
  rfl

/-- Whenever `0 ≤ γ̄`, `0 < ε`, and the received SNR is strictly positive at some iteration `k₀`,
the fractional SNR increase `altOptFractionalIncrease` eventually drops strictly below `ε`. -/
theorem altOptIter_fractionalIncrease_eventually_lt {M L : ℕ} {γBar ε : ℝ}
    (hγ : 0 ≤ γBar) (hε : 0 < ε) (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (hpos : ∃ k₀ : ℕ, 0 < receivedSNR γBar h (altOptIter h G k₀).1 G (altOptIter h G k₀).2) :
    ∃ k : ℕ, 1 ≤ k ∧
      0 < receivedSNR γBar h (altOptIter h G (k - 1)).1 G (altOptIter h G (k - 1)).2 ∧
      altOptFractionalIncrease γBar h G k < ε := by
  obtain ⟨k₀, hk₀⟩ := hpos
  let γ : ℕ → ℝ := fun n ↦ receivedSNR γBar h (altOptIter h G n).1 G (altOptIter h G n).2
  have hmono : Monotone γ := altOptIter_snr_monotone hγ h G
  obtain ⟨γ_lim, ht⟩ := altOptIter_snr_tendsto hγ h G
  have hdiff : Tendsto (fun n ↦ γ (n + 1) - γ n) atTop (nhds 0) := by
    have hsub := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
    rwa [sub_self] at hsub
  have hδ : 0 < ε * γ k₀ := mul_pos hε hk₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff (ε * γ k₀) hδ
  let n := max k₀ N
  refine ⟨n + 1, Nat.le_add_left 1 n, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel]
    exact hk₀.trans_le (hmono (le_max_left k₀ N))
  · simp only [altOptFractionalIncrease, Nat.add_sub_cancel]
    have hγn_pos : 0 < γ n := hk₀.trans_le (hmono (le_max_left k₀ N))
    have hstep_le : γ (n + 1) - γ n ≤ |γ (n + 1) - γ n| := le_abs_self _
    have habs_lt : |γ (n + 1) - γ n| < ε * γ k₀ := by
      simpa [Real.dist_eq] using hN n (le_max_right k₀ N)
    have hγ_le : ε * γ k₀ ≤ ε * γ n :=
      mul_le_mul_of_nonneg_left (hmono (le_max_left k₀ N)) hε.le
    rw [div_lt_iff₀ hγn_pos]
    linarith

/-- Algorithm 2 always terminates within at most `K_max` iterations. -/
theorem altOptIter_exists_isConverged {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (ε : ℝ) (K_max : ℕ) :
    ∃ k ≤ K_max, altOptIsConverged γBar h G ε K_max k :=
  ⟨K_max, le_rfl, Or.inl le_rfl⟩

/-- SISO (`L = 1`) upper bound on `receivedSNR`: for any phase vector `φ` and any scalar
beamformer `w : Fin 1 → ℂ` with `∑ l, ‖w l‖² ≤ P_max`, the received SNR is bounded above by
`γ̄ · P_max · (∑ m, ‖h m‖ · ‖G m 0‖)²`. -/
theorem receivedSNR_siso_le {M : ℕ} {γBar P_max : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin 1) ℂ)
    {w : Fin 1 → ℂ} (hw : ∑ l : Fin 1, ‖w l‖ ^ 2 ≤ P_max) :
    receivedSNR γBar h φ G w ≤ γBar * P_max * (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2 := by
  have hw0 : ‖w 0‖ ^ 2 ≤ P_max := by simpa [Fin.sum_univ_one] using hw
  have hrow (m : Fin M) : ‖(G *ᵥ w) m‖ = ‖G m 0‖ * ‖w 0‖ := by
    simp [Matrix.mulVec, dotProduct]
  have hsum : ∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖ =
      (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) * ‖w 0‖ := by
    simp_rw [hrow, ← mul_assoc, ← Finset.sum_mul]
  have hsq : (∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖) ^ 2 ≤
      P_max * (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2 := by
    rw [hsum, mul_pow]
    calc (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2 * ‖w 0‖ ^ 2
        ≤ (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2 * P_max :=
          mul_le_mul_of_nonneg_left hw0 (sq_nonneg _)
      _ = P_max * (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2 := mul_comm _ _
  calc receivedSNR γBar h φ G w
      ≤ γBar * (∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖) ^ 2 :=
        receivedSNR_le_of_phase_alignment hγ h φ G w
    _ ≤ γBar * (P_max * (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hγ
    _ = γBar * P_max * (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2 := by ring

/-- Exact closed-form attainment for `L = 1` (SISO): setting `φ_star = optimalPhaseShift h G w₁`
(with unit reference `w₁ = altOptInitW 1`) and `w_star = mrtBeamformer P_max h φ_star G` attains
`γ̄ · P_max · (∑ m, ‖h m‖ · ‖G m 0‖)²`. -/
theorem receivedSNR_siso_attained {M : ℕ} (γBar : ℝ) {P_max : ℝ} (hP : 0 ≤ P_max)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin 1) ℂ) :
    let φ_star := optimalPhaseShift h G (altOptInitW 1)
    let w_star := mrtBeamformer P_max h φ_star G
    receivedSNR γBar h φ_star G w_star =
      γBar * P_max * (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2 := by
  dsimp only
  have hw1 : altOptInitW 1 = fun _ : Fin 1 ↦ (1 : ℂ) := by
    ext l
    simp [altOptInitW]
  have hmulVec (m : Fin M) : (G *ᵥ altOptInitW 1) m = G m 0 := by
    simp [hw1, Matrix.mulVec, dotProduct]
  have hcoupled : coupledChannelVec h (optimalPhaseShift h G (altOptInitW 1)) G 0 =
      ((∑ m : Fin M, ‖h m‖ * ‖G m 0‖ : ℝ) : ℂ) := by
    rw [coupledChannelVec_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have halign := star_mul_exp_optimalPhaseShift_mul h G (altOptInitW 1) m
    rwa [hmulVec m] at halign
  rw [receivedSNR_mrtBeamformer γBar hP h (optimalPhaseShift h G (altOptInitW 1)) G,
    Fin.sum_univ_one, hcoupled, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Exact closed-form global optimum of Problem (P2) for `L = 1` (SISO): the `[0, 2π)`-wrapped
phase shift `φ_star = optimalPhaseShiftMod2Pi h G (altOptInitW 1)` and MRT beamformer
`w_star = mrtBeamformer P_max h φ_star G` are feasible for Problem (P2) and globally maximize
`receivedSNR` over all `φ` and `w` satisfying `∑ l : Fin 1, ‖w l‖² ≤ P_max`. -/
theorem receivedSNR_siso_global_max {M : ℕ} {γBar P_max : ℝ} (hγ : 0 ≤ γBar) (hP : 0 ≤ P_max)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin 1) ℂ) :
    let φ_star := optimalPhaseShiftMod2Pi h G (altOptInitW 1)
    let w_star := mrtBeamformer P_max h φ_star G
    (∀ m, φ_star m ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∑ l : Fin 1, ‖w_star l‖ ^ 2 ≤ P_max) ∧
      receivedSNR γBar h φ_star G w_star =
        γBar * P_max * (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2 ∧
      ∀ (φ : Fin M → ℝ) (w : Fin 1 → ℂ), (∑ l : Fin 1, ‖w l‖ ^ 2 ≤ P_max) →
        receivedSNR γBar h φ G w ≤ receivedSNR γBar h φ_star G w_star := by
  dsimp only
  let φ₀ := optimalPhaseShift h G (altOptInitW 1)
  let φ_star := optimalPhaseShiftMod2Pi h G (altOptInitW 1)
  let w_star := mrtBeamformer P_max h φ_star G
  have hw_eq : w_star = mrtBeamformer P_max h φ₀ G :=
    mrtBeamformer_optimalPhaseShiftMod2Pi P_max h G (altOptInitW 1)
  have hatt : receivedSNR γBar h φ_star G w_star =
      γBar * P_max * (∑ m : Fin M, ‖h m‖ * ‖G m 0‖) ^ 2 := by
    rw [receivedSNR_def, effectiveChannel_def, phaseShiftMatrix_optimalPhaseShiftMod2Pi,
      ← effectiveChannel_def, ← receivedSNR_def, hw_eq]
    exact receivedSNR_siso_attained γBar hP h G
  exact ⟨optimalPhaseShiftMod2Pi_mem_Ico h G (altOptInitW 1),
    sum_norm_sq_mrtBeamformer_le hP h φ_star G, hatt,
    fun φ w hw ↦ (receivedSNR_siso_le hγ h φ G hw).trans_eq hatt.symm⟩

/-- One-step global optimality of `altOptIter` in the SISO (`L = 1`) regime: for `P_max = 1`,
`altOptIter h G 1` attains the exact global maximum of Problem (P2) in a single iteration. -/
theorem altOptIter_siso_optimal {M : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin 1) ℂ)
    (φ : Fin M → ℝ) (w : Fin 1 → ℂ) (hw : ∑ l : Fin 1, ‖w l‖ ^ 2 ≤ 1) :
    receivedSNR γBar h φ G w ≤
      receivedSNR γBar h (altOptIter h G 1).1 G (altOptIter h G 1).2 := by
  have h1 : altOptIter h G 1 =
      (optimalPhaseShiftMod2Pi h G (altOptInitW 1),
        mrtBeamformer 1 h (optimalPhaseShiftMod2Pi h G (altOptInitW 1)) G) := by
    rw [altOptIter_succ, altOptIter_zero, altOptStep_def]
  rw [h1]
  exact (receivedSNR_siso_global_max hγ zero_le_one h G).2.2.2 φ w hw

/-! ### 3. Non-Degenerate Benchmark Witness -/

/-- Non-degenerate 2-element SISO FRIS benchmark (`M = 2, L = 1`, `h = [1, i]`, `G = [1, 1]^T`,
`γ̄ = 1`, `P_max = 1`): `altOptIter` strictly improves the received SNR from `2` at
initialization `k = 0` to the global SISO maximum `4` at iteration `k = 1`. -/
theorem altOptIter_two_element_benchmark :
    let h : Fin 2 → ℂ := ![1, Complex.I]
    let G : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
    receivedSNR 1 h (altOptIter h G 0).1 G (altOptIter h G 0).2 = 2 ∧
      receivedSNR 1 h (altOptIter h G 1).1 G (altOptIter h G 1).2 = 4 ∧
      receivedSNR 1 h (altOptIter h G 0).1 G (altOptIter h G 0).2 <
        receivedSNR 1 h (altOptIter h G 1).1 G (altOptIter h G 1).2 := by
  dsimp only
  let h : Fin 2 → ℂ := ![1, Complex.I]
  let G : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  have hsnr0 : receivedSNR 1 h (altOptIter h G 0).1 G (altOptIter h G 0).2 = 2 := by
    rw [receivedSNR_def, effectiveChannel_eq_sum]
    simp only [altOptIter_zero, altOptInitW, Fin.sum_univ_two, Fin.sum_univ_one,
      Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Nat.cast_one, Real.sqrt_one, div_one, Complex.ofReal_one, one_mul, RCLike.star_def]
    simp only [h, G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      map_one, Complex.conj_I, mul_one]
    rw [show (1 : ℂ) + -Complex.I = ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I by simp,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    norm_num
  have hsnr1 : receivedSNR 1 h (altOptIter h G 1).1 G (altOptIter h G 1).2 = 4 := by
    have h1 : altOptIter h G 1 =
        (optimalPhaseShiftMod2Pi h G (altOptInitW 1),
          mrtBeamformer 1 h (optimalPhaseShiftMod2Pi h G (altOptInitW 1)) G) := by
      rw [altOptIter_succ, altOptIter_zero, altOptStep_def]
    rw [h1]
    have hatt := (receivedSNR_siso_global_max zero_le_one zero_le_one h G).2.2.1
    rw [hatt]
    simp only [h, G, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, norm_one, Complex.norm_I]
    norm_num
  exact ⟨hsnr0, hsnr1, by linarith⟩

end Papers.arxiv_2511_18663

end

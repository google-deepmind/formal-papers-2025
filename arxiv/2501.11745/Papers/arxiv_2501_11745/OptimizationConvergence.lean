module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Hayssam Dahrouj,
   Nour Kouzayha, Hesham ElSawy, Tareq Y. Al-Naffouri, "Personalized Federated Learning for
   Cellular VR: Online Learning and Dynamic Caching", arXiv:2501.11745 (v2),
   https://arxiv.org/abs/2501.11745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11745.OneBitStepDescent

import Mathlib.Probability.ConditionalProbability

/-!
# DP-FL Algorithms and Convergence Guarantees (`thm:guarant`, `thm:guarant_delay`)

Formalizes Algorithm 1 (`\label{alg:depe_fl_algo}`), Theorem 2 (`\label{thm:guarant}`),
Algorithm 2 (`\label{alg:depe_fl_algo_vr}`), Theorem 3 (`\label{thm:guarant_delay}`), and the
full Appendix B (`\label{appendix:proof_convg_cachingvr}`) and Appendix C
(`\label{appendix:proof_convg_cachingvr_delay}`) convergence proofs of `arXiv:2501.11745v2`:

1. Explicit multi-BS (`B` base stations) four-block DP-FL iterative update (`dpflWeightStep`,
   `dpflSignStep`, `dpflStep`, `dpflTrajectory`) using `Optimization.convexProj` for
   temporal/spatial weights `(σ, ρ, υ)` and simplex-weighted one-bit signSGD (`Real.sign` across
   `m : Fin B` with `∑ m, w m ≤ 1`) for caching strategy vectors `φ`.
2. Proof of Theorem 2 (`thm_guarant`) directly from `dpflTrajectory` and Assumptions 1–6
   (coordinate-`L` smoothness in `φ`, mini-batch variance reduction in `gtilde`, and
   `TauCeti.HasLipschitzGrad` smoothness in `(σ, ρ, υ)`), combining
   `coord_smooth_one_bit_step_multi`, `integral_abs_mul_sign_mismatch_le`, and
   `proj_grad_smooth_step_bound`.
3. Scaled-gradient comparison (`thm_guarant_scaled_le`) for
   `delta, lam, zeta ≤ 2 * √T` via `scaledProjectedGradient`.
4. Proof of Theorem 3 (`thm_guarant_delay`) for delay-aware DP-FL by conditioning on the
   no-outage event `{ω | lamAzuma ≤ Y T ω}ᶜ` via `ProbabilityTheory.cond`, applying `thm_guarant`
   to the conditional probability measure and `supermartingale_azuma_tail` (Lemma 1) to the outage
   event, yielding the sound `exp(-lamAzuma^2 / (2 * T * C^2))` delay factor.

## Main declarations

* `Papers.«arxiv-2501.11745».dpflWeightStep`, `Papers.«arxiv-2501.11745».dpflSignStep`,
  `Papers.«arxiv-2501.11745».dpflStep`, `Papers.«arxiv-2501.11745».dpflTrajectory`:
  explicit multi-BS DP-FL alternating projected-gradient and one-bit signSGD trajectory
  (Algorithms 1–2).
* `Papers.«arxiv-2501.11745».dpflStationarityTerm`,
  `Papers.«arxiv-2501.11745».dpflIterStationarity`:
  per-iteration stationarity measure `Δ_b^t` across weighted multi-BS `φ` and projected
  `(σ, ρ, υ)` blocks.
* `Papers.«arxiv-2501.11745».thm_guarant`:
  Theorem 2 (`\label{thm:guarant}`), `O(1 / √T)` convergence guarantee for Algorithm 1.
* `Papers.«arxiv-2501.11745».thm_guarant_delay`:
  Theorem 3 (`\label{thm:guarant_delay}`), delay-aware conditional Azuma–convergent bound for
  Algorithm 2.

## Source correspondence

* `single_main.tex` (`arXiv:2501.11745v2`), Algorithm 1
  (`\label{alg:depe_fl_algo}`), Assumptions 1–6 (lines 385–403), Theorem 2
  (`\label{thm:guarant}`), Algorithm 2 (`\label{alg:depe_fl_algo_vr}`), Theorem 3
  (`\label{thm:guarant_delay}`), Appendix B (`\label{appendix:proof_convg_cachingvr}`),
  and Appendix C (`\label{appendix:proof_convg_cachingvr_delay}`).

## Formalization notes

See `README.md#formalization-notes` for statement and proof discrepancies in Theorem 2 and
Theorem 3, including the sign/min-vs-max step direction, Algorithm 1 `φ`-projection and
`ℓ₁`-vs-`ℓ₂` projection mismatches, Appendix B cross-term omission, Eq. (46) `|g| = √θ`
identification, simplex weight dropping, telescoping index swaps, Assumptions 4–6 Lipschitz vs.
smoothness wording, the `1 - δ / (2 * √T)` positivity threshold `T ≥ (δ/2)^2`, Appendix C's
`exp(-x) ≤ 1 - x` reversal, and the `O(1/T)` vs. `O(1/√T)` rate prose claim.
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib Set
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2501_11745

/-! ### Algorithm 1 & 2 DP-FL Iterates and Stationarity Measure -/

section DPFLAlgorithm

/-- Projected gradient update step `Π_K[x - μ • g x]` for temporal/spatial weight vectors
`(σ, ρ, υ)` (Algorithm 1, Eqs. (350), (355), (360)). -/
noncomputable def dpflWeightStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (μ : ℝ) (g : H → H) (x : H) : H :=
  Optimization.convexProj K (x - μ • g x)

/-- Defining formula for `dpflWeightStep`. -/
theorem dpflWeightStep_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (μ : ℝ) (g : H → H) (x : H) :
    dpflWeightStep K μ g x = Optimization.convexProj K (x - μ • g x) := rfl

/-- Multi-BS one-bit signSGD update step `φ - η * ∑ m, w m * Real.sign (gtilde m)` for caching
strategy vectors across `B` base stations (Eqs. (379), (817)). -/
noncomputable def dpflSignStep {d B : ℕ} (w : Fin B → ℝ) (η : ℝ)
    (gtilde : Fin B → Fin d → ℝ) (φ : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ φ i - η * ∑ m : Fin B, w m * Real.sign (gtilde m i)

/-- Defining formula for `dpflSignStep`. -/
theorem dpflSignStep_def {d B : ℕ} (w : Fin B → ℝ) (η : ℝ)
    (gtilde : Fin B → Fin d → ℝ) (φ : Fin d → ℝ) :
    dpflSignStep w η gtilde φ =
      fun i ↦ φ i - η * ∑ m : Fin B, w m * Real.sign (gtilde m i) := rfl

/-- Coordinatewise displacement
`dpflSignStep w η gtilde φ i - φ i = -(η * ∑ m, w m * Real.sign (gtilde m i))`. -/
theorem dpflSignStep_sub_apply {d B : ℕ} (w : Fin B → ℝ) (η : ℝ)
    (gtilde : Fin B → Fin d → ℝ) (φ : Fin d → ℝ) (i : Fin d) :
    dpflSignStep w η gtilde φ i - φ i =
      -(η * ∑ m : Fin B, w m * Real.sign (gtilde m i)) := by
  simp only [dpflSignStep_def]
  ring

/-- Single round of the four-block DP-FL update `(φ, σ, ρ, υ) ↦ (φ', σ', ρ', υ')`:
updates `υ`, `ρ`, `σ` via projected gradient steps and `φ` via multi-BS one-bit signSGD. -/
noncomputable def dpflStep {d B : ℕ} {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ]
    (Kσ : Set Hσ) (Kρ : Set Hρ) (Kυ : Set Hυ)
    (w : Fin B → ℝ)
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (η μ ν ι : ℝ) (gtilde : Fin B → Fin d → ℝ)
    (state : (Fin d → ℝ) × Hσ × Hρ × Hυ) :
    (Fin d → ℝ) × Hσ × Hρ × Hυ :=
  let φ := state.1
  let σ := state.2.1
  let ρ := state.2.2.1
  let υ := state.2.2.2
  let υ' := dpflWeightStep Kυ ι (gυ φ σ ρ) υ
  let ρ' := dpflWeightStep Kρ ν (fun r ↦ gρ φ σ r υ') ρ
  let σ' := dpflWeightStep Kσ μ (fun s ↦ gσ φ s ρ' υ') σ
  let φ' := dpflSignStep w η gtilde φ
  (φ', σ', ρ', υ')

/-- Multi-round DP-FL iterate sequence starting from `(φ₀, σ₀, ρ₀, υ₀)` under per-BS
stochastic gradient oracle sequence `gtilde : ℕ → Fin B → Fin d → ℝ`. -/
noncomputable def dpflTrajectory {d B : ℕ} {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ]
    (Kσ : Set Hσ) (Kρ : Set Hρ) (Kυ : Set Hυ)
    (w : Fin B → ℝ)
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (η μ ν ι : ℝ) (gtilde : ℕ → Fin B → Fin d → ℝ)
    (φ₀ : Fin d → ℝ) (σ₀ : Hσ) (ρ₀ : Hρ) (υ₀ : Hυ) :
    ℕ → (Fin d → ℝ) × Hσ × Hρ × Hυ
  | 0 => (φ₀, σ₀, ρ₀, υ₀)
  | t + 1 => dpflStep Kσ Kρ Kυ w gσ gρ gυ η μ ν ι (gtilde t)
      (dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η μ ν ι gtilde φ₀ σ₀ ρ₀ υ₀ t)

/-- Base case `dpflTrajectory ... 0 = (φ₀, σ₀, ρ₀, υ₀)`. -/
@[simp]
theorem dpflTrajectory_zero {d B : ℕ} {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ]
    (Kσ : Set Hσ) (Kρ : Set Hρ) (Kυ : Set Hυ)
    (w : Fin B → ℝ)
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (η μ ν ι : ℝ) (gtilde : ℕ → Fin B → Fin d → ℝ)
    (φ₀ : Fin d → ℝ) (σ₀ : Hσ) (ρ₀ : Hρ) (υ₀ : Hυ) :
    dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η μ ν ι gtilde φ₀ σ₀ ρ₀ υ₀ 0 =
      (φ₀, σ₀, ρ₀, υ₀) := rfl

/-- Step recurrence for `dpflTrajectory`. -/
@[simp]
theorem dpflTrajectory_succ {d B : ℕ} {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ]
    (Kσ : Set Hσ) (Kρ : Set Hρ) (Kυ : Set Hυ)
    (w : Fin B → ℝ)
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (η μ ν ι : ℝ) (gtilde : ℕ → Fin B → Fin d → ℝ)
    (φ₀ : Fin d → ℝ) (σ₀ : Hσ) (ρ₀ : Hρ) (υ₀ : Hυ) (t : ℕ) :
    dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η μ ν ι gtilde φ₀ σ₀ ρ₀ υ₀ (t + 1) =
      dpflStep Kσ Kρ Kυ w gσ gρ gυ η μ ν ι (gtilde t)
        (dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η μ ν ι gtilde φ₀ σ₀ ρ₀ υ₀ t) := rfl

/-- All weight iterates `(σ_t, ρ_t, υ_t)` stay feasible in `Kσ × Kρ × Kυ` for all `t ≥ 0`. -/
theorem dpflTrajectory_mem {d B : ℕ} {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ] [CompleteSpace Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ] [CompleteSpace Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ] [CompleteSpace Hυ]
    {Kσ : Set Hσ} (hKσ_ne : Kσ.Nonempty) (hKσ_cl : IsClosed Kσ) (hKσ_cv : Convex ℝ Kσ)
    {Kρ : Set Hρ} (hKρ_ne : Kρ.Nonempty) (hKρ_cl : IsClosed Kρ) (hKρ_cv : Convex ℝ Kρ)
    {Kυ : Set Hυ} (hKυ_ne : Kυ.Nonempty) (hKυ_cl : IsClosed Kυ) (hKυ_cv : Convex ℝ Kυ)
    (w : Fin B → ℝ)
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (η μ ν ι : ℝ) (gtilde : ℕ → Fin B → Fin d → ℝ)
    (φ₀ : Fin d → ℝ) {σ₀ : Hσ} {ρ₀ : Hρ} {υ₀ : Hυ}
    (hσ0 : σ₀ ∈ Kσ) (hρ0 : ρ₀ ∈ Kρ) (hυ0 : υ₀ ∈ Kυ) (t : ℕ) :
    let st := dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η μ ν ι gtilde φ₀ σ₀ ρ₀ υ₀ t
    st.2.1 ∈ Kσ ∧ st.2.2.1 ∈ Kρ ∧ st.2.2.2 ∈ Kυ := by
  induction t with
  | zero => exact ⟨hσ0, hρ0, hυ0⟩
  | succ k _ =>
    refine ⟨?_, ?_, ?_⟩
    · exact Optimization.convexProj_mem hKσ_ne hKσ_cl hKσ_cv _
    · exact Optimization.convexProj_mem hKρ_ne hKρ_cl hKρ_cv _
    · exact Optimization.convexProj_mem hKυ_ne hKυ_cl hKυ_cv _

/-- Per-iteration stationarity measure `Δ_b^t` appearing in Theorems 2 and 3 (Eqs. (433) and
(517)): combines the weighted `‖g‖₁` sum with `(1 - c / (2 * √T)) * ‖∇_K‖²` across `(σ, ρ, υ)`. -/
noncomputable def dpflStationarityTerm (T : ℕ) (δ lam ζ : ℝ)
    (gL1Norm gradSqSigma gradSqRho gradSqUpsilon : ℝ) : ℝ :=
  gL1Norm +
    (1 - δ / (2 * Real.sqrt T)) * gradSqSigma +
    (1 - lam / (2 * Real.sqrt T)) * gradSqRho +
    (1 - ζ / (2 * Real.sqrt T)) * gradSqUpsilon

/-- Defining formula for `dpflStationarityTerm`. -/
theorem dpflStationarityTerm_def (T : ℕ) (δ lam ζ : ℝ)
    (gL1Norm gradSqSigma gradSqRho gradSqUpsilon : ℝ) :
    dpflStationarityTerm T δ lam ζ gL1Norm gradSqSigma gradSqRho gradSqUpsilon =
      gL1Norm +
        (1 - δ / (2 * Real.sqrt T)) * gradSqSigma +
        (1 - lam / (2 * Real.sqrt T)) * gradSqRho +
        (1 - ζ / (2 * Real.sqrt T)) * gradSqUpsilon := rfl

/-- Nonnegativity of `dpflStationarityTerm` once `T` exceeds the smoothness-threshold condition
`δ ≤ 2 * √T`, `lam ≤ 2 * √T`, `ζ ≤ 2 * √T`. -/
theorem dpflStationarityTerm_nonneg {T : ℕ} {δ lam ζ : ℝ}
    (hδ : δ ≤ 2 * Real.sqrt T) (hlam : lam ≤ 2 * Real.sqrt T) (hζ : ζ ≤ 2 * Real.sqrt T)
    {gL1Norm gradSqSigma gradSqRho gradSqUpsilon : ℝ}
    (hg : 0 ≤ gL1Norm) (hs : 0 ≤ gradSqSigma) (hr : 0 ≤ gradSqRho) (hu : 0 ≤ gradSqUpsilon) :
    0 ≤ dpflStationarityTerm T δ lam ζ gL1Norm gradSqSigma gradSqRho gradSqUpsilon := by
  rw [dpflStationarityTerm_def]
  have hc : ∀ c, c ≤ 2 * Real.sqrt T → 0 ≤ 1 - c / (2 * Real.sqrt T) := fun c hc ↦ by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg T) with h0 | hpos
    · have h0' : Real.sqrt T = 0 := h0.symm
      simp [h0']
    · rw [sub_nonneg, div_le_one (by positivity)]
      exact hc
  exact add_nonneg (add_nonneg (add_nonneg hg (mul_nonneg (hc δ hδ) hs))
    (mul_nonneg (hc lam hlam) hr)) (mul_nonneg (hc ζ hζ) hu)

/-- Round-`t` multi-BS stationarity quantity `Δ_b^t` evaluated along the DP-FL trajectory `traj`
with weights `w : Fin B → ℝ`, canonical projected gradients on `(Kσ, Kρ, Kυ)`, and step size
`η = 1 / √T`. -/
noncomputable def dpflIterStationarity {d B : ℕ} {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ]
    (Kσ : Set Hσ) (Kρ : Set Hρ) (Kυ : Set Hυ)
    (w : Fin B → ℝ)
    (gφ : (Fin d → ℝ) → Hσ → Hρ → Hυ → (Fin d → ℝ))
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (T : ℕ) (delta lam zeta : ℝ)
    (traj : ℕ → (Fin d → ℝ) × Hσ × Hρ × Hυ) (t : ℕ) : ℝ :=
  let η := 1 / Real.sqrt T
  let st := traj t
  let st' := traj (t + 1)
  dpflStationarityTerm T delta lam zeta
    (∑ m : Fin B, w m * vecL1Norm (gφ st.1 st'.2.1 st'.2.2.1 st'.2.2.2))
    (‖projectedGradient Kσ η (fun s ↦ gσ st.1 s st'.2.2.1 st'.2.2.2) st.2.1‖ ^ 2)
    (‖projectedGradient Kρ η (fun r ↦ gρ st.1 st.2.1 r st'.2.2.2) st.2.2.1‖ ^ 2)
    (‖projectedGradient Kυ η (gυ st.1 st.2.1 st.2.2.1) st.2.2.2‖ ^ 2)

/-- Defining formula for `dpflIterStationarity`. -/
theorem dpflIterStationarity_def {d B : ℕ} {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ]
    (Kσ : Set Hσ) (Kρ : Set Hρ) (Kυ : Set Hυ)
    (w : Fin B → ℝ)
    (gφ : (Fin d → ℝ) → Hσ → Hρ → Hυ → (Fin d → ℝ))
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (T : ℕ) (delta lam zeta : ℝ)
    (traj : ℕ → (Fin d → ℝ) × Hσ × Hρ × Hυ) (t : ℕ) :
    dpflIterStationarity Kσ Kρ Kυ w gφ gσ gρ gυ T delta lam zeta traj t =
      let η := 1 / Real.sqrt T
      let st := traj t
      let st' := traj (t + 1)
      dpflStationarityTerm T delta lam zeta
        (∑ m : Fin B, w m * vecL1Norm (gφ st.1 st'.2.1 st'.2.2.1 st'.2.2.2))
        (‖projectedGradient Kσ η (fun s ↦ gσ st.1 s st'.2.2.1 st'.2.2.2) st.2.1‖ ^ 2)
        (‖projectedGradient Kρ η (fun r ↦ gρ st.1 st.2.1 r st'.2.2.2) st.2.2.1‖ ^ 2)
        (‖projectedGradient Kυ η (gυ st.1 st.2.1 st.2.2.1) st.2.2.2‖ ^ 2) := rfl

end DPFLAlgorithm

/-! ### Telescoping Convergence: Theorems 2 & 3 (`thm:guarant`, `thm:guarant_delay`) -/

section ConvergenceTheorems

/-- When step size `η = 1 / √T` with `1 ≤ T`, `η * (1 - c / (2 * √T)) = η - (c / 2) * η ^ 2`. -/
private lemma step_rate_identity {T : ℕ} (hT : 1 ≤ T) (c : ℝ) :
    (1 / Real.sqrt T) * (1 - c / (2 * Real.sqrt T)) =
      (1 / Real.sqrt T) - c / 2 * (1 / Real.sqrt T) ^ 2 := by
  have hpos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  field_simp

/-- Internal telescoping inequality summing one-step expected descent bounds over `t < T`. -/
private lemma telescoping_stationarity_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {T : ℕ} (hT : 1 ≤ T)
    (J0 JStar : ℝ) (J : ℕ → Ω → ℝ) (delta lam zeta Lsum omegaSum : ℝ)
    (gL1 gradSqSigma gradSqRho gradSqUpsilon : ℕ → Ω → ℝ)
    (hJ0 : J 0 = fun _ ↦ J0)
    (hJ_lower : ∀ᵐ ω ∂P, JStar ≤ J T ω)
    (hJ_int : ∀ t ≤ T, Integrable (J t) P)
    (hg_int : ∀ t < T, Integrable (gL1 t) P)
    (hs_int : ∀ t < T, Integrable (gradSqSigma t) P)
    (hr_int : ∀ t < T, Integrable (gradSqRho t) P)
    (hu_int : ∀ t < T, Integrable (gradSqUpsilon t) P)
    (hstep : ∀ t < T,
      ∫ ω, (J (t + 1) ω - J t ω) ∂P ≤
        -(1 / Real.sqrt T) * ∫ ω, dpflStationarityTerm T delta lam zeta
          (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω) ∂P +
          ((1 / Real.sqrt T) ^ 2 / 2 * Lsum +
            2 * (1 / Real.sqrt T) * (omegaSum / Real.sqrt T))) :
    ∫ ω, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      dpflStationarityTerm T delta lam zeta
        (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω)) ∂P ≤
      (1 / Real.sqrt T) * (2 * omegaSum + Lsum / 2 + (J0 - JStar)) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let η : ℝ := 1 / Real.sqrt T
  have hη_pos : 0 < η := one_div_pos.mpr hsqrt_pos
  have htele : ∫ ω, (J T ω - J 0 ω) ∂P =
      ∑ t ∈ Finset.range T, ∫ ω, (J (t + 1) ω - J t ω) ∂P := by
    have hid : (fun ω ↦ J T ω - J 0 ω) =
        fun ω ↦ ∑ t ∈ Finset.range T, (J (t + 1) ω - J t ω) := by
      ext ω
      exact (Finset.sum_range_sub (fun t ↦ J t ω) T).symm
    rw [hid]
    exact integral_finsetSum _ fun t ht ↦
      (hJ_int (t + 1) (by have := Finset.mem_range.mp ht; omega)).sub
        (hJ_int t (by have := Finset.mem_range.mp ht; omega))
  have hJ_diff_ge : JStar - J0 ≤ ∫ ω, (J T ω - J 0 ω) ∂P := by
    have hle_ae : ∀ᵐ ω ∂P, JStar - J0 ≤ J T ω - J 0 ω := by
      filter_upwards [hJ_lower] with ω hω
      rw [hJ0]
      linarith
    have hc_int : Integrable (fun _ : Ω ↦ JStar - J0) P := integrable_const _
    have hdiff_int : Integrable (fun ω ↦ J T ω - J 0 ω) P :=
      (hJ_int T le_rfl).sub (hJ_int 0 (Nat.zero_le T))
    have hmon := integral_mono_ae hc_int hdiff_int hle_ae
    simpa [integral_const, probReal_univ] using hmon
  have hsum_le : ∑ t ∈ Finset.range T, ∫ ω, (J (t + 1) ω - J t ω) ∂P ≤
      -η * ∑ t ∈ Finset.range T, ∫ ω,
        dpflStationarityTerm T delta lam zeta
          (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω) ∂P +
      (T : ℝ) * (η ^ 2 / 2 * Lsum + 2 * η * (omegaSum / Real.sqrt T)) := by
    calc ∑ t ∈ Finset.range T, ∫ ω, (J (t + 1) ω - J t ω) ∂P
        ≤ ∑ t ∈ Finset.range T,
            (-η * ∫ ω, dpflStationarityTerm T delta lam zeta
              (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω) ∂P +
            (η ^ 2 / 2 * Lsum + 2 * η * (omegaSum / Real.sqrt T))) :=
          Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = -η * ∑ t ∈ Finset.range T, ∫ ω, dpflStationarityTerm T delta lam zeta
            (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω) ∂P +
          (T : ℝ) * (η ^ 2 / 2 * Lsum + 2 * η * (omegaSum / Real.sqrt T)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
  have havg_eq : ∫ ω, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      dpflStationarityTerm T delta lam zeta
        (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω)) ∂P =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dpflStationarityTerm T delta lam zeta
        (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω) ∂P := by
    rw [integral_const_mul, integral_finsetSum]
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    simp_rw [dpflStationarityTerm_def]
    exact (((hg_int t ht_lt).add ((hs_int t ht_lt).const_mul _)).add
      ((hr_int t ht_lt).const_mul _)).add ((hu_int t ht_lt).const_mul _)
  rw [havg_eq]
  have hcomb : η * ∑ t ∈ Finset.range T, ∫ ω, dpflStationarityTerm T delta lam zeta
      (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω) ∂P ≤
      (J0 - JStar) + (T : ℝ) * (η ^ 2 / 2 * Lsum + 2 * η * (omegaSum / Real.sqrt T)) := by
    linarith [hJ_diff_ge, htele, hsum_le]
  have hscaled : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dpflStationarityTerm T delta lam zeta
      (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω) ∂P ≤
      (1 / ((T : ℝ) * η)) *
        ((J0 - JStar) + (T : ℝ) * (η ^ 2 / 2 * Lsum + 2 * η * (omegaSum / Real.sqrt T))) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / ((T : ℝ) * η))
    have hpre : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dpflStationarityTerm T delta lam zeta
          (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω) ∂P =
        (1 / ((T : ℝ) * η)) * (η * ∑ t ∈ Finset.range T, ∫ ω, dpflStationarityTerm T delta lam zeta
          (gL1 t ω) (gradSqSigma t ω) (gradSqRho t ω) (gradSqUpsilon t ω) ∂P) := by
      field_simp
    rw [hpre]
    exact hmul
  refine hscaled.trans_eq ?_
  have hsq : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
  dsimp only [η]
  have hrT_ne : Real.sqrt T ≠ 0 := hsqrt_pos.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  calc (1 / ((T : ℝ) * (1 / Real.sqrt T))) *
        ((J0 - JStar) + (T : ℝ) * ((1 / Real.sqrt T) ^ 2 / 2 * Lsum +
          2 * (1 / Real.sqrt T) * (omegaSum / Real.sqrt T)))
      = (1 / ((Real.sqrt T ^ 2) * (1 / Real.sqrt T))) *
        ((J0 - JStar) + (Real.sqrt T ^ 2) * ((1 / Real.sqrt T) ^ 2 / 2 * Lsum +
          2 * (1 / Real.sqrt T) * (omegaSum / Real.sqrt T))) := by
          rw [hsq]
    _ = (1 / Real.sqrt T) * (2 * omegaSum + Lsum / 2 + (J0 - JStar)) := by
          field_simp
          ring

/-- **Theorem 2 (Eq. (27), Appendix B)**:
Convergence guarantee for the multi-BS four-block DP-FL trajectory (`dpflTrajectory`) across `B`
base stations with simplex weights `w : Fin B → ℝ` (`0 ≤ w m`, `∑ m, w m = 1`), step size
`η = 1 / √T` (`1 ≤ T`), and smoothness-threshold bounds `delta, lam, zeta ≤ 2 * √T` under
Assumptions 1–6 (`JStar ≤ J`, coordinate-`L` smoothness in `φ`, per-BS mini-batch gradient MSE
`ω_{m,i}^2 / T`, and `TauCeti.HasLipschitzGrad` smoothness `(δ, λ, ζ)` on convex closed
constraint sets `(Kσ, Kρ, Kυ)`):
`E[(1 / T) * ∑ t ∈ range T, Δ_b^t] ≤`
`(1 / √T) * (2 * ∑ m, w m * ∑ i, ω_{m,i} + (∑ L_i) / 2 + (J_0 - J*))`.
-/
theorem thm_guarant {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℕ} (hT : 1 ≤ T) {d B : ℕ}
    {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ] [CompleteSpace Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ] [CompleteSpace Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ] [CompleteSpace Hυ]
    {Kσ : Set Hσ} (hKσ_ne : Kσ.Nonempty) (hKσ_cl : IsClosed Kσ) (hKσ_cv : Convex ℝ Kσ)
    {Kρ : Set Hρ} (hKρ_ne : Kρ.Nonempty) (hKρ_cl : IsClosed Kρ) (hKρ_cv : Convex ℝ Kρ)
    {Kυ : Set Hυ} (hKυ_ne : Kυ.Nonempty) (hKυ_cl : IsClosed Kυ) (hKυ_cv : Convex ℝ Kυ)
    (w : Fin B → ℝ) (hw : ∀ m, 0 ≤ w m) (hw_sum : ∑ m : Fin B, w m = 1)
    (J : (Fin d → ℝ) → Hσ → Hρ → Hυ → ℝ) (JStar : ℝ)
    (gφ : (Fin d → ℝ) → Hσ → Hρ → Hυ → (Fin d → ℝ))
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (L : Fin d → ℝ) (hL : ∀ i, 0 ≤ L i) (delta lam zeta : ℝ)
    (hδ : delta ≤ 2 * Real.sqrt T) (hlam : lam ≤ 2 * Real.sqrt T) (hζ : zeta ≤ 2 * Real.sqrt T)
    (omegaBound : Fin B → Fin d → ℝ) (homega : ∀ m i, 0 ≤ omegaBound m i)
    (gtilde : ℕ → Ω → Fin B → Fin d → ℝ)
    (φ₀ : Fin d → ℝ) {σ₀ : Hσ} {ρ₀ : Hρ} {υ₀ : Hυ}
    (hσ0 : σ₀ ∈ Kσ) (hρ0 : ρ₀ ∈ Kρ) (hυ0 : υ₀ ∈ Kυ)
    (hJ_lower : ∀ φ σ ρ υ, JStar ≤ J φ σ ρ υ)
    (hsmooth_φ : ∀ φ₁ φ₂ σ ρ υ,
      |J φ₂ σ ρ υ - (J φ₁ σ ρ υ + ∑ i : Fin d, gφ φ₁ σ ρ υ i * (φ₂ i - φ₁ i))| ≤
        ∑ i : Fin d, (L i / 2) * (φ₂ i - φ₁ i) ^ 2)
    (hsmooth_σ : ∀ φ ρ υ,
      TauCeti.HasLipschitzGrad delta (fun s ↦ J φ s ρ υ) (fun s ↦ gσ φ s ρ υ))
    (hsmooth_ρ : ∀ φ σ υ,
      TauCeti.HasLipschitzGrad lam (fun r ↦ J φ σ r υ) (fun r ↦ gρ φ σ r υ))
    (hsmooth_υ : ∀ φ σ ρ,
      TauCeti.HasLipschitzGrad zeta (fun u ↦ J φ σ ρ u) (fun u ↦ gυ φ σ ρ u))
    (hJ_int : ∀ t ≤ T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦ J (traj ω t).1 (traj ω t).2.1 (traj ω t).2.2.1 (traj ω t).2.2.2) P)
    (hg_int : ∀ t < T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦ ∑ m : Fin B, w m *
        vecL1Norm (gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2)) P)
    (hgradσ_int : ∀ t < T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        ‖projectedGradient Kσ η (fun s ↦ gσ (traj ω t).1 s
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2) (traj ω t).2.1‖ ^ 2) P)
    (hgradρ_int : ∀ t < T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        ‖projectedGradient Kρ η (fun r ↦ gρ (traj ω t).1 (traj ω t).2.1 r
          (traj ω (t + 1)).2.2.2) (traj ω t).2.2.1‖ ^ 2) P)
    (hgradυ_int : ∀ t < T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        ‖projectedGradient Kυ η (gυ (traj ω t).1 (traj ω t).2.1
          (traj ω t).2.2.1) (traj ω t).2.2.2‖ ^ 2) P)
    (hmis_int : ∀ t < T, ∀ m : Fin B, ∀ i : Fin d,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        |gφ (traj ω t).1 (traj ω (t + 1)).2.1 (traj ω (t + 1)).2.2.1
            (traj ω (t + 1)).2.2.2 i| *
          (if Real.sign (gtilde t ω m i) ≠
              Real.sign (gφ (traj ω t).1 (traj ω (t + 1)).2.1
                (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i)
           then (1 : ℝ) else 0)) P)
    (hgt_int1 : ∀ t < T, ∀ m : Fin B, ∀ i : Fin d,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        |gtilde t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i|) P)
    (hgt_int2 : ∀ t < T, ∀ m : Fin B, ∀ i : Fin d,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        (gtilde t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2) P)
    (hgt_var : ∀ t < T, ∀ m : Fin B, ∀ i : Fin d,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      ∫ ω, (gtilde t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
        (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂P ≤
        omegaBound m i ^ 2 / (T : ℝ)) :
    let η := 1 / Real.sqrt T
    let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
      (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
    ∫ ω, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      dpflIterStationarity Kσ Kρ Kυ w gφ gσ gρ gυ T delta lam zeta (traj ω) t) ∂P ≤
      (1 / Real.sqrt T) *
        (2 * (∑ m : Fin B, w m * ∑ i : Fin d, omegaBound m i) +
          (∑ i : Fin d, L i) / 2 + (J φ₀ σ₀ ρ₀ υ₀ - JStar)) := by
  dsimp only
  have _ := hδ
  have _ := hlam
  have _ := hζ
  let η : ℝ := 1 / Real.sqrt T
  let traj : Ω → ℕ → (Fin d → ℝ) × Hσ × Hρ × Hυ := fun ω ↦
    dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
  have hsqrt_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hη_pos : 0 < η := one_div_pos.mpr hsqrt_pos
  let Jval : ℕ → Ω → ℝ := fun t ω ↦
    J (traj ω t).1 (traj ω t).2.1 (traj ω t).2.2.1 (traj ω t).2.2.2
  let gL1 : ℕ → Ω → ℝ := fun t ω ↦
    ∑ m : Fin B, w m * vecL1Norm (gφ (traj ω t).1 (traj ω (t + 1)).2.1
      (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2)
  let gSqσ : ℕ → Ω → ℝ := fun t ω ↦
    ‖projectedGradient Kσ η (fun s ↦ gσ (traj ω t).1 s
      (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2) (traj ω t).2.1‖ ^ 2
  let gSqρ : ℕ → Ω → ℝ := fun t ω ↦
    ‖projectedGradient Kρ η (fun r ↦ gρ (traj ω t).1 (traj ω t).2.1 r
      (traj ω (t + 1)).2.2.2) (traj ω t).2.2.1‖ ^ 2
  let gSqυ : ℕ → Ω → ℝ := fun t ω ↦
    ‖projectedGradient Kυ η (gυ (traj ω t).1 (traj ω t).2.1
      (traj ω t).2.2.1) (traj ω t).2.2.2‖ ^ 2
  let omegaSum : ℝ := ∑ m : Fin B, w m * ∑ i : Fin d, omegaBound m i
  have hstep : ∀ t < T,
      ∫ ω, (Jval (t + 1) ω - Jval t ω) ∂P ≤
        -η * ∫ ω, dpflStationarityTerm T delta lam zeta
          (gL1 t ω) (gSqσ t ω) (gSqρ t ω) (gSqυ t ω) ∂P +
          (η ^ 2 / 2 * (∑ i : Fin d, L i) +
            2 * η * (omegaSum / Real.sqrt T)) := by
    intro t ht
    let gφt : Ω → Fin d → ℝ := fun ω ↦
      gφ (traj ω t).1 (traj ω (t + 1)).2.1 (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2
    let misTerm : Fin B → Fin d → Ω → ℝ := fun m i ω ↦
      |gφt ω i| * (if Real.sign (gtilde t ω m i) ≠ Real.sign (gφt ω i) then (1 : ℝ) else 0)
    let dPhi : Ω → ℝ := fun ω ↦
      -η * gL1 t ω + (η ^ 2 / 2) * (∑ i : Fin d, L i) +
        2 * η * ∑ m : Fin B, w m * ∑ i : Fin d, misTerm m i ω
    have hpt : ∀ ω, Jval (t + 1) ω - Jval t ω ≤
        dPhi ω - (η - delta / 2 * η ^ 2) * gSqσ t ω -
          (η - lam / 2 * η ^ 2) * gSqρ t ω - (η - zeta / 2 * η ^ 2) * gSqυ t ω := by
      intro ω
      have hmem := dpflTrajectory_mem hKσ_ne hKσ_cl hKσ_cv hKρ_ne hKρ_cl hKρ_cv
        hKυ_ne hKυ_cl hKυ_cv w gσ gρ gυ η η η η (fun k ↦ gtilde k ω) φ₀ hσ0 hρ0 hυ0 t
      have hmulti := coord_smooth_one_bit_step_multi L hL w hw hw_sum.le (fun _ ↦ gφt ω)
        (gtilde t ω) η hη_pos.le (traj ω t).1 (traj ω (t + 1)).1
        (dpflSignStep_sub_apply w η (gtilde t ω) (traj ω t).1)
      have hlhs_eq : ∑ i : Fin d, gφt ω i * ((traj ω (t + 1)).1 i - (traj ω t).1 i) =
          ∑ m : Fin B, w m * ∑ i : Fin d, gφt ω i * -(η * Real.sign (gtilde t ω m i)) := by
        have hstep_i : ∀ i : Fin d,
            gφt ω i * ((traj ω (t + 1)).1 i - (traj ω t).1 i) =
              ∑ m : Fin B, w m * (gφt ω i * -(η * Real.sign (gtilde t ω m i))) := fun i ↦ by
          change gφt ω i * (dpflSignStep w η (gtilde t ω) (traj ω t).1 i - (traj ω t).1 i) = _
          rw [dpflSignStep_sub_apply w η (gtilde t ω) (traj ω t).1 i,
            Finset.mul_sum, mul_neg, Finset.mul_sum]
          simp only [mul_neg, Finset.sum_neg_distrib]
          refine congrArg Neg.neg (Finset.sum_congr rfl fun m _ ↦ ?_)
          ring
        rw [Finset.sum_congr rfl fun i _ ↦ hstep_i i, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
      have hs := (le_abs_self _).trans (hsmooth_φ (traj ω t).1 (traj ω (t + 1)).1
        (traj ω (t + 1)).2.1 (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2)
      have h1 : Jval (t + 1) ω -
          J (traj ω t).1 (traj ω (t + 1)).2.1 (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 ≤
          dPhi ω := by
        have hlin : ∑ m : Fin B, w m * ∑ i : Fin d, gφt ω i * -(η * Real.sign (gtilde t ω m i)) ≤
            -η * gL1 t ω + 2 * η * ∑ m : Fin B, w m * ∑ i : Fin d, misTerm m i ω := hmulti.2
        have hquad : ∑ i : Fin d, (L i / 2) * ((traj ω (t + 1)).1 i - (traj ω t).1 i) ^ 2 ≤
            (η ^ 2 / 2) * ∑ i : Fin d, L i := hmulti.1
        change J (traj ω (t + 1)).1 (traj ω (t + 1)).2.1 (traj ω (t + 1)).2.2.1
            (traj ω (t + 1)).2.2.2 -
          J (traj ω t).1 (traj ω (t + 1)).2.1 (traj ω (t + 1)).2.2.1
            (traj ω (t + 1)).2.2.2 ≤ dPhi ω
        dsimp only [dPhi]
        linarith
      have h2 : J (traj ω t).1 (traj ω (t + 1)).2.1
            (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 -
          J (traj ω t).1 (traj ω t).2.1 (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 ≤
          -(η - delta / 2 * η ^ 2) * gSqσ t ω :=
        proj_grad_smooth_step_bound hKσ_ne hKσ_cl hKσ_cv (hsmooth_σ _ _ _) hη_pos hmem.1
      have h3 : J (traj ω t).1 (traj ω t).2.1 (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 -
          J (traj ω t).1 (traj ω t).2.1 (traj ω t).2.2.1 (traj ω (t + 1)).2.2.2 ≤
          -(η - lam / 2 * η ^ 2) * gSqρ t ω :=
        proj_grad_smooth_step_bound hKρ_ne hKρ_cl hKρ_cv (hsmooth_ρ _ _ _) hη_pos hmem.2.1
      have h4 : J (traj ω t).1 (traj ω t).2.1 (traj ω t).2.2.1 (traj ω (t + 1)).2.2.2 -
          Jval t ω ≤ -(η - zeta / 2 * η ^ 2) * gSqυ t ω :=
        proj_grad_smooth_step_bound hKυ_ne hKυ_cl hKυ_cv (hsmooth_υ _ _ _) hη_pos hmem.2.2
      linarith
    have hmis_inner_int : ∀ m : Fin B,
        Integrable (fun ω ↦ ∑ i : Fin d, misTerm m i ω) P := fun m ↦ by
      have h := integrable_finsetSum' Finset.univ fun i _ ↦ hmis_int t ht m i
      convert h using 1
      ext ω
      simp only [Finset.sum_apply]
      rfl
    have hmis_outer_int :
        Integrable (fun ω ↦ ∑ m : Fin B, w m * ∑ i : Fin d, misTerm m i ω) P := by
      have h := integrable_finsetSum' Finset.univ fun m _ ↦
        (hmis_inner_int m).const_mul (w m)
      convert h using 1
      ext ω
      simp only [Finset.sum_apply]
    have hdPhi_int : Integrable dPhi P :=
      (((hg_int t ht).const_mul (-η)).add
        (integrable_const ((η ^ 2 / 2) * ∑ i : Fin d, L i))).add
        (hmis_outer_int.const_mul (2 * η))
    have hdPhi_exp : ∫ ω, dPhi ω ∂P ≤
        -η * ∫ ω, gL1 t ω ∂P + η ^ 2 / 2 * (∑ i : Fin d, L i) +
          2 * η * (omegaSum / Real.sqrt T) := by
      have h1_int : Integrable
          (fun ω ↦ -η * gL1 t ω + (η ^ 2 / 2) * (∑ i : Fin d, L i)) P :=
        ((hg_int t ht).const_mul (-η)).add (integrable_const _)
      have heval : ∫ ω, dPhi ω ∂P =
          -η * ∫ ω, gL1 t ω ∂P + (η ^ 2 / 2) * (∑ i : Fin d, L i) +
            2 * η * ∑ m : Fin B, w m * ∑ i : Fin d, ∫ ω, misTerm m i ω ∂P := by
        change ∫ ω, ((-η * gL1 t ω + (η ^ 2 / 2) * (∑ i : Fin d, L i)) +
            2 * η * ∑ m : Fin B, w m * ∑ i : Fin d, misTerm m i ω) ∂P = _
        rw [integral_add h1_int (hmis_outer_int.const_mul (2 * η)),
          integral_add ((hg_int t ht).const_mul (-η)) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul,
          integral_finsetSum _ fun m _ ↦ (hmis_inner_int m).const_mul (w m)]
        congr 2
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hmis_int t ht m i]
      have hmis_sum : (∑ m : Fin B, w m * ∑ i : Fin d, ∫ ω, misTerm m i ω ∂P) ≤
          omegaSum / Real.sqrt T := by
        dsimp only [omegaSum]
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hw m)
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle := integral_abs_mul_sign_mismatch_le P
          (hmis_int t ht m i) (hgt_int1 t ht m i) (hgt_int2 t ht m i) (hgt_var t ht m i)
        refine hle.trans_eq ?_
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (homega m i)]
      rw [heval]
      linarith [mul_le_mul_of_nonneg_left hmis_sum (by positivity : 0 ≤ 2 * η)]
    have hdiff_int : Integrable (fun ω ↦ Jval (t + 1) ω - Jval t ω) P :=
      (hJ_int (t + 1) (by omega)).sub (hJ_int t (by omega))
    have hrhs_int : Integrable (fun ω ↦ dPhi ω -
        (η - delta / 2 * η ^ 2) * gSqσ t ω -
        (η - lam / 2 * η ^ 2) * gSqρ t ω -
        (η - zeta / 2 * η ^ 2) * gSqυ t ω) P :=
      (((hdPhi_int.sub ((hgradσ_int t ht).const_mul _)).sub
        ((hgradρ_int t ht).const_mul _)).sub ((hgradυ_int t ht).const_mul _))
    have hmono := integral_mono_ae hdiff_int hrhs_int (ae_of_all P hpt)
    have hsplit1 : ∫ ω, (dPhi ω -
        (η - delta / 2 * η ^ 2) * gSqσ t ω -
        (η - lam / 2 * η ^ 2) * gSqρ t ω -
        (η - zeta / 2 * η ^ 2) * gSqυ t ω) ∂P =
        ∫ ω, dPhi ω ∂P -
          (η - delta / 2 * η ^ 2) * ∫ ω, gSqσ t ω ∂P -
          (η - lam / 2 * η ^ 2) * ∫ ω, gSqρ t ω ∂P -
          (η - zeta / 2 * η ^ 2) * ∫ ω, gSqυ t ω ∂P := by
      have i1 : Integrable (fun ω ↦ dPhi ω - (η - delta / 2 * η ^ 2) * gSqσ t ω) P :=
        hdPhi_int.sub ((hgradσ_int t ht).const_mul _)
      have i2 : Integrable (fun ω ↦ (dPhi ω - (η - delta / 2 * η ^ 2) * gSqσ t ω) -
          (η - lam / 2 * η ^ 2) * gSqρ t ω) P :=
        i1.sub ((hgradρ_int t ht).const_mul _)
      rw [integral_sub i2 ((hgradυ_int t ht).const_mul _),
        integral_sub i1 ((hgradρ_int t ht).const_mul _),
        integral_sub hdPhi_int ((hgradσ_int t ht).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hcomb := hmono.trans_eq hsplit1
    have hstat_eval : ∫ ω, dpflStationarityTerm T delta lam zeta
          (gL1 t ω) (gSqσ t ω) (gSqρ t ω) (gSqυ t ω) ∂P =
        ∫ ω, gL1 t ω ∂P +
          (1 - delta / (2 * Real.sqrt T)) * ∫ ω, gSqσ t ω ∂P +
          (1 - lam / (2 * Real.sqrt T)) * ∫ ω, gSqρ t ω ∂P +
          (1 - zeta / (2 * Real.sqrt T)) * ∫ ω, gSqυ t ω ∂P := by
      simp_rw [dpflStationarityTerm_def]
      have i1 : Integrable (fun ω ↦ gL1 t ω +
          (1 - delta / (2 * Real.sqrt T)) * gSqσ t ω) P :=
        (hg_int t ht).add ((hgradσ_int t ht).const_mul _)
      have i2 : Integrable (fun ω ↦ (gL1 t ω +
          (1 - delta / (2 * Real.sqrt T)) * gSqσ t ω) +
          (1 - lam / (2 * Real.sqrt T)) * gSqρ t ω) P :=
        i1.add ((hgradρ_int t ht).const_mul _)
      rw [integral_add i2 ((hgradυ_int t ht).const_mul _),
        integral_add i1 ((hgradρ_int t ht).const_mul _),
        integral_add (hg_int t ht) ((hgradσ_int t ht).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hstat_eval]
    rw [← step_rate_identity hT delta, ← step_rate_identity hT lam,
      ← step_rate_identity hT zeta] at hcomb
    linarith
  have hmain := telescoping_stationarity_bound P hT (J φ₀ σ₀ ρ₀ υ₀) JStar Jval delta lam zeta
    (∑ i : Fin d, L i) omegaSum gL1 gSqσ gSqρ gSqυ
    (by ext ω; simp [Jval, traj]) (ae_of_all P fun ω ↦ hJ_lower _ _ _ _)
    hJ_int hg_int hgradσ_int hgradρ_int hgradυ_int hstep
  simpa only [dpflIterStationarity_def, dpflStationarityTerm_def] using hmain

private lemma norm_sq_scaledProjectedGradient_le_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ℕ} (hT : 1 ≤ T) (K : Set H) (g : H → H) (x : H) :
    ‖scaledProjectedGradient K (1 / Real.sqrt T) g x‖ ^ 2 ≤
      ‖projectedGradient K (1 / Real.sqrt T) g x‖ ^ 2 := by
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt T := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hT)
  have hη_pos : 0 < 1 / Real.sqrt T := by positivity
  have hη_le : 1 / Real.sqrt T ≤ 1 := div_le_one_of_le₀ hsqrt_ge (Real.sqrt_nonneg T)
  have hη4_le : ((1 / Real.sqrt T) ^ 2) ^ 2 ≤ 1 := by
    have h2 : (1 / Real.sqrt T) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 / Real.sqrt T)]
  rw [scaledProjectedGradient_eq_sq_smul hη_pos.ne' g x, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  calc ((1 / Real.sqrt T) ^ 2) ^ 2 * ‖projectedGradient K (1 / Real.sqrt T) g x‖ ^ 2
      ≤ 1 * ‖projectedGradient K (1 / Real.sqrt T) g x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hη4_le (sq_nonneg _)
    _ = ‖projectedGradient K (1 / Real.sqrt T) g x‖ ^ 2 := one_mul _

/-- **Corollary of Theorem 2 (`scaledProjectedGradient` comparison)**:
When `1 ≤ T` and `delta, lam, zeta ≤ 2 * √T`, the literal Definition 5 `scaledProjectedGradient`
norm squares `(1 / √T) ^ 4 * ‖projectedGradient‖ ^ 2 ≤ ‖projectedGradient‖ ^ 2` are bounded by
the exact same `O(1 / √T)` convergence guarantee. -/
theorem thm_guarant_scaled_le {T : ℕ} (hT : 1 ≤ T) {delta lam zeta : ℝ}
    (hδ : delta ≤ 2 * Real.sqrt T) (hlam : lam ≤ 2 * Real.sqrt T) (hζ : zeta ≤ 2 * Real.sqrt T)
    {d B : ℕ} {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ]
    (Kσ : Set Hσ) (Kρ : Set Hρ) (Kυ : Set Hυ) (w : Fin B → ℝ)
    (gφ : (Fin d → ℝ) → Hσ → Hρ → Hυ → (Fin d → ℝ))
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (traj : ℕ → (Fin d → ℝ) × Hσ × Hρ × Hυ) (t : ℕ) :
    let η := 1 / Real.sqrt T
    let st := traj t
    let st' := traj (t + 1)
    dpflStationarityTerm T delta lam zeta
      (∑ m : Fin B, w m * vecL1Norm (gφ st.1 st'.2.1 st'.2.2.1 st'.2.2.2))
      (‖scaledProjectedGradient Kσ η (fun s ↦ gσ st.1 s st'.2.2.1 st'.2.2.2) st.2.1‖ ^ 2)
      (‖scaledProjectedGradient Kρ η (fun r ↦ gρ st.1 st.2.1 r st'.2.2.2) st.2.2.1‖ ^ 2)
      (‖scaledProjectedGradient Kυ η (gυ st.1 st.2.1 st.2.2.1) st.2.2.2‖ ^ 2) ≤
    dpflIterStationarity Kσ Kρ Kυ w gφ gσ gρ gυ T delta lam zeta traj t := by
  dsimp only
  have hc_nonneg : ∀ c, c ≤ 2 * Real.sqrt T → 0 ≤ 1 - c / (2 * Real.sqrt T) := fun c hc ↦ by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hc
  rw [dpflIterStationarity_def, dpflStationarityTerm_def, dpflStationarityTerm_def]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_left (norm_sq_scaledProjectedGradient_le_norm_sq hT Kσ _ _)
      (hc_nonneg delta hδ)
  · exact mul_le_mul_of_nonneg_left (norm_sq_scaledProjectedGradient_le_norm_sq hT Kρ _ _)
      (hc_nonneg lam hlam)
  · exact mul_le_mul_of_nonneg_left (norm_sq_scaledProjectedGradient_le_norm_sq hT Kυ _ _)
      (hc_nonneg zeta hζ)

/-- **Appendix C & Theorem 3 (Eq. (33))**:
Delay-aware multi-BS DP-FL convergence bound conditioning the total stationarity sum
`S ω = ∑ t ∈ range T, dpflIterStationarity ... ω` on the bounded-difference fetching
supermartingale outage event `{ω | lamAzuma ≤ Y T ω}` and its complement, under simplex weights
`w` (`0 ≤ w m`, `∑ m, w m = 1`) and smoothness-threshold bounds `delta, lam, zeta ≤ 2 * √T`:
- On `{lamAzuma ≤ Y T ω}`, `S ≤ Dmax` (`0 ≤ Dmax`), bounded in probability by
  `exp(-lamAzuma^2 / (2 * T * C^2))` via Lemma 1 (`supermartingale_azuma_tail`).
- On `{lamAzuma ≤ Y T ω}ᶜ`, applying Theorem 2 (`thm_guarant`) to the conditional probability
  measure `P[| {ω | lamAzuma ≤ Y T ω}ᶜ]` yields the `O(1 / √T)` bound.
(Notice `exp(-x)` cannot be replaced by `1 - x`; see `README.md#formalization-notes`.) -/
theorem thm_guarant_delay {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}
    (hY : Supermartingale Y ℱ P) (hY0 : Y 0 =ᵐ[P] 0) {C : ℝ} (hC : 0 ≤ C) (T : ℕ) (hT : 1 ≤ T)
    (hbound : ∀ k < T, ∀ᵐ ω ∂P, |Y (k + 1) ω - Y k ω| ≤ C)
    {lamAzuma : ℝ} (hlam : 0 ≤ lamAzuma)
    (hYT_meas : MeasurableSet {ω | lamAzuma ≤ Y T ω})
    {Dmax : ℝ} (hDmax : 0 ≤ Dmax)
    {d B : ℕ} {Hσ Hρ Hυ : Type*}
    [NormedAddCommGroup Hσ] [InnerProductSpace ℝ Hσ] [CompleteSpace Hσ]
    [NormedAddCommGroup Hρ] [InnerProductSpace ℝ Hρ] [CompleteSpace Hρ]
    [NormedAddCommGroup Hυ] [InnerProductSpace ℝ Hυ] [CompleteSpace Hυ]
    {Kσ : Set Hσ} (hKσ_ne : Kσ.Nonempty) (hKσ_cl : IsClosed Kσ) (hKσ_cv : Convex ℝ Kσ)
    {Kρ : Set Hρ} (hKρ_ne : Kρ.Nonempty) (hKρ_cl : IsClosed Kρ) (hKρ_cv : Convex ℝ Kρ)
    {Kυ : Set Hυ} (hKυ_ne : Kυ.Nonempty) (hKυ_cl : IsClosed Kυ) (hKυ_cv : Convex ℝ Kυ)
    (w : Fin B → ℝ) (hw : ∀ m, 0 ≤ w m) (hw_sum : ∑ m : Fin B, w m = 1)
    (J : (Fin d → ℝ) → Hσ → Hρ → Hυ → ℝ) (JStar : ℝ)
    (gφ : (Fin d → ℝ) → Hσ → Hρ → Hυ → (Fin d → ℝ))
    (gσ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hσ)
    (gρ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hρ)
    (gυ : (Fin d → ℝ) → Hσ → Hρ → Hυ → Hυ)
    (L : Fin d → ℝ) (hL : ∀ i, 0 ≤ L i) (delta lam zeta : ℝ)
    (hδ : delta ≤ 2 * Real.sqrt T) (hlam_sm : lam ≤ 2 * Real.sqrt T) (hζ : zeta ≤ 2 * Real.sqrt T)
    (omegaBound : Fin B → Fin d → ℝ) (homega : ∀ m i, 0 ≤ omegaBound m i)
    (gtilde : ℕ → Ω → Fin B → Fin d → ℝ)
    (φ₀ : Fin d → ℝ) {σ₀ : Hσ} {ρ₀ : Hρ} {υ₀ : Hυ}
    (hσ0 : σ₀ ∈ Kσ) (hρ0 : ρ₀ ∈ Kρ) (hυ0 : υ₀ ∈ Kυ)
    (hJ_lower : ∀ φ σ ρ υ, JStar ≤ J φ σ ρ υ)
    (hsmooth_φ : ∀ φ₁ φ₂ σ ρ υ,
      |J φ₂ σ ρ υ - (J φ₁ σ ρ υ + ∑ i : Fin d, gφ φ₁ σ ρ υ i * (φ₂ i - φ₁ i))| ≤
        ∑ i : Fin d, (L i / 2) * (φ₂ i - φ₁ i) ^ 2)
    (hsmooth_σ : ∀ φ ρ υ,
      TauCeti.HasLipschitzGrad delta (fun s ↦ J φ s ρ υ) (fun s ↦ gσ φ s ρ υ))
    (hsmooth_ρ : ∀ φ σ υ,
      TauCeti.HasLipschitzGrad lam (fun r ↦ J φ σ r υ) (fun r ↦ gρ φ σ r υ))
    (hsmooth_υ : ∀ φ σ ρ,
      TauCeti.HasLipschitzGrad zeta (fun u ↦ J φ σ ρ u) (fun u ↦ gυ φ σ ρ u))
    (hJ_int : ∀ t ≤ T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦ J (traj ω t).1 (traj ω t).2.1 (traj ω t).2.2.1 (traj ω t).2.2.2) P)
    (hg_int : ∀ t < T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦ ∑ m : Fin B, w m *
        vecL1Norm (gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2)) P)
    (hgradσ_int : ∀ t < T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        ‖projectedGradient Kσ η (fun s ↦ gσ (traj ω t).1 s
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2) (traj ω t).2.1‖ ^ 2) P)
    (hgradρ_int : ∀ t < T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        ‖projectedGradient Kρ η (fun r ↦ gρ (traj ω t).1 (traj ω t).2.1 r
          (traj ω (t + 1)).2.2.2) (traj ω t).2.2.1‖ ^ 2) P)
    (hgradυ_int : ∀ t < T,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        ‖projectedGradient Kυ η (gυ (traj ω t).1 (traj ω t).2.1
          (traj ω t).2.2.1) (traj ω t).2.2.2‖ ^ 2) P)
    (hmis_int : ∀ t < T, ∀ m : Fin B, ∀ i : Fin d,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        |gφ (traj ω t).1 (traj ω (t + 1)).2.1 (traj ω (t + 1)).2.2.1
            (traj ω (t + 1)).2.2.2 i| *
          (if Real.sign (gtilde t ω m i) ≠
              Real.sign (gφ (traj ω t).1 (traj ω (t + 1)).2.1
                (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i)
           then (1 : ℝ) else 0)) P)
    (hgt_int1 : ∀ t < T, ∀ m : Fin B, ∀ i : Fin d,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        |gtilde t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i|) P)
    (hgt_int2 : ∀ t < T, ∀ m : Fin B, ∀ i : Fin d,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      Integrable (fun ω ↦
        (gtilde t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2) P)
    (hgt_var_compl : ∀ t < T, ∀ m : Fin B, ∀ i : Fin d,
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      ∫ ω in {ω | lamAzuma ≤ Y T ω}ᶜ,
        (gtilde t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂P ≤
        P.real {ω | lamAzuma ≤ Y T ω}ᶜ * (omegaBound m i ^ 2 / (T : ℝ)))
    (hS_bound : ∀ᵐ ω ∂P, lamAzuma ≤ Y T ω →
      let η := 1 / Real.sqrt T
      let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
        (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
      ∑ t ∈ Finset.range T,
        dpflIterStationarity Kσ Kρ Kυ w gφ gσ gρ gυ T delta lam zeta (traj ω) t ≤ Dmax) :
    let η := 1 / Real.sqrt T
    let traj := fun ω ↦ dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η
      (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
    ∫ ω, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      dpflIterStationarity Kσ Kρ Kυ w gφ gσ gρ gυ T delta lam zeta (traj ω) t) ∂P ≤
      (Dmax / (T : ℝ)) * Real.exp (-lamAzuma ^ 2 / (2 * (T : ℝ) * C ^ 2)) +
        (1 / Real.sqrt T) *
          (2 * (∑ m : Fin B, w m * ∑ i : Fin d, omegaBound m i) +
            (∑ i : Fin d, L i) / 2 + (J φ₀ σ₀ ρ₀ υ₀ - JStar)) := by
  dsimp only
  let E : Set Ω := {ω | lamAzuma ≤ Y T ω}
  let η : ℝ := 1 / Real.sqrt T
  let traj : Ω → ℕ → (Fin d → ℝ) × Hσ × Hρ × Hυ := fun ω ↦
    dpflTrajectory Kσ Kρ Kυ w gσ gρ gυ η η η η (fun k ↦ gtilde k ω) φ₀ σ₀ ρ₀ υ₀
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T,
    dpflIterStationarity Kσ Kρ Kυ w gφ gσ gρ gυ T delta lam zeta (traj ω) t
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hS_int : Integrable S P := by
    have h : Integrable (∑ t ∈ Finset.range T, fun ω ↦
        dpflIterStationarity Kσ Kρ Kυ w gφ gσ gρ gυ T delta lam zeta (traj ω) t) P := by
      refine integrable_finsetSum' (Finset.range T) fun t ht ↦ ?_
      have ht_lt : t < T := Finset.mem_range.mp ht
      simp only [dpflIterStationarity_def, dpflStationarityTerm_def]
      exact (((hg_int t ht_lt).add ((hgradσ_int t ht_lt).const_mul _)).add
        ((hgradρ_int t ht_lt).const_mul _)).add ((hgradυ_int t ht_lt).const_mul _)
    convert h using 1
    ext ω
    simp only [S, Finset.sum_apply]
  have hdiv_int : Integrable (fun ω ↦ (1 / (T : ℝ)) * S ω) P := hS_int.const_mul (1 / (T : ℝ))
  have hsplit : ∫ ω, ((1 / (T : ℝ)) * S ω) ∂P =
      (∫ ω in E, ((1 / (T : ℝ)) * S ω) ∂P) +
        (∫ ω in Eᶜ, ((1 / (T : ℝ)) * S ω) ∂P) := by
    simpa [E] using (integral_add_compl hYT_meas hdiv_int).symm
  have hset_le : ∫ ω in E, ((1 / (T : ℝ)) * S ω) ∂P ≤ (Dmax / (T : ℝ)) * P.real E := by
    have hconst_int : IntegrableOn (fun _ : Ω ↦ Dmax / (T : ℝ)) E P := integrableOn_const
    have hae : ∀ᵐ ω ∂(P.restrict E), (1 / (T : ℝ)) * S ω ≤ Dmax / (T : ℝ) := by
      have hsub : ∀ᵐ ω ∂(P.restrict E), ω ∈ E := ae_restrict_mem hYT_meas
      have hS_ae : ∀ᵐ ω ∂(P.restrict E), lamAzuma ≤ Y T ω → S ω ≤ Dmax :=
        ae_restrict_of_ae hS_bound
      filter_upwards [hsub, hS_ae] with ω hωE hωS
      have hSD : S ω ≤ Dmax := hωS hωE
      calc (1 / (T : ℝ)) * S ω ≤ (1 / (T : ℝ)) * Dmax :=
            mul_le_mul_of_nonneg_left hSD (by positivity)
        _ = Dmax / (T : ℝ) := by ring
    have hmon := integral_mono_ae hdiv_int.integrableOn hconst_int hae
    have hconst_eval : ∫ _ in E, (Dmax / (T : ℝ)) ∂P = (Dmax / (T : ℝ)) * P.real E := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact hmon.trans_eq hconst_eval
  have haz := supermartingale_azuma_tail hY hY0 hC T hbound hlam
  have hprob_mul : (Dmax / (T : ℝ)) * P.real E ≤
      (Dmax / (T : ℝ)) * Real.exp (-lamAzuma ^ 2 / (2 * (T : ℝ) * C ^ 2)) :=
    mul_le_mul_of_nonneg_left haz (div_nonneg hDmax hT_pos.le)
  let optBound : ℝ := (1 / Real.sqrt T) *
    (2 * (∑ m : Fin B, w m * ∑ i : Fin d, omegaBound m i) +
      (∑ i : Fin d, L i) / 2 + (J φ₀ σ₀ ρ₀ υ₀ - JStar))
  have hopt_nonneg : 0 ≤ optBound := by
    have h1 : 0 ≤ ∑ m : Fin B, w m * ∑ i : Fin d, omegaBound m i :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hw m) (Finset.sum_nonneg fun i _ ↦ homega m i)
    have h2 : 0 ≤ ∑ i : Fin d, L i := Finset.sum_nonneg fun i _ ↦ hL i
    have h3 : 0 ≤ J φ₀ σ₀ ρ₀ υ₀ - JStar := sub_nonneg.mpr (hJ_lower φ₀ σ₀ ρ₀ υ₀)
    have h4 : 0 ≤ 1 / Real.sqrt T := by positivity
    exact mul_nonneg h4 (by linarith)
  have hcompl_le : ∫ ω in Eᶜ, ((1 / (T : ℝ)) * S ω) ∂P ≤ optBound := by
    by_cases hEc : P Eᶜ = 0
    · rw [setIntegral_measure_zero _ hEc]
      exact hopt_nonneg
    · let Pc : Measure Ω := ProbabilityTheory.cond P Eᶜ
      have : IsProbabilityMeasure Pc := ProbabilityTheory.cond_isProbabilityMeasure hEc
      have hcinv_top : (P Eᶜ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hEc
      have hEc_real_pos : 0 < P.real Eᶜ :=
        ENNReal.toReal_pos hEc (measure_ne_top P Eᶜ)
      have hc_int : ∀ {f : Ω → ℝ}, Integrable f P → Integrable f Pc := fun hf ↦
        hf.integrableOn.smul_measure hcinv_top
      have hPc_var : ∀ t < T, ∀ m : Fin B, ∀ i : Fin d,
          ∫ ω, (gtilde t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
            (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂Pc ≤
            omegaBound m i ^ 2 / (T : ℝ) := by
        intro t ht m i
        change ∫ ω, (gtilde t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂((P Eᶜ)⁻¹ • P.restrict Eᶜ) ≤ _
        rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
        change (P.real Eᶜ)⁻¹ * ∫ ω in Eᶜ, _ ∂P ≤ _
        rw [inv_mul_le_iff₀ hEc_real_pos]
        exact hgt_var_compl t ht m i
      have hthm2 := thm_guarant Pc hT hKσ_ne hKσ_cl hKσ_cv hKρ_ne hKρ_cl hKρ_cv
        hKυ_ne hKυ_cl hKυ_cv w hw hw_sum J JStar gφ gσ gρ gυ L hL delta lam zeta hδ hlam_sm hζ
        omegaBound
        homega gtilde φ₀ hσ0 hρ0 hυ0 hJ_lower hsmooth_φ hsmooth_σ hsmooth_ρ hsmooth_υ
        (fun t ht ↦ hc_int (hJ_int t ht))
        (fun t ht ↦ hc_int (hg_int t ht))
        (fun t ht ↦ hc_int (hgradσ_int t ht))
        (fun t ht ↦ hc_int (hgradρ_int t ht))
        (fun t ht ↦ hc_int (hgradυ_int t ht))
        (fun t ht m i ↦ hc_int (hmis_int t ht m i))
        (fun t ht m i ↦ hc_int (hgt_int1 t ht m i))
        (fun t ht m i ↦ hc_int (hgt_int2 t ht m i))
        hPc_var
      have hcond_eq : ∫ ω, ((1 / (T : ℝ)) * S ω) ∂Pc =
          (P.real Eᶜ)⁻¹ * ∫ ω in Eᶜ, ((1 / (T : ℝ)) * S ω) ∂P := by
        change ∫ ω, ((1 / (T : ℝ)) * S ω) ∂((P Eᶜ)⁻¹ • P.restrict Eᶜ) = _
        rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
        rfl
      have hmul_B : ∫ ω in Eᶜ, ((1 / (T : ℝ)) * S ω) ∂P ≤ P.real Eᶜ * optBound := by
        have hthm2' : (P.real Eᶜ)⁻¹ * ∫ ω in Eᶜ, ((1 / (T : ℝ)) * S ω) ∂P ≤ optBound := by
          rw [← hcond_eq]
          exact hthm2
        rwa [inv_mul_le_iff₀ hEc_real_pos] at hthm2'
      exact hmul_B.trans (mul_le_of_le_one_left hopt_nonneg
        ((measureReal_mono (Set.subset_univ Eᶜ)).trans_eq probReal_univ))
  change ∫ ω, ((1 / (T : ℝ)) * S ω) ∂P ≤
    (Dmax / (T : ℝ)) * Real.exp (-lamAzuma ^ 2 / (2 * (T : ℝ) * C ^ 2)) + optBound
  linarith [hsplit, hset_le, hprob_mul, hcompl_le]

end ConvergenceTheorems

end Papers.arxiv_2501_11745

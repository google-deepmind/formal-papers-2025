module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, "Semantics of Instability in Networked
Control", arXiv:2501.13226 (v1), https://arxiv.org/abs/2501.13226. Original paper copyright (c)
2025 Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import TauCeti.Probability.Kernel.PMF

/-!
# System Model, AoSI Transition Kernels, and Multi-Threshold Policies

This module formalizes Sections II.A–II.B and the multi-threshold policy family of Section III
of Kriouile, Assaad, and Soleymani (`arXiv:2501.13226v1`).

At each discrete time step, a binary dynamical source occupies either the stable mode `0` or the
unstable mode `1`, with persistence probabilities `r₀` and `r₁` satisfying `r₀ + r₁ ≥ 1`. The
sensor chooses an action `δ : Fin 3` (`0` idle, `1` compressed transmission with energy cost `lam₁`
and stabilization probability `p`, `2` uncompressed transmission with energy cost `lam₂` and
stabilization probability `q`), and transmissions are decoded successfully with probability `ρ`.
The Age of System Instability (AoSI) state `s : ℕ` increments to `s + 1` when the source enters or
remains in the unstable mode and resets to `0` upon stabilization.

## Main declarations

* **Binary source Markov chain**: `Papers.arxiv_2501_13226.sourceModeTransProb`,
  `Papers.arxiv_2501_13226.sourceModePMF`, `Papers.arxiv_2501_13226.sourceModeKernel`.
* **Sensor actions and stage cost**: `Papers.arxiv_2501_13226.stabilizationEff`,
  `Papers.arxiv_2501_13226.actionEnergy`, `Papers.arxiv_2501_13226.aosiStageCost`.
* **AoSI transition dynamics**: `Papers.arxiv_2501_13226.baseInstabilityProb`,
  `Papers.arxiv_2501_13226.aosiIncrementProb`, `Papers.arxiv_2501_13226.aosiResetProb`,
  `Papers.arxiv_2501_13226.aosiTransProb`, `Papers.arxiv_2501_13226.aosiStepPMF`,
  `Papers.arxiv_2501_13226.aosiActionKernel`, `Papers.arxiv_2501_13226.aosiPolicyKernel`.
* **Multi-threshold policies**: `Papers.arxiv_2501_13226.multiThresholdPolicy`,
  `Papers.arxiv_2501_13226.enatMultiThresholdPolicy`.

## Source correspondence

`arXiv:2501.13226v1` (`main_appendix_conf.tex`):

* Section II.A (Fig. 1): `sourceModeTransProb`, `sourceModePMF`, `sourceModeKernel`,
  `stabilizationEff`, `actionEnergy`.
* Section II.B (all 6 transition probability bullets): `baseInstabilityProb`, `aosiIncrementProb`,
  `aosiResetProb`, `aosiTransProb`, `aosiStepPMF`, `aosiActionKernel`, `aosiPolicyKernel`.
* Section II.C: `aosiStageCost`.
* Section III (Theorem 1): `multiThresholdPolicy`, `enatMultiThresholdPolicy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13226

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Binary Source Markov Chain -/

/-- One-step transition probability of the binary source Markov chain between stable mode `0`
and unstable mode `1`, with self-transition probabilities `r₀` at `0` and `r₁` at `1`. -/
@[nolint defsWithUnderscore]
def sourceModeTransProb (r₀ r₁ : ℝ) (x y : Fin 2) : ℝ :=
  if x = 0 then (if y = 0 then r₀ else 1 - r₀) else (if y = 0 then 1 - r₁ else r₁)

theorem sourceModeTransProb_def (r₀ r₁ : ℝ) (x y : Fin 2) :
    sourceModeTransProb r₀ r₁ x y =
      if x = 0 then (if y = 0 then r₀ else 1 - r₀) else (if y = 0 then 1 - r₁ else r₁) := by
  unfold sourceModeTransProb; rfl

@[simp, grind =] theorem sourceModeTransProb_zero_zero (r₀ r₁ : ℝ) :
    sourceModeTransProb r₀ r₁ 0 0 = r₀ := by simp [sourceModeTransProb]

@[simp, grind =] theorem sourceModeTransProb_zero_one (r₀ r₁ : ℝ) :
    sourceModeTransProb r₀ r₁ 0 1 = 1 - r₀ := by simp [sourceModeTransProb]

@[simp, grind =] theorem sourceModeTransProb_one_zero (r₀ r₁ : ℝ) :
    sourceModeTransProb r₀ r₁ 1 0 = 1 - r₁ := by simp [sourceModeTransProb]

@[simp, grind =] theorem sourceModeTransProb_one_one (r₀ r₁ : ℝ) :
    sourceModeTransProb r₀ r₁ 1 1 = r₁ := by simp [sourceModeTransProb]

/-- Nonnegativity of `sourceModeTransProb` when `r₀, r₁ ∈ [0, 1]`. -/
theorem sourceModeTransProb_nonneg {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (x y : Fin 2) : 0 ≤ sourceModeTransProb r₀ r₁ x y := by
  fin_cases x <;> fin_cases y <;> simp <;> linarith

/-- Upper bound `≤ 1` for `sourceModeTransProb` when `r₀, r₁ ∈ [0, 1]`. -/
theorem sourceModeTransProb_le_one {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (x y : Fin 2) : sourceModeTransProb r₀ r₁ x y ≤ 1 := by
  fin_cases x <;> fin_cases y <;> simp <;> linarith

/-- Each row of the binary source transition probabilities sums to `1`. -/
theorem sum_sourceModeTransProb (r₀ r₁ : ℝ) (x : Fin 2) :
    ∑ y : Fin 2, sourceModeTransProb r₀ r₁ x y = 1 := by
  fin_cases x <;> simp [Fin.sum_univ_two]

section SourceChain
variable (r₀ r₁ : ℝ) (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1)

/-- One-step transition `PMF (Fin 2)` of the binary source Markov chain from mode `x`. -/
@[nolint defsWithUnderscore]
def sourceModePMF (x : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (sourceModeTransProb r₀ r₁ x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun y _ ↦ sourceModeTransProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ x y),
      sum_sourceModeTransProb, ENNReal.ofReal_one])

/-- Markov kernel of the binary source Markov chain for `r₀, r₁ ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
def sourceModeKernel : Kernel (Fin 2) (Fin 2) :=
  Kernel.ofPMF (sourceModePMF r₀ r₁ hr₀ hr₀₁ hr₁ hr₁₁)

/-- `sourceModeKernel` is a Markov kernel. -/
instance instIsMarkovKernelSourceModeKernel :
    IsMarkovKernel (sourceModeKernel r₀ r₁ hr₀ hr₀₁ hr₁ hr₁₁) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))
end SourceChain

section SourceChainLemmas
variable {r₀ r₁ : ℝ} {hr₀ : 0 ≤ r₀} {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁₁ : r₁ ≤ 1}

@[simp, grind =] theorem sourceModePMF_apply (x y : Fin 2) :
    sourceModePMF r₀ r₁ hr₀ hr₀₁ hr₁ hr₁₁ x y =
      ENNReal.ofReal (sourceModeTransProb r₀ r₁ x y) := by
  unfold sourceModePMF; rfl

theorem sourceModeKernel_apply (x : Fin 2) :
    sourceModeKernel r₀ r₁ hr₀ hr₀₁ hr₁ hr₁₁ x =
      (sourceModePMF r₀ r₁ hr₀ hr₀₁ hr₁ hr₁₁ x).toMeasure := Kernel.ofPMF_apply _ x

@[simp] theorem sourceModeKernel_apply_singleton (x y : Fin 2) :
    sourceModeKernel r₀ r₁ hr₀ hr₀₁ hr₁ hr₁₁ x {y} =
      ENNReal.ofReal (sourceModeTransProb r₀ r₁ x y) := by
  rw [sourceModeKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    sourceModePMF_apply]

@[simp] theorem sourceModeKernel_real_apply_singleton (x y : Fin 2) :
    (sourceModeKernel r₀ r₁ hr₀ hr₀₁ hr₁ hr₁₁ x).real {y} = sourceModeTransProb r₀ r₁ x y := by
  rw [Measure.real, sourceModeKernel_apply_singleton,
    ENNReal.toReal_ofReal (sourceModeTransProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ x y)]
end SourceChainLemmas

/-! ### Sensor Actions and Stage Cost -/

/-- Effective stabilization probability induced by decoding probability `ρ`, compressed-message
stabilization probability `p`, uncompressed-message stabilization probability `q`, and action
`δ : Fin 3` (`0` idle, `1` compressed, `2` uncompressed). -/
@[nolint defsWithUnderscore]
def stabilizationEff (ρ p q : ℝ) (δ : Fin 3) : ℝ :=
  if δ = 0 then 0 else if δ = 1 then ρ * p else ρ * q

theorem stabilizationEff_def (ρ p q : ℝ) (δ : Fin 3) :
    stabilizationEff ρ p q δ = if δ = 0 then 0 else if δ = 1 then ρ * p else ρ * q := by
  unfold stabilizationEff; rfl

@[simp, grind =] theorem stabilizationEff_zero (ρ p q : ℝ) : stabilizationEff ρ p q 0 = 0 := by
  simp [stabilizationEff]

@[simp, grind =] theorem stabilizationEff_one (ρ p q : ℝ) : stabilizationEff ρ p q 1 = ρ * p := by
  simp [stabilizationEff]

@[simp, grind =] theorem stabilizationEff_two (ρ p q : ℝ) : stabilizationEff ρ p q 2 = ρ * q := by
  simp [stabilizationEff]

/-- Nonnegativity of `stabilizationEff` when `0 ≤ ρ`, `0 ≤ p`, and `0 ≤ q`. -/
theorem stabilizationEff_nonneg {ρ p q : ℝ} (hρ : 0 ≤ ρ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (δ : Fin 3) : 0 ≤ stabilizationEff ρ p q δ := by
  fin_cases δ
  · simp
  · simpa [stabilizationEff_one] using mul_nonneg hρ hp
  · simpa [stabilizationEff_two] using mul_nonneg hρ hq

/-- Upper bound `≤ 1` on `stabilizationEff` when `0 ≤ ρ ≤ 1`, `p ≤ 1`, and `q ≤ 1`. -/
theorem stabilizationEff_le_one {ρ p q : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₁ : p ≤ 1) (hq₁ : q ≤ 1) (δ : Fin 3) : stabilizationEff ρ p q δ ≤ 1 := by
  fin_cases δ
  · simp
  · simpa [stabilizationEff_one] using (mul_le_mul_of_nonneg_left hp₁ hρ₀).trans (by linarith)
  · simpa [stabilizationEff_two] using (mul_le_mul_of_nonneg_left hq₁ hρ₀).trans (by linarith)

/-- Monotonicity of `stabilizationEff ρ p q` in `δ : Fin 3` when `0 ≤ ρ`, `0 ≤ p ≤ q`. -/
theorem monotone_stabilizationEff {ρ p q : ℝ} (hρ : 0 ≤ ρ) (hp : 0 ≤ p) (hpq : p ≤ q) :
    Monotone (stabilizationEff ρ p q) := by
  intro δ₁ δ₂ hδ
  fin_cases δ₁ <;> fin_cases δ₂ <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      stabilizationEff_zero, stabilizationEff_one, stabilizationEff_two] at hδ ⊢
  · exact le_rfl
  · exact mul_nonneg hρ hp
  · exact mul_nonneg hρ (hp.trans hpq)
  · exact absurd hδ (by decide)
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left hpq hρ
  · exact absurd hδ (by decide)
  · exact absurd hδ (by decide)
  · exact le_rfl

/-- Transmission energy cost of sensor action `δ : Fin 3`: `0` when idle, `lam₁` for compressed
transmissions, and `lam₂` for uncompressed transmissions. -/
@[nolint defsWithUnderscore]
def actionEnergy (lam₁ lam₂ : ℝ) (δ : Fin 3) : ℝ :=
  if δ = 0 then 0 else if δ = 1 then lam₁ else lam₂

theorem actionEnergy_def (lam₁ lam₂ : ℝ) (δ : Fin 3) :
    actionEnergy lam₁ lam₂ δ = if δ = 0 then 0 else if δ = 1 then lam₁ else lam₂ := by
  unfold actionEnergy; rfl

@[simp, grind =] theorem actionEnergy_zero (lam₁ lam₂ : ℝ) : actionEnergy lam₁ lam₂ 0 = 0 := by
  simp [actionEnergy]

@[simp, grind =] theorem actionEnergy_one (lam₁ lam₂ : ℝ) : actionEnergy lam₁ lam₂ 1 = lam₁ := by
  simp [actionEnergy]

@[simp, grind =] theorem actionEnergy_two (lam₁ lam₂ : ℝ) : actionEnergy lam₁ lam₂ 2 = lam₂ := by
  simp [actionEnergy]

/-- Indicator-sum representation of `actionEnergy`. -/
theorem actionEnergy_eq_ite_add (lam₁ lam₂ : ℝ) (δ : Fin 3) :
    actionEnergy lam₁ lam₂ δ = (if δ = 1 then lam₁ else 0) + (if δ = 2 then lam₂ else 0) := by
  fin_cases δ <;> simp

/-- Nonnegativity of `actionEnergy` when `0 ≤ lam₁` and `0 ≤ lam₂`. -/
theorem actionEnergy_nonneg {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (δ : Fin 3) :
    0 ≤ actionEnergy lam₁ lam₂ δ := by fin_cases δ <;> simp [hlam₁, hlam₂]

/-- Uniform upper bound on `actionEnergy` without sign assumptions on `lam₁, lam₂`. -/
theorem actionEnergy_le_max_zero (lam₁ lam₂ : ℝ) (δ : Fin 3) :
    actionEnergy lam₁ lam₂ δ ≤ max 0 (max lam₁ lam₂) := by
  fin_cases δ <;> simp [le_max_iff]

/-- Uniform upper bound on `actionEnergy` when `0 ≤ lam₁` and `0 ≤ lam₂`. -/
theorem actionEnergy_le_max {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (δ : Fin 3) :
    actionEnergy lam₁ lam₂ δ ≤ max lam₁ lam₂ := by fin_cases δ <;> simp [hlam₁, hlam₂]

/-- Instantaneous stage cost `s + actionEnergy lam₁ lam₂ δ` at AoSI state `s` and action `δ`. -/
@[nolint defsWithUnderscore]
def aosiStageCost (lam₁ lam₂ : ℝ) (s : ℕ) (δ : Fin 3) : ℝ :=
  (s : ℝ) + actionEnergy lam₁ lam₂ δ

theorem aosiStageCost_def (lam₁ lam₂ : ℝ) (s : ℕ) (δ : Fin 3) :
    aosiStageCost lam₁ lam₂ s δ = (s : ℝ) + actionEnergy lam₁ lam₂ δ := by
  unfold aosiStageCost; rfl

@[simp, grind =] theorem aosiStageCost_apply (lam₁ lam₂ : ℝ) (s : ℕ) (δ : Fin 3) :
    aosiStageCost lam₁ lam₂ s δ = (s : ℝ) + actionEnergy lam₁ lam₂ δ := by
  unfold aosiStageCost; rfl

/-- Stage cost under the idle action `0`. -/
theorem aosiStageCost_zero (lam₁ lam₂ : ℝ) (s : ℕ) :
    aosiStageCost lam₁ lam₂ s 0 = (s : ℝ) := by simp

/-- Stage cost under the compressed transmission action `1`. -/
theorem aosiStageCost_one (lam₁ lam₂ : ℝ) (s : ℕ) :
    aosiStageCost lam₁ lam₂ s 1 = (s : ℝ) + lam₁ := by simp

/-- Stage cost under the uncompressed transmission action `2`. -/
theorem aosiStageCost_two (lam₁ lam₂ : ℝ) (s : ℕ) :
    aosiStageCost lam₁ lam₂ s 2 = (s : ℝ) + lam₂ := by simp

/-- Nonnegativity of `aosiStageCost` when `0 ≤ lam₁` and `0 ≤ lam₂`. -/
theorem aosiStageCost_nonneg {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (s : ℕ) (δ : Fin 3) : 0 ≤ aosiStageCost lam₁ lam₂ s δ :=
  add_nonneg (Nat.cast_nonneg s) (actionEnergy_nonneg hlam₁ hlam₂ δ)

/-- Pointwise monotonicity of `aosiStageCost` in `(lam₁, lam₂)`. -/
theorem aosiStageCost_le_aosiStageCost {lam₁ lam₁' lam₂ lam₂' : ℝ}
    (h₁ : lam₁ ≤ lam₁') (h₂ : lam₂ ≤ lam₂') (s : ℕ) (δ : Fin 3) :
    aosiStageCost lam₁ lam₂ s δ ≤ aosiStageCost lam₁' lam₂' s δ := by
  fin_cases δ <;> simp [h₁, h₂]

/-- Monotonicity of `aosiStageCost` in the compressed transmission cost `lam₁`. -/
theorem monotone_aosiStageCost_fst (lam₂ : ℝ) (s : ℕ) (δ : Fin 3) :
    Monotone (fun lam₁ ↦ aosiStageCost lam₁ lam₂ s δ) :=
  fun _ _ h ↦ aosiStageCost_le_aosiStageCost h le_rfl s δ

/-- Monotonicity of `aosiStageCost` in the uncompressed transmission cost `lam₂`. -/
theorem monotone_aosiStageCost_snd (lam₁ : ℝ) (s : ℕ) (δ : Fin 3) :
    Monotone (fun lam₂ ↦ aosiStageCost lam₁ lam₂ s δ) :=
  fun _ _ h ↦ aosiStageCost_le_aosiStageCost le_rfl h s δ

/-! ### AoSI Transition Probabilities, PMFs, and Markov Kernels -/

/-- Uncontrolled probability that the source is in the unstable mode at the next step given
current AoSI `s`: `1 - r₀` when `s = 0` (stable) and `r₁` when `s > 0` (unstable). -/
@[nolint defsWithUnderscore]
def baseInstabilityProb (r₀ r₁ : ℝ) (s : ℕ) : ℝ := if s = 0 then 1 - r₀ else r₁

theorem baseInstabilityProb_def (r₀ r₁ : ℝ) (s : ℕ) :
    baseInstabilityProb r₀ r₁ s = if s = 0 then 1 - r₀ else r₁ := by
  unfold baseInstabilityProb; rfl

@[simp, grind =] theorem baseInstabilityProb_zero (r₀ r₁ : ℝ) :
    baseInstabilityProb r₀ r₁ 0 = 1 - r₀ := by simp [baseInstabilityProb]

@[simp, grind =] theorem baseInstabilityProb_succ (r₀ r₁ : ℝ) (s : ℕ) :
    baseInstabilityProb r₀ r₁ (s + 1) = r₁ := by simp [baseInstabilityProb]

@[simp, grind =] theorem baseInstabilityProb_of_pos (r₀ r₁ : ℝ) {s : ℕ} (hs : 0 < s) :
    baseInstabilityProb r₀ r₁ s = r₁ := by simp [baseInstabilityProb, hs.ne']

/-- Nonnegativity of `baseInstabilityProb` when `r₀ ≤ 1` and `0 ≤ r₁`. -/
theorem baseInstabilityProb_nonneg {r₀ r₁ : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (s : ℕ) :
    0 ≤ baseInstabilityProb r₀ r₁ s := by
  cases s with
  | zero => simpa using sub_nonneg.mpr hr₀₁
  | succ k => simpa using hr₁

/-- Upper bound `≤ 1` on `baseInstabilityProb` when `0 ≤ r₀` and `r₁ ≤ 1`. -/
theorem baseInstabilityProb_le_one {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁₁ : r₁ ≤ 1) (s : ℕ) :
    baseInstabilityProb r₀ r₁ s ≤ 1 := by
  cases s with
  | zero => simpa using sub_le_self 1 hr₀
  | succ k => simpa using hr₁₁

/-- Uniform persistence cap `baseInstabilityProb r₀ r₁ s ≤ r₁` under `1 ≤ r₀ + r₁`. -/
theorem baseInstabilityProb_le {r₀ r₁ : ℝ} (hsum : 1 ≤ r₀ + r₁) (s : ℕ) :
    baseInstabilityProb r₀ r₁ s ≤ r₁ := by
  cases s with
  | zero => simp only [baseInstabilityProb_zero]; linarith
  | succ k => simp

/-- Monotonicity of `baseInstabilityProb r₀ r₁` in the state `s` under `1 ≤ r₀ + r₁`. -/
theorem monotone_baseInstabilityProb {r₀ r₁ : ℝ} (hsum : 1 ≤ r₀ + r₁) :
    Monotone (baseInstabilityProb r₀ r₁) := by
  intro s₁ s₂ hs
  cases s₁ with
  | zero =>
    cases s₂ with
    | zero => exact le_rfl
    | succ k => simp only [baseInstabilityProb_zero, baseInstabilityProb_succ]; linarith
  | succ k₁ => simp [Nat.lt_of_lt_of_le (Nat.zero_lt_succ k₁) hs]

/-- Probability that AoSI increments from `s` to `s + 1` under sensor action `δ : Fin 3`. -/
@[nolint defsWithUnderscore]
def aosiIncrementProb (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) : ℝ :=
  if δ = 0 then baseInstabilityProb r₀ r₁ s
  else if δ = 1 then
    (1 - ρ) * baseInstabilityProb r₀ r₁ s + ρ * (1 - p) * baseInstabilityProb r₀ r₁ s
  else
    (1 - ρ) * baseInstabilityProb r₀ r₁ s + ρ * (1 - q) * baseInstabilityProb r₀ r₁ s

theorem aosiIncrementProb_def (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) :
    aosiIncrementProb r₀ r₁ ρ p q s δ =
      if δ = 0 then baseInstabilityProb r₀ r₁ s
      else if δ = 1 then
        (1 - ρ) * baseInstabilityProb r₀ r₁ s + ρ * (1 - p) * baseInstabilityProb r₀ r₁ s
      else
        (1 - ρ) * baseInstabilityProb r₀ r₁ s + ρ * (1 - q) * baseInstabilityProb r₀ r₁ s := by
  unfold aosiIncrementProb; rfl

@[simp, grind =] theorem aosiIncrementProb_zero_zero (r₀ r₁ ρ p q : ℝ) :
    aosiIncrementProb r₀ r₁ ρ p q 0 0 = 1 - r₀ := by simp [aosiIncrementProb]

@[simp, grind =] theorem aosiIncrementProb_zero_one (r₀ r₁ ρ p q : ℝ) :
    aosiIncrementProb r₀ r₁ ρ p q 0 1 = (1 - ρ) * (1 - r₀) + ρ * (1 - p) * (1 - r₀) := by
  simp [aosiIncrementProb]

@[simp, grind =] theorem aosiIncrementProb_zero_two (r₀ r₁ ρ p q : ℝ) :
    aosiIncrementProb r₀ r₁ ρ p q 0 2 = (1 - ρ) * (1 - r₀) + ρ * (1 - q) * (1 - r₀) := by
  simp [aosiIncrementProb]

@[simp, grind =] theorem aosiIncrementProb_succ_zero (r₀ r₁ ρ p q : ℝ) (s : ℕ) :
    aosiIncrementProb r₀ r₁ ρ p q (s + 1) 0 = r₁ := by simp [aosiIncrementProb]

@[simp, grind =] theorem aosiIncrementProb_succ_one (r₀ r₁ ρ p q : ℝ) (s : ℕ) :
    aosiIncrementProb r₀ r₁ ρ p q (s + 1) 1 = (1 - ρ) * r₁ + ρ * (1 - p) * r₁ := by
  simp [aosiIncrementProb]

@[simp, grind =] theorem aosiIncrementProb_succ_two (r₀ r₁ ρ p q : ℝ) (s : ℕ) :
    aosiIncrementProb r₀ r₁ ρ p q (s + 1) 2 = (1 - ρ) * r₁ + ρ * (1 - q) * r₁ := by
  simp [aosiIncrementProb]

@[simp, grind =] theorem aosiIncrementProb_of_pos_zero (r₀ r₁ ρ p q : ℝ) {s : ℕ} (hs : 0 < s) :
    aosiIncrementProb r₀ r₁ ρ p q s 0 = r₁ := by simp [aosiIncrementProb, hs]

@[simp, grind =] theorem aosiIncrementProb_of_pos_one (r₀ r₁ ρ p q : ℝ) {s : ℕ} (hs : 0 < s) :
    aosiIncrementProb r₀ r₁ ρ p q s 1 = (1 - ρ) * r₁ + ρ * (1 - p) * r₁ := by
  simp [aosiIncrementProb, hs]

@[simp, grind =] theorem aosiIncrementProb_of_pos_two (r₀ r₁ ρ p q : ℝ) {s : ℕ} (hs : 0 < s) :
    aosiIncrementProb r₀ r₁ ρ p q s 2 = (1 - ρ) * r₁ + ρ * (1 - q) * r₁ := by
  simp [aosiIncrementProb, hs]

/-- Factored form of `aosiIncrementProb` using `stabilizationEff` and `baseInstabilityProb`. -/
theorem aosiIncrementProb_eq_mul (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) :
    aosiIncrementProb r₀ r₁ ρ p q s δ =
      (1 - stabilizationEff ρ p q δ) * baseInstabilityProb r₀ r₁ s := by
  fin_cases δ <;> simp [aosiIncrementProb] <;> ring

/-- Nonnegativity of `aosiIncrementProb` when `r₀ ≤ 1`, `0 ≤ r₁`, `0 ≤ ρ ≤ 1`, and `p, q ≤ 1`. -/
theorem aosiIncrementProb_nonneg {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) (hq₁ : q ≤ 1) (s : ℕ) (δ : Fin 3) :
    0 ≤ aosiIncrementProb r₀ r₁ ρ p q s δ := by
  rw [aosiIncrementProb_eq_mul]
  exact mul_nonneg (sub_nonneg.mpr (stabilizationEff_le_one hρ₀ hρ₁ hp₁ hq₁ δ))
    (baseInstabilityProb_nonneg hr₀₁ hr₁ s)

/-- Upper bound `≤ 1` on `aosiIncrementProb` when `0 ≤ r₀ ≤ 1`, `0 ≤ r₁ ≤ 1`, and `0 ≤ ρ, p, q`. -/
theorem aosiIncrementProb_le_one {r₀ r₁ ρ p q : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q)
    (s : ℕ) (δ : Fin 3) : aosiIncrementProb r₀ r₁ ρ p q s δ ≤ 1 := by
  rw [aosiIncrementProb_eq_mul]
  exact (mul_le_of_le_one_left (baseInstabilityProb_nonneg hr₀₁ hr₁ s)
    (sub_le_self 1 (stabilizationEff_nonneg hρ₀ hp₀ hq₀ δ))).trans
    (baseInstabilityProb_le_one hr₀ hr₁₁ s)

/-- Uniform upper cap `aosiIncrementProb r₀ r₁ ρ p q s δ ≤ r₁` under `r₀ ≤ 1`, `0 ≤ r₁`,
`1 ≤ r₀ + r₁`, and `0 ≤ ρ, p, q`. -/
theorem aosiIncrementProb_le {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁)
    (hsum : 1 ≤ r₀ + r₁) (hρ₀ : 0 ≤ ρ) (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (s : ℕ) (δ : Fin 3) :
    aosiIncrementProb r₀ r₁ ρ p q s δ ≤ r₁ := by
  rw [aosiIncrementProb_eq_mul]
  exact (mul_le_of_le_one_left (baseInstabilityProb_nonneg hr₀₁ hr₁ s)
    (sub_le_self 1 (stabilizationEff_nonneg hρ₀ hp₀ hq₀ δ))).trans
    (baseInstabilityProb_le hsum s)

/-- Probability that AoSI resets to `0` from state `s` under action `δ : Fin 3`. -/
@[nolint defsWithUnderscore]
def aosiResetProb (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) : ℝ :=
  1 - aosiIncrementProb r₀ r₁ ρ p q s δ

theorem aosiResetProb_def (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) :
    aosiResetProb r₀ r₁ ρ p q s δ = 1 - aosiIncrementProb r₀ r₁ ρ p q s δ := by
  unfold aosiResetProb; rfl

@[simp, grind =] theorem aosiResetProb_apply (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) :
    aosiResetProb r₀ r₁ ρ p q s δ = 1 - aosiIncrementProb r₀ r₁ ρ p q s δ := by
  unfold aosiResetProb; rfl

/-- Increment and reset probabilities from `(s, δ)` sum to `1`. -/
theorem aosiIncrementProb_add_aosiResetProb (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) :
    aosiIncrementProb r₀ r₁ ρ p q s δ + aosiResetProb r₀ r₁ ρ p q s δ = 1 := by simp

/-- Nonnegativity of `aosiResetProb` when `0 ≤ r₀ ≤ 1`, `0 ≤ r₁ ≤ 1`, and `0 ≤ ρ, p, q`. -/
theorem aosiResetProb_nonneg {r₀ r₁ ρ p q : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q)
    (s : ℕ) (δ : Fin 3) : 0 ≤ aosiResetProb r₀ r₁ ρ p q s δ :=
  sub_nonneg.mpr (aosiIncrementProb_le_one hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ s δ)

/-- Upper bound `≤ 1` on `aosiResetProb` when `r₀ ≤ 1`, `0 ≤ r₁`, `0 ≤ ρ ≤ 1`, and `p, q ≤ 1`. -/
theorem aosiResetProb_le_one {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) (hq₁ : q ≤ 1) (s : ℕ) (δ : Fin 3) :
    aosiResetProb r₀ r₁ ρ p q s δ ≤ 1 :=
  sub_le_self 1 (aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ s δ)

/-- Doeblin-type uniform lower bound `1 - r₁ ≤ aosiResetProb r₀ r₁ ρ p q s δ` under `r₀ ≤ 1`,
`0 ≤ r₁`, `1 ≤ r₀ + r₁`, and `0 ≤ ρ, p, q`. -/
theorem le_aosiResetProb {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁)
    (hsum : 1 ≤ r₀ + r₁) (hρ₀ : 0 ≤ ρ) (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (s : ℕ) (δ : Fin 3) :
    1 - r₁ ≤ aosiResetProb r₀ r₁ ρ p q s δ :=
  sub_le_sub_left (aosiIncrementProb_le hr₀₁ hr₁ hsum hρ₀ hp₀ hq₀ s δ) 1

/-- Controlled one-step AoSI transition probability from state `s` to `s'` under action `δ`. -/
@[nolint defsWithUnderscore]
def aosiTransProb (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) (s' : ℕ) : ℝ :=
  if s' = s + 1 then aosiIncrementProb r₀ r₁ ρ p q s δ
  else if s' = 0 then aosiResetProb r₀ r₁ ρ p q s δ
  else 0

theorem aosiTransProb_def (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) (s' : ℕ) :
    aosiTransProb r₀ r₁ ρ p q s δ s' =
      if s' = s + 1 then aosiIncrementProb r₀ r₁ ρ p q s δ
      else if s' = 0 then aosiResetProb r₀ r₁ ρ p q s δ
      else 0 := by
  unfold aosiTransProb; rfl

@[simp, grind =] theorem aosiTransProb_succ (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) :
    aosiTransProb r₀ r₁ ρ p q s δ (s + 1) = aosiIncrementProb r₀ r₁ ρ p q s δ := by
  simp [aosiTransProb]

@[simp, grind =] theorem aosiTransProb_zero (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) :
    aosiTransProb r₀ r₁ ρ p q s δ 0 = aosiResetProb r₀ r₁ ρ p q s δ := by simp [aosiTransProb]

/-- Off `{0, s + 1}`, the AoSI transition probability vanishes. -/
theorem aosiTransProb_of_ne (r₀ r₁ ρ p q : ℝ) {s s' : ℕ} (δ : Fin 3)
    (hs₁ : s' ≠ s + 1) (hs₀ : s' ≠ 0) : aosiTransProb r₀ r₁ ρ p q s δ s' = 0 := by
  simp [aosiTransProb, hs₁, hs₀]

/-- Nonnegativity of `aosiTransProb` when `r₀, r₁, ρ, p, q ∈ [0, 1]`. -/
theorem aosiTransProb_nonneg {r₀ r₁ ρ p q : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : ℕ) (δ : Fin 3) (s' : ℕ) : 0 ≤ aosiTransProb r₀ r₁ ρ p q s δ s' := by
  by_cases hs₁ : s' = s + 1
  · subst hs₁; simpa using aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ s δ
  · by_cases hs₀ : s' = 0
    · subst hs₀; simpa using aosiResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ s δ
    · simp [aosiTransProb_of_ne, hs₁, hs₀]

/-- Upper bound `≤ 1` on `aosiTransProb` when `r₀, r₁, ρ, p, q ∈ [0, 1]`. -/
theorem aosiTransProb_le_one {r₀ r₁ ρ p q : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : ℕ) (δ : Fin 3) (s' : ℕ) : aosiTransProb r₀ r₁ ρ p q s δ s' ≤ 1 := by
  by_cases hs₁ : s' = s + 1
  · subst hs₁; simpa using aosiIncrementProb_le_one hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ s δ
  · by_cases hs₀ : s' = 0
    · subst hs₀; simpa using aosiResetProb_le_one hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ s δ
    · simp [aosiTransProb_of_ne, hs₁, hs₀]

/-- Universal summability of `s' ↦ aosiTransProb ... s' * f s'` for any `f : ℕ → ℝ`. -/
theorem summable_aosiTransProb_mul (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) (f : ℕ → ℝ) :
    Summable (fun s' ↦ aosiTransProb r₀ r₁ ρ p q s δ s' * f s') := by
  refine summable_of_ne_finset_zero (s := {0, s + 1}) fun s' hs' ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
  rw [aosiTransProb_of_ne r₀ r₁ ρ p q δ hs'.2 hs'.1, zero_mul]

/-- Universal summability of `s' ↦ f s' * aosiTransProb ... s'` for any `f : ℕ → ℝ`. -/
theorem summable_mul_aosiTransProb (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) (f : ℕ → ℝ) :
    Summable (fun s' ↦ f s' * aosiTransProb r₀ r₁ ρ p q s δ s') := by
  simpa only [mul_comm] using summable_aosiTransProb_mul r₀ r₁ ρ p q s δ f

/-- Closed-form evaluation of `∑' s', aosiTransProb ... s' * f s'` for arbitrary `f : ℕ → ℝ`. -/
theorem tsum_aosiTransProb_mul (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) (f : ℕ → ℝ) :
    (∑' s', aosiTransProb r₀ r₁ ρ p q s δ s' * f s') =
      aosiIncrementProb r₀ r₁ ρ p q s δ * f (s + 1) +
        aosiResetProb r₀ r₁ ρ p q s δ * f 0 := by
  rw [tsum_eq_sum (s := {0, s + 1})]
  · rw [Finset.sum_pair (Nat.zero_ne_add_one s)]
    simp only [aosiTransProb_zero, aosiTransProb_succ]; ring
  · intro s' hs'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
    rw [aosiTransProb_of_ne r₀ r₁ ρ p q δ hs'.2 hs'.1, zero_mul]

/-- Closed-form evaluation of `∑' s', f s' * aosiTransProb ... s'` for arbitrary `f : ℕ → ℝ`. -/
theorem tsum_mul_aosiTransProb (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) (f : ℕ → ℝ) :
    (∑' s', f s' * aosiTransProb r₀ r₁ ρ p q s δ s') =
      f (s + 1) * aosiIncrementProb r₀ r₁ ρ p q s δ +
        f 0 * aosiResetProb r₀ r₁ ρ p q s δ := by
  simp only [mul_comm (f _), tsum_aosiTransProb_mul]

/-- The one-step AoSI transition probabilities out of `(s, δ)` sum to `1`. -/
theorem tsum_aosiTransProb (r₀ r₁ ρ p q : ℝ) (s : ℕ) (δ : Fin 3) :
    (∑' s', aosiTransProb r₀ r₁ ρ p q s δ s') = 1 := by
  simpa only [mul_one, aosiIncrementProb_add_aosiResetProb] using
    tsum_aosiTransProb_mul r₀ r₁ ρ p q s δ (fun _ ↦ 1)

section AosiKernels
variable (r₀ r₁ ρ p q : ℝ) (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1)
  (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)

/-- One-step AoSI transition `PMF ℕ` from state `s` under action `δ : Fin 3` for
`r₀, r₁, ρ, p, q ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
def aosiStepPMF (s : ℕ) (δ : Fin 3) : PMF ℕ :=
  PMF.ofFinset (fun s' ↦ ENNReal.ofReal (aosiTransProb r₀ r₁ ρ p q s δ s')) {0, s + 1}
    (by
      rw [Finset.sum_pair (Nat.zero_ne_add_one s)]
      simp only [aosiTransProb_zero, aosiTransProb_succ]
      rw [← ENNReal.ofReal_add (aosiResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ s δ)
        (aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ s δ),
        add_comm, aosiIncrementProb_add_aosiResetProb, ENNReal.ofReal_one])
    (fun s' hs' ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
      rw [aosiTransProb_of_ne r₀ r₁ ρ p q δ hs'.2 hs'.1, ENNReal.ofReal_zero])

/-- Controlled AoSI Markov transition kernel indexed by a fixed action `δ : Fin 3`. -/
@[nolint defsWithUnderscore]
def aosiActionKernel (δ : Fin 3) : Kernel ℕ ℕ :=
  Kernel.ofPMF (fun s ↦ aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s δ)

/-- `aosiActionKernel` is a Markov kernel for every action `δ : Fin 3`. -/
instance instIsMarkovKernelAosiActionKernel (δ : Fin 3) :
    IsMarkovKernel (aosiActionKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ δ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- AoSI Markov transition kernel induced by a stationary deterministic policy `σ : ℕ → Fin 3`. -/
@[nolint defsWithUnderscore]
def aosiPolicyKernel (σ : ℕ → Fin 3) : Kernel ℕ ℕ :=
  Kernel.ofPMF
    (fun s ↦ aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s (σ s))

/-- `aosiPolicyKernel` is a Markov kernel for every stationary policy `σ : ℕ → Fin 3`. -/
instance instIsMarkovKernelAosiPolicyKernel (σ : ℕ → Fin 3) :
    IsMarkovKernel (aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))
end AosiKernels

section AosiKernelLemmas
variable {r₀ r₁ ρ p q : ℝ} {hr₀ : 0 ≤ r₀} {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁₁ : r₁ ≤ 1}
  {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1}

@[simp, grind =] theorem aosiStepPMF_apply (s : ℕ) (δ : Fin 3) (s' : ℕ) :
    aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s δ s' =
      ENNReal.ofReal (aosiTransProb r₀ r₁ ρ p q s δ s') := by
  unfold aosiStepPMF; rfl

/-- Explicit two-atom Dirac decomposition of `(aosiStepPMF ... s δ).toMeasure`. -/
theorem aosiStepPMF_toMeasure_eq (s : ℕ) (δ : Fin 3) :
    (aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s δ).toMeasure =
      ENNReal.ofReal (aosiIncrementProb r₀ r₁ ρ p q s δ) • Measure.dirac (s + 1) +
        ENNReal.ofReal (aosiResetProb r₀ r₁ ρ p q s δ) • Measure.dirac 0 := by
  ext A hA
  rw [PMF.toMeasure_apply _ hA, tsum_eq_sum (s := {0, s + 1})]
  · rw [Finset.sum_pair (Nat.zero_ne_add_one s)]
    by_cases h0 : (0 : ℕ) ∈ A <;> by_cases h1 : s + 1 ∈ A <;>
      simp [Measure.dirac_apply' _ hA, h0, h1, add_comm]
  · intro s' hs'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
    simp [aosiTransProb_of_ne r₀ r₁ ρ p q δ hs'.2 hs'.1]

/-- Every function `f : ℕ → ℝ` is integrable against `(aosiStepPMF ... s δ).toMeasure`. -/
theorem integrable_aosiStepPMF (s : ℕ) (δ : Fin 3) (f : ℕ → ℝ) :
    Integrable f
      (aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s δ).toMeasure := by
  rw [aosiStepPMF_toMeasure_eq]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- One-step expectation formula against `(aosiStepPMF ... s δ).toMeasure` for any `f : ℕ → ℝ`. -/
theorem integral_aosiStepPMF (s : ℕ) (δ : Fin 3) (f : ℕ → ℝ) :
    ∫ s', f s'
      ∂(aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s δ).toMeasure =
      aosiIncrementProb r₀ r₁ ρ p q s δ * f (s + 1) + aosiResetProb r₀ r₁ ρ p q s δ * f 0 := by
  have h1 : Integrable f
      (ENNReal.ofReal (aosiIncrementProb r₀ r₁ ρ p q s δ) • Measure.dirac (s + 1)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (aosiResetProb r₀ r₁ ρ p q s δ) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [aosiStepPMF_toMeasure_eq, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ s δ),
    ENNReal.toReal_ofReal (aosiResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ s δ)]

theorem aosiActionKernel_apply (δ : Fin 3) (s : ℕ) :
    aosiActionKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ δ s =
      (aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s δ).toMeasure :=
  Kernel.ofPMF_apply _ s

@[simp] theorem aosiActionKernel_apply_singleton (δ : Fin 3) (s s' : ℕ) :
    aosiActionKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ δ s {s'} =
      ENNReal.ofReal (aosiTransProb r₀ r₁ ρ p q s δ s') := by
  rw [aosiActionKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    aosiStepPMF_apply]

@[simp] theorem aosiActionKernel_real_apply_singleton (δ : Fin 3) (s s' : ℕ) :
    (aosiActionKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ δ s).real {s'} =
      aosiTransProb r₀ r₁ ρ p q s δ s' := by
  rw [Measure.real, aosiActionKernel_apply_singleton,
    ENNReal.toReal_ofReal
      (aosiTransProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s δ s')]

/-- One-step expectation against `aosiActionKernel`. -/
theorem integral_aosiActionKernel (δ : Fin 3) (s : ℕ) (f : ℕ → ℝ) :
    ∫ s', f s' ∂(aosiActionKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ δ s) =
      aosiIncrementProb r₀ r₁ ρ p q s δ * f (s + 1) + aosiResetProb r₀ r₁ ρ p q s δ * f 0 := by
  rw [aosiActionKernel_apply]; exact integral_aosiStepPMF s δ f

theorem aosiPolicyKernel_apply (σ : ℕ → Fin 3) (s : ℕ) :
    aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ s =
      (aosiStepPMF r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
        s (σ s)).toMeasure := Kernel.ofPMF_apply _ s

/-- Agreement between `aosiPolicyKernel` and `aosiActionKernel` at action `σ s`. -/
theorem aosiPolicyKernel_apply_eq_action (σ : ℕ → Fin 3) (s : ℕ) :
    aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ s =
      aosiActionKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ (σ s) s := by
  rw [aosiPolicyKernel_apply, aosiActionKernel_apply]

@[simp] theorem aosiPolicyKernel_apply_singleton (σ : ℕ → Fin 3) (s s' : ℕ) :
    aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ s {s'} =
      ENNReal.ofReal (aosiTransProb r₀ r₁ ρ p q s (σ s) s') := by
  rw [aosiPolicyKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    aosiStepPMF_apply]

@[simp] theorem aosiPolicyKernel_real_apply_singleton (σ : ℕ → Fin 3) (s s' : ℕ) :
    (aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ s).real {s'} =
      aosiTransProb r₀ r₁ ρ p q s (σ s) s' := by
  rw [Measure.real, aosiPolicyKernel_apply_singleton,
    ENNReal.toReal_ofReal
      (aosiTransProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s (σ s) s')]

/-- One-step expectation against `aosiPolicyKernel`. -/
theorem integral_aosiPolicyKernel (σ : ℕ → Fin 3) (s : ℕ) (f : ℕ → ℝ) :
    ∫ s', f s' ∂(aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ s) =
      aosiIncrementProb r₀ r₁ ρ p q s (σ s) * f (s + 1) +
        aosiResetProb r₀ r₁ ρ p q s (σ s) * f 0 := by
  rw [aosiPolicyKernel_apply]; exact integral_aosiStepPMF s (σ s) f
end AosiKernelLemmas

/-! ### Multi-Threshold Policies -/

/-- Stationary multi-threshold policy with finite thresholds `n₁ ≤ n₂`: chooses `0` for `s < n₁`,
`1` for `n₁ ≤ s < n₂`, and `2` for `n₂ ≤ s`. -/
@[nolint defsWithUnderscore]
def multiThresholdPolicy (n₁ n₂ : ℕ) (s : ℕ) : Fin 3 :=
  if s < n₁ then 0 else if s < n₂ then 1 else 2

theorem multiThresholdPolicy_def (n₁ n₂ : ℕ) (s : ℕ) :
    multiThresholdPolicy n₁ n₂ s = if s < n₁ then 0 else if s < n₂ then 1 else 2 := by
  unfold multiThresholdPolicy; rfl

@[simp, grind =] theorem multiThresholdPolicy_of_lt (n₁ n₂ : ℕ) {s : ℕ} (hs : s < n₁) :
    multiThresholdPolicy n₁ n₂ s = 0 := by simp [multiThresholdPolicy, hs]

@[simp, grind =] theorem multiThresholdPolicy_of_ge_of_lt (n₁ n₂ : ℕ) {s : ℕ}
    (hs₁ : n₁ ≤ s) (hs₂ : s < n₂) : multiThresholdPolicy n₁ n₂ s = 1 := by
  simp [multiThresholdPolicy, not_lt.mpr hs₁, hs₂]

@[simp, grind =] theorem multiThresholdPolicy_of_ge (n₁ n₂ : ℕ) {s : ℕ}
    (hn : n₁ ≤ n₂) (hs : n₂ ≤ s) : multiThresholdPolicy n₁ n₂ s = 2 := by
  simp [multiThresholdPolicy, not_lt.mpr (hn.trans hs), not_lt.mpr hs]

/-- A multi-threshold policy with `n₁ ≤ n₂` is monotone in the AoSI state `s`. -/
theorem monotone_multiThresholdPolicy {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    Monotone (multiThresholdPolicy n₁ n₂) := by
  intro s₁ s₂ hs
  by_cases h₁ : s₁ < n₁
  · rw [multiThresholdPolicy_of_lt n₁ n₂ h₁]; exact Fin.zero_le _
  · have hs₁ : n₁ ≤ s₁ := not_lt.mp h₁
    by_cases h₂ : s₁ < n₂
    · rw [multiThresholdPolicy_of_ge_of_lt n₁ n₂ hs₁ h₂]
      by_cases h₃ : s₂ < n₂
      · rw [multiThresholdPolicy_of_ge_of_lt n₁ n₂ (hs₁.trans hs) h₃]
      · rw [multiThresholdPolicy_of_ge n₁ n₂ hn (not_lt.mp h₃)]; decide
    · rw [multiThresholdPolicy_of_ge n₁ n₂ hn (not_lt.mp h₂),
        multiThresholdPolicy_of_ge n₁ n₂ hn ((not_lt.mp h₂).trans hs)]

/-- Extended-natural-valued multi-threshold policy with thresholds `n₁, n₂ : ENat`, allowing `⊤`
so threshold regimes in which actions `1` or `2` are never taken are represented uniformly. -/
@[nolint defsWithUnderscore]
def enatMultiThresholdPolicy (n₁ n₂ : ENat) (s : ℕ) : Fin 3 :=
  if (s : ENat) < n₁ then 0 else if (s : ENat) < n₂ then 1 else 2

theorem enatMultiThresholdPolicy_def (n₁ n₂ : ENat) (s : ℕ) :
    enatMultiThresholdPolicy n₁ n₂ s =
      if (s : ENat) < n₁ then 0 else if (s : ENat) < n₂ then 1 else 2 := by
  unfold enatMultiThresholdPolicy; rfl

@[simp] theorem enatMultiThresholdPolicy_coe (n₁ n₂ : ℕ) (s : ℕ) :
    enatMultiThresholdPolicy (n₁ : ENat) (n₂ : ENat) s = multiThresholdPolicy n₁ n₂ s := by
  simp [enatMultiThresholdPolicy, multiThresholdPolicy]

@[simp, grind =] theorem enatMultiThresholdPolicy_of_lt (n₁ n₂ : ENat) {s : ℕ}
    (hs : (s : ENat) < n₁) : enatMultiThresholdPolicy n₁ n₂ s = 0 := by
  simp [enatMultiThresholdPolicy, hs]

@[simp, grind =] theorem enatMultiThresholdPolicy_of_ge_of_lt (n₁ n₂ : ENat) {s : ℕ}
    (hs₁ : n₁ ≤ (s : ENat)) (hs₂ : (s : ENat) < n₂) :
    enatMultiThresholdPolicy n₁ n₂ s = 1 := by
  simp [enatMultiThresholdPolicy, not_lt.mpr hs₁, hs₂]

@[simp, grind =] theorem enatMultiThresholdPolicy_of_ge (n₁ n₂ : ENat) {s : ℕ}
    (hn : n₁ ≤ n₂) (hs : n₂ ≤ (s : ENat)) : enatMultiThresholdPolicy n₁ n₂ s = 2 := by
  simp [enatMultiThresholdPolicy, not_lt.mpr (hn.trans hs), not_lt.mpr hs]

/-- An extended-natural multi-threshold policy with `n₁ ≤ n₂` is monotone in the state `s`. -/
theorem monotone_enatMultiThresholdPolicy {n₁ n₂ : ENat} (hn : n₁ ≤ n₂) :
    Monotone (enatMultiThresholdPolicy n₁ n₂) := by
  intro s₁ s₂ hs
  have hs_coe : (s₁ : ENat) ≤ (s₂ : ENat) := Nat.cast_le.mpr hs
  by_cases h₁ : (s₁ : ENat) < n₁
  · rw [enatMultiThresholdPolicy_of_lt n₁ n₂ h₁]; exact Fin.zero_le _
  · have hs₁ : n₁ ≤ (s₁ : ENat) := not_lt.mp h₁
    by_cases h₂ : (s₁ : ENat) < n₂
    · rw [enatMultiThresholdPolicy_of_ge_of_lt n₁ n₂ hs₁ h₂]
      by_cases h₃ : (s₂ : ENat) < n₂
      · rw [enatMultiThresholdPolicy_of_ge_of_lt n₁ n₂ (hs₁.trans hs_coe) h₃]
      · rw [enatMultiThresholdPolicy_of_ge n₁ n₂ hn (not_lt.mp h₃)]; decide
    · rw [enatMultiThresholdPolicy_of_ge n₁ n₂ hn (not_lt.mp h₂),
        enatMultiThresholdPolicy_of_ge n₁ n₂ hn ((not_lt.mp h₂).trans hs_coe)]

end Papers.arxiv_2501_13226

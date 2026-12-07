module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Hu, Shamsulhaq Basir, Inanc Senocak,
   "Conditionally adaptive augmented Lagrangian method for physics-informed learning of forward
   and inverse problems", arXiv:2508.15695 (v2), https://arxiv.org/abs/2508.15695v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15695.Formulation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ALM Penalty Update Algorithms (MPU, CPU, and CAPU)

Formalization of the exponential moving average residual history, RMSProp adaptive penalty
scaling, and the MPU, CPU, and CAPU penalty update algorithms from `arXiv:2508.15695v2`.

## Main declarations

- **RMSProp history and adaptive scaling**: `emaStep`, `emaSeq`, `emaSeq_nonneg`, `emaSeq_le`,
  `emaSeq_const`, `tendsto_emaSeq_zero`, `rmspropPenalty`, `rmspropPenalty_pos`,
  `rmspropPenalty_le_div_sqrt`, `rmspropPenalty_antitoneOn`, `rmspropPenalty_strictAntiOn`,
  `abs_rmspropLambda_step_le`, `rmspropPenalty_sup'_eq_inf'`.
- **Monotonic Penalty Update (MPU)**: `mpuDefaultBeta`, `mpuDefaultMuMax`, `mpuIter`, `mpuTheta`,
  `mpuLambda`, `mpuMu`, `mpuMu_le_muMax`, `mpuMu_eq_min_pow`, `mpuMu_monotone`.
- **Conditional Penalty Update (CPU)**: `cpuIter`, `cpuTheta`, `cpuLambda`, `cpuMu`,
  `cpuPrevNorm`, `cpuIter_one`, `cpuMu_le_muMax`, `cpuMu_monotone`.
- **Conditionally Adaptive Penalty Update (CAPU)**: `capuDefaultZeta`, `capuDefaultOmegaT`,
  `capuDefaultEps`, `capuTriggerCond`, `capuIter`, `capuTheta`, `capuLambda`, `capuMu`, `capuV`,
  `capuPrevLoss`, `capuTriggered`, `capuIter_one_not_triggered`, `capuMu_monotone`, `capuMu_ge_one`,
  `capuMu_eq_max_one_rmspropPenalty_inf'`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2508.15695v2`):
- Algorithm 1 (`main.tex:213-238`): `mpuIter`, `mpuTheta`, `mpuLambda`, `mpuMu`,
  `mpuMu_le_muMax`, `mpuMu_eq_min_pow`, `mpuMu_monotone`.
- Algorithm 2 (`main.tex:248-284`): `cpuIter`, `cpuTheta`, `cpuLambda`, `cpuMu`,
  `cpuPrevNorm`, `cpuIter_one`, `cpuMu_le_muMax`, `cpuMu_monotone`.
- Section 3 Eqs. (7), (9) (`main.tex:312-324`):
  `emaStep`, `emaSeq`, `tendsto_emaSeq_zero`, `rmspropPenalty`, `rmspropPenalty_antitoneOn`,
  `abs_rmspropLambda_step_le`.
- AMSGrad-vs-CAPU max/min duality remark (`main.tex:337`): `rmspropPenalty_sup'_eq_inf'`,
  `capuMu_eq_max_one_rmspropPenalty_inf'`.
- Section 3 Eq. (10) & Algorithm 3 (`main.tex:331-388`):
  `capuDefaultZeta`, `capuDefaultOmegaT`, `capuDefaultEps`, `capuTriggerCond`, `capuIter`,
  `capuTheta`, `capuLambda`, `capuMu`, `capuV`, `capuPrevLoss`, `capuTriggered`,
  `capuIter_one_not_triggered`, `capuMu_monotone`, `capuMu_ge_one`.

## Formalization notes

None for the algorithmic definitions in this module; see `Convergence.lean`,
`ErrataCounterexamples.lean`, and `Papers/arxiv_2508_15695/README.md` (`## Formalization Notes`)
for statement discrepancies in Lemma 1 and Theorem 1 (Appendix C.2, `main.tex:1733-1780`).
-/

public section

namespace Papers.arxiv_2508_15695

open Filter Topology
open scoped BigOperators Real

section RMSPropAndEMA

/-- Single exponential moving average update of squared constraint residuals
$\bar{v}_i \gets \zeta \bar{v}_i + (1 - \zeta) c_i^2$. -/
def emaStep (ζ v c : ℝ) : ℝ :=
  ζ * v + (1 - ζ) * c ^ 2

/-- Definitional unfolding of `emaStep`. -/
theorem emaStep_def (ζ v c : ℝ) : emaStep ζ v c = ζ * v + (1 - ζ) * c ^ 2 := by rfl

/-- Sequence of exponential moving averages $\bar{v}^e$ along scalar residual trajectory `c`,
with $\bar{v}^0 = v_0$ and $\bar{v}^{e+1} = \zeta \bar{v}^e + (1 - \zeta) c(e+1)^2$. -/
def emaSeq (ζ v₀ : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | e + 1 => emaStep ζ (emaSeq ζ v₀ c e) (c (e + 1))

@[simp, grind =]
theorem emaSeq_zero (ζ v₀ : ℝ) (c : ℕ → ℝ) : emaSeq ζ v₀ c 0 = v₀ := by rfl

@[simp, grind =]
theorem emaSeq_succ (ζ v₀ : ℝ) (c : ℕ → ℝ) (e : ℕ) :
    emaSeq ζ v₀ c (e + 1) = ζ * emaSeq ζ v₀ c e + (1 - ζ) * c (e + 1) ^ 2 := by rfl

/-- Nonnegativity of the moving average sequence whenever `ζ ∈ [0, 1]` and `0 ≤ v₀`. -/
theorem emaSeq_nonneg {ζ v₀ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hv₀ : 0 ≤ v₀)
    (c : ℕ → ℝ) (e : ℕ) : 0 ≤ emaSeq ζ v₀ c e := by
  induction e with
  | zero => exact hv₀
  | succ e ih =>
    rw [emaSeq_succ]
    have h1 : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ1
    positivity

/-- Uniform upper bound `emaSeq ζ v₀ c e ≤ B` whenever `ζ ∈ [0, 1]`, `v₀ ≤ B`, and
`(c k) ^ 2 ≤ B` for every `k ≥ 1`. -/
theorem emaSeq_le {ζ v₀ B : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hvB : v₀ ≤ B)
    (c : ℕ → ℝ) (hc : ∀ k : ℕ, 1 ≤ k → c k ^ 2 ≤ B) (e : ℕ) :
    emaSeq ζ v₀ c e ≤ B := by
  induction e with
  | zero => exact hvB
  | succ e ih =>
    rw [emaSeq_succ]
    have h1 : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ1
    have hck : c (e + 1) ^ 2 ≤ B := hc (e + 1) (Nat.succ_pos e)
    nlinarith

/-- Closed form for `emaSeq` on a constant residual `c k = c₀` (`1 ≤ k`) starting from `v₀ = 0`:
`emaSeq ζ 0 c e = (1 - ζ ^ e) * c₀ ^ 2`. -/
theorem emaSeq_const (ζ c₀ : ℝ) {c : ℕ → ℝ} (hc : ∀ k : ℕ, 1 ≤ k → c k = c₀) (e : ℕ) :
    emaSeq ζ 0 c e = (1 - ζ ^ e) * c₀ ^ 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [emaSeq_succ, ih, hc (e + 1) (Nat.succ_pos e), pow_succ']
    ring

private theorem emaSeq_shift_le {ζ v₀ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (c : ℕ → ℝ)
    (N : ℕ) {M : ℝ} (hM : ∀ k, N < k → c k ^ 2 ≤ M) (k : ℕ) :
    emaSeq ζ v₀ c (N + k) ≤ ζ ^ k * emaSeq ζ v₀ c N + (1 - ζ ^ k) * M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, emaSeq_succ]
    have h1 : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ1
    have hstep : c (N + k + 1) ^ 2 ≤ M := hM (N + k + 1) (by omega)
    have hmul : ζ * emaSeq ζ v₀ c (N + k) + (1 - ζ) * c (N + k + 1) ^ 2 ≤
        ζ * (ζ ^ k * emaSeq ζ v₀ c N + (1 - ζ ^ k) * M) + (1 - ζ) * M :=
      add_le_add (mul_le_mul_of_nonneg_left ih hζ0) (mul_le_mul_of_nonneg_left hstep h1)
    calc
      ζ * emaSeq ζ v₀ c (N + k) + (1 - ζ) * c (N + k + 1) ^ 2
        ≤ ζ * (ζ ^ k * emaSeq ζ v₀ c N + (1 - ζ ^ k) * M) + (1 - ζ) * M := hmul
      _ = ζ ^ (k + 1) * emaSeq ζ v₀ c N + (1 - ζ ^ (k + 1)) * M := by
          rw [pow_succ']
          ring

/-- Asymptotic vanishing of `emaSeq`: if `0 ≤ ζ < 1`, `0 ≤ v₀`, and `c e → 0`, then
`emaSeq ζ v₀ c e → 0`. -/
theorem tendsto_emaSeq_zero {ζ v₀ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hv₀ : 0 ≤ v₀)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (emaSeq ζ v₀ c) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hc2 : Tendsto (fun k ↦ c k ^ 2) atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hc.pow 2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc2) (δ / 2) (half_pos hδ)
  have hM : ∀ k, N < k → c k ^ 2 ≤ δ / 2 := by
    intro k hk
    have hk' := hN k hk.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk'
    exact hk'.le
  have hζv : Tendsto (fun k ↦ ζ ^ k * emaSeq ζ v₀ c N) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hζ0 hζ1).mul_const _
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hζv) (δ / 2) (half_pos hδ)
  refine ⟨N + K, fun e he ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  have hshift : emaSeq ζ v₀ c (N + (K + k)) ≤
      ζ ^ (K + k) * emaSeq ζ v₀ c N + (1 - ζ ^ (K + k)) * (δ / 2) :=
    emaSeq_shift_le hζ0 hζ1.le c N hM (K + k)
  have hv_nonneg : 0 ≤ emaSeq ζ v₀ c (N + (K + k)) :=
    emaSeq_nonneg hζ0 hζ1.le hv₀ c (N + (K + k))
  have hzeta_nonneg : 0 ≤ ζ ^ (K + k) := pow_nonneg hζ0 _
  have htail : ζ ^ (K + k) * emaSeq ζ v₀ c N < δ / 2 := by
    have ht := hK (K + k) (Nat.le_add_right K k)
    have hvN : 0 ≤ emaSeq ζ v₀ c N := emaSeq_nonneg hζ0 hζ1.le hv₀ c N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hzeta_nonneg hvN)] at ht
    exact ht
  have hrem : (1 - ζ ^ (K + k)) * (δ / 2) ≤ δ / 2 :=
    mul_le_of_le_one_left (half_pos hδ).le (sub_le_self 1 hzeta_nonneg)
  rw [Real.dist_eq, sub_zero, Nat.add_assoc, abs_of_nonneg hv_nonneg]
  linarith

/-- RMSProp adaptive penalty formula:
$\mu_i^{(\mathrm{RMSprop})} = \eta_i / \sqrt{\bar{v}_i + \epsilon}$. -/
noncomputable def rmspropPenalty (η v eps : ℝ) : ℝ :=
  η / Real.sqrt (v + eps)

/-- Definitional unfolding of `rmspropPenalty`. -/
theorem rmspropPenalty_def (η v eps : ℝ) :
    rmspropPenalty η v eps = η / Real.sqrt (v + eps) := by rfl

/-- Strict positivity of `rmspropPenalty` when `0 < η`, `0 ≤ v`, and `0 < eps`. -/
theorem rmspropPenalty_pos {η v eps : ℝ} (hη : 0 < η) (hv : 0 ≤ v) (heps : 0 < eps) :
    0 < rmspropPenalty η v eps :=
  div_pos hη (Real.sqrt_pos.mpr (by linarith))

/-- Uniform upper bound `rmspropPenalty η v eps ≤ η / √eps` when `0 ≤ η`, `0 ≤ v`, `0 < eps`. -/
theorem rmspropPenalty_le_div_sqrt {η v eps : ℝ} (hη : 0 ≤ η) (hv : 0 ≤ v) (heps : 0 < eps) :
    rmspropPenalty η v eps ≤ η / Real.sqrt eps := by
  rw [rmspropPenalty_def]
  exact div_le_div_of_nonneg_left hη (Real.sqrt_pos.mpr heps) (Real.sqrt_le_sqrt (by linarith))

/-- Antitonicity of `rmspropPenalty` on `[0, ∞)`: larger moving averages $\bar{v}$ produce
smaller RMSProp penalties (Section 3). -/
theorem rmspropPenalty_antitoneOn {η eps : ℝ} (hη : 0 ≤ η) (heps : 0 < eps) :
    AntitoneOn (fun v ↦ rmspropPenalty η v eps) (Set.Ici 0) := by
  intro v₁ hv₁ v₂ _ hle
  dsimp only
  rw [rmspropPenalty_def, rmspropPenalty_def]
  exact div_le_div_of_nonneg_left hη (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hv₁]))
    (Real.sqrt_le_sqrt (by linarith))

/-- Strict antitonicity of `rmspropPenalty` on `[0, ∞)` when `0 < η` and `0 < eps`. -/
theorem rmspropPenalty_strictAntiOn {η eps : ℝ} (hη : 0 < η) (heps : 0 < eps) :
    StrictAntiOn (fun v ↦ rmspropPenalty η v eps) (Set.Ici 0) := by
  intro v₁ hv₁ v₂ _ hlt
  dsimp only
  rw [rmspropPenalty_def, rmspropPenalty_def]
  exact div_lt_div_of_pos_left hη (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hv₁]))
    (Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp hv₁]) (by linarith))

/-- Boundedness of the RMSProp dual increment: when
`v = emaStep ζ v_prev c` with `0 ≤ ζ < 1`, `0 ≤ v_prev`, `0 < eps`, `0 ≤ η`, the update
magnitude is bounded independently of the scale of `c`:
`|rmspropPenalty η v eps * c| ≤ η / Real.sqrt (1 - ζ)`. -/
theorem abs_rmspropLambda_step_le {ζ η v_prev c eps : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hη : 0 ≤ η) (hv : 0 ≤ v_prev) (heps : 0 < eps) :
    |rmspropPenalty η (emaStep ζ v_prev c) eps * c| ≤ η / Real.sqrt (1 - ζ) := by
  have h1 : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hv_cur : 0 ≤ emaStep ζ v_prev c :=
    add_nonneg (mul_nonneg hζ0 hv) (mul_nonneg h1.le (sq_nonneg c))
  have hden_pos : 0 < Real.sqrt (emaStep ζ v_prev c + eps) := Real.sqrt_pos.mpr (by linarith)
  rw [rmspropPenalty_def, div_mul_eq_mul_div, abs_div, abs_mul,
    abs_of_nonneg hη, abs_of_pos hden_pos]
  by_cases hc : c = 0
  · subst hc
    simp only [abs_zero, mul_zero, zero_div]
    positivity
  · have hca : 0 < |c| := abs_pos.mpr hc
    have hlow : Real.sqrt (1 - ζ) * |c| ≤ Real.sqrt (emaStep ζ v_prev c + eps) := by
      have hsq : Real.sqrt ((1 - ζ) * c ^ 2) = Real.sqrt (1 - ζ) * |c| := by
        rw [Real.sqrt_mul h1.le, Real.sqrt_sq_eq_abs]
      rw [← hsq]
      exact Real.sqrt_le_sqrt (by
        dsimp only [emaStep]
        linarith [mul_nonneg hζ0 hv])
    calc
      η * |c| / Real.sqrt (emaStep ζ v_prev c + eps)
        ≤ η * |c| / (Real.sqrt (1 - ζ) * |c|) :=
          div_le_div_of_nonneg_left (mul_nonneg hη (abs_nonneg c))
            (mul_pos (Real.sqrt_pos.mpr h1) hca) hlow
      _ = η / Real.sqrt (1 - ζ) := mul_div_mul_right η (Real.sqrt (1 - ζ)) hca.ne'

/-- **AMSGrad-vs-CAPU duality identity** (`main.tex:337`): on any nonempty finite index set `s`
where `v` is nonnegative, taking the supremum of RMSProp penalties
$\eta / \sqrt{v_j + \epsilon}$ over $j \in s$ equals evaluating the RMSProp penalty at the
minimum historical squared-residual moving average $\min_{j \in s} v_j$. -/
theorem rmspropPenalty_sup'_eq_inf' {κ : Type*} (s : Finset κ) (hs : s.Nonempty)
    (v : κ → ℝ) (hv : ∀ j ∈ s, 0 ≤ v j) {η eps : ℝ} (hη : 0 ≤ η) (heps : 0 < eps) :
    s.sup' hs (fun j ↦ rmspropPenalty η (v j) eps) =
      rmspropPenalty η (s.inf' hs v) eps := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hs _ fun j hj ↦ ?_
    have hinf_nonneg : 0 ≤ s.inf' hs v := Finset.le_inf' hs v hv
    exact rmspropPenalty_antitoneOn hη heps hinf_nonneg (hv j hj) (Finset.inf'_le v hj)
  · obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' hs v
    rw [hmin]
    exact Finset.le_sup' (fun j ↦ rmspropPenalty η (v j) eps) hj₀

end RMSPropAndEMA

section AlgorithmsMPUAndCPU

/-- Default multiplicative penalty growth factor in MPU and CPU (`β = 2`). -/
def mpuDefaultBeta : ℝ := 2

/-- Default maximum penalty cap in MPU and CPU (`μ_max = 10^4`). -/
def mpuDefaultMuMax : ℝ := 10 ^ 4

/-- Full coupled iterate `(θ^e, λ^e, μ^e)` of **MPU**, starting from `λ^0 = 1`, `μ^0 = 1`. -/
def mpuIter {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) : ℕ → E × (ι → ℝ) × ℝ
  | 0 => (θ₀, fun _ ↦ 1, 1)
  | e + 1 =>
    let st := mpuIter C step θ₀ β μMax e
    let θNext := step st.1 st.2.1 st.2.2
    (θNext, fun i ↦ st.2.1 i + st.2.2 * C i θNext, min (β * st.2.2) μMax)

/-- Primal iterate $\theta^e$ produced by MPU. -/
def mpuTheta {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) (e : ℕ) : E :=
  (mpuIter C step θ₀ β μMax e).1

/-- Dual iterate $\lambda^e$ produced by MPU. -/
def mpuLambda {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) (e : ℕ) : ι → ℝ :=
  (mpuIter C step θ₀ β μMax e).2.1

/-- Penalty iterate $\mu^e$ produced by MPU. -/
def mpuMu {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) (e : ℕ) : ℝ :=
  (mpuIter C step θ₀ β μMax e).2.2

@[simp, grind =]
theorem mpuMu_zero {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) : mpuMu C step θ₀ β μMax 0 = 1 := by rfl

@[simp, grind =]
theorem mpuMu_succ {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) (e : ℕ) :
    mpuMu C step θ₀ β μMax (e + 1) = min (β * mpuMu C step θ₀ β μMax e) μMax := by rfl

@[simp, grind =]
theorem mpuLambda_zero {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) : mpuLambda C step θ₀ β μMax 0 = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem mpuLambda_succ {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) (e : ℕ) (i : ι) :
    mpuLambda C step θ₀ β μMax (e + 1) i =
      mpuLambda C step θ₀ β μMax e i +
        mpuMu C step θ₀ β μMax e * C i (mpuTheta C step θ₀ β μMax (e + 1)) := by rfl

/-- After epoch 0, the MPU penalty parameter is always capped by `μMax`. -/
theorem mpuMu_le_muMax {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) {e : ℕ} (he : 1 ≤ e) :
    mpuMu C step θ₀ β μMax e ≤ μMax := by
  cases e with
  | zero => exact absurd he (by omega)
  | succ e => exact min_le_right _ _

/-- Closed-form exponential growth law for MPU when `1 ≤ β` and `1 ≤ μMax`:
`mpuMu ... e = min (β ^ e) μMax`. -/
theorem mpuMu_eq_min_pow {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) {β μMax : ℝ} (hβ : 1 ≤ β) (hMax : 1 ≤ μMax) (e : ℕ) :
    mpuMu C step θ₀ β μMax e = min (β ^ e) μMax := by
  induction e with
  | zero => simp [hMax]
  | succ e ih =>
    rw [mpuMu_succ, ih, pow_succ']
    have hβ0 : 0 ≤ β := by linarith
    have hmin_distrib : β * min (β ^ e) μMax = min (β * β ^ e) (β * μMax) :=
      mul_min_of_nonneg _ _ hβ0
    have hμMax_le : μMax ≤ β * μMax := le_mul_of_one_le_left (by linarith) hβ
    rw [hmin_distrib, min_assoc, min_eq_right hμMax_le]

/-- Monotonicity of `mpuMu` when `1 ≤ β` and `1 ≤ μMax`. -/
theorem mpuMu_monotone {E ι : Type*} (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) {β μMax : ℝ} (hβ : 1 ≤ β) (hMax : 1 ≤ μMax) :
    Monotone (mpuMu C step θ₀ β μMax) := by
  intro a b hab
  rw [mpuMu_eq_min_pow C step θ₀ hβ hMax a, mpuMu_eq_min_pow C step θ₀ hβ hMax b]
  exact min_le_min_right μMax (pow_le_pow_right₀ hβ hab)

/-- Full coupled iterate `(θ^e, λ^e, μ^e, P^e)` of **CPU**, using `NumericalAnalysis.l2GridNorm`
(equal to the
canonical `EuclideanSpace ℝ ι` $\ell^2$ norm) and `P^0 = ∞ = (⊤ : WithTop ℝ)`. -/
noncomputable def cpuIter {E ι : Type*} [Fintype ι] (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → ℝ → E) (θ₀ : E) (β μMax : ℝ) :
    ℕ → E × (ι → ℝ) × ℝ × WithTop ℝ
  | 0 => (θ₀, fun _ ↦ 1, 1, ⊤)
  | e + 1 =>
    let st := cpuIter C step θ₀ β μMax e
    let θNext := step st.1 st.2.1 st.2.2.1
    let nrm : ℝ := NumericalAnalysis.l2GridNorm (fun i ↦ C i θNext)
    @ite _ ((nrm : WithTop ℝ) < st.2.2.2) (Classical.propDecidable _)
      (θNext, fun i ↦ st.2.1 i + st.2.2.1 * C i θNext, st.2.2.1, (nrm : WithTop ℝ))
      (θNext, st.2.1, min (β * st.2.2.1) μMax, (nrm : WithTop ℝ))

/-- Primal iterate $\theta^e$ produced by CPU. -/
noncomputable def cpuTheta {E ι : Type*} [Fintype ι] (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → ℝ → E) (θ₀ : E) (β μMax : ℝ) (e : ℕ) : E :=
  (cpuIter C step θ₀ β μMax e).1

/-- Dual iterate $\lambda^e$ produced by CPU. -/
noncomputable def cpuLambda {E ι : Type*} [Fintype ι] (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → ℝ → E) (θ₀ : E) (β μMax : ℝ) (e : ℕ) : ι → ℝ :=
  (cpuIter C step θ₀ β μMax e).2.1

/-- Penalty iterate $\mu^e$ produced by CPU. -/
noncomputable def cpuMu {E ι : Type*} [Fintype ι] (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → ℝ → E) (θ₀ : E) (β μMax : ℝ) (e : ℕ) : ℝ :=
  (cpuIter C step θ₀ β μMax e).2.2.1

/-- Placeholder extended-real constraint norm $\mathcal{P}^e$ in CPU. -/
noncomputable def cpuPrevNorm {E ι : Type*} [Fintype ι] (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → ℝ → E) (θ₀ : E) (β μMax : ℝ) (e : ℕ) : WithTop ℝ :=
  (cpuIter C step θ₀ β μMax e).2.2.2

/-- Definitional expansion of `cpuIter` at step `0`. -/
@[simp, grind =]
theorem cpuIter_zero {E ι : Type*} [Fintype ι] (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) :
    cpuIter C step θ₀ β μMax 0 = (θ₀, fun _ ↦ 1, 1, ⊤) := by rfl

/-- At the first epoch (`e = 1`), since $\mathcal{P}^0 = \infty$, CPU always takes the dual-update
branch, leaving $\mu^1 = 1$. -/
theorem cpuIter_one {E ι : Type*} [Fintype ι] (C : ι → E → ℝ) (step : E → (ι → ℝ) → ℝ → E)
    (θ₀ : E) (β μMax : ℝ) :
    let θ₁ := step θ₀ (fun _ ↦ 1) 1
    cpuLambda C step θ₀ β μMax 1 = (fun i ↦ 1 + C i θ₁) ∧
      cpuMu C step θ₀ β μMax 1 = 1 := by
  dsimp only [cpuLambda, cpuMu, cpuIter]
  split_ifs with h
  · simp
  · exact absurd (WithTop.coe_lt_top _) h

/-- When `1 ≤ μMax`, `cpuMu` never exceeds `μMax`. -/
theorem cpuMu_le_muMax {E ι : Type*} [Fintype ι] (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → ℝ → E) (θ₀ : E) (β : ℝ) {μMax : ℝ} (hMax : 1 ≤ μMax) (e : ℕ) :
    cpuMu C step θ₀ β μMax e ≤ μMax := by
  induction e with
  | zero => exact hMax
  | succ e ih =>
    dsimp only [cpuMu, cpuIter]
    split_ifs
    · exact ih
    · exact min_le_right _ _

/-- Monotonicity of `cpuMu` when `1 ≤ β` and `1 ≤ μMax`. -/
theorem cpuMu_monotone {E ι : Type*} [Fintype ι] (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → ℝ → E) (θ₀ : E) {β μMax : ℝ} (hβ : 1 ≤ β) (hMax : 1 ≤ μMax) :
    Monotone (cpuMu C step θ₀ β μMax) := by
  have hge1 : ∀ e, 1 ≤ cpuMu C step θ₀ β μMax e := by
    intro e
    induction e with
    | zero => exact le_rfl
    | succ e ih =>
      dsimp only [cpuMu, cpuIter]
      split_ifs
      · exact ih
      · exact le_min (ih.trans (le_mul_of_one_le_left (by linarith) hβ)) hMax
  refine monotone_nat_of_le_succ fun e ↦ ?_
  have hleMax : cpuMu C step θ₀ β μMax e ≤ μMax := cpuMu_le_muMax C step θ₀ β hMax e
  have h1 : 1 ≤ cpuMu C step θ₀ β μMax e := hge1 e
  dsimp only [cpuMu] at hleMax h1
  dsimp only [cpuMu, cpuIter]
  split_ifs
  · exact le_rfl
  · exact le_min (le_mul_of_one_le_left (by linarith) hβ) hleMax

end AlgorithmsMPUAndCPU

section CAPUAlgorithm

/-- Default EMA smoothing coefficient in CAPU (`ζ = 0.99`). -/
noncomputable def capuDefaultZeta : ℝ := 99 / 100

/-- Definitional unfolding of `capuDefaultZeta`. -/
theorem capuDefaultZeta_def : capuDefaultZeta = 99 / 100 := by rfl

/-- Default conditional loss-ratio threshold in CAPU (`ω_t = 0.999`). -/
noncomputable def capuDefaultOmegaT : ℝ := 999 / 1000

/-- Definitional unfolding of `capuDefaultOmegaT`. -/
theorem capuDefaultOmegaT_def : capuDefaultOmegaT = 999 / 1000 := by rfl

/-- Default numerical stability constant in CAPU (`ε = 10^{-16}`). -/
noncomputable def capuDefaultEps : ℝ := (10 : ℝ) ^ (-16 : ℤ)

/-- Definitional unfolding of `capuDefaultEps`. -/
theorem capuDefaultEps_def : capuDefaultEps = (10 : ℝ) ^ (-16 : ℤ) := by rfl

/-- Conditional update trigger for CAPU: given previous augmented loss `Lprev : WithTop ℝ`
(initialized to `∞ = ⊤`) and current finite augmented loss `Lcur : ℝ`, returns `False` at epoch 1
(`Lprev = ⊤`) and `0 < l ∧ ω_t ≤ Lcur / l` when `Lprev = (l : ℝ)` (guarding division by zero
and restricting the ratio test to the intended positive-loss regime `0 < l`). -/
def capuTriggerCond (ωt : ℝ) (Lprev : WithTop ℝ) (Lcur : ℝ) : Prop :=
  match Lprev with
  | ⊤ => False
  | (l : ℝ) => 0 < l ∧ ωt ≤ Lcur / l

@[simp, grind =]
theorem capuTriggerCond_top (ωt Lcur : ℝ) : capuTriggerCond ωt ⊤ Lcur = False := by rfl

@[simp, grind =]
theorem capuTriggerCond_coe (ωt l Lcur : ℝ) :
    capuTriggerCond ωt (l : WithTop ℝ) Lcur = (0 < l ∧ ωt ≤ Lcur / l) := by rfl

/-- Full coupled iterate `(θ^e, λ^e, μ^e, v̄^e, L^e)` of **CAPU**, initialized at
`λ^0 = 1`, `μ^0 = 1`, `v̄^0 = 0`, `L^0 = ∞`. -/
noncomputable def capuIter {E ι : Type*} [Fintype ι] (J : E → ℝ) (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → (ι → ℝ) → E) (θ₀ : E) (ζ ωt eps : ℝ) (η : ι → ℝ) :
    ℕ → E × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × WithTop ℝ
  | 0 => (θ₀, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, ⊤)
  | e + 1 =>
    let st := capuIter J C step θ₀ ζ ωt eps η e
    let θNext := step st.1 st.2.1 st.2.2.1
    let Lcur := heteroAugLagrangian J C θNext st.2.1 st.2.2.1
    let vNext := fun i ↦ emaStep ζ (st.2.2.2.1 i) (C i θNext)
    @ite _ (capuTriggerCond ωt st.2.2.2.2 Lcur) (Classical.propDecidable _)
      (θNext, fun i ↦ st.2.1 i + st.2.2.1 i * C i θNext,
        fun i ↦ max (st.2.2.1 i) (rmspropPenalty (η i) (vNext i) eps), vNext, (Lcur : WithTop ℝ))
      (θNext, st.2.1, st.2.2.1, vNext, (Lcur : WithTop ℝ))

/-- Primal iterate $\theta^e$ of CAPU. -/
noncomputable def capuTheta {E ι : Type*} [Fintype ι] (J : E → ℝ) (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → (ι → ℝ) → E) (θ₀ : E) (ζ ωt eps : ℝ) (η : ι → ℝ)
    (e : ℕ) : E :=
  (capuIter J C step θ₀ ζ ωt eps η e).1

/-- Lagrange multiplier vector $\lambda^e$ of CAPU. -/
noncomputable def capuLambda {E ι : Type*} [Fintype ι] (J : E → ℝ) (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → (ι → ℝ) → E) (θ₀ : E) (ζ ωt eps : ℝ) (η : ι → ℝ)
    (e : ℕ) : ι → ℝ :=
  (capuIter J C step θ₀ ζ ωt eps η e).2.1

/-- Adaptive penalty vector $\mu^e$ of CAPU. -/
noncomputable def capuMu {E ι : Type*} [Fintype ι] (J : E → ℝ) (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → (ι → ℝ) → E) (θ₀ : E) (ζ ωt eps : ℝ) (η : ι → ℝ)
    (e : ℕ) : ι → ℝ :=
  (capuIter J C step θ₀ ζ ωt eps η e).2.2.1

/-- EMA squared-constraint vector $\bar{v}^e$ of CAPU. -/
noncomputable def capuV {E ι : Type*} [Fintype ι] (J : E → ℝ) (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → (ι → ℝ) → E) (θ₀ : E) (ζ ωt eps : ℝ) (η : ι → ℝ)
    (e : ℕ) : ι → ℝ :=
  (capuIter J C step θ₀ ζ ωt eps η e).2.2.2.1

/-- Stored augmented Lagrangian loss $\mathcal{L}^e$ of CAPU. -/
noncomputable def capuPrevLoss {E ι : Type*} [Fintype ι] (J : E → ℝ) (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → (ι → ℝ) → E) (θ₀ : E) (ζ ωt eps : ℝ) (η : ι → ℝ)
    (e : ℕ) : WithTop ℝ :=
  (capuIter J C step θ₀ ζ ωt eps η e).2.2.2.2

/-- Conditional update predicate firing on the transition from epoch `e` to epoch `e + 1` in
CAPU. -/
def capuTriggered {E ι : Type*} [Fintype ι] (J : E → ℝ) (C : ι → E → ℝ)
    (step : E → (ι → ℝ) → (ι → ℝ) → E) (θ₀ : E) (ζ ωt eps : ℝ) (η : ι → ℝ)
    (e : ℕ) : Prop :=
  capuTriggerCond ωt (capuPrevLoss J C step θ₀ ζ ωt eps η e)
    (heteroAugLagrangian J C
      (step (capuTheta J C step θ₀ ζ ωt eps η e) (capuLambda J C step θ₀ ζ ωt eps η e)
        (capuMu J C step θ₀ ζ ωt eps η e))
      (capuLambda J C step θ₀ ζ ωt eps η e) (capuMu J C step θ₀ ζ ωt eps η e))

section CAPUBasicLemmas

variable {E ι : Type*} [Fintype ι] (J : E → ℝ) (C : ι → E → ℝ)
variable (step : E → (ι → ℝ) → (ι → ℝ) → E) (θ₀ : E) (ζ ωt eps : ℝ) (η : ι → ℝ)

@[simp, grind =]
theorem capuTheta_zero : capuTheta J C step θ₀ ζ ωt eps η 0 = θ₀ := by rfl

@[simp, grind =]
theorem capuTheta_succ (e : ℕ) :
    capuTheta J C step θ₀ ζ ωt eps η (e + 1) =
      step (capuTheta J C step θ₀ ζ ωt eps η e) (capuLambda J C step θ₀ ζ ωt eps η e)
        (capuMu J C step θ₀ ζ ωt eps η e) := by
  dsimp only [capuTheta, capuLambda, capuMu, capuIter]
  split_ifs <;> rfl

@[simp, grind =]
theorem capuLambda_zero (i : ι) : capuLambda J C step θ₀ ζ ωt eps η 0 i = 1 := by rfl

@[simp, grind =]
theorem capuMu_zero (i : ι) : capuMu J C step θ₀ ζ ωt eps η 0 i = 1 := by rfl

@[simp, grind =]
theorem capuV_zero (i : ι) : capuV J C step θ₀ ζ ωt eps η 0 i = 0 := by rfl

@[simp, grind =]
theorem capuPrevLoss_zero : capuPrevLoss J C step θ₀ ζ ωt eps η 0 = ⊤ := by rfl

@[simp, grind =]
theorem capuV_succ (e : ℕ) (i : ι) :
    capuV J C step θ₀ ζ ωt eps η (e + 1) i =
      emaStep ζ (capuV J C step θ₀ ζ ωt eps η e i)
        (C i (capuTheta J C step θ₀ ζ ωt eps η (e + 1))) := by
  dsimp only [capuV, capuTheta, capuIter]
  split_ifs <;> rfl

/-- Exact identification of `capuV` with `emaSeq` along the primal trajectory `capuTheta`. -/
theorem capuV_eq_emaSeq (e : ℕ) (i : ι) :
    capuV J C step θ₀ ζ ωt eps η e i =
      emaSeq ζ 0 (fun k ↦ C i (capuTheta J C step θ₀ ζ ωt eps η k)) e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [capuV_succ, emaSeq_succ, emaStep_def, ih]

@[simp, grind =]
theorem capuPrevLoss_succ (e : ℕ) :
    capuPrevLoss J C step θ₀ ζ ωt eps η (e + 1) =
      (heteroAugLagrangian J C (capuTheta J C step θ₀ ζ ωt eps η (e + 1))
        (capuLambda J C step θ₀ ζ ωt eps η e) (capuMu J C step θ₀ ζ ωt eps η e) : WithTop ℝ) := by
  dsimp only [capuPrevLoss, capuTheta, capuLambda, capuMu, capuIter]
  split_ifs <;> rfl

/-- The CAPU conditional trigger is always `False` at step `0` (because
$\mathcal{L}^0 = \infty$). -/
theorem capuTriggered_zero : ¬ capuTriggered J C step θ₀ ζ ωt eps η 0 := by
  dsimp only [capuTriggered]
  rw [capuPrevLoss_zero, capuTriggerCond_top]
  exact not_false

/-- Characterization of the CAPU conditional update trigger at step `e + 1`:
`capuTriggered ... (e + 1)` holds iff the previous loss $\mathcal{L}^{e+1}$ is strictly positive
and the loss ratio $\mathcal{L}^{e+2} / \mathcal{L}^{e+1}$ is at least `ωt`. -/
theorem capuTriggered_succ (e : ℕ) :
    capuTriggered J C step θ₀ ζ ωt eps η (e + 1) ↔
      0 < heteroAugLagrangian J C (capuTheta J C step θ₀ ζ ωt eps η (e + 1))
          (capuLambda J C step θ₀ ζ ωt eps η e) (capuMu J C step θ₀ ζ ωt eps η e) ∧
        ωt ≤ heteroAugLagrangian J C (capuTheta J C step θ₀ ζ ωt eps η (e + 2))
            (capuLambda J C step θ₀ ζ ωt eps η (e + 1))
            (capuMu J C step θ₀ ζ ωt eps η (e + 1)) /
          heteroAugLagrangian J C (capuTheta J C step θ₀ ζ ωt eps η (e + 1))
            (capuLambda J C step θ₀ ζ ωt eps η e) (capuMu J C step θ₀ ζ ωt eps η e) := by
  dsimp only [capuTriggered]
  rw [capuPrevLoss_succ, capuTriggerCond_coe, ← capuTheta_succ J C step θ₀ ζ ωt eps η (e + 1)]

/-- One-step dual update law for CAPU:
$\lambda^{e+1}_i = \lambda^e_i + \mu^e_i C_i(\theta^{e+1})$ when `capuTriggered` holds at `e`,
and $\lambda^{e+1}_i = \lambda^e_i$ otherwise. -/
theorem capuLambda_succ (e : ℕ) (i : ι) :
    capuLambda J C step θ₀ ζ ωt eps η (e + 1) i =
      @ite _ (capuTriggered J C step θ₀ ζ ωt eps η e) (Classical.propDecidable _)
        (capuLambda J C step θ₀ ζ ωt eps η e i +
          capuMu J C step θ₀ ζ ωt eps η e i * C i (capuTheta J C step θ₀ ζ ωt eps η (e + 1)))
        (capuLambda J C step θ₀ ζ ωt eps η e i) := by
  by_cases h : capuTriggered J C step θ₀ ζ ωt eps η e
  · rw [ite_eq_left h, capuTheta_succ]
    dsimp only [capuTriggered, capuPrevLoss, capuTheta, capuLambda, capuMu] at h
    dsimp only [capuLambda, capuMu, capuTheta, capuIter]
    rw [ite_eq_left h]
  · rw [ite_eq_right h]
    dsimp only [capuTriggered, capuPrevLoss, capuTheta, capuLambda, capuMu] at h
    dsimp only [capuLambda, capuIter]
    rw [ite_eq_right h]

/-- One-step adaptive penalty update law for CAPU:
$\mu^{e+1}_i = \max(\mu^e_i, \mu^{\mathrm{RMSprop}}(\eta_i, \bar{v}^{e+1}_i, \epsilon))$ when
`capuTriggered` holds at `e`, and $\mu^{e+1}_i = \mu^e_i$ otherwise. -/
theorem capuMu_succ (e : ℕ) (i : ι) :
    capuMu J C step θ₀ ζ ωt eps η (e + 1) i =
      @ite _ (capuTriggered J C step θ₀ ζ ωt eps η e) (Classical.propDecidable _)
        (max (capuMu J C step θ₀ ζ ωt eps η e i)
          (rmspropPenalty (η i) (capuV J C step θ₀ ζ ωt eps η (e + 1) i) eps))
        (capuMu J C step θ₀ ζ ωt eps η e i) := by
  by_cases h : capuTriggered J C step θ₀ ζ ωt eps η e
  · rw [ite_eq_left h, capuV_succ, capuTheta_succ]
    dsimp only [capuTriggered, capuPrevLoss, capuTheta, capuLambda, capuMu] at h
    dsimp only [capuMu, capuV, capuTheta, capuLambda, capuIter]
    rw [ite_eq_left h]
  · rw [ite_eq_right h]
    dsimp only [capuTriggered, capuPrevLoss, capuTheta, capuLambda, capuMu] at h
    dsimp only [capuMu, capuIter]
    rw [ite_eq_right h]

/-- At epoch 1 (`e = 1`), since $\mathcal{L}^0 = \infty$, the CAPU trigger does not fire and both
$\lambda^1$ and $\mu^1$ remain at their initial values `1`. -/
theorem capuIter_one_not_triggered :
    capuLambda J C step θ₀ ζ ωt eps η 1 = (fun _ ↦ 1) ∧
      capuMu J C step θ₀ ζ ωt eps η 1 = (fun _ ↦ 1) := by
  have hnt := capuTriggered_zero J C step θ₀ ζ ωt eps η
  constructor <;> ext i
  · rw [capuLambda_succ, ite_eq_right hnt, capuLambda_zero]
  · rw [capuMu_succ, ite_eq_right hnt, capuMu_zero]

/-- In CAPU, every adaptive penalty parameter is unconditionally monotone non-decreasing across
epochs (`capuMu ... e i ≤ capuMu ... (e + 1) i`). -/
theorem capuMu_monotone (i : ι) :
    Monotone (fun e ↦ capuMu J C step θ₀ ζ ωt eps η e i) := by
  refine monotone_nat_of_le_succ fun e ↦ ?_
  rw [capuMu_succ]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Every CAPU penalty parameter stays at least its initial value `1`. -/
theorem capuMu_ge_one (e : ℕ) (i : ι) :
    1 ≤ capuMu J C step θ₀ ζ ωt eps η e i := by
  simpa only [capuMu_zero] using capuMu_monotone J C step θ₀ ζ ωt eps η i (Nat.zero_le e)

/-- **Trajectory realization of AMSGrad-vs-CAPU duality** (`main.tex:337`): whenever
`ζ ∈ [0, 1]`, `0 ≤ η i`, `0 < eps`, `1 ≤ e`, and the conditional update trigger fires on every
transition from epoch `1` through `e + 1` (`capuTriggered ... (k - 1)` for
`k ∈ Finset.Icc 2 (e + 1)` — note `k = 1` never triggers since `capuPrevLoss ... 0 = ⊤`), the
CAPU penalty `μ^{e + 1}_i` equals `max 1` applied to the RMSProp penalty evaluated at the
historical minimum moving average `min_{2 ≤ k ≤ e + 1} v̄^k_i`. -/
theorem capuMu_eq_max_one_rmspropPenalty_inf' (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    {i : ι} (hη : 0 ≤ η i) (heps : 0 < eps) {e : ℕ} (he : 1 ≤ e)
    (htrig : ∀ k ∈ Finset.Icc 2 (e + 1),
      capuTriggered J C step θ₀ ζ ωt eps η (k - 1)) :
    capuMu J C step θ₀ ζ ωt eps η (e + 1) i =
      max 1 (rmspropPenalty (η i)
        ((Finset.Icc 2 (e + 1)).inf' ⟨2, Finset.left_mem_Icc.mpr (by omega)⟩
          (fun k ↦ capuV J C step θ₀ ζ ωt eps η k i)) eps) := by
  have hv_nonneg : ∀ k : ℕ, 0 ≤ capuV J C step θ₀ ζ ωt eps η k i := by
    intro k
    rw [capuV_eq_emaSeq]
    exact emaSeq_nonneg hζ0 hζ1 le_rfl _ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  induction m with
  | zero =>
    have ht1 : capuTriggered J C step θ₀ ζ ωt eps η 1 :=
      htrig 2 (Finset.left_mem_Icc.mpr (by omega))
    have hμ1 : capuMu J C step θ₀ ζ ωt eps η 1 i = 1 :=
      congrFun (capuIter_one_not_triggered J C step θ₀ ζ ωt eps η).2 i
    simp only [Nat.add_zero, Nat.reduceAdd, Finset.Icc_self, Finset.inf'_singleton]
    rw [capuMu_succ, ite_eq_left ht1, hμ1]
  | succ m ih =>
    have hstep_trig : capuTriggered J C step θ₀ ζ ωt eps η (1 + m + 1) := by
      have hmem : 1 + (m + 1) + 1 ∈ Finset.Icc 2 (1 + (m + 1) + 1) :=
        Finset.right_mem_Icc.mpr (by omega)
      have ht := htrig (1 + (m + 1) + 1) hmem
      rwa [show 1 + (m + 1) + 1 - 1 = 1 + m + 1 by omega] at ht
    have ih' := ih (by omega) (fun k hk ↦ htrig k (Finset.Icc_subset_Icc_right (by omega) hk))
    have hrew : capuMu J C step θ₀ ζ ωt eps η (1 + (m + 1) + 1) i =
        capuMu J C step θ₀ ζ ωt eps η (1 + m + 1 + 1) i := by
      rw [← Nat.add_assoc 1 m 1]
    rw [hrew, capuMu_succ, ite_eq_left hstep_trig, ih']
    have hs1 : (Finset.Icc 2 (1 + m + 1)).Nonempty :=
      ⟨2, Finset.left_mem_Icc.mpr (by omega)⟩
    have hs2 : (Finset.Icc 2 (1 + (m + 1) + 1)).Nonempty :=
      ⟨2, Finset.left_mem_Icc.mpr (by omega)⟩
    rw [← rmspropPenalty_sup'_eq_inf' _ hs1 _ (fun k _ ↦ hv_nonneg k) hη heps,
      ← rmspropPenalty_sup'_eq_inf' _ hs2 _ (fun k _ ↦ hv_nonneg k) hη heps]
    have hins : Finset.Icc 2 (1 + (m + 1) + 1) =
        insert (1 + (m + 1) + 1) (Finset.Icc 2 (1 + m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsup : (Finset.Icc 2 (1 + (m + 1) + 1)).sup' hs2
          (fun k ↦ rmspropPenalty (η i) (capuV J C step θ₀ ζ ωt eps η k i) eps) =
        max (rmspropPenalty (η i) (capuV J C step θ₀ ζ ωt eps η (1 + (m + 1) + 1) i) eps)
          ((Finset.Icc 2 (1 + m + 1)).sup' hs1
            (fun k ↦ rmspropPenalty (η i) (capuV J C step θ₀ ζ ωt eps η k i) eps)) := by
      simp only [hins]
      exact Finset.sup'_insert _ _
    rw [hsup, ← Nat.add_assoc 1 m 1, max_comm, max_left_comm]

end CAPUBasicLemmas

end CAPUAlgorithm

end Papers.arxiv_2508_15695

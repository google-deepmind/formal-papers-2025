module

/- Source paper attribution (adapted work):
Title: Network-Driven Global Stability Analysis: SVIRS Epidemic Model
Authors: Madhab Barman, Nachiketa Mishra
Source: arXiv:2503.17529 (v1), https://arxiv.org/abs/2503.17529, DOI: 10.1142/S0218339025500093
Copyright: Copyright (c) 2025 Madhab Barman, Nachiketa Mishra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2503_17529.Equilibria

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Analysis.ODE.LyapunovComparison
import Papers.arxiv_2503_17529.GreenIdentity

/-!
# Disease-Free Equilibrium Global Stability and Backward-Bifurcation Counterexample

This module formalizes Theorem 2.2(a) (`main.tex:339-344`) of Barman and Mishra
(`arXiv:2503.17529v1`) together with a compiling counterexample demonstrating that the unamended
statement (`\mathcal{R}_0 < 1` without further restriction on `\eta` or `\beta N`) fails in
general due to backward bifurcation when `\eta > 0` and `\sigma > 0`, and proves two sharp
repaired formulations:

1. **Counterexample to unamended Theorem 2.2(a)**: for the explicit parameter tuple
   `counterexampleParams` (`N = 24`, `r = 95/96`, `\mu = 1/10`, `p = 1/2`, `\beta = 111/40`,
   `\xi = 1/100`, `\eta = 1`, `\sigma = 1/10`, `\gamma = 11`, `\varepsilon = 1`) on the connected
   two-vertex weighted graph `K_2` (`counterexampleWeight`), all Table 1 constraints hold and
   `\mathcal{R}_0 = 681 / 976 < 1`, yet `(3, 10, 1, 10)` is a spatially uniform strictly positive
   endemic equilibrium, so the constant trajectory at `(3, 10, 1, 10)` solves both Eq. (1.2)
   (`main.tex:114-124`) and Eq. (2.1) (`main.tex:297-305`) with nonnegative initial data summing
   to `N` and does not converge to the disease-free equilibrium.
2. **Sharp repair 1 (`\eta = 0`, `\mathcal{R}_0 < 1`)**: using the paper's exact Lyapunov function
   `L(t) = ∑ x, ((S - S_0)^2 / (2 S_0) + (V - V_0)^2 / (2 V_0) + I)`, we prove the negative
   definiteness of the quadratic form `T(S, V)` (`B^2 - 4 A C < 0`), exponential decay of `L(t)`,
   Lyapunov stability of `\mathbf{D}`, and uniform global convergence to `(S_0, V_0, 0, 0)`.
3. **Sharp repair 2 (arbitrary `\eta \ge 0`, `\beta N < \mu + \gamma`)**: using a combined
   Lyapunov functional `Q(S, V) + λ (∑ I + α_R ∑ R)`, we prove Lyapunov stability and exponential
   global convergence to `\mathbf{D}` for arbitrary waning rate `\eta \ge 0` whenever
   `\beta N < \mu + \gamma` (covering, in particular, the `\sigma = 1` case and the Section 3
   Figure 6 parameter regime at `main.tex:560-572`).

## Main declarations

- `Papers.arxiv_2503_17529.counterexampleParams`,
  `Papers.arxiv_2503_17529.counterexampleWeight`,
  `Papers.arxiv_2503_17529.counterexample_R0_lt_one`,
  `Papers.arxiv_2503_17529.counterexample_endemic_isUniformEndemicEq`,
  `Papers.arxiv_2503_17529.counterexample_not_tendsto_dfe`.
- `Papers.arxiv_2503_17529.dfeLyapunov`,
  `Papers.arxiv_2503_17529.dfeQuadForm_discriminant_neg`,
  `Papers.arxiv_2503_17529.exists_dfeQuadForm_le`.
- `Papers.arxiv_2503_17529.dfe_exp_decay_of_eta_zero`,
  `Papers.arxiv_2503_17529.dfe_globallyAsymptoticallyStable_of_eta_zero`.
- `Papers.arxiv_2503_17529.dfe_globallyAsymptoticallyStable_of_beta_N_lt`.

## Source correspondence

- `main.tex` (Section 2, Theorem 2.2(a) and Eq. (2.6), `main.tex:339-437`).

## Formalization Notes

See `README.md#formalization-notes` for the backward-bifurcation counterexample and proof
discrepancies in Theorem 2.2(a) of `arXiv:2503.17529v1` when `\eta > 0`, as well as the implicit
`0 < μ` hypothesis used in the stability theorems.
-/

public section

open Filter Set Topology WeightedGraph

namespace Papers.arxiv_2503_17529

/-! ### 1. Counterexample to Unamended Theorem 2.2(a) when `\eta > 0` -/

/-- Explicit parameter tuple satisfying all Table 1 (`main.tex:138-161`) constraints with
`\eta > 0` and `\mathcal{R}_0 = 681 / 976 < 1` exhibiting a backward-bifurcation endemic
equilibrium `(3, 10, 1, 10)`. -/
@[expose] noncomputable def counterexampleParams : Params where
  N := 24
  r := 95 / 96
  μ := 1 / 10
  p := 1 / 2
  β := 111 / 40
  ξ := 1 / 100
  η := 1
  σ := 1 / 10
  γ := 11
  ε := 1
  N_pos := by norm_num
  r_pos := by norm_num
  r_lt_one := by norm_num
  μ_nonneg := by norm_num
  p_nonneg := by norm_num
  p_le_one := by norm_num
  β_nonneg := by norm_num
  ξ_nonneg := by norm_num
  η_nonneg := by norm_num
  σ_nonneg := by norm_num
  σ_le_one := by norm_num
  γ_nonneg := by norm_num
  ε_pos := by norm_num
  ε_le_one := by norm_num

/-- Connected two-vertex graph weight on `Fin 2` (`w 0 1 = w 1 0 = 1`). -/
@[expose] def counterexampleWeight (i j : Fin 2) : ℝ :=
  if i = j then 0 else 1

/-- `counterexampleWeight` is a valid locally summable graph weight on `Fin 2`. -/
theorem isGraphWeight_counterexampleWeight : IsGraphWeight counterexampleWeight := by
  rw [isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp [counterexampleWeight]; split_ifs <;> norm_num
  · dsimp [counterexampleWeight]; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp [counterexampleWeight]

/-- The support graph of `counterexampleWeight` on `Fin 2` is connected. -/
theorem connected_counterexampleWeight :
    (supportGraph counterexampleWeight isGraphWeight_counterexampleWeight).Connected := by
  refine ⟨fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl 0
  · refine SimpleGraph.Adj.reachable ?_
    rw [supportGraph_adj]
    simp [counterexampleWeight]
  · refine SimpleGraph.Adj.reachable ?_
    rw [supportGraph_adj]
    simp [counterexampleWeight]
  · exact SimpleGraph.Reachable.refl 1

/-- For `counterexampleParams`, `\mathcal{R}_0 = 681 / 976 < 1`. -/
theorem counterexample_R0_lt_one :
    basicReproNum counterexampleParams = 681 / 976 ∧ basicReproNum counterexampleParams < 1 := by
  have hR0 : basicReproNum counterexampleParams = 681 / 976 := by
    rw [basicReproNum_eq]
    dsimp [counterexampleParams]
    norm_num
  exact ⟨hR0, by linarith⟩

/-- `(3, 10, 1, 10)` is a spatially uniform positive endemic equilibrium for
`counterexampleParams` with `3 + 10 + 1 + 10 = 24 = N`. -/
theorem counterexample_endemic_isUniformEndemicEq :
    IsUniformEndemicEq counterexampleParams 3 10 1 10 := by
  rw [isUniformEndemicEq_def]
  dsimp [counterexampleParams]
  norm_num

/-- **Refutation of unamended Theorem 2.2(a)**: on the connected weighted graph
`(Fin 2, counterexampleWeight)`, the constant trajectory `(3, 10, 1, 10)` is a global solution of
both the full SVIRS system and the reduced system with
strictly positive initial data summing to `N = 24` and `\mathcal{R}_0 = 681 / 976 < 1`, yet it
never converges to the disease-free equilibrium `(dfeS, dfeV, 0, 0)`. -/
theorem counterexample_not_tendsto_dfe :
    let P := counterexampleParams
    let w := counterexampleWeight
    let S : Fin 2 → ℝ → ℝ := fun _ _ ↦ 3
    let V_ : Fin 2 → ℝ → ℝ := fun _ _ ↦ 10
    let I : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let R : Fin 2 → ℝ → ℝ := fun _ _ ↦ 10
    IsGraphWeight w ∧
    (supportGraph w isGraphWeight_counterexampleWeight).Connected ∧
    basicReproNum P < 1 ∧
    IsFullSolution P w S V_ I R ∧
    IsReducedSolution P w S V_ I ∧
    (∀ x, 0 ≤ S x 0 ∧ 0 ≤ V_ x 0 ∧ 0 ≤ I x 0 ∧ 0 ≤ R x 0) ∧
    (∀ x, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) ∧
    ∀ x : Fin 2, ¬ Tendsto (I x) atTop (𝓝 0) := by
  intro P w S V_ I R
  have hfull : IsFullSolution P w S V_ I R :=
    counterexample_endemic_isUniformEndemicEq.isFullSolution w
  have hinit : ∀ x : Fin 2, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N := by
    intro _; dsimp [S, V_, I, R, P, counterexampleParams]; norm_num
  have hred : IsReducedSolution P w S V_ I :=
    isReducedSolution_of_isFullSolution isGraphWeight_counterexampleWeight hfull hinit
  refine ⟨isGraphWeight_counterexampleWeight, connected_counterexampleWeight,
    counterexample_R0_lt_one.2, hfull, hred, fun _ ↦ by norm_num, hinit, fun _ hlim ↦ ?_⟩
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

/-! ### 2. Quadratic Form Analysis and Lyapunov Function for `\eta = 0` -/

section DiseaseFreeLyapunov

/-- The disease-free Lyapunov function of Theorem 2.2(a):
`L(S, V, I) = ∑ x, ((S x - S_0)^2 / (2 S_0) + (V x - V_0)^2 / (2 V_0) + I x)`. -/
@[expose] noncomputable def dfeLyapunov {V : Type*} [Fintype V] (P : Params) (S V_ I : V → ℝ) :
    ℝ :=
  ∑ x : V, ((S x - dfeS P) ^ 2 / (2 * dfeS P) + (V_ x - dfeV P) ^ 2 / (2 * dfeV P) + I x)

lemma dfeLyapunov_def {V : Type*} [Fintype V] (P : Params) (S V_ I : V → ℝ) :
    dfeLyapunov P S V_ I =
      ∑ x : V, ((S x - dfeS P) ^ 2 / (2 * dfeS P) +
        (V_ x - dfeV P) ^ 2 / (2 * dfeV P) + I x) := rfl

/-- The `(S, V)` quadratic part of the Lyapunov derivative when `\eta = 0`:
`T(u, v) = -((μ + p) / S_0) u² + (ξ / S_0 + p / V_0) u v - ((μ + ξ) / V_0) v²`. -/
@[expose] noncomputable def dfeQuadForm (P : Params) (u v : ℝ) : ℝ :=
  -((P.μ + P.p) / dfeS P) * u ^ 2 + (P.ξ / dfeS P + P.p / dfeV P) * u * v -
    ((P.μ + P.ξ) / dfeV P) * v ^ 2

/-- Strict negativity of the discriminant `B² - 4 A C < 0` in the proof of Theorem 2.2(a)
when `μ > 0` (and `\eta = 0`). -/
theorem dfeQuadForm_discriminant_neg {P : Params} (hμ : 0 < P.μ) :
    (P.ξ / dfeS P + P.p / dfeV P) ^ 2 -
      4 * ((P.μ + P.p) / dfeS P) * ((P.μ + P.ξ) / dfeV P) < 0 := by
  have hS0 := dfeS_pos hμ
  have hV0 := dfeV_pos hμ
  have hden1 : 0 < P.p + P.μ * P.r := by nlinarith [P.p_nonneg, P.r_pos]
  have hden2 : 0 < P.ξ + P.μ * (1 - P.r) := by nlinarith [P.ξ_nonneg, P.one_sub_r_pos]
  have hSV : dfeS P / dfeV P = (P.ξ + P.μ * (1 - P.r)) / (P.p + P.μ * P.r) := by
    rw [dfeS_def, dfeV_def]
    have hd : P.μ + P.p + P.ξ ≠ 0 := (denom_pos hμ).ne'
    field_simp [hd, P.N_pos.ne']
  have hp_lt : P.p / (P.p + P.μ * P.r) < 1 := by
    rw [div_lt_one hden1]; linarith [mul_pos hμ P.r_pos]
  have hμp_gt : 1 < (P.μ + P.p) / (P.p + P.μ * P.r) := by
    rw [one_lt_div hden1]; nlinarith [P.r_lt_one]
  have h1 : P.ξ + P.p * (dfeS P / dfeV P) < 2 * P.ξ + P.μ * (1 - P.r) := by
    rw [hSV]
    have hmul : P.p * ((P.ξ + P.μ * (1 - P.r)) / (P.p + P.μ * P.r)) =
        (P.p / (P.p + P.μ * P.r)) * (P.ξ + P.μ * (1 - P.r)) := by ring
    rw [hmul]
    have hprod : (P.p / (P.p + P.μ * P.r)) * (P.ξ + P.μ * (1 - P.r)) <
        1 * (P.ξ + P.μ * (1 - P.r)) := mul_lt_mul_of_pos_right hp_lt hden2
    linarith
  have h1_nn : 0 ≤ P.ξ + P.p * (dfeS P / dfeV P) := by
    have : 0 ≤ dfeS P / dfeV P := (div_pos hS0 hV0).le
    nlinarith [P.ξ_nonneg, P.p_nonneg]
  have hsq1 : (P.ξ + P.p * (dfeS P / dfeV P)) ^ 2 < (2 * P.ξ + P.μ * (1 - P.r)) ^ 2 :=
    sq_lt_sq' (by linarith) h1
  have h2 : 4 * (P.μ + P.ξ) * (P.ξ + P.μ * (1 - P.r)) <
      4 * (P.μ + P.p) * (P.μ + P.ξ) * (dfeS P / dfeV P) := by
    rw [hSV]
    have hmul : 4 * (P.μ + P.p) * (P.μ + P.ξ) *
          ((P.ξ + P.μ * (1 - P.r)) / (P.p + P.μ * P.r)) =
        ((P.μ + P.p) / (P.p + P.μ * P.r)) * (4 * (P.μ + P.ξ) * (P.ξ + P.μ * (1 - P.r))) := by
      ring
    rw [hmul]
    have hpos_r : 0 < 4 * (P.μ + P.ξ) * (P.ξ + P.μ * (1 - P.r)) := by
      have hμξ : 0 < P.μ + P.ξ := by linarith [P.ξ_nonneg]
      positivity
    simpa [one_mul] using mul_lt_mul_of_pos_right hμp_gt hpos_r
  have hcalc : (2 * P.ξ + P.μ * (1 - P.r)) ^ 2 - 4 * (P.μ + P.ξ) * (P.ξ + P.μ * (1 - P.r)) =
      P.μ ^ 2 * (1 - P.r) * ((1 - P.r) - 4) - 4 * P.ξ * P.μ := by ring
  have hneg_num : (2 * P.ξ + P.μ * (1 - P.r)) ^ 2 -
      4 * (P.μ + P.ξ) * (P.ξ + P.μ * (1 - P.r)) < 0 := by
    rw [hcalc]
    have h1r : (1 - P.r) - 4 < 0 := by linarith [P.r_pos]
    have ht1 : P.μ ^ 2 * (1 - P.r) * ((1 - P.r) - 4) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hμ) P.one_sub_r_pos) h1r
    have ht2 : 0 ≤ 4 * P.ξ * P.μ := by nlinarith [P.ξ_nonneg]
    linarith
  have hnum_lt : (P.ξ + P.p * (dfeS P / dfeV P)) ^ 2 -
      4 * (P.μ + P.p) * (P.μ + P.ξ) * (dfeS P / dfeV P) < 0 := by linarith
  have hfactor : (P.ξ / dfeS P + P.p / dfeV P) ^ 2 -
      4 * ((P.μ + P.p) / dfeS P) * ((P.μ + P.ξ) / dfeV P) =
      ((P.ξ + P.p * (dfeS P / dfeV P)) ^ 2 -
        4 * (P.μ + P.p) * (P.μ + P.ξ) * (dfeS P / dfeV P)) / (dfeS P) ^ 2 := by
    field_simp [hS0.ne', hV0.ne']
  rw [hfactor]
  exact div_neg_of_neg_of_pos hnum_lt (sq_pos_of_pos hS0)

/-- Coercive quadratic-form bound: there exists `δ > 0` depending only on `P` such that
`dfeQuadForm P u v ≤ -δ * (u² + v²)` for all `u, v : ℝ`. -/
theorem exists_dfeQuadForm_le {P : Params} (hμ : 0 < P.μ) :
    ∃ δ > 0, ∀ u v : ℝ, dfeQuadForm P u v ≤ -δ * (u ^ 2 + v ^ 2) := by
  have hS0 := dfeS_pos hμ
  have hV0 := dfeV_pos hμ
  set a : ℝ := (P.μ + P.p) / dfeS P
  set b : ℝ := P.ξ / dfeS P + P.p / dfeV P
  set c : ℝ := (P.μ + P.ξ) / dfeV P
  have ha : 0 < a := div_pos (by linarith [P.p_nonneg]) hS0
  have hc : 0 < c := div_pos (by linarith [P.ξ_nonneg]) hV0
  have hdisc : b ^ 2 - 4 * a * c < 0 := dfeQuadForm_discriminant_neg hμ
  set δ : ℝ := (4 * a * c - b ^ 2) / (4 * (a + c))
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have ha_sub : 0 < a - δ := by
    dsimp [δ]
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith [sq_pos_of_pos ha]
  refine ⟨δ, hδ, fun u v ↦ ?_⟩
  have hsq : 0 ≤ (a - δ) * (u - b / (2 * (a - δ)) * v) ^ 2 +
      ((a - δ) * (c - δ) - b ^ 2 / 4) / (a - δ) * v ^ 2 := by
    have hdet : (a - δ) * (c - δ) - b ^ 2 / 4 = δ ^ 2 := by
      dsimp [δ]; field_simp [(show a + c ≠ 0 by positivity)]; ring
    rw [hdet]
    positivity
  have hid : (a - δ) * u ^ 2 - b * u * v + (c - δ) * v ^ 2 =
      (a - δ) * (u - b / (2 * (a - δ)) * v) ^ 2 +
        ((a - δ) * (c - δ) - b ^ 2 / 4) / (a - δ) * v ^ 2 := by
    field_simp [ha_sub.ne']; ring
  have hnn : 0 ≤ (a - δ) * u ^ 2 - b * u * v + (c - δ) * v ^ 2 := hid ▸ hsq
  change -a * u ^ 2 + b * u * v - c * v ^ 2 ≤ -δ * (u ^ 2 + v ^ 2)
  linarith

/-! ### 3. Sharp Repair 1: Global Exponential Stability of DFE (`\eta = 0`, `\mathcal{R}_0 < 1`) -/

section DfeEtaZero

variable {V : Type*} [Fintype V]

/-- Derivative bound for `dfeLyapunov` along any nonnegative reduced solution when `\eta = 0` and
`\mathcal{R}_0 < 1`: `L'(t) ≤ -κ * L(t)` for an explicit `κ > 0` depending only on `P`. -/
theorem dfeLyapunov_deriv_le_of_eta_zero {P : Params} (hμ : 0 < P.μ) (hη : P.η = 0)
    (hR0 : basicReproNum P < 1) {w : V → V → ℝ} (hw : IsGraphWeight w)
    {S V_ I : V → ℝ → ℝ} (hred : IsReducedSolution P w S V_ I)
    (hS0 : ∀ x : V, 0 ≤ S x 0) (hV0 : ∀ x : V, 0 ≤ V_ x 0) (hI0 : ∀ x : V, 0 ≤ I x 0)
    (hsum0 : ∀ x : V, S x 0 + V_ x 0 + I x 0 ≤ P.N) :
    ∃ κ > 0, ∀ t ≥ 0, ∃ d : ℝ,
      HasDerivAt (fun s ↦ dfeLyapunov P (fun x ↦ S x s) (fun x ↦ V_ x s) (fun x ↦ I x s)) d t ∧
      d ≤ -κ * dfeLyapunov P (fun x ↦ S x t) (fun x ↦ V_ x t) (fun x ↦ I x t) := by
  have hS0_pos := dfeS_pos hμ
  have hV0_pos := dfeV_pos hμ
  have hμγ : 0 < P.μ + P.γ := by linarith [P.γ_nonneg]
  have hIcoeff : 0 < (P.μ + P.γ) - P.β * (dfeS P + P.σ * dfeV P) := by
    have := (div_lt_one hμγ).mp (by simpa [basicReproNum_def] using hR0)
    linarith
  obtain ⟨δ, hδ, hquad⟩ := exists_dfeQuadForm_le hμ
  set κ : ℝ := min (2 * dfeS P * δ) (min (2 * dfeV P * δ)
    ((P.μ + P.γ) - P.β * (dfeS P + P.σ * dfeV P)))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) hIcoeff)
  have hnn := nonneg_and_sum_le_of_isReducedSolution hw hred hS0 hV0 hI0 hsum0
  obtain ⟨hdfe1, hdfe2⟩ := dfe_solves_eqs hμ
  refine ⟨κ, hκ, fun t ht ↦ ?_⟩
  let d : ℝ := ∑ x : V,
    (((S x t - dfeS P) / dfeS P) *
        reducedRhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
     ((V_ x t - dfeV P) / dfeV P) *
        rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
     rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x)
  have hd : HasDerivAt (fun s ↦ dfeLyapunov P (fun x ↦ S x s) (fun x ↦ V_ x s) (fun x ↦ I x s))
      d t := by
    change HasDerivAt (fun s ↦ ∑ x : V,
      ((S x s - dfeS P) ^ 2 / (2 * dfeS P) + (V_ x s - dfeV P) ^ 2 / (2 * dfeV P) + I x s)) d t
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    obtain ⟨hS, hV, hI⟩ := hred t ht x
    have hS_sq : HasDerivAt (fun s ↦ (S x s - dfeS P) ^ 2 / (2 * dfeS P))
        (((S x t - dfeS P) / dfeS P) *
          reducedRhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t := by
      have hp := ((hS.sub_const (dfeS P)).pow 2).div_const (2 * dfeS P)
      convert hp using 1
      field_simp [hS0_pos.ne']; ring
    have hV_sq : HasDerivAt (fun s ↦ (V_ x s - dfeV P) ^ 2 / (2 * dfeV P))
        (((V_ x t - dfeV P) / dfeV P) *
          rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t := by
      have hp := ((hV.sub_const (dfeV P)).pow 2).div_const (2 * dfeV P)
      convert hp using 1
      field_simp [hV0_pos.ne']; ring
    exact (hS_sq.add hV_sq).add hI
  refine ⟨d, hd, ?_⟩
  -- Split `d` into diffusion part (≤ 0 by Green's identity) and local reaction part.
  have hlapS : ∑ x : V, ((S x t - dfeS P) / dfeS P) *
      (P.ε * graphLaplacian w (fun y ↦ S y t) x) ≤ 0 :=
    sum_sub_div_mul_graphLaplacian_nonpos hw hS0_pos P.ε_nonneg _
  have hlapV : ∑ x : V, ((V_ x t - dfeV P) / dfeV P) *
      (P.ε * graphLaplacian w (fun y ↦ V_ y t) x) ≤ 0 :=
    sum_sub_div_mul_graphLaplacian_nonpos hw hV0_pos P.ε_nonneg _
  have hlapI : ∑ x : V, P.ε * graphLaplacian w (fun y ↦ I y t) x = 0 := by
    rw [← Finset.mul_sum, sum_graphLaplacian_zero hw.symm, mul_zero]
  have hnode : ∀ x : V,
      ((S x t - dfeS P) / dfeS P) *
          (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x t - P.β * S x t * I x t + P.ξ * V_ x t +
            P.η * (P.N - S x t - V_ x t - I x t)) +
      ((V_ x t - dfeV P) / dfeV P) *
          (P.μ * P.r * P.N + P.p * S x t - P.β * P.σ * V_ x t * I x t - (P.μ + P.ξ) * V_ x t) +
      (P.β * S x t * I x t + P.β * P.σ * V_ x t * I x t - (P.μ + P.γ) * I x t) ≤
      -κ * ((S x t - dfeS P) ^ 2 / (2 * dfeS P) + (V_ x t - dfeV P) ^ 2 / (2 * dfeV P) +
        I x t) := by
    intro x
    obtain ⟨_, _, hInn, _⟩ := hnn t ht x
    set u := S x t - dfeS P
    set v := V_ x t - dfeV P
    have hS_eq : S x t = u + dfeS P := by dsimp [u]; ring
    have hV_eq : V_ x t = v + dfeV P := by dsimp [v]; ring
    have halg :
        (u / dfeS P) * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * (u + dfeS P) -
            P.β * (u + dfeS P) * I x t + P.ξ * (v + dfeV P) +
            P.η * (P.N - (u + dfeS P) - (v + dfeV P) - I x t)) +
        (v / dfeV P) * (P.μ * P.r * P.N + P.p * (u + dfeS P) -
            P.β * P.σ * (v + dfeV P) * I x t - (P.μ + P.ξ) * (v + dfeV P)) +
        (P.β * (u + dfeS P) * I x t + P.β * P.σ * (v + dfeV P) * I x t -
            (P.μ + P.γ) * I x t) =
        dfeQuadForm P u v - (P.β / dfeS P) * u ^ 2 * I x t -
          (P.β * P.σ / dfeV P) * v ^ 2 * I x t -
          ((P.μ + P.γ) - P.β * (dfeS P + P.σ * dfeV P)) * I x t := by
      rw [hη, dfeQuadForm]
      have h1 : P.μ * (1 - P.r) * P.N = (P.μ + P.p) * dfeS P - P.ξ * dfeV P := by linarith
      have h2 : P.μ * P.r * P.N = -P.p * dfeS P + (P.μ + P.ξ) * dfeV P := by linarith
      rw [h1, h2]
      field_simp [hS0_pos.ne', hV0_pos.ne']
      ring
    rw [← hS_eq, ← hV_eq] at halg
    have h1 : dfeQuadForm P u v ≤ -δ * (u ^ 2 + v ^ 2) := hquad u v
    have h2 : 0 ≤ (P.β / dfeS P) * u ^ 2 * I x t :=
      mul_nonneg (mul_nonneg (div_nonneg P.β_nonneg hS0_pos.le) (sq_nonneg u)) hInn
    have h3 : 0 ≤ (P.β * P.σ / dfeV P) * v ^ 2 * I x t :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg P.β_nonneg P.σ_nonneg) hV0_pos.le)
        (sq_nonneg v)) hInn
    have hκS : κ / (2 * dfeS P) ≤ δ := by
      have hle : κ ≤ 2 * dfeS P * δ := min_le_left _ _
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hκV : κ / (2 * dfeV P) ≤ δ := by
      have hle : κ ≤ 2 * dfeV P * δ := (min_le_right _ _).trans (min_le_left _ _)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hκI : κ ≤ (P.μ + P.γ) - P.β * (dfeS P + P.σ * dfeV P) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hcmp1 : κ * (u ^ 2 / (2 * dfeS P)) ≤ δ * u ^ 2 := by
      have : κ * (u ^ 2 / (2 * dfeS P)) = (κ / (2 * dfeS P)) * u ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hκS (sq_nonneg u)
    have hcmp2 : κ * (v ^ 2 / (2 * dfeV P)) ≤ δ * v ^ 2 := by
      have : κ * (v ^ 2 / (2 * dfeV P)) = (κ / (2 * dfeV P)) * v ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hκV (sq_nonneg v)
    have hcmp3 : κ * I x t ≤ ((P.μ + P.γ) - P.β * (dfeS P + P.σ * dfeV P)) * I x t :=
      mul_le_mul_of_nonneg_right hκI hInn
    change (u / dfeS P) * _ + (v / dfeV P) * _ + _ ≤
      -κ * (u ^ 2 / (2 * dfeS P) + v ^ 2 / (2 * dfeV P) + I x t)
    linarith [halg, h1, h2, h3, hcmp1, hcmp2, hcmp3]
  have hd_split : d =
      (∑ x : V, ((S x t - dfeS P) / dfeS P) * (P.ε * graphLaplacian w (fun y ↦ S y t) x)) +
      (∑ x : V, ((V_ x t - dfeV P) / dfeV P) * (P.ε * graphLaplacian w (fun y ↦ V_ y t) x)) +
      (∑ x : V, P.ε * graphLaplacian w (fun y ↦ I y t) x) +
      ∑ x : V,
        (((S x t - dfeS P) / dfeS P) *
            (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x t - P.β * S x t * I x t + P.ξ * V_ x t +
              P.η * (P.N - S x t - V_ x t - I x t)) +
         ((V_ x t - dfeV P) / dfeV P) *
            (P.μ * P.r * P.N + P.p * S x t - P.β * P.σ * V_ x t * I x t - (P.μ + P.ξ) * V_ x t) +
         (P.β * S x t * I x t + P.β * P.σ * V_ x t * I x t - (P.μ + P.γ) * I x t)) := by
    dsimp only [d]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) fun x _ ↦ ?_
    rw [reducedRhsS_def, rhsV_def, rhsI_def]
    simp only [graphLaplacian_apply]
    ring
  rw [hd_split, hlapI, add_zero]
  have hsum_node := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hnode x
  rw [dfeLyapunov_def, Finset.mul_sum]
  have : -κ * ∑ x : V, ((S x t - dfeS P) ^ 2 / (2 * dfeS P) +
      (V_ x t - dfeV P) ^ 2 / (2 * dfeV P) + I x t) =
      ∑ x : V, -κ * ((S x t - dfeS P) ^ 2 / (2 * dfeS P) +
        (V_ x t - dfeV P) ^ 2 / (2 * dfeV P) + I x t) := by
    rw [Finset.mul_sum]
  linarith

/-- **Exponential decay of the disease-free Lyapunov function** (`\eta = 0`, `\mathcal{R}_0 < 1`):
`L(t) ≤ L(0) * exp(-κ * t)` for all `t ≥ 0`. -/
theorem dfe_exp_decay_of_eta_zero {P : Params} (hμ : 0 < P.μ) (hη : P.η = 0)
    (hR0 : basicReproNum P < 1) {w : V → V → ℝ} (hw : IsGraphWeight w)
    {S V_ I : V → ℝ → ℝ} (hred : IsReducedSolution P w S V_ I)
    (hS0 : ∀ x : V, 0 ≤ S x 0) (hV0 : ∀ x : V, 0 ≤ V_ x 0) (hI0 : ∀ x : V, 0 ≤ I x 0)
    (hsum0 : ∀ x : V, S x 0 + V_ x 0 + I x 0 ≤ P.N) :
    ∃ κ > 0, ∀ t ≥ 0,
      dfeLyapunov P (fun x ↦ S x t) (fun x ↦ V_ x t) (fun x ↦ I x t) ≤
        dfeLyapunov P (fun x ↦ S x 0) (fun x ↦ V_ x 0) (fun x ↦ I x 0) * Real.exp (-κ * t) := by
  obtain ⟨κ, hκ, hderiv⟩ :=
    dfeLyapunov_deriv_le_of_eta_zero hμ hη hR0 hw hred hS0 hV0 hI0 hsum0
  let L : ℝ → ℝ := fun s ↦ dfeLyapunov P (fun x ↦ S x s) (fun x ↦ V_ x s) (fun x ↦ I x s)
  choose L' hLd hLle using fun s (hs : 0 ≤ s) ↦ hderiv s hs
  have hL_cont : ContinuousOn L (Ici 0) := fun s hs ↦
    (hLd s hs).continuousAt.continuousWithinAt
  refine ⟨κ, hκ, fun t ht ↦ ?_⟩
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := L) (V' := fun s ↦ if hs : 0 ≤ s then L' s hs else 0) (a := 0) (lam := κ)
    hL_cont
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := mem_Ici.mp hs
      have hd := (hLd s hs0).hasDerivWithinAt (s := Ici s)
      convert hd using 1
      simp [hs0])
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := mem_Ici.mp hs
      simp only [hs0, ↓reduceDIte]
      exact hLle s hs0)
    ht
  simpa [L] using hgr

/-- **Theorem 2.2(a) repaired (`\eta = 0`, `\mathcal{R}_0 < 1`)**: when `\eta = 0` and
`\mathcal{R}_0 < 1`, the disease-free equilibrium `\mathbf{D} = (S_0, V_0, 0, 0)` is both
Lyapunov stable in the nonnegative feasible region and globally uniformly attractive: every
nonnegative solution `(S, V, I, R)` with `S + V + I + R = N` converges exponentially (and
uniformly in `x ∈ V`) to `(S_0, V_0, 0, 0)` as `t → +∞`. -/
theorem dfe_globallyAsymptoticallyStable_of_eta_zero {P : Params} (hμ : 0 < P.μ) (hη : P.η = 0)
    (hR0 : basicReproNum P < 1) {w : V → V → ℝ} (hw : IsGraphWeight w) :
    -- (i) Uniform Lyapunov stability of DFE in the feasible region
    (∀ ε > 0, ∃ δ > 0, ∀ S V_ I R : V → ℝ → ℝ,
      IsFullSolution P w S V_ I R →
      (∀ x, 0 ≤ S x 0 ∧ 0 ≤ V_ x 0 ∧ 0 ≤ I x 0 ∧ 0 ≤ R x 0) →
      (∀ x, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) →
      (∀ x, |S x 0 - dfeS P| < δ ∧ |V_ x 0 - dfeV P| < δ ∧ |I x 0| < δ) →
      ∀ t ≥ 0, ∀ x : V,
        |S x t - dfeS P| < ε ∧ |V_ x t - dfeV P| < ε ∧ |I x t| < ε ∧ |R x t| < 3 * ε) ∧
    -- (ii) Uniform global exponential attractivity
    (∀ S V_ I R : V → ℝ → ℝ,
      IsFullSolution P w S V_ I R →
      (∀ x, 0 ≤ S x 0 ∧ 0 ≤ V_ x 0 ∧ 0 ≤ I x 0 ∧ 0 ≤ R x 0) →
      (∀ x, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) →
      ∀ x : V,
        Tendsto (S x) atTop (𝓝 (dfeS P)) ∧
        Tendsto (V_ x) atTop (𝓝 (dfeV P)) ∧
        Tendsto (I x) atTop (𝓝 0) ∧
        Tendsto (R x) atTop (𝓝 0)) := by
  have hS0_pos := dfeS_pos hμ
  have hV0_pos := dfeV_pos hμ
  have hSV_sum := dfeS_add_dfeV hμ
  have hL_node_le : ∀ {S V_ I : V → ℝ} (hInn : ∀ x, 0 ≤ I x) (x : V),
      (S x - dfeS P) ^ 2 / (2 * dfeS P) ≤ dfeLyapunov P S V_ I ∧
      (V_ x - dfeV P) ^ 2 / (2 * dfeV P) ≤ dfeLyapunov P S V_ I ∧
      I x ≤ dfeLyapunov P S V_ I := by
    intro S V_ I hInn x
    have hterm_nn : ∀ y : V, 0 ≤ (S y - dfeS P) ^ 2 / (2 * dfeS P) +
        (V_ y - dfeV P) ^ 2 / (2 * dfeV P) + I y := fun y ↦ by
      have h1 : 0 ≤ (S y - dfeS P) ^ 2 / (2 * dfeS P) := by positivity
      have h2 : 0 ≤ (V_ y - dfeV P) ^ 2 / (2 * dfeV P) := by positivity
      linarith [hInn y]
    have hx_le := Finset.single_le_sum (fun y _ ↦ hterm_nn y) (Finset.mem_univ x)
    have h1 : 0 ≤ (S x - dfeS P) ^ 2 / (2 * dfeS P) := by positivity
    have h2 : 0 ≤ (V_ x - dfeV P) ^ 2 / (2 * dfeV P) := by positivity
    have h3 : 0 ≤ I x := hInn x
    rw [dfeLyapunov_def]
    refine ⟨by linarith, by linarith, by linarith⟩
  constructor
  · intro ε hε
    by_cases hV_empty : IsEmpty V
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ x ↦ (hV_empty.false x).elim⟩
    · rw [not_isEmpty_iff] at hV_empty
      have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      -- Bound `L(0)` below `min (ε² / (2 S_0)) (min (ε² / (2 V_0)) ε)`.
      set B : ℝ := min (ε ^ 2 / (2 * dfeS P)) (min (ε ^ 2 / (2 * dfeV P)) ε)
      have hB : 0 < B := lt_min (by positivity) (lt_min (by positivity) hε)
      set δ : ℝ := min (Real.sqrt (2 * dfeS P * (B / (3 * Fintype.card V))))
        (min (Real.sqrt (2 * dfeV P * (B / (3 * Fintype.card V)))) (B / (3 * Fintype.card V)))
      have hδ : 0 < δ := lt_min (Real.sqrt_pos.mpr (by positivity))
        (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity))
      refine ⟨δ, hδ, fun S V_ I R hsol h0 hinit hclose t ht x ↦ ?_⟩
      have hred := isReducedSolution_of_isFullSolution hw hsol hinit
      have hS0 := fun y ↦ (h0 y).1
      have hV0 := fun y ↦ (h0 y).2.1
      have hI0 := fun y ↦ (h0 y).2.2.1
      have hsum0 : ∀ y : V, S y 0 + V_ y 0 + I y 0 ≤ P.N := fun y ↦ by
        linarith [hinit y, (h0 y).2.2.2]
      obtain ⟨κ, hκ, hdecay⟩ :=
        dfe_exp_decay_of_eta_zero hμ hη hR0 hw hred hS0 hV0 hI0 hsum0
      have hLt_le_L0 : dfeLyapunov P (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) ≤
          dfeLyapunov P (fun y ↦ S y 0) (fun y ↦ V_ y 0) (fun y ↦ I y 0) :=
        (hdecay t ht).trans (mul_le_of_le_one_right
          (Finset.sum_nonneg fun y _ ↦ by
            have : 0 ≤ I y 0 := hI0 y
            positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith)))
      have hL0_lt : dfeLyapunov P (fun y ↦ S y 0) (fun y ↦ V_ y 0) (fun y ↦ I y 0) < B := by
        have hnode0 : ∀ y : V,
            (S y 0 - dfeS P) ^ 2 / (2 * dfeS P) +
            (V_ y 0 - dfeV P) ^ 2 / (2 * dfeV P) + I y 0 < B / Fintype.card V := by
          intro y
          obtain ⟨hcS, hcV, hcI⟩ := hclose y
          have hcS' : |S y 0 - dfeS P| < Real.sqrt (2 * dfeS P * (B / (3 * Fintype.card V))) :=
            hcS.trans_le (min_le_left _ _)
          have hcV' : |V_ y 0 - dfeV P| < Real.sqrt (2 * dfeV P * (B / (3 * Fintype.card V))) :=
            hcV.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have hcI' : I y 0 < B / (3 * Fintype.card V) :=
            (le_abs_self (I y 0) |>.trans_lt hcI).trans_le
              ((min_le_right _ _).trans (min_le_right _ _))
          have hs1 : (S y 0 - dfeS P) ^ 2 / (2 * dfeS P) < B / (3 * Fintype.card V) := by
            rw [div_lt_iff₀ (by positivity), mul_comm]
            calc (S y 0 - dfeS P) ^ 2 = |S y 0 - dfeS P| ^ 2 := (sq_abs _).symm
              _ < (Real.sqrt (2 * dfeS P * (B / (3 * Fintype.card V)))) ^ 2 :=
                  sq_lt_sq' (by linarith [abs_nonneg (S y 0 - dfeS P)]) hcS'
              _ = 2 * dfeS P * (B / (3 * Fintype.card V)) := Real.sq_sqrt (by positivity)
          have hs2 : (V_ y 0 - dfeV P) ^ 2 / (2 * dfeV P) < B / (3 * Fintype.card V) := by
            rw [div_lt_iff₀ (by positivity), mul_comm]
            calc (V_ y 0 - dfeV P) ^ 2 = |V_ y 0 - dfeV P| ^ 2 := (sq_abs _).symm
              _ < (Real.sqrt (2 * dfeV P * (B / (3 * Fintype.card V)))) ^ 2 :=
                  sq_lt_sq' (by linarith [abs_nonneg (V_ y 0 - dfeV P)]) hcV'
              _ = 2 * dfeV P * (B / (3 * Fintype.card V)) := Real.sq_sqrt (by positivity)
          linarith [show B / (3 * Fintype.card V) + B / (3 * Fintype.card V) +
              B / (3 * Fintype.card V) = B / Fintype.card V by ring]
        calc dfeLyapunov P (fun y ↦ S y 0) (fun y ↦ V_ y 0) (fun y ↦ I y 0)
          _ < ∑ _y : V, (B / Fintype.card V) :=
              Finset.sum_lt_sum (fun y _ ↦ (hnode0 y).le)
                ⟨hV_empty.some, Finset.mem_univ _, hnode0 hV_empty.some⟩
          _ = B := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
      have hLt_lt : dfeLyapunov P (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) < B :=
        hLt_le_L0.trans_lt hL0_lt
      have hnn := nonneg_of_isFullSolution hw hsol hS0 hV0 hI0 (fun y ↦ (h0 y).2.2.2) t ht
      obtain ⟨hS_le, hV_le, hI_le⟩ := hL_node_le (fun y ↦ (hnn y).2.2.1) x
      have hS_abs : |S x t - dfeS P| < ε := by
        have h1 : (S x t - dfeS P) ^ 2 < ε ^ 2 := by
          have := (hS_le.trans_lt hLt_lt).trans_le (min_le_left _ _)
          rw [div_lt_div_iff_of_pos_right (by positivity)] at this
          exact this
        simpa [abs_of_pos hε] using sq_lt_sq.mp h1
      have hV_abs : |V_ x t - dfeV P| < ε := by
        have h1 : (V_ x t - dfeV P) ^ 2 < ε ^ 2 := by
          have := (hV_le.trans_lt hLt_lt).trans_le ((min_le_right _ _).trans (min_le_left _ _))
          rw [div_lt_div_iff_of_pos_right (by positivity)] at this
          exact this
        simpa [abs_of_pos hε] using sq_lt_sq.mp h1
      have hI_abs : |I x t| < ε := by
        rw [abs_of_nonneg (hnn x).2.2.1]
        exact (hI_le.trans_lt hLt_lt).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hR_abs : |R x t| < 3 * ε := by
        have htot := totalPop_eq_const hw hsol hinit t ht x
        have hReq : R x t = -(S x t - dfeS P) - (V_ x t - dfeV P) - I x t := by linarith
        rw [hReq]
        calc |-(S x t - dfeS P) - (V_ x t - dfeV P) - I x t|
          _ ≤ |-(S x t - dfeS P) - (V_ x t - dfeV P)| + |I x t| := abs_sub _ _
          _ ≤ |-(S x t - dfeS P)| + |V_ x t - dfeV P| + |I x t| := by
              gcongr; exact abs_sub _ _
          _ = |S x t - dfeS P| + |V_ x t - dfeV P| + |I x t| := by rw [abs_neg]
          _ < ε + ε + ε := by linarith
          _ = 3 * ε := by ring
      exact ⟨hS_abs, hV_abs, hI_abs, hR_abs⟩
  · intro S V_ I R hsol h0 hinit x
    have hred := isReducedSolution_of_isFullSolution hw hsol hinit
    have hS0 := fun y ↦ (h0 y).1
    have hV0 := fun y ↦ (h0 y).2.1
    have hI0 := fun y ↦ (h0 y).2.2.1
    have hsum0 : ∀ y : V, S y 0 + V_ y 0 + I y 0 ≤ P.N := fun y ↦ by
      linarith [hinit y, (h0 y).2.2.2]
    obtain ⟨κ, hκ, hdecay⟩ :=
      dfe_exp_decay_of_eta_zero hμ hη hR0 hw hred hS0 hV0 hI0 hsum0
    set L0 := dfeLyapunov P (fun y ↦ S y 0) (fun y ↦ V_ y 0) (fun y ↦ I y 0)
    have hL_tendsto : Tendsto (fun t ↦ L0 * Real.exp (-κ * t)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-κ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
      simpa using hexp.const_mul L0
    have hI_lim : Tendsto (I x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL_tendsto ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (nonneg_of_isFullSolution hw hsol hS0 hV0 hI0 (fun y ↦ (h0 y).2.2.2) t ht x).2.2.1
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hnn := nonneg_of_isFullSolution hw hsol hS0 hV0 hI0 (fun y ↦ (h0 y).2.2.2) t ht
        exact ((hL_node_le (fun y ↦ (hnn y).2.2.1) x).2.2).trans (hdecay t ht)
    have hS_lim : Tendsto (S x) atTop (𝓝 (dfeS P)) := by
      rw [← tendsto_sub_nhds_zero_iff]
      have hsq_lim : Tendsto (fun t ↦ (S x t - dfeS P) ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa [mul_assoc] using hL_tendsto.const_mul (2 * dfeS P)) ?_ ?_
        · exact Eventually.of_forall fun _ ↦ sq_nonneg _
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hnn := nonneg_of_isFullSolution hw hsol hS0 hV0 hI0 (fun y ↦ (h0 y).2.2.2) t ht
          have h1 := ((hL_node_le (fun y ↦ (hnn y).2.2.1) x).1).trans (hdecay t ht)
          rw [div_le_iff₀ (by positivity)] at h1
          simpa [neg_mul, mul_assoc, mul_left_comm, mul_comm] using h1
      rw [Metric.tendsto_atTop] at hsq_lim ⊢
      intro ε hε
      obtain ⟨T, hT⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨T, fun t ht ↦ ?_⟩
      have h1 := hT t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.dist_eq, sub_zero]
      simpa [abs_of_pos hε] using sq_lt_sq.mp h1
    have hV_lim : Tendsto (V_ x) atTop (𝓝 (dfeV P)) := by
      rw [← tendsto_sub_nhds_zero_iff]
      have hsq_lim : Tendsto (fun t ↦ (V_ x t - dfeV P) ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa [mul_assoc] using hL_tendsto.const_mul (2 * dfeV P)) ?_ ?_
        · exact Eventually.of_forall fun _ ↦ sq_nonneg _
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hnn := nonneg_of_isFullSolution hw hsol hS0 hV0 hI0 (fun y ↦ (h0 y).2.2.2) t ht
          have h1 := ((hL_node_le (fun y ↦ (hnn y).2.2.1) x).2.1).trans (hdecay t ht)
          rw [div_le_iff₀ (by positivity)] at h1
          simpa [neg_mul, mul_assoc, mul_left_comm, mul_comm] using h1
      rw [Metric.tendsto_atTop] at hsq_lim ⊢
      intro ε hε
      obtain ⟨T, hT⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨T, fun t ht ↦ ?_⟩
      have h1 := hT t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.dist_eq, sub_zero]
      simpa [abs_of_pos hε] using sq_lt_sq.mp h1
    have hR_lim : Tendsto (R x) atTop (𝓝 0) := by
      have hev : ∀ᶠ t in atTop, R x t = P.N - S x t - V_ x t - I x t := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        linarith [totalPop_eq_const hw hsol hinit t ht x]
      have hlim : Tendsto (fun t ↦ P.N - S x t - V_ x t - I x t) atTop
          (𝓝 (P.N - dfeS P - dfeV P - 0)) :=
        ((tendsto_const_nhds.sub hS_lim).sub hV_lim).sub hI_lim
      rw [show P.N - dfeS P - dfeV P - 0 = 0 by linarith] at hlim
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
    exact ⟨hS_lim, hV_lim, hI_lim, hR_lim⟩

end DfeEtaZero

/-! ### 4. Sharp Repair 2: Global Exponential Stability of DFE for Arbitrary `\eta \ge 0` when
`\beta N < \mu + \gamma` -/

section DfeBetaNLt

variable {V : Type*} [Fintype V]

/-- Combined Lyapunov functional for arbitrary `\eta \ge 0` under `\beta N < \mu + \gamma`:
`L_{max}(S, V, I, R) = ∑ x, ((S - S_0)^2 / (2 S_0) + (V - V_0)^2 / (2 V_0) + λ (I + α R))`. -/
@[expose] noncomputable def dfeFullLyapunov (P : Params) (lam α : ℝ) (S V_ I R : V → ℝ) : ℝ :=
  ∑ x : V, ((S x - dfeS P) ^ 2 / (2 * dfeS P) + (V_ x - dfeV P) ^ 2 / (2 * dfeV P) +
    lam * (I x + α * R x))

lemma dfeFullLyapunov_def (P : Params) (lam α : ℝ) (S V_ I R : V → ℝ) :
    dfeFullLyapunov P lam α S V_ I R =
      ∑ x : V, ((S x - dfeS P) ^ 2 / (2 * dfeS P) + (V_ x - dfeV P) ^ 2 / (2 * dfeV P) +
        lam * (I x + α * R x)) := rfl

private lemma young_abs_mul_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    |a| * b ≤ (δ / 2) * a ^ 2 + b ^ 2 / (2 * δ) := by
  have hsq : 0 ≤ (δ * |a| - b) ^ 2 := sq_nonneg _
  have hid : (δ * |a| - b) ^ 2 = δ ^ 2 * a ^ 2 - 2 * δ * (|a| * b) + b ^ 2 := by
    rw [sub_sq, mul_pow, sq_abs]; ring
  have h1 : 2 * δ * (|a| * b) ≤ δ ^ 2 * a ^ 2 + b ^ 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : 0 ≤ 2 * δ))
  have hL : (2 * δ)⁻¹ * (2 * δ * (|a| * b)) = |a| * b := by field_simp [hδ.ne']
  have hR : (2 * δ)⁻¹ * (δ ^ 2 * a ^ 2 + b ^ 2) = (δ / 2) * a ^ 2 + b ^ 2 / (2 * δ) := by
    field_simp [hδ.ne']
  linarith

private lemma dfeFullLyapunov_node_le {P : Params} (hμ : 0 < P.μ) {lam α : ℝ}
    (hlam : 0 ≤ lam) (hα : 0 ≤ α) {S V_ I R : V → ℝ}
    (hInn : ∀ x, 0 ≤ I x) (hRnn : ∀ x, 0 ≤ R x) (x : V) :
    (S x - dfeS P) ^ 2 / (2 * dfeS P) ≤ dfeFullLyapunov P lam α S V_ I R ∧
    (V_ x - dfeV P) ^ 2 / (2 * dfeV P) ≤ dfeFullLyapunov P lam α S V_ I R ∧
    lam * I x ≤ dfeFullLyapunov P lam α S V_ I R ∧
    (lam * α) * R x ≤ dfeFullLyapunov P lam α S V_ I R := by
  have hS0_pos := dfeS_pos hμ
  have hV0_pos := dfeV_pos hμ
  have hterm_nn : ∀ y : V, 0 ≤ (S y - dfeS P) ^ 2 / (2 * dfeS P) +
      (V_ y - dfeV P) ^ 2 / (2 * dfeV P) + lam * (I y + α * R y) := fun y ↦ by
    have h1 : 0 ≤ (S y - dfeS P) ^ 2 / (2 * dfeS P) := by positivity
    have h2 : 0 ≤ (V_ y - dfeV P) ^ 2 / (2 * dfeV P) := by positivity
    have h3 : 0 ≤ lam * (I y + α * R y) := mul_nonneg hlam (by nlinarith [hInn y, hRnn y])
    linarith
  have hx_le := Finset.single_le_sum (fun y _ ↦ hterm_nn y) (Finset.mem_univ x)
  have h1 : 0 ≤ (S x - dfeS P) ^ 2 / (2 * dfeS P) := by positivity
  have h2 : 0 ≤ (V_ x - dfeV P) ^ 2 / (2 * dfeV P) := by positivity
  have h3 : 0 ≤ lam * I x := mul_nonneg hlam (hInn x)
  have h4 : 0 ≤ lam * α * R x := mul_nonneg (mul_nonneg hlam hα) (hRnn x)
  have hsum_eq : (S x - dfeS P) ^ 2 / (2 * dfeS P) + (V_ x - dfeV P) ^ 2 / (2 * dfeV P) +
      lam * (I x + α * R x) =
      (S x - dfeS P) ^ 2 / (2 * dfeS P) + (V_ x - dfeV P) ^ 2 / (2 * dfeV P) +
        lam * I x + lam * α * R x := by ring
  rw [dfeFullLyapunov_def]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma dfeFullLyapunov_decay {P : Params} (hμ : 0 < P.μ)
    (hβN : P.β * P.N < P.μ + P.γ) {w : V → V → ℝ} (hw : IsGraphWeight w) :
    ∃ (lam α κ : ℝ), 0 < lam ∧ 0 < α ∧ 0 < κ ∧
      ∀ S V_ I R : V → ℝ → ℝ,
        IsFullSolution P w S V_ I R →
        (∀ x, 0 ≤ S x 0 ∧ 0 ≤ V_ x 0 ∧ 0 ≤ I x 0 ∧ 0 ≤ R x 0) →
        (∀ x, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) →
        ∀ t ≥ 0,
          dfeFullLyapunov P lam α (fun x ↦ S x t) (fun x ↦ V_ x t) (fun x ↦ I x t)
              (fun x ↦ R x t) ≤
            dfeFullLyapunov P lam α (fun x ↦ S x 0) (fun x ↦ V_ x 0) (fun x ↦ I x 0)
                (fun x ↦ R x 0) * Real.exp (-κ * t) := by
  have hS0_pos := dfeS_pos hμ
  have hV0_pos := dfeV_pos hμ
  obtain ⟨hdfe1, hdfe2⟩ := dfe_solves_eqs hμ
  obtain ⟨δq, hδq, hquad⟩ := exists_dfeQuadForm_le hμ
  set gap : ℝ := (P.μ + P.γ) - P.β * P.N
  have hgap : 0 < gap := sub_pos.mpr hβN
  set α : ℝ := gap / (2 * (P.γ + 1))
  have hα : 0 < α := div_pos hgap (by linarith [P.γ_nonneg])
  have hαγ : α * P.γ ≤ gap / 2 := by
    dsimp [α]
    have h1 : P.γ / (P.γ + 1) ≤ 1 := (div_le_one (by linarith [P.γ_nonneg])).mpr (by linarith)
    have h2 : gap / (2 * (P.γ + 1)) * P.γ = (gap / 2) * (P.γ / (P.γ + 1)) := by
      have hγ1 : P.γ + 1 ≠ 0 := by linarith [P.γ_nonneg]
      field_simp [hγ1]
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ gap / 2)]
  set cW : ℝ := min (gap / 2) (P.μ + P.η)
  have hcW : 0 < cW := lt_min (by positivity) (by linarith [P.η_nonneg])
  set C_S : ℝ := P.β * P.N + P.η
  set C_V : ℝ := P.β * P.σ * P.N
  set M_cross : ℝ :=
    ((C_S / dfeS P) ^ 2 / (2 * δq) + (C_V / dfeV P) ^ 2 / (2 * δq)) * (P.N * (1 + α⁻¹))
  have hM_cross_nn : 0 ≤ M_cross := by
    dsimp [M_cross]
    have hCS_nn : 0 ≤ C_S := by dsimp [C_S]; positivity [P.β_nonneg, P.N_nonneg, P.η_nonneg]
    have hCV_nn : 0 ≤ C_V := by
      dsimp [C_V]; exact mul_nonneg (mul_nonneg P.β_nonneg P.σ_nonneg) P.N_nonneg
    have h1 : 0 ≤ (C_S / dfeS P) ^ 2 / (2 * δq) := by positivity
    have h2 : 0 ≤ (C_V / dfeV P) ^ 2 / (2 * δq) := by positivity
    have h3 : 0 ≤ P.N * (1 + α⁻¹) := mul_nonneg P.N_nonneg (by positivity)
    exact mul_nonneg (add_nonneg h1 h2) h3
  set lam : ℝ := (M_cross + 1) / (cW / 2)
  have hlam : 0 < lam := div_pos (by linarith) (by positivity)
  set κ : ℝ := min (dfeS P * δq) (min (dfeV P * δq) (cW / 2))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨lam, α, κ, hlam, hα, hκ, fun S V_ I R hsol h0 hinit t ht ↦ ?_⟩
  have hS0 := fun x ↦ (h0 x).1
  have hV0 := fun x ↦ (h0 x).2.1
  have hI0 := fun x ↦ (h0 x).2.2.1
  have hR0 := fun x ↦ (h0 x).2.2.2
  have hnn := nonneg_of_isFullSolution hw hsol hS0 hV0 hI0 hR0
  have hbd := le_totalPop_of_isFullSolution hw hsol hS0 hV0 hI0 hR0 hinit
  let L : ℝ → ℝ := fun s ↦ dfeFullLyapunov P lam α (fun x ↦ S x s) (fun x ↦ V_ x s)
    (fun x ↦ I x s) (fun x ↦ R x s)
  let L' : ℝ → ℝ := fun s ↦ ∑ x : V,
    (((S x s - dfeS P) / dfeS P) * rhsS P w (fun y ↦ S y s) (fun y ↦ V_ y s)
        (fun y ↦ I y s) (fun y ↦ R y s) x +
     ((V_ x s - dfeV P) / dfeV P) * rhsV P w (fun y ↦ S y s) (fun y ↦ V_ y s)
        (fun y ↦ I y s) x +
     lam * (rhsI P w (fun y ↦ S y s) (fun y ↦ V_ y s) (fun y ↦ I y s) x +
       α * rhsR P w (fun y ↦ I y s) (fun y ↦ R y s) x))
  have hLd : ∀ s ≥ 0, HasDerivAt L (L' s) s := fun s hs ↦ by
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    obtain ⟨hS, hV, hI, hR⟩ := hsol s hs x
    have hS_sq : HasDerivAt (fun r ↦ (S x r - dfeS P) ^ 2 / (2 * dfeS P))
        (((S x s - dfeS P) / dfeS P) * rhsS P w (fun y ↦ S y s) (fun y ↦ V_ y s)
            (fun y ↦ I y s) (fun y ↦ R y s) x) s := by
      have hp := ((hS.sub_const (dfeS P)).pow 2).div_const (2 * dfeS P)
      convert hp using 1; field_simp [hS0_pos.ne']; ring
    have hV_sq : HasDerivAt (fun r ↦ (V_ x r - dfeV P) ^ 2 / (2 * dfeV P))
        (((V_ x s - dfeV P) / dfeV P) * rhsV P w (fun y ↦ S y s) (fun y ↦ V_ y s)
            (fun y ↦ I y s) x) s := by
      have hp := ((hV.sub_const (dfeV P)).pow 2).div_const (2 * dfeV P)
      convert hp using 1; field_simp [hV0_pos.ne']; ring
    exact (hS_sq.add hV_sq).add ((hI.add (hR.const_mul α)).const_mul lam)
  have hLle : ∀ s ≥ 0, L' s ≤ -κ * L s := fun s hs ↦ by
    have hlapS : ∑ x : V, ((S x s - dfeS P) / dfeS P) *
        (P.ε * graphLaplacian w (fun y ↦ S y s) x) ≤ 0 :=
      sum_sub_div_mul_graphLaplacian_nonpos hw hS0_pos P.ε_nonneg _
    have hlapV : ∑ x : V, ((V_ x s - dfeV P) / dfeV P) *
        (P.ε * graphLaplacian w (fun y ↦ V_ y s) x) ≤ 0 :=
      sum_sub_div_mul_graphLaplacian_nonpos hw hV0_pos P.ε_nonneg _
    have hlapI : ∑ x : V, lam * (P.ε * graphLaplacian w (fun y ↦ I y s) x) = 0 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_graphLaplacian_zero hw.symm, mul_zero, mul_zero]
    have hlapR : ∑ x : V, lam * α * (P.ε * graphLaplacian w (fun y ↦ R y s) x) = 0 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_graphLaplacian_zero hw.symm, mul_zero, mul_zero]
    have hnode : ∀ x : V,
        ((S x s - dfeS P) / dfeS P) *
            (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x s - P.β * S x s * I x s +
              P.ξ * V_ x s + P.η * R x s) +
        ((V_ x s - dfeV P) / dfeV P) *
            (P.μ * P.r * P.N + P.p * S x s - P.β * P.σ * V_ x s * I x s -
              (P.μ + P.ξ) * V_ x s) +
        lam * ((P.β * S x s * I x s + P.β * P.σ * V_ x s * I x s - (P.μ + P.γ) * I x s) +
          α * (P.γ * I x s - (P.μ + P.η) * R x s)) ≤
        -κ * ((S x s - dfeS P) ^ 2 / (2 * dfeS P) + (V_ x s - dfeV P) ^ 2 / (2 * dfeV P) +
          lam * (I x s + α * R x s)) := by
      intro x
      obtain ⟨hSnn, hVnn, hInn, hRnn⟩ := hnn s hs x
      obtain ⟨hSN, hVN, hIN, hRN⟩ := hbd s hs x
      set u := S x s - dfeS P
      set v := V_ x s - dfeV P
      have hS_eq : S x s = u + dfeS P := by dsimp [u]; ring
      have hV_eq : V_ x s = v + dfeV P := by dsimp [v]; ring
      have hSV_alg :
          (u / dfeS P) * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * (u + dfeS P) +
              P.ξ * (v + dfeV P)) +
          (v / dfeV P) * (P.μ * P.r * P.N + P.p * (u + dfeS P) -
              (P.μ + P.ξ) * (v + dfeV P)) =
          dfeQuadForm P u v := by
        have h1 : P.μ * (1 - P.r) * P.N = (P.μ + P.p) * dfeS P - P.ξ * dfeV P := by linarith
        have h2 : P.μ * P.r * P.N = -P.p * dfeS P + (P.μ + P.ξ) * dfeV P := by linarith
        rw [h1, h2, dfeQuadForm]
        field_simp [hS0_pos.ne', hV0_pos.ne']; ring
      have hquad_u := hquad u v
      have hIR_le_N : I x s + R x s ≤ P.N := by
        linarith [totalPop_eq_const hw hsol hinit s hs x]
      have hcrossS : (u / dfeS P) * (-P.β * S x s * I x s + P.η * R x s) ≤
          (δq / 2) * u ^ 2 + (C_S / dfeS P) ^ 2 / (2 * δq) * (I x s + R x s) ^ 2 := by
        have hβSI_nn : 0 ≤ P.β * S x s * I x s :=
          mul_nonneg (mul_nonneg P.β_nonneg hSnn) hInn
        have hβSI_le : P.β * S x s * I x s ≤ P.β * P.N * I x s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSN P.β_nonneg) hInn
        have hηR_nn : 0 ≤ P.η * R x s := mul_nonneg P.η_nonneg hRnn
        have hmag : |-P.β * S x s * I x s + P.η * R x s| ≤ C_S * (I x s + R x s) := by
          have hβN_I_nn : 0 ≤ P.β * P.N * I x s :=
            mul_nonneg (mul_nonneg P.β_nonneg P.N_nonneg) hInn
          have hβN_R_nn : 0 ≤ P.β * P.N * R x s :=
            mul_nonneg (mul_nonneg P.β_nonneg P.N_nonneg) hRnn
          have hηI_nn : 0 ≤ P.η * I x s := mul_nonneg P.η_nonneg hInn
          have hup : -P.β * S x s * I x s + P.η * R x s ≤ C_S * (I x s + R x s) := by
            dsimp [C_S]; linarith
          have hlo : -(C_S * (I x s + R x s)) ≤ -P.β * S x s * I x s + P.η * R x s := by
            dsimp [C_S]; linarith
          exact abs_le.mpr ⟨hlo, hup⟩
        have hmul_le : (u / dfeS P) * (-P.β * S x s * I x s + P.η * R x s) ≤
            |u| * (C_S / dfeS P * (I x s + R x s)) := by
          calc (u / dfeS P) * (-P.β * S x s * I x s + P.η * R x s)
            _ ≤ |(u / dfeS P) * (-P.β * S x s * I x s + P.η * R x s)| := le_abs_self _
            _ = |u| / dfeS P * |-P.β * S x s * I x s + P.η * R x s| := by
                rw [abs_mul, abs_div, abs_of_pos hS0_pos]
            _ ≤ |u| / dfeS P * (C_S * (I x s + R x s)) :=
                mul_le_mul_of_nonneg_left hmag (div_nonneg (abs_nonneg u) hS0_pos.le)
            _ = |u| * (C_S / dfeS P * (I x s + R x s)) := by ring
        have hy := young_abs_mul_le hδq u (C_S / dfeS P * (I x s + R x s))
        have hsq_eq : (C_S / dfeS P * (I x s + R x s)) ^ 2 / (2 * δq) =
            (C_S / dfeS P) ^ 2 / (2 * δq) * (I x s + R x s) ^ 2 := by ring
        linarith
      have hcrossV : (v / dfeV P) * (-P.β * P.σ * V_ x s * I x s) ≤
          (δq / 2) * v ^ 2 + (C_V / dfeV P) ^ 2 / (2 * δq) * (I x s + R x s) ^ 2 := by
        have hβσ : 0 ≤ P.β * P.σ := mul_nonneg P.β_nonneg P.σ_nonneg
        have h1 : 0 ≤ P.β * P.σ * V_ x s * I x s :=
          mul_nonneg (mul_nonneg hβσ hVnn) hInn
        have h2 : P.β * P.σ * V_ x s * I x s ≤ P.β * P.σ * P.N * I x s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVN hβσ) hInn
        have h3 : 0 ≤ C_V * R x s := by
          dsimp [C_V]; exact mul_nonneg (mul_nonneg hβσ P.N_nonneg) hRnn
        have hmag : |-P.β * P.σ * V_ x s * I x s| ≤ C_V * (I x s + R x s) := by
          rw [abs_of_nonpos (by linarith)]
          dsimp [C_V] at h3 ⊢; linarith
        have hmul_le : (v / dfeV P) * (-P.β * P.σ * V_ x s * I x s) ≤
            |v| * (C_V / dfeV P * (I x s + R x s)) := by
          calc (v / dfeV P) * (-P.β * P.σ * V_ x s * I x s)
            _ ≤ |(v / dfeV P) * (-P.β * P.σ * V_ x s * I x s)| := le_abs_self _
            _ = |v| / dfeV P * |-P.β * P.σ * V_ x s * I x s| := by
                rw [abs_mul, abs_div, abs_of_pos hV0_pos]
            _ ≤ |v| / dfeV P * (C_V * (I x s + R x s)) :=
                mul_le_mul_of_nonneg_left hmag (div_nonneg (abs_nonneg v) hV0_pos.le)
            _ = |v| * (C_V / dfeV P * (I x s + R x s)) := by ring
        have hy := young_abs_mul_le hδq v (C_V / dfeV P * (I x s + R x s))
        have hsq_eq : (C_V / dfeV P * (I x s + R x s)) ^ 2 / (2 * δq) =
            (C_V / dfeV P) ^ 2 / (2 * δq) * (I x s + R x s) ^ 2 := by ring
        linarith
      have hIR_sq_le : (I x s + R x s) ^ 2 ≤ P.N * (1 + α⁻¹) * (I x s + α * R x s) := by
        have h1 : I x s + R x s ≤ (1 + α⁻¹) * (I x s + α * R x s) := by
          have hR_le : R x s ≤ α⁻¹ * (α * R x s) := by
            rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
          have hI_le : 0 ≤ α⁻¹ * I x s := mul_nonneg (inv_nonneg.mpr hα.le) hInn
          have hαR_le : 0 ≤ α * R x s := mul_nonneg hα.le hRnn
          linarith [show (1 + α⁻¹) * (I x s + α * R x s) =
            I x s + α⁻¹ * I x s + α * R x s + α⁻¹ * (α * R x s) by ring]
        calc (I x s + R x s) ^ 2 = (I x s + R x s) * (I x s + R x s) := sq _
          _ ≤ P.N * (I x s + R x s) := mul_le_mul_of_nonneg_right hIR_le_N (by linarith)
          _ ≤ P.N * ((1 + α⁻¹) * (I x s + α * R x s)) :=
              mul_le_mul_of_nonneg_left h1 P.N_nonneg
          _ = P.N * (1 + α⁻¹) * (I x s + α * R x s) := by ring
      have hcross_tot :
          (u / dfeS P) * (-P.β * S x s * I x s + P.η * R x s) +
          (v / dfeV P) * (-P.β * P.σ * V_ x s * I x s) ≤
          (δq / 2) * (u ^ 2 + v ^ 2) + M_cross * (I x s + α * R x s) := by
        have hcoeff_nn : 0 ≤ (C_S / dfeS P) ^ 2 / (2 * δq) + (C_V / dfeV P) ^ 2 / (2 * δq) := by
          positivity
        have hm := mul_le_mul_of_nonneg_left hIR_sq_le hcoeff_nn
        dsimp [M_cross]
        linarith
      have hSV_le_N : S x s + P.σ * V_ x s ≤ P.N := by
        have hσV : P.σ * V_ x s ≤ 1 * V_ x s := mul_le_mul_of_nonneg_right P.σ_le_one hVnn
        linarith [totalPop_eq_const hw hsol hinit s hs x]
      have hIR_deriv_le :
          (P.β * S x s * I x s + P.β * P.σ * V_ x s * I x s - (P.μ + P.γ) * I x s) +
            α * (P.γ * I x s - (P.μ + P.η) * R x s) ≤
          -cW * (I x s + α * R x s) := by
        have hinf : P.β * S x s * I x s + P.β * P.σ * V_ x s * I x s ≤ (P.β * P.N) * I x s := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSV_le_N P.β_nonneg) hInn
          linarith
        have hc1 : cW ≤ gap / 2 := min_le_left _ _
        have hc2 : cW ≤ P.μ + P.η := min_le_right _ _
        have hgap_eq : P.β * P.N - (P.μ + P.γ) + α * P.γ = -gap + α * P.γ := by
          dsimp [gap]; ring
        have hcomb1 : (P.β * P.N - (P.μ + P.γ) + α * P.γ) * I x s ≤ -(cW * I x s) := by
          have hle1 : -gap + α * P.γ ≤ -cW := by linarith
          calc (P.β * P.N - (P.μ + P.γ) + α * P.γ) * I x s
            _ = (-gap + α * P.γ) * I x s := by rw [hgap_eq]
            _ ≤ (-cW) * I x s := mul_le_mul_of_nonneg_right hle1 hInn
            _ = -(cW * I x s) := by ring
        have hcomb2 : -(α * (P.μ + P.η) * R x s) ≤ -(cW * (α * R x s)) := by
          have := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hα.le hRnn)
          linarith
        linarith
      have hκS : κ / (2 * dfeS P) ≤ δq / 2 := by
        have hle : κ ≤ dfeS P * δq := min_le_left _ _
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hκV : κ / (2 * dfeV P) ≤ δq / 2 := by
        have hle : κ ≤ dfeV P * δq := (min_le_right _ _).trans (min_le_left _ _)
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hκW : κ ≤ cW / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hlam_bound : M_cross - lam * cW ≤ -(lam * (cW / 2)) := by
        have hhalf : lam * (cW / 2) = M_cross + 1 := by
          dsimp [lam]; field_simp [(show cW / 2 ≠ 0 by positivity)]
        have hfull : lam * cW = 2 * (lam * (cW / 2)) := by ring
        linarith
      have hcmpS : κ * (u ^ 2 / (2 * dfeS P)) ≤ (δq / 2) * u ^ 2 := by
        have : κ * (u ^ 2 / (2 * dfeS P)) = (κ / (2 * dfeS P)) * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hκS (sq_nonneg u)
      have hcmpV : κ * (v ^ 2 / (2 * dfeV P)) ≤ (δq / 2) * v ^ 2 := by
        have : κ * (v ^ 2 / (2 * dfeV P)) = (κ / (2 * dfeV P)) * v ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hκV (sq_nonneg v)
      have hIR_nn : 0 ≤ I x s + α * R x s := by positivity
      have hcmpW : κ * (lam * (I x s + α * R x s)) ≤ lam * (cW / 2) * (I x s + α * R x s) := by
        have : κ * (lam * (I x s + α * R x s)) = (lam * κ) * (I x s + α * R x s) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκW hlam.le) hIR_nn
      have hsplit_node :
          (u / dfeS P) * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x s - P.β * S x s * I x s +
              P.ξ * V_ x s + P.η * R x s) +
          (v / dfeV P) * (P.μ * P.r * P.N + P.p * S x s - P.β * P.σ * V_ x s * I x s -
              (P.μ + P.ξ) * V_ x s) =
          ((u / dfeS P) * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * (u + dfeS P) +
              P.ξ * (v + dfeV P)) +
           (v / dfeV P) * (P.μ * P.r * P.N + P.p * (u + dfeS P) -
              (P.μ + P.ξ) * (v + dfeV P))) +
          ((u / dfeS P) * (-P.β * S x s * I x s + P.η * R x s) +
           (v / dfeV P) * (-P.β * P.σ * V_ x s * I x s)) := by
        rw [← hS_eq, ← hV_eq]; ring
      have hlam_IR : lam * ((P.β * S x s * I x s + P.β * P.σ * V_ x s * I x s -
            (P.μ + P.γ) * I x s) + α * (P.γ * I x s - (P.μ + P.η) * R x s)) ≤
          lam * (-cW * (I x s + α * R x s)) :=
        mul_le_mul_of_nonneg_left hIR_deriv_le hlam.le
      have hmul_W := mul_le_mul_of_nonneg_right hlam_bound hIR_nn
      change (u / dfeS P) * _ + (v / dfeV P) * _ + lam * _ ≤
        -κ * (u ^ 2 / (2 * dfeS P) + v ^ 2 / (2 * dfeV P) + lam * (I x s + α * R x s))
      rw [hsplit_node, hSV_alg]
      linarith
    have hL'_split : L' s =
        (∑ x : V, ((S x s - dfeS P) / dfeS P) * (P.ε * graphLaplacian w (fun y ↦ S y s) x)) +
        (∑ x : V, ((V_ x s - dfeV P) / dfeV P) * (P.ε * graphLaplacian w (fun y ↦ V_ y s) x)) +
        (∑ x : V, lam * (P.ε * graphLaplacian w (fun y ↦ I y s) x)) +
        (∑ x : V, lam * α * (P.ε * graphLaplacian w (fun y ↦ R y s) x)) +
        ∑ x : V,
          (((S x s - dfeS P) / dfeS P) *
              (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x s - P.β * S x s * I x s +
                P.ξ * V_ x s + P.η * R x s) +
           ((V_ x s - dfeV P) / dfeV P) *
              (P.μ * P.r * P.N + P.p * S x s - P.β * P.σ * V_ x s * I x s -
                (P.μ + P.ξ) * V_ x s) +
           lam * ((P.β * S x s * I x s + P.β * P.σ * V_ x s * I x s - (P.μ + P.γ) * I x s) +
             α * (P.γ * I x s - (P.μ + P.η) * R x s))) := by
      dsimp only [L']
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [rhsS_def, rhsV_def, rhsI_def, rhsR_def]
      ring
    rw [hL'_split, hlapI, hlapR, add_zero, add_zero]
    have hsum_node := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hnode x
    have hκL : -κ * L s =
        ∑ x : V, -κ * ((S x s - dfeS P) ^ 2 / (2 * dfeS P) +
          (V_ x s - dfeV P) ^ 2 / (2 * dfeV P) + lam * (I x s + α * R x s)) := by
      dsimp [L]; rw [dfeFullLyapunov_def, Finset.mul_sum]
    linarith
  have hL_cont : ContinuousOn L (Ici 0) := fun s hs ↦
    (hLd s hs).continuousAt.continuousWithinAt
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := L) (V' := L') (a := 0) (lam := κ)
    hL_cont (fun s hs ↦ (hLd s hs).hasDerivWithinAt) (fun s hs ↦ hLle s hs) ht
  simpa [L] using hgr

/-- **Theorem 2.2(a) repaired for arbitrary `\eta \ge 0`**: whenever `\mu > 0` and
`\beta N < \mu + \gamma` (which covers `\sigma = 1` with `\mathcal{R}_0 < 1` and the Section 3
Figure 6 parameter regime with `\eta = 0.03 > 0`), the disease-free equilibrium
`\mathbf{D} = (S_0, V_0, 0, 0)` is Lyapunov stable and globally uniformly attractive for all
nonnegative initial data summing to `N`. -/
theorem dfe_globallyAsymptoticallyStable_of_beta_N_lt {P : Params} (hμ : 0 < P.μ)
    (hβN : P.β * P.N < P.μ + P.γ) {w : V → V → ℝ} (hw : IsGraphWeight w) :
    (∀ ε > 0, ∃ δ > 0, ∀ S V_ I R : V → ℝ → ℝ,
      IsFullSolution P w S V_ I R →
      (∀ x, 0 ≤ S x 0 ∧ 0 ≤ V_ x 0 ∧ 0 ≤ I x 0 ∧ 0 ≤ R x 0) →
      (∀ x, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) →
      (∀ x, |S x 0 - dfeS P| < δ ∧ |V_ x 0 - dfeV P| < δ ∧ |I x 0| < δ ∧ |R x 0| < δ) →
      ∀ t ≥ 0, ∀ x : V,
        |S x t - dfeS P| < ε ∧ |V_ x t - dfeV P| < ε ∧ |I x t| < ε ∧ |R x t| < ε) ∧
    (∀ S V_ I R : V → ℝ → ℝ,
      IsFullSolution P w S V_ I R →
      (∀ x, 0 ≤ S x 0 ∧ 0 ≤ V_ x 0 ∧ 0 ≤ I x 0 ∧ 0 ≤ R x 0) →
      (∀ x, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) →
      ∀ x : V,
        Tendsto (S x) atTop (𝓝 (dfeS P)) ∧
        Tendsto (V_ x) atTop (𝓝 (dfeV P)) ∧
        Tendsto (I x) atTop (𝓝 0) ∧
        Tendsto (R x) atTop (𝓝 0)) := by
  have hS0_pos := dfeS_pos hμ
  have hV0_pos := dfeV_pos hμ
  obtain ⟨lam, α, κ, hlam, hα, hκ, hdecay⟩ := dfeFullLyapunov_decay hμ hβN hw
  constructor
  · intro ε hε
    by_cases hV_empty : IsEmpty V
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ x ↦ (hV_empty.false x).elim⟩
    · rw [not_isEmpty_iff] at hV_empty
      have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      set B : ℝ := min (ε ^ 2 / (2 * dfeS P))
        (min (ε ^ 2 / (2 * dfeV P)) (min (lam * ε) (lam * α * ε)))
      have hB : 0 < B := lt_min (by positivity) (lt_min (by positivity)
        (lt_min (by positivity) (by positivity)))
      set δ : ℝ := min (Real.sqrt (2 * dfeS P * (B / (4 * Fintype.card V))))
        (min (Real.sqrt (2 * dfeV P * (B / (4 * Fintype.card V))))
          (min (B / (4 * lam * Fintype.card V)) (B / (4 * lam * α * Fintype.card V))))
      have hδ : 0 < δ := lt_min (Real.sqrt_pos.mpr (by positivity))
        (lt_min (Real.sqrt_pos.mpr (by positivity))
          (lt_min (by positivity) (by positivity)))
      refine ⟨δ, hδ, fun S V_ I R hsol h0 hinit hclose t ht x ↦ ?_⟩
      have hLt_le_L0 :
          dfeFullLyapunov P lam α (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t)
              (fun y ↦ R y t) ≤
            dfeFullLyapunov P lam α (fun y ↦ S y 0) (fun y ↦ V_ y 0) (fun y ↦ I y 0)
              (fun y ↦ R y 0) :=
        (hdecay S V_ I R hsol h0 hinit t ht).trans (mul_le_of_le_one_right
          (Finset.sum_nonneg fun y _ ↦ by
            have := (h0 y).2.2.1; have := (h0 y).2.2.2; positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith)))
      have hL0_lt :
          dfeFullLyapunov P lam α (fun y ↦ S y 0) (fun y ↦ V_ y 0) (fun y ↦ I y 0)
              (fun y ↦ R y 0) < B := by
        have hnode0 : ∀ y : V,
            (S y 0 - dfeS P) ^ 2 / (2 * dfeS P) + (V_ y 0 - dfeV P) ^ 2 / (2 * dfeV P) +
              lam * (I y 0 + α * R y 0) < B / Fintype.card V := by
          intro y
          obtain ⟨hcS, hcV, hcI, hcR⟩ := hclose y
          have hcS' : |S y 0 - dfeS P| < Real.sqrt (2 * dfeS P * (B / (4 * Fintype.card V))) :=
            hcS.trans_le (min_le_left _ _)
          have hcV' : |V_ y 0 - dfeV P| < Real.sqrt (2 * dfeV P * (B / (4 * Fintype.card V))) :=
            hcV.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have hcI' : I y 0 < B / (4 * lam * Fintype.card V) :=
            (le_abs_self (I y 0) |>.trans_lt hcI).trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hcR' : R y 0 < B / (4 * lam * α * Fintype.card V) :=
            (le_abs_self (R y 0) |>.trans_lt hcR).trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hs1 : (S y 0 - dfeS P) ^ 2 / (2 * dfeS P) < B / (4 * Fintype.card V) := by
            rw [div_lt_iff₀ (by positivity), mul_comm]
            calc (S y 0 - dfeS P) ^ 2 = |S y 0 - dfeS P| ^ 2 := (sq_abs _).symm
              _ < (Real.sqrt (2 * dfeS P * (B / (4 * Fintype.card V)))) ^ 2 :=
                  sq_lt_sq' (by linarith [abs_nonneg (S y 0 - dfeS P)]) hcS'
              _ = 2 * dfeS P * (B / (4 * Fintype.card V)) := Real.sq_sqrt (by positivity)
          have hs2 : (V_ y 0 - dfeV P) ^ 2 / (2 * dfeV P) < B / (4 * Fintype.card V) := by
            rw [div_lt_iff₀ (by positivity), mul_comm]
            calc (V_ y 0 - dfeV P) ^ 2 = |V_ y 0 - dfeV P| ^ 2 := (sq_abs _).symm
              _ < (Real.sqrt (2 * dfeV P * (B / (4 * Fintype.card V)))) ^ 2 :=
                  sq_lt_sq' (by linarith [abs_nonneg (V_ y 0 - dfeV P)]) hcV'
              _ = 2 * dfeV P * (B / (4 * Fintype.card V)) := Real.sq_sqrt (by positivity)
          have hs3 : lam * I y 0 < B / (4 * Fintype.card V) := by
            calc lam * I y 0 < lam * (B / (4 * lam * Fintype.card V)) :=
                  mul_lt_mul_of_pos_left hcI' hlam
              _ = B / (4 * Fintype.card V) := by field_simp [hlam.ne']
          have hs4 : lam * α * R y 0 < B / (4 * Fintype.card V) := by
            calc lam * α * R y 0 < (lam * α) * (B / (4 * lam * α * Fintype.card V)) :=
                  mul_lt_mul_of_pos_left hcR' (mul_pos hlam hα)
              _ = B / (4 * Fintype.card V) := by field_simp [hlam.ne', hα.ne']
          linarith [show B / (4 * Fintype.card V) + B / (4 * Fintype.card V) +
              B / (4 * Fintype.card V) + B / (4 * Fintype.card V) = B / Fintype.card V by ring]
        rw [dfeFullLyapunov_def]
        calc ∑ y : V, ((S y 0 - dfeS P) ^ 2 / (2 * dfeS P) +
                (V_ y 0 - dfeV P) ^ 2 / (2 * dfeV P) + lam * (I y 0 + α * R y 0))
          _ < ∑ _y : V, (B / Fintype.card V) :=
              Finset.sum_lt_sum (fun y _ ↦ (hnode0 y).le)
                ⟨hV_empty.some, Finset.mem_univ _, hnode0 hV_empty.some⟩
          _ = B := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
      have hLt_lt := hLt_le_L0.trans_lt hL0_lt
      have hnn := nonneg_of_isFullSolution hw hsol (fun y ↦ (h0 y).1) (fun y ↦ (h0 y).2.1)
        (fun y ↦ (h0 y).2.2.1) (fun y ↦ (h0 y).2.2.2) t ht
      obtain ⟨hS_le, hV_le, hI_le, hR_le⟩ :=
        dfeFullLyapunov_node_le hμ hlam.le hα.le (fun y ↦ (hnn y).2.2.1)
          (fun y ↦ (hnn y).2.2.2) x
      have hS_abs : |S x t - dfeS P| < ε := by
        have h1 : (S x t - dfeS P) ^ 2 < ε ^ 2 := by
          have := (hS_le.trans_lt hLt_lt).trans_le (min_le_left _ _)
          rw [div_lt_div_iff_of_pos_right (by positivity)] at this
          exact this
        simpa [abs_of_pos hε] using sq_lt_sq.mp h1
      have hV_abs : |V_ x t - dfeV P| < ε := by
        have h1 : (V_ x t - dfeV P) ^ 2 < ε ^ 2 := by
          have := (hV_le.trans_lt hLt_lt).trans_le ((min_le_right _ _).trans (min_le_left _ _))
          rw [div_lt_div_iff_of_pos_right (by positivity)] at this
          exact this
        simpa [abs_of_pos hε] using sq_lt_sq.mp h1
      have hI_abs : |I x t| < ε := by
        rw [abs_of_nonneg (hnn x).2.2.1]
        have := (hI_le.trans_lt hLt_lt).trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        exact (mul_lt_mul_iff_of_pos_left hlam).mp this
      have hR_abs : |R x t| < ε := by
        rw [abs_of_nonneg (hnn x).2.2.2]
        have := (hR_le.trans_lt hLt_lt).trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        exact (mul_lt_mul_iff_of_pos_left (mul_pos hlam hα)).mp this
      exact ⟨hS_abs, hV_abs, hI_abs, hR_abs⟩
  · intro S V_ I R hsol h0 hinit x
    set L0 := dfeFullLyapunov P lam α (fun y ↦ S y 0) (fun y ↦ V_ y 0)
      (fun y ↦ I y 0) (fun y ↦ R y 0)
    have hL_tendsto : Tendsto (fun t ↦ L0 * Real.exp (-κ * t)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-κ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
      simpa using hexp.const_mul L0
    have hnn := fun t ht ↦ nonneg_of_isFullSolution hw hsol (fun y ↦ (h0 y).1)
      (fun y ↦ (h0 y).2.1) (fun y ↦ (h0 y).2.2.1) (fun y ↦ (h0 y).2.2.2) t ht
    have hI_lim : Tendsto (I x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hL_tendsto.const_mul lam⁻¹) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hnn t ht x).2.2.1
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have h1 := ((dfeFullLyapunov_node_le hμ hlam.le hα.le (fun y ↦ (hnn t ht y).2.2.1)
          (fun y ↦ (hnn t ht y).2.2.2) x).2.2.1).trans (hdecay S V_ I R hsol h0 hinit t ht)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
        simpa [inv_mul_cancel_left₀ hlam.ne'] using h2
    have hR_lim : Tendsto (R x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hL_tendsto.const_mul (lam * α)⁻¹) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hnn t ht x).2.2.2
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have h1 := ((dfeFullLyapunov_node_le hμ hlam.le hα.le (fun y ↦ (hnn t ht y).2.2.1)
          (fun y ↦ (hnn t ht y).2.2.2) x).2.2.2).trans (hdecay S V_ I R hsol h0 hinit t ht)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_pos hlam hα).le)
        have hcancel : (lam * α)⁻¹ * (lam * α * R x t) = R x t := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hlam hα).ne', one_mul]
        rw [hcancel] at h2
        simpa [L0, mul_comm, mul_left_comm, mul_assoc] using h2
    have hS_lim : Tendsto (S x) atTop (𝓝 (dfeS P)) := by
      rw [← tendsto_sub_nhds_zero_iff]
      have hsq_lim : Tendsto (fun t ↦ (S x t - dfeS P) ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using hL_tendsto.const_mul (2 * dfeS P)) ?_ ?_
        · exact Eventually.of_forall fun _ ↦ sq_nonneg _
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have h1 := ((dfeFullLyapunov_node_le hμ hlam.le hα.le (fun y ↦ (hnn t ht y).2.2.1)
            (fun y ↦ (hnn t ht y).2.2.2) x).1).trans (hdecay S V_ I R hsol h0 hinit t ht)
          rw [div_le_iff₀ (by positivity)] at h1
          have hexp_eq : Real.exp (-(κ * t)) = Real.exp (-κ * t) := by rw [neg_mul]
          rw [hexp_eq]
          dsimp [L0]
          nlinarith [mul_comm (dfeFullLyapunov P lam α (fun y ↦ S y 0) (fun y ↦ V_ y 0)
            (fun y ↦ I y 0) (fun y ↦ R y 0) * Real.exp (-κ * t)) (2 * dfeS P)]
      rw [Metric.tendsto_atTop] at hsq_lim ⊢
      intro ε hε
      obtain ⟨T, hT⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨T, fun t ht ↦ ?_⟩
      have h1 := hT t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.dist_eq, sub_zero]
      simpa [abs_of_pos hε] using sq_lt_sq.mp h1
    have hV_lim : Tendsto (V_ x) atTop (𝓝 (dfeV P)) := by
      rw [← tendsto_sub_nhds_zero_iff]
      have hsq_lim : Tendsto (fun t ↦ (V_ x t - dfeV P) ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using hL_tendsto.const_mul (2 * dfeV P)) ?_ ?_
        · exact Eventually.of_forall fun _ ↦ sq_nonneg _
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have h1 := ((dfeFullLyapunov_node_le hμ hlam.le hα.le (fun y ↦ (hnn t ht y).2.2.1)
            (fun y ↦ (hnn t ht y).2.2.2) x).2.1).trans (hdecay S V_ I R hsol h0 hinit t ht)
          rw [div_le_iff₀ (by positivity)] at h1
          have hexp_eq : Real.exp (-(κ * t)) = Real.exp (-κ * t) := by rw [neg_mul]
          rw [hexp_eq]
          dsimp [L0]
          nlinarith [mul_comm (dfeFullLyapunov P lam α (fun y ↦ S y 0) (fun y ↦ V_ y 0)
            (fun y ↦ I y 0) (fun y ↦ R y 0) * Real.exp (-κ * t)) (2 * dfeV P)]
      rw [Metric.tendsto_atTop] at hsq_lim ⊢
      intro ε hε
      obtain ⟨T, hT⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨T, fun t ht ↦ ?_⟩
      have h1 := hT t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.dist_eq, sub_zero]
      simpa [abs_of_pos hε] using sq_lt_sq.mp h1
    exact ⟨hS_lim, hV_lim, hI_lim, hR_lim⟩

end DfeBetaNLt

end DiseaseFreeLyapunov

end Papers.arxiv_2503_17529

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, Angel Piotrowski, Ian
   Anderson, "Valuation Measure of the Stock Market using Stochastic Volatility and Stock
   Earnings", arXiv:2508.06010 (v1), https://arxiv.org/abs/2508.06010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06010.Defs
public import Papers.arxiv_2508_06010.LogMoment
public import Papers.arxiv_2508_06010.StationaryAR
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long-Term Stationarity Theorems for the Three Financial Simulator Models

Formal proofs of the three main stability theorems in Andrey Sarantsev, Angel Piotrowski, and
Ian Anderson, *Valuation Measure of the Stock Market using Stochastic Volatility and Stock
Earnings* (`arXiv:2508.06010v2`, `simulator.tex`):

* **Theorem 1** (`theorem_simplified_model_stationary`, Section 4.5, `simulator.tex:321-322`):
  existence and almost-sure uniqueness of a strictly stationary version of the simplified
  three-asset model with stock duration (`eq:duration-system`) for $\beta_V, \beta_R \in (0, 1)$.
* **Theorem 2** (`theorem_bubble_model_stationary`, Section 5.3, `simulator.tex:444-458`):
  existence of a strictly stationary version of the combined S&P returns and earnings growth
  model (`eq:bubble-model`) for $\beta_V, b \in (0, 1)$ and $L \ge 1$.
* **Theorem 3** (`theorem_main_model_stationary`, Section 6.5, `thm:new` / `thm:main`,
  `simulator.tex:683-749`): existence of a strictly stationary version of the complete
  three-asset four-factor model (`eq:complete-returns`, `eq:complete-factors`,
  `eq:extended-system`) for $k_Q \in (0, 2)$, $\beta_R, \beta_S, \beta_V \in (-1, 1)$, and
  $L \ge 1$.
* **Non-vacuity witness** (`exists_nontrivial_complete_model_stationary`): joint instantiation
  of all hypotheses and conclusions of Theorem 3 on a nontrivial probability space with
  non-degenerate Gaussian innovations and concrete model parameters.

## Source correspondence

* Section 4.5, Theorem 1 (`simulator.tex:321-322`): `theorem_simplified_model_stationary`
* Section 5.3, Theorem 2 (`simulator.tex:444-458`): `theorem_bubble_model_stationary`
* Section 6.5, Theorem 3 (`thm:new`, `thm:main`, `simulator.tex:683-749`):
  `theorem_main_model_stationary`

## Formalization Notes

None in theorem statements; in the proof of Theorem 3, the bound
$|\overline{G}(t)| \le \sum_{k=0}^{L-1} |G(t - k)|$ from `LogMoment.abs_avgEarningsGrowth_le_sum`
is used in place of `(6.13)` (`eq:AS`, which had an extraneous factor $1/L$).
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_06010

/-! ### Earnings reconstruction and averaged log-growth from annual log-growth -/

private lemma IsShiftEquivariant.sub_one {Ω α : Type*} {T : Ω → Ω} {X : ℤ → Ω → α}
    (hX : IsShiftEquivariant T X) (t : ℤ) (ω : Ω) :
    X (t + 1 - 1) ω = X (t - 1) (T ω) := by
  have h1 : t + 1 - 1 = (t - 1) + 1 := by ring
  rw [h1, hX (t - 1) ω]

/-- Positive earnings path $E(t)$ reconstructed from initial value $E_0$ and log-growth rates
$G(t) = \ln E(t) - \ln E(t - 1)$. -/
noncomputable def earningsOfGrowth (E0 : ℝ) (G : ℤ → ℝ) (t : ℤ) : ℝ :=
  E0 * Real.exp (if 0 ≤ t then ∑ s ∈ Finset.range t.toNat, G ((s : ℤ) + 1)
    else -∑ s ∈ Finset.range (-t).toNat, G (-(s : ℤ)))

/-- Positivity of `earningsOfGrowth` whenever $E_0 > 0$. -/
lemma earningsOfGrowth_pos {E0 : ℝ} (hE0 : 0 < E0) (G : ℤ → ℝ) (t : ℤ) :
    0 < earningsOfGrowth E0 G t :=
  mul_pos hE0 (Real.exp_pos _)

/-- Scaling homogeneity of `earningsOfGrowth` in its initial level $E_0$. -/
lemma earningsOfGrowth_const_mul (c E0 : ℝ) (G : ℤ → ℝ) (t : ℤ) :
    earningsOfGrowth (c * E0) G t = c * earningsOfGrowth E0 G t := by
  simp only [earningsOfGrowth, mul_assoc]

/-- One-step multiplicative recursion $E(t) = E(t - 1) \exp(G(t))$ for `earningsOfGrowth`. -/
lemma earningsOfGrowth_eq_prev_mul_exp (E0 : ℝ) (G : ℤ → ℝ) (t : ℤ) :
    earningsOfGrowth E0 G t = earningsOfGrowth E0 G (t - 1) * Real.exp (G t) := by
  simp only [earningsOfGrowth]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  by_cases ht : 0 ≤ t
  · by_cases ht0 : t = 0
    · subst ht0
      simp
    · have ht1 : 0 ≤ t - 1 := by omega
      have hconv : t.toNat = (t - 1).toNat + 1 := by omega
      simp only [ht, ht1, ↓reduceIte, hconv, Finset.sum_range_succ]
      have hidx : (((t - 1).toNat : ℤ) + 1) = t := by omega
      rw [hidx]
  · have ht1 : ¬ (0 ≤ t - 1) := by omega
    have hconv : (-(t - 1)).toNat = (-t).toNat + 1 := by omega
    simp only [ht, ht1, ↓reduceIte, hconv, Finset.sum_range_succ]
    have hidx : -(((-t).toNat : ℤ)) = t := by omega
    rw [hidx]
    ring

/-- Annual log-growth of `earningsOfGrowth E0 G` recovers $G(t)$ identically for all
$t \in \mathbb{Z}$. -/
lemma earningsGrowth_earningsOfGrowth {E0 : ℝ} (hE0 : 0 < E0) (G : ℤ → ℝ) (t : ℤ) :
    earningsGrowth (earningsOfGrowth E0 G) t = G t := by
  simp only [earningsGrowth_apply]
  rw [earningsOfGrowth_eq_prev_mul_exp E0 G t,
    Real.log_mul (ne_of_gt (earningsOfGrowth_pos hE0 G (t - 1))) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp]
  ring

/-- Multi-step product identity $E(a + m) = E(a) \exp(\sum_{j=0}^{m-1} G(a + m - j))$. -/
private lemma earningsOfGrowth_add_nat (E0 : ℝ) (G : ℤ → ℝ) (a : ℤ) (m : ℕ) :
    earningsOfGrowth E0 G (a + (m : ℤ)) =
      earningsOfGrowth E0 G a *
        Real.exp (∑ j ∈ Finset.range m, G (a + (m : ℤ) - (j : ℤ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx : a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 := by push_cast; ring
    rw [hidx, earningsOfGrowth_eq_prev_mul_exp, add_sub_cancel_right, ih, mul_assoc, ← Real.exp_add]
    congr 2
    rw [Finset.sum_range_succ']
    have h0 : a + (m : ℤ) + 1 - ((0 : ℕ) : ℤ) = a + (m : ℤ) + 1 := by simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ congrArg G ?_
    push_cast
    ring

/-- Averaged trailing log-growth $\overline{G}(t)$ expressed directly as a causal function of
$(G(t), G(t - 1), \dots, G(t - L + 1))$ (`simulator.tex:455`). -/
noncomputable def avgGrowthOfGrowth (L : ℕ) (G : ℤ → ℝ) (t : ℤ) : ℝ :=
  Real.log (∑ s ∈ Finset.range L,
    Real.exp (∑ j ∈ Finset.range (L - s), G (t - (s : ℤ) - (j : ℤ)))) -
  Real.log (∑ s ∈ Finset.range L,
    Real.exp (∑ j ∈ Finset.range (L - 1 - s), G (t - 1 - (s : ℤ) - (j : ℤ))))

/-- For any positive initial level $E_0 > 0$ and $L \ge 1$,
`avgEarningsGrowth L (earningsOfGrowth E0 G)` equals `avgGrowthOfGrowth L G` identically. -/
lemma avgEarningsGrowth_earningsOfGrowth {L : ℕ} (hL : 1 ≤ L) {E0 : ℝ} (hE0 : 0 < E0)
    (G : ℤ → ℝ) (t : ℤ) :
    avgEarningsGrowth L (earningsOfGrowth E0 G) t = avgGrowthOfGrowth L G t := by
  have hEL_pos : 0 < earningsOfGrowth E0 G (t - (L : ℤ)) := earningsOfGrowth_pos hE0 G _
  have hc_pos : 0 < (L : ℝ)⁻¹ * earningsOfGrowth E0 G (t - (L : ℤ)) :=
    mul_pos (inv_pos.mpr (by exact_mod_cast (by omega : 0 < L))) hEL_pos
  have hnum : trailingAvgEarnings L (earningsOfGrowth E0 G) t =
      ((L : ℝ)⁻¹ * earningsOfGrowth E0 G (t - (L : ℤ))) *
        ∑ s ∈ Finset.range L,
          Real.exp (∑ j ∈ Finset.range (L - s), G (t - (s : ℤ) - (j : ℤ))) := by
    simp only [trailingAvgEarnings_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < L := Finset.mem_range.mp hs
    have hidx : t - (s : ℤ) = (t - (L : ℤ)) + ((L - s : ℕ) : ℤ) := by omega
    rw [hidx, earningsOfGrowth_add_nat]
    ring
  have hden : trailingAvgEarnings L (earningsOfGrowth E0 G) (t - 1) =
      ((L : ℝ)⁻¹ * earningsOfGrowth E0 G (t - (L : ℤ))) *
        ∑ s ∈ Finset.range L,
          Real.exp (∑ j ∈ Finset.range (L - 1 - s), G (t - 1 - (s : ℤ) - (j : ℤ))) := by
    simp only [trailingAvgEarnings_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < L := Finset.mem_range.mp hs
    have hidx : t - 1 - (s : ℤ) = (t - (L : ℤ)) + ((L - 1 - s : ℕ) : ℤ) := by omega
    rw [hidx, earningsOfGrowth_add_nat]
    ring
  have hsum1_pos : 0 < ∑ s ∈ Finset.range L,
      Real.exp (∑ j ∈ Finset.range (L - s), G (t - (s : ℤ) - (j : ℤ))) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum0_pos : 0 < ∑ s ∈ Finset.range L,
      Real.exp (∑ j ∈ Finset.range (L - 1 - s), G (t - 1 - (s : ℤ) - (j : ℤ))) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_range.mpr (by omega)⟩
  simp only [avgEarningsGrowth_apply, avgGrowthOfGrowth, hnum, hden]
  rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hsum1_pos),
    Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hsum0_pos)]
  ring

/-! ### Theorem 1: Simplified Model with Stock Duration (Section 4.5, `simulator.tex:321-322`) -/

/-- **Theorem 1 (`simulator.tex:321-322`)**: If $\beta_V, \beta_R \in (0, 1)$ and
$(Z_Q(t), Z_I(t), Z_B(t), Z_V(t), Z_R(t))$ are i.i.d. in $\mathbb{R}^5$ with mean zero, then
the simplified three-asset system with stock duration (`eq:duration-system`) has a unique
strictly stationary version $(V, R, Q, I, B)$. -/
theorem theorem_simplified_model_stationary {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (aQ dQ cQ aI dI cI αV βV αR βR aB dB : ℝ)
    (hβV : 0 < βV ∧ βV < 1) (hβR : 0 < βR ∧ βR < 1)
    {Z : ℤ → Ω → (Fin 5 → ℝ)} (hZ_meas : ∀ t, Measurable (Z t))
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_int : Integrable (Z 0) μ) :
    ∃ (V R Q I B : ℤ → Ω → ℝ),
      (∀ t, Measurable (V t) ∧ Measurable (R t) ∧ Measurable (Q t) ∧
        Measurable (I t) ∧ Measurable (B t)) ∧
      SimplifiedDurationEquations μ aQ dQ cQ aI dI cI αV βV αR βR aB dB
        (fun t ω ↦ Z t ω 0) (fun t ω ↦ Z t ω 1) (fun t ω ↦ Z t ω 2)
        (fun t ω ↦ Z t ω 3) (fun t ω ↦ Z t ω 4) V R Q I B ∧
      IsStrictlyStationary (fun t ω ↦ (V t ω, R t ω, Q t ω, I t ω, B t ω)) μ ∧
      (∀ V' R' Q' I' B' : ℤ → Ω → ℝ,
        (∀ t, Measurable (V' t) ∧ Measurable (R' t) ∧ Measurable (Q' t) ∧
          Measurable (I' t) ∧ Measurable (B' t)) →
        SimplifiedDurationEquations μ aQ dQ cQ aI dI cI αV βV αR βR aB dB
          (fun t ω ↦ Z t ω 0) (fun t ω ↦ Z t ω 1) (fun t ω ↦ Z t ω 2)
          (fun t ω ↦ Z t ω 3) (fun t ω ↦ Z t ω 4) V' R' Q' I' B' →
        IsStrictlyStationary (fun t ω ↦ (V' t ω, R' t ω, Q' t ω, I' t ω, B' t ω)) μ →
        ∀ t, V' t =ᵐ[μ] V t ∧ R' t =ᵐ[μ] R t ∧ Q' t =ᵐ[μ] Q t ∧
          I' t =ᵐ[μ] I t ∧ B' t =ᵐ[μ] B t) := by
  let E5 := Fin 5 → ℝ
  let Φ : Ω → (ℤ → E5) := fun ω t ↦ Z t ω
  let ν : Measure (ℤ → E5) := Measure.infinitePi fun _ : ℤ ↦ μ.map (Z 0)
  have hΦ : MeasurePreserving Φ μ ν :=
    measurePreserving_path_of_iIndepFun hZ_meas hZ_indep hZ_ident
  have hT : MeasurePreserving (intShift E5) ν ν :=
    measurePreserving_intShift_infinitePi_const (μ.map (Z 0))
  let δV0 : ℤ → (ℤ → E5) → ℝ := fun t x ↦ αV + x t 3
  let δR0 : ℤ → (ℤ → E5) → ℝ := fun t x ↦ αR + x t 4
  let logV0 : ℤ → (ℤ → E5) → ℝ := ar1CausalSeries βV δV0
  let logR0 : ℤ → (ℤ → E5) → ℝ := ar1CausalSeries βR δR0
  let V0 : ℤ → (ℤ → E5) → ℝ := fun t x ↦ Real.exp (logV0 t x)
  let R0 : ℤ → (ℤ → E5) → ℝ := fun t x ↦ Real.exp (logR0 t x)
  let Q0 : ℤ → (ℤ → E5) → ℝ := fun t x ↦
    aQ * V0 t x - dQ * (R0 t x - R0 (t - 1) x) + cQ + V0 t x * x t 0
  let I0 : ℤ → (ℤ → E5) → ℝ := fun t x ↦
    aI * V0 t x - dI * (R0 t x - R0 (t - 1) x) + cI + V0 t x * x t 1
  let B0 : ℤ → (ℤ → E5) → ℝ := fun t x ↦
    0.01 * R0 (t - 1) x - aB - dB * (R0 t x - R0 (t - 1) x) + x t 2
  have hcoord_meas : ∀ (j : Fin 5) (t : ℤ), Measurable (fun x : ℤ → E5 ↦ x t j) :=
    fun j t ↦ (measurable_pi_apply j).comp (measurable_pi_apply t)
  have hlogV0_meas : ∀ t, Measurable (logV0 t) := fun t ↦
    measurable_ar1CausalSeries βV (fun s ↦ measurable_const.add (hcoord_meas 3 s)) t
  have hlogR0_meas : ∀ t, Measurable (logR0 t) := fun t ↦
    measurable_ar1CausalSeries βR (fun s ↦ measurable_const.add (hcoord_meas 4 s)) t
  have hV0_meas : ∀ t, Measurable (V0 t) := fun t ↦ Real.measurable_exp.comp (hlogV0_meas t)
  have hR0_meas : ∀ t, Measurable (R0 t) := fun t ↦ Real.measurable_exp.comp (hlogR0_meas t)
  have hQ0_meas : ∀ t, Measurable (Q0 t) := fun t ↦
    (((measurable_const.mul (hV0_meas t)).sub
      (measurable_const.mul ((hR0_meas t).sub (hR0_meas (t - 1))))).add measurable_const).add
      ((hV0_meas t).mul (hcoord_meas 0 t))
  have hI0_meas : ∀ t, Measurable (I0 t) := fun t ↦
    (((measurable_const.mul (hV0_meas t)).sub
      (measurable_const.mul ((hR0_meas t).sub (hR0_meas (t - 1))))).add measurable_const).add
      ((hV0_meas t).mul (hcoord_meas 1 t))
  have hB0_meas : ∀ t, Measurable (B0 t) := fun t ↦
    (((measurable_const.mul (hR0_meas (t - 1))).sub measurable_const).sub
      (measurable_const.mul ((hR0_meas t).sub (hR0_meas (t - 1))))).add (hcoord_meas 2 t)
  have hcoord_eq : ∀ j : Fin 5, IsShiftEquivariant (intShift E5) (fun t (x : ℤ → E5) ↦ x t j) :=
    fun _ _ _ ↦ rfl
  have hlogV0_eq : IsShiftEquivariant (intShift E5) logV0 :=
    isShiftEquivariant_ar1CausalSeries βV fun t x ↦ by simp [δV0, intShift_apply]
  have hlogR0_eq : IsShiftEquivariant (intShift E5) logR0 :=
    isShiftEquivariant_ar1CausalSeries βR fun t x ↦ by simp [δR0, intShift_apply]
  have hV0_eq : IsShiftEquivariant (intShift E5) V0 := hlogV0_eq.comp Real.exp
  have hR0_eq : IsShiftEquivariant (intShift E5) R0 := hlogR0_eq.comp Real.exp
  have hQ0_eq : IsShiftEquivariant (intShift E5) Q0 := fun t x ↦ by
    dsimp only [Q0]
    rw [hV0_eq t x, hR0_eq t x, hR0_eq.sub_one t x]
    simp only [intShift_apply]
  have hI0_eq : IsShiftEquivariant (intShift E5) I0 := fun t x ↦ by
    dsimp only [I0]
    rw [hV0_eq t x, hR0_eq t x, hR0_eq.sub_one t x]
    simp only [intShift_apply]
  have hB0_eq : IsShiftEquivariant (intShift E5) B0 := fun t x ↦ by
    dsimp only [B0]
    rw [hR0_eq t x, hR0_eq.sub_one t x]
    simp only [intShift_apply]
  let tuple0 : ℤ → (ℤ → E5) → ℝ × ℝ × ℝ × ℝ × ℝ := fun t x ↦
    (V0 t x, R0 t x, Q0 t x, I0 t x, B0 t x)
  have htuple0_meas : ∀ t, Measurable (tuple0 t) := fun t ↦
    (hV0_meas t).prodMk ((hR0_meas t).prodMk ((hQ0_meas t).prodMk
      ((hI0_meas t).prodMk (hB0_meas t))))
  have htuple0_eq : IsShiftEquivariant (intShift E5) tuple0 :=
    hV0_eq.prod (hR0_eq.prod (hQ0_eq.prod (hI0_eq.prod hB0_eq)))
  have htuple0_stat : IsStrictlyStationary tuple0 ν :=
    isStrictlyStationary_of_measurePreserving hT htuple0_meas htuple0_eq
  let V : ℤ → Ω → ℝ := fun t ω ↦ V0 t (Φ ω)
  let R : ℤ → Ω → ℝ := fun t ω ↦ R0 t (Φ ω)
  let Q : ℤ → Ω → ℝ := fun t ω ↦ Q0 t (Φ ω)
  let I : ℤ → Ω → ℝ := fun t ω ↦ I0 t (Φ ω)
  let B : ℤ → Ω → ℝ := fun t ω ↦ B0 t (Φ ω)
  have hZ_comp_meas : ∀ j : Fin 5, ∀ t : ℤ, Measurable (fun ω ↦ Z t ω j) :=
    fun j t ↦ (measurable_pi_apply j).comp (hZ_meas t)
  have hZ_comp_int : ∀ j : Fin 5, Integrable (fun ω ↦ Z 0 ω j) μ := fun j ↦ by
    have hev : (fun ω ↦ Z 0 ω j) = (ContinuousLinearMap.proj (R := ℝ) j) ∘ Z 0 := rfl
    rw [hev]
    exact (ContinuousLinearMap.proj (R := ℝ) j).integrable_comp hZ_int
  have hβV_abs : |βV| < 1 := abs_lt.mpr ⟨by linarith [hβV.1], hβV.2⟩
  have hβR_abs : |βR| < 1 := abs_lt.mpr ⟨by linarith [hβR.1], hβR.2⟩
  let δV : ℤ → Ω → ℝ := fun t ω ↦ αV + Z t ω 3
  let δR : ℤ → Ω → ℝ := fun t ω ↦ αR + Z t ω 4
  have hδV_stat : IsStrictlyStationary δV μ :=
    (isStrictlyStationary_of_measurePreserving hT
      (fun t ↦ measurable_const.add (hcoord_meas 3 t))
      (fun t x ↦ by simp [intShift_apply])).comp_measurePreserving
      (fun t ↦ measurable_const.add (hcoord_meas 3 t)) hΦ
  have hδR_stat : IsStrictlyStationary δR μ :=
    (isStrictlyStationary_of_measurePreserving hT
      (fun t ↦ measurable_const.add (hcoord_meas 4 t))
      (fun t x ↦ by simp [intShift_apply])).comp_measurePreserving
      (fun t ↦ measurable_const.add (hcoord_meas 4 t)) hΦ
  have hAR_V := lemma_AR (δ := δV) hβV_abs
    (fun t ↦ measurable_const.add (hZ_comp_meas 3 t)) hδV_stat
    ((integrable_const αV).add (hZ_comp_int 3))
  have hAR_R := lemma_AR (δ := δR) hβR_abs
    (fun t ↦ measurable_const.add (hZ_comp_meas 4 t)) hδR_stat
    ((integrable_const αR).add (hZ_comp_int 4))
  refine ⟨V, R, Q, I, B, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨(hV0_meas t).comp hΦ.measurable, (hR0_meas t).comp hΦ.measurable,
      (hQ0_meas t).comp hΦ.measurable, (hI0_meas t).comp hΦ.measurable,
      (hB0_meas t).comp hΦ.measurable⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact Filter.Eventually.of_forall fun _ ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩
    · intro t
      filter_upwards [hAR_V.2.2.2.1 t] with ω hω
      change Real.log (Real.exp (ar1CausalSeries βV δV t ω)) =
        αV + βV * Real.log (Real.exp (ar1CausalSeries βV δV (t - 1) ω)) + Z t ω 3
      rw [Real.log_exp, Real.log_exp, hω]
      dsimp [δV]
      ring
    · intro t
      filter_upwards [hAR_R.2.2.2.1 t] with ω hω
      change Real.log (Real.exp (ar1CausalSeries βR δR t ω)) =
        αR + βR * Real.log (Real.exp (ar1CausalSeries βR δR (t - 1) ω)) + Z t ω 4
      rw [Real.log_exp, Real.log_exp, hω]
      dsimp [δR]
      ring
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
  · exact htuple0_stat.comp_measurePreserving htuple0_meas hΦ
  · intro V' R' Q' I' B' hmeas' heq' hstat' t
    obtain ⟨hpos', hV_rec', hR_rec', hQ_rec', hI_rec', hB_rec'⟩ := heq'
    have hlogV'_stat : IsStrictlyStationary (fun s ω ↦ Real.log (V' s ω)) μ := by
      intro s n h
      have hm : Measurable (fun v : Fin n → ℝ × ℝ × ℝ × ℝ × ℝ ↦ fun i : Fin n ↦ Real.log (v i).1) :=
        Measurable.of_eval fun i ↦
          Real.measurable_log.comp (measurable_fst.comp (measurable_pi_apply i))
      have hcongr := congrArg (Measure.map fun v : Fin n → ℝ × ℝ × ℝ × ℝ × ℝ ↦
        fun i : Fin n ↦ Real.log (v i).1) (hstat' s n h)
      have hm1 : Measurable (fun ω (i : Fin n) ↦
          (V' (s + h i) ω, R' (s + h i) ω, Q' (s + h i) ω, I' (s + h i) ω, B' (s + h i) ω)) :=
        Measurable.of_eval fun i ↦ (hmeas' _).1.prodMk ((hmeas' _).2.1.prodMk
          ((hmeas' _).2.2.1.prodMk ((hmeas' _).2.2.2.1.prodMk (hmeas' _).2.2.2.2)))
      have hm2 : Measurable (fun ω (i : Fin n) ↦
          (V' (h i) ω, R' (h i) ω, Q' (h i) ω, I' (h i) ω, B' (h i) ω)) :=
        Measurable.of_eval fun i ↦ (hmeas' _).1.prodMk ((hmeas' _).2.1.prodMk
          ((hmeas' _).2.2.1.prodMk ((hmeas' _).2.2.2.1.prodMk (hmeas' _).2.2.2.2)))
      rw [Measure.map_map hm hm1, Measure.map_map hm hm2] at hcongr
      exact hcongr
    have hlogR'_stat : IsStrictlyStationary (fun s ω ↦ Real.log (R' s ω)) μ := by
      intro s n h
      have hm : Measurable (fun v : Fin n → ℝ × ℝ × ℝ × ℝ × ℝ ↦
          fun i : Fin n ↦ Real.log (v i).2.1) :=
        Measurable.of_eval fun i ↦ Real.measurable_log.comp
          (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i)))
      have hcongr := congrArg (Measure.map fun v : Fin n → ℝ × ℝ × ℝ × ℝ × ℝ ↦
        fun i : Fin n ↦ Real.log (v i).2.1) (hstat' s n h)
      have hm1 : Measurable (fun ω (i : Fin n) ↦
          (V' (s + h i) ω, R' (s + h i) ω, Q' (s + h i) ω, I' (s + h i) ω, B' (s + h i) ω)) :=
        Measurable.of_eval fun i ↦ (hmeas' _).1.prodMk ((hmeas' _).2.1.prodMk
          ((hmeas' _).2.2.1.prodMk ((hmeas' _).2.2.2.1.prodMk (hmeas' _).2.2.2.2)))
      have hm2 : Measurable (fun ω (i : Fin n) ↦
          (V' (h i) ω, R' (h i) ω, Q' (h i) ω, I' (h i) ω, B' (h i) ω)) :=
        Measurable.of_eval fun i ↦ (hmeas' _).1.prodMk ((hmeas' _).2.1.prodMk
          ((hmeas' _).2.2.1.prodMk ((hmeas' _).2.2.2.1.prodMk (hmeas' _).2.2.2.2)))
      rw [Measure.map_map hm hm1, Measure.map_map hm hm2] at hcongr
      exact hcongr
    have hlogV'_eq := hAR_V.2.2.2.2.2 (fun s ω ↦ Real.log (V' s ω))
      (fun s ↦ Real.measurable_log.comp (hmeas' s).1) hlogV'_stat
      (fun s ↦ by
        filter_upwards [hV_rec' s] with ω hω
        dsimp [δV]; linarith)
    have hlogR'_eq := hAR_R.2.2.2.2.2 (fun s ω ↦ Real.log (R' s ω))
      (fun s ↦ Real.measurable_log.comp (hmeas' s).2.1) hlogR'_stat
      (fun s ↦ by
        filter_upwards [hR_rec' s] with ω hω
        dsimp [δR]; linarith)
    have hV_eq : ∀ s, V' s =ᵐ[μ] V s := fun s ↦ by
      filter_upwards [(hpos' s), hlogV'_eq s] with ω hω_pos hω_log
      have h1 : Real.exp (Real.log (V' s ω)) = V' s ω := Real.exp_log hω_pos.1
      rw [← h1, hω_log]
      rfl
    have hR_eq : ∀ s, R' s =ᵐ[μ] R s := fun s ↦ by
      filter_upwards [(hpos' s), hlogR'_eq s] with ω hω_pos hω_log
      have h1 : Real.exp (Real.log (R' s ω)) = R' s ω := Real.exp_log hω_pos.2
      rw [← h1, hω_log]
      rfl
    refine ⟨hV_eq t, hR_eq t, ?_, ?_, ?_⟩
    · filter_upwards [hQ_rec' t, hV_eq t, hR_eq t, hR_eq (t - 1)] with ω hQ hV hR hR1
      dsimp [Q, Q0, V, R, Φ]; rw [hQ, hV, hR, hR1]
    · filter_upwards [hI_rec' t, hV_eq t, hR_eq t, hR_eq (t - 1)] with ω hI hV hR hR1
      dsimp [I, I0, V, R, Φ]; rw [hI, hV, hR, hR1]
    · filter_upwards [hB_rec' t, hR_eq t, hR_eq (t - 1)] with ω hB hR hR1
      dsimp [B, B0, R, Φ]; rw [hB, hR, hR1]

/-! ### Theorem 2: Combined S&P Returns and Earnings Model (Section 5.3, `simulator.tex:444-458`) -/

/-- **Theorem 2 (`simulator.tex:444-458`)**: If $L \ge 1$, $\beta_V, b \in (0, 1)$, and
$(Z_G(t), Z_V(t), U(t))$ are i.i.d. in $\mathbb{R}^3$ with mean zero, then the combined
S&P returns and earnings system (`eq:bubble-model`, `eq:earnings-vol`) admits a strictly
stationary version $(V, G, \overline{G}, H, Q)$ generated from positive earnings $E(t) > 0$. -/
theorem theorem_bubble_model_stationary {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 1 ≤ L) (g cG c h b αV βV : ℝ)
    (hβV : 0 < βV ∧ βV < 1) (hb : 0 < b ∧ b < 1)
    {Z : ℤ → Ω → (Fin 3 → ℝ)} (hZ_meas : ∀ t, Measurable (Z t))
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_int : Integrable (Z 0) μ) :
    ∃ (E EBar G GBar H Q V : ℤ → Ω → ℝ),
      (∀ t, Measurable (E t) ∧ Measurable (EBar t) ∧ Measurable (G t) ∧
        Measurable (GBar t) ∧ Measurable (H t) ∧ Measurable (Q t) ∧ Measurable (V t)) ∧
      BubbleEarningsEquations μ L g cG c h b αV βV
        (fun t ω ↦ Z t ω 0) (fun t ω ↦ Z t ω 1) (fun t ω ↦ Z t ω 2)
        E EBar G GBar H Q V ∧
      IsStrictlyStationary (fun t ω ↦ (V t ω, G t ω, GBar t ω, H t ω, Q t ω)) μ := by
  let E3 := Fin 3 → ℝ
  let Φ : Ω → (ℤ → E3) := fun ω t ↦ Z t ω
  let ν : Measure (ℤ → E3) := Measure.infinitePi fun _ : ℤ ↦ μ.map (Z 0)
  have hΦ : MeasurePreserving Φ μ ν :=
    measurePreserving_path_of_iIndepFun hZ_meas hZ_indep hZ_ident
  have hT : MeasurePreserving (intShift E3) ν ν :=
    measurePreserving_intShift_infinitePi_const (μ.map (Z 0))
  let δV0 : ℤ → (ℤ → E3) → ℝ := fun t x ↦ αV + x t 1
  let δH0 : ℤ → (ℤ → E3) → ℝ := fun t x ↦ (1 - b) * h + x t 2
  let logV0 : ℤ → (ℤ → E3) → ℝ := ar1CausalSeries βV δV0
  let V0 : ℤ → (ℤ → E3) → ℝ := fun t x ↦ Real.exp (logV0 t x)
  let G0 : ℤ → (ℤ → E3) → ℝ := fun t x ↦ g * V0 t x + cG + V0 t x * x t 0
  let GBar0 : ℤ → (ℤ → E3) → ℝ := fun t x ↦ avgGrowthOfGrowth L (fun s ↦ G0 s x) t
  let H0 : ℤ → (ℤ → E3) → ℝ := ar1CausalSeries b δH0
  let Q0 : ℤ → (ℤ → E3) → ℝ := fun t x ↦ H0 t x - H0 (t - 1) x + c + GBar0 t x
  have hcoord_meas : ∀ (j : Fin 3) (t : ℤ), Measurable (fun x : ℤ → E3 ↦ x t j) :=
    fun j t ↦ (measurable_pi_apply j).comp (measurable_pi_apply t)
  have hlogV0_meas : ∀ t, Measurable (logV0 t) := fun t ↦
    measurable_ar1CausalSeries βV (fun s ↦ measurable_const.add (hcoord_meas 1 s)) t
  have hV0_meas : ∀ t, Measurable (V0 t) := fun t ↦ Real.measurable_exp.comp (hlogV0_meas t)
  have hG0_meas : ∀ t, Measurable (G0 t) := fun t ↦
    ((measurable_const.mul (hV0_meas t)).add measurable_const).add
      ((hV0_meas t).mul (hcoord_meas 0 t))
  have hGBar0_meas : ∀ t, Measurable (GBar0 t) := fun t ↦ by
    unfold GBar0 avgGrowthOfGrowth
    refine (Real.measurable_log.comp (Finset.measurable_sum _ fun s _ ↦
      Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦ hG0_meas _))).sub
      (Real.measurable_log.comp (Finset.measurable_sum _ fun s _ ↦
        Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦ hG0_meas _)))
  have hH0_meas : ∀ t, Measurable (H0 t) := fun t ↦
    measurable_ar1CausalSeries b (fun s ↦ measurable_const.add (hcoord_meas 2 s)) t
  have hQ0_meas : ∀ t, Measurable (Q0 t) := fun t ↦
    (((hH0_meas t).sub (hH0_meas (t - 1))).add measurable_const).add (hGBar0_meas t)
  have hlogV0_eq : IsShiftEquivariant (intShift E3) logV0 :=
    isShiftEquivariant_ar1CausalSeries βV fun t x ↦ by simp [δV0, intShift_apply]
  have hV0_eq : IsShiftEquivariant (intShift E3) V0 := hlogV0_eq.comp Real.exp
  have hG0_eq : IsShiftEquivariant (intShift E3) G0 := fun t x ↦ by
    dsimp only [G0]
    rw [hV0_eq t x]
    rfl
  have hGBar0_eq : IsShiftEquivariant (intShift E3) GBar0 := fun t x ↦ by
    simp only [GBar0, avgGrowthOfGrowth]
    congr 2
    · refine Finset.sum_congr rfl fun s _ ↦ congrArg Real.exp (Finset.sum_congr rfl fun j _ ↦ ?_)
      have h1 : t + 1 - (s : ℤ) - (j : ℤ) = (t - (s : ℤ) - (j : ℤ)) + 1 := by ring
      rw [h1, hG0_eq]
    · refine Finset.sum_congr rfl fun s _ ↦ congrArg Real.exp (Finset.sum_congr rfl fun j _ ↦ ?_)
      have h1 : t + 1 - 1 - (s : ℤ) - (j : ℤ) = (t - 1 - (s : ℤ) - (j : ℤ)) + 1 := by ring
      rw [h1, hG0_eq]
  have hH0_eq : IsShiftEquivariant (intShift E3) H0 :=
    isShiftEquivariant_ar1CausalSeries b fun t x ↦ by simp [δH0, intShift_apply]
  have hQ0_eq : IsShiftEquivariant (intShift E3) Q0 := fun t x ↦ by
    dsimp only [Q0]
    rw [hH0_eq t x, hH0_eq.sub_one t x, hGBar0_eq t x]
  let tuple0 : ℤ → (ℤ → E3) → ℝ × ℝ × ℝ × ℝ × ℝ := fun t x ↦
    (V0 t x, G0 t x, GBar0 t x, H0 t x, Q0 t x)
  have htuple0_meas : ∀ t, Measurable (tuple0 t) := fun t ↦
    (hV0_meas t).prodMk ((hG0_meas t).prodMk ((hGBar0_meas t).prodMk
      ((hH0_meas t).prodMk (hQ0_meas t))))
  have htuple0_eq : IsShiftEquivariant (intShift E3) tuple0 :=
    hV0_eq.prod (hG0_eq.prod (hGBar0_eq.prod (hH0_eq.prod hQ0_eq)))
  have htuple0_stat : IsStrictlyStationary tuple0 ν :=
    isStrictlyStationary_of_measurePreserving hT htuple0_meas htuple0_eq
  let V : ℤ → Ω → ℝ := fun t ω ↦ V0 t (Φ ω)
  let G : ℤ → Ω → ℝ := fun t ω ↦ G0 t (Φ ω)
  let GBar : ℤ → Ω → ℝ := fun t ω ↦ GBar0 t (Φ ω)
  let H : ℤ → Ω → ℝ := fun t ω ↦ H0 t (Φ ω)
  let Q : ℤ → Ω → ℝ := fun t ω ↦ Q0 t (Φ ω)
  let E0 : Ω → ℝ := fun ω ↦
    Real.exp (-H 0 ω) / trailingAvgEarnings L (earningsOfGrowth 1 (fun s ↦ G s ω)) 0
  let E : ℤ → Ω → ℝ := fun t ω ↦ earningsOfGrowth (E0 ω) (fun s ↦ G s ω) t
  let EBar : ℤ → Ω → ℝ := fun t ω ↦ trailingAvgEarnings L (fun s ↦ E s ω) t
  have hE1_pos : ∀ ω, 0 < trailingAvgEarnings L (earningsOfGrowth 1 (fun s ↦ G s ω)) 0 := by
    intro ω
    simp only [trailingAvgEarnings_apply]
    refine mul_pos (inv_pos.mpr (by exact_mod_cast (by omega : 0 < L))) ?_
    exact Finset.sum_pos (fun s _ ↦ earningsOfGrowth_pos zero_lt_one _ _)
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hE0_pos : ∀ ω, 0 < E0 ω := fun ω ↦ div_pos (Real.exp_pos _) (hE1_pos ω)
  have hE_meas : ∀ t, Measurable (E t) := by
    intro t
    have hG_m : ∀ s, Measurable (G s) := fun s ↦ (hG0_meas s).comp hΦ.measurable
    have hE1_m : Measurable (fun ω ↦
        trailingAvgEarnings L (earningsOfGrowth 1 (fun s ↦ G s ω)) 0) := by
      simp only [trailingAvgEarnings_apply, earningsOfGrowth]
      refine measurable_const.mul (Finset.measurable_sum _ fun s _ ↦
        measurable_const.mul (Real.measurable_exp.comp ?_))
      by_cases hs : 0 ≤ (0 - (s : ℤ))
      · simp only [hs, ↓reduceIte]
        exact Finset.measurable_sum _ fun k _ ↦ hG_m _
      · simp only [hs, ↓reduceIte]
        exact (Finset.measurable_sum _ fun k _ ↦ hG_m _).neg
    have hE0_m : Measurable E0 :=
      (Real.measurable_exp.comp ((hH0_meas 0).comp hΦ.measurable).neg).div hE1_m
    simp only [E, earningsOfGrowth]
    refine hE0_m.mul (Real.measurable_exp.comp ?_)
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]
      exact Finset.measurable_sum _ fun k _ ↦ hG_m _
    · simp only [ht, ↓reduceIte]
      exact (Finset.measurable_sum _ fun k _ ↦ hG_m _).neg
  have hEBar_meas : ∀ t, Measurable (EBar t) := fun t ↦
    measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hE_meas _)
  have hZ_comp_meas : ∀ j : Fin 3, ∀ t : ℤ, Measurable (fun ω ↦ Z t ω j) :=
    fun j t ↦ (measurable_pi_apply j).comp (hZ_meas t)
  have hZ_comp_int : ∀ j : Fin 3, Integrable (fun ω ↦ Z 0 ω j) μ := fun j ↦ by
    have hev : (fun ω ↦ Z 0 ω j) = (ContinuousLinearMap.proj (R := ℝ) j) ∘ Z 0 := rfl
    rw [hev]
    exact (ContinuousLinearMap.proj (R := ℝ) j).integrable_comp hZ_int
  have hβV_abs : |βV| < 1 := abs_lt.mpr ⟨by linarith [hβV.1], hβV.2⟩
  have hb_abs : |b| < 1 := abs_lt.mpr ⟨by linarith [hb.1], hb.2⟩
  let δV : ℤ → Ω → ℝ := fun t ω ↦ αV + Z t ω 1
  let δH : ℤ → Ω → ℝ := fun t ω ↦ (1 - b) * h + Z t ω 2
  have hδV_stat : IsStrictlyStationary δV μ :=
    (isStrictlyStationary_of_measurePreserving hT
      (fun t ↦ measurable_const.add (hcoord_meas 1 t))
      (fun t x ↦ by simp [intShift_apply])).comp_measurePreserving
      (fun t ↦ measurable_const.add (hcoord_meas 1 t)) hΦ
  have hδH_stat : IsStrictlyStationary δH μ :=
    (isStrictlyStationary_of_measurePreserving hT
      (fun t ↦ measurable_const.add (hcoord_meas 2 t))
      (fun t x ↦ by simp [intShift_apply])).comp_measurePreserving
      (fun t ↦ measurable_const.add (hcoord_meas 2 t)) hΦ
  have hAR_V := lemma_AR (δ := δV) hβV_abs
    (fun t ↦ measurable_const.add (hZ_comp_meas 1 t)) hδV_stat
    ((integrable_const αV).add (hZ_comp_int 1))
  have hAR_H := lemma_AR (δ := δH) hb_abs
    (fun t ↦ measurable_const.add (hZ_comp_meas 2 t)) hδH_stat
    ((integrable_const ((1 - b) * h)).add (hZ_comp_int 2))
  refine ⟨E, EBar, G, GBar, H, Q, V, ?_, ?_, ?_⟩
  · intro t
    exact ⟨hE_meas t, hEBar_meas t, (hG0_meas t).comp hΦ.measurable,
      (hGBar0_meas t).comp hΦ.measurable, (hH0_meas t).comp hΦ.measurable,
      (hQ0_meas t).comp hΦ.measurable, (hV0_meas t).comp hΦ.measurable⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact Filter.Eventually.of_forall fun ω ↦
        ⟨earningsOfGrowth_pos (hE0_pos ω) _ t, Real.exp_pos _⟩
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · intro t
      exact Filter.Eventually.of_forall fun ω ↦
        (earningsGrowth_earningsOfGrowth (hE0_pos ω) (fun s ↦ G s ω) t).symm
    · intro t
      exact Filter.Eventually.of_forall fun ω ↦
        (avgEarningsGrowth_earningsOfGrowth hL (hE0_pos ω) (fun s ↦ G s ω) t).symm
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · intro t
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hEBar0 : EBar 0 ω = Real.exp (-H 0 ω) := by
        have hsum_eq : trailingAvgEarnings L (fun s ↦ E s ω) 0 =
            E0 ω * trailingAvgEarnings L (earningsOfGrowth 1 (fun s ↦ G s ω)) 0 := by
          simp only [E, trailingAvgEarnings_apply]
          have hterm : ∀ s ∈ Finset.range L,
              earningsOfGrowth (E0 ω) (fun j ↦ G j ω) (0 - (s : ℤ)) =
                E0 ω * earningsOfGrowth 1 (fun j ↦ G j ω) (0 - (s : ℤ)) := fun s _ ↦ by
            rw [← mul_one (E0 ω), earningsOfGrowth_const_mul, mul_one]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          ring
        change trailingAvgEarnings L (fun s ↦ E s ω) 0 = Real.exp (-H 0 ω)
        rw [hsum_eq]
        dsimp only [E0]
        exact div_mul_cancel₀ _ (ne_of_gt (hE1_pos ω))
      have htel : ∀ k : ℕ,
          H (k : ℤ) ω - H 0 ω =
            (∑ s ∈ Finset.range k, Q ((s : ℤ) + 1) ω) -
              (Real.log (EBar (k : ℤ) ω) - Real.log (EBar 0 ω)) - c * (k : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hsplit : H (((k + 1 : ℕ) : ℤ)) ω - H 0 ω =
              (H (((k + 1 : ℕ) : ℤ)) ω - H (k : ℤ) ω) + (H (k : ℤ) ω - H 0 ω) := by ring
          rw [hsplit, ih, Finset.sum_range_succ]
          have hstepQ : Q ((k : ℤ) + 1) ω =
              H ((k : ℤ) + 1) ω - H (k : ℤ) ω + c + GBar ((k : ℤ) + 1) ω := by
            simp only [Q, Q0, H, GBar, add_sub_cancel_right]
          have hstepG : GBar ((k : ℤ) + 1) ω =
              Real.log (EBar ((k : ℤ) + 1) ω) - Real.log (EBar (k : ℤ) ω) := by
            change avgGrowthOfGrowth L (fun s ↦ G s ω) ((k : ℤ) + 1) =
              Real.log (EBar ((k : ℤ) + 1) ω) - Real.log (EBar (k : ℤ) ω)
            rw [← avgEarningsGrowth_earningsOfGrowth hL (hE0_pos ω) (fun s ↦ G s ω) ((k : ℤ) + 1)]
            simp [avgEarningsGrowth_apply, EBar, E]
          have hcast : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
          rw [hcast, hstepQ, hstepG]
          push_cast
          ring
      have h0_log : Real.log (EBar 0 ω) = -H 0 ω := by rw [hEBar0, Real.log_exp]
      have hk := htel t
      rw [h0_log] at hk
      simp only [valuationMeasure_apply]
      linarith
    · intro t
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change H t ω - H (t - 1) ω = (H t ω - H (t - 1) ω + c + GBar t ω) - GBar t ω - c
      ring
    · intro t
      filter_upwards [hAR_H.2.2.2.1 t] with ω hω
      change ar1CausalSeries b δH t ω - h = b * (ar1CausalSeries b δH (t - 1) ω - h) + Z t ω 2
      rw [hω]
      dsimp [δH]
      ring
    · intro t
      filter_upwards [hAR_V.2.2.2.1 t] with ω hω
      change Real.log (Real.exp (ar1CausalSeries βV δV t ω)) =
        αV + βV * Real.log (Real.exp (ar1CausalSeries βV δV (t - 1) ω)) + Z t ω 1
      rw [Real.log_exp, Real.log_exp, hω]
      dsimp [δV]
      ring
  · exact htuple0_stat.comp_measurePreserving htuple0_meas hΦ

/-! ### Theorem 3: Complete Three-Asset Four-Factor Model (Section 6.5, `simulator.tex:683-749`) -/

/-- **Theorem 3 (`thm:new` / `thm:main`, `simulator.tex:683-749`)**: If $L \ge 1$,
$k_Q \in (0, 2)$, $\beta_R, \beta_S, \beta_V \in (-1, 1)$, and
$(Z_Q(t), Z_I(t), Z_B(t), Z_G(t), Z_R(t), Z_S(t), Z_V(t))$ are i.i.d. in $\mathbb{R}^7$ with
mean zero, then the complete extended system $(V, R, S, G, \overline{G}, H, Q, I, B)$
(`eq:complete-returns`, `eq:complete-factors`, `eq:extended-system`) has a strictly stationary
version. -/
theorem theorem_main_model_stationary {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 1 ≤ L)
    (aQ bQ cQ dQ kQ aI bI cI dI kI aB dB aV βV aR βR aS βS aG bG cG dG c : ℝ)
    (hkQ : 0 < kQ ∧ kQ < 2)
    (hβR : -1 < βR ∧ βR < 1) (hβS : -1 < βS ∧ βS < 1) (hβV : -1 < βV ∧ βV < 1)
    {Z : ℤ → Ω → (Fin 7 → ℝ)} (hZ_meas : ∀ t, Measurable (Z t))
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_int : Integrable (Z 0) μ) :
    ∃ (V R S E EBar G GBar H Q I B : ℤ → Ω → ℝ),
      (∀ t, Measurable (V t) ∧ Measurable (R t) ∧ Measurable (S t) ∧ Measurable (E t) ∧
        Measurable (EBar t) ∧ Measurable (G t) ∧ Measurable (GBar t) ∧
        Measurable (H t) ∧ Measurable (Q t) ∧ Measurable (I t) ∧ Measurable (B t)) ∧
      CompleteAssetEquations μ L aQ bQ cQ dQ kQ aI bI cI dI kI aB dB aV βV aR βR aS βS
        aG bG cG dG c
        (fun t ω ↦ Z t ω 0) (fun t ω ↦ Z t ω 1) (fun t ω ↦ Z t ω 2)
        (fun t ω ↦ Z t ω 3) (fun t ω ↦ Z t ω 4) (fun t ω ↦ Z t ω 5)
        (fun t ω ↦ Z t ω 6) V R S E EBar G GBar H Q I B ∧
      IsStrictlyStationary
        (fun t ω ↦ (V t ω, R t ω, S t ω, G t ω, GBar t ω, H t ω, Q t ω, I t ω, B t ω)) μ := by
  let E7 := Fin 7 → ℝ
  let Φ : Ω → (ℤ → E7) := fun ω t ↦ Z t ω
  let ν : Measure (ℤ → E7) := Measure.infinitePi fun _ : ℤ ↦ μ.map (Z 0)
  have hΦ : MeasurePreserving Φ μ ν :=
    measurePreserving_path_of_iIndepFun hZ_meas hZ_indep hZ_ident
  have hT : MeasurePreserving (intShift E7) ν ν :=
    measurePreserving_intShift_infinitePi_const (μ.map (Z 0))
  let δV0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦ aV + x t 6
  let δR0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦ aR + x t 4
  let δS0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦ aS + x t 5
  let logV0 : ℤ → (ℤ → E7) → ℝ := ar1CausalSeries βV δV0
  let logR0 : ℤ → (ℤ → E7) → ℝ := ar1CausalSeries βR δR0
  let S0 : ℤ → (ℤ → E7) → ℝ := ar1CausalSeries βS δS0
  let V0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦ Real.exp (logV0 t x)
  let R0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦ Real.exp (logR0 t x)
  let G0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦
    aG + bG * V0 t x - cG * S0 (t - 1) x - dG * (R0 t x - R0 (t - 1) x) + V0 t x * x t 3
  let GBar0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦ avgGrowthOfGrowth L (fun s ↦ G0 s x) t
  let F0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦
    aQ + c + bQ * V0 t x - cQ * S0 (t - 1) x - dQ * (R0 t x - R0 (t - 1) x) +
      V0 t x * x t 0 - GBar0 t x
  let H0 : ℤ → (ℤ → E7) → ℝ := ar1CausalSeries (1 - kQ) F0
  let Q0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦
    aQ + bQ * V0 t x - cQ * S0 (t - 1) x - dQ * (R0 t x - R0 (t - 1) x) -
      kQ * H0 (t - 1) x + V0 t x * x t 0
  let I0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦
    aI + bI * V0 t x - cI * S0 (t - 1) x - dI * (R0 t x - R0 (t - 1) x) -
      kI * H0 (t - 1) x + V0 t x * x t 1
  let B0 : ℤ → (ℤ → E7) → ℝ := fun t x ↦
    0.01 * R0 (t - 1) x - aB - dB * (R0 t x - R0 (t - 1) x) + x t 2
  have hcoord_meas : ∀ (j : Fin 7) (t : ℤ), Measurable (fun x : ℤ → E7 ↦ x t j) :=
    fun j t ↦ (measurable_pi_apply j).comp (measurable_pi_apply t)
  have hlogV0_meas : ∀ t, Measurable (logV0 t) := fun t ↦
    measurable_ar1CausalSeries βV (fun s ↦ measurable_const.add (hcoord_meas 6 s)) t
  have hlogR0_meas : ∀ t, Measurable (logR0 t) := fun t ↦
    measurable_ar1CausalSeries βR (fun s ↦ measurable_const.add (hcoord_meas 4 s)) t
  have hS0_meas : ∀ t, Measurable (S0 t) := fun t ↦
    measurable_ar1CausalSeries βS (fun s ↦ measurable_const.add (hcoord_meas 5 s)) t
  have hV0_meas : ∀ t, Measurable (V0 t) := fun t ↦ Real.measurable_exp.comp (hlogV0_meas t)
  have hR0_meas : ∀ t, Measurable (R0 t) := fun t ↦ Real.measurable_exp.comp (hlogR0_meas t)
  have hG0_meas : ∀ t, Measurable (G0 t) := fun t ↦
    (((measurable_const.add (measurable_const.mul (hV0_meas t))).sub
      (measurable_const.mul (hS0_meas (t - 1)))).sub
      (measurable_const.mul ((hR0_meas t).sub (hR0_meas (t - 1))))).add
      ((hV0_meas t).mul (hcoord_meas 3 t))
  have hGBar0_meas : ∀ t, Measurable (GBar0 t) := fun t ↦ by
    unfold GBar0 avgGrowthOfGrowth
    refine (Real.measurable_log.comp (Finset.measurable_sum _ fun s _ ↦
      Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦ hG0_meas _))).sub
      (Real.measurable_log.comp (Finset.measurable_sum _ fun s _ ↦
        Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦ hG0_meas _)))
  have hF0_meas : ∀ t, Measurable (F0 t) := fun t ↦
    ((((measurable_const.add (measurable_const.mul (hV0_meas t))).sub
      (measurable_const.mul (hS0_meas (t - 1)))).sub
      (measurable_const.mul ((hR0_meas t).sub (hR0_meas (t - 1))))).add
      ((hV0_meas t).mul (hcoord_meas 0 t))).sub (hGBar0_meas t)
  have hH0_meas : ∀ t, Measurable (H0 t) := fun t ↦
    measurable_ar1CausalSeries (1 - kQ) hF0_meas t
  have hQ0_meas : ∀ t, Measurable (Q0 t) := fun t ↦
    ((((measurable_const.add (measurable_const.mul (hV0_meas t))).sub
      (measurable_const.mul (hS0_meas (t - 1)))).sub
      (measurable_const.mul ((hR0_meas t).sub (hR0_meas (t - 1))))).sub
      (measurable_const.mul (hH0_meas (t - 1)))).add ((hV0_meas t).mul (hcoord_meas 0 t))
  have hI0_meas : ∀ t, Measurable (I0 t) := fun t ↦
    ((((measurable_const.add (measurable_const.mul (hV0_meas t))).sub
      (measurable_const.mul (hS0_meas (t - 1)))).sub
      (measurable_const.mul ((hR0_meas t).sub (hR0_meas (t - 1))))).sub
      (measurable_const.mul (hH0_meas (t - 1)))).add ((hV0_meas t).mul (hcoord_meas 1 t))
  have hB0_meas : ∀ t, Measurable (B0 t) := fun t ↦
    (((measurable_const.mul (hR0_meas (t - 1))).sub measurable_const).sub
      (measurable_const.mul ((hR0_meas t).sub (hR0_meas (t - 1))))).add (hcoord_meas 2 t)
  have hcoord_eq : ∀ j : Fin 7, IsShiftEquivariant (intShift E7) (fun t (x : ℤ → E7) ↦ x t j) :=
    fun _ _ _ ↦ rfl
  have hlogV0_eq : IsShiftEquivariant (intShift E7) logV0 :=
    isShiftEquivariant_ar1CausalSeries βV fun t x ↦ by simp [δV0, intShift_apply]
  have hlogR0_eq : IsShiftEquivariant (intShift E7) logR0 :=
    isShiftEquivariant_ar1CausalSeries βR fun t x ↦ by simp [δR0, intShift_apply]
  have hS0_eq : IsShiftEquivariant (intShift E7) S0 :=
    isShiftEquivariant_ar1CausalSeries βS fun t x ↦ by simp [δS0, intShift_apply]
  have hV0_eq : IsShiftEquivariant (intShift E7) V0 := hlogV0_eq.comp Real.exp
  have hR0_eq : IsShiftEquivariant (intShift E7) R0 := hlogR0_eq.comp Real.exp
  have hG0_eq : IsShiftEquivariant (intShift E7) G0 := fun t x ↦ by
    dsimp only [G0]
    rw [hV0_eq t x, hS0_eq.sub_one t x, hR0_eq t x, hR0_eq.sub_one t x]
    simp only [intShift_apply]
  have hGBar0_eq : IsShiftEquivariant (intShift E7) GBar0 := fun t x ↦ by
    simp only [GBar0, avgGrowthOfGrowth]
    congr 2
    · refine Finset.sum_congr rfl fun s _ ↦ congrArg Real.exp (Finset.sum_congr rfl fun j _ ↦ ?_)
      have h1 : t + 1 - (s : ℤ) - (j : ℤ) = (t - (s : ℤ) - (j : ℤ)) + 1 := by ring
      rw [h1, hG0_eq]
    · refine Finset.sum_congr rfl fun s _ ↦ congrArg Real.exp (Finset.sum_congr rfl fun j _ ↦ ?_)
      have h1 : t + 1 - 1 - (s : ℤ) - (j : ℤ) = (t - 1 - (s : ℤ) - (j : ℤ)) + 1 := by ring
      rw [h1, hG0_eq]
  have hF0_eq : IsShiftEquivariant (intShift E7) F0 := fun t x ↦ by
    dsimp only [F0]
    rw [hV0_eq t x, hS0_eq.sub_one t x, hR0_eq t x, hR0_eq.sub_one t x, hGBar0_eq t x]
    simp only [intShift_apply]
  have hH0_eq : IsShiftEquivariant (intShift E7) H0 :=
    isShiftEquivariant_ar1CausalSeries (1 - kQ) hF0_eq
  have hQ0_eq : IsShiftEquivariant (intShift E7) Q0 := fun t x ↦ by
    dsimp only [Q0]
    rw [hV0_eq t x, hS0_eq.sub_one t x, hR0_eq t x, hR0_eq.sub_one t x, hH0_eq.sub_one t x]
    simp only [intShift_apply]
  have hI0_eq : IsShiftEquivariant (intShift E7) I0 := fun t x ↦ by
    dsimp only [I0]
    rw [hV0_eq t x, hS0_eq.sub_one t x, hR0_eq t x, hR0_eq.sub_one t x, hH0_eq.sub_one t x]
    simp only [intShift_apply]
  have hB0_eq : IsShiftEquivariant (intShift E7) B0 := fun t x ↦ by
    dsimp only [B0]
    rw [hR0_eq t x, hR0_eq.sub_one t x]
    simp only [intShift_apply]
  let tuple0 : ℤ → (ℤ → E7) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun t x ↦
    (V0 t x, R0 t x, S0 t x, G0 t x, GBar0 t x, H0 t x, Q0 t x, I0 t x, B0 t x)
  have htuple0_meas : ∀ t, Measurable (tuple0 t) := fun t ↦
    (hV0_meas t).prodMk ((hR0_meas t).prodMk ((hS0_meas t).prodMk ((hG0_meas t).prodMk
      ((hGBar0_meas t).prodMk ((hH0_meas t).prodMk ((hQ0_meas t).prodMk
        ((hI0_meas t).prodMk (hB0_meas t))))))))
  have htuple0_eq : IsShiftEquivariant (intShift E7) tuple0 :=
    hV0_eq.prod (hR0_eq.prod (hS0_eq.prod (hG0_eq.prod
      (hGBar0_eq.prod (hH0_eq.prod (hQ0_eq.prod (hI0_eq.prod hB0_eq)))))))
  have htuple0_stat : IsStrictlyStationary tuple0 ν :=
    isStrictlyStationary_of_measurePreserving hT htuple0_meas htuple0_eq
  let V : ℤ → Ω → ℝ := fun t ω ↦ V0 t (Φ ω)
  let R : ℤ → Ω → ℝ := fun t ω ↦ R0 t (Φ ω)
  let S : ℤ → Ω → ℝ := fun t ω ↦ S0 t (Φ ω)
  let G : ℤ → Ω → ℝ := fun t ω ↦ G0 t (Φ ω)
  let GBar : ℤ → Ω → ℝ := fun t ω ↦ GBar0 t (Φ ω)
  let F : ℤ → Ω → ℝ := fun t ω ↦ F0 t (Φ ω)
  let H : ℤ → Ω → ℝ := fun t ω ↦ H0 t (Φ ω)
  let Q : ℤ → Ω → ℝ := fun t ω ↦ Q0 t (Φ ω)
  let I : ℤ → Ω → ℝ := fun t ω ↦ I0 t (Φ ω)
  let B : ℤ → Ω → ℝ := fun t ω ↦ B0 t (Φ ω)
  let E : ℤ → Ω → ℝ := fun t ω ↦ earningsOfGrowth 1 (fun s ↦ G s ω) t
  let EBar : ℤ → Ω → ℝ := fun t ω ↦ trailingAvgEarnings L (fun s ↦ E s ω) t
  have hG_meas : ∀ t, Measurable (G t) := fun t ↦ (hG0_meas t).comp hΦ.measurable
  have hE_meas : ∀ t, Measurable (E t) := by
    intro t
    simp only [E, earningsOfGrowth, one_mul]
    refine Real.measurable_exp.comp ?_
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]
      exact Finset.measurable_sum _ fun k _ ↦ hG_meas _
    · simp only [ht, ↓reduceIte]
      exact (Finset.measurable_sum _ fun k _ ↦ hG_meas _).neg
  have hEBar_meas : ∀ t, Measurable (EBar t) := fun t ↦
    measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hE_meas _)
  have hZ_comp_meas : ∀ j : Fin 7, ∀ t : ℤ, Measurable (fun ω ↦ Z t ω j) :=
    fun j t ↦ (measurable_pi_apply j).comp (hZ_meas t)
  have hZ_comp_stat : ∀ j : Fin 7, IsStrictlyStationary (fun t ω ↦ Z t ω j) μ := fun j ↦
    (isStrictlyStationary_of_measurePreserving hT (hcoord_meas j)
      (hcoord_eq j)).comp_measurePreserving (hcoord_meas j) hΦ
  have hZ_comp_int : ∀ j : Fin 7, Integrable (fun ω ↦ Z 0 ω j) μ := fun j ↦ by
    have hev : (fun ω ↦ Z 0 ω j) = (ContinuousLinearMap.proj (R := ℝ) j) ∘ Z 0 := rfl
    rw [hev]
    exact (ContinuousLinearMap.proj (R := ℝ) j).integrable_comp hZ_int
  have hβV_abs : |βV| < 1 := abs_lt.mpr ⟨hβV.1, hβV.2⟩
  have hβR_abs : |βR| < 1 := abs_lt.mpr ⟨hβR.1, hβR.2⟩
  have hβS_abs : |βS| < 1 := abs_lt.mpr ⟨hβS.1, hβS.2⟩
  let δV : ℤ → Ω → ℝ := fun t ω ↦ aV + Z t ω 6
  let δR : ℤ → Ω → ℝ := fun t ω ↦ aR + Z t ω 4
  let δS : ℤ → Ω → ℝ := fun t ω ↦ aS + Z t ω 5
  have hδV_stat : IsStrictlyStationary δV μ :=
    (isStrictlyStationary_of_measurePreserving hT
      (fun t ↦ measurable_const.add (hcoord_meas 6 t))
      (fun t x ↦ by simp [intShift_apply])).comp_measurePreserving
      (fun t ↦ measurable_const.add (hcoord_meas 6 t)) hΦ
  have hδR_stat : IsStrictlyStationary δR μ :=
    (isStrictlyStationary_of_measurePreserving hT
      (fun t ↦ measurable_const.add (hcoord_meas 4 t))
      (fun t x ↦ by simp [intShift_apply])).comp_measurePreserving
      (fun t ↦ measurable_const.add (hcoord_meas 4 t)) hΦ
  have hδS_stat : IsStrictlyStationary δS μ :=
    (isStrictlyStationary_of_measurePreserving hT
      (fun t ↦ measurable_const.add (hcoord_meas 5 t))
      (fun t x ↦ by simp [intShift_apply])).comp_measurePreserving
      (fun t ↦ measurable_const.add (hcoord_meas 5 t)) hΦ
  have hAR_V := lemma_AR (δ := δV) hβV_abs
    (fun t ↦ measurable_const.add (hZ_comp_meas 6 t)) hδV_stat
    ((integrable_const aV).add (hZ_comp_int 6))
  have hAR_R := lemma_AR (δ := δR) hβR_abs
    (fun t ↦ measurable_const.add (hZ_comp_meas 4 t)) hδR_stat
    ((integrable_const aR).add (hZ_comp_int 4))
  have hAR_S := lemma_AR (δ := δS) hβS_abs
    (fun t ↦ measurable_const.add (hZ_comp_meas 5 t)) hδS_stat
    ((integrable_const aS).add (hZ_comp_int 5))
  have hlogV_int : ∀ t, Integrable (fun ω ↦ phiLogPos |V t ω|) μ := by
    intro t
    have hev : (fun ω ↦ phiLogPos |V t ω|) =
        fun ω ↦ phiLogPos (Real.exp (ar1CausalSeries βV δV t ω)) := by
      ext ω; rw [abs_of_pos (Real.exp_pos _)]; rfl
    rw [hev]
    exact integrable_phiLogPos_exp_of_integrable (hAR_V.2.1 t)
  have hlogR_int : ∀ t, Integrable (fun ω ↦ phiLogPos |R t ω|) μ := by
    intro t
    have hev : (fun ω ↦ phiLogPos |R t ω|) =
        fun ω ↦ phiLogPos (Real.exp (ar1CausalSeries βR δR t ω)) := by
      ext ω; rw [abs_of_pos (Real.exp_pos _)]; rfl
    rw [hev]
    exact integrable_phiLogPos_exp_of_integrable (hAR_R.2.1 t)
  have hlogS_int : ∀ t, Integrable (fun ω ↦ phiLogPos |S t ω|) μ :=
    fun t ↦ integrable_phiLogPos_of_integrable (hAR_S.2.1 t)
  have hlogZ_int : ∀ (j : Fin 7) (t : ℤ), Integrable (fun ω ↦ phiLogPos |Z t ω j|) μ := by
    intro j t
    have hid := (hZ_comp_stat j).identDistrib (hZ_comp_meas j) t 0
    exact integrable_phiLogPos_of_integrable (hid.integrable_iff.mpr (hZ_comp_int j))
  have hV_meas : ∀ t, Measurable (V t) := fun t ↦ (hV0_meas t).comp hΦ.measurable
  have hR_meas : ∀ t, Measurable (R t) := fun t ↦ (hR0_meas t).comp hΦ.measurable
  have hS_meas : ∀ t, Measurable (S t) := fun t ↦ (hS0_meas t).comp hΦ.measurable
  have hlogG_int : ∀ t, Integrable (fun ω ↦ phiLogPos |G t ω|) μ := by
    intro t
    have h1 := integrable_phiLogPos_of_integrable (integrable_const aG (μ := μ))
    have h2 := integrable_phiLogPos_const_mul (c := bG)
      (hV_meas t).aestronglyMeasurable (hlogV_int t)
    have h3 := integrable_phiLogPos_const_mul (c := -cG) (hS_meas (t - 1)).aestronglyMeasurable
      (hlogS_int (t - 1))
    have h4 := integrable_phiLogPos_const_mul (c := -dG)
      (hR_meas t).aestronglyMeasurable (hlogR_int t)
    have h5 := integrable_phiLogPos_const_mul (c := dG) (hR_meas (t - 1)).aestronglyMeasurable
      (hlogR_int (t - 1))
    have h6 := (lemma_sum_product (hV_meas t).aestronglyMeasurable
      (hZ_comp_meas 3 t).aestronglyMeasurable (hlogV_int t) (hlogZ_int 3 t)).2
    have h12 := (lemma_sum_product aestronglyMeasurable_const
      ((hV_meas t).aestronglyMeasurable.const_mul bG) h1 h2).1
    have h34 := (lemma_sum_product ((hS_meas (t - 1)).aestronglyMeasurable.const_mul (-cG))
      ((hR_meas t).aestronglyMeasurable.const_mul (-dG)) h3 h4).1
    have h56 := (lemma_sum_product ((hR_meas (t - 1)).aestronglyMeasurable.const_mul dG)
      ((hV_meas t).mul (hZ_comp_meas 3 t)).aestronglyMeasurable h5 h6).1
    have h1234 := (lemma_sum_product
      (aestronglyMeasurable_const.add ((hV_meas t).aestronglyMeasurable.const_mul bG))
      (((hS_meas (t - 1)).aestronglyMeasurable.const_mul (-cG)).add
        ((hR_meas t).aestronglyMeasurable.const_mul (-dG))) h12 h34).1
    have hall := (lemma_sum_product
      ((aestronglyMeasurable_const.add ((hV_meas t).aestronglyMeasurable.const_mul bG)).add
        (((hS_meas (t - 1)).aestronglyMeasurable.const_mul (-cG)).add
          ((hR_meas t).aestronglyMeasurable.const_mul (-dG))))
      (((hR_meas (t - 1)).aestronglyMeasurable.const_mul dG).add
        ((hV_meas t).mul (hZ_comp_meas 3 t)).aestronglyMeasurable) h1234 h56).1
    refine hall.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.mul_apply]
    congr 2
    dsimp only [G, G0, V, V0, R, R0, S, S0, logV0, logR0, δV0, δR0, δS0, δV, δR, δS, Φ]
    ring
  have hlogGBar0_int : Integrable (fun ω ↦ phiLogPos |GBar 0 ω|) μ := by
    have heq : (fun ω ↦ phiLogPos |GBar 0 ω|) =
        fun ω ↦ phiLogPos |avgEarningsGrowth L (fun s ↦ E s ω) 0| := by
      ext ω
      dsimp only [GBar, GBar0, E, Φ]
      rw [avgEarningsGrowth_earningsOfGrowth hL zero_lt_one (fun s ↦ G0 s (Φ ω)) 0]
    rw [heq]
    refine integrable_phiLogPos_avgEarningsGrowth hL
      (fun s ↦ Filter.Eventually.of_forall fun _ ↦ earningsOfGrowth_pos zero_lt_one _ s)
      (fun s ↦ (hE_meas s).aestronglyMeasurable) 0 fun k _ ↦ ?_
    have hGk : ∀ ω, earningsGrowth (fun s ↦ E s ω) (0 - (k : ℤ)) = G (0 - (k : ℤ)) ω :=
      fun ω ↦ earningsGrowth_earningsOfGrowth zero_lt_one (fun s ↦ G s ω) (0 - (k : ℤ))
    exact (hlogG_int (0 - (k : ℤ))).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [E]; rw [hGk ω])
  have hlogF0_int : Integrable (fun ω ↦ max (Real.log |F 0 ω|) 0) μ := by
    have h1 := integrable_phiLogPos_of_integrable (integrable_const (aQ + c) (μ := μ))
    have h2 := integrable_phiLogPos_const_mul (c := bQ)
      (hV_meas 0).aestronglyMeasurable (hlogV_int 0)
    have h3 := integrable_phiLogPos_const_mul (c := -cQ) (hS_meas (-1)).aestronglyMeasurable
      (hlogS_int (-1))
    have h4 := integrable_phiLogPos_const_mul (c := -dQ)
      (hR_meas 0).aestronglyMeasurable (hlogR_int 0)
    have h5 := integrable_phiLogPos_const_mul (c := dQ) (hR_meas (-1)).aestronglyMeasurable
      (hlogR_int (-1))
    have h6 := (lemma_sum_product (hV_meas 0).aestronglyMeasurable
      (hZ_comp_meas 0 0).aestronglyMeasurable (hlogV_int 0) (hlogZ_int 0 0)).2
    have h7 := integrable_phiLogPos_const_mul (c := -1)
      ((hGBar0_meas 0).comp hΦ.measurable).aestronglyMeasurable hlogGBar0_int
    have h12 := (lemma_sum_product aestronglyMeasurable_const
      ((hV_meas 0).aestronglyMeasurable.const_mul bQ) h1 h2).1
    have h34 := (lemma_sum_product ((hS_meas (-1)).aestronglyMeasurable.const_mul (-cQ))
      ((hR_meas 0).aestronglyMeasurable.const_mul (-dQ)) h3 h4).1
    have h56 := (lemma_sum_product ((hR_meas (-1)).aestronglyMeasurable.const_mul dQ)
      ((hV_meas 0).mul (hZ_comp_meas 0 0)).aestronglyMeasurable h5 h6).1
    have h567 := (lemma_sum_product
      (((hR_meas (-1)).aestronglyMeasurable.const_mul dQ).add
        ((hV_meas 0).mul (hZ_comp_meas 0 0)).aestronglyMeasurable)
      (((hGBar0_meas 0).comp hΦ.measurable).aestronglyMeasurable.const_mul (-1)) h56 h7).1
    have h1234 := (lemma_sum_product
      (aestronglyMeasurable_const.add ((hV_meas 0).aestronglyMeasurable.const_mul bQ))
      (((hS_meas (-1)).aestronglyMeasurable.const_mul (-cQ)).add
        ((hR_meas 0).aestronglyMeasurable.const_mul (-dQ))) h12 h34).1
    have hall := (lemma_sum_product
      ((aestronglyMeasurable_const.add ((hV_meas 0).aestronglyMeasurable.const_mul bQ)).add
        (((hS_meas (-1)).aestronglyMeasurable.const_mul (-cQ)).add
          ((hR_meas 0).aestronglyMeasurable.const_mul (-dQ))))
      ((((hR_meas (-1)).aestronglyMeasurable.const_mul dQ).add
        ((hV_meas 0).mul (hZ_comp_meas 0 0)).aestronglyMeasurable).add
        (((hGBar0_meas 0).comp hΦ.measurable).aestronglyMeasurable.const_mul (-1))) h1234 h567).1
    refine hall.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [phiLogPos_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    congr 2
    dsimp only [F, F0, V, R, S, GBar, Φ]
    simp only [zero_sub]
    ring
  have hF_stat : IsStrictlyStationary F μ :=
    (isStrictlyStationary_of_measurePreserving hT hF0_meas hF0_eq).comp_measurePreserving
      hF0_meas hΦ
  have hkQ_abs : |1 - kQ| < 1 := abs_lt.mpr ⟨by linarith [hkQ.2], by linarith [hkQ.1]⟩
  have hAR_H := exists_stationary_ar1_of_integrable_logPos (F := F) hkQ_abs
    (fun t ↦ (hF0_meas t).comp hΦ.measurable) hF_stat hlogF0_int
  have hmeas_all : ∀ t, Measurable (V t) ∧ Measurable (R t) ∧ Measurable (S t) ∧
      Measurable (E t) ∧ Measurable (EBar t) ∧ Measurable (G t) ∧ Measurable (GBar t) ∧
      Measurable (H t) ∧ Measurable (Q t) ∧ Measurable (I t) ∧ Measurable (B t) := fun t ↦
    ⟨hV_meas t, hR_meas t, hS_meas t, hE_meas t, hEBar_meas t, hG_meas t,
      (hGBar0_meas t).comp hΦ.measurable, (hH0_meas t).comp hΦ.measurable,
      (hQ0_meas t).comp hΦ.measurable, (hI0_meas t).comp hΦ.measurable,
      (hB0_meas t).comp hΦ.measurable⟩
  have heq_all : CompleteAssetEquations μ L aQ bQ cQ dQ kQ aI bI cI dI kI aB dB aV βV aR βR aS βS
      aG bG cG dG c
      (fun t ω ↦ Z t ω 0) (fun t ω ↦ Z t ω 1) (fun t ω ↦ Z t ω 2)
      (fun t ω ↦ Z t ω 3) (fun t ω ↦ Z t ω 4) (fun t ω ↦ Z t ω 5)
      (fun t ω ↦ Z t ω 6) V R S E EBar G GBar H Q I B := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact Filter.Eventually.of_forall fun _ ↦
        ⟨Real.exp_pos _, Real.exp_pos _, earningsOfGrowth_pos zero_lt_one _ t⟩
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · intro t
      exact Filter.Eventually.of_forall fun ω ↦
        (earningsGrowth_earningsOfGrowth zero_lt_one (fun s ↦ G s ω) t).symm
    · intro t
      exact Filter.Eventually.of_forall fun ω ↦
        (avgEarningsGrowth_earningsOfGrowth hL zero_lt_one (fun s ↦ G s ω) t).symm
    · intro t
      filter_upwards [hAR_V.2.2.2.1 t] with ω hω
      change Real.log (Real.exp (ar1CausalSeries βV δV t ω)) =
        aV + βV * Real.log (Real.exp (ar1CausalSeries βV δV (t - 1) ω)) + Z t ω 6
      rw [Real.log_exp, Real.log_exp, hω]
      dsimp only [δV]
      ring
    · intro t
      filter_upwards [hAR_R.2.2.2.1 t] with ω hω
      change Real.log (Real.exp (ar1CausalSeries βR δR t ω)) =
        aR + βR * Real.log (Real.exp (ar1CausalSeries βR δR (t - 1) ω)) + Z t ω 4
      rw [Real.log_exp, Real.log_exp, hω]
      dsimp only [δR]
      ring
    · intro t
      filter_upwards [hAR_S.2.2.2.1 t] with ω hω
      change ar1CausalSeries βS δS t ω = aS + βS * ar1CausalSeries βS δS (t - 1) ω + Z t ω 5
      rw [hω]
      dsimp only [δS]
      ring
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · intro t; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · intro t
      filter_upwards [hAR_H.2.1 t] with ω hω
      have hH_rec : H t ω = (1 - kQ) * H (t - 1) ω + F t ω := hω
      dsimp only [Q, Q0, F, F0, V, R, S, GBar, H, Φ] at hH_rec ⊢
      linarith
  have hstat_all : IsStrictlyStationary
      (fun t ω ↦ (V t ω, R t ω, S t ω, G t ω, GBar t ω, H t ω, Q t ω, I t ω, B t ω)) μ :=
    htuple0_stat.comp_measurePreserving htuple0_meas hΦ
  exact ⟨V, R, S, E, EBar, G, GBar, H, Q, I, B, hmeas_all, heq_all, hstat_all⟩

/-! ### Non-vacuity witness on a nontrivial i.i.d. innovation space -/

private structure IIDInnovation7Space where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  Z : ℤ → Ω → Fin 7 → ℝ
  [nontriv : Nontrivial Ω]
  [prob : IsProbabilityMeasure μ]
  meas : ∀ t, Measurable (Z t)
  indep : iIndepFun Z μ
  ident : ∀ t, IdentDistrib (Z t) (Z 0) μ μ
  int : Integrable (Z 0) μ

attribute [local instance] IIDInnovation7Space.mΩ IIDInnovation7Space.nontriv
  IIDInnovation7Space.prob

private noncomputable def iidInnovation7Space : IIDInnovation7Space :=
  let vPos : Fin 7 → ℝ := fun _ ↦ 1
  let vNeg : Fin 7 → ℝ := fun _ ↦ -1
  let ν0 : Measure (Fin 7 → ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac vPos + (1 / 2 : ℝ≥0∞) • Measure.dirac vNeg
  have hν0 : IsProbabilityMeasure ν0 := ⟨by simp [ν0, ENNReal.inv_two_add_inv_two]⟩
  let μ0 : Measure (ℤ → Fin 7 → ℝ) := Measure.infinitePi fun _ : ℤ ↦ ν0
  let Z : ℤ → (ℤ → Fin 7 → ℝ) → (Fin 7 → ℝ) := fun t ω ↦ ω t
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦ measurable_pi_apply t
  { Ω := ℤ → Fin 7 → ℝ
    μ := μ0
    Z := Z
    meas := hZ_meas
    indep := iIndepFun_infinitePi (X := fun _ ω ↦ ω) fun _ ↦ measurable_id
    ident := fun t ↦
      { aemeasurable_fst := (hZ_meas t).aemeasurable
        aemeasurable_snd := (hZ_meas 0).aemeasurable
        map_eq := by
          rw [(measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν0) t).map_eq,
            (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν0) 0).map_eq] }
    int := by
      have hid : IdentDistrib (Z 0) id μ0 ν0 :=
        { aemeasurable_fst := (hZ_meas 0).aemeasurable
          aemeasurable_snd := aemeasurable_id
          map_eq := by
            rw [Measure.map_id]
            exact (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν0) 0).map_eq }
      rw [hid.integrable_iff]
      exact ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num)) }

/-- Joint non-vacuity witness for Theorem 3 (`theorem_main_model_stationary`): on the canonical
two-sided i.i.d. 7-dimensional symmetric Rademacher (`±1`) sequence space with $L = 10$ and the
paper's estimated regression slopes (`k_Q = 0.1644 ∈ (0, 2)`, `β_V = 0.620146`, `β_R = 0.539518`,
`β_S = 0.5395`), the space is nontrivial, the measure is a probability measure, and all
recurrence equations and strict stationarity hold jointly. -/
theorem exists_nontrivial_complete_model_stationary :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (ZQ ZI ZB ZG ZR ZS ZV V R S E EBar G GBar H Q I B : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
      @CompleteAssetEquations Ω mΩ μ 10
        0.26851 (-0.013568) 0.03412 0.078238 0.1644
        0.2627 (-0.0186) (-0.0030) 0.0494 0.0955
        0.016611 0.055884
        0.847850 0.620146
        0.643694 0.539518
        0.6437 0.5395
        0.07756 0.007841 (-0.04786) (-0.03721) 0.04527
        ZQ ZI ZB ZG ZR ZS ZV V R S E EBar G GBar H Q I B ∧
      @IsStrictlyStationary Ω _ mΩ inferInstance
        (fun t ω ↦ (V t ω, R t ω, S t ω, G t ω, GBar t ω, H t ω, Q t ω, I t ω, B t ω)) μ := by
  let S := iidInnovation7Space
  have hkQ : (0 : ℝ) < 0.1644 ∧ (0.1644 : ℝ) < 2 := by norm_num
  have hβR : (-1 : ℝ) < 0.539518 ∧ (0.539518 : ℝ) < 1 := by norm_num
  have hβS : (-1 : ℝ) < 0.5395 ∧ (0.5395 : ℝ) < 1 := by norm_num
  have hβV : (-1 : ℝ) < 0.620146 ∧ (0.620146 : ℝ) < 1 := by norm_num
  obtain ⟨V, R, S', E, EBar, G, GBar, H, Q, I, B, _, heq, hstat⟩ :=
    theorem_main_model_stationary (Ω := S.Ω) (μ := S.μ) (L := 10) (by decide)
      0.26851 (-0.013568) 0.03412 0.078238 0.1644
      0.2627 (-0.0186) (-0.0030) 0.0494 0.0955
      0.016611 0.055884
      0.847850 0.620146
      0.643694 0.539518
      0.6437 0.5395
      0.07756 0.007841 (-0.04786) (-0.03721) 0.04527
      hkQ hβR hβS hβV (Z := S.Z) S.meas S.indep S.ident S.int
  exact ⟨S.Ω, S.mΩ, S.μ,
    (fun t ω ↦ S.Z t ω 0), (fun t ω ↦ S.Z t ω 1), (fun t ω ↦ S.Z t ω 2),
    (fun t ω ↦ S.Z t ω 3), (fun t ω ↦ S.Z t ω 4), (fun t ω ↦ S.Z t ω 5),
    (fun t ω ↦ S.Z t ω 6), V, R, S', E, EBar, G, GBar, H, Q, I, B,
    S.nontriv, S.prob, heq, hstat⟩

end Papers.arxiv_2508_06010

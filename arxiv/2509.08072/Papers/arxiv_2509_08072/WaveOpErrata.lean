module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2509_08072.Defs
public import Papers.arxiv_2509_08072.WaveOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Wave-Operator Convergence Rate and Intertwining (`arXiv:2509.08072v1`)

Explicit Lean 4 counterexamples (under standard Lean axioms) for two literal discrepancies in
the compiled source:
1. **Wave-operator rate `(3.10)` (L675)**: $E(t, x) = \frac{\eta_0}{2}(1 + \max(t, 0))^{-5/2} e_0$
   ($\alpha = 3/2$) gives
   $\|\mathcal{W}_\infty(t)(0, 0) - \mathcal{W}_\infty^+(0, 0)\| \ge
   \frac{\eta_0}{2}(1 + t)^{-1/2}$ for $t \ge 0$, refuting $(1 + t)^{-\alpha}$ for arbitrarily
   small $\eta_0 > 0$ satisfying `waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`.
2. **Autonomous intertwining (Lemma 3.7, L692)**: for the same $E$ at $t = 1$ and arbitrarily small
   $\eta_0 > 0$ satisfying `waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`,
   $\mathcal{W}_\infty^+(\Phi_\infty(1)(0, 0)) \ne
   \Phi_\infty^{\mathrm{free}}(1)(\mathcal{W}_\infty^+(0, 0))$.

## Main declarations

- `counterexampleField`, `isDecayingForceField_counterexampleField`: spatially constant decaying
  force-field family.
- `norm_finiteWaveOp_sub_limitingWaveOp_counterexample`, `not_uniform_waveOp_rate_three_halves`:
  explicit $(1 + t)^{-1/2}$ lower bound and refutation of the literal $(1 + t)^{-\alpha}$ rate
  for arbitrarily small $\eta_0$.
- `limitingWaveOp_charFlow_snd_sub_freeFlow_eq`, `limitingWaveOp_charFlow_ne_freeFlow`:
  explicit momentum discrepancy and refutation of autonomous intertwining for time-dependent $E$
  for arbitrarily small $\eta_0$.
- `autonomousDecayField`, `isCompactBoundedForceField_autonomousDecayField`,
  `exists_nonzero_autonomous_limitingWaveOp_intertwining`: non-vacuity witness for
  `limitingWaveOp_comp_charFlow_of_autonomous` on a nonzero autonomous $C^\infty_b$ field.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
eq. `(3.10)` (Lemma 3.6) and Lemma 3.7 (intertwining property of the classical wave operator).

## Formalization notes

Refutes literal statement discrepancies `(3.10)` (`(1+t)^{-\alpha}` vs sharp
`(1+t)^{-(\alpha-1)}`) and Lemma 3.7 (time-dependent force fields require the time-anchored wave
operator `timeAnchoredLimitingWaveOp`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Counterexample Force Field for `(3.10)` and Autonomous Intertwining -/

section WaveOpCounterexamples

/-- Spatially constant decaying force field
$E(t, x) = \frac{\eta_0}{2} (1 + \max(t, 0))^{-(\alpha+1)} e_0$. -/
@[expose, nolint defsWithUnderscore] def counterexampleField (α η₀ : ℝ) (t : ℝ) (_ : E3) : E3 :=
  ((η₀ / 2) * (1 + max t 0) ^ (-(α + 1))) • EuclideanSpace.single 0 1

lemma counterexampleField_def (α η₀ : ℝ) :
    counterexampleField α η₀ =
      fun t _ ↦ ((η₀ / 2) * (1 + max t 0) ^ (-(α + 1))) • EuclideanSpace.single 0 1 := rfl

@[simp, grind =] lemma counterexampleField_apply (α η₀ t : ℝ) (x : E3) :
    counterexampleField α η₀ t x =
      ((η₀ / 2) * (1 + max t 0) ^ (-(α + 1))) • EuclideanSpace.single 0 1 := rfl

private lemma continuous_one_add_max_rpow (p : ℝ) : Continuous (fun τ : ℝ ↦ (1 + max τ 0) ^ p) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (Continuous.continuousAt (by fun_prop)).rpow_const
    (Or.inl (by linarith [le_max_right τ (0 : ℝ)]))

/-- `counterexampleField α η₀` satisfies `IsDecayingForceField α η₀` for every `α : ℝ` and
`η₀ ≥ 0`. -/
theorem isDecayingForceField_counterexampleField {α η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    IsDecayingForceField α η₀ (counterexampleField α η₀) := by
  have he₀ : ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ = 1 := by simp
  have hcont : Continuous (Function.uncurry (counterexampleField α η₀)) :=
    (continuous_const.mul ((continuous_one_add_max_rpow (-(α + 1))).comp continuous_fst)).smul
      continuous_const
  refine ⟨hcont, fun _ ↦ contDiff_const, (by ext ⟨t, x⟩ v; simp [counterexampleField_def] :
      (fun q : ℝ × E3 ↦ fderiv ℝ (counterexampleField α η₀ q.1) q.2) = fun _ ↦ 0) ▸
    continuous_const, fun t ht x y ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hrpow : 0 < (1 + t) ^ (-(α + 1)) := Real.rpow_pos_of_pos h1t _
  rw [counterexampleField_apply, norm_smul, he₀, mul_one, max_eq_left ht,
    Real.norm_of_nonneg (mul_nonneg (by linarith) hrpow.le),
    show fderiv ℝ (counterexampleField α η₀ t) y = 0 by simp [counterexampleField_def],
    norm_zero, mul_zero, add_zero, ← mul_assoc, mul_comm ((1 + t) ^ (α + 1)), mul_assoc,
    ← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, mul_one]; linarith

private lemma charFlow_top_counterexampleField {α η₀ : ℝ} (hη₀ : 0 ≤ η₀) (s : ℝ) :
    let E := counterexampleField α η₀
    let g : ℝ → ℝ := fun τ ↦ (η₀ / 2) * (1 + max τ 0) ^ (-(α + 1))
    charFlow ⊤ E s 0 0 0 =
      (∫ τ in (0 : ℝ)..s, (∫ u in (0 : ℝ)..τ, g u) • EuclideanSpace.single 0 (1 : ℝ),
        (∫ τ in (0 : ℝ)..s, g τ) • EuclideanSpace.single 0 (1 : ℝ)) := by
  intro E g; have hE := isDecayingForceField_counterexampleField (α := α) hη₀
  have hg_c : Continuous g := continuous_const.mul (continuous_one_add_max_rpow (-(α + 1)))
  let γP : ℝ → E3 := fun r ↦ (∫ τ in (0 : ℝ)..r, g τ) • EuclideanSpace.single 0 1
  let γX : ℝ → E3 := fun r ↦ ∫ τ in (0 : ℝ)..r, γP τ
  have hγP_c : Continuous γP := (intervalIntegral.continuous_primitive
    (fun a b ↦ hg_c.intervalIntegrable a b) 0).smul continuous_const
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun τ ↦ (γX τ, γP τ)) (charVecField ⊤ E r (γX r, γP r)) r := fun r ↦ by
    dsimp only [E]; rw [charVecField_apply, KineticTransport.relativisticVelocity_top,
      counterexampleField_apply, max_eq_left (le_max_right r 0)]
    exact ((hγP_c.integral_hasStrictDerivAt 0 r).hasDerivAt).prodMk
      (((hg_c.integral_hasStrictDerivAt 0 r).hasDerivAt).smul_const (EuclideanSpace.single 0 1))
  have hlip : ∀ τ : ℝ, ∀ z₁ z₂ : E3 × E3,
      ‖charVecField ⊤ E τ z₁ - charVecField ⊤ E τ z₂‖ ≤ (1 : ℝ) * ‖z₁ - z₂‖ := fun _ z₁ z₂ ↦ by
    simp only [E, charVecField_apply, KineticTransport.relativisticVelocity_top,
      counterexampleField_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      one_mul]; exact max_le (le_max_right _ _) ((norm_nonneg _).trans (le_max_left _ _))
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt
    (continuous_uncurry_charVecField ⊤ hE.continuous.continuousOn)
    hlip (by simp [γX, γP]) hderiv s).symm

private lemma finiteWaveOp_top_counterexampleField_fst {α η₀ : ℝ} (hη₀ : 0 ≤ η₀) (t : ℝ) :
    let E := counterexampleField α η₀
    let g : ℝ → ℝ := fun τ ↦ (η₀ / 2) * (1 + max τ 0) ^ (-(α + 1))
    (finiteWaveOp ⊤ E t (0, 0)).1 =
      -(∫ τ in (0 : ℝ)..t, τ * g τ) • EuclideanSpace.single 0 1 := by
  intro E g
  have hg_c : Continuous g := continuous_const.mul (continuous_one_add_max_rpow (-(α + 1)))
  let γP : ℝ → E3 := fun r ↦ (∫ τ in (0 : ℝ)..r, g τ) • EuclideanSpace.single 0 1
  let γX : ℝ → E3 := fun r ↦ ∫ τ in (0 : ℝ)..r, γP τ
  have hγP_c : Continuous γP := (intervalIntegral.continuous_primitive
    (fun a b ↦ hg_c.intervalIntegrable a b) 0).smul continuous_const
  have hdiff : ∀ r : ℝ,
      HasDerivAt (fun s ↦ γX s - s • γP s) (-(r * g r) • EuclideanSpace.single 0 1) r := fun r ↦
    (((hγP_c.integral_hasStrictDerivAt 0 r).hasDerivAt).sub ((hasDerivAt_id r).smul
      (((hg_c.integral_hasStrictDerivAt 0 r).hasDerivAt).smul_const _))).congr_deriv (by
        simp only [id_eq, smul_smul]; module)
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun r _ ↦ hdiff r)
    (((continuous_id.mul hg_c).neg.smul continuous_const).intervalIntegrable 0 t)
  rw [show γX 0 - (0 : ℝ) • γP 0 = 0 by simp [γX], sub_zero] at hint_eq
  rw [finiteWaveOp_apply, freeFlowInv_apply, KineticTransport.relativisticVelocity_top,
    charFlow_top_counterexampleField hη₀ t]
  dsimp only; dsimp only [γX, γP] at hint_eq
  rw [← hint_eq, intervalIntegral.integral_smul_const, intervalIntegral.integral_neg, neg_smul]

private lemma hasDerivAt_one_add_rpow_neg {p r : ℝ} (hr : -1 < r) :
    HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) (p * (1 + r) ^ (p - 1)) r :=
  ((Real.hasDerivAt_rpow_const (x := 1 + r) (p := p) (Or.inl (by linarith))).comp r
    ((hasDerivAt_id r).const_add 1)).congr_deriv (mul_one _)

private lemma tendsto_one_add_rpow_neg {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ (1 + x) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)

private lemma hasDerivAt_waveOp_antideriv {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * (1 + s) ^ (-(1 / 2 : ℝ)) +
        (1 / 6 : ℝ) * (1 + s) ^ (-(3 / 2 : ℝ)))
      (τ * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)))) τ := by
  convert ((hasDerivAt_one_add_rpow_neg (p := -(1 / 2 : ℝ)) (by linarith)).const_mul
    (-(1 / 2))).add ((hasDerivAt_one_add_rpow_neg (p := -(3 / 2 : ℝ))
      (by linarith)).const_mul (1 / 6)) using 1
  have hadd : (1 + τ) ^ (-(3 / 2 : ℝ)) = (1 + τ) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
    rw [show -(3 / 2 : ℝ) = 1 + -(5 / 2 : ℝ) by norm_num, Real.rpow_add (by linarith),
      Real.rpow_one]
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
    show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num, hadd]; ring

private lemma integral_Ioi_x_counterexample :
    ∫ τ in Set.Ioi (0 : ℝ), τ * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ))) = 1 / 3 := by
  have hlim : Tendsto (fun τ : ℝ ↦ -(1 / 2 : ℝ) * (1 + τ) ^ (-(1 / 2 : ℝ)) +
      (1 / 6 : ℝ) * (1 + τ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_one_add_rpow_neg (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (-(1 / 2 : ℝ))).add ((tendsto_one_add_rpow_neg (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
        (1 / 6 : ℝ))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ hτ ↦ hasDerivAt_waveOp_antideriv (Set.mem_Ici.mp hτ))
    (fun τ hτ ↦ mul_nonneg (Set.mem_Ioi.mp hτ).le (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hτ]) _))) hlim]; norm_num

private lemma integral_Ioi_p_counterexample :
    ∫ τ in Set.Ioi (0 : ℝ), (1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)) = 1 / 6 := by
  have hlim : Tendsto (fun τ : ℝ ↦ -(1 / 6 : ℝ) * (1 + τ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_add_rpow_neg (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (-(1 / 6 : ℝ))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun τ hτ ↦ by
      convert (hasDerivAt_one_add_rpow_neg (p := -(3 / 2 : ℝ))
        (by linarith [Set.mem_Ici.mp hτ])).const_mul (-(1 / 6 : ℝ)) using 1
      rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)
    (fun τ hτ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hτ]) _))
    hlim]; norm_num

/-- Counterexample lower bound for the wave-operator convergence rate: for every $\eta_0 \ge 0$
and $E(t, x) = \frac{\eta_0}{2}(1 + \max(t, 0))^{-5/2} e_0$,
$\|\mathcal{W}_\infty(t)(0, 0) - \mathcal{W}_\infty^+(0, 0)\| \ge
\frac{\eta_0}{2}(1 + t)^{-1/2}$ for all $t \ge 0$. -/
theorem norm_finiteWaveOp_sub_limitingWaveOp_counterexample {η₀ : ℝ} (hη₀ : 0 ≤ η₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let E := counterexampleField (3 / 2) η₀
    IsDecayingForceField (3 / 2) η₀ E ∧
      (η₀ / 2) * (1 + t) ^ (-(1 / 2 : ℝ)) ≤
        ‖finiteWaveOp ⊤ E t (0, 0) - limitingWaveOp ⊤ E (0, 0)‖ := by
  intro E; refine ⟨isDecayingForceField_counterexampleField hη₀, ?_⟩
  have h1t : 0 < 1 + t := by linarith
  let G : ℝ → ℝ := fun τ ↦
    -(1 / 2 : ℝ) * (1 + τ) ^ (-(1 / 2 : ℝ)) + (1 / 6 : ℝ) * (1 + τ) ^ (-(3 / 2 : ℝ))
  have hfin_int :
      ∫ τ in (0 : ℝ)..t, τ * ((η₀ / 2 : ℝ) * (1 + max τ 0) ^ (-((3 / 2 : ℝ) + 1))) =
        (2 * η₀) * (G t - G 0) := by
    have hbase :
        ∫ τ in (0 : ℝ)..t, τ * ((1 / 4 : ℝ) * (1 + max τ 0) ^ (-((3 / 2 : ℝ) + 1))) =
          G t - G 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ by
      rw [Set.uIcc_of_le ht] at hτ
      convert hasDerivAt_waveOp_antideriv hτ.1 using 1; rw [max_eq_left hτ.1]; norm_num)
      ((continuous_id.mul (continuous_const.mul
        (continuous_one_add_max_rpow (-((3 / 2 : ℝ) + 1))))).intervalIntegrable 0 t)
    rw [show (fun τ : ℝ ↦ τ * ((η₀ / 2 : ℝ) * (1 + max τ 0) ^ (-((3 / 2 : ℝ) + 1)))) =
        fun τ : ℝ ↦ (2 * η₀) * (τ * ((1 / 4 : ℝ) * (1 + max τ 0) ^ (-((3 / 2 : ℝ) + 1)))) from
      funext fun τ ↦ by ring, intervalIntegral.integral_const_mul, hbase]
  have hlim_fst : (limitingWaveOp ⊤ E (0, 0)).1 =
      -(2 * η₀ / 3 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [limitingWaveOp_apply]; dsimp only
    rw [zero_sub, setIntegral_congr_fun measurableSet_Ioi (show Set.EqOn
        (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian ⊤ (charP ⊤ E τ 0 0 0)
          (E τ (charX ⊤ E τ 0 0 0)))
        (fun τ : ℝ ↦ ((2 * η₀) * (τ * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ))))) •
          EuclideanSpace.single 0 1)
        (Set.Ioi 0) from fun τ hτ ↦ by
      simp only [KineticTransport.relativisticJacobian_top, ContinuousLinearMap.id_apply, E,
        counterexampleField_apply, max_eq_left (Set.mem_Ioi.mp hτ).le, smul_smul]
      congr 1; rw [show -(3 / 2 + 1 : ℝ) = -(5 / 2 : ℝ) by norm_num]; ring),
      integral_smul_const, integral_const_mul, integral_Ioi_x_counterexample]
    rw [show (2 * η₀ * (1 / 3) : ℝ) = 2 * η₀ / 3 by ring]; exact (neg_smul _ _).symm
  have hfst_sub : (finiteWaveOp ⊤ E t (0, 0)).1 - (limitingWaveOp ⊤ E (0, 0)).1 =
      ((2 * η₀) * (-G t)) • EuclideanSpace.single 0 1 := by
    rw [finiteWaveOp_top_counterexampleField_fst hη₀ t, hlim_fst, hfin_int,
      show G 0 = -(1 / 3 : ℝ) by norm_num [G], ← sub_smul]; congr 1; ring
  have hGt_neg : (1 / 4 : ℝ) * (1 + t) ^ (-(1 / 2 : ℝ)) ≤ -G t := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + t)
      (by norm_num : -(3 / 2 : ℝ) ≤ -(1 / 2 : ℝ))
    have := Real.rpow_nonneg h1t.le (-(1 / 2 : ℝ)); dsimp only [G]; linarith
  have hηGt : (η₀ / 2) * (1 + t) ^ (-(1 / 2 : ℝ)) ≤ (2 * η₀) * (-G t) := by
    calc (η₀ / 2) * (1 + t) ^ (-(1 / 2 : ℝ))
        = (2 * η₀) * ((1 / 4 : ℝ) * (1 + t) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (2 * η₀) * (-G t) := mul_le_mul_of_nonneg_left hGt_neg (by linarith)
  refine le_trans ?_ (le_max_left _ _)
  change (η₀ / 2) * (1 + t) ^ (-(1 / 2 : ℝ)) ≤
    ‖(finiteWaveOp ⊤ E t (0, 0)).1 - (limitingWaveOp ⊤ E (0, 0)).1‖
  rw [hfst_sub, norm_smul, show ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ = 1 by simp, mul_one,
    Real.norm_of_nonneg (le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg h1t.le _)) hηGt)]
  exact hηGt

/-- Refutation of the literal $(1 + t)^{-\alpha}$ wave-operator convergence rate at $\alpha = 3/2$
for arbitrarily small amplitudes $\eta_0 \le \eta_{\mathrm{req}}$ satisfying
`waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`. -/
theorem not_uniform_waveOp_rate_three_halves {η_req : ℝ} (hη_req : 0 < η_req) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min η_req (3 / 2) ∧ waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 ∧
      let E := counterexampleField (3 / 2) η₀
      IsDecayingForceField (3 / 2) η₀ E ∧
        ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          ‖finiteWaveOp ⊤ E t (0, 0) - limitingWaveOp ⊤ E (0, 0)‖ ≤
            C * (1 + t) ^ (-(3 / 2 : ℝ)) := by
  have hWC_pos : 0 < waveOpDerivConst (3 / 2) := waveOpDerivConst_pos (by norm_num)
  let η₀ : ℝ := min η_req (min (3 / 2) (1 / (2 * waveOpDerivConst (3 / 2))))
  have hη₀_pos : 0 < η₀ := lt_min hη_req (lt_min (by norm_num) (by positivity))
  have hη₀_cap : η₀ ≤ min η_req (3 / 2) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hη₀_small : waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 := by
    have hle : η₀ ≤ 1 / (2 * waveOpDerivConst (3 / 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc waveOpDerivConst (3 / 2) * η₀
        ≤ waveOpDerivConst (3 / 2) * (1 / (2 * waveOpDerivConst (3 / 2))) :=
          mul_le_mul_of_nonneg_left hle hWC_pos.le
      _ = 1 / 2 := by field_simp [hWC_pos.ne']
  refine ⟨η₀, hη₀_pos, hη₀_cap, hη₀_small, isDecayingForceField_counterexampleField hη₀_pos.le,
    ?_⟩
  rintro ⟨C, hC⟩; let t : ℝ := max 1 ((2 / η₀) * max C 0)
  have ht0 : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
  have h1t : 0 < 1 + t := by linarith
  have hineq : ((η₀ / 2) * (1 + t)) * (1 + t) ^ (-(3 / 2 : ℝ)) ≤
      C * (1 + t) ^ (-(3 / 2 : ℝ)) := by
    rw [mul_assoc]; nth_rw 1 [← Real.rpow_one (1 + t)]
    rw [← Real.rpow_add h1t, show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    exact (norm_finiteWaveOp_sub_limitingWaveOp_counterexample hη₀_pos.le ht0).2.trans (hC t ht0)
  have hlt := (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos h1t _)).mp hineq
  have ht_ge : (2 / η₀) * max C 0 ≤ t := le_max_right 1 _
  have hprod : max C 0 ≤ (η₀ / 2) * t := by
    calc max C 0 = (η₀ / 2) * ((2 / η₀) * max C 0) := by field_simp [hη₀_pos.ne']
      _ ≤ (η₀ / 2) * t := mul_le_mul_of_nonneg_left ht_ge (by positivity)
  linarith [le_max_left C 0]

private lemma integral_one_fourth_pos :
    0 < ∫ τ in (0 : ℝ)..1, (1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ (1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((by fun_prop : Continuous fun τ : ℝ ↦
      1 + τ).continuousOn.rpow_const fun τ hτ ↦ Or.inl (by linarith [(Set.mem_Icc.mp hτ).1]))
  have h1 := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume) (c := (1 / 4 : ℝ) * (2 : ℝ) ^ (-(5 / 2 : ℝ))))
    hcont.intervalIntegrable fun τ hτ ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by linarith [hτ.1]) (by linarith [hτ.2]) (by norm_num : -(5 / 2 : ℝ) ≤ 0)) (by norm_num)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h1
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)) h1

/-- Exact momentum discrepancy for autonomous intertwining at $c = \infty$, $t = 1$, $z = (0, 0)$
for `E := counterexampleField (3 / 2) η₀`: the $0$-th momentum coordinates differ by
$\int_0^1 \frac{\eta_0}{2}(1 + \tau)^{-5/2}\,d\tau > 0$. -/
theorem limitingWaveOp_charFlow_snd_sub_freeFlow_eq {η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    let E := counterexampleField (3 / 2) η₀
    (limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0)).2 0 -
        (freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0))).2 0 =
      ∫ τ in (0 : ℝ)..1, (η₀ / 2) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
  intro E
  have hcongr_Ioi : ∀ z : E3 × E3,
      (limitingWaveOp ⊤ E z).2 = z.2 + (η₀ / 3) • EuclideanSpace.single 0 1 := fun z ↦ by
    rw [limitingWaveOp_apply]; dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi (show Set.EqOn
        (fun τ : ℝ ↦ E τ (charX ⊤ E τ 0 z.1 z.2))
        (fun τ : ℝ ↦ ((2 * η₀) * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)))) •
          EuclideanSpace.single 0 1)
        (Set.Ioi 0) from fun τ hτ ↦ by
      simp only [E, counterexampleField_apply, max_eq_left (Set.mem_Ioi.mp hτ).le]
      congr 1; rw [show -(3 / 2 + 1 : ℝ) = -(5 / 2 : ℝ) by norm_num]; ring),
      integral_smul_const, integral_const_mul, integral_Ioi_p_counterexample]
    congr 2; ring
  have hchar_snd : (charFlow ⊤ E 1 0 0 0).2 =
      (∫ τ in (0 : ℝ)..1, (η₀ / 2) * (1 + τ) ^ (-(5 / 2 : ℝ))) •
        EuclideanSpace.single 0 1 := by
    rw [charFlow_top_counterexampleField hη₀]; dsimp only; congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hτ; rw [max_eq_left hτ.1]; norm_num
  rw [hcongr_Ioi, hchar_snd, freeFlow_apply, hcongr_Ioi, zero_add]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, reduceIte, mul_one]
  ring

/-- Counterexample refuting literal autonomous intertwining
$\mathcal{W}_c^+ \circ \Phi_c(t) = \Phi_c^{\mathrm{free}}(t) \circ \mathcal{W}_c^+$ for
general time-dependent decaying force fields at arbitrarily small amplitudes
$\eta_0 \le \eta_{\mathrm{req}}$ satisfying `waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`. -/
theorem limitingWaveOp_charFlow_ne_freeFlow {η_req : ℝ} (hη_req : 0 < η_req) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min η_req (3 / 2) ∧ waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 ∧
      let E := counterexampleField (3 / 2) η₀
      IsDecayingForceField (3 / 2) η₀ E ∧
        0 < (limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0)).2 0 -
          (freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0))).2 0 ∧
        (limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0)).2 ≠
          (freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0))).2 ∧
        limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0) ≠
          freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0)) := by
  have hWC_pos : 0 < waveOpDerivConst (3 / 2) := waveOpDerivConst_pos (by norm_num)
  let η₀ : ℝ := min η_req (min (3 / 2) (1 / (2 * waveOpDerivConst (3 / 2))))
  have hη₀_pos : 0 < η₀ := lt_min hη_req (lt_min (by norm_num) (by positivity))
  have hη₀_cap : η₀ ≤ min η_req (3 / 2) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hη₀_small : waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 := by
    have hle : η₀ ≤ 1 / (2 * waveOpDerivConst (3 / 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc waveOpDerivConst (3 / 2) * η₀
        ≤ waveOpDerivConst (3 / 2) * (1 / (2 * waveOpDerivConst (3 / 2))) :=
          mul_le_mul_of_nonneg_left hle hWC_pos.le
      _ = 1 / 2 := by field_simp [hWC_pos.ne']
  refine ⟨η₀, hη₀_pos, hη₀_cap, hη₀_small, ?_⟩
  intro E
  have hpos_int : 0 < ∫ τ in (0 : ℝ)..1, (η₀ / 2) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
    rw [show (fun τ : ℝ ↦ (η₀ / 2) * (1 + τ) ^ (-(5 / 2 : ℝ))) =
        fun τ : ℝ ↦ (2 * η₀) * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ))) from
      funext fun τ ↦ by ring, intervalIntegral.integral_const_mul]
    exact mul_pos (by linarith) integral_one_fourth_pos
  have hpos : 0 < (limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0)).2 0 -
      (freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0))).2 0 :=
    (limitingWaveOp_charFlow_snd_sub_freeFlow_eq hη₀_pos.le).symm ▸ hpos_int
  refine ⟨isDecayingForceField_counterexampleField hη₀_pos.le, hpos, fun heq ↦ ?_,
    fun heq ↦ ?_⟩ <;> [rw [heq, sub_self] at hpos; rw [congrArg Prod.snd heq, sub_self] at hpos] <;>
    exact lt_irrefl 0 hpos

end WaveOpCounterexamples

/-! ### 2. Non-Vacuity Witness for Nonzero Autonomous Intertwining -/

section AutonomousWitness

/-- Smooth, bounded, time-independent nonzero spatial force field
$E(t, x) = (1 + \|x\|^2)^{-2} e_0$. -/
@[expose, nolint defsWithUnderscore] def autonomousDecayField (_ : ℝ) (x : E3) : E3 :=
  ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ • EuclideanSpace.single 0 1

@[simp, grind =] lemma autonomousDecayField_apply (t : ℝ) (x : E3) :
    autonomousDecayField t x = ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ • EuclideanSpace.single 0 1 := rfl

private lemma continuous_autonomousDecayField_zero : Continuous (autonomousDecayField 0) := by
  have hne : ∀ x : E3, (1 + ‖x‖ ^ 2) ^ 2 ≠ 0 := fun x ↦ pow_ne_zero 2 (by positivity)
  have hnorm_sq : ContDiff ℝ ∞ (fun x : E3 ↦ ‖x‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using
      (contDiff_id.inner ℝ contDiff_id : ContDiff ℝ ∞ (fun x : E3 ↦ ⟪x, x⟫))
  exact (((contDiff_const.add hnorm_sq).pow 2).inv hne |>.smul contDiff_const).continuous

/-- `autonomousDecayField` is compact-time bounded $C^1_b$ (in fact uniformly $C^\infty_b$). -/
theorem isCompactBoundedForceField_autonomousDecayField :
    IsCompactBoundedForceField autonomousDecayField := by
  let φ : E3 → ℝ := fun x ↦ ((1 + ‖x‖ ^ 2) ^ 2)⁻¹
  have hpos : ∀ x : E3, 0 < 1 + ‖x‖ ^ 2 := fun x ↦ by positivity
  have hne : ∀ x : E3, (1 + ‖x‖ ^ 2) ^ 2 ≠ 0 := fun x ↦ pow_ne_zero 2 (hpos x).ne'
  have hnorm_sq : ContDiff ℝ ∞ (fun x : E3 ↦ ‖x‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using
      (contDiff_id.inner ℝ contDiff_id : ContDiff ℝ ∞ (fun x : E3 ↦ ⟪x, x⟫))
  have hφ_cd : ContDiff ℝ ∞ φ := ((contDiff_const.add hnorm_sq).pow 2).inv hne
  have hE_cd : ContDiff ℝ ∞ (autonomousDecayField 0) := hφ_cd.smul contDiff_const
  refine ⟨(hE_cd.continuous.comp continuous_snd).continuousOn,
    fun _ _ ↦ hE_cd.of_le (by simp), ?_, fun _ _ ↦ ⟨1, 4, fun _ _ x ↦ ⟨?_, ?_⟩⟩⟩
  · have hfd : (fun q : ℝ × E3 ↦ fderiv ℝ (autonomousDecayField q.1) q.2) =
        fun q ↦ fderiv ℝ (autonomousDecayField 0) q.2 := rfl
    rw [hfd]
    exact ((hE_cd.continuous_fderiv (by simp)).comp continuous_snd).continuousOn
  · rw [autonomousDecayField_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have he₀ : ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ = 1 := by simp
    rw [he₀, mul_one]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [sq_nonneg ‖x‖]))
  · have hnsq : HasFDerivAt (fun y : E3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      refine (((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq y).symm)).congr_fderiv ?_
      ext v; simp [real_inner_comm, two_mul]
    have hden : HasFDerivAt (fun y : E3 ↦ (1 + ‖y‖ ^ 2) ^ 2)
        ((4 * (1 + ‖x‖ ^ 2)) • innerSL ℝ x) x := by
      refine (((hasFDerivAt_const (1 : ℝ) x).add hnsq).pow 2).congr_fderiv ?_
      ext v; simp [Pi.add_apply]; ring
    have hφ_fd := (hasDerivAt_inv (hne x)).comp_hasFDerivAt x hden
    have hE_fd := hφ_fd.smul_const (EuclideanSpace.single 0 (1 : ℝ) : E3)
    have hE_fderiv : fderiv ℝ (autonomousDecayField 0) x =
        (-(((1 + ‖x‖ ^ 2) ^ 2) ^ 2)⁻¹ • ((4 * (1 + ‖x‖ ^ 2)) • innerSL ℝ x)).smulRight
          (EuclideanSpace.single 0 (1 : ℝ) : E3) := hE_fd.fderiv
    change ‖fderiv ℝ (autonomousDecayField 0) x‖ ≤ 4
    rw [hE_fderiv]
    have he₀ : ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ = 1 := by simp
    have hle_op : ‖(-(((1 + ‖x‖ ^ 2) ^ 2) ^ 2)⁻¹ •
        ((4 * (1 + ‖x‖ ^ 2)) • innerSL ℝ x)).smulRight
          (EuclideanSpace.single 0 (1 : ℝ) : E3)‖ ≤
        ‖-(((1 + ‖x‖ ^ 2) ^ 2) ^ 2)⁻¹ • ((4 * (1 + ‖x‖ ^ 2)) • innerSL ℝ x)‖ *
          ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖(-(((1 + ‖x‖ ^ 2) ^ 2) ^ 2)⁻¹ • ((4 * (1 + ‖x‖ ^ 2)) • innerSL ℝ x)) v‖ *
            ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖
          ≤ (‖-(((1 + ‖x‖ ^ 2) ^ 2) ^ 2)⁻¹ • ((4 * (1 + ‖x‖ ^ 2)) • innerSL ℝ x)‖ * ‖v‖) *
              ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = (‖-(((1 + ‖x‖ ^ 2) ^ 2) ^ 2)⁻¹ • ((4 * (1 + ‖x‖ ^ 2)) • innerSL ℝ x)‖ *
              ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖) * ‖v‖ := by ring
    refine hle_op.trans ?_
    rw [he₀, mul_one, norm_smul, norm_smul, norm_neg, norm_inv,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    have h1x : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    have hx_le : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have hnum : 4 * (1 + ‖x‖ ^ 2) * ‖innerSL ℝ x‖ ≤ 4 * (1 + ‖x‖ ^ 2) ^ 2 := by
      have hinner_le : ‖innerSL ℝ x‖ ≤ ‖x‖ := ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg x) fun v ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm x v
      calc 4 * (1 + ‖x‖ ^ 2) * ‖innerSL ℝ x‖
          ≤ 4 * (1 + ‖x‖ ^ 2) * ‖x‖ := by gcongr
        _ ≤ 4 * (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) := by gcongr
        _ = 4 * (1 + ‖x‖ ^ 2) ^ 2 := by ring
    calc 4 * (1 + ‖x‖ ^ 2) * ‖innerSL ℝ x‖ / ((1 + ‖x‖ ^ 2) ^ 2) ^ 2
        ≤ 4 * (1 + ‖x‖ ^ 2) ^ 2 / ((1 + ‖x‖ ^ 2) ^ 2) ^ 2 := by gcongr
      _ = 4 / (1 + ‖x‖ ^ 2) ^ 2 := by
            have hne2 : (1 + ‖x‖ ^ 2) ^ 2 ≠ 0 := hne x
            field_simp [hne2]
      _ ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ h1x)

private lemma integrableOn_Ioi_one_add_rpow_neg_witness {β : ℝ} (hβ : 1 < β) :
    IntegrableOn (fun τ : ℝ ↦ (1 + τ) ^ (-β)) (Set.Ioi 0) volume := by
  have hlim : Tendsto (fun r : ℝ ↦ (-(β - 1)⁻¹) * (1 + r) ^ (-(β - 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_add_rpow_neg (sub_pos.mpr hβ)).const_mul (-(β - 1)⁻¹)
  refine integrableOn_Ioi_deriv_of_nonneg' (fun τ hτ ↦ ?_)
    (fun τ hτ ↦ Real.rpow_nonneg (by linarith [(Set.mem_Ioi.mp hτ).le]) _) hlim
  convert (hasDerivAt_one_add_rpow_neg (p := -(β - 1)) (r := τ)
    (by linarith [Set.mem_Ici.mp hτ])).const_mul (-(β - 1)⁻¹) using 1
  have hne : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  rw [show -(β - 1) - 1 = -β by ring, ← mul_assoc, neg_mul, mul_neg, neg_neg,
    inv_mul_cancel₀ hne, one_mul]

private lemma autonomousDecayField_norm_charX_le {τ : ℝ} (hτ : 0 ≤ τ) :
    let e₀ : E3 := EuclideanSpace.single 0 1
    ‖autonomousDecayField τ (charX ⊤ autonomousDecayField τ 0 0 e₀)‖ ≤
      4 * (1 + τ) ^ (-4 : ℝ) := by
  intro e₀
  have hE := isCompactBoundedForceField_autonomousDecayField
  let pr₀ : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let X : ℝ → E3 := fun r ↦ charX ⊤ autonomousDecayField r 0 0 e₀
  let P : ℝ → E3 := fun r ↦ charP ⊤ autonomousDecayField r 0 0 e₀
  have hP_deriv : ∀ r : ℝ, HasDerivAt (fun s ↦ pr₀ (P s)) (((1 + ‖X r‖ ^ 2) ^ 2)⁻¹) r :=
    fun r ↦ by
      have hp := pr₀.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_charP hE ⊤ r 0 0 e₀)
      refine hp.congr_deriv ?_
      change pr₀ (autonomousDecayField (max r 0) (X r)) = ((1 + ‖X r‖ ^ 2) ^ 2)⁻¹
      simp [pr₀, autonomousDecayField_apply]
  have hP_ge : ∀ {r : ℝ}, 0 ≤ r → 1 ≤ P r 0 := fun {r} hr ↦ by
    have hmono : MonotoneOn (fun s ↦ pr₀ (P s)) (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s _ ↦ (hP_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hP_deriv s).hasDerivWithinAt) (fun s _ ↦ inv_nonneg.mpr (sq_nonneg _))
    have h0 : pr₀ (P 0) = 1 := by simp [pr₀, P, charP_apply, e₀]
    have hle := hmono (Set.mem_Ici.mpr le_rfl) hr hr
    dsimp only at hle; rw [h0] at hle; exact hle
  have hX_deriv : ∀ r : ℝ, HasDerivAt (fun s ↦ pr₀ (X s) - s) (P r 0 - 1) r := fun r ↦ by
    have hx := (pr₀.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_charX hE ⊤ r 0 0 e₀)).sub (hasDerivAt_id r)
    refine hx.congr_deriv ?_
    change pr₀ (KineticTransport.relativisticVelocity ⊤ (P r)) - 1 = P r 0 - 1
    simp [pr₀]
  have hX_ge : ∀ {r : ℝ}, 0 ≤ r → r ≤ X r 0 := fun {r} hr ↦ by
    have hmono : MonotoneOn (fun s ↦ pr₀ (X s) - s) (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s _ ↦ (hX_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hX_deriv s).hasDerivWithinAt)
        (fun s hs ↦ sub_nonneg.mpr (hP_ge (interior_subset hs)))
    have h0 : pr₀ (X 0) - 0 = 0 := by simp [pr₀, X, charX_apply]
    have hle := hmono (Set.mem_Ici.mpr le_rfl) hr hr
    dsimp only at hle; rw [h0] at hle; change 0 ≤ X r 0 - r at hle; linarith
  have hsq : τ ^ 2 ≤ ‖X τ‖ ^ 2 := by
    have hle : (X τ 0) ^ 2 ≤ ∑ i : Fin 3, (X τ i) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (X τ i)) (Finset.mem_univ 0)
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    exact (pow_le_pow_left₀ hτ (hX_ge hτ) 2).trans hle
  have hbase : (1 + τ) ^ 2 / 2 ≤ 1 + ‖X τ‖ ^ 2 := by nlinarith [sq_nonneg (τ - 1)]
  change ‖autonomousDecayField τ (X τ)‖ ≤ 4 * (1 + τ) ^ (-4 : ℝ)
  rw [autonomousDecayField_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  rw [he₀_norm, mul_one, ← inv_pow]
  have hinv : (1 + ‖X τ‖ ^ 2)⁻¹ ≤ 2 * (1 + τ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
    have hpos1 : 0 < (1 + τ) ^ 2 / 2 := by positivity
    refine (inv_anti₀ hpos1 hbase).trans_eq ?_
    have h2 : (1 + τ) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    field_simp [h2]; norm_num
  calc ((1 + ‖X τ‖ ^ 2)⁻¹) ^ 2 ≤ (2 * (1 + τ) ^ (-2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hinv 2
    _ = 4 * ((1 + τ) ^ (-2 : ℝ)) ^ 2 := by ring
    _ = 4 * (1 + τ) ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast ((1 + τ) ^ (-2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
        norm_num

/-- Non-vacuity witness for `limitingWaveOp_comp_charFlow_of_autonomous`: there exist a nonzero
autonomous $C^1_b$ force field $E$, $c = \infty$, $t = 1 > 0$, and phase-space point $z$ such that
the wave-operator integrands are integrable on $(0, \infty)$, $\mathcal{W}_c^+(z) \ne z$, and the
autonomous intertwining identity
$\mathcal{W}_c^+(\Phi_c(t)(z)) = \Phi_c^{\mathrm{free}}(t)(\mathcal{W}_c^+(z))$ holds. -/
theorem exists_nonzero_autonomous_limitingWaveOp_intertwining :
    let E := autonomousDecayField
    let z : E3 × E3 := (0, EuclideanSpace.single 0 1)
    IsCompactBoundedForceField E ∧
      (∀ s τ : ℝ, ∀ x : E3, E s x = E τ x) ∧
      E 0 0 ≠ 0 ∧
      IntegrableOn (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian ⊤
        (charP ⊤ E τ 0 z.1 z.2) (E τ (charX ⊤ E τ 0 z.1 z.2))) (Set.Ioi 0) volume ∧
      IntegrableOn (fun τ : ℝ ↦ E τ (charX ⊤ E τ 0 z.1 z.2)) (Set.Ioi 0) volume ∧
      limitingWaveOp ⊤ E z ≠ z ∧
      limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 z.1 z.2) = freeFlow ⊤ 1 (limitingWaveOp ⊤ E z) := by
  intro E z
  have hE := isCompactBoundedForceField_autonomousDecayField
  have haut : ∀ s τ : ℝ, ∀ x : E3, E s x = E τ x := fun _ _ _ ↦ rfl
  have hE00 : E 0 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : E3 ↦ v 0) h
    simp [E, autonomousDecayField_apply] at h0
  let e₀ : E3 := EuclideanSpace.single 0 1
  have hX_cont : Continuous (fun τ : ℝ ↦ charX ⊤ E τ 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charX hE ⊤ τ 0 z.1 z.2).continuousAt
  have hP_cont : Continuous (fun τ : ℝ ↦ charP ⊤ E τ 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charP hE ⊤ τ 0 z.1 z.2).continuousAt
  have hE_cont : Continuous (fun τ : ℝ ↦ E τ (charX ⊤ E τ 0 z.1 z.2)) :=
    continuous_autonomousDecayField_zero.comp hX_cont
  have hint2 : IntegrableOn (fun τ : ℝ ↦ E τ (charX ⊤ E τ 0 z.1 z.2)) (Set.Ioi 0) volume :=
    ((integrableOn_Ioi_one_add_rpow_neg_witness (by norm_num : (1 : ℝ) < 4)).const_mul 4).mono'
      hE_cont.aestronglyMeasurable.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun τ hτ ↦ autonomousDecayField_norm_charX_le (Set.mem_Ioi.mp hτ).le))
  have hint1 : IntegrableOn (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian ⊤
      (charP ⊤ E τ 0 z.1 z.2) (E τ (charX ⊤ E τ 0 z.1 z.2))) (Set.Ioi 0) volume := by
    have hcont : Continuous (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian ⊤
        (charP ⊤ E τ 0 z.1 z.2) (E τ (charX ⊤ E τ 0 z.1 z.2))) :=
      continuous_id.smul (((KineticTransport.contDiff_relativisticJacobian ⊤).continuous.comp
        hP_cont).clm_apply hE_cont)
    refine ((integrableOn_Ioi_one_add_rpow_neg_witness (by norm_num : (1 : ℝ) < 3)).const_mul
      4).mono' hcont.aestronglyMeasurable.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun τ hτ ↦ ?_))
    have hτ0 : 0 ≤ τ := (Set.mem_Ioi.mp hτ).le
    rw [KineticTransport.relativisticJacobian_top, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg hτ0]
    calc τ * ‖E τ (charX ⊤ E τ 0 z.1 z.2)‖ ≤ (1 + τ) * (4 * (1 + τ) ^ (-4 : ℝ)) :=
          mul_le_mul (by linarith) (autonomousDecayField_norm_charX_le hτ0)
            (norm_nonneg _) (by positivity)
      _ = 4 * ((1 + τ) ^ (1 : ℝ) * (1 + τ) ^ (-4 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 4 * (1 + τ) ^ (-3 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
  have hne_z : limitingWaveOp ⊤ E z ≠ z := by
    intro heq
    have h2 : (∫ τ in Set.Ioi (0 : ℝ), E τ (charX ⊤ E τ 0 z.1 z.2)) = 0 := by
      have h := congrArg Prod.snd heq
      rw [limitingWaveOp_apply] at h; dsimp only at h
      exact add_eq_left.mp h
    have h0 : (∫ τ in Set.Ioi (0 : ℝ),
        ((1 + ‖charX ⊤ E τ 0 z.1 z.2‖ ^ 2) ^ 2)⁻¹) = 0 := by
      have hc := congrArg (fun v : E3 ↦ v 0) h2
      have hsm : (∫ τ in Set.Ioi (0 : ℝ), E τ (charX ⊤ E τ 0 z.1 z.2)) =
          (∫ τ in Set.Ioi (0 : ℝ), ((1 + ‖charX ⊤ E τ 0 z.1 z.2‖ ^ 2) ^ 2)⁻¹) • e₀ :=
        integral_smul_const (fun τ ↦ ((1 + ‖charX ⊤ E τ 0 z.1 z.2‖ ^ 2) ^ 2)⁻¹) e₀
      rw [hsm] at hc
      simpa [e₀] using hc
    have hφ_int : IntegrableOn (fun τ : ℝ ↦ ((1 + ‖charX ⊤ E τ 0 z.1 z.2‖ ^ 2) ^ 2)⁻¹)
        (Set.Ioi 0) volume :=
      IntegrableOn.congr_fun hint2.norm (fun τ _ ↦ by
        rw [show E τ (charX ⊤ E τ 0 z.1 z.2) =
            ((1 + ‖charX ⊤ E τ 0 z.1 z.2‖ ^ 2) ^ 2)⁻¹ • e₀ from rfl,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
          show ‖e₀‖ = 1 by simp [e₀], mul_one]) measurableSet_Ioi
    have hpos_int : 0 < ∫ τ in Set.Ioi (0 : ℝ),
        ((1 + ‖charX ⊤ E τ 0 z.1 z.2‖ ^ 2) ^ 2)⁻¹ := by
      have hIoc_pos : 0 < ∫ τ in (0 : ℝ)..1, ((1 + ‖charX ⊤ E τ 0 z.1 z.2‖ ^ 2) ^ 2)⁻¹ := by
        have hcont_φ : Continuous (fun τ : ℝ ↦
            ((1 + ‖charX ⊤ E τ 0 z.1 z.2‖ ^ 2) ^ 2)⁻¹) :=
          ((continuous_const.add (hX_cont.norm.pow 2)).pow 2).inv₀ fun τ ↦
            pow_ne_zero 2 (by
              dsimp only [Pi.add_apply, Pi.pow_apply]
              linarith [sq_nonneg ‖charX ⊤ E τ 0 z.1 z.2‖])
        exact intervalIntegral.integral_pos zero_lt_one hcont_φ.continuousOn
          (fun τ _ ↦ inv_nonneg.mpr (sq_nonneg _))
          ⟨0, ⟨le_rfl, zero_le_one⟩,
            inv_pos.mpr (pow_pos (by linarith [sq_nonneg ‖charX ⊤ E 0 0 z.1 z.2‖]) 2)⟩
      rw [intervalIntegral.integral_of_le zero_le_one] at hIoc_pos
      exact lt_of_lt_of_le hIoc_pos (setIntegral_mono_set hφ_int
        (ae_of_all _ fun τ ↦ inv_nonneg.mpr (sq_nonneg _))
        (Eventually.of_forall fun _ hτ ↦ hτ.1))
    exact absurd h0 hpos_int.ne'
  exact ⟨hE, haut, hE00, hint1, hint2, hne_z,
    limitingWaveOp_comp_charFlow_of_autonomous hE haut ⊤ zero_le_one z hint1 hint2⟩

end AutonomousWitness

end Papers.arxiv_2509_08072

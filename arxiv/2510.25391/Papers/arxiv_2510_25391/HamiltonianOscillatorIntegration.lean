module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dorodnitsyn, Roman Kozlov, Sergey
   Meleshko, "Symmetry Approach to Integration of Ordinary Differential Equations with Retarded
   Argument", arXiv:2510.25391 (v3), https://arxiv.org/abs/2510.25391, DOI:
   https://doi.org/10.46298/ocnmp.16819. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25391.HamiltonianOscillator
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Delay Oscillator: Non-Conservation Proofs and Recursive Cauchy Integration

Formalizes the second half of Subsection 6.7 of Dorodnitsyn, Kozlov,
and Meleshko (`arXiv:2510.25391v3`), under standard Lean axioms.

## Main declarations

* Non-conservation and off-shell impossibility proofs for $X_3$, $X_4$, and $X_5$:
  `hamOsc_X3_invariance`, `hamNoetherDiffTerm_hamOsc_X3`,
  `hamOsc_X3_canonical_not_implies_horizontalVar`, `hamOsc_X4_scaling`,
  `hamOsc_X4_not_variational_witness`, `hamOsc_two_mul_tilde_not_divergence`, `hamOscDivJet5`,
  `hamOsc_X5_divergence_invariance`, `isDivergenceInvariantDelayHamiltonian_hamOsc_X5`,
  `hamOscC5`, `hamOsc_X5_dd_relation`, `hamOsc_X5_witness_not_conserved`,
  `hamOsc_X5_shiftDiffOp_P5_not_exact_deriv`, `hamOsc_X5_deriv_C5_not_exact_shiftDiff`.
* Algebraic elimination `(6.49)`–`(6.50)` and recursive $n$-step Cauchy integration:
  `hamOsc_q_sum_eq_of_first_integrals`, `hamOsc_p_sum_eq_of_first_integrals`,
  `hamOsc_shifted_recursion`, `hamOsc_constants_from_initial_data`, `hamOsc_step_one_solution`,
  `hamOsc_step_two_solution`, `hamOsc_n_step_solution`, `hamOsc_cauchy_n_step_of_canonical`.

## Source correspondence

* Subsection 6.7:
  non-conservation witnesses for $X_3, X_4, X_5$, exact-derivative/difference impossibilities,
  algebraic elimination `(6.49)`–`(6.50)`, and recursive Cauchy solution formulas.

## Formalization Notes

None in Subsection 6.7.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2510_25391

private theorem hasDerivAt_sub_delay {g : ℝ → ℝ} {g' t τ : ℝ} (hg : HasDerivAt g g' (t - τ)) :
    HasDerivAt (fun s ↦ g (s - τ)) g' t :=
  (HasDerivAt.comp t hg ((hasDerivAt_id t).sub_const τ)).congr_deriv (mul_one g')
private theorem hasDerivAt_add_delay {g : ℝ → ℝ} {g' t τ : ℝ} (hg : HasDerivAt g g' (t + τ)) :
    HasDerivAt (fun s ↦ g (s + τ)) g' t :=
  (HasDerivAt.comp t hg ((hasDerivAt_id t).add_const τ)).congr_deriv (mul_one g')

/-! ### Symmetries $X_3$, $X_4$, and $X_5$: Non-Conservations and Impossibility Proofs -/

theorem hamOsc_X3_invariance (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamInvarianceLHS τ 1 0 0 1 hamOscHamiltonian hamOscXi3 hamOscEta3 hamOscNu3 q p t = 0 := by
  rw [hamInvarianceLHS_eq_expanded,
    show hamXi hamOscXi3 q p = fun _ ↦ 1 from by ext _; simp,
    show hamEta hamOscEta3 q p = fun _ ↦ 0 from by ext _; simp,
    show hamNu hamOscNu3 q p = fun _ ↦ 0 from by ext _; simp, deriv_const]
  simp [evalHam_def]
@[simp] theorem hamNoetherDiffTerm_hamOsc_X3 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian hamOscXi3 hamOscEta3 hamOscNu3 q p t = 0 := by
  rw [hamNoetherDiffTerm_def,
    show hamXi hamOscXi3 q p = fun _ ↦ 1 from by ext _; simp,
    show hamEta hamOscEta3 q p = fun _ ↦ 0 from by ext _; simp,
    show hamNu hamOscNu3 q p = fun _ ↦ 0 from by ext _; simp, deriv_const]
  simp [evalHam_def]
theorem hamOsc_X3_canonical_not_implies_horizontalVar :
    IsDelayCanonicalHamSolution (Real.pi / 2) 1 0 0 1 hamOscHamiltonian Real.sin Real.cos ∧
      hamVarT (Real.pi / 2) 0 1 hamOscHamiltonian Real.sin Real.cos 0 = -2 ∧
      hamVarT (Real.pi / 2) 0 1 hamOscHamiltonian Real.sin Real.cos 0 ≠ 0 ∧
      deriv (hamNoetherCurrent (Real.pi / 2) 1 0 0 1 hamOscHamiltonian
        hamOscXi3 hamOscEta3 Real.sin Real.cos) 0 = 2 ∧
      deriv (hamNoetherCurrent (Real.pi / 2) 1 0 0 1 hamOscHamiltonian
        hamOscXi3 hamOscEta3 Real.sin Real.cos) 0 ≠
        shiftDiffOp (Real.pi / 2) (hamNoetherDiffTerm (Real.pi / 2) 1 0 1 hamOscHamiltonian
          hamOscXi3 hamOscEta3 hamOscNu3 Real.sin Real.cos) 0 := by
  have hdq (x) : DifferentiableAt ℝ (deriv Real.sin) x := by
    rw [Real.deriv_sin]; exact Real.differentiableAt_cos
  have hT : hamVarT (Real.pi / 2) 0 1 hamOscHamiltonian Real.sin Real.cos 0 = -2 := by
    have hbr : (fun s ↦ 0 * (Real.cos s * deriv Real.sin s -
          Real.cos (s - Real.pi / 2) * deriv Real.sin (s - Real.pi / 2)) +
        1 * (Real.cos (s + Real.pi / 2) * deriv Real.sin s -
          Real.cos s * deriv Real.sin (s - Real.pi / 2))) = fun s ↦ (-2 * s.sin) * s.cos := by
      ext s; simp only [Real.deriv_sin, Real.cos_add, Real.cos_sub, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; ring
    have hev : evalHam (Real.pi / 2) hamOscHamiltonian Real.sin Real.cos = fun _ ↦ 0 := by
      ext s; rw [evalHam_hamOscHamiltonian]
      simp only [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    rw [hamVarT_def, evalHam_add_delay, evalHam_def, hbr, hev,
      (((Real.hasDerivAt_sin 0).const_mul (-2)).fun_mul (Real.hasDerivAt_cos 0)).deriv,
      Real.cos_zero, Real.sin_zero]; norm_num
  have hId := hamiltonian_noether_identity_shiftDiffOp (Real.pi / 2) 1 0 0 1 hamOscHamiltonian
    hamOscXi3 hamOscEta3 hamOscNu3 Real.sin Real.cos 0 Real.differentiableAt_sin
    Real.differentiableAt_sin (hdq 0) (hdq _) Real.differentiableAt_cos Real.differentiableAt_cos
    Real.differentiableAt_cos
    ((contDiff_uncurry6_hamOscHamiltonian (n := 1)).differentiable one_ne_zero _)
    (by rw [hamXi_def]; simp only [hamOscXi3_apply]; exact differentiableAt_const (1 : ℝ))
    (by rw [hamEta_def]; simp only [hamOscEta3_apply]; exact differentiableAt_const (0 : ℝ))
  have hSol := isDelayCanonicalHamSolution_hamOscHamiltonian_sin_cos (Real.pi / 2)
  have hExt : hamLocalExtremal (Real.pi / 2) 1 0 0 1 hamOscHamiltonian
      hamOscXi3 hamOscEta3 hamOscNu3 Real.sin Real.cos 0 = -2 := by
    rw [hamLocalExtremal_def, hamOscXi3_apply, hamOscEta3_apply, hamOscNu3_apply, hT]; ring
  have hS0 : shiftDiffOp (Real.pi / 2) (hamNoetherDiffTerm (Real.pi / 2) 1 0 1 hamOscHamiltonian
      hamOscXi3 hamOscEta3 hamOscNu3 Real.sin Real.cos) 0 = 0 := by
    rw [shiftDiffOp_apply, hamNoetherDiffTerm_hamOsc_X3, hamNoetherDiffTerm_hamOsc_X3, sub_self]
  have hC : deriv (hamNoetherCurrent (Real.pi / 2) 1 0 0 1 hamOscHamiltonian
      hamOscXi3 hamOscEta3 Real.sin Real.cos) 0 = 2 := by
    rw [hamOsc_X3_invariance, hExt, hS0] at hId; linarith
  exact ⟨hSol, hT, by rw [hT]; norm_num, hC, by rw [hC, hS0]; norm_num⟩

theorem hamOsc_X4_scaling (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamInvarianceLHS τ 1 0 0 1 hamOscHamiltonian hamOscXi4 hamOscEta4 hamOscNu4 q p t =
      2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q p t := by
  rw [hamInvarianceLHS_eq_expanded, hamTilde_hamOscHamiltonian,
    show hamXi hamOscXi4 q p = fun _ ↦ 0 from by ext _; simp,
    show hamEta hamOscEta4 q p = q from by ext _; simp,
    show hamNu hamOscNu4 q p = p from by ext _; simp, deriv_const]
  simp [evalHam_def]; ring
theorem hamOsc_X4_not_variational_witness :
    IsDelayCanonicalHamSolution (Real.pi / 2) 1 0 0 1 hamOscHamiltonian Real.sin Real.cos ∧
      hamInvarianceLHS (Real.pi / 2) 1 0 0 1 hamOscHamiltonian
        hamOscXi4 hamOscEta4 hamOscNu4 Real.sin Real.cos (Real.pi / 4) = 2 ∧
      hamInvarianceLHS (Real.pi / 2) 1 0 0 1 hamOscHamiltonian
        hamOscXi4 hamOscEta4 hamOscNu4 Real.sin Real.cos (Real.pi / 4) ≠ 0 := by
  refine ⟨isDelayCanonicalHamSolution_hamOscHamiltonian_sin_cos (Real.pi / 2), ?_, ?_⟩
  · rw [hamOsc_X4_scaling, hamTilde_hamOscHamiltonian, Real.deriv_sin,
      Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hsq := Real.sin_sq_add_cos_sq (Real.pi / 4)
    have h2 : 2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 := by
      have hs : Real.sin (2 * (Real.pi / 4)) = 1 := by
        rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      rw [Real.sin_two_mul] at hs; exact hs
    linarith
  · rw [hamOsc_X4_scaling, hamTilde_hamOscHamiltonian, Real.deriv_sin,
      Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hs : 2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 := by
      have h := Real.sin_two_mul (Real.pi / 4)
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h; exact h.symm
    linarith

private def posSq (x : ℝ) : ℝ := max 0 x ^ 2
private def posCube (x : ℝ) : ℝ := x * posSq x
private theorem posSq_eq_mul (x : ℝ) : posSq x = x * max 0 x := by
  unfold posSq; rcases le_total 0 x with hx | hx <;> [rw [max_eq_right hx]; rw [max_eq_left hx]]
    <;> ring
private theorem hasDerivAt_posSq (x : ℝ) : HasDerivAt posSq (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, mul_zero]; refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy using by simp [posSq, max_eq_left hy.le]
  · rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact HasDerivWithinAt.union
      ((hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
        (fun y hy ↦ by simp [posSq, max_eq_left hy]) (by simp [posSq]))
      ((((hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)).hasDerivWithinAt).congr
        (fun y hy ↦ by simp [posSq, max_eq_right hy]) (by simp [posSq]))
  · rw [max_eq_right hx.le]; refine ((hasDerivAt_pow 2 x).congr_deriv (by ring)
      ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using by simp [posSq, max_eq_right hy.le]
private theorem hasDerivAt_posCube (x : ℝ) : HasDerivAt posCube (3 * posSq x) x :=
  ((hasDerivAt_id x).mul (hasDerivAt_posSq x)).congr_deriv (by
    dsimp only [id_eq]; rw [one_mul, ← mul_assoc, mul_comm x 2, mul_assoc, ← posSq_eq_mul]; ring)
private theorem contDiff_two_posCube : ContDiff ℝ 2 posCube := by
  have hc1 : ContDiff ℝ 1 posSq := (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr
    ⟨fun x ↦ (hasDerivAt_posSq x).differentiableAt, by simp, by
      rw [funext fun x ↦ (hasDerivAt_posSq x).deriv]
      exact contDiff_zero.mpr (continuous_const.mul (continuous_const.max continuous_id))⟩
  exact (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun x ↦ (hasDerivAt_posCube x).differentiableAt, by simp, by
      rw [funext fun x ↦ (hasDerivAt_posCube x).deriv]; exact contDiff_const.mul hc1⟩

/-- **Non-divergence theorem for $2\tilde{H}$**: for $\tau > 0$, $2\tilde{H}$ is not a sum of
total and shift-difference divergences $D(V) + (1 - S_+) W$. -/
theorem hamOsc_two_mul_tilde_not_divergence {τ : ℝ} (hτ : 0 < τ) :
    ¬ ∃ (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
        (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
        ContDiff ℝ 1 (uncurry9 V) ∧ Continuous (uncurry10 W) ∧
        ∀ q p : ℝ → ℝ, ContDiff ℝ 2 q → ContDiff ℝ 1 p → ∀ t : ℝ,
          2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q p t =
            deriv (evalHamFirstOrderJet τ q p V) t +
              (evalHamLagJet τ q p W t - evalHamLagJet τ q p W (t + τ)) := by
  rintro ⟨V, W, hV, hW, hId⟩
  let r : ℝ → ℝ := fun t ↦ t * (2 * τ - t)
  let q₁ : ℝ → ℝ := fun t ↦ posCube (r t)
  let q₀ : ℝ → ℝ := fun _ ↦ 0; let p₀ : ℝ → ℝ := fun _ ↦ 0
  have hq₁ : ContDiff ℝ 2 q₁ :=
    contDiff_two_posCube.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))
  have hdq₁ : ∀ t, HasDerivAt q₁ (3 * posSq (r t) * (2 * τ - 2 * t)) t := fun t ↦
    (HasDerivAt.comp t (hasDerivAt_posCube (r t))
      ((hasDerivAt_id t).mul ((hasDerivAt_const t (2 * τ)).sub (hasDerivAt_id t)))).congr_deriv
      (by dsimp only [id_eq]; ring)
  have hq₁_out : ∀ t, (t ≤ 0 ∨ 2 * τ ≤ t) → q₁ t = 0 ∧ deriv q₁ t = 0 := fun t ht ↦ by
    have hr0 : r t ≤ 0 := ht.elim (fun h ↦ mul_nonpos_of_nonpos_of_nonneg h (by linarith))
      (fun h ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    have hsq : posSq (r t) = 0 := by simp [posSq, max_eq_left hr0]
    exact ⟨by simp [q₁, posCube, hsq], by rw [(hdq₁ t).deriv, hsq]; ring⟩
  have hint : ∀ {q : ℝ → ℝ}, ContDiff ℝ 2 q →
      (∫ t in (-4 * τ)..(4 * τ), 2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q p₀ t) =
        (evalHamFirstOrderJet τ q p₀ V (4 * τ) - evalHamFirstOrderJet τ q p₀ V (-4 * τ)) +
          ((∫ s in (-4 * τ)..(-3 * τ), evalHamLagJet τ q p₀ W s) -
            ∫ s in (4 * τ)..(5 * τ), evalHamLagJet τ q p₀ W s) := fun {q} hq ↦ by
    have hdq := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hq).2.2
    have hq1 := hq.of_le one_le_two
    have hp0_1 : ContDiff ℝ 1 p₀ := contDiff_const
    have hadd : ContDiff ℝ 1 (fun s : ℝ ↦ s + τ) := contDiff_id.add contDiff_const
    have hsub : ContDiff ℝ 1 (fun s : ℝ ↦ s - τ) := contDiff_id.sub contDiff_const
    have hV_cd : ContDiff ℝ 1 (evalHamFirstOrderJet τ q p₀ V) := by
      rw [show evalHamFirstOrderJet τ q p₀ V = (uncurry9 V) ∘ (fun s ↦ (![s + τ, s, s - τ,
          q (s + τ), q s, q (s - τ), p₀ (s + τ), p₀ s, p₀ (s - τ)] : Fin 9 → ℝ)) from
          funext fun s ↦ evalHamFirstOrderJet_def τ q p₀ V s]
      exact hV.comp (contDiff_pi.mpr fun i ↦ by
        fin_cases i; exacts [hadd, contDiff_id, hsub, hq1.comp hadd, hq1, hq1.comp hsub,
          hp0_1.comp hadd, hp0_1, hp0_1.comp hsub])
    have hdV := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hV_cd).2.2.continuous
    have hdp0 : Continuous (deriv p₀) := by
      rw [show deriv p₀ = fun _ : ℝ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ 0]
      exact continuous_const
    have hW_ct : Continuous (evalHamLagJet τ q p₀ W) := by
      rw [show evalHamLagJet τ q p₀ W = (uncurry10 W) ∘ (fun s ↦ (![s, s - τ, q s, q (s - τ),
          p₀ s, p₀ (s - τ), deriv q s, deriv q (s - τ), deriv p₀ s, deriv p₀ (s - τ)] :
          Fin 10 → ℝ)) from funext fun s ↦ evalHamLagJet_def τ q p₀ W s]
      exact hW.comp (continuous_pi fun i ↦ by
        fin_cases i; exacts [continuous_id, hsub.continuous, hq1.continuous,
          (hq1.comp hsub).continuous, hp0_1.continuous, (hp0_1.comp hsub).continuous,
          hdq.continuous, (hdq.comp hsub).continuous, hdp0, hdp0.comp hsub.continuous])
    have hiV := hdV.intervalIntegrable (μ := MeasureTheory.volume) (-4 * τ) (4 * τ)
    have hiW := hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (-4 * τ) (4 * τ)
    have hiWs : IntervalIntegrable (fun s ↦ evalHamLagJet τ q p₀ W (s + τ))
        MeasureTheory.volume (-4 * τ) (4 * τ) :=
      (hW_ct.comp hadd.continuous).intervalIntegrable (-4 * τ) (4 * τ)
    have hsh : (∫ s in (-4 * τ)..(4 * τ), evalHamLagJet τ q p₀ W (s + τ)) =
        ∫ s in (-3 * τ)..(5 * τ), evalHamLagJet τ q p₀ W s := by
      simpa only [show -4 * τ + τ = -3 * τ by ring, show 4 * τ + τ = 5 * τ by ring] using
        intervalIntegral.integral_comp_add_right (fun s ↦ evalHamLagJet τ q p₀ W s) τ
          (a := -4 * τ) (b := 4 * τ)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (-4 * τ) (-3 * τ))
      (hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (-3 * τ) (4 * τ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (-3 * τ) (4 * τ))
      (hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (4 * τ) (5 * τ))
    rw [intervalIntegral.integral_congr fun t _ ↦ hId q p₀ hq contDiff_const t,
      intervalIntegral.integral_add hiV (hiW.sub hiWs),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hV_cd.differentiable one_ne_zero t).hasDerivAt) hiV,
      intervalIntegral.integral_sub hiW hiWs, hsh]; linarith
  have hV_eq : ∀ s, (s ≤ -3 * τ ∨ 4 * τ ≤ s) →
      evalHamFirstOrderJet τ q₁ p₀ V s = evalHamFirstOrderJet τ q₀ p₀ V s := fun s hs ↦ by
    have h1 := hs.imp (fun h ↦ show s + τ ≤ 0 by linarith) (fun h ↦ show 2 * τ ≤ s + τ by linarith)
    have h2 := hs.imp (fun h ↦ show s ≤ 0 by linarith) (fun h ↦ show 2 * τ ≤ s by linarith)
    have h3 := hs.imp (fun h ↦ show s - τ ≤ 0 by linarith) (fun h ↦ show 2 * τ ≤ s - τ by linarith)
    simp [q₀, (hq₁_out _ h1).1, (hq₁_out _ h2).1, (hq₁_out _ h3).1]
  have hW_eq : ∀ s, (s ≤ -3 * τ ∨ 4 * τ ≤ s) →
      evalHamLagJet τ q₁ p₀ W s = evalHamLagJet τ q₀ p₀ W s := fun s hs ↦ by
    have h1 := hs.imp (fun h ↦ show s ≤ 0 by linarith) (fun h ↦ show 2 * τ ≤ s by linarith)
    have h2 := hs.imp (fun h ↦ show s - τ ≤ 0 by linarith) (fun h ↦ show 2 * τ ≤ s - τ by linarith)
    simp [q₀, (hq₁_out _ h1).1, (hq₁_out _ h1).2, (hq₁_out _ h2).1, (hq₁_out _ h2).2]
  have hInt0 : (∫ t in (-4 * τ)..(4 * τ), 2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q₁ p₀ t) =
      0 := by
    have hi1 := hint hq₁; have hi0 := hint (contDiff_const : ContDiff ℝ 2 q₀)
    have hH0 : (∫ t in (-4 * τ)..(4 * τ), 2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q₀ p₀ t) =
        0 := by
      simp [hamTilde_hamOscHamiltonian, q₀, p₀]
    have hWa : (∫ s in (-4 * τ)..(-3 * τ), evalHamLagJet τ q₁ p₀ W s) =
        ∫ s in (-4 * τ)..(-3 * τ), evalHamLagJet τ q₀ p₀ W s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hs; exact hW_eq s (Or.inl hs.2)
    have hWb : (∫ s in (4 * τ)..(5 * τ), evalHamLagJet τ q₁ p₀ W s) =
        ∫ s in (4 * τ)..(5 * τ), evalHamLagJet τ q₀ p₀ W s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hs; exact hW_eq s (Or.inr hs.1)
    rw [hH0] at hi0
    rw [hV_eq (4 * τ) (Or.inr le_rfl), hV_eq (-4 * τ) (Or.inl (by linarith)), hWa, hWb] at hi1
    linarith
  have hneg_eq : (fun t ↦ -(2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q₁ p₀ t)) =
      fun t ↦ 2 * (q₁ t * q₁ (t - τ)) := funext fun t ↦ by
    rw [hamTilde_hamOscHamiltonian]; simp [p₀]
  have hneg_ct : Continuous (fun t ↦ -(2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q₁ p₀ t)) := by
    rw [hneg_eq]
    exact continuous_const.mul (hq₁.continuous.mul (hq₁.continuous.comp (continuous_id.sub
      continuous_const)))
  have hnonneg : ∀ t, 0 ≤ -(2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q₁ p₀ t) := fun t ↦ by
    rw [congr_fun hneg_eq t]; by_cases ht : τ < t ∧ t < 2 * τ
    · have hq1_nn : 0 ≤ q₁ t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      have hq2_nn : 0 ≤ q₁ (t - τ) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      positivity
    · rcases le_or_gt t τ with hle | hgt
      · have h0 := hq₁_out (t - τ) (Or.inl (by linarith)); rw [h0.1]; norm_num
      · have h0 := hq₁_out t (Or.inr (le_of_not_gt fun hlt ↦ ht ⟨hgt, hlt⟩))
        rw [h0.1]; norm_num
  have hmid_pos : 0 < -(2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q₁ p₀ (3 * τ / 2)) := by
    rw [congr_fun hneg_eq (3 * τ / 2)]
    have hpos : 0 < 3 * τ ^ 2 / 4 := by positivity
    have hq_pos : ∀ s, r s = 3 * τ ^ 2 / 4 → 0 < q₁ s := fun s hs ↦ by
      dsimp only [q₁, posCube, posSq]; rw [hs, max_eq_right hpos.le]; positivity
    have h1 := hq_pos (3 * τ / 2) (by dsimp [r]; ring)
    have h2 := hq_pos (3 * τ / 2 - τ) (by dsimp [r]; ring); positivity
  have hIntPos : 0 < ∫ t in (-4 * τ)..(4 * τ),
      -(2 * hamTilde τ 1 0 0 1 hamOscHamiltonian q₁ p₀ t) :=
    intervalIntegral.integral_pos (by linarith) hneg_ct.continuousOn (fun x _ ↦ hnonneg x)
      ⟨3 * τ / 2, ⟨by linarith, by linarith⟩, hmid_pos⟩
  rw [intervalIntegral.integral_neg, hInt0, neg_zero] at hIntPos; exact lt_irrefl 0 hIntPos

/-- Divergence jet $V_5 = p p^- - q q^-$ for $X_5$. -/
def hamOscDivJet5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ _ q qm _ p pm ↦ p * pm - q * qm
@[simp, grind =] theorem hamOscDivJet5_apply (tp t tm qp q qm pp p pm : ℝ) :
    hamOscDivJet5 tp t tm qp q qm pp p pm = p * pm - q * qm := by rfl
theorem hamOsc_X5_divergence_invariance (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hp : DifferentiableAt ℝ p t) (hpm : DifferentiableAt ℝ p (t - τ)) :
    hamInvarianceLHS τ 1 0 0 1 hamOscHamiltonian hamOscXi5 hamOscEta5 hamOscNu5 q p t =
      deriv (evalHamFirstOrderJet τ q p hamOscDivJet5) t := by
  have hd : HasDerivAt (fun s ↦ p s * p (s - τ) - q s * q (s - τ))
      ((deriv p t * p (t - τ) + p t * deriv p (t - τ)) -
        (deriv q t * q (t - τ) + q t * deriv q (t - τ))) t :=
    (hp.hasDerivAt.mul (hasDerivAt_sub_delay hpm.hasDerivAt)).sub
      (hq.hasDerivAt.mul (hasDerivAt_sub_delay hqm.hasDerivAt))
  rw [show evalHamFirstOrderJet τ q p hamOscDivJet5 = fun s ↦ p s * p (s - τ) - q s * q (s - τ)
      from funext fun _ ↦ by simp, hd.deriv, hamInvarianceLHS_eq_expanded,
    show hamXi hamOscXi5 q p = fun _ ↦ 0 from by ext _; simp,
    show hamEta hamOscEta5 q p = p from by ext _; simp,
    show hamNu hamOscNu5 q p = fun s ↦ -q s from by ext _; simp, deriv_const]
  simp [evalHam_def]; ring
theorem isDivergenceInvariantDelayHamiltonian_hamOsc_X5 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hp : DifferentiableAt ℝ p t) (hpm : DifferentiableAt ℝ p (t - τ)) :
    IsDivergenceInvariantDelayHamiltonian τ 1 0 0 1 hamOscHamiltonian
      hamOscXi5 hamOscEta5 hamOscNu5 hamOscDivJet5 (fun _ _ _ _ _ _ _ _ _ _ ↦ 0) q p t := by
  rw [isDivergenceInvariantDelayHamiltonian_iff,
    hamOsc_X5_divergence_invariance τ q p t hq hqm hp hpm]; simp

/-- Modified Noether continuous quantity $C_5 - V_5 = p p^+ + q q^-$ for $X_5$. -/
def hamOscC5 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ := p t * p (t + τ) + q t * q (t - τ)
theorem hamOscC5_def (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamOscC5 τ q p t = p t * p (t + τ) + q t * q (t - τ) := by rfl
theorem hamOscC5_eq_noether_sub_div (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamOscC5 τ q p t = hamNoetherCurrent τ 1 0 0 1 hamOscHamiltonian hamOscXi5 hamOscEta5 q p t -
      evalHamFirstOrderJet τ q p hamOscDivJet5 t := by
  rw [hamOscC5_def, hamNoetherCurrent_def]; simp; ring
theorem hamNoetherDiffTerm_hamOsc_X5 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian hamOscXi5 hamOscEta5 hamOscNu5 q p t =
      p t * deriv p (t - τ) - q (t - τ) * deriv q t - q t * p (t - τ) + q (t - τ) * p t := by
  rw [hamNoetherDiffTerm_def,
    show hamXi hamOscXi5 q p = fun _ ↦ 0 from by ext _; simp,
    show hamEta hamOscEta5 q p = p from by ext _; simp,
    show hamNu hamOscNu5 q p = fun s ↦ -q s from by ext _; simp,
    deriv_const]
  simp [evalHam_def]; ring
theorem hamOsc_X5_dd_relation (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hSol : IsDelayCanonicalHamSolution τ 1 0 0 1 hamOscHamiltonian q p) :
    deriv (hamOscC5 τ q p) t = shiftDiffOp τ (hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian
      hamOscXi5 hamOscEta5 hamOscNu5 q p) t := by
  have hxi5 : hamOscXi5 = fun _ _ _ ↦ 0 := by ext _ _ _; simp
  rw [hxi5]
  have hNoe := hamiltonian_noether_divergence_canonical_zero_xi τ 1 0 0 1 hamOscHamiltonian
    hamOscEta5 hamOscNu5 q p (evalHamFirstOrderJet τ q p hamOscDivJet5) (fun _ ↦ 0) t
    hpp hp hpm (by rw [hamEta_def]; simp only [hamOscEta5_apply]; exact hp)
    (by
      rw [show evalHamFirstOrderJet τ q p hamOscDivJet5 = fun s ↦ p s * p (s - τ) - q s * q (s - τ)
        from funext fun _ ↦ by simp]
      exact (hp.mul (hasDerivAt_sub_delay hpm.hasDerivAt).differentiableAt).sub
        (hq.mul (hasDerivAt_sub_delay hqm.hasDerivAt).differentiableAt))
    (by rw [← hxi5, hamOsc_X5_divergence_invariance τ q p t hq hqm hp hpm]; ring) hSol
  have hEq : (fun s ↦ hamNoetherCurrent τ 1 0 0 1 hamOscHamiltonian (fun _ _ _ ↦ 0)
      hamOscEta5 q p s - evalHamFirstOrderJet τ q p hamOscDivJet5 s) = hamOscC5 τ q p :=
    funext fun s ↦ by rw [← hxi5]; exact (hamOscC5_eq_noether_sub_div τ q p s).symm
  simpa only [hEq, sub_zero] using hNoe

theorem hamOsc_X5_witness_not_conserved :
    IsDelayCanonicalHamSolution (Real.pi / 2) 1 0 0 1 hamOscHamiltonian Real.sin Real.cos ∧
      deriv (hamOscC5 (Real.pi / 2) Real.sin Real.cos) 0 = -2 ∧
      deriv (hamOscC5 (Real.pi / 2) Real.sin Real.cos) 0 ≠ 0 ∧
      shiftDiffOp (Real.pi / 2) (hamNoetherDiffTerm (Real.pi / 2) 1 0 1 hamOscHamiltonian
        hamOscXi5 hamOscEta5 hamOscNu5 Real.sin Real.cos) 0 = -2 ∧
      shiftDiffOp (Real.pi / 2) (hamNoetherDiffTerm (Real.pi / 2) 1 0 1 hamOscHamiltonian
        hamOscXi5 hamOscEta5 hamOscNu5 Real.sin Real.cos) 0 ≠ 0 := by
  have hc5 : hamOscC5 (Real.pi / 2) Real.sin Real.cos = fun s ↦ -Real.sin (2 * s) :=
    funext fun s ↦ by
      rw [hamOscC5_def, Real.cos_add, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Real.sin_two_mul]; ring
  have hd : deriv (hamOscC5 (Real.pi / 2) Real.sin Real.cos) 0 = -2 := by
    have h0 : HasDerivAt (fun s ↦ -Real.sin (2 * s)) (-2 * Real.cos (2 * 0)) 0 := by
      have h1 := (Real.hasDerivAt_sin (2 * (0 : ℝ))).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      exact (h1.neg).congr_deriv (by ring)
    rw [hc5, h0.deriv]; norm_num
  have hdd := (hamOsc_X5_dd_relation (Real.pi / 2) Real.sin Real.cos 0
    Real.differentiableAt_sin Real.differentiableAt_sin Real.differentiableAt_cos
    Real.differentiableAt_cos Real.differentiableAt_cos
    (isDelayCanonicalHamSolution_hamOscHamiltonian_sin_cos (Real.pi / 2))).symm
  rw [hd] at hdd
  exact ⟨isDelayCanonicalHamSolution_hamOscHamiltonian_sin_cos (Real.pi / 2), hd,
    by rw [hd]; norm_num, hdd, by rw [hdd]; norm_num⟩

private theorem hasDerivAt_poly_basis_m1 (τ : ℝ) :
    let ψp : ℝ → ℝ := fun s ↦ s ^ 2 * (s + τ) ^ 2 / (4 * τ ^ 4)
    let ψ0 : ℝ → ℝ := fun s ↦ (s - τ) ^ 2 * (s + τ) ^ 2 / τ ^ 4
    let φp : ℝ → ℝ := fun s ↦ s ^ 2 * (s + τ) ^ 2 * (s - τ) / (4 * τ ^ 4)
    let φ0 : ℝ → ℝ := fun s ↦ s * (s - τ) ^ 2 * (s + τ) ^ 2 / τ ^ 4
    (∀ s, HasDerivAt ψp ((2 * s * (s + τ) ^ 2 + s ^ 2 * (2 * (s + τ))) / (4 * τ ^ 4)) s) ∧
    (∀ s, HasDerivAt ψ0 ((2 * (s - τ) * (s + τ) ^ 2 + (s - τ) ^ 2 * (2 * (s + τ))) / τ ^ 4) s) ∧
    (∀ s, HasDerivAt φp (((2 * s * (s + τ) ^ 2 + s ^ 2 * (2 * (s + τ))) * (s - τ) +
      s ^ 2 * (s + τ) ^ 2) / (4 * τ ^ 4)) s) ∧
    (∀ s, HasDerivAt φ0 (((s - τ) ^ 2 * (s + τ) ^ 2 + s * (2 * (s - τ) * (s + τ) ^ 2 +
      (s - τ) ^ 2 * (2 * (s + τ)))) / τ ^ 4) s) := by
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · have ha : HasDerivAt (fun x ↦ x + τ) 1 s := by simpa using (hasDerivAt_id s).add_const τ
    have h1 := ((hasDerivAt_pow 2 s).mul (ha.pow 2)).div_const (4 * τ ^ 4)
    exact h1.congr_deriv (by simp)
  · have ha : HasDerivAt (fun x ↦ x + τ) 1 s := by simpa using (hasDerivAt_id s).add_const τ
    have hb : HasDerivAt (fun x ↦ x - τ) 1 s := by simpa using (hasDerivAt_id s).sub_const τ
    have h1 := ((hb.pow 2).mul (ha.pow 2)).div_const (τ ^ 4)
    exact h1.congr_deriv (by simp)
  · have ha : HasDerivAt (fun x ↦ x + τ) 1 s := by simpa using (hasDerivAt_id s).add_const τ
    have hb : HasDerivAt (fun x ↦ x - τ) 1 s := by simpa using (hasDerivAt_id s).sub_const τ
    have h1 := (((hasDerivAt_pow 2 s).mul (ha.pow 2)).mul hb).div_const (4 * τ ^ 4)
    exact h1.congr_deriv (by simp)
  · have ha : HasDerivAt (fun x ↦ x + τ) 1 s := by simpa using (hasDerivAt_id s).add_const τ
    have hb : HasDerivAt (fun x ↦ x - τ) 1 s := by simpa using (hasDerivAt_id s).sub_const τ
    have h1 := (((hasDerivAt_id s).mul (hb.pow 2)).mul (ha.pow 2)).div_const (τ ^ 4)
    exact h1.congr_deriv (by simp; ring)

/-- Off-shell impossibility of converting $(S_+ - 1) P_5$ identically into $D(Q)$ for a
nine-argument phase-space jet $Q$. -/
theorem hamOsc_X5_shiftDiffOp_P5_not_exact_deriv {τ : ℝ} (hτ : 0 < τ) :
    ¬ ∃ Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ, Differentiable ℝ (uncurry9 Q) ∧
      ∀ q p : ℝ → ℝ, ContDiff ℝ 1 q → ContDiff ℝ 1 p → ∀ t : ℝ,
        evalTotalDerivHamFirstOrderJet τ q p Q t =
          shiftDiffOp τ (hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian
            hamOscXi5 hamOscEta5 hamOscNu5 q p) t := by
  rintro ⟨Q, hQ, hId⟩
  have hτ0 : τ ≠ 0 := hτ.ne'
  let ψp : ℝ → ℝ := fun s ↦ s ^ 2 * (s + τ) ^ 2 / (4 * τ ^ 4)
  let ψ0 : ℝ → ℝ := fun s ↦ (s - τ) ^ 2 * (s + τ) ^ 2 / τ ^ 4
  let φp : ℝ → ℝ := fun s ↦ s ^ 2 * (s + τ) ^ 2 * (s - τ) / (4 * τ ^ 4)
  let φ0 : ℝ → ℝ := fun s ↦ s * (s - τ) ^ 2 * (s + τ) ^ 2 / τ ^ 4
  obtain ⟨dψp, dψ0, dφp, dφ0⟩ := hasDerivAt_poly_basis_m1 τ
  let q₀ : ℝ → ℝ := fun _ ↦ 0
  let pFun : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d s ↦ a * ψp s + b * ψ0 s + c * φp s + d * φ0 s
  have hp_cd (a b c d) : ContDiff ℝ 1 (pFun a b c d) := by
    have h1 : ContDiff ℝ 1 ψp := ((contDiff_id.pow 2).mul
      ((contDiff_id.add contDiff_const).pow 2)).div_const _
    have h2 : ContDiff ℝ 1 ψ0 := (((contDiff_id.sub contDiff_const).pow 2).mul
      ((contDiff_id.add contDiff_const).pow 2)).div_const _
    have h3 : ContDiff ℝ 1 φp := (((contDiff_id.pow 2).mul
      ((contDiff_id.add contDiff_const).pow 2)).mul (contDiff_id.sub contDiff_const)).div_const _
    have h4 : ContDiff ℝ 1 φ0 := ((contDiff_id.mul ((contDiff_id.sub contDiff_const).pow 2)).mul
      ((contDiff_id.add contDiff_const).pow 2)).div_const _
    exact (((contDiff_const.mul h1).add (contDiff_const.mul h2)).add (contDiff_const.mul h3)).add
      (contDiff_const.mul h4)
  have hvals (a b c d) : pFun a b c d τ = a ∧ pFun a b c d 0 = b ∧ pFun a b c d (-τ) = 0 ∧
      deriv (pFun a b c d) τ = a * (3 / τ) + c ∧ deriv (pFun a b c d) 0 = d ∧
      deriv (pFun a b c d) (-τ) = 0 := by
    have hd (s) : HasDerivAt (pFun a b c d) (a * ((2 * s * (s + τ) ^ 2 + s ^ 2 * (2 * (s + τ))) /
        (4 * τ ^ 4)) + b * ((2 * (s - τ) * (s + τ) ^ 2 + (s - τ) ^ 2 * (2 * (s + τ))) / τ ^ 4) +
        c * (((2 * s * (s + τ) ^ 2 + s ^ 2 * (2 * (s + τ))) * (s - τ) + s ^ 2 * (s + τ) ^ 2) /
          (4 * τ ^ 4)) + d * (((s - τ) ^ 2 * (s + τ) ^ 2 + s * (2 * (s - τ) * (s + τ) ^ 2 +
          (s - τ) ^ 2 * (2 * (s + τ)))) / τ ^ 4)) s :=
      ((((dψp s).const_mul a).add ((dψ0 s).const_mul b)).add ((dφp s).const_mul c)).add
        ((dφ0 s).const_mul d)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pFun, ψp, ψ0, φp, φ0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, zero_div, mul_zero, add_zero]
      field_simp; ring
    · simp only [pFun, ψp, ψ0, φp, φ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_div, mul_zero, zero_sub, zero_add]
      field_simp; ring
    · simp only [pFun, ψp, ψ0, φp, φ0, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_div, zero_mul, add_zero]
    · rw [(hd τ).deriv]; field_simp; ring
    · rw [(hd 0).deriv]; field_simp; ring
    · rw [(hd (-τ)).deriv]; field_simp; ring
  let F : ℝ → ℝ → ℝ := fun a b ↦ Q τ 0 (-τ) 0 0 0 a b 0
  have hDiffF (a b : ℝ) : DifferentiableAt ℝ (uncurry9 Q) ![τ, 0, -τ, 0, 0, 0, a, b, 0] := hQ _
  have hRHS (a b c d) :
      shiftDiffOp τ (hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian
        hamOscXi5 hamOscEta5 hamOscNu5 q₀ (pFun a b c d)) 0 = a * d := by
    obtain ⟨h1, h2, _, _, h5, h6⟩ := hvals a b c d
    rw [shiftDiffOp_apply, hamNoetherDiffTerm_hamOsc_X5, hamNoetherDiffTerm_hamOsc_X5]
    simp only [q₀, zero_add, zero_sub, sub_self, mul_zero, h1, h2, h5, h6]; ring
  have hEval (a b c d) := hId q₀ (pFun a b c d) contDiff_const (hp_cd a b c d) 0
  have hEq : ∀ a b c d, evalTotalDerivHamFirstOrderJet τ q₀ (pFun a b c d) Q 0 = a * d :=
    fun a b c d ↦ (hEval a b c d).trans (hRHS a b c d)
  have hPa (a b : ℝ) : HasDerivAt (fun x ↦ F x b) 0 a := by
    have hda : HasDerivAt (fun x ↦ F x b) (deriv (fun s ↦ Q τ 0 (-τ) 0 0 0 s b 0) a) a := by
      have hupd : Function.update (![τ, 0, -τ, 0, 0, 0, a, b, 0] : Fin 9 → ℝ) 6 a =
          ![τ, 0, -τ, 0, 0, 0, a, b, 0] := Function.update_eq_self _ _
      have h1 : DifferentiableAt ℝ (fun s ↦ uncurry9 Q (Function.update
          (![τ, 0, -τ, 0, 0, 0, a, b, 0] : Fin 9 → ℝ) 6 s)) a :=
        (hupd.symm ▸ hDiffF a b).comp a (hasDerivAt_update _ 6 a).differentiableAt
      have hfun : (fun s ↦ uncurry9 Q (Function.update
            (![τ, 0, -τ, 0, 0, 0, a, b, 0] : Fin 9 → ℝ) 6 s)) = fun x ↦ F x b := by
        ext s; simp [F]
      rw [hfun] at h1; exact h1.hasDerivAt
    have h0 := hEq a b 1 0; have h1 := hEq a b 0 0
    obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := hvals a b 1 0
    obtain ⟨h1b, h2b, h3b, h4b, h5b, h6b⟩ := hvals a b 0 0
    simp only [evalTotalDerivHamFirstOrderJet_def, totalDerivHamFirstOrderJet_def, q₀, deriv_const,
      zero_add, zero_sub, mul_zero, add_zero] at h0 h1
    rw [h1a, h2a, h3a, h4a, h5a, h6a] at h0
    rw [h1b, h2b, h3b, h4b, h5b, h6b] at h1
    have hderiv0 : deriv (fun s ↦ Q τ 0 (-τ) 0 0 0 s b 0) a = 0 := by linarith
    rwa [hderiv0] at hda
  have hPb (a b : ℝ) : HasDerivAt (fun y ↦ F a y) a b := by
    have hdb : HasDerivAt (fun y ↦ F a y) (deriv (fun s ↦ Q τ 0 (-τ) 0 0 0 a s 0) b) b := by
      have hupd : Function.update (![τ, 0, -τ, 0, 0, 0, a, b, 0] : Fin 9 → ℝ) 7 b =
          ![τ, 0, -τ, 0, 0, 0, a, b, 0] := Function.update_eq_self _ _
      have h1 : DifferentiableAt ℝ (fun s ↦ uncurry9 Q (Function.update
          (![τ, 0, -τ, 0, 0, 0, a, b, 0] : Fin 9 → ℝ) 7 s)) b :=
        (hupd.symm ▸ hDiffF a b).comp b (hasDerivAt_update _ 7 b).differentiableAt
      have hfun : (fun s ↦ uncurry9 Q (Function.update
            (![τ, 0, -τ, 0, 0, 0, a, b, 0] : Fin 9 → ℝ) 7 s)) = fun y ↦ F a y := by
        ext s; simp [F]
      rw [hfun] at h1; exact h1.hasDerivAt
    have h0 := hEq a b 0 1; have h1 := hEq a b 0 0
    obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := hvals a b 0 1
    obtain ⟨h1b, h2b, h3b, h4b, h5b, h6b⟩ := hvals a b 0 0
    simp only [evalTotalDerivHamFirstOrderJet_def, totalDerivHamFirstOrderJet_def, q₀, deriv_const,
      zero_add, zero_sub, mul_zero, add_zero] at h0 h1
    rw [h1a, h2a, h3a, h4a, h5a, h6a] at h0
    rw [h1b, h2b, h3b, h4b, h5b, h6b] at h1
    have hderiva : deriv (fun s ↦ Q τ 0 (-τ) 0 0 0 a s 0) b = a := by linarith
    rwa [hderiva] at hdb
  have hconst (b : ℝ) : F 1 b = F 0 b :=
    is_const_of_deriv_eq_zero (fun x ↦ (hPa x b).differentiableAt)
      (fun x ↦ (hPa x b).deriv) 1 0
  have hbd : HasDerivAt (fun y ↦ F 1 y - F 0 y) (1 - 0) 0 := (hPb 1 0).sub (hPb 0 0)
  have hz : (fun y ↦ F 1 y - F 0 y) = fun _ ↦ 0 := funext fun y ↦ sub_eq_zero.mpr (hconst y)
  have h10 := hbd.deriv; rw [hz, deriv_const] at h10; norm_num at h10

/-- Off-shell impossibility of converting $D(C_5 - V_5) = D(p p^+ + q q^-)$ identically into a
difference $(S_+ - 1) W$ for any ten-argument lag jet $W$. -/
theorem hamOsc_X5_deriv_C5_not_exact_shiftDiff {τ : ℝ} (hτ : 0 < τ) :
    ¬ ∃ W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      ∀ q p : ℝ → ℝ, ContDiff ℝ 1 q → ContDiff ℝ 1 p → ∀ t : ℝ,
        deriv (hamOscC5 τ q p) t = shiftDiffOp τ (evalHamLagJet τ q p W) t := by
  rintro ⟨W, hId⟩
  have hτ0 : τ ≠ 0 := hτ.ne'
  let ψp : ℝ → ℝ := fun s ↦ s ^ 2 * (s + τ) ^ 2 / (4 * τ ^ 4)
  let ψ0 : ℝ → ℝ := fun s ↦ (s - τ) ^ 2 * (s + τ) ^ 2 / τ ^ 4
  let ψm : ℝ → ℝ := fun s ↦ s ^ 2 * (s - τ) ^ 2 / (4 * τ ^ 4)
  let φ0 : ℝ → ℝ := fun s ↦ s * (s - τ) ^ 2 * (s + τ) ^ 2 / τ ^ 4
  let φm : ℝ → ℝ := fun s ↦ s ^ 2 * (s - τ) ^ 2 * (s + τ) / (4 * τ ^ 4)
  obtain ⟨dψp, dψ0, _, dφ0⟩ := hasDerivAt_poly_basis_m1 τ
  have dψm : ∀ s, HasDerivAt ψm ((2 * s * (s - τ) ^ 2 + s ^ 2 * (2 * (s - τ))) / (4 * τ ^ 4)) s :=
    fun s ↦ (((hasDerivAt_pow 2 s).mul (((hasDerivAt_id s).sub_const τ).pow 2)).div_const
      (4 * τ ^ 4)).congr_deriv (by simp)
  have dφm : ∀ s, HasDerivAt φm (((2 * s * (s - τ) ^ 2 + s ^ 2 * (2 * (s - τ))) * (s + τ) +
      s ^ 2 * (s - τ) ^ 2) / (4 * τ ^ 4)) s := fun s ↦
    ((((hasDerivAt_pow 2 s).mul (((hasDerivAt_id s).sub_const τ).pow 2)).mul
      ((hasDerivAt_id s).add_const τ)).div_const (4 * τ ^ 4)).congr_deriv (by simp)
  have hc1 : ∀ (f : ℝ → ℝ), ContDiff ℝ 1 f → ∀ c, ContDiff ℝ 1 fun s ↦ f (s - c) := fun f hf c ↦
    hf.comp (contDiff_id.sub contDiff_const)
  have hψp_cd : ContDiff ℝ 1 ψp :=
    ((contDiff_id.pow 2).mul ((contDiff_id.add contDiff_const).pow 2)).div_const _
  have hψ0_cd : ContDiff ℝ 1 ψ0 :=
    (((contDiff_id.sub contDiff_const).pow 2).mul
      ((contDiff_id.add contDiff_const).pow 2)).div_const _
  have hψm_cd : ContDiff ℝ 1 ψm :=
    ((contDiff_id.pow 2).mul ((contDiff_id.sub contDiff_const).pow 2)).div_const _
  have hφ0_cd : ContDiff ℝ 1 φ0 :=
    ((contDiff_id.mul ((contDiff_id.sub contDiff_const).pow 2)).mul
      ((contDiff_id.add contDiff_const).pow 2)).div_const _
  have hφm_cd : ContDiff ℝ 1 φm :=
    (((contDiff_id.pow 2).mul ((contDiff_id.sub contDiff_const).pow 2)).mul
      (contDiff_id.add contDiff_const)).div_const _
  let q₀ : ℝ → ℝ := fun _ ↦ 0
  have hDrop : ∀ t x y dx dy : ℝ,
      W (t + τ) t 0 0 0 x 0 0 0 dx = W t (t - τ) 0 0 x y 0 0 dx dy := by
    intro t x y dx dy
    let g : ℝ → ℝ := fun s ↦
      x * ψ0 (s - t) + y * ψm (s - t) + dx * φ0 (s - t) + (dy + 3 / τ * y) * φm (s - t)
    have hg : ContDiff ℝ 1 g := (((contDiff_const.mul (hc1 _ hψ0_cd t)).add
      (contDiff_const.mul (hc1 _ hψm_cd t))).add (contDiff_const.mul (hc1 _ hφ0_cd t))).add
      (contDiff_const.mul (hc1 _ hφm_cd t))
    have hdg (s) : HasDerivAt g (x * ((2 * (s - t - τ) * (s - t + τ) ^ 2 +
        (s - t - τ) ^ 2 * (2 * (s - t + τ))) / τ ^ 4) +
        y * ((2 * (s - t) * (s - t - τ) ^ 2 + (s - t) ^ 2 * (2 * (s - t - τ))) / (4 * τ ^ 4)) +
        dx * (((s - t - τ) ^ 2 * (s - t + τ) ^ 2 + (s - t) *
          (2 * (s - t - τ) * (s - t + τ) ^ 2 + (s - t - τ) ^ 2 * (2 * (s - t + τ)))) / τ ^ 4) +
        (dy + 3 / τ * y) *
          (((2 * (s - t) * (s - t - τ) ^ 2 + (s - t) ^ 2 * (2 * (s - t - τ))) * (s - t + τ) +
          (s - t) ^ 2 * (s - t - τ) ^ 2) / (4 * τ ^ 4))) s := by
      have hs : HasDerivAt (fun r ↦ r - t) 1 s := by simpa using (hasDerivAt_id s).sub_const t
      have h1 := ((dψ0 (s - t)).comp s hs).congr_deriv (mul_one _)
      have h2 := ((dψm (s - t)).comp s hs).congr_deriv (mul_one _)
      have h3 := ((dφ0 (s - t)).comp s hs).congr_deriv (mul_one _)
      have h4 := ((dφm (s - t)).comp s hs).congr_deriv (mul_one _)
      exact (((h1.const_mul x).add (h2.const_mul y)).add (h3.const_mul dx)).add
        (h4.const_mul (dy + 3 / τ * y))
    have hgp : g (t + τ) = 0 := by simp [g, ψ0, ψm, φ0, φm]
    have hg0 : g t = x := by simp only [g, ψ0, ψm, φ0, φm, sub_self]; field_simp; ring
    have hgm : g (t - τ) = y := by
      simp only [g, ψ0, ψm, φ0, φm, show t - τ - t = -τ by ring]; field_simp; ring
    have hdgp : deriv g (t + τ) = 0 := by rw [(hdg (t + τ)).deriv]; simp
    have hdg0 : deriv g t = dx := by rw [(hdg t).deriv]; field_simp; ring
    have hdgm : deriv g (t - τ) = dy := by
      rw [(hdg (t - τ)).deriv, show t - τ - t = -τ by ring]; field_simp; ring
    have hC0 : deriv (hamOscC5 τ q₀ g) t = 0 := by
      have hc : HasDerivAt (hamOscC5 τ q₀ g)
          (deriv g t * g (t + τ) + g t * deriv g (t + τ)) t := by
        rw [show hamOscC5 τ q₀ g = fun s ↦ g s * g (s + τ) from funext fun s ↦ by
          rw [hamOscC5_def]; simp [q₀]]
        exact (hdg t).differentiableAt.hasDerivAt.fun_mul
          (hasDerivAt_add_delay (hdg (t + τ)).differentiableAt.hasDerivAt)
      rw [hc.deriv, hgp, hdgp]; ring
    have hW0 := hId q₀ g contDiff_const hg t
    rw [hC0, shiftDiffOp_apply, evalHamLagJet_def, evalHamLagJet_def] at hW0
    simp only [q₀, deriv_const, add_sub_cancel_right, hgp, hg0, hgm, hdgp, hdg0, hdgm] at hW0
    linarith
  let φp : ℝ → ℝ := fun s ↦ s ^ 2 * (s + τ) ^ 2 * (s - τ) / (4 * τ ^ 4)
  have dφp : ∀ s, HasDerivAt φp (((2 * s * (s + τ) ^ 2 + s ^ 2 * (2 * (s + τ))) * (s - τ) +
      s ^ 2 * (s + τ) ^ 2) / (4 * τ ^ 4)) s := fun s ↦
    ((((hasDerivAt_pow 2 s).mul (((hasDerivAt_id s).add_const τ).pow 2)).mul
      ((hasDerivAt_id s).sub_const τ)).div_const (4 * τ ^ 4)).congr_deriv (by simp)
  have hφp_cd : ContDiff ℝ 1 φp :=
    (((contDiff_id.pow 2).mul ((contDiff_id.add contDiff_const).pow 2)).mul
      (contDiff_id.sub contDiff_const)).div_const _
  let p3 : ℝ → ℝ → ℝ → ℝ := fun a d s ↦ a * ψp s - a * (3 / τ) * φp s + d * φ0 s
  have hp3 (a d) : ContDiff ℝ 1 (p3 a d) :=
    ((contDiff_const.mul hψp_cd).sub (contDiff_const.mul hφp_cd)).add (contDiff_const.mul hφ0_cd)
  have hprod : ∀ a d : ℝ, a * d = W τ 0 0 0 a 0 0 0 0 0 - W 0 (-τ) 0 0 0 0 0 0 d 0 := fun a d ↦ by
    have hdp3 (s) : HasDerivAt (p3 a d) (a * ((2 * s * (s + τ) ^ 2 + s ^ 2 * (2 * (s + τ))) /
        (4 * τ ^ 4)) - a * (3 / τ) * (((2 * s * (s + τ) ^ 2 + s ^ 2 * (2 * (s + τ))) * (s - τ) +
        s ^ 2 * (s + τ) ^ 2) / (4 * τ ^ 4)) + d * (((s - τ) ^ 2 * (s + τ) ^ 2 +
        s * (2 * (s - τ) * (s + τ) ^ 2 + (s - τ) ^ 2 * (2 * (s + τ)))) / τ ^ 4)) s :=
      (((dψp s).const_mul a).sub ((dφp s).const_mul (a * (3 / τ)))).add ((dφ0 s).const_mul d)
    have hpt : p3 a d τ = a := by simp only [p3, ψp, φp, φ0, sub_self]; field_simp; ring
    have hp0 : p3 a d 0 = 0 := by simp [p3, ψp, φp, φ0]
    have hpm : p3 a d (-τ) = 0 := by simp [p3, ψp, φp, φ0]
    have hdt : deriv (p3 a d) τ = 0 := by rw [(hdp3 τ).deriv]; field_simp; ring
    have hd0 : deriv (p3 a d) 0 = d := by rw [(hdp3 0).deriv]; field_simp; ring
    have hdm : deriv (p3 a d) (-τ) = 0 := by rw [(hdp3 (-τ)).deriv]; field_simp; ring
    have hC : deriv (hamOscC5 τ q₀ (p3 a d)) 0 = a * d := by
      have hp0_d : HasDerivAt (p3 a d) (deriv (p3 a d) 0) 0 :=
        (hdp3 0).differentiableAt.hasDerivAt
      have hpt_d : HasDerivAt (p3 a d) (deriv (p3 a d) (0 + τ)) (0 + τ) := by
        rw [zero_add]; exact (hdp3 τ).differentiableAt.hasDerivAt
      have hc : HasDerivAt (hamOscC5 τ q₀ (p3 a d))
          (deriv (p3 a d) 0 * p3 a d (0 + τ) + p3 a d 0 * deriv (p3 a d) (0 + τ)) 0 := by
        rw [show hamOscC5 τ q₀ (p3 a d) = fun s ↦ p3 a d s * p3 a d (s + τ) from funext fun s ↦ by
          rw [hamOscC5_def]; simp [q₀]]
        exact hp0_d.fun_mul (hasDerivAt_add_delay hpt_d)
      rw [hc.deriv, zero_add, hpt, hp0, hd0, hdt]; ring
    have hE := hId q₀ (p3 a d) contDiff_const (hp3 a d) 0
    rw [hC, shiftDiffOp_apply, evalHamLagJet_def, evalHamLagJet_def] at hE
    simp only [q₀, deriv_const, zero_add, zero_sub, sub_self, hpt, hp0, hpm,
      hdt, hd0, hdm] at hE
    have hd1 := hDrop τ a 0 0 d
    have hd2 := hDrop τ a 0 0 0
    simp only [sub_self] at hd1 hd2
    linarith
  have h11 := hprod 1 1; have h10 := hprod 1 0; have h01 := hprod 0 1; have h00 := hprod 0 0
  linarith

/-! ### Algebraic Elimination `(6.49)`–`(6.50)` and Recursive Cauchy Solution -/

/-- Algebraic elimination `(6.49a)`: $q^+ + q^- = -A\cos t + B\sin t$ from $I_1 = A$, $I_2 = B$. -/
theorem hamOsc_q_sum_eq_of_first_integrals (τ : ℝ) (q p : ℝ → ℝ) (A B t : ℝ)
    (h1 : hamOscI1 τ q p t = A) (h2 : hamOscI2 τ q p t = B) :
    q (t + τ) + q (t - τ) = -A * Real.cos t + B * Real.sin t := by
  rw [← one_mul (q (t + τ) + q (t - τ)), ← Real.sin_sq_add_cos_sq t, ← h1, ← h2,
    hamOscI1_def, hamOscI2_def]; ring

/-- Algebraic elimination `(6.49b)`: $p^+ + p^- = A\sin t + B\cos t$ from $I_1 = A$, $I_2 = B$. -/
theorem hamOsc_p_sum_eq_of_first_integrals (τ : ℝ) (q p : ℝ → ℝ) (A B t : ℝ)
    (h1 : hamOscI1 τ q p t = A) (h2 : hamOscI2 τ q p t = B) :
    p (t + τ) + p (t - τ) = A * Real.sin t + B * Real.cos t := by
  rw [← one_mul (p (t + τ) + p (t - τ)), ← Real.sin_sq_add_cos_sq t, ← h1, ← h2,
    hamOscI1_def, hamOscI2_def]; ring

/-- Shifted recursion relations `(6.50)` evaluated at $t - \tau$. -/
theorem hamOsc_shifted_recursion (τ : ℝ) (q p : ℝ → ℝ) (A B t : ℝ)
    (h1 : hamOscI1 τ q p (t - τ) = A) (h2 : hamOscI2 τ q p (t - τ) = B) :
    q t + q (t - 2 * τ) = -A * Real.cos (t - τ) + B * Real.sin (t - τ) ∧
      p t + p (t - 2 * τ) = A * Real.sin (t - τ) + B * Real.cos (t - τ) := by
  have hq := hamOsc_q_sum_eq_of_first_integrals τ q p A B (t - τ) h1 h2
  have hp := hamOsc_p_sum_eq_of_first_integrals τ q p A B (t - τ) h1 h2
  rw [sub_add_cancel, show t - τ - τ = t - 2 * τ by ring] at hq hp
  exact ⟨hq, hp⟩

/-- Exact rotated initial-data formulas for $(A, B) = (I_1(-\tau), I_2(-\tau))$ matching Subsection
6.7. -/
theorem hamOsc_constants_from_initial_data (τ : ℝ) (q p φ ψ : ℝ → ℝ)
    (hq0 : q 0 = φ 0) (hq2 : q (-2 * τ) = φ (-2 * τ))
    (hp0 : p 0 = ψ 0) (hp2 : p (-2 * τ) = ψ (-2 * τ)) :
    hamOscI1 τ q p (-τ) =
        -Real.cos τ * (φ 0 + φ (-2 * τ)) - Real.sin τ * (ψ 0 + ψ (-2 * τ)) ∧
      hamOscI2 τ q p (-τ) =
        -Real.sin τ * (φ 0 + φ (-2 * τ)) + Real.cos τ * (ψ 0 + ψ (-2 * τ)) := by
  rw [hamOscI1_def, hamOscI2_def, show -τ + τ = 0 by ring, show -τ - τ = -2 * τ by ring,
    hq0, hq2, hp0, hp2, Real.cos_neg, Real.sin_neg]; exact ⟨by ring, by ring⟩

/-- First-step Cauchy solution formulas on $[0, 2\tau]$ from initial data $(\varphi, \psi)$ on
$[-2\tau, 0]$. -/
theorem hamOsc_step_one_solution {τ : ℝ} (q p φ ψ : ℝ → ℝ) (A B t : ℝ)
    (hInit : ∀ s ∈ Set.Icc (-2 * τ) 0, q s = φ s ∧ p s = ψ s)
    (hRecQ : q t + q (t - 2 * τ) = -A * Real.cos (t - τ) + B * Real.sin (t - τ))
    (hRecP : p t + p (t - 2 * τ) = A * Real.sin (t - τ) + B * Real.cos (t - τ))
    (ht : t ∈ Set.Icc 0 (2 * τ)) :
    q t = -φ (t - 2 * τ) - A * Real.cos (t - τ) + B * Real.sin (t - τ) ∧
      p t = -ψ (t - 2 * τ) + A * Real.sin (t - τ) + B * Real.cos (t - τ) := by
  have hm := hInit (t - 2 * τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hm.1] at hRecQ; rw [hm.2] at hRecP
  exact ⟨by linarith, by linarith⟩

/-- Second-step Cauchy solution formulas on $[2\tau, 4\tau]$ from initial data $(\varphi, \psi)$ on
$[-2\tau, 0]$. -/
theorem hamOsc_step_two_solution {τ : ℝ} (q p φ ψ : ℝ → ℝ) (A B t : ℝ)
    (hInit : ∀ s ∈ Set.Icc (-2 * τ) 0, q s = φ s ∧ p s = ψ s)
    (hRecQ1 : q t + q (t - 2 * τ) = -A * Real.cos (t - τ) + B * Real.sin (t - τ))
    (hRecQ2 : q (t - 2 * τ) + q (t - 4 * τ) = -A * Real.cos (t - 3 * τ) + B * Real.sin (t - 3 * τ))
    (hRecP1 : p t + p (t - 2 * τ) = A * Real.sin (t - τ) + B * Real.cos (t - τ))
    (hRecP2 : p (t - 2 * τ) + p (t - 4 * τ) = A * Real.sin (t - 3 * τ) + B * Real.cos (t - 3 * τ))
    (ht : t ∈ Set.Icc (2 * τ) (4 * τ)) :
    q t = φ (t - 4 * τ) + A * Real.cos (t - 3 * τ) - B * Real.sin (t - 3 * τ) -
        A * Real.cos (t - τ) + B * Real.sin (t - τ) ∧
      p t = ψ (t - 4 * τ) - A * Real.sin (t - 3 * τ) - B * Real.cos (t - 3 * τ) +
        A * Real.sin (t - τ) + B * Real.cos (t - τ) := by
  have hm := hInit (t - 4 * τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hm.1] at hRecQ2; rw [hm.2] at hRecP2
  exact ⟨by linarith, by linarith⟩

private theorem alternating_telescoping_step (τ : ℝ) (f g : ℝ → ℝ)
    (hRec : ∀ s : ℝ, f s + f (s - 2 * τ) = g (s - τ)) :
    ∀ (m : ℕ) (t : ℝ), f t = (-1 : ℝ) ^ m * f (t - 2 * (m : ℝ) * τ) +
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * g (t - (2 * (k : ℝ) + 1) * τ)
  | 0, t => by simp
  | m + 1, t => by
    rw [alternating_telescoping_step τ f g hRec m t, Finset.sum_range_succ, pow_succ]
    have h0 := hRec (t - 2 * (m : ℝ) * τ)
    rw [show t - 2 * (m : ℝ) * τ - 2 * τ = t - 2 * ((m : ℝ) + 1) * τ by ring,
      show t - 2 * (m : ℝ) * τ - τ = t - (2 * (m : ℝ) + 1) * τ by ring] at h0
    push_cast; linear_combination (-1 : ℝ) ^ m * h0

/-- **General $n$-step closed-form algebraic recursion** on $[2n\tau, 2(n + 1)\tau]$ for the
Hamiltonian delay oscillator. -/
theorem hamOsc_n_step_solution {τ : ℝ} (q p φ ψ : ℝ → ℝ) (A B : ℝ)
    (hInit : ∀ s ∈ Set.Icc (-2 * τ) 0, q s = φ s ∧ p s = ψ s)
    (hRecQ : ∀ s : ℝ, q s + q (s - 2 * τ) = -A * Real.cos (s - τ) + B * Real.sin (s - τ))
    (hRecP : ∀ s : ℝ, p s + p (s - 2 * τ) = A * Real.sin (s - τ) + B * Real.cos (s - τ))
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (2 * (n : ℝ) * τ) (2 * ((n : ℝ) + 1) * τ)) :
    q t = (-1 : ℝ) ^ (n + 1) * φ (t - 2 * ((n : ℝ) + 1) * τ) + ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (-A * Real.cos (t - (2 * (k : ℝ) + 1) * τ) +
          B * Real.sin (t - (2 * (k : ℝ) + 1) * τ)) ∧
      p t = (-1 : ℝ) ^ (n + 1) * ψ (t - 2 * ((n : ℝ) + 1) * τ) + ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (A * Real.sin (t - (2 * (k : ℝ) + 1) * τ) +
          B * Real.cos (t - (2 * (k : ℝ) + 1) * τ)) := by
  have htelQ := alternating_telescoping_step τ q
    (fun r ↦ -A * Real.cos r + B * Real.sin r) hRecQ (n + 1) t
  have htelP := alternating_telescoping_step τ p
    (fun r ↦ A * Real.sin r + B * Real.cos r) hRecP (n + 1) t
  push_cast at htelQ htelP
  have hm := hInit (t - 2 * ((n : ℝ) + 1) * τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hm.1] at htelQ; rw [hm.2] at htelP
  exact ⟨htelQ, htelP⟩

/-- End-to-end Cauchy solution theorem for differentiable global solutions $(q, p)$ of the
delay canonical Hamiltonian system `(6.43)`. -/
theorem hamOsc_cauchy_n_step_of_canonical {τ : ℝ} (hτ : 0 ≤ τ) (q p φ ψ : ℝ → ℝ)
    (hq : Differentiable ℝ q) (hp : Differentiable ℝ p)
    (hSol : ∀ t : ℝ, IsHamOscCanonicalSolution τ q p t)
    (hInit : ∀ s ∈ Set.Icc (-2 * τ) 0, q s = φ s ∧ p s = ψ s) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (2 * (n : ℝ) * τ) (2 * ((n : ℝ) + 1) * τ)) :
    let A := -Real.cos τ * (φ 0 + φ (-2 * τ)) - Real.sin τ * (ψ 0 + ψ (-2 * τ))
    let B := -Real.sin τ * (φ 0 + φ (-2 * τ)) + Real.cos τ * (ψ 0 + ψ (-2 * τ))
    q t = (-1 : ℝ) ^ (n + 1) * φ (t - 2 * ((n : ℝ) + 1) * τ) + ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (-A * Real.cos (t - (2 * (k : ℝ) + 1) * τ) +
          B * Real.sin (t - (2 * (k : ℝ) + 1) * τ)) ∧
      p t = (-1 : ℝ) ^ (n + 1) * ψ (t - 2 * ((n : ℝ) + 1) * τ) + ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (A * Real.sin (t - (2 * (k : ℝ) + 1) * τ) +
          B * Real.cos (t - (2 * (k : ℝ) + 1) * τ)) := by
  intro A B
  have hCan := (isDelayCanonicalHamSolution_hamOscHamiltonian_iff τ q p).mpr hSol
  have hI1 := fun s ↦ evalHamFirstOrderJet_eq_const_of_isHamDifferentialFirstIntegral
    (isHamDifferentialFirstIntegral_hamOscI1Jet τ) hCan differentiable_uncurry9_hamOscI1Jet
    hq hp s (-τ)
  have hI2 := fun s ↦ evalHamFirstOrderJet_eq_const_of_isHamDifferentialFirstIntegral
    (isHamDifferentialFirstIntegral_hamOscI2Jet τ) hCan differentiable_uncurry9_hamOscI2Jet
    hq hp s (-τ)
  simp only [evalHamFirstOrderJet_hamOscI1Jet] at hI1
  simp only [evalHamFirstOrderJet_hamOscI2Jet] at hI2
  have hm0 := hInit 0 ⟨by linarith, le_rfl⟩
  have hm2 := hInit (-2 * τ) ⟨le_rfl, by linarith⟩
  obtain ⟨hA, hB⟩ := hamOsc_constants_from_initial_data τ q p φ ψ hm0.1 hm2.1 hm0.2 hm2.2
  have hRec : ∀ s : ℝ, q s + q (s - 2 * τ) = -A * Real.cos (s - τ) + B * Real.sin (s - τ) ∧
      p s + p (s - 2 * τ) = A * Real.sin (s - τ) + B * Real.cos (s - τ) := fun s ↦
    hamOsc_shifted_recursion τ q p A B s ((hI1 (s - τ)).trans hA) ((hI2 (s - τ)).trans hB)
  exact hamOsc_n_step_solution q p φ ψ A B hInit (fun s ↦ (hRec s).1) (fun s ↦ (hRec s).2) n ht

end Papers.arxiv_2510_25391
end

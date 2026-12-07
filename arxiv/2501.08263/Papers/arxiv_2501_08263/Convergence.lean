module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.RoundContraction

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Convergence Guarantees for Constant Step-Size PEARL-SGD

This module establishes the constant step-size convergence theorems of Yoon–Choudhury–Loizou
(`arXiv:2501.08263v2`):

- `Papers.arxiv_2501_08263.theorem_stochastic_local_GDA`: **Theorem 2**
  (`theorem:stochastic-local-GDA`, `1_arxiv.tex:452-461`), linear convergence to a neighborhood
  with the exact `+ q / (2τ)` local-drift term.
- `Papers.arxiv_2501_08263.theorem_stochastic_local_GDA_tau_one`: the `τ = 1` specialization
  recovering classical SGDA (`1_arxiv.tex:463-465`).
- `Papers.arxiv_2501_08263.theorem_deterministic_local_GDA`: **Theorem 1**
  (`theorem:deterministic-local-GDA`, `1_arxiv.tex:422-432`), linear convergence to `x⋆` obtained
  as the deterministic (`PUnit`, `σ ≡ 0`) specialization of Theorem 2.
- `Papers.arxiv_2501_08263.corollary_stochastic_plog_T_bound`: **Corollary 1**
  (`corollary:stochastic-plog-T-bound`, `1_arxiv.tex:484-494`), `Õ(1/T)` rate and
  `O(√T)` communication complexity with a `T`-dependent constant step-size.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2501_08263

section ConvergenceHelpers

/-- Identity `L_max * √κ = q * ℓ` relating `L_max`, `kappa`, and `qParam` when `0 < μ, ℓ`. -/
theorem lmax_mul_sqrt_kappa_eq {L_max μ ℓ : ℝ} (hμ : 0 < μ) (hℓ : 0 < ℓ) :
    L_max * Real.sqrt (kappa μ ℓ) = qParam L_max μ ℓ * ℓ := by
  rw [kappa_def, qParam_def, Real.sqrt_div hℓ.le, Real.sqrt_mul hℓ.le]
  have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsℓ : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ).ne'
  have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ.le
  calc
    L_max * (Real.sqrt ℓ / Real.sqrt μ)
        = (L_max / (Real.sqrt ℓ * Real.sqrt μ)) * (Real.sqrt ℓ * Real.sqrt ℓ) := by
          field_simp [hsμ, hsℓ]
    _ = (L_max / (Real.sqrt ℓ * Real.sqrt μ)) * ℓ := by rw [hsq]

private lemma exp_neg_mul_le_of_add_one {x : ℝ} : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

private lemma log_eta_le_max_one_log_T {q η T : ℝ} (hq : 0 ≤ q) (hη : 1 < η)
    (hT : T = 2 * (1 + 2 * q) * η * Real.log η) :
    Real.log η ≤ max 1 (Real.log T) := by
  rcases le_or_gt (Real.log η) 1 with hle | hgt
  · exact hle.trans (le_max_left 1 _)
  · have hq1 : 1 ≤ 1 + 2 * q := by linarith
    have hfac : 1 < 2 * (1 + 2 * q) * Real.log η := by nlinarith
    have hη_lt_T : η < T := by
      rw [hT]
      have hid : 2 * (1 + 2 * q) * η * Real.log η = (2 * (1 + 2 * q) * Real.log η) * η := by
        ring
      rw [hid]
      nlinarith
    have hη0 : 0 < η := zero_lt_one.trans hη
    exact (Real.log_le_log hη0 hη_lt_T.le).trans (le_max_right 1 _)

end ConvergenceHelpers

section ConstantStepsizeTheorems

variable {ι Ω : Type*} {E : ι → Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [IsProbabilityMeasure P]

/-- **Theorem 2** (`theorem:stochastic-local-GDA`, `1_arxiv.tex:452-461`):
under `(CVX)`, `(SM)`, `(BV)`, `(QSM)`, and `(SCO)`, for constant step-size
`0 < γ₀ ≤ 1 / (ℓ τ + 2(τ - 1) L_max √κ)` on rounds `0, ..., R - 1`, stochastic `PEARL-SGD`
satisfies
`𝔼[‖x_{τ R} - x⋆‖²] ≤ (1 - γ₀ τ μ ζ)^R ‖x₀ - x⋆‖²`
`+ (1 + (τ - 1)((4 + √3 q) γ₀ τ L_max + q / (2τ))) * (γ₀ σ² / (μ ζ))`. -/
theorem theorem_stochastic_local_GDA {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ} {xStar : PiLp 2 E} {μ ℓ : ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (R : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hstep : γ₀ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt (kappa μ ℓ)) ≤ 1)
    (hγ_const : ∀ k < τ * R, γ k = γ₀) :
    ∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * R) ω - xStar‖ ^ 2 ∂P ≤
      (1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ) ^ R *
          (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        (1 + ((τ : ℝ) - 1) *
            ((4 + Real.sqrt 3 * qParam (Lmax L) μ ℓ) * γ₀ * (τ : ℝ) * Lmax L +
              qParam (Lmax L) μ ℓ / (2 * (τ : ℝ)))) *
          (γ₀ * totalVariance σ / (μ * zeta τ γ₀ (Lmax L) μ ℓ)) := by
  have hμℓ : μ ≤ ℓ := mu_le_ell_of_hasQSM_hasSCO hqsm hsco
  have hζ_pos : 0 < zeta τ γ₀ (Lmax L) μ ℓ :=
    zeta_pos hτ hγ₀ (lmax_nonneg L) hqsm.pos hsco.pos hstep
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by positivity
  let C : ℝ := 1 + ((τ : ℝ) - 1) *
    ((4 + Real.sqrt 3 * qParam (Lmax L) μ ℓ) * γ₀ * (τ : ℝ) * Lmax L +
      qParam (Lmax L) μ ℓ / (2 * (τ : ℝ)))
  have hC_nn : 0 ≤ C := by
    have hτ1 : 0 ≤ (τ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      linarith
    have hLnn : 0 ≤ Lmax L := lmax_nonneg L
    have hqnn : 0 ≤ qParam (Lmax L) μ ℓ := qParam_nonneg hLnn
    have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    dsimp [C]
    positivity
  let A : ℝ := (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ
  let B : ℝ := (τ : ℝ) * C * totalVariance σ
  have hA_pos : 0 < A := by
    dsimp [A]
    exact mul_pos (mul_pos hτ_pos hqsm.pos) hζ_pos
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hτ_pos.le hC_nn) (totalVariance_nonneg σ)
  have hγA : γ₀ * A ≤ 1 := by
    have heq : γ₀ * A = γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ := by dsimp [A]; ring
    rw [heq]
    exact mul_zeta_le_one hτ hγ₀ (lmax_nonneg L) hqsm.pos hμℓ hstep
  let a : ℕ → ℝ := fun p ↦ ∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 ∂P
  have hrec : ∀ p < R, a (p + 1) ≤ (1 - γ₀ * A) * a p + γ₀ ^ 2 * B := by
    intro p hp
    have hγp : ∀ s < τ, γ (τ * p + s) = γ₀ := by
      intro s hs
      refine hγ_const (τ * p + s) ?_
      calc
        τ * p + s < τ * p + τ := Nat.add_lt_add_left hs (τ * p)
        _ = τ * (p + 1) := by ring
        _ ≤ τ * R := Nat.mul_le_mul_left τ hp
    have hci := pearlStoch_round_contraction_integral hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp
      p hγ₀ hstep hγp
    have hA_eq : 1 - γ₀ * A = 1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ := by
      dsimp [A]; ring
    have hB_eq : γ₀ ^ 2 * B = γ₀ ^ 2 * (τ : ℝ) * C * totalVariance σ := by
      dsimp [B]; ring
    rw [hA_eq, hB_eq]
    exact hci
  have hunroll := recursion_unrolling hγ₀ hA_pos hB_nn hγA a R hrec
  have ha0 : a 0 = ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P := by
    simp [a]
  have hA_eq : 1 - γ₀ * A = 1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ := by
    dsimp [A]; ring
  have hBA_eq : γ₀ * B / A = C * (γ₀ * totalVariance σ / (μ * zeta τ γ₀ (Lmax L) μ ℓ)) := by
    dsimp [A, B]
    field_simp [hτ_pos.ne', hqsm.pos.ne', hζ_pos.ne']
  rw [ha0, hA_eq, hBA_eq] at hunroll
  exact hunroll

/-- Specialization of Theorem 2 to `τ = 1` (`1_arxiv.tex:463-465`), recovering classical SGDA:
for `0 < γ₀ ≤ 1 / ℓ`, `𝔼[‖x_R - x⋆‖²] ≤ (1 - γ₀ μ)^R ‖x₀ - x⋆‖² + γ₀ σ² / μ`. -/
theorem theorem_stochastic_local_GDA_tau_one {ℱ : MeasureTheory.Filtration ℕ m₀}
    {G : MpFLGame ι E} {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    {xStar : PiLp 2 E} {μ ℓ : ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {x₀ : Ω → PiLp 2 E} (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (R : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hγℓ : γ₀ * ℓ ≤ 1) (hγ_const : ∀ k < R, γ k = γ₀) :
    ∫ ω, ‖pearlStoch gStoch γ 1 x₀ R ω - xStar‖ ^ 2 ∂P ≤
      (1 - γ₀ * μ) ^ R * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        γ₀ * totalVariance σ / μ := by
  have hstep : γ₀ * (ℓ * ((1 : ℕ) : ℝ) +
      2 * (((1 : ℕ) : ℝ) - 1) * Lmax L * Real.sqrt (kappa μ ℓ)) ≤ 1 := by
    simpa using hγℓ
  have hγ' : ∀ k < 1 * R, γ k = γ₀ := fun k hk ↦ hγ_const k (by simpa using hk)
  have hthm := theorem_stochastic_local_GDA hcvx hsm hbv hqsm hsco γ (τ := 1) le_rfl hx₀m hx₀lp
    R hγ₀ hstep hγ'
  have hζ1 : 1 ≤ zeta 1 γ₀ (Lmax L) μ ℓ :=
    one_le_zeta (τ := 1) le_rfl hγ₀ (lmax_nonneg L) hqsm.pos hsco.pos hstep
  have hζ_pos : 0 < zeta 1 γ₀ (Lmax L) μ ℓ := lt_of_lt_of_le zero_lt_one hζ1
  have hμℓ : μ ≤ ℓ := mu_le_ell_of_hasQSM_hasSCO hqsm hsco
  have hnn_zeta : 0 ≤ 1 - γ₀ * ((1 : ℕ) : ℝ) * μ * zeta 1 γ₀ (Lmax L) μ ℓ := by
    have := mul_zeta_le_one (τ := 1) le_rfl hγ₀ (lmax_nonneg L) hqsm.pos hμℓ hstep
    linarith
  have hbase_le : 1 - γ₀ * ((1 : ℕ) : ℝ) * μ * zeta 1 γ₀ (Lmax L) μ ℓ ≤ 1 - γ₀ * μ := by
    have hmul : γ₀ * μ ≤ γ₀ * μ * zeta 1 γ₀ (Lmax L) μ ℓ :=
      le_mul_of_one_le_right (mul_nonneg hγ₀.le hqsm.pos.le) hζ1
    simp only [Nat.cast_one, mul_one]
    linarith
  have hpow : (1 - γ₀ * ((1 : ℕ) : ℝ) * μ * zeta 1 γ₀ (Lmax L) μ ℓ) ^ R ≤ (1 - γ₀ * μ) ^ R :=
    pow_le_pow_left₀ hnn_zeta hbase_le R
  have hint_nn : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hterm1 : (1 - γ₀ * ((1 : ℕ) : ℝ) * μ * zeta 1 γ₀ (Lmax L) μ ℓ) ^ R *
      (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) ≤
      (1 - γ₀ * μ) ^ R * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) :=
    mul_le_mul_of_nonneg_right hpow hint_nn
  have hterm2 : (1 + (((1 : ℕ) : ℝ) - 1) *
        ((4 + Real.sqrt 3 * qParam (Lmax L) μ ℓ) * γ₀ * ((1 : ℕ) : ℝ) * Lmax L +
          qParam (Lmax L) μ ℓ / (2 * ((1 : ℕ) : ℝ)))) *
      (γ₀ * totalVariance σ / (μ * zeta 1 γ₀ (Lmax L) μ ℓ)) ≤
      γ₀ * totalVariance σ / μ := by
    simp only [Nat.cast_one, sub_self, zero_mul, add_zero, one_mul]
    rw [div_le_div_iff₀ (mul_pos hqsm.pos hζ_pos) hqsm.pos]
    have hle : (γ₀ * totalVariance σ) * μ ≤ (γ₀ * totalVariance σ) * (μ * zeta 1 γ₀ (Lmax L) μ ℓ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hqsm.pos.le hζ1)
        (mul_nonneg hγ₀.le (totalVariance_nonneg σ))
    linarith
  simp only [one_mul] at hthm
  exact hthm.trans (add_le_add hterm1 hterm2)

/-- **Theorem 1** (`theorem:deterministic-local-GDA`, `1_arxiv.tex:422-432`):
under `(CVX)`, `(SM)`, `(QSM)`, and `(SCO)`, for constant step-size
`0 < γ₀ ≤ 1 / (ℓ τ + 2(τ - 1) L_max √κ)` on rounds `0, ..., R - 1`, deterministic `PEARL-SGD`
converges linearly to `x⋆`:
`‖pearlDet G γ τ x₀ (τ * R) - x⋆‖² ≤ (1 - γ₀ τ μ ζ)^R ‖x₀ - x⋆‖²`
with `0 < ζ` (`zeta_pos`). -/
theorem theorem_deterministic_local_GDA {G : MpFLGame ι E} {L : ι → ℝ} {xStar : PiLp 2 E}
    {μ ℓ : ℝ} (hcvx : HasCVX G) (hsm : HasSM G L) (hqsm : HasQSM G xStar μ)
    (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) (x₀ : PiLp 2 E) (R : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hstep : γ₀ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt (kappa μ ℓ)) ≤ 1)
    (hγ_const : ∀ k < τ * R, γ k = γ₀) :
    ‖pearlDet G γ τ x₀ (τ * R) - xStar‖ ^ 2 ≤
      (1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ) ^ R * ‖x₀ - xStar‖ ^ 2 := by
  let P0 : Measure PUnit := Measure.dirac ()
  let ℱ0 : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace PUnit) :=
    MeasureTheory.Filtration.const ℕ inferInstance le_rfl
  let g0 : ∀ i : ι, ℕ → PUnit → PiLp 2 E → E i := fun i _ _ y ↦ G.grad i y
  have hbv0 : HasStochBV P0 ℱ0 G g0 (fun _ ↦ 0) := hasStochBV_punit_det G
  have hthm := theorem_stochastic_local_GDA hcvx hsm hbv0 hqsm hsco γ hτ
    (x₀ := fun _ : PUnit ↦ x₀) stronglyMeasurable_const (memLp_const x₀) R hγ₀ hstep hγ_const
  have htv0 : totalVariance (fun _ : ι ↦ (0 : ℝ)) = 0 := by
    simp [totalVariance_def]
  have hidR : ∫ ω : PUnit, ‖pearlStoch g0 γ τ (fun _ ↦ x₀) (τ * R) ω - xStar‖ ^ 2 ∂P0 =
      ‖pearlDet G γ τ x₀ (τ * R) - xStar‖ ^ 2 := by
    rw [integral_dirac _ (), ← pearlDet_eq_pearlStoch_punit]
  have hid0 : ∫ ω : PUnit, ‖(fun _ : PUnit ↦ x₀) ω - xStar‖ ^ 2 ∂P0 = ‖x₀ - xStar‖ ^ 2 := by
    rw [integral_dirac _ ()]
  rw [hidR, hid0, htv0] at hthm
  simpa using hthm

/-- **Corollary 1** (`corollary:stochastic-plog-T-bound`, `1_arxiv.tex:484-494`):
under `(CVX)`, `(SM)`, `(BV)`, `(QSM)`, and `(SCO)`, with `τ ≥ 1`, `η > κ τ`, total iterations
`T = τ * R = 2(1 + 2q) η log η`, and constant step-size `γ₀ = 1 / (μ η (1 + 2q))`,
`PEARL-SGD` achieves the `Õ(1/T)` rate (stated with explicit constants and `max 1 (log T)`
polylogarithmic factors):
`𝔼[‖x_T - x⋆‖²] ≤ 16(1+q)² (max 1 (log T))² 𝔼[‖x₀ - x⋆‖²] / T²`
`+ 2(1+q) (max 1 (log T)) σ² / (μ² T) + 16(1+q) (max 1 (log T))² τ² L_max σ² / (μ³ T²)`. -/
theorem corollary_stochastic_plog_T_bound {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ} {xStar : PiLp 2 E} {μ ℓ : ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (R : ℕ) {η : ℝ} (hη : kappa μ ℓ * (τ : ℝ) < η)
    (hT : ((τ * R : ℕ) : ℝ) =
      2 * (1 + 2 * qParam (Lmax L) μ ℓ) * η * Real.log η)
    (hγ_const : ∀ k < τ * R,
      γ k = 1 / (μ * η * (1 + 2 * qParam (Lmax L) μ ℓ))) :
    ∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * R) ω - xStar‖ ^ 2 ∂P ≤
      16 * (1 + qParam (Lmax L) μ ℓ) ^ 2 * (max 1 (Real.log ((τ * R : ℕ) : ℝ))) ^ 2 *
          (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / ((τ * R : ℕ) : ℝ) ^ 2 +
        2 * (1 + qParam (Lmax L) μ ℓ) * max 1 (Real.log ((τ * R : ℕ) : ℝ)) *
          totalVariance σ / (μ ^ 2 * ((τ * R : ℕ) : ℝ)) +
        16 * (1 + qParam (Lmax L) μ ℓ) * (max 1 (Real.log ((τ * R : ℕ) : ℝ))) ^ 2 *
          (τ : ℝ) ^ 2 * Lmax L * totalVariance σ / (μ ^ 3 * ((τ * R : ℕ) : ℝ) ^ 2) := by
  let q : ℝ := qParam (Lmax L) μ ℓ
  let γ₀ : ℝ := 1 / (μ * η * (1 + 2 * q))
  let T : ℝ := ((τ * R : ℕ) : ℝ)
  have hμ_pos : 0 < μ := hqsm.pos
  have hℓ_pos : 0 < ℓ := hsco.pos
  have hLnn : 0 ≤ Lmax L := lmax_nonneg L
  have htv_nn : 0 ≤ totalVariance σ := totalVariance_nonneg σ
  have hμℓ : μ ≤ ℓ := mu_le_ell_of_hasQSM_hasSCO hqsm hsco
  have hqnn : 0 ≤ q := qParam_nonneg hLnn
  have hκ1 : 1 ≤ kappa μ ℓ := one_le_kappa hμ_pos hμℓ
  have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hη1 : 1 < η := lt_of_le_of_lt (one_le_mul_of_one_le_of_one_le hκ1 hτ_ge1) hη
  have hη_pos : 0 < η := zero_lt_one.trans hη1
  have hlogη_pos : 0 < Real.log η := Real.log_pos hη1
  have h12q_pos : 0 < 1 + 2 * q := by linarith
  have hγ₀_pos : 0 < γ₀ := by dsimp [γ₀]; positivity
  have hT_pos : 0 < T := by
    dsimp [T]
    rw [hT]
    positivity
  have hτ1_nn : 0 ≤ (τ : ℝ) - 1 := by linarith
  have hstep_denom : ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt (kappa μ ℓ) ≤
      μ * η * (1 + 2 * q) := by
    have hLmul : Lmax L * Real.sqrt (kappa μ ℓ) = q * ℓ :=
      lmax_mul_sqrt_kappa_eq hμ_pos hℓ_pos
    have h1 : ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt (kappa μ ℓ) =
        ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * (q * ℓ) := by
      rw [mul_assoc (2 * ((τ : ℝ) - 1)) (Lmax L), hLmul]
    have h2 : ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * (q * ℓ) ≤ ℓ * (τ : ℝ) * (1 + 2 * q) := by
      have hnn : 0 ≤ q * ℓ := mul_nonneg hqnn hℓ_pos.le
      nlinarith
    have h3 : ℓ * (τ : ℝ) = μ * (kappa μ ℓ * (τ : ℝ)) := by
      rw [kappa_def]
      field_simp [hμ_pos.ne']
    have h4 : ℓ * (τ : ℝ) * (1 + 2 * q) ≤ μ * η * (1 + 2 * q) := by
      rw [h3]
      gcongr
    linarith [h1, h2, h4]
  have hstep : γ₀ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt (kappa μ ℓ)) ≤ 1 := by
    dsimp [γ₀]
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hstep_denom
  have hthm := theorem_stochastic_local_GDA hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp
    R hγ₀_pos hstep hγ_const
  have hζ1 : 1 ≤ zeta τ γ₀ (Lmax L) μ ℓ :=
    one_le_zeta hτ hγ₀_pos hLnn hμ_pos hℓ_pos hstep
  have hζ_pos : 0 < zeta τ γ₀ (Lmax L) μ ℓ := lt_of_lt_of_le zero_lt_one hζ1
  have hlogη_le : Real.log η ≤ max 1 (Real.log T) :=
    log_eta_le_max_one_log_T hqnn hη1 hT
  have hT' : T = 2 * (1 + 2 * q) * η * Real.log η := hT
  have hη_inv : η⁻¹ = 2 * (1 + 2 * q) * Real.log η / T := by
    field_simp [hη_pos.ne', hT_pos.ne', h12q_pos.ne', hlogη_pos.ne']
    linarith [hT']
  have hcontr_le : (1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ) ^ R ≤
      16 * (1 + q) ^ 2 * (max 1 (Real.log T)) ^ 2 / T ^ 2 := by
    have hnn : 0 ≤ 1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ := by
      have := mul_zeta_le_one hτ hγ₀_pos hLnn hμ_pos hμℓ hstep
      linarith
    have h1 : (1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ) ^ R ≤
        (Real.exp (-(γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ))) ^ R :=
      pow_le_pow_left₀ hnn exp_neg_mul_le_of_add_one R
    have h2 : (Real.exp (-(γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ))) ^ R =
        Real.exp (-((R : ℝ) * (γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 : -((R : ℝ) * (γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ)) ≤ -(γ₀ * μ * T) := by
      have hmul : γ₀ * (τ : ℝ) * μ ≤ γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ :=
        le_mul_of_one_le_right (by positivity) hζ1
      have hR : (R : ℝ) * (γ₀ * (τ : ℝ) * μ) ≤
          (R : ℝ) * (γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ) :=
        mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg R)
      have hT_eq : T = (τ : ℝ) * (R : ℝ) := by dsimp [T]; push_cast; ring
      nlinarith [hT_eq]
    have h4 : γ₀ * μ * T = 2 * Real.log η := by
      dsimp [γ₀]
      rw [hT']
      field_simp [hμ_pos.ne', hη_pos.ne', h12q_pos.ne']
    have h5 : Real.exp (-(2 * Real.log η)) = η⁻¹ ^ 2 := by
      rw [show -(2 * Real.log η) = -((2 : ℕ) * Real.log η) by norm_num, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log hη_pos, inv_pow]
    have h6 : η⁻¹ ^ 2 ≤ 16 * (1 + q) ^ 2 * (max 1 (Real.log T)) ^ 2 / T ^ 2 := by
      rw [hη_inv, div_pow]
      have hq2 : 1 + 2 * q ≤ 2 * (1 + q) := by linarith
      have hle_num : (2 * (1 + 2 * q) * Real.log η) ^ 2 ≤
          16 * (1 + q) ^ 2 * (max 1 (Real.log T)) ^ 2 := by
        have hmul : 2 * (1 + 2 * q) * Real.log η ≤ 4 * (1 + q) * max 1 (Real.log T) := by
          have := mul_le_mul hq2 hlogη_le hlogη_pos.le (by linarith)
          linarith
        have hsq := pow_le_pow_left₀ (by positivity) hmul 2
        linarith
      exact div_le_div_of_nonneg_right hle_num (sq_nonneg T)
    exact h1.trans (h2.trans_le ((Real.exp_le_exp.mpr h3).trans_eq (by rw [h4, h5]))) |>.trans h6
  have hint_nn : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hterm1 : (1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ) ^ R *
      (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) ≤
      16 * (1 + q) ^ 2 * (max 1 (Real.log T)) ^ 2 *
        (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / T ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcontr_le hint_nn
    simpa [div_mul_eq_mul_div] using hmul
  have hterm2 : (1 + ((τ : ℝ) - 1) *
        ((4 + Real.sqrt 3 * q) * γ₀ * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ)))) *
      (γ₀ * totalVariance σ / (μ * zeta τ γ₀ (Lmax L) μ ℓ)) ≤
      2 * (1 + q) * max 1 (Real.log T) * totalVariance σ / (μ ^ 2 * T) +
        16 * (1 + q) * (max 1 (Real.log T)) ^ 2 * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ /
          (μ ^ 3 * T ^ 2) := by
    have hq_piece : 1 + ((τ : ℝ) - 1) * (q / (2 * (τ : ℝ))) ≤ 1 + q := by
      have h1 : ((τ : ℝ) - 1) * (q / (2 * (τ : ℝ))) ≤ (τ : ℝ) * (q / (2 * (τ : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hqnn (by positivity))
      have h2 : (τ : ℝ) * (q / (2 * (τ : ℝ))) = q / 2 := by
        field_simp [hτ_ge1]
      linarith [h1, h2]
    have hL_piece : ((τ : ℝ) - 1) * ((4 + Real.sqrt 3 * q) * γ₀ * (τ : ℝ) * Lmax L) ≤
        4 * (1 + q) * γ₀ * (τ : ℝ) ^ 2 * Lmax L := by
      have hsqrt3 : Real.sqrt 3 ≤ 4 := by
        have : (3 : ℝ) ≤ 4 ^ 2 := by norm_num
        exact (Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩)
      have h4q : 4 + Real.sqrt 3 * q ≤ 4 * (1 + q) := by nlinarith
      have hτ_le : (τ : ℝ) - 1 ≤ (τ : ℝ) := by linarith
      have hmul1 : ((τ : ℝ) - 1) * ((4 + Real.sqrt 3 * q) * γ₀ * (τ : ℝ) * Lmax L) ≤
          (τ : ℝ) * (4 * (1 + q) * γ₀ * (τ : ℝ) * Lmax L) := by
        have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
        gcongr
      linarith [hmul1]
    have hbrack : 1 + ((τ : ℝ) - 1) *
        ((4 + Real.sqrt 3 * q) * γ₀ * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ))) ≤
        (1 + q) + 4 * (1 + q) * γ₀ * (τ : ℝ) ^ 2 * Lmax L := by
      linarith [hq_piece, hL_piece]
    have hdiv_zeta : γ₀ * totalVariance σ / (μ * zeta τ γ₀ (Lmax L) μ ℓ) ≤
        γ₀ * totalVariance σ / μ := by
      rw [div_le_div_iff₀ (mul_pos hμ_pos hζ_pos) hμ_pos]
      have hmul := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hμ_pos.le hζ1)
        (mul_nonneg hγ₀_pos.le htv_nn)
      linarith
    have hcomb1 : (1 + ((τ : ℝ) - 1) *
          ((4 + Real.sqrt 3 * q) * γ₀ * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ)))) *
        (γ₀ * totalVariance σ / (μ * zeta τ γ₀ (Lmax L) μ ℓ)) ≤
        ((1 + q) + 4 * (1 + q) * γ₀ * (τ : ℝ) ^ 2 * Lmax L) * (γ₀ * totalVariance σ / μ) := by
      refine mul_le_mul hbrack hdiv_zeta (by positivity) ?_
      positivity
    have hγ_T : γ₀ = 2 * Real.log η / (μ * T) := by
      dsimp [γ₀]
      rw [hT']
      field_simp [hμ_pos.ne', hη_pos.ne', h12q_pos.ne', hlogη_pos.ne']
    have hp1 : (1 + q) * (γ₀ * totalVariance σ / μ) ≤
        2 * (1 + q) * max 1 (Real.log T) * totalVariance σ / (μ ^ 2 * T) := by
      rw [hγ_T]
      have heq : (1 + q) * (2 * Real.log η / (μ * T) * totalVariance σ / μ) =
          2 * (1 + q) * Real.log η * totalVariance σ / (μ ^ 2 * T) := by
        field_simp [hμ_pos.ne', hT_pos.ne']
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      gcongr
    have hp2 : (4 * (1 + q) * γ₀ * (τ : ℝ) ^ 2 * Lmax L) * (γ₀ * totalVariance σ / μ) ≤
        16 * (1 + q) * (max 1 (Real.log T)) ^ 2 * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ /
          (μ ^ 3 * T ^ 2) := by
      rw [hγ_T]
      have heq : (4 * (1 + q) * (2 * Real.log η / (μ * T)) * (τ : ℝ) ^ 2 * Lmax L) *
          (2 * Real.log η / (μ * T) * totalVariance σ / μ) =
          16 * (1 + q) * (Real.log η) ^ 2 * (τ : ℝ) ^ 2 * Lmax L * totalVariance σ /
            (μ ^ 3 * T ^ 2) := by
        field_simp [hμ_pos.ne', hT_pos.ne']
        ring
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsq_log : (Real.log η) ^ 2 ≤ (max 1 (Real.log T)) ^ 2 :=
        pow_le_pow_left₀ hlogη_pos.le hlogη_le 2
      gcongr
    calc
      (1 + ((τ : ℝ) - 1) *
          ((4 + Real.sqrt 3 * q) * γ₀ * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ)))) *
        (γ₀ * totalVariance σ / (μ * zeta τ γ₀ (Lmax L) μ ℓ))
          ≤ ((1 + q) + 4 * (1 + q) * γ₀ * (τ : ℝ) ^ 2 * Lmax L) *
              (γ₀ * totalVariance σ / μ) := hcomb1
      _ = (1 + q) * (γ₀ * totalVariance σ / μ) +
            (4 * (1 + q) * γ₀ * (τ : ℝ) ^ 2 * Lmax L) * (γ₀ * totalVariance σ / μ) := by ring
      _ ≤ 2 * (1 + q) * max 1 (Real.log T) * totalVariance σ / (μ ^ 2 * T) +
            16 * (1 + q) * (max 1 (Real.log T)) ^ 2 * (τ : ℝ) ^ 2 * Lmax L *
              totalVariance σ / (μ ^ 3 * T ^ 2) := add_le_add hp1 hp2
  dsimp [q, γ₀, T] at hterm1 hterm2
  linarith [hthm, hterm1, hterm2]

end ConstantStepsizeTheorems

end Papers.arxiv_2501_08263

end

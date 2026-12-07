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

public import Papers.arxiv_2510_25391.HamiltonianFirstIntegrals
public import Papers.arxiv_2510_25391.HamiltonianSymmetries
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Operator Identity and Noether-Type Theorems for Delay Functionals

Formalizes Subsection 6.6 of Dorodnitsyn, Kozlov, and Meleshko (`arXiv:2510.25391v3`), under
standard Lean axioms.

## Main declarations

* Hamiltonian Noether currents: `hamNoetherCurrent`,
  `hamNoetherCurrent_zero_xi`, `hamNoetherCurrentZeroXiJet`,
  `evalHamFirstOrderJet_hamNoetherCurrentZeroXiJet`, `hamNoetherDiffTerm`,
  `hamNoetherDiffTerm_add_delay`, `hamNoetherDiffTermJet`, `evalHamLagJet_hamNoetherDiffTermJet`.
* Hamiltonian operator identity (`Lemma 6.5`): `hasDerivAt_evalHam`,
  `differentiableAt_hamNoetherCurrent`, `hamiltonian_noether_identity`,
  `hamiltonian_noether_identity_shiftDiffOp`, `hamiltonian_noether_identity_of_contDiff`.
* Hamiltonian Noether theorem and Bessel–Hagen / first-integral corollaries (`Theorem 6.6`,
  `Definition & Corollaries 6.7–6.9`, `Proposition 6.10`): `hamiltonian_noether_theorem`,
  `IsDivergenceInvariantDelayHamiltonian`, `hamiltonian_noether_divergence`,
  `hamiltonian_noether_divergence_jet`, `hamiltonian_differential_first_integral_of_noether`,
  `deriv_evalHamFirstOrderJet_sub_eq_zero`, `evalTotalDerivHamFirstOrderJet_sub_eq_zero`,
  `evalTotalDerivHamFirstOrderJet_zero_xi_sub_eq_zero`,
  `hamiltonian_difference_first_integral_of_noether`, `periodic_hamNoetherDiffTerm_sub_of_noether`,
  `shiftDiffOp_evalHamLagJet_sub_eq_zero`, `hamiltonian_noether_theorem_canonical_zero_xi`,
  `hamiltonian_noether_divergence_canonical_zero_xi`,
  `hamiltonian_noether_divergence_jet_canonical_zero_xi`.

## Source correspondence

* Subsection 6.6 (`\label{section_Noether_H}`, Proposition 6.10):
  `hamNoetherCurrent` through `hamiltonian_noether_divergence_jet_canonical_zero_xi`.

## Formalization Notes

None in Subsection 6.6.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2510_25391

/-! ### Subsection 6.6: Hamiltonian Identity, Noether's Theorem, and Specializations -/

section HamNoether
variable (τ α₁ α₂ α₃ α₄ : ℝ) (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)

/-- Hamiltonian Noether continuous current
$C = \eta(\alpha_4 p^+ + (\alpha_2 + \alpha_3) p + \alpha_1 p^-) -
\xi(\alpha_2(p\dot{q} - p^-\dot{q}^-) + \alpha_4(p^+\dot{q} - p\dot{q}^-) + H)$ along $(q, p)$. -/
noncomputable def hamNoetherCurrent (ξ η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  hamEta η q p t * (α₄ * p (t + τ) + (α₂ + α₃) * p t + α₁ * p (t - τ)) -
    hamXi ξ q p t * (α₂ * (p t * deriv q t - p (t - τ) * deriv q (t - τ)) +
      α₄ * (p (t + τ) * deriv q t - p t * deriv q (t - τ)) + evalHam τ H q p t)
theorem hamNoetherCurrent_def (ξ η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p t =
      hamEta η q p t * (α₄ * p (t + τ) + (α₂ + α₃) * p t + α₁ * p (t - τ)) -
        hamXi ξ q p t * (α₂ * (p t * deriv q t - p (t - τ) * deriv q (t - τ)) +
          α₄ * (p (t + τ) * deriv q t - p t * deriv q (t - τ)) + evalHam τ H q p t) := by rfl

/-- Simplification of `hamNoetherCurrent` when $\xi \equiv 0$. -/
@[simp, grind =] theorem hamNoetherCurrent_zero_xi (η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p t =
      hamEta η q p t * (α₄ * p (t + τ) + (α₂ + α₃) * p t + α₁ * p (t - τ)) := by
  rw [hamNoetherCurrent_def, hamXi_apply]; ring

/-- Nine-argument three-point phase-space jet lift of `hamNoetherCurrent` when $\xi \equiv 0$. -/
def hamNoetherCurrentZeroXiJet (η : ℝ → ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ t _ _ q _ pp p pm ↦ η t q p * (α₄ * pp + (α₂ + α₃) * p + α₁ * pm)
theorem hamNoetherCurrentZeroXiJet_def (η : ℝ → ℝ → ℝ → ℝ) :
    hamNoetherCurrentZeroXiJet α₁ α₂ α₃ α₄ η =
      fun _ t _ _ q _ pp p pm ↦ η t q p * (α₄ * pp + (α₂ + α₃) * p + α₁ * pm) := by rfl
@[simp, grind =] theorem hamNoetherCurrentZeroXiJet_apply (η : ℝ → ℝ → ℝ → ℝ)
    (tp t tm qp q qm pp p pm : ℝ) :
    hamNoetherCurrentZeroXiJet α₁ α₂ α₃ α₄ η tp t tm qp q qm pp p pm =
      η t q p * (α₄ * pp + (α₂ + α₃) * p + α₁ * pm) := by rfl

/-- Evaluating `hamNoetherCurrentZeroXiJet` along $(q, p)$ gives `hamNoetherCurrent` for
$\xi \equiv 0$. -/
theorem evalHamFirstOrderJet_hamNoetherCurrentZeroXiJet (η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    evalHamFirstOrderJet τ q p (hamNoetherCurrentZeroXiJet α₁ α₂ α₃ α₄ η) t =
      hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p t := by
  rw [evalHamFirstOrderJet_apply, hamNoetherCurrentZeroXiJet_apply, hamNoetherCurrent_zero_xi,
    hamEta_apply]

/-- Hamiltonian Noether difference term
$P = (\alpha_2 p^- + \alpha_4 p)\,D(\eta^-) + \nu^-(\alpha_1 \dot{q} + \alpha_2 \dot{q}^-) -
(\alpha_2 p^- + \alpha_4 p)\dot{q}^-\,D(\xi^-) - \xi^- \partial_{t^-} H - \eta^- \partial_{q^-} H -
\nu^- \partial_{p^-} H$ along $(q, p)$. -/
noncomputable def hamNoetherDiffTerm (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  (α₂ * p (t - τ) + α₄ * p t) * deriv (hamEta η q p) (t - τ) +
    hamNu ν q p (t - τ) * (α₁ * deriv q t + α₂ * deriv q (t - τ)) -
    (α₂ * p (t - τ) + α₄ * p t) * deriv q (t - τ) * deriv (hamXi ξ q p) (t - τ) -
    hamXi ξ q p (t - τ) * evalHam τ (hamPartialTMinus H) q p t -
    hamEta η q p (t - τ) * evalHam τ (hamPartialQMinus H) q p t -
    hamNu ν q p (t - τ) * evalHam τ (hamPartialPMinus H) q p t
theorem hamNoetherDiffTerm_def (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p t =
      (α₂ * p (t - τ) + α₄ * p t) * deriv (hamEta η q p) (t - τ) +
        hamNu ν q p (t - τ) * (α₁ * deriv q t + α₂ * deriv q (t - τ)) -
        (α₂ * p (t - τ) + α₄ * p t) * deriv q (t - τ) * deriv (hamXi ξ q p) (t - τ) -
        hamXi ξ q p (t - τ) * evalHam τ (hamPartialTMinus H) q p t -
        hamEta η q p (t - τ) * evalHam τ (hamPartialQMinus H) q p t -
        hamNu ν q p (t - τ) * evalHam τ (hamPartialPMinus H) q p t := by rfl

/-- Forward-shifted evaluation $(S_+ P)(t) = P(t + \tau)$ of `hamNoetherDiffTerm`. -/
@[simp, grind =] theorem hamNoetherDiffTerm_add_delay (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (q p : ℝ → ℝ) (t : ℝ) :
    hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p (t + τ) =
      (α₂ * p t + α₄ * p (t + τ)) * deriv (hamEta η q p) t +
        hamNu ν q p t * (α₁ * deriv q (t + τ) + α₂ * deriv q t) -
        (α₂ * p t + α₄ * p (t + τ)) * deriv q t * deriv (hamXi ξ q p) t -
        hamXi ξ q p t * evalHam τ (hamPartialTMinus H) q p (t + τ) -
        hamEta η q p t * evalHam τ (hamPartialQMinus H) q p (t + τ) -
        hamNu ν q p t * evalHam τ (hamPartialPMinus H) q p (t + τ) := by
  rw [hamNoetherDiffTerm_def]; simp only [add_sub_cancel_right]

/-- Ten-argument first-order lag phase-space jet lift of `hamNoetherDiffTerm`. -/
noncomputable def hamNoetherDiffTermJet (ξ η ν : ℝ → ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun t tm q qm p pm dq dqm _ dpm ↦
    (α₂ * pm + α₄ * p) * totalDerivPhaseSpace η tm qm pm dqm dpm +
      ν tm qm pm * (α₁ * dq + α₂ * dqm) -
      (α₂ * pm + α₄ * p) * dqm * totalDerivPhaseSpace ξ tm qm pm dqm dpm -
      ξ tm qm pm * hamPartialTMinus H t tm q qm p pm -
      η tm qm pm * hamPartialQMinus H t tm q qm p pm -
      ν tm qm pm * hamPartialPMinus H t tm q qm p pm
theorem hamNoetherDiffTermJet_def (ξ η ν : ℝ → ℝ → ℝ → ℝ) :
    hamNoetherDiffTermJet α₁ α₂ α₄ H ξ η ν =
      fun t tm q qm p pm dq dqm _ dpm ↦
        (α₂ * pm + α₄ * p) * totalDerivPhaseSpace η tm qm pm dqm dpm +
          ν tm qm pm * (α₁ * dq + α₂ * dqm) -
          (α₂ * pm + α₄ * p) * dqm * totalDerivPhaseSpace ξ tm qm pm dqm dpm -
          ξ tm qm pm * hamPartialTMinus H t tm q qm p pm -
          η tm qm pm * hamPartialQMinus H t tm q qm p pm -
          ν tm qm pm * hamPartialPMinus H t tm q qm p pm := by rfl
@[simp, grind =] theorem hamNoetherDiffTermJet_apply (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (t tm q qm p pm dq dqm dp dpm : ℝ) :
    hamNoetherDiffTermJet α₁ α₂ α₄ H ξ η ν t tm q qm p pm dq dqm dp dpm =
      (α₂ * pm + α₄ * p) * totalDerivPhaseSpace η tm qm pm dqm dpm +
        ν tm qm pm * (α₁ * dq + α₂ * dqm) -
        (α₂ * pm + α₄ * p) * dqm * totalDerivPhaseSpace ξ tm qm pm dqm dpm -
        ξ tm qm pm * hamPartialTMinus H t tm q qm p pm -
        η tm qm pm * hamPartialQMinus H t tm q qm p pm -
        ν tm qm pm * hamPartialPMinus H t tm q qm p pm := by rfl

/-- Evaluating `hamNoetherDiffTermJet` along $(q, p)$ agrees with `hamNoetherDiffTerm` when
$\xi, \eta, q, p$ are differentiable at $t - \tau$. -/
theorem evalHamLagJet_hamNoetherDiffTermJet (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hξ : DifferentiableAt ℝ (uncurry3 ξ) ![t - τ, q (t - τ), p (t - τ)])
    (hη : DifferentiableAt ℝ (uncurry3 η) ![t - τ, q (t - τ), p (t - τ)])
    (hqm : DifferentiableAt ℝ q (t - τ)) (hpm : DifferentiableAt ℝ p (t - τ)) :
    evalHamLagJet τ q p (hamNoetherDiffTermJet α₁ α₂ α₄ H ξ η ν) t =
      hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p t := by
  rw [evalHamLagJet_def, hamNoetherDiffTermJet_apply, hamNoetherDiffTerm_def,
    hamXi_apply, hamEta_apply, hamNu_apply, hamEta_def, hamXi_def,
    ← totalDerivPhaseSpace_eq_deriv η q p (t - τ) hη hqm hpm,
    ← totalDerivPhaseSpace_eq_deriv ξ q p (t - τ) hξ hqm hpm,
    evalHam_def, evalHam_def, evalHam_def]

/-- Multivariable chain rule for the trajectory-evaluated delay Hamiltonian `evalHam τ H q p`. -/
theorem hasDerivAt_evalHam (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hp : DifferentiableAt ℝ p t) (hpm : DifferentiableAt ℝ p (t - τ))
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)]) :
    HasDerivAt (evalHam τ H q p) (evalHam τ (hamPartialT H) q p t +
      evalHam τ (hamPartialTMinus H) q p t +
      deriv q t * evalHam τ (hamPartialQ H) q p t +
      deriv q (t - τ) * evalHam τ (hamPartialQMinus H) q p t +
      deriv p t * evalHam τ (hamPartialP H) q p t +
      deriv p (t - τ) * evalHam τ (hamPartialPMinus H) q p t) t := by
  let γ : Fin 6 → ℝ → ℝ := fun i s ↦ ![s, s - τ, q s, q (s - τ), p s, p (s - τ)] i
  let γ' : Fin 6 → ℝ := ![1, 1, deriv q t, deriv q (t - τ), deriv p t, deriv p (t - τ)]
  have hx0 : (fun i ↦ γ i t) = ![t, t - τ, q t, q (t - τ), p t, p (t - τ)] := by
    ext i; fin_cases i <;> rfl
  have hsub : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' (t - τ) →
      HasDerivAt (fun s ↦ g (s - τ)) g' t := fun hg ↦
    (HasDerivAt.comp t hg ((hasDerivAt_id t).sub_const τ)).congr_deriv (mul_one _)
  have hγ : ∀ i : Fin 6, HasDerivAt (γ i) (γ' i) t := fun i ↦ by
    fin_cases i <;> dsimp only [γ, γ']
    exacts [hasDerivAt_id t, (hasDerivAt_id t).sub_const τ, hq.hasDerivAt, hsub hqm.hasDerivAt,
      hp.hasDerivAt, hsub hpm.hasDerivAt]
  have hchain := hasDerivAt_comp_fin (hx0.symm ▸ hH) hγ
  rw [show (fun s ↦ uncurry6 H (fun i ↦ γ i s)) = evalHam τ H q p from
    funext fun s ↦ (evalHam_def τ H q p s).symm] at hchain
  refine hchain.congr_deriv ?_
  simp_rw [hx0, congr_fun hx0]
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ :=
    uncurry6_hamPartial_vec H t (t - τ) (q t) (q (t - τ)) (p t) (p (t - τ))
  rw [Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4, hp5]
  simp only [γ', evalHam_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private theorem hasDerivAt_hamNoetherCurrent (ξ η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hdq : DifferentiableAt ℝ (deriv q) t) (hdqm : DifferentiableAt ℝ (deriv q) (t - τ))
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)])
    (hXi : DifferentiableAt ℝ (hamXi ξ q p) t)
    (hEta : DifferentiableAt ℝ (hamEta η q p) t) :
    HasDerivAt (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p)
      (deriv (hamEta η q p) t * (α₄ * p (t + τ) + (α₂ + α₃) * p t + α₁ * p (t - τ)) +
        hamEta η q p t * (α₄ * deriv p (t + τ) + (α₂ + α₃) * deriv p t + α₁ * deriv p (t - τ)) -
        (deriv (hamXi ξ q p) t * (α₂ * (p t * deriv q t - p (t - τ) * deriv q (t - τ)) +
          α₄ * (p (t + τ) * deriv q t - p t * deriv q (t - τ)) + evalHam τ H q p t) +
        hamXi ξ q p t * (deriv (fun s ↦ α₂ * (p s * deriv q s - p (s - τ) * deriv q (s - τ)) +
          α₄ * (p (s + τ) * deriv q s - p s * deriv q (s - τ))) t +
          deriv (evalHam τ H q p) t))) t := by
  have hadd : ∀ {g : ℝ → ℝ}, DifferentiableAt ℝ g (t + τ) →
      DifferentiableAt ℝ (fun s ↦ g (s + τ)) t := fun hg ↦
    hg.comp t ((differentiableAt_id).add_const τ)
  have hsub : ∀ {g : ℝ → ℝ}, DifferentiableAt ℝ g (t - τ) →
      DifferentiableAt ℝ (fun s ↦ g (s - τ)) t := fun hg ↦
    hg.comp t ((differentiableAt_id).sub_const τ)
  have hpp' : HasDerivAt (fun s ↦ p (s + τ)) (deriv p (t + τ)) t :=
    (HasDerivAt.comp t hp_plus.hasDerivAt ((hasDerivAt_id t).add_const τ)).congr_deriv (mul_one _)
  have hpm' : HasDerivAt (fun s ↦ p (s - τ)) (deriv p (t - τ)) t :=
    (HasDerivAt.comp t hpm.hasDerivAt ((hasDerivAt_id t).sub_const τ)).congr_deriv (mul_one _)
  have hM : HasDerivAt (fun s ↦ α₄ * p (s + τ) + (α₂ + α₃) * p s + α₁ * p (s - τ))
      (α₄ * deriv p (t + τ) + (α₂ + α₃) * deriv p t + α₁ * deriv p (t - τ)) t :=
    ((hpp'.const_mul α₄).fun_add (hp.hasDerivAt.const_mul (α₂ + α₃))).fun_add (hpm'.const_mul α₁)
  have hBr_diff : DifferentiableAt ℝ (fun s ↦
      α₂ * (p s * deriv q s - p (s - τ) * deriv q (s - τ)) +
      α₄ * (p (s + τ) * deriv q s - p s * deriv q (s - τ))) t :=
    (((hp.mul hdq).sub ((hsub hpm).mul (hsub hdqm))).const_mul α₂).add
      ((((hadd hp_plus).mul hdq).sub (hp.mul (hsub hdqm))).const_mul α₄)
  have hEv_diff : DifferentiableAt ℝ (evalHam τ H q p) t :=
    (hasDerivAt_evalHam τ H q p t hq hqm hp hpm hH).differentiableAt
  have hB : HasDerivAt (fun s ↦
      α₂ * (p s * deriv q s - p (s - τ) * deriv q (s - τ)) +
      α₄ * (p (s + τ) * deriv q s - p s * deriv q (s - τ)) + evalHam τ H q p s)
      (deriv (fun s ↦ α₂ * (p s * deriv q s - p (s - τ) * deriv q (s - τ)) +
        α₄ * (p (s + τ) * deriv q s - p s * deriv q (s - τ))) t +
        deriv (evalHam τ H q p) t) t :=
    hBr_diff.hasDerivAt.fun_add hEv_diff.hasDerivAt
  rw [funext fun s ↦ hamNoetherCurrent_def τ α₁ α₂ α₃ α₄ H ξ η q p s]
  exact (hEta.hasDerivAt.fun_mul hM).fun_sub (hXi.hasDerivAt.fun_mul hB)

/-- Differentiability of `hamNoetherCurrent` at $t$ under pointwise differentiability of the
trajectories, Hamiltonian, and generator coefficients. -/
theorem differentiableAt_hamNoetherCurrent (ξ η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hdq : DifferentiableAt ℝ (deriv q) t) (hdqm : DifferentiableAt ℝ (deriv q) (t - τ))
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)])
    (hXi : DifferentiableAt ℝ (hamXi ξ q p) t)
    (hEta : DifferentiableAt ℝ (hamEta η q p) t) :
    DifferentiableAt ℝ (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t :=
  (hasDerivAt_hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p t
    hq hqm hdq hdqm hp_plus hp hpm hH hXi hEta).differentiableAt

/-- **Hamiltonian operator identity**:
$X(\tilde{H}) + \tilde{H}\,D(\xi) = \xi\,\frac{\delta \tilde{H}}{\delta t} +
\eta\,\frac{\delta \tilde{H}}{\delta q} + \nu\,\frac{\delta \tilde{H}}{\delta p} + D(C) +
(1 - S_+) P$. -/
theorem hamiltonian_noether_identity (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hdq : DifferentiableAt ℝ (deriv q) t) (hdqm : DifferentiableAt ℝ (deriv q) (t - τ))
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)])
    (hXi : DifferentiableAt ℝ (hamXi ξ q p) t)
    (hEta : DifferentiableAt ℝ (hamEta η q p) t) :
    hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t =
      hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p t +
        deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t +
        (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p t -
          hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p (t + τ)) := by
  have hC := hasDerivAt_hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p t
    hq hqm hdq hdqm hp_plus hp hpm hH hXi hEta
  rw [hC.deriv, hamNoetherDiffTerm_add_delay, hamNoetherDiffTerm_def,
    hamInvarianceLHS_eq_expanded, hamLocalExtremal_def, hamVarT_def, hamVarQ_def, hamVarP_def]
  simp only [hamXi_apply, hamEta_apply, hamNu_apply]; ring

/-- Shift-difference operator form of the Hamiltonian identity using `- shiftDiffOp τ P t`. -/
theorem hamiltonian_noether_identity_shiftDiffOp (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hdq : DifferentiableAt ℝ (deriv q) t) (hdqm : DifferentiableAt ℝ (deriv q) (t - τ))
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)])
    (hXi : DifferentiableAt ℝ (hamXi ξ q p) t)
    (hEta : DifferentiableAt ℝ (hamEta η q p) t) :
    hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t =
      hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p t +
        deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t -
        shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t := by
  rw [hamiltonian_noether_identity τ α₁ α₂ α₃ α₄ H ξ η ν q p t
    hq hqm hdq hdqm hp_plus hp hpm hH hXi hEta, shiftDiffOp_apply]; ring

private theorem contDiff_one_deriv_of_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hu).2.2
private theorem contDiff_comp_phase_traj {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hf : ContDiff ℝ n (uncurry3 f)) (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (fun s ↦ f s (q s) (p s)) := by
  have hEq : (fun s ↦ f s (q s) (p s)) = uncurry3 f ∘ fun s ↦ ![s, q s, p s] := funext fun _ ↦ rfl
  rw [hEq]
  exact hf.comp (contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [contDiff_id, hq, hp])
private theorem contDiff_hamXi {n : WithTop ℕ∞} {ξ : ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hξ : ContDiff ℝ n (uncurry3 ξ)) (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (hamXi ξ q p) := by rw [hamXi_def]; exact contDiff_comp_phase_traj hξ hq hp
private theorem contDiff_hamEta {n : WithTop ℕ∞} {η : ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hη : ContDiff ℝ n (uncurry3 η)) (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (hamEta η q p) := by rw [hamEta_def]; exact contDiff_comp_phase_traj hη hq hp

/-- Automatic $C^2$/$C^1$ specialization of the Hamiltonian operator identity discharging all
pointwise differentiability hypotheses. -/
theorem hamiltonian_noether_identity_of_contDiff (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hξ : ContDiff ℝ 1 (uncurry3 ξ))
    (hη : ContDiff ℝ 1 (uncurry3 η)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 1 p) :
    hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t =
      hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p t +
        deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t +
        (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p t -
          hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p (t + τ)) := by
  have hdq := contDiff_one_deriv_of_two hq; have hq1 := hq.of_le one_le_two
  exact hamiltonian_noether_identity τ α₁ α₂ α₃ α₄ H ξ η ν q p t
    (hq1.differentiable one_ne_zero t) (hq1.differentiable one_ne_zero (t - τ))
    (hdq.differentiable one_ne_zero t) (hdq.differentiable one_ne_zero (t - τ))
    (hp.differentiable one_ne_zero (t + τ)) (hp.differentiable one_ne_zero t)
    (hp.differentiable one_ne_zero (t - τ)) (hH.differentiable one_ne_zero _)
    ((contDiff_hamXi hξ hq1 hp).differentiable one_ne_zero t)
    ((contDiff_hamEta hη hq1 hp).differentiable one_ne_zero t)

/-- **Hamiltonian Noether theorem for delay functionals**: if
$X(\tilde{H}) + \tilde{H}\,D(\xi) = 0$ at a solution point of the local extremal equation
$\xi\,\frac{\delta \tilde{H}}{\delta t} + \eta\,\frac{\delta \tilde{H}}{\delta q} +
\nu\,\frac{\delta \tilde{H}}{\delta p} = 0$, then $D(C) = (S_+ - 1) P$. -/
theorem hamiltonian_noether_theorem (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hdq : DifferentiableAt ℝ (deriv q) t) (hdqm : DifferentiableAt ℝ (deriv q) (t - τ))
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)])
    (hXi : DifferentiableAt ℝ (hamXi ξ q p) t)
    (hEta : DifferentiableAt ℝ (hamEta η q p) t)
    (hInv : hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t = 0)
    (hExt : hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p t = 0) :
    deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t := by
  have hId := hamiltonian_noether_identity_shiftDiffOp τ α₁ α₂ α₃ α₄ H ξ η ν q p t
    hq hqm hdq hdqm hp_plus hp hpm hH hXi hEta
  linarith

/-- Divergence invariance condition $X(\tilde{H}) + \tilde{H}\,D(\xi) = D(V) + (1 - S_+) W$ with
nine-argument phase-space jet $V$ and ten-argument lag jet $W$. -/
def IsDivergenceInvariantDelayHamiltonian (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : Prop :=
  hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t =
    deriv (evalHamFirstOrderJet τ q p V) t - shiftDiffOp τ (evalHamLagJet τ q p W) t
theorem isDivergenceInvariantDelayHamiltonian_def (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    IsDivergenceInvariantDelayHamiltonian τ α₁ α₂ α₃ α₄ H ξ η ν V W q p t =
      (hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t =
        deriv (evalHamFirstOrderJet τ q p V) t - shiftDiffOp τ (evalHamLagJet τ q p W) t) := by rfl
@[simp, grind =] theorem isDivergenceInvariantDelayHamiltonian_iff (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    IsDivergenceInvariantDelayHamiltonian τ α₁ α₂ α₃ α₄ H ξ η ν V W q p t ↔
      hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t =
        deriv (evalHamFirstOrderJet τ q p V) t - shiftDiffOp τ (evalHamLagJet τ q p W) t := by rfl

/-- **Bessel–Hagen divergence-invariance Hamiltonian Noether corollary**: if
$X(\tilde{H}) + \tilde{H}\,D(\xi) = D(V) + (1 - S_+) W$ along a local extremal solution, then
$D(C - V) = (S_+ - 1)(P - W)$. -/
theorem hamiltonian_noether_divergence (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p V W : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hdq : DifferentiableAt ℝ (deriv q) t) (hdqm : DifferentiableAt ℝ (deriv q) (t - τ))
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)])
    (hXi : DifferentiableAt ℝ (hamXi ξ q p) t)
    (hEta : DifferentiableAt ℝ (hamEta η q p) t)
    (hV : DifferentiableAt ℝ V t)
    (hDiv : hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t = deriv V t + (W t - W (t + τ)))
    (hExt : hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p t = 0) :
    deriv (fun s ↦ hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p s - V s) t =
      shiftDiffOp τ (fun s ↦ hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p s - W s) t := by
  have hC := differentiableAt_hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p t
    hq hqm hdq hdqm hp_plus hp hpm hH hXi hEta
  have hsub : HasDerivAt (fun s ↦ hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p s - V s)
      (deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t - deriv V t) t :=
    hC.hasDerivAt.sub hV.hasDerivAt
  have hId := hamiltonian_noether_identity τ α₁ α₂ α₃ α₄ H ξ η ν q p t
    hq hqm hdq hdqm hp_plus hp hpm hH hXi hEta
  rw [hsub.deriv, shiftDiffOp_apply]; linarith

/-- Jet-level Bessel–Hagen Hamiltonian Noether corollary stated via
`IsDivergenceInvariantDelayHamiltonian`, `evalHamFirstOrderJet`, and `evalHamLagJet`. -/
theorem hamiltonian_noether_divergence_jet (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hdq : DifferentiableAt ℝ (deriv q) t) (hdqm : DifferentiableAt ℝ (deriv q) (t - τ))
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)])
    (hXi : DifferentiableAt ℝ (hamXi ξ q p) t)
    (hEta : DifferentiableAt ℝ (hamEta η q p) t)
    (hV : DifferentiableAt ℝ (evalHamFirstOrderJet τ q p V) t)
    (hDiv : IsDivergenceInvariantDelayHamiltonian τ α₁ α₂ α₃ α₄ H ξ η ν V W q p t)
    (hExt : hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p t = 0) :
    deriv (fun s ↦ hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p s - evalHamFirstOrderJet τ q p V s)
        t =
      shiftDiffOp τ (fun s ↦ hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p s -
        evalHamLagJet τ q p W s) t := by
  refine hamiltonian_noether_divergence τ α₁ α₂ α₃ α₄ H ξ η ν q p (evalHamFirstOrderJet τ q p V)
    (evalHamLagJet τ q p W) t hq hqm hdq hdqm hp_plus hp hpm hH hXi hEta hV ?_ hExt
  rw [isDivergenceInvariantDelayHamiltonian_iff, shiftDiffOp_apply] at hDiv; linarith

/-- Differential first-integral specialization of Hamiltonian Noether's theorem: if
$D(C) = (S_+ - 1) P = D(V)$, then $D(C - V) = 0$. -/
theorem hamiltonian_differential_first_integral_of_noether (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (q p V : ℝ → ℝ) (t : ℝ)
    (hC : DifferentiableAt ℝ (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t)
    (hV : DifferentiableAt ℝ V t)
    (hDD : deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t)
    (hP : shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t = deriv V t) :
    deriv (fun s ↦ hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p s - V s) t = 0 := by
  have hsub : HasDerivAt (fun s ↦ hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p s - V s)
      (deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t - deriv V t) t :=
    hC.hasDerivAt.sub hV.hasDerivAt
  rw [hsub.deriv, hDD, hP, sub_self]

/-- Jet-level time-derivative vanishing of $I_C - V$ when a nine-argument phase-space jet $I_C$
represents `hamNoetherCurrent` along $(q, p)$. -/
theorem deriv_evalHamFirstOrderJet_sub_eq_zero (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (I_C V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hIC : ∀ s : ℝ, evalHamFirstOrderJet τ q p I_C s = hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p s)
    (hC : DifferentiableAt ℝ (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t)
    (hV : DifferentiableAt ℝ (evalHamFirstOrderJet τ q p V) t)
    (hDD : deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t)
    (hP : shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t =
      deriv (evalHamFirstOrderJet τ q p V) t) :
    deriv (evalHamFirstOrderJet τ q p
      (fun tp t' tm qp q' qm pp p' pm ↦ I_C tp t' tm qp q' qm pp p' pm -
        V tp t' tm qp q' qm pp p' pm)) t = 0 := by
  have heq : evalHamFirstOrderJet τ q p (fun tp t' tm qp q' qm pp p' pm ↦
      I_C tp t' tm qp q' qm pp p' pm - V tp t' tm qp q' qm pp p' pm) =
      fun s ↦ hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p s - evalHamFirstOrderJet τ q p V s := by
    ext s; simp only [evalHamFirstOrderJet_apply, ← hIC s]
  rw [heq]
  exact hamiltonian_differential_first_integral_of_noether
    τ α₁ α₂ α₃ α₄ H ξ η ν q p _ t hC hV hDD hP

/-- Formal total-derivative vanishing `evalTotalDerivHamFirstOrderJet τ q p (I_C - V) t = 0` when
$I_C$ represents `hamNoetherCurrent` along $(q, p)$. -/
theorem evalTotalDerivHamFirstOrderJet_sub_eq_zero (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (I_C V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hIC : ∀ s : ℝ, evalHamFirstOrderJet τ q p I_C s = hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p s)
    (hJet : DifferentiableAt ℝ (uncurry9 (fun tp t' tm qp q' qm pp p' pm ↦
        I_C tp t' tm qp q' qm pp p' pm - V tp t' tm qp q' qm pp p' pm))
      ![t + τ, t, t - τ, q (t + τ), q t, q (t - τ), p (t + τ), p t, p (t - τ)])
    (hqp : DifferentiableAt ℝ q (t + τ)) (hq : DifferentiableAt ℝ q t)
    (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hC : DifferentiableAt ℝ (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t)
    (hV : DifferentiableAt ℝ (evalHamFirstOrderJet τ q p V) t)
    (hDD : deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t)
    (hP : shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t =
      deriv (evalHamFirstOrderJet τ q p V) t) :
    evalTotalDerivHamFirstOrderJet τ q p (fun tp t' tm qp q' qm pp p' pm ↦
      I_C tp t' tm qp q' qm pp p' pm - V tp t' tm qp q' qm pp p' pm) t = 0 := by
  rw [← (hasDerivAt_evalHamFirstOrderJet τ q p _ t hJet hqp hq hqm hpp hp hpm).deriv]
  exact deriv_evalHamFirstOrderJet_sub_eq_zero τ α₁ α₂ α₃ α₄ H ξ η ν I_C V q p t
    hIC hC hV hDD hP

/-- Zero-$\xi$ differential first-integral specialization via `hamNoetherCurrentZeroXiJet`. -/
theorem evalTotalDerivHamFirstOrderJet_zero_xi_sub_eq_zero (η ν : ℝ → ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hJet : DifferentiableAt ℝ (uncurry9 (fun tp t' tm qp q' qm pp p' pm ↦
        hamNoetherCurrentZeroXiJet α₁ α₂ α₃ α₄ η tp t' tm qp q' qm pp p' pm -
          V tp t' tm qp q' qm pp p' pm))
      ![t + τ, t, t - τ, q (t + τ), q t, q (t - τ), p (t + τ), p t, p (t - τ)])
    (hqp : DifferentiableAt ℝ q (t + τ)) (hq : DifferentiableAt ℝ q t)
    (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hEta : DifferentiableAt ℝ (hamEta η q p) t)
    (hV : DifferentiableAt ℝ (evalHamFirstOrderJet τ q p V) t)
    (hDD : deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H (fun _ _ _ ↦ 0) η ν q p) t)
    (hP : shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H (fun _ _ _ ↦ 0) η ν q p) t =
      deriv (evalHamFirstOrderJet τ q p V) t) :
    evalTotalDerivHamFirstOrderJet τ q p (fun tp t' tm qp q' qm pp p' pm ↦
      hamNoetherCurrentZeroXiJet α₁ α₂ α₃ α₄ η tp t' tm qp q' qm pp p' pm -
        V tp t' tm qp q' qm pp p' pm) t = 0 := by
  have hC : DifferentiableAt ℝ (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p) t := by
    rw [funext fun s ↦ hamNoetherCurrent_zero_xi τ α₁ α₂ α₃ α₄ H η q p s]
    exact hEta.mul (((hpp.comp t ((differentiableAt_id).add_const τ)).const_mul α₄).add
      (hp.const_mul (α₂ + α₃)) |>.add
      ((hpm.comp t ((differentiableAt_id).sub_const τ)).const_mul α₁))
  exact evalTotalDerivHamFirstOrderJet_sub_eq_zero τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η ν
    (hamNoetherCurrentZeroXiJet α₁ α₂ α₃ α₄ η) V q p t
    (evalHamFirstOrderJet_hamNoetherCurrentZeroXiJet τ α₁ α₂ α₃ α₄ H η q p)
    hJet hqp hq hqm hpp hp hpm hC hV hDD hP

/-- Difference first-integral specialization of Hamiltonian Noether's theorem: if
$D(C) = (S_+ - 1) P = (S_+ - 1) W$, then $(S_+ - 1)(P - W) = 0$. -/
theorem hamiltonian_difference_first_integral_of_noether (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (q p W : ℝ → ℝ) (t : ℝ)
    (hDD : deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t)
    (hW : deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t = shiftDiffOp τ W t) :
    shiftDiffOp τ (fun s ↦ hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p s - W s) t = 0 := by
  simp only [shiftDiffOp_apply] at hDD hW ⊢; linarith

/-- Global $\tau$-periodicity of $P - W$ when $D(C) = (S_+ - 1) P = (S_+ - 1) W$ holds on
$\mathbb{R}$. -/
theorem periodic_hamNoetherDiffTerm_sub_of_noether (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p W : ℝ → ℝ)
    (hDD : ∀ t : ℝ, deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t)
    (hW : ∀ t : ℝ, deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t = shiftDiffOp τ W t) :
    Function.Periodic (fun s ↦ hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p s - W s) τ :=
  (shiftDiffOp_eq_zero_iff_periodic _ _).mp fun t ↦
    hamiltonian_difference_first_integral_of_noether τ α₁ α₂ α₃ α₄ H ξ η ν q p W t (hDD t) (hW t)

/-- Jet-level difference first-integral specialization for a ten-argument lag phase-space jet $W$.
-/
theorem shiftDiffOp_evalHamLagJet_sub_eq_zero (ξ η ν : ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hξ_m : DifferentiableAt ℝ (uncurry3 ξ) ![t - τ, q (t - τ), p (t - τ)])
    (hη_m : DifferentiableAt ℝ (uncurry3 η) ![t - τ, q (t - τ), p (t - τ)])
    (hξ : DifferentiableAt ℝ (uncurry3 ξ) ![t, q t, p t])
    (hη : DifferentiableAt ℝ (uncurry3 η) ![t, q t, p t])
    (hqm : DifferentiableAt ℝ q (t - τ)) (hq : DifferentiableAt ℝ q t)
    (hpm : DifferentiableAt ℝ p (t - τ)) (hp : DifferentiableAt ℝ p t)
    (hDD : deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p) t)
    (hW : deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H ξ η q p) t =
      shiftDiffOp τ (evalHamLagJet τ q p W) t) :
    shiftDiffOp τ (evalHamLagJet τ q p (fun t' tm q' qm p' pm dq dqm dp dpm ↦
      hamNoetherDiffTermJet α₁ α₂ α₄ H ξ η ν t' tm q' qm p' pm dq dqm dp dpm -
        W t' tm q' qm p' pm dq dqm dp dpm)) t = 0 := by
  have hJ : ∀ s : ℝ, DifferentiableAt ℝ (uncurry3 ξ) ![s - τ, q (s - τ), p (s - τ)] →
      DifferentiableAt ℝ (uncurry3 η) ![s - τ, q (s - τ), p (s - τ)] →
      DifferentiableAt ℝ q (s - τ) → DifferentiableAt ℝ p (s - τ) →
      evalHamLagJet τ q p (fun t' tm q' qm p' pm dq dqm dp dpm ↦
        hamNoetherDiffTermJet α₁ α₂ α₄ H ξ η ν t' tm q' qm p' pm dq dqm dp dpm -
          W t' tm q' qm p' pm dq dqm dp dpm) s =
        hamNoetherDiffTerm τ α₁ α₂ α₄ H ξ η ν q p s - evalHamLagJet τ q p W s :=
    fun s h1 h2 h3 h4 ↦ by
      rw [evalHamLagJet_def,
        ← evalHamLagJet_hamNoetherDiffTermJet τ α₁ α₂ α₄ H ξ η ν q p s h1 h2 h3 h4,
        evalHamLagJet_def, evalHamLagJet_def]
  have hpt : t + τ - τ = t := add_sub_cancel_right t τ
  have h0 := hamiltonian_difference_first_integral_of_noether τ α₁ α₂ α₃ α₄ H ξ η ν q p
    (evalHamLagJet τ q p W) t hDD hW
  rw [shiftDiffOp_apply] at h0 ⊢
  rw [hJ t hξ_m hη_m hqm hpm,
    hJ (t + τ) (by rwa [hpt]) (by rwa [hpt]) (by rwa [hpt]) (by rwa [hpt])]
  exact h0

private theorem hamiltonian_noether_identity_zero_xi (η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hEta : DifferentiableAt ℝ (hamEta η q p) t) :
    hamInvarianceLHS τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η ν q p t =
      hamLocalExtremal τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η ν q p t +
        deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p) t +
        (hamNoetherDiffTerm τ α₁ α₂ α₄ H (fun _ _ _ ↦ 0) η ν q p t -
          hamNoetherDiffTerm τ α₁ α₂ α₄ H (fun _ _ _ ↦ 0) η ν q p (t + τ)) := by
  have hpp' : HasDerivAt (fun s ↦ p (s + τ)) (deriv p (t + τ)) t :=
    (HasDerivAt.comp t hp_plus.hasDerivAt ((hasDerivAt_id t).add_const τ)).congr_deriv (mul_one _)
  have hpm' : HasDerivAt (fun s ↦ p (s - τ)) (deriv p (t - τ)) t :=
    (HasDerivAt.comp t hpm.hasDerivAt ((hasDerivAt_id t).sub_const τ)).congr_deriv (mul_one _)
  have hM : HasDerivAt (fun s ↦ α₄ * p (s + τ) + (α₂ + α₃) * p s + α₁ * p (s - τ))
      (α₄ * deriv p (t + τ) + (α₂ + α₃) * deriv p t + α₁ * deriv p (t - τ)) t :=
    ((hpp'.const_mul α₄).fun_add (hp.hasDerivAt.const_mul (α₂ + α₃))).fun_add (hpm'.const_mul α₁)
  have hC : HasDerivAt (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p)
      (deriv (hamEta η q p) t * (α₄ * p (t + τ) + (α₂ + α₃) * p t + α₁ * p (t - τ)) +
        hamEta η q p t * (α₄ * deriv p (t + τ) + (α₂ + α₃) * deriv p t + α₁ * deriv p (t - τ)))
      t := by
    rw [funext fun s ↦ hamNoetherCurrent_zero_xi τ α₁ α₂ α₃ α₄ H η q p s]
    exact hEta.hasDerivAt.fun_mul hM
  have hxi0 : hamXi (fun _ _ _ ↦ (0 : ℝ)) q p = fun _ ↦ 0 := funext fun _ ↦ by simp
  rw [hC.deriv, hamNoetherDiffTerm_add_delay, hamNoetherDiffTerm_def,
    hamInvarianceLHS_eq_expanded, hamLocalExtremal_zero_xi, hamVarQ_def, hamVarP_def, hxi0]
  simp only [deriv_const', hamEta_apply, hamNu_apply]; ring

/-- **Canonical zero-time Noether theorem**: for symmetries with $\xi \equiv 0$, Noether's
conservation law $D(C) = (S_+ - 1) P$ holds along any solution $(q, p)$ of the delay canonical
Hamiltonian system. -/
theorem hamiltonian_noether_theorem_canonical_zero_xi (η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hEta : DifferentiableAt ℝ (hamEta η q p) t)
    (hInv : hamInvarianceLHS τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η ν q p t = 0)
    (hSol : IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p) :
    deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ α₁ α₂ α₄ H (fun _ _ _ ↦ 0) η ν q p) t := by
  have hId := hamiltonian_noether_identity_zero_xi τ α₁ α₂ α₃ α₄ H η ν q p t hp_plus hp hpm hEta
  rw [isDelayCanonicalHamSolution_iff] at hSol
  have hExt : hamLocalExtremal τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η ν q p t = 0 := by
    rw [hamLocalExtremal_zero_xi, (hSol t).1, (hSol t).2]; ring
  rw [shiftDiffOp_apply]; linarith

/-- **Canonical zero-time divergence Noether proposition**: for divergence-invariant symmetries
with $\xi \equiv 0$, $D(C - V) = (S_+ - 1)(P - W)$ holds along any solution $(q, p)$ of the delay
canonical Hamiltonian system. -/
theorem hamiltonian_noether_divergence_canonical_zero_xi (η ν : ℝ → ℝ → ℝ → ℝ)
    (q p V W : ℝ → ℝ) (t : ℝ)
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hEta : DifferentiableAt ℝ (hamEta η q p) t)
    (hV : DifferentiableAt ℝ V t)
    (hDiv : hamInvarianceLHS τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η ν q p t =
      deriv V t + (W t - W (t + τ)))
    (hSol : IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p) :
    deriv (fun s ↦ hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p s - V s) t =
      shiftDiffOp τ (fun s ↦ hamNoetherDiffTerm τ α₁ α₂ α₄ H (fun _ _ _ ↦ 0) η ν q p s - W s)
        t := by
  have hC : DifferentiableAt ℝ (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p) t := by
    rw [funext fun s ↦ hamNoetherCurrent_zero_xi τ α₁ α₂ α₃ α₄ H η q p s]
    exact hEta.mul (((hp_plus.comp t ((differentiableAt_id).add_const τ)).const_mul α₄).add
      (hp.const_mul (α₂ + α₃)) |>.add
      ((hpm.comp t ((differentiableAt_id).sub_const τ)).const_mul α₁))
  have hsub : HasDerivAt
      (fun s ↦ hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p s - V s)
      (deriv (hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p) t - deriv V t) t :=
    hC.hasDerivAt.sub hV.hasDerivAt
  have hId := hamiltonian_noether_identity_zero_xi τ α₁ α₂ α₃ α₄ H η ν q p t hp_plus hp hpm hEta
  rw [isDelayCanonicalHamSolution_iff] at hSol
  have hExt : hamLocalExtremal τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η ν q p t = 0 := by
    rw [hamLocalExtremal_zero_xi, (hSol t).1, (hSol t).2]; ring
  rw [hsub.deriv, shiftDiffOp_apply]; linarith

/-- Jet-level canonical zero-time divergence Noether proposition stated via
`IsDivergenceInvariantDelayHamiltonian`, `evalHamFirstOrderJet`, and `evalHamLagJet`. -/
theorem hamiltonian_noether_divergence_jet_canonical_zero_xi (η ν : ℝ → ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hEta : DifferentiableAt ℝ (hamEta η q p) t)
    (hV : DifferentiableAt ℝ (evalHamFirstOrderJet τ q p V) t)
    (hDiv : IsDivergenceInvariantDelayHamiltonian τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η ν V W q p t)
    (hSol : IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p) :
    deriv (fun s ↦ hamNoetherCurrent τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η q p s -
        evalHamFirstOrderJet τ q p V s) t =
      shiftDiffOp τ (fun s ↦ hamNoetherDiffTerm τ α₁ α₂ α₄ H (fun _ _ _ ↦ 0) η ν q p s -
        evalHamLagJet τ q p W s) t := by
  refine hamiltonian_noether_divergence_canonical_zero_xi τ α₁ α₂ α₃ α₄ H η ν q p
    (evalHamFirstOrderJet τ q p V) (evalHamLagJet τ q p W) t hp_plus hp hpm hEta hV ?_ hSol
  rw [isDivergenceInvariantDelayHamiltonian_iff, shiftDiffOp_apply] at hDiv; linarith

end HamNoether

end Papers.arxiv_2510_25391
end

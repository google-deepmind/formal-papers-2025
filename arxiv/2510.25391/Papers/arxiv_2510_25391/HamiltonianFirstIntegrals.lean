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

public import Papers.arxiv_2510_25391.HamiltonianLegendre
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Ring

/-!
# First Integrals of Delay Hamiltonian Equations

Formalizes Subsection 6.5 of Dorodnitsyn, Kozlov, and Meleshko (`arXiv:2510.25391v3`), under
standard Lean axioms.

## Main declarations

* Nine-argument differential first integrals: `evalHamFirstOrderJet`,
  `totalDerivHamFirstOrderJet`, `evalTotalDerivHamFirstOrderJet`,
  `hasDerivAt_evalHamFirstOrderJet`, `IsHamDifferentialFirstIntegral`,
  `deriv_evalHamFirstOrderJet_eq_zero_of_isHamDifferentialFirstIntegral`,
  `evalHamFirstOrderJet_eq_const_on_of_isHamDifferentialFirstIntegral`,
  `evalHamFirstOrderJet_eq_const_of_isHamDifferentialFirstIntegral`.
* Ten-argument difference first integrals: `evalHamLagJet`, `IsHamDifferenceFirstIntegral`,
  `periodic_evalHamLagJet_of_isHamDifferenceFirstIntegral`.

## Source correspondence

* Subsection 6.5 (`\label{section_first_integrals}`; Eq. `(6.31)` prints
  $I_{\dot{p}}, I_{\dot{p}^-}$ as a typographical slip for $I_p, I_{p^-}$): `evalHamFirstOrderJet`
  through `periodic_evalHamLagJet_of_isHamDifferenceFirstIntegral`.

## Formalization Notes

None in Subsection 6.5.
-/

public section

namespace Papers.arxiv_2510_25391

/-! ### Subsection 6.5: First Integrals of Delay Hamiltonian Equations -/

/-- Evaluation of a nine-argument three-point phase-space jet
$I(t^+, t, t^-, q^+, q, q^-, p^+, p, p^-)$ along $(q, p)$ with constant shift $\tau$. -/
def evalHamFirstOrderJet (τ : ℝ) (q p : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  I (t + τ) t (t - τ) (q (t + τ)) (q t) (q (t - τ)) (p (t + τ)) (p t) (p (t - τ))
theorem evalHamFirstOrderJet_def (τ : ℝ) (q p : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalHamFirstOrderJet τ q p I t =
      I (t + τ) t (t - τ) (q (t + τ)) (q t) (q (t - τ)) (p (t + τ)) (p t) (p (t - τ)) := by rfl
@[simp, grind =] theorem evalHamFirstOrderJet_apply (τ : ℝ) (q p : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalHamFirstOrderJet τ q p I t =
      I (t + τ) t (t - τ) (q (t + τ)) (q t) (q (t - τ)) (p (t + τ)) (p t) (p (t - τ)) := by rfl

/-- Formal total derivative
$D(I) = I_{t^+} + I_t + I_{t^-} + I_{q^+}\dot{q}^+ + I_q\dot{q} + I_{q^-}\dot{q}^- +
I_{p^+}\dot{p}^+ + I_p\dot{p} + I_{p^-}\dot{p}^-$ of a nine-argument phase-space jet $I$. -/
noncomputable def totalDerivHamFirstOrderJet (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (tp t tm qp q qm pp p pm dqp dq dqm dpp dp dpm : ℝ) : ℝ :=
  deriv (fun s ↦ I s t tm qp q qm pp p pm) tp +
    deriv (fun s ↦ I tp s tm qp q qm pp p pm) t +
    deriv (fun s ↦ I tp t s qp q qm pp p pm) tm +
    deriv (fun s ↦ I tp t tm s q qm pp p pm) qp * dqp +
    deriv (fun s ↦ I tp t tm qp s qm pp p pm) q * dq +
    deriv (fun s ↦ I tp t tm qp q s pp p pm) qm * dqm +
    deriv (fun s ↦ I tp t tm qp q qm s p pm) pp * dpp +
    deriv (fun s ↦ I tp t tm qp q qm pp s pm) p * dp +
    deriv (fun s ↦ I tp t tm qp q qm pp p s) pm * dpm

theorem totalDerivHamFirstOrderJet_def (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (tp t tm qp q qm pp p pm dqp dq dqm dpp dp dpm : ℝ) :
    totalDerivHamFirstOrderJet I tp t tm qp q qm pp p pm dqp dq dqm dpp dp dpm =
      deriv (fun s ↦ I s t tm qp q qm pp p pm) tp +
        deriv (fun s ↦ I tp s tm qp q qm pp p pm) t +
        deriv (fun s ↦ I tp t s qp q qm pp p pm) tm +
        deriv (fun s ↦ I tp t tm s q qm pp p pm) qp * dqp +
        deriv (fun s ↦ I tp t tm qp s qm pp p pm) q * dq +
        deriv (fun s ↦ I tp t tm qp q s pp p pm) qm * dqm +
        deriv (fun s ↦ I tp t tm qp q qm s p pm) pp * dpp +
        deriv (fun s ↦ I tp t tm qp q qm pp s pm) p * dp +
        deriv (fun s ↦ I tp t tm qp q qm pp p s) pm * dpm := by rfl

@[simp, grind =] theorem totalDerivHamFirstOrderJet_apply
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (tp t tm qp q qm pp p pm dqp dq dqm dpp dp dpm : ℝ) :
    totalDerivHamFirstOrderJet I tp t tm qp q qm pp p pm dqp dq dqm dpp dp dpm =
      deriv (fun s ↦ I s t tm qp q qm pp p pm) tp +
        deriv (fun s ↦ I tp s tm qp q qm pp p pm) t +
        deriv (fun s ↦ I tp t s qp q qm pp p pm) tm +
        deriv (fun s ↦ I tp t tm s q qm pp p pm) qp * dqp +
        deriv (fun s ↦ I tp t tm qp s qm pp p pm) q * dq +
        deriv (fun s ↦ I tp t tm qp q s pp p pm) qm * dqm +
        deriv (fun s ↦ I tp t tm qp q qm s p pm) pp * dpp +
        deriv (fun s ↦ I tp t tm qp q qm pp s pm) p * dp +
        deriv (fun s ↦ I tp t tm qp q qm pp p s) pm * dpm := by rfl

/-- Evaluation of the formal total derivative $D(I)$ along $(q, p)$ with constant shift $\tau$. -/
noncomputable def evalTotalDerivHamFirstOrderJet (τ : ℝ) (q p : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  totalDerivHamFirstOrderJet I (t + τ) t (t - τ) (q (t + τ)) (q t) (q (t - τ))
    (p (t + τ)) (p t) (p (t - τ))
    (deriv q (t + τ)) (deriv q t) (deriv q (t - τ))
    (deriv p (t + τ)) (deriv p t) (deriv p (t - τ))

theorem evalTotalDerivHamFirstOrderJet_def (τ : ℝ) (q p : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalTotalDerivHamFirstOrderJet τ q p I t =
      totalDerivHamFirstOrderJet I (t + τ) t (t - τ) (q (t + τ)) (q t) (q (t - τ))
        (p (t + τ)) (p t) (p (t - τ))
        (deriv q (t + τ)) (deriv q t) (deriv q (t - τ))
        (deriv p (t + τ)) (deriv p t) (deriv p (t - τ)) := by rfl

@[simp, grind =] theorem evalTotalDerivHamFirstOrderJet_apply (τ : ℝ) (q p : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalTotalDerivHamFirstOrderJet τ q p I t =
      totalDerivHamFirstOrderJet I (t + τ) t (t - τ) (q (t + τ)) (q t) (q (t - τ))
        (p (t + τ)) (p t) (p (t - τ))
        (deriv q (t + τ)) (deriv q t) (deriv q (t - τ))
        (deriv p (t + τ)) (deriv p t) (deriv p (t - τ)) := by rfl

/-- Multivariable chain rule for `evalHamFirstOrderJet`. -/
theorem hasDerivAt_evalHamFirstOrderJet (τ : ℝ) (q p : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (hI : DifferentiableAt ℝ (uncurry9 I)
      ![t + τ, t, t - τ, q (t + τ), q t, q (t - τ), p (t + τ), p t, p (t - τ)])
    (hqp : DifferentiableAt ℝ q (t + τ)) (hq : DifferentiableAt ℝ q t)
    (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ)) :
    HasDerivAt (evalHamFirstOrderJet τ q p I) (evalTotalDerivHamFirstOrderJet τ q p I t) t := by
  let x₀ : Fin 9 → ℝ := ![t + τ, t, t - τ, q (t + τ), q t, q (t - τ), p (t + τ), p t, p (t - τ)]
  let γ : Fin 9 → ℝ → ℝ := fun i s ↦
    ![s + τ, s, s - τ, q (s + τ), q s, q (s - τ), p (s + τ), p s, p (s - τ)] i
  let γ' : Fin 9 → ℝ :=
    ![1, 1, 1, deriv q (t + τ), deriv q t, deriv q (t - τ),
      deriv p (t + τ), deriv p t, deriv p (t - τ)]
  have hx0 : (fun i ↦ γ i t) = x₀ := by ext i; fin_cases i <;> rfl
  have hcomp_add : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' (t + τ) →
      HasDerivAt (fun s ↦ g (s + τ)) g' t := fun hg ↦
    (HasDerivAt.comp t hg ((hasDerivAt_id t).add_const τ)).congr_deriv (mul_one _)
  have hcomp_sub : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' (t - τ) →
      HasDerivAt (fun s ↦ g (s - τ)) g' t := fun hg ↦
    (HasDerivAt.comp t hg ((hasDerivAt_id t).sub_const τ)).congr_deriv (mul_one _)
  have hγ : ∀ i : Fin 9, HasDerivAt (γ i) (γ' i) t := fun i ↦ by
    fin_cases i
    exacts [(hasDerivAt_id t).add_const τ, hasDerivAt_id t, (hasDerivAt_id t).sub_const τ,
      hcomp_add hqp.hasDerivAt, hq.hasDerivAt, hcomp_sub hqm.hasDerivAt,
      hcomp_add hpp.hasDerivAt, hp.hasDerivAt, hcomp_sub hpm.hasDerivAt]
  have hI' : DifferentiableAt ℝ (uncurry9 I) (fun i ↦ γ i t) := by rw [hx0]; exact hI
  refine (hasDerivAt_comp_fin hI' hγ).congr_deriv ?_
  have hx0' : ∀ i, γ i t = x₀ i := congr_fun hx0
  simp_rw [hx0, hx0']
  have hupd : ∀ i : Fin 9, deriv (fun s ↦ uncurry9 I (Function.update x₀ i s)) (x₀ i) * γ' i =
      ![deriv (fun s ↦ I s t (t - τ) (q (t + τ)) (q t) (q (t - τ)) (p (t + τ)) (p t) (p (t - τ)))
          (t + τ),
        deriv (fun s ↦ I (t + τ) s (t - τ) (q (t + τ)) (q t) (q (t - τ))
          (p (t + τ)) (p t) (p (t - τ))) t,
        deriv (fun s ↦ I (t + τ) t s (q (t + τ)) (q t) (q (t - τ)) (p (t + τ)) (p t) (p (t - τ)))
          (t - τ),
        deriv (fun s ↦ I (t + τ) t (t - τ) s (q t) (q (t - τ)) (p (t + τ)) (p t) (p (t - τ)))
          (q (t + τ)) * deriv q (t + τ),
        deriv (fun s ↦ I (t + τ) t (t - τ) (q (t + τ)) s (q (t - τ)) (p (t + τ)) (p t) (p (t - τ)))
          (q t) * deriv q t,
        deriv (fun s ↦ I (t + τ) t (t - τ) (q (t + τ)) (q t) s (p (t + τ)) (p t) (p (t - τ)))
          (q (t - τ)) * deriv q (t - τ),
        deriv (fun s ↦ I (t + τ) t (t - τ) (q (t + τ)) (q t) (q (t - τ)) s (p t) (p (t - τ)))
          (p (t + τ)) * deriv p (t + τ),
        deriv (fun s ↦ I (t + τ) t (t - τ) (q (t + τ)) (q t) (q (t - τ)) (p (t + τ)) s (p (t - τ)))
          (p t) * deriv p t,
        deriv (fun s ↦ I (t + τ) t (t - τ) (q (t + τ)) (q t) (q (t - τ)) (p (t + τ)) (p t) s)
          (p (t - τ)) * deriv p (t - τ)] i := fun i ↦ by
    fin_cases i <;> simp [x₀, γ']
  simp_rw [hupd]
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.reduceSucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    evalTotalDerivHamFirstOrderJet_def, totalDerivHamFirstOrderJet_def]; ring

/-- A nine-argument three-point phase-space jet $I$ is a differential first integral of the delay
canonical Hamiltonian system if $D(I) = 0$ holds on all canonical solutions. -/
def IsHamDifferentialFirstIntegral (τ α₁ α₂ α₃ α₄ : ℝ)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ q p : ℝ → ℝ, IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p →
    ∀ t : ℝ, evalTotalDerivHamFirstOrderJet τ q p I t = 0
theorem isHamDifferentialFirstIntegral_def (τ α₁ α₂ α₃ α₄ : ℝ)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsHamDifferentialFirstIntegral τ α₁ α₂ α₃ α₄ H I =
      ∀ q p : ℝ → ℝ, IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p →
        ∀ t : ℝ, evalTotalDerivHamFirstOrderJet τ q p I t = 0 := by rfl
@[simp, grind =] theorem isHamDifferentialFirstIntegral_iff (τ α₁ α₂ α₃ α₄ : ℝ)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsHamDifferentialFirstIntegral τ α₁ α₂ α₃ α₄ H I ↔
      ∀ q p : ℝ → ℝ, IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p →
        ∀ t : ℝ, evalTotalDerivHamFirstOrderJet τ q p I t = 0 := by rfl

/-- A differential first integral $I$ has vanishing time derivative along any differentiable
canonical solution $(q, p)$. -/
theorem deriv_evalHamFirstOrderJet_eq_zero_of_isHamDifferentialFirstIntegral
    {τ α₁ α₂ α₃ α₄ : ℝ} {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ} {t : ℝ}
    (hInt : IsHamDifferentialFirstIntegral τ α₁ α₂ α₃ α₄ H I)
    (hSol : IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p)
    (hI : DifferentiableAt ℝ (uncurry9 I)
      ![t + τ, t, t - τ, q (t + τ), q t, q (t - τ), p (t + τ), p t, p (t - τ)])
    (hqp : DifferentiableAt ℝ q (t + τ)) (hq : DifferentiableAt ℝ q t)
    (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ)) :
    deriv (evalHamFirstOrderJet τ q p I) t = 0 := by
  rw [(hasDerivAt_evalHamFirstOrderJet τ q p I t hI hqp hq hqm hpp hp hpm).deriv]
  exact hInt q p hSol t

/-- On any convex interval $S \subseteq \mathbb{R}$, a jointly differentiable differential first
integral $I$ is constant along every differentiable canonical solution $(q, p)$. -/
theorem evalHamFirstOrderJet_eq_const_on_of_isHamDifferentialFirstIntegral
    {τ α₁ α₂ α₃ α₄ : ℝ} {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ} {S : Set ℝ}
    (hConv : Convex ℝ S)
    (hInt : IsHamDifferentialFirstIntegral τ α₁ α₂ α₃ α₄ H I)
    (hSol : IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p)
    (hI : Differentiable ℝ (uncurry9 I))
    (hq : Differentiable ℝ q) (hp : Differentiable ℝ p) :
    ∀ t₁ ∈ S, ∀ t₂ ∈ S, evalHamFirstOrderJet τ q p I t₁ = evalHamFirstOrderJet τ q p I t₂ := by
  have hd : ∀ t ∈ S, HasDerivAt (evalHamFirstOrderJet τ q p I) 0 t := fun t _ ↦ by
    have h0 := hasDerivAt_evalHamFirstOrderJet τ q p I t (hI _)
      (hq (t + τ)) (hq t) (hq (t - τ)) (hp (t + τ)) (hp t) (hp (t - τ))
    rwa [hInt q p hSol t] at h0
  have hlt_eq : ∀ {a b : ℝ}, a < b → a ∈ S → b ∈ S →
      evalHamFirstOrderJet τ q p I a = evalHamFirstOrderJet τ q p I b := fun {a b} hab ha hb ↦ by
    have hsub : Set.Icc a b ⊆ S := hConv.ordConnected.out ha hb
    refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hd t (hsub ht)).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
      (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    have hf0 : HasFDerivWithinAt (evalHamFirstOrderJet τ q p I) (0 : ℝ →L[ℝ] ℝ)
        (Set.Icc a b) t := by
      simpa using (hd t (hsub ht)).hasFDerivAt.hasFDerivWithinAt
    exact hf0.fderivWithin (uniqueDiffOn_Icc hab t ht)
  intro t₁ ht₁ t₂ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact hlt_eq hlt ht₁ ht₂
  · rfl
  · exact (hlt_eq hgt ht₂ ht₁).symm

/-- On $\mathbb{R}$, a jointly differentiable differential first integral $I$ is globally constant
along every differentiable canonical solution $(q, p)$. -/
theorem evalHamFirstOrderJet_eq_const_of_isHamDifferentialFirstIntegral
    {τ α₁ α₂ α₃ α₄ : ℝ} {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hInt : IsHamDifferentialFirstIntegral τ α₁ α₂ α₃ α₄ H I)
    (hSol : IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p)
    (hI : Differentiable ℝ (uncurry9 I))
    (hq : Differentiable ℝ q) (hp : Differentiable ℝ p) (t₁ t₂ : ℝ) :
    evalHamFirstOrderJet τ q p I t₁ = evalHamFirstOrderJet τ q p I t₂ :=
  evalHamFirstOrderJet_eq_const_on_of_isHamDifferentialFirstIntegral convex_univ hInt hSol
    hI hq hp t₁ trivial t₂ trivial

/-- Evaluation of a ten-argument first-order lag phase-space jet
$J(t, t^-, q, q^-, p, p^-, \dot{q}, \dot{q}^-, \dot{p}, \dot{p}^-)$ along $(q, p)$ with shift
$\tau$. -/
noncomputable def evalHamLagJet (τ : ℝ) (q p : ℝ → ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  J t (t - τ) (q t) (q (t - τ)) (p t) (p (t - τ))
    (deriv q t) (deriv q (t - τ)) (deriv p t) (deriv p (t - τ))
theorem evalHamLagJet_def (τ : ℝ) (q p : ℝ → ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalHamLagJet τ q p J t =
      J t (t - τ) (q t) (q (t - τ)) (p t) (p (t - τ))
        (deriv q t) (deriv q (t - τ)) (deriv p t) (deriv p (t - τ)) := by rfl
@[simp, grind =] theorem evalHamLagJet_apply (τ : ℝ) (q p : ℝ → ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalHamLagJet τ q p J t =
      J t (t - τ) (q t) (q (t - τ)) (p t) (p (t - τ))
        (deriv q t) (deriv q (t - τ)) (deriv p t) (deriv p (t - τ)) := by rfl

/-- A ten-argument first-order lag phase-space jet $J$ is a difference first integral of the
delay canonical Hamiltonian system if $(S_+ - 1) J = 0$ holds on all canonical solutions. -/
def IsHamDifferenceFirstIntegral (τ α₁ α₂ α₃ α₄ : ℝ)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ q p : ℝ → ℝ, IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p →
    ∀ t : ℝ, shiftDiffOp τ (evalHamLagJet τ q p J) t = 0
theorem isHamDifferenceFirstIntegral_def (τ α₁ α₂ α₃ α₄ : ℝ)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsHamDifferenceFirstIntegral τ α₁ α₂ α₃ α₄ H J =
      ∀ q p : ℝ → ℝ, IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p →
        ∀ t : ℝ, shiftDiffOp τ (evalHamLagJet τ q p J) t = 0 := by rfl
@[simp, grind =] theorem isHamDifferenceFirstIntegral_iff (τ α₁ α₂ α₃ α₄ : ℝ)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsHamDifferenceFirstIntegral τ α₁ α₂ α₃ α₄ H J ↔
      ∀ q p : ℝ → ℝ, IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p →
        ∀ t : ℝ, shiftDiffOp τ (evalHamLagJet τ q p J) t = 0 := by rfl

/-- Along any canonical solution $(q, p)$, a difference first integral $J$ is $\tau$-periodic. -/
theorem periodic_evalHamLagJet_of_isHamDifferenceFirstIntegral
    {τ α₁ α₂ α₃ α₄ : ℝ} {H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q p : ℝ → ℝ}
    (hInt : IsHamDifferenceFirstIntegral τ α₁ α₂ α₃ α₄ H J)
    (hSol : IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p) :
    Function.Periodic (evalHamLagJet τ q p J) τ := by
  rw [← shiftDiffOp_eq_zero_iff_periodic]
  exact fun t ↦ hInt q p hSol t

end Papers.arxiv_2510_25391
end

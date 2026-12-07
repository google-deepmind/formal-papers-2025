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
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Phase-Space Symmetries, Prolongations, and Invariance of Delay Hamiltonians

Formalizes Subsection 6.4 of Dorodnitsyn, Kozlov, and Meleshko (`arXiv:2510.25391v3`), under
standard Lean axioms.

## Main declarations

* Multivariable adapter: `uncurry4`.
* Phase-space symmetry generators and prolongations: `hamXi`, `hamEta`, `hamNu`,
  `totalDerivPhaseSpace`, `totalDerivPhaseSpace_eq_deriv`, `prolongationZetaEta`,
  `prolongationZetaNu`, `hamZetaEta`, `hamZetaEta_eq_prolongationZetaEta`, `hamZetaNu`,
  `hamZetaNu_eq_prolongationZetaNu`, `hamProlongedXTilde`, `hamInvarianceLHS`,
  `hamInvarianceLHS_eq_expanded`.
* One-parameter phase-space group action and invariance criterion (`Theorem 6.4`):
  `hamTransformedTime`, `hamTransformedQ`, `hamTransformedP`, `hamTransformedQVel`,
  `hamTransformedActionDensity`, `hasDerivAt_hamTransformedQVel_zero`,
  `hamiltonian_action_variation_hasDerivAt`, `hamiltonian_invariance_iff`,
  `hasDerivAt_integral_hamTransformedActionDensity_zero`, `hamiltonian_integral_invariance_iff`.

## Source correspondence

* Subsection 6.4: `hamXi` through `hamiltonian_integral_invariance_iff`.

## Formalization Notes

None in Subsection 6.4.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2510_25391

/-- Uncurrying adapter turning a four-argument real function into a function on `Fin 4 → ℝ`. -/
@[expose] def uncurry4 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  f (x 0) (x 1) (x 2) (x 3)
theorem uncurry4_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    uncurry4 f = fun x ↦ f (x 0) (x 1) (x 2) (x 3) := by rfl
@[simp, grind =] theorem uncurry4_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    uncurry4 f x = f (x 0) (x 1) (x 2) (x 3) := by rfl

/-! ### Subsection 6.4: Phase-Space Symmetries, Prolongations, and Invariance -/

/-- Time-component phase-space generator coefficient $\xi(t, q(t), p(t))$ along $(q, p)$. -/
def hamXi (ξ : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ := ξ t (q t) (p t)
theorem hamXi_def (ξ : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) : hamXi ξ q p = fun t ↦ ξ t (q t) (p t) := by
  rfl
@[simp, grind =] theorem hamXi_apply (ξ : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamXi ξ q p t = ξ t (q t) (p t) := by rfl

/-- Coordinate-component phase-space generator coefficient $\eta(t, q(t), p(t))$ along $(q, p)$. -/
def hamEta (η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ := η t (q t) (p t)
theorem hamEta_def (η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) : hamEta η q p = fun t ↦ η t (q t) (p t) := by
  rfl
@[simp, grind =] theorem hamEta_apply (η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamEta η q p t = η t (q t) (p t) := by rfl

/-- Momentum-component phase-space generator coefficient $\nu(t, q(t), p(t))$ along $(q, p)$. -/
def hamNu (ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ := ν t (q t) (p t)
theorem hamNu_def (ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) : hamNu ν q p = fun t ↦ ν t (q t) (p t) := by
  rfl
@[simp, grind =] theorem hamNu_apply (ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamNu ν q p t = ν t (q t) (p t) := by rfl

/-- Formal total derivative $D(f)(t, q, p, \dot{q}, \dot{p}) = f_t + \dot{q} f_q + \dot{p} f_p$ of
a phase-space function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def totalDerivPhaseSpace (f : ℝ → ℝ → ℝ → ℝ) (t q p dq dp : ℝ) : ℝ :=
  deriv (fun s ↦ f s q p) t + dq * deriv (fun s ↦ f t s p) q + dp * deriv (fun s ↦ f t q s) p
theorem totalDerivPhaseSpace_def (f : ℝ → ℝ → ℝ → ℝ) (t q p dq dp : ℝ) :
    totalDerivPhaseSpace f t q p dq dp =
      deriv (fun s ↦ f s q p) t + dq * deriv (fun s ↦ f t s p) q +
        dp * deriv (fun s ↦ f t q s) p := by rfl
@[simp, grind =] theorem totalDerivPhaseSpace_apply (f : ℝ → ℝ → ℝ → ℝ) (t q p dq dp : ℝ) :
    totalDerivPhaseSpace f t q p dq dp =
      deriv (fun s ↦ f s q p) t + dq * deriv (fun s ↦ f t s p) q +
        dp * deriv (fun s ↦ f t q s) p := by rfl

/-- Along a differentiable phase-space trajectory $(q, p)$, `totalDerivPhaseSpace f` agrees with
the ordinary time derivative of $s \mapsto f(s, q(s), p(s))$. -/
theorem totalDerivPhaseSpace_eq_deriv (f : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ (uncurry3 f) ![t, q t, p t])
    (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t) :
    totalDerivPhaseSpace f t (q t) (p t) (deriv q t) (deriv p t) =
      deriv (fun s ↦ f s (q s) (p s)) t := by
  let γ : Fin 3 → ℝ → ℝ := fun i s ↦ ![s, q s, p s] i
  let γ' : Fin 3 → ℝ := ![1, deriv q t, deriv p t]
  have hx0 : (fun i ↦ γ i t) = ![t, q t, p t] := by ext i; fin_cases i <;> rfl
  have hγ : ∀ i : Fin 3, HasDerivAt (γ i) (γ' i) t := fun i ↦ by
    fin_cases i <;> dsimp only [γ, γ']
    exacts [hasDerivAt_id t, hq.hasDerivAt, hp.hasDerivAt]
  have hchain : HasDerivAt (fun s ↦ f s (q s) (p s))
      (totalDerivPhaseSpace f t (q t) (p t) (deriv q t) (deriv p t)) t := by
    refine (hasDerivAt_comp_fin (hx0.symm ▸ hf) hγ).congr_deriv ?_
    rw [Fin.sum_univ_three, hx0]
    have h0 : (fun s ↦ uncurry3 f (Function.update ![t, q t, p t] 0 s)) =
        fun s ↦ f s (q t) (p t) := by ext s; simp
    have h1 : (fun s ↦ uncurry3 f (Function.update ![t, q t, p t] 1 s)) =
        fun s ↦ f t s (p t) := by ext s; simp
    have h2 : (fun s ↦ uncurry3 f (Function.update ![t, q t, p t] 2 s)) =
        fun s ↦ f t (q t) s := by ext s; simp
    simp only [γ, γ', h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      totalDerivPhaseSpace_apply]; ring
  exact hchain.deriv.symm

/-- Formal prolongation coefficient $\zeta_\eta(t, q, p, \dot{q}, \dot{p}) =
D(\eta) - \dot{q}\,D(\xi)$ for the coordinate velocity $\dot{q}$. -/
noncomputable def prolongationZetaEta (ξ η : ℝ → ℝ → ℝ → ℝ) (t q p dq dp : ℝ) : ℝ :=
  totalDerivPhaseSpace η t q p dq dp - dq * totalDerivPhaseSpace ξ t q p dq dp
theorem prolongationZetaEta_def (ξ η : ℝ → ℝ → ℝ → ℝ) (t q p dq dp : ℝ) :
    prolongationZetaEta ξ η t q p dq dp =
      totalDerivPhaseSpace η t q p dq dp - dq * totalDerivPhaseSpace ξ t q p dq dp := by rfl
@[simp, grind =] theorem prolongationZetaEta_apply (ξ η : ℝ → ℝ → ℝ → ℝ) (t q p dq dp : ℝ) :
    prolongationZetaEta ξ η t q p dq dp =
      totalDerivPhaseSpace η t q p dq dp - dq * totalDerivPhaseSpace ξ t q p dq dp := by rfl

/-- Formal prolongation coefficient $\zeta_\nu(t, q, p, \dot{q}, \dot{p}) =
D(\nu) - \dot{p}\,D(\xi)$ for the momentum velocity $\dot{p}$. -/
noncomputable def prolongationZetaNu (ξ ν : ℝ → ℝ → ℝ → ℝ) (t q p dq dp : ℝ) : ℝ :=
  totalDerivPhaseSpace ν t q p dq dp - dp * totalDerivPhaseSpace ξ t q p dq dp
theorem prolongationZetaNu_def (ξ ν : ℝ → ℝ → ℝ → ℝ) (t q p dq dp : ℝ) :
    prolongationZetaNu ξ ν t q p dq dp =
      totalDerivPhaseSpace ν t q p dq dp - dp * totalDerivPhaseSpace ξ t q p dq dp := by rfl
@[simp, grind =] theorem prolongationZetaNu_apply (ξ ν : ℝ → ℝ → ℝ → ℝ) (t q p dq dp : ℝ) :
    prolongationZetaNu ξ ν t q p dq dp =
      totalDerivPhaseSpace ν t q p dq dp - dp * totalDerivPhaseSpace ξ t q p dq dp := by rfl

/-- Trajectory prolongation coefficient $\zeta_\eta(t) = D(\eta)(t) - \dot{q}(t)\,D(\xi)(t)$ along
$(q, p)$. -/
noncomputable def hamZetaEta (ξ η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (hamEta η q p) t - deriv q t * deriv (hamXi ξ q p) t
theorem hamZetaEta_def (ξ η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamZetaEta ξ η q p t = deriv (hamEta η q p) t - deriv q t * deriv (hamXi ξ q p) t := by rfl

/-- Agreement of the trajectory-evaluated prolongation `hamZetaEta` with `prolongationZetaEta`. -/
theorem hamZetaEta_eq_prolongationZetaEta (ξ η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hξ : DifferentiableAt ℝ (uncurry3 ξ) ![t, q t, p t])
    (hη : DifferentiableAt ℝ (uncurry3 η) ![t, q t, p t])
    (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t) :
    hamZetaEta ξ η q p t = prolongationZetaEta ξ η t (q t) (p t) (deriv q t) (deriv p t) := by
  rw [hamZetaEta_def, hamXi_def, hamEta_def, prolongationZetaEta_def,
    totalDerivPhaseSpace_eq_deriv η q p t hη hq hp,
    totalDerivPhaseSpace_eq_deriv ξ q p t hξ hq hp]

/-- Trajectory prolongation coefficient $\zeta_\nu(t) = D(\nu)(t) - \dot{p}(t)\,D(\xi)(t)$ along
$(q, p)$. -/
noncomputable def hamZetaNu (ξ ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (hamNu ν q p) t - deriv p t * deriv (hamXi ξ q p) t
theorem hamZetaNu_def (ξ ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamZetaNu ξ ν q p t = deriv (hamNu ν q p) t - deriv p t * deriv (hamXi ξ q p) t := by rfl

/-- Agreement of the trajectory-evaluated prolongation `hamZetaNu` with `prolongationZetaNu`. -/
theorem hamZetaNu_eq_prolongationZetaNu (ξ ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hξ : DifferentiableAt ℝ (uncurry3 ξ) ![t, q t, p t])
    (hν : DifferentiableAt ℝ (uncurry3 ν) ![t, q t, p t])
    (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t) :
    hamZetaNu ξ ν q p t = prolongationZetaNu ξ ν t (q t) (p t) (deriv q t) (deriv p t) := by
  rw [hamZetaNu_def, hamXi_def, hamNu_def, prolongationZetaNu_def,
    totalDerivPhaseSpace_eq_deriv ν q p t hν hq hp,
    totalDerivPhaseSpace_eq_deriv ξ q p t hξ hq hp]

section DelayHamSymmetries
variable (τ α₁ α₂ α₃ α₄ : ℝ) (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
  (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)

/-- Prolonged phase-space generator action $X(\tilde{H})$ on the delay Hamiltonian action density
$\tilde{H} = p^-(\alpha_1 \dot{q} + \alpha_2 \dot{q}^-) + p(\alpha_3 \dot{q} + \alpha_4 \dot{q}^-)
- H(t, t^-, q, q^-, p, p^-)$ along $(q, p)$. -/
noncomputable def hamProlongedXTilde : ℝ :=
  hamNu ν q p (t - τ) * (α₁ * deriv q t + α₂ * deriv q (t - τ)) +
    hamNu ν q p t * (α₃ * deriv q t + α₄ * deriv q (t - τ)) +
    hamZetaEta ξ η q p t * (α₁ * p (t - τ) + α₃ * p t) +
    hamZetaEta ξ η q p (t - τ) * (α₂ * p (t - τ) + α₄ * p t) -
    hamXi ξ q p t * evalHam τ (hamPartialT H) q p t -
    hamEta η q p t * evalHam τ (hamPartialQ H) q p t -
    hamNu ν q p t * evalHam τ (hamPartialP H) q p t -
    hamXi ξ q p (t - τ) * evalHam τ (hamPartialTMinus H) q p t -
    hamEta η q p (t - τ) * evalHam τ (hamPartialQMinus H) q p t -
    hamNu ν q p (t - τ) * evalHam τ (hamPartialPMinus H) q p t

theorem hamProlongedXTilde_def :
    hamProlongedXTilde τ α₁ α₂ α₃ α₄ H ξ η ν q p t =
      hamNu ν q p (t - τ) * (α₁ * deriv q t + α₂ * deriv q (t - τ)) +
        hamNu ν q p t * (α₃ * deriv q t + α₄ * deriv q (t - τ)) +
        hamZetaEta ξ η q p t * (α₁ * p (t - τ) + α₃ * p t) +
        hamZetaEta ξ η q p (t - τ) * (α₂ * p (t - τ) + α₄ * p t) -
        hamXi ξ q p t * evalHam τ (hamPartialT H) q p t -
        hamEta η q p t * evalHam τ (hamPartialQ H) q p t -
        hamNu ν q p t * evalHam τ (hamPartialP H) q p t -
        hamXi ξ q p (t - τ) * evalHam τ (hamPartialTMinus H) q p t -
        hamEta η q p (t - τ) * evalHam τ (hamPartialQMinus H) q p t -
        hamNu ν q p (t - τ) * evalHam τ (hamPartialPMinus H) q p t := by rfl

/-- Infinitesimal invariance expression $X(\tilde{H}) + \tilde{H}\,D(\xi)$ for a delay Hamiltonian
functional along $(q, p)$. -/
noncomputable def hamInvarianceLHS : ℝ :=
  hamProlongedXTilde τ α₁ α₂ α₃ α₄ H ξ η ν q p t +
    hamTilde τ α₁ α₂ α₃ α₄ H q p t * deriv (hamXi ξ q p) t

theorem hamInvarianceLHS_def :
    hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t =
      hamProlongedXTilde τ α₁ α₂ α₃ α₄ H ξ η ν q p t +
        hamTilde τ α₁ α₂ α₃ α₄ H q p t * deriv (hamXi ξ q p) t := by rfl

/-- Expanded form of $X(\tilde{H}) + \tilde{H}\,D(\xi)$ grouping derivatives of $\eta$ and
$\xi - \xi^-$ term-for-term. -/
theorem hamInvarianceLHS_eq_expanded :
    hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t =
      hamNu ν q p (t - τ) * (α₁ * deriv q t + α₂ * deriv q (t - τ)) +
        p (t - τ) * (α₁ * deriv (hamEta η q p) t + α₂ * deriv (hamEta η q p) (t - τ)) +
        hamNu ν q p t * (α₃ * deriv q t + α₄ * deriv q (t - τ)) +
        p t * (α₃ * deriv (hamEta η q p) t + α₄ * deriv (hamEta η q p) (t - τ)) +
        (α₂ * p (t - τ) + α₄ * p t) * deriv q (t - τ) *
          (deriv (hamXi ξ q p) t - deriv (hamXi ξ q p) (t - τ)) -
        hamXi ξ q p t * evalHam τ (hamPartialT H) q p t -
        hamEta η q p t * evalHam τ (hamPartialQ H) q p t -
        hamNu ν q p t * evalHam τ (hamPartialP H) q p t -
        hamXi ξ q p (t - τ) * evalHam τ (hamPartialTMinus H) q p t -
        hamEta η q p (t - τ) * evalHam τ (hamPartialQMinus H) q p t -
        hamNu ν q p (t - τ) * evalHam τ (hamPartialPMinus H) q p t -
        evalHam τ H q p t * deriv (hamXi ξ q p) t := by
  rw [hamInvarianceLHS_def, hamProlongedXTilde_def, hamTilde_def, hamZetaEta_def, hamZetaEta_def]
  ring

end DelayHamSymmetries

/-- Transformed independent variable $f_a(t) = F(a, t, q(t), p(t))$ along $(q, p)$. -/
def hamTransformedTime (F : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a t : ℝ) : ℝ := F a t (q t) (p t)
theorem hamTransformedTime_def (F : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a : ℝ) :
    hamTransformedTime F q p a = fun t ↦ F a t (q t) (p t) := by rfl
@[simp, grind =] theorem hamTransformedTime_apply (F : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a t : ℝ) :
    hamTransformedTime F q p a t = F a t (q t) (p t) := by rfl

/-- Transformed coordinate variable $g_a(t) = G(a, t, q(t), p(t))$ along $(q, p)$. -/
def hamTransformedQ (G : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a t : ℝ) : ℝ := G a t (q t) (p t)
theorem hamTransformedQ_def (G : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a : ℝ) :
    hamTransformedQ G q p a = fun t ↦ G a t (q t) (p t) := by rfl
@[simp, grind =] theorem hamTransformedQ_apply (G : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a t : ℝ) :
    hamTransformedQ G q p a t = G a t (q t) (p t) := by rfl

/-- Transformed momentum variable $k_a(t) = K(a, t, q(t), p(t))$ along $(q, p)$. -/
def hamTransformedP (K : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a t : ℝ) : ℝ := K a t (q t) (p t)
theorem hamTransformedP_def (K : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a : ℝ) :
    hamTransformedP K q p a = fun t ↦ K a t (q t) (p t) := by rfl
@[simp, grind =] theorem hamTransformedP_apply (K : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a t : ℝ) :
    hamTransformedP K q p a t = K a t (q t) (p t) := by rfl

/-- Transformed coordinate velocity $\dot{g}_a(t) = D(g_a)(t) / D(f_a)(t)$ along $(q, p)$. -/
noncomputable def hamTransformedQVel (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a t : ℝ) : ℝ :=
  deriv (hamTransformedQ G q p a) t / deriv (hamTransformedTime F q p a) t
theorem hamTransformedQVel_def (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (a : ℝ) :
    hamTransformedQVel F G q p a =
      fun t ↦ deriv (hamTransformedQ G q p a) t / deriv (hamTransformedTime F q p a) t := by rfl
@[simp, grind =] theorem hamTransformedQVel_apply (F G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (q p : ℝ → ℝ) (a t : ℝ) :
    hamTransformedQVel F G q p a t =
      deriv (hamTransformedQ G q p a) t / deriv (hamTransformedTime F q p a) t := by rfl

/-- Transformed elementary Hamiltonian action density $\tilde{H}_a(t)\,D(f_a)(t)$ along $(q, p)$. -/
noncomputable def hamTransformedActionDensity (τ α₁ α₂ α₃ α₄ : ℝ)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (F G K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (q p : ℝ → ℝ) (a t : ℝ) : ℝ :=
  (hamTransformedP K q p a (t - τ) *
      (α₁ * hamTransformedQVel F G q p a t + α₂ * hamTransformedQVel F G q p a (t - τ)) +
    hamTransformedP K q p a t *
      (α₃ * hamTransformedQVel F G q p a t + α₄ * hamTransformedQVel F G q p a (t - τ)) -
    H (hamTransformedTime F q p a t) (hamTransformedTime F q p a (t - τ))
      (hamTransformedQ G q p a t) (hamTransformedQ G q p a (t - τ))
      (hamTransformedP K q p a t) (hamTransformedP K q p a (t - τ))) *
    deriv (hamTransformedTime F q p a) t

theorem hamTransformedActionDensity_def (τ α₁ α₂ α₃ α₄ : ℝ)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (F G K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (q p : ℝ → ℝ) (a t : ℝ) :
    hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p a t =
      (hamTransformedP K q p a (t - τ) *
          (α₁ * hamTransformedQVel F G q p a t + α₂ * hamTransformedQVel F G q p a (t - τ)) +
        hamTransformedP K q p a t *
          (α₃ * hamTransformedQVel F G q p a t + α₄ * hamTransformedQVel F G q p a (t - τ)) -
        H (hamTransformedTime F q p a t) (hamTransformedTime F q p a (t - τ))
          (hamTransformedQ G q p a t) (hamTransformedQ G q p a (t - τ))
          (hamTransformedP K q p a t) (hamTransformedP K q p a (t - τ))) *
        deriv (hamTransformedTime F q p a) t := by rfl

private theorem hasDerivAt_deriv_swap (Φ : ℝ → ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (a₀ t₀ : ℝ) :
    HasDerivAt (fun a ↦ deriv (Φ a) t₀) (deriv (fun s ↦ deriv (fun a ↦ Φ a s) a₀) t₀) a₀ := by
  have hcont : ContDiffWithinAt ℝ (minSmoothness ℝ 2) (Function.uncurry Φ)
      (Set.univ ×ˢ Set.univ) (a₀, t₀) := by
    rw [Set.univ_prod_univ, contDiffWithinAt_univ, minSmoothness_of_isRCLikeNormedField]
    exact hΦ.contDiffAt
  have hslice := TauCeti.hasDerivAt_fderivWithin_slice hcont uniqueDiffOn_univ (by simp)
    (Set.mem_univ t₀)
  simp only [fderivWithin_univ, Function.uncurry_apply_pair] at hslice
  simpa only [ContinuousLinearMap.map_zero, add_zero, fderiv_apply_one_eq_deriv] using
    hslice.clm_apply (hasDerivAt_const a₀ (1 : ℝ))

private theorem contDiff_two_uncurry_comp_traj4 (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) {q p : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 (uncurry4 Φ)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p) :
    ContDiff ℝ 2 (Function.uncurry (fun a t ↦ Φ a t (q t) (p t))) := by
  have hEq : Function.uncurry (fun a t ↦ Φ a t (q t) (p t)) =
      uncurry4 Φ ∘ (fun z : ℝ × ℝ ↦ ![z.1, z.2, q z.2, p z.2]) :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [hEq]
  exact hΦ.comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i
    exacts [contDiff_fst, contDiff_snd, hq.comp contDiff_snd, hp.comp contDiff_snd])

/-- For a $C^2$ one-parameter phase-space transformation $(F, G, K)$ reducing to the identity at
$a = 0$ with generator $(\xi, \eta, \nu)$, the transformed coordinate velocity $\dot{g}_a(t)$
along $C^2$ trajectories $(q, p)$ has group-parameter derivative
$\zeta_\eta(t) = D(\eta)(t) - \dot{q}(t)\,D(\xi)(t)$ at $a = 0$. -/
theorem hasDerivAt_hamTransformedQVel_zero
    (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hF : ContDiff ℝ 2 (uncurry4 F)) (hG : ContDiff ℝ 2 (uncurry4 G))
    (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p)
    (hF0 : ∀ s x y, F 0 s x y = s) (hG0 : ∀ s x y, G 0 s x y = x)
    (hF_gen : ∀ s x y, HasDerivAt (fun a ↦ F a s x y) (ξ s x y) 0)
    (hG_gen : ∀ s x y, HasDerivAt (fun a ↦ G a s x y) (η s x y) 0) :
    HasDerivAt (fun a ↦ hamTransformedQVel F G q p a t) (hamZetaEta ξ η q p t) 0 := by
  have hF_swap := hasDerivAt_deriv_swap (hamTransformedTime F q p)
    (contDiff_two_uncurry_comp_traj4 F hF hq hp) 0 t
  have hG_swap := hasDerivAt_deriv_swap (hamTransformedQ G q p)
    (contDiff_two_uncurry_comp_traj4 G hG hq hp) 0 t
  have hXi_eq : (fun s ↦ deriv (fun a ↦ hamTransformedTime F q p a s) 0) = hamXi ξ q p :=
    funext fun s ↦ (hF_gen s (q s) (p s)).deriv
  have hEta_eq : (fun s ↦ deriv (fun a ↦ hamTransformedQ G q p a s) 0) = hamEta η q p :=
    funext fun s ↦ (hG_gen s (q s) (p s)).deriv
  rw [hXi_eq] at hF_swap; rw [hEta_eq] at hG_swap
  have hF0_eq : hamTransformedTime F q p 0 = id := funext fun s ↦ by simp [hF0]
  have hG0_eq : hamTransformedQ G q p 0 = q := funext fun s ↦ by simp [hG0]
  have hdf0 : deriv (hamTransformedTime F q p 0) t = 1 := by rw [hF0_eq, deriv_id]
  have hdg0 : deriv (hamTransformedQ G q p 0) t = deriv q t := by rw [hG0_eq]
  simp only [hamTransformedQVel_apply]
  refine (hG_swap.div hF_swap (by rw [hdf0]; exact one_ne_zero)).congr_deriv ?_
  rw [hdf0, hdg0, hamZetaEta_def]; ring

section HamActionVariation
variable (τ α₁ α₂ α₃ α₄ : ℝ) (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
  (F G K : ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ)

/-- Under a $C^2$ one-parameter phase-space transformation $(F, G, K)$ reducing to the identity at
$a = 0$ with generator $(\xi, \eta, \nu)$, the transformed elementary Hamiltonian action density
along $C^2$ trajectories $(q, p)$ has group-parameter derivative $X(\tilde{H}) + \tilde{H}\,D(\xi)$
at $a = 0$. -/
theorem hamiltonian_action_variation_hasDerivAt (t : ℝ)
    (hF : ContDiff ℝ 2 (uncurry4 F)) (hG : ContDiff ℝ 2 (uncurry4 G))
    (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p)
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)])
    (hF0 : ∀ s x y, F 0 s x y = s) (hG0 : ∀ s x y, G 0 s x y = x)
    (hK0 : ∀ s x y, K 0 s x y = y)
    (hF_gen : ∀ s x y, HasDerivAt (fun a ↦ F a s x y) (ξ s x y) 0)
    (hG_gen : ∀ s x y, HasDerivAt (fun a ↦ G a s x y) (η s x y) 0)
    (hK_gen : ∀ s x y, HasDerivAt (fun a ↦ K a s x y) (ν s x y) 0) :
    HasDerivAt (fun a ↦ hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p a t)
      (hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t) 0 := by
  let γ : Fin 6 → ℝ → ℝ := fun i a ↦
    ![hamTransformedTime F q p a t, hamTransformedTime F q p a (t - τ),
      hamTransformedQ G q p a t, hamTransformedQ G q p a (t - τ),
      hamTransformedP K q p a t, hamTransformedP K q p a (t - τ)] i
  let γ' : Fin 6 → ℝ :=
    ![hamXi ξ q p t, hamXi ξ q p (t - τ), hamEta η q p t, hamEta η q p (t - τ),
      hamNu ν q p t, hamNu ν q p (t - τ)]
  have hF0_eq : hamTransformedTime F q p 0 = id := funext fun s ↦ by simp [hF0]
  have hG0_eq : hamTransformedQ G q p 0 = q := funext fun s ↦ by simp [hG0]
  have hvel0 : ∀ s, hamTransformedQVel F G q p 0 s = deriv q s := fun s ↦ by
    rw [hamTransformedQVel_apply, hF0_eq, hG0_eq, deriv_id, div_one]
  have hx0 : (fun i ↦ γ i 0) = ![t, t - τ, q t, q (t - τ), p t, p (t - τ)] := by
    ext i; fin_cases i <;> dsimp only [γ] <;> simp [hF0, hG0, hK0]
  have hγ : ∀ i : Fin 6, HasDerivAt (γ i) (γ' i) 0 := fun i ↦ by
    fin_cases i <;>
      dsimp only [γ, γ'] <;>
      simp only [hamTransformedTime_apply, hamTransformedQ_apply, hamTransformedP_apply,
        hamXi_apply, hamEta_apply, hamNu_apply]
    · exact hF_gen t (q t) (p t)
    · exact hF_gen (t - τ) (q (t - τ)) (p (t - τ))
    · exact hG_gen t (q t) (p t)
    · exact hG_gen (t - τ) (q (t - τ)) (p (t - τ))
    · exact hK_gen t (q t) (p t)
    · exact hK_gen (t - τ) (q (t - τ)) (p (t - τ))
  have hH_comp : HasDerivAt
      (fun a ↦ H (hamTransformedTime F q p a t) (hamTransformedTime F q p a (t - τ))
        (hamTransformedQ G q p a t) (hamTransformedQ G q p a (t - τ))
        (hamTransformedP K q p a t) (hamTransformedP K q p a (t - τ)))
      (hamXi ξ q p t * evalHam τ (hamPartialT H) q p t +
        hamXi ξ q p (t - τ) * evalHam τ (hamPartialTMinus H) q p t +
        hamEta η q p t * evalHam τ (hamPartialQ H) q p t +
        hamEta η q p (t - τ) * evalHam τ (hamPartialQMinus H) q p t +
        hamNu ν q p t * evalHam τ (hamPartialP H) q p t +
        hamNu ν q p (t - τ) * evalHam τ (hamPartialPMinus H) q p t) 0 := by
    refine (hasDerivAt_comp_fin (hx0.symm ▸ hH) hγ).congr_deriv ?_
    have hx0' : ∀ i, γ i 0 = ![t, t - τ, q t, q (t - τ), p t, p (t - τ)] i := congr_fun hx0
    simp_rw [hx0, hx0']
    obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ :=
      uncurry6_hamPartial_vec H t (t - τ) (q t) (q (t - τ)) (p t) (p (t - τ))
    rw [Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4, hp5]
    simp only [γ', evalHam_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hv := hasDerivAt_hamTransformedQVel_zero F G ξ η q p t hF hG hq hp hF0 hG0 hF_gen hG_gen
  have hvm := hasDerivAt_hamTransformedQVel_zero F G ξ η q p (t - τ)
    hF hG hq hp hF0 hG0 hF_gen hG_gen
  have hkp : HasDerivAt (fun a ↦ hamTransformedP K q p a t) (hamNu ν q p t) 0 := by
    simpa only [hamTransformedP_apply, hamNu_apply] using hK_gen t (q t) (p t)
  have hkpm : HasDerivAt (fun a ↦ hamTransformedP K q p a (t - τ)) (hamNu ν q p (t - τ)) 0 := by
    simpa only [hamTransformedP_apply, hamNu_apply] using
      hK_gen (t - τ) (q (t - τ)) (p (t - τ))
  have hkin := (hkpm.fun_mul ((hv.const_mul α₁).fun_add (hvm.const_mul α₂))).fun_add
    (hkp.fun_mul ((hv.const_mul α₃).fun_add (hvm.const_mul α₄)))
  have hkin0 : hamTransformedP K q p 0 (t - τ) = p (t - τ) := by simp [hK0]
  have hkp0 : hamTransformedP K q p 0 t = p t := by simp [hK0]
  have hbr : HasDerivAt
      (fun a ↦ hamTransformedP K q p a (t - τ) *
          (α₁ * hamTransformedQVel F G q p a t + α₂ * hamTransformedQVel F G q p a (t - τ)) +
        hamTransformedP K q p a t *
          (α₃ * hamTransformedQVel F G q p a t + α₄ * hamTransformedQVel F G q p a (t - τ)) -
        H (hamTransformedTime F q p a t) (hamTransformedTime F q p a (t - τ))
          (hamTransformedQ G q p a t) (hamTransformedQ G q p a (t - τ))
          (hamTransformedP K q p a t) (hamTransformedP K q p a (t - τ)))
      (hamProlongedXTilde τ α₁ α₂ α₃ α₄ H ξ η ν q p t) 0 := by
    refine (hkin.fun_sub hH_comp).congr_deriv ?_
    rw [hkin0, hkp0, hvel0 t, hvel0 (t - τ), hamProlongedXTilde_def]; ring
  have hF_swap := hasDerivAt_deriv_swap (hamTransformedTime F q p)
    (contDiff_two_uncurry_comp_traj4 F hF hq hp) 0 t
  have hXi_eq : (fun s ↦ deriv (fun a ↦ hamTransformedTime F q p a s) 0) = hamXi ξ q p :=
    funext fun s ↦ (hF_gen s (q s) (p s)).deriv
  rw [hXi_eq] at hF_swap
  have hdf0 : deriv (hamTransformedTime F q p 0) t = 1 := by rw [hF0_eq, deriv_id]
  have hbr0 : hamTransformedP K q p 0 (t - τ) *
        (α₁ * hamTransformedQVel F G q p 0 t + α₂ * hamTransformedQVel F G q p 0 (t - τ)) +
      hamTransformedP K q p 0 t *
        (α₃ * hamTransformedQVel F G q p 0 t + α₄ * hamTransformedQVel F G q p 0 (t - τ)) -
      H (hamTransformedTime F q p 0 t) (hamTransformedTime F q p 0 (t - τ))
        (hamTransformedQ G q p 0 t) (hamTransformedQ G q p 0 (t - τ))
        (hamTransformedP K q p 0 t) (hamTransformedP K q p 0 (t - τ)) =
      hamTilde τ α₁ α₂ α₃ α₄ H q p t := by
    rw [hkin0, hkp0, hvel0 t, hvel0 (t - τ), hamTransformedTime_apply, hamTransformedTime_apply,
      hamTransformedQ_apply, hamTransformedQ_apply, hF0, hF0, hG0, hG0, hamTilde_def, evalHam_def]
  have hmul := hbr.mul hF_swap
  rw [hbr0, hdf0, mul_one, ← hamInvarianceLHS_def] at hmul
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a ↦
    hamTransformedActionDensity_def τ α₁ α₂ α₃ α₄ H F G K q p a t)

/-- Infinitesimal invariance criterion for the elementary delay Hamiltonian action density: the
group-parameter derivative at $a = 0$ vanishes iff $X(\tilde{H}) + \tilde{H}\,D(\xi) = 0$. -/
theorem hamiltonian_invariance_iff (t : ℝ)
    (hF : ContDiff ℝ 2 (uncurry4 F)) (hG : ContDiff ℝ 2 (uncurry4 G))
    (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p)
    (hH : DifferentiableAt ℝ (uncurry6 H) ![t, t - τ, q t, q (t - τ), p t, p (t - τ)])
    (hF0 : ∀ s x y, F 0 s x y = s) (hG0 : ∀ s x y, G 0 s x y = x)
    (hK0 : ∀ s x y, K 0 s x y = y)
    (hF_gen : ∀ s x y, HasDerivAt (fun a ↦ F a s x y) (ξ s x y) 0)
    (hG_gen : ∀ s x y, HasDerivAt (fun a ↦ G a s x y) (η s x y) 0)
    (hK_gen : ∀ s x y, HasDerivAt (fun a ↦ K a s x y) (ν s x y) 0) :
    deriv (fun a ↦ hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p a t) 0 = 0 ↔
      hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t = 0 := by
  rw [(hamiltonian_action_variation_hasDerivAt τ α₁ α₂ α₃ α₄ H F G K ξ η ν q p t
    hF hG hq hp hH hF0 hG0 hK0 hF_gen hG_gen hK_gen).deriv]

private theorem contDiff_one_deriv_transformed4 (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) {q p : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 (uncurry4 Φ)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ deriv (fun s ↦ Φ z.1 s (q s) (p s)) z.2) := by
  set Ψ : ℝ × ℝ → ℝ := Function.uncurry (fun a s ↦ Φ a s (q s) (p s))
  have hΨ : ContDiff ℝ 2 Ψ := contDiff_two_uncurry_comp_traj4 Φ hΦ hq hp
  have hEq : (fun z : ℝ × ℝ ↦ deriv (fun s ↦ Φ z.1 s (q s) (p s)) z.2) =
      fun z : ℝ × ℝ ↦ fderiv ℝ Ψ z (0, 1) :=
    funext fun ⟨a, s⟩ ↦ (TauCeti.hasDerivAt_timeSlice_uncurry
      (hΨ.differentiable two_ne_zero (a, s))).deriv
  rw [hEq]; exact (hΨ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private theorem contDiffAt_one_hamTransformedActionDensity (t : ℝ)
    (hF : ContDiff ℝ 2 (uncurry4 F)) (hG : ContDiff ℝ 2 (uncurry4 G))
    (hK : ContDiff ℝ 2 (uncurry4 K)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p)
    (hH : ContDiff ℝ 1 (uncurry6 H)) (hF0 : ∀ s x y, F 0 s x y = s) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p z.1 z.2)
      (0, t) := by
  have hF_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ hamTransformedTime F q p z.1 z.2) :=
    (contDiff_two_uncurry_comp_traj4 F hF hq hp).of_le one_le_two
  have hG_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ hamTransformedQ G q p z.1 z.2) :=
    (contDiff_two_uncurry_comp_traj4 G hG hq hp).of_le one_le_two
  have hK_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ hamTransformedP K q p z.1 z.2) :=
    (contDiff_two_uncurry_comp_traj4 K hK hq hp).of_le one_le_two
  have hdF : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ deriv (hamTransformedTime F q p z.1) z.2) :=
    contDiff_one_deriv_transformed4 F hF hq hp
  have hdG : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ deriv (hamTransformedQ G q p z.1) z.2) :=
    contDiff_one_deriv_transformed4 G hG hq hp
  have hF0_eq : hamTransformedTime F q p 0 = id := funext fun s ↦ by simp [hF0]
  have hdf0 : ∀ s, deriv (hamTransformedTime F q p 0) s = 1 := fun s ↦ by rw [hF0_eq, deriv_id]
  have hvel_at : ∀ s, ContDiffAt ℝ 1
      (fun z : ℝ × ℝ ↦ hamTransformedQVel F G q p z.1 z.2) (0, s) := fun s ↦
    (hdG.contDiffAt.div hdF.contDiffAt (by simp [hdf0 s])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ hamTransformedQVel_apply F G q p z.1 z.2)
  have hshift : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ (z.1, z.2 - τ)) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hvel_shift : ContDiffAt ℝ 1
      (fun z : ℝ × ℝ ↦ hamTransformedQVel F G q p z.1 (z.2 - τ)) (0, t) :=
    ContDiffAt.comp (g := fun z : ℝ × ℝ ↦ hamTransformedQVel F G q p z.1 z.2)
      (0, t) (hvel_at (t - τ)) hshift.contDiffAt
  have hjet : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦
      (![hamTransformedTime F q p z.1 z.2, hamTransformedTime F q p z.1 (z.2 - τ),
        hamTransformedQ G q p z.1 z.2, hamTransformedQ G q p z.1 (z.2 - τ),
        hamTransformedP K q p z.1 z.2, hamTransformedP K q p z.1 (z.2 - τ)] : Fin 6 → ℝ))
      (0, t) := contDiffAt_pi.mpr fun i ↦ by
    fin_cases i
    exacts [hF_c1.contDiffAt, (hF_c1.comp hshift).contDiffAt, hG_c1.contDiffAt,
      (hG_c1.comp hshift).contDiffAt, hK_c1.contDiffAt, (hK_c1.comp hshift).contDiffAt]
  have hkin_at : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦
      hamTransformedP K q p z.1 (z.2 - τ) *
        (α₁ * hamTransformedQVel F G q p z.1 z.2 + α₂ * hamTransformedQVel F G q p z.1 (z.2 - τ)) +
      hamTransformedP K q p z.1 z.2 *
        (α₃ * hamTransformedQVel F G q p z.1 z.2 + α₄ * hamTransformedQVel F G q p z.1 (z.2 - τ)))
      (0, t) :=
    ((hK_c1.comp hshift).contDiffAt.mul
        ((contDiffAt_const.mul (hvel_at t)).add (contDiffAt_const.mul hvel_shift))).add
      (hK_c1.contDiffAt.mul
        ((contDiffAt_const.mul (hvel_at t)).add (contDiffAt_const.mul hvel_shift)))
  exact ((hkin_at.sub (hH.contDiffAt.comp (0, t) hjet)).mul hdF.contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦
      hamTransformedActionDensity_def τ α₁ α₂ α₃ α₄ H F G K q p z.1 z.2)

/-- Differentiation under the integral sign at $a = 0$ for the transformed delay Hamiltonian
action functional on $[t_1, t_2]$. -/
theorem hasDerivAt_integral_hamTransformedActionDensity_zero (t₁ t₂ : ℝ)
    (hF : ContDiff ℝ 2 (uncurry4 F)) (hG : ContDiff ℝ 2 (uncurry4 G))
    (hK : ContDiff ℝ 2 (uncurry4 K)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p)
    (hH : ContDiff ℝ 1 (uncurry6 H))
    (hF0 : ∀ s x y, F 0 s x y = s) (hG0 : ∀ s x y, G 0 s x y = x)
    (hK0 : ∀ s x y, K 0 s x y = y)
    (hF_gen : ∀ s x y, HasDerivAt (fun a ↦ F a s x y) (ξ s x y) 0)
    (hG_gen : ∀ s x y, HasDerivAt (fun a ↦ G a s x y) (η s x y) 0)
    (hK_gen : ∀ s x y, HasDerivAt (fun a ↦ K a s x y) (ν s x y) 0) :
    HasDerivAt (fun a ↦ ∫ t in t₁..t₂, hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p a t)
      (∫ t in t₁..t₂, hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t) 0 := by
  set Φ : ℝ × ℝ → ℝ := fun z ↦ hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p z.1 z.2
  have hΦ_at : ∀ t : ℝ, ContDiffAt ℝ 1 Φ (0, t) := fun t ↦
    contDiffAt_one_hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p t hF hG hK hq hp hH hF0
  set W : Set (ℝ × ℝ) := {z | ContDiffAt ℝ 1 Φ z}
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  have hΦon : ContDiffOn ℝ 1 Φ W := fun z hz ↦ (hz : ContDiffAt ℝ 1 Φ z).contDiffWithinAt
  have hΦ_slice : ∀ t : ℝ, fderiv ℝ Φ (0, t) (1, 0) =
      hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t := fun t ↦ by
    have hp' := hasDerivAt_parameterCurve ((hΦ_at t).differentiableAt one_ne_zero)
    rw [timeFDeriv_apply] at hp'
    exact hp'.unique (hamiltonian_action_variation_hasDerivAt τ α₁ α₂ α₃ α₄ H F G K ξ η ν q p t
      hF hG hq hp (hH.differentiable one_ne_zero _) hF0 hG0 hK0 hF_gen hG_gen hK_gen)
  obtain ⟨-, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hWo hΦon (x₀ := 0)
    (a := t₁) (b := t₂) (by rintro ⟨a, t⟩ ⟨rfl, _⟩; exact hΦ_at t)
  exact hd.congr_deriv (intervalIntegral.integral_congr fun t _ ↦ hΦ_slice t)

/-- Infinitesimal invariance criterion for the integral delay Hamiltonian action functional on all
compact intervals $[t_1, t_2]$ with $t_1 \le t_2$. -/
theorem hamiltonian_integral_invariance_iff
    (hF : ContDiff ℝ 2 (uncurry4 F)) (hG : ContDiff ℝ 2 (uncurry4 G))
    (hK : ContDiff ℝ 2 (uncurry4 K)) (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p)
    (hH : ContDiff ℝ 1 (uncurry6 H))
    (hF0 : ∀ s x y, F 0 s x y = s) (hG0 : ∀ s x y, G 0 s x y = x)
    (hK0 : ∀ s x y, K 0 s x y = y)
    (hF_gen : ∀ s x y, HasDerivAt (fun a ↦ F a s x y) (ξ s x y) 0)
    (hG_gen : ∀ s x y, HasDerivAt (fun a ↦ G a s x y) (η s x y) 0)
    (hK_gen : ∀ s x y, HasDerivAt (fun a ↦ K a s x y) (ν s x y) 0) :
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        deriv (fun a ↦ ∫ t in t₁..t₂,
          hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p a t) 0 = 0) ↔
      ∀ t : ℝ, hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t = 0 := by
  set Φ : ℝ × ℝ → ℝ := fun z ↦ hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p z.1 z.2
  have hΦ_at : ∀ t : ℝ, ContDiffAt ℝ 1 Φ (0, t) := fun t ↦
    contDiffAt_one_hamTransformedActionDensity τ α₁ α₂ α₃ α₄ H F G K q p t hF hG hK hq hp hH hF0
  set W : Set (ℝ × ℝ) := {z | ContDiffAt ℝ 1 Φ z}
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  have hΦon : ContDiffOn ℝ 1 Φ W := fun z hz ↦ (hz : ContDiffAt ℝ 1 Φ z).contDiffWithinAt
  have hΦ_slice : ∀ t : ℝ, fderiv ℝ Φ (0, t) (1, 0) =
      hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p t := fun t ↦ by
    have hp' := hasDerivAt_parameterCurve ((hΦ_at t).differentiableAt one_ne_zero)
    rw [timeFDeriv_apply] at hp'
    exact hp'.unique (hamiltonian_action_variation_hasDerivAt τ α₁ α₂ α₃ α₄ H F G K ξ η ν q p t
      hF hG hq hp (hH.differentiable one_ne_zero _) hF0 hG0 hK0 hF_gen hG_gen hK_gen)
  have hIntDeriv := fun t₁ t₂ ↦ hasDerivAt_integral_hamTransformedActionDensity_zero
    τ α₁ α₂ α₃ α₄ H F G K ξ η ν q p t₁ t₂ hF hG hK hq hp hH hF0 hG0 hK0 hF_gen hG_gen hK_gen
  constructor
  · intro hZero t
    have hg_cont : Continuous (hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p) :=
      (((hΦon.continuousOn_fderiv_of_isOpen hWo le_rfl).clm_apply
        continuousOn_const).comp_continuous (continuous_const.prodMk continuous_id) hΦ_at).congr
        hΦ_slice
    have hprim : (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, hamInvarianceLHS τ α₁ α₂ α₃ α₄ H ξ η ν q p s) =
        fun _ ↦ 0 := by
      ext x; rcases le_total 0 x with hx | hx
      · have h1 := hZero 0 x hx; rwa [(hIntDeriv 0 x).deriv] at h1
      · rw [intervalIntegral.integral_symm x 0]
        have h1 := hZero x 0 hx; rw [(hIntDeriv x 0).deriv] at h1; rw [h1, neg_zero]
    have hftc := intervalIntegral.deriv_integral_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hg_cont.continuousAt
    rw [hprim, deriv_const] at hftc; exact hftc.symm
  · intro hZero t₁ t₂ _; rw [(hIntDeriv t₁ t₂).deriv]; simp [hZero]

end HamActionVariation

end Papers.arxiv_2510_25391
end

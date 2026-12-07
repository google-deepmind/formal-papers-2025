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

public import Papers.arxiv_2510_25391.TwoDelayFirstIntegrals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lie Point Symmetries and Invariant Delay Equations

This module formalizes Section 4 ("Lie point symmetries and invariant DODEs") of Dorodnitsyn,
Kozlov, and Meleshko, *Symmetry Approach to Integration of Ordinary Differential Equations with
Retarded Argument* (`arXiv:2510.25391v3`), under standard Lean axioms.

## Main declarations

* Subsection 4.1 (Lie point symmetries and prolongations): `totalDerivPoint`,
  `totalDerivPoint_eq_deriv`, `totalDerivFirstJet`, `totalDerivFirstJet_eq_deriv`,
  `prolongationZeta1`, `prolongationZeta1_eq_deriv`, `prolongationZeta2`,
  `prolongationZeta2_eq_deriv`.
* Subsection 4.2 (Invariance of DODEs, delay-grid uniformity, and time-scale homogeneity):
  `prolongedGeneratorTwoDelayResidual`, `IsInfinitesimallyInvariantTwoDelayDODE`,
  `xi_second_diff_eq_zero_iff_periodic_affine`, `ArePairwiseDistinct4`,
  `xi_preserves_time_ratio_pairwise_distinct_iff_affine`, `xi_preserves_time_ratio_iff_affine`.

## Source correspondence

* Subsection 4.1: `totalDerivPoint`,
  `totalDerivFirstJet`, `prolongationZeta1`, `prolongationZeta2`,
  `prolongationZeta1_eq_deriv`, `prolongationZeta2_eq_deriv`.
* Subsection 4.2:
  `prolongedGeneratorTwoDelayResidual`, `IsInfinitesimallyInvariantTwoDelayDODE`,
  `xi_second_diff_eq_zero_iff_periodic_affine`,
  `xi_preserves_time_ratio_pairwise_distinct_iff_affine`, `xi_preserves_time_ratio_iff_affine`.

## Formalization Notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2510_25391

/-! ### Subsection 4.1: Lie Point Symmetries and Prolongations -/

/-- Formal total derivative $D(f)(t, u, \dot{u}) = f_t(t, u) + \dot{u} f_u(t, u)$ of a point
function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def totalDerivPoint (f : ℝ → ℝ → ℝ) (t u du : ℝ) : ℝ :=
  deriv (fun s ↦ f s u) t + du * deriv (fun s ↦ f t s) u

theorem totalDerivPoint_def (f : ℝ → ℝ → ℝ) (t u du : ℝ) :
    totalDerivPoint f t u du = deriv (fun s ↦ f s u) t + du * deriv (fun s ↦ f t s) u := by rfl

@[simp, grind =]
theorem totalDerivPoint_apply (f : ℝ → ℝ → ℝ) (t u du : ℝ) :
    totalDerivPoint f t u du = deriv (fun s ↦ f s u) t + du * deriv (fun s ↦ f t s) u := by rfl

/-- Along a differentiable trajectory $u$, `totalDerivPoint f t (u t) (deriv u t)` agrees with the
ordinary time derivative of $s \mapsto f(s, u(s))$. -/
theorem totalDerivPoint_eq_deriv (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ (uncurry2 f) ![t, u t]) (hu : DifferentiableAt ℝ u t) :
    totalDerivPoint f t (u t) (deriv u t) = deriv (fun s ↦ f s (u s)) t := by
  let γ : Fin 2 → ℝ → ℝ := fun i s ↦ ![s, u s] i
  let γ' : Fin 2 → ℝ := ![1, deriv u t]
  have hx0 : (fun i ↦ γ i t) = ![t, u t] := by ext i; fin_cases i <;> rfl
  have hγ : ∀ i : Fin 2, HasDerivAt (γ i) (γ' i) t := fun i ↦ by
    fin_cases i
    · dsimp only [γ, γ']; exact hasDerivAt_id t
    · dsimp only [γ, γ']; exact hu.hasDerivAt
  have hchain : HasDerivAt (fun s ↦ f s (u s)) (totalDerivPoint f t (u t) (deriv u t)) t := by
    refine (hasDerivAt_comp_fin (hx0.symm ▸ hf) hγ).congr_deriv ?_
    rw [Fin.sum_univ_two, hx0]
    have h0 : (fun s ↦ uncurry2 f (Function.update ![t, u t] 0 s)) = fun s ↦ f s (u t) := by
      ext s; simp
    have h1 : (fun s ↦ uncurry2 f (Function.update ![t, u t] 1 s)) = fun s ↦ f t s := by
      ext s; simp
    simp only [γ, γ', h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, totalDerivPoint_apply]
    ring
  exact hchain.deriv.symm

/-- Formal total derivative
$D(f)(t, u, \dot{u}, \ddot{u}) = f_t + \dot{u} f_u + \ddot{u} f_{\dot{u}}$ of a first-order jet
function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def totalDerivFirstJet (f : ℝ → ℝ → ℝ → ℝ) (t u du ddu : ℝ) : ℝ :=
  deriv (fun s ↦ f s u du) t + du * deriv (fun s ↦ f t s du) u +
    ddu * deriv (fun s ↦ f t u s) du

theorem totalDerivFirstJet_def (f : ℝ → ℝ → ℝ → ℝ) (t u du ddu : ℝ) :
    totalDerivFirstJet f t u du ddu =
      deriv (fun s ↦ f s u du) t + du * deriv (fun s ↦ f t s du) u +
        ddu * deriv (fun s ↦ f t u s) du := by rfl

@[simp, grind =]
theorem totalDerivFirstJet_apply (f : ℝ → ℝ → ℝ → ℝ) (t u du ddu : ℝ) :
    totalDerivFirstJet f t u du ddu =
      deriv (fun s ↦ f s u du) t + du * deriv (fun s ↦ f t s du) u +
        ddu * deriv (fun s ↦ f t u s) du := by rfl

/-- Along a twice-differentiable trajectory $u$, `totalDerivFirstJet f` agrees with the ordinary
time derivative of $s \mapsto f(s, u(s), \dot{u}(s))$. -/
theorem totalDerivFirstJet_eq_deriv (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ (uncurry3 f) ![t, u t, deriv u t])
    (hu : DifferentiableAt ℝ u t) (hdu : DifferentiableAt ℝ (deriv u) t) :
    totalDerivFirstJet f t (u t) (deriv u t) (deriv (deriv u) t) =
      deriv (fun s ↦ f s (u s) (deriv u s)) t := by
  let γ : Fin 3 → ℝ → ℝ := fun i s ↦ ![s, u s, deriv u s] i
  let γ' : Fin 3 → ℝ := ![1, deriv u t, deriv (deriv u) t]
  have hx0 : (fun i ↦ γ i t) = ![t, u t, deriv u t] := by ext i; fin_cases i <;> rfl
  have hγ : ∀ i : Fin 3, HasDerivAt (γ i) (γ' i) t := fun i ↦ by
    fin_cases i
    · dsimp only [γ, γ']; exact hasDerivAt_id t
    · dsimp only [γ, γ']; exact hu.hasDerivAt
    · dsimp only [γ, γ']; exact hdu.hasDerivAt
  have hchain : HasDerivAt (fun s ↦ f s (u s) (deriv u s))
      (totalDerivFirstJet f t (u t) (deriv u t) (deriv (deriv u) t)) t := by
    refine (hasDerivAt_comp_fin (hx0.symm ▸ hf) hγ).congr_deriv ?_
    rw [Fin.sum_univ_three, hx0]
    have h0 : (fun s ↦ uncurry3 f (Function.update ![t, u t, deriv u t] 0 s)) =
        fun s ↦ f s (u t) (deriv u t) := by ext s; simp
    have h1 : (fun s ↦ uncurry3 f (Function.update ![t, u t, deriv u t] 1 s)) =
        fun s ↦ f t s (deriv u t) := by ext s; simp
    have h2 : (fun s ↦ uncurry3 f (Function.update ![t, u t, deriv u t] 2 s)) =
        fun s ↦ f t (u t) s := by ext s; simp
    simp only [γ, γ', h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      totalDerivFirstJet_apply]
    ring
  exact hchain.deriv.symm

/-- First prolongation coefficient $\zeta_1(t, u, \dot{u}) = D(\eta) - \dot{u} D(\xi)$ of a Lie
point generator $X = \xi(t, u)\partial_t + \eta(t, u)\partial_u$. -/
noncomputable def prolongationZeta1 (ξ η : ℝ → ℝ → ℝ) (t u du : ℝ) : ℝ :=
  totalDerivPoint η t u du - du * totalDerivPoint ξ t u du

theorem prolongationZeta1_def (ξ η : ℝ → ℝ → ℝ) (t u du : ℝ) :
    prolongationZeta1 ξ η t u du =
      totalDerivPoint η t u du - du * totalDerivPoint ξ t u du := by rfl

@[simp, grind =]
theorem prolongationZeta1_apply (ξ η : ℝ → ℝ → ℝ) (t u du : ℝ) :
    prolongationZeta1 ξ η t u du =
      totalDerivPoint η t u du - du * totalDerivPoint ξ t u du := by rfl

/-- Along a differentiable trajectory $u$, `prolongationZeta1` equals
$\frac{d}{dt}[\eta(t, u(t))] - \dot{u}(t)\frac{d}{dt}[\xi(t, u(t))]$. -/
theorem prolongationZeta1_eq_deriv (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hξ : DifferentiableAt ℝ (uncurry2 ξ) ![t, u t])
    (hη : DifferentiableAt ℝ (uncurry2 η) ![t, u t])
    (hu : DifferentiableAt ℝ u t) :
    prolongationZeta1 ξ η t (u t) (deriv u t) =
      deriv (fun s ↦ η s (u s)) t - deriv u t * deriv (fun s ↦ ξ s (u s)) t := by
  rw [prolongationZeta1_def, totalDerivPoint_eq_deriv η u t hη hu,
    totalDerivPoint_eq_deriv ξ u t hξ hu]

/-- Second prolongation coefficient $\zeta_2(t, u, \dot{u}, \ddot{u}) = D(\zeta_1) -
\ddot{u} D(\xi)$ of a Lie point generator $X = \xi(t, u)\partial_t + \eta(t, u)\partial_u$. -/
noncomputable def prolongationZeta2 (ξ η : ℝ → ℝ → ℝ) (t u du ddu : ℝ) : ℝ :=
  totalDerivFirstJet (prolongationZeta1 ξ η) t u du ddu - ddu * totalDerivPoint ξ t u du

theorem prolongationZeta2_def (ξ η : ℝ → ℝ → ℝ) (t u du ddu : ℝ) :
    prolongationZeta2 ξ η t u du ddu =
      totalDerivFirstJet (prolongationZeta1 ξ η) t u du ddu -
        ddu * totalDerivPoint ξ t u du := by rfl

@[simp, grind =]
theorem prolongationZeta2_apply (ξ η : ℝ → ℝ → ℝ) (t u du ddu : ℝ) :
    prolongationZeta2 ξ η t u du ddu =
      totalDerivFirstJet (prolongationZeta1 ξ η) t u du ddu -
        ddu * totalDerivPoint ξ t u du := by rfl

/-- Along a twice-differentiable trajectory $u$, `prolongationZeta2` equals
$\frac{d}{dt}[\zeta_1(t, u(t), \dot{u}(t))] - \ddot{u}(t)\frac{d}{dt}[\xi(t, u(t))]$. -/
theorem prolongationZeta2_eq_deriv (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hz1 : DifferentiableAt ℝ (uncurry3 (prolongationZeta1 ξ η)) ![t, u t, deriv u t])
    (hξ : DifferentiableAt ℝ (uncurry2 ξ) ![t, u t])
    (hu : DifferentiableAt ℝ u t) (hdu : DifferentiableAt ℝ (deriv u) t) :
    prolongationZeta2 ξ η t (u t) (deriv u t) (deriv (deriv u) t) =
      deriv (fun s ↦ prolongationZeta1 ξ η s (u s) (deriv u s)) t -
        deriv (deriv u) t * deriv (fun s ↦ ξ s (u s)) t := by
  rw [prolongationZeta2_def, totalDerivFirstJet_eq_deriv _ u t hz1 hu hdu,
    totalDerivPoint_eq_deriv ξ u t hξ hu]

/-! ### Subsection 4.2: Invariance of DODEs, Delay-Grid Uniformity, and Time Homogeneity -/

/-- Action of the prolonged two-delay generator $X$ on the second-order DODE residual
$\ddot{u}^+ - F(t^+, t, t^-, u^+, u, u^-, \dot{u}^+, \dot{u}, \dot{u}^-, \ddot{u}, \ddot{u}^-)$
restricted to the equation locus $\ddot{u}^+ = F$. -/
noncomputable def prolongedGeneratorTwoDelayResidual (ξ η : ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (tp t tm up u um dup du dum ddu ddum : ℝ) : ℝ :=
  let ddup := F tp t tm up u um dup du dum ddu ddum
  prolongationZeta2 ξ η tp up dup ddup -
    (ξ t u * deriv (fun s ↦ F tp s tm up u um dup du dum ddu ddum) t +
      η t u * deriv (fun s ↦ F tp t tm up s um dup du dum ddu ddum) u +
      prolongationZeta1 ξ η t u du *
        deriv (fun s ↦ F tp t tm up u um dup s dum ddu ddum) du +
      prolongationZeta2 ξ η t u du ddu *
        deriv (fun s ↦ F tp t tm up u um dup du dum s ddum) ddu +
      ξ tm um * deriv (fun s ↦ F tp t s up u um dup du dum ddu ddum) tm +
      η tm um * deriv (fun s ↦ F tp t tm up u s dup du dum ddu ddum) um +
      prolongationZeta1 ξ η tm um dum *
        deriv (fun s ↦ F tp t tm up u um dup du s ddu ddum) dum +
      prolongationZeta2 ξ η tm um dum ddum *
        deriv (fun s ↦ F tp t tm up u um dup du dum ddu s) ddum +
      ξ tp up * deriv (fun s ↦ F s t tm up u um dup du dum ddu ddum) tp +
      η tp up * deriv (fun s ↦ F tp t tm s u um dup du dum ddu ddum) up +
      prolongationZeta1 ξ η tp up dup *
        deriv (fun s ↦ F tp t tm up u um s du dum ddu ddum) dup)

theorem prolongedGeneratorTwoDelayResidual_def (ξ η : ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (tp t tm up u um dup du dum ddu ddum : ℝ) :
    prolongedGeneratorTwoDelayResidual ξ η F tp t tm up u um dup du dum ddu ddum =
      let ddup := F tp t tm up u um dup du dum ddu ddum
      prolongationZeta2 ξ η tp up dup ddup -
        (ξ t u * deriv (fun s ↦ F tp s tm up u um dup du dum ddu ddum) t +
          η t u * deriv (fun s ↦ F tp t tm up s um dup du dum ddu ddum) u +
          prolongationZeta1 ξ η t u du *
            deriv (fun s ↦ F tp t tm up u um dup s dum ddu ddum) du +
          prolongationZeta2 ξ η t u du ddu *
            deriv (fun s ↦ F tp t tm up u um dup du dum s ddum) ddu +
          ξ tm um * deriv (fun s ↦ F tp t s up u um dup du dum ddu ddum) tm +
          η tm um * deriv (fun s ↦ F tp t tm up u s dup du dum ddu ddum) um +
          prolongationZeta1 ξ η tm um dum *
            deriv (fun s ↦ F tp t tm up u um dup du s ddu ddum) dum +
          prolongationZeta2 ξ η tm um dum ddum *
            deriv (fun s ↦ F tp t tm up u um dup du dum ddu s) ddum +
          ξ tp up * deriv (fun s ↦ F s t tm up u um dup du dum ddu ddum) tp +
          η tp up * deriv (fun s ↦ F tp t tm s u um dup du dum ddu ddum) up +
          prolongationZeta1 ξ η tp up dup *
            deriv (fun s ↦ F tp t tm up u um s du dum ddu ddum) dup) := by rfl

/-- Infinitesimal invariance criterion
$X(\ddot{u}^+ - F)|_{\ddot{u}^+ = F,\; t^+ - t = t - t^- = \tau} = 0$ for a two-delay second-order
DODE $\ddot{u}^+ = F$ under $X = \xi(t, u)\partial_t + \eta(t, u)\partial_u$. -/
def IsInfinitesimallyInvariantTwoDelayDODE (τ : ℝ) (ξ η : ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t up u um dup du dum ddu ddum : ℝ,
    prolongedGeneratorTwoDelayResidual ξ η F (t + τ) t (t - τ) up u um dup du dum ddu ddum = 0

theorem isInfinitesimallyInvariantTwoDelayDODE_def (τ : ℝ) (ξ η : ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsInfinitesimallyInvariantTwoDelayDODE τ ξ η F =
      ∀ t up u um dup du dum ddu ddum : ℝ,
        prolongedGeneratorTwoDelayResidual ξ η F (t + τ) t (t - τ) up u um dup du dum ddu ddum =
          0 := by rfl

@[simp, grind =]
theorem isInfinitesimallyInvariantTwoDelayDODE_iff (τ : ℝ) (ξ η : ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsInfinitesimallyInvariantTwoDelayDODE τ ξ η F ↔
      ∀ t up u um dup du dum ddu ddum : ℝ,
        prolongedGeneratorTwoDelayResidual ξ η F (t + τ) t (t - τ) up u um dup du dum ddu ddum =
          0 := by rfl

/-- Characterization of the infinitesimal delay-grid uniformity condition: for $\tau \neq 0$,
$\xi(t + \tau) - \xi(t) = \xi(t) - \xi(t - \tau)$ holds for all $t \in \mathbb{R}$ if and only if
$\xi(t) = f(t) t + g(t)$ for $\tau$-periodic functions $f, g : \mathbb{R} \to \mathbb{R}$. -/
theorem xi_second_diff_eq_zero_iff_periodic_affine {τ : ℝ} (hτ : τ ≠ 0) (ξ : ℝ → ℝ) :
    (∀ t : ℝ, ξ (t + τ) - ξ t = ξ t - ξ (t - τ)) ↔
      ∃ f g : ℝ → ℝ,
        Function.Periodic f τ ∧ Function.Periodic g τ ∧ ∀ t : ℝ, ξ t = f t * t + g t := by
  constructor
  · intro hDiff
    let f : ℝ → ℝ := fun t ↦ (ξ (t + τ) - ξ t) / τ
    let g : ℝ → ℝ := fun t ↦ ξ t - f t * t
    have hf : Function.Periodic f τ := fun t ↦ by
      dsimp [f]
      have hStep := hDiff (t + τ)
      have hSub : t + τ - τ = t := by ring
      rw [hSub] at hStep; rw [hStep]
    have hg : Function.Periodic g τ := fun t ↦ by
      dsimp [g]; rw [hf t]; dsimp [f]
      have hMul : (ξ (t + τ) - ξ t) / τ * (t + τ) =
          (ξ (t + τ) - ξ t) / τ * t + (ξ (t + τ) - ξ t) := by
        calc
          (ξ (t + τ) - ξ t) / τ * (t + τ) =
              (ξ (t + τ) - ξ t) / τ * t + (ξ (t + τ) - ξ t) / τ * τ := by ring
          _ = (ξ (t + τ) - ξ t) / τ * t + (ξ (t + τ) - ξ t) := by rw [div_mul_cancel₀ _ hτ]
      linarith
    exact ⟨f, g, hf, hg, fun t ↦ by dsimp [g]; ring⟩
  · rintro ⟨f, g, hf, hg, hξ⟩ t
    have hfPlus : f (t + τ) = f t := hf t
    have hgPlus : g (t + τ) = g t := hg t
    have hfMinus : f (t - τ) = f t := by
      have h := hf (t - τ); have hSub : t - τ + τ = t := by ring
      rw [hSub] at h; exact h.symm
    have hgMinus : g (t - τ) = g t := by
      have h := hg (t - τ); have hSub : t - τ + τ = t := by ring
      rw [hSub] at h; exact h.symm
    rw [hξ (t + τ), hξ t, hξ (t - τ), hfPlus, hgPlus, hfMinus, hgMinus]; ring

/-- Pairwise distinctness of four real time points $t_1, t_2, t_3, t_4$. -/
def ArePairwiseDistinct4 (t₁ t₂ t₃ t₄ : ℝ) : Prop :=
  t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₁ ≠ t₄ ∧ t₂ ≠ t₃ ∧ t₂ ≠ t₄ ∧ t₃ ≠ t₄

theorem arePairwiseDistinct4_def (t₁ t₂ t₃ t₄ : ℝ) :
    ArePairwiseDistinct4 t₁ t₂ t₃ t₄ =
      (t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₁ ≠ t₄ ∧ t₂ ≠ t₃ ∧ t₂ ≠ t₄ ∧ t₃ ≠ t₄) := by rfl

@[simp, grind =]
theorem arePairwiseDistinct4_iff (t₁ t₂ t₃ t₄ : ℝ) :
    ArePairwiseDistinct4 t₁ t₂ t₃ t₄ ↔
      t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₁ ≠ t₄ ∧ t₂ ≠ t₃ ∧ t₂ ≠ t₄ ∧ t₃ ≠ t₄ := by rfl

/-- Time-scale homogeneity characterization on pairwise distinct points: a time-transformation
coefficient $\xi : \mathbb{R} \to \mathbb{R}$ satisfies $\xi(t_1) - \xi(t_2) - \gamma(\xi(t_3) -
\xi(t_4)) = 0$ for all pairwise distinct $t_1, t_2, t_3, t_4 \in \mathbb{R}$ and constants $\gamma$
with $t_1 - t_2 = \gamma(t_3 - t_4)$ if and only if $\xi(t) = \alpha t + \beta$ for some constants
$\alpha, \beta \in \mathbb{R}$. -/
theorem xi_preserves_time_ratio_pairwise_distinct_iff_affine (ξ : ℝ → ℝ) :
    (∀ t₁ t₂ t₃ t₄ γ : ℝ, ArePairwiseDistinct4 t₁ t₂ t₃ t₄ →
        t₁ - t₂ = γ * (t₃ - t₄) → ξ t₁ - ξ t₂ - γ * (ξ t₃ - ξ t₄) = 0) ↔
      ∃ α β : ℝ, ∀ t : ℝ, ξ t = α * t + β := by
  constructor
  · intro hRatio
    let α : ℝ := ξ 3 - ξ 2
    let β : ℝ := ξ 0
    have hoff : ∀ t : ℝ, t ≠ 0 → t ≠ 2 → t ≠ 3 → ξ t = α * t + β := fun t ht0 ht2 ht3 ↦ by
      have hdist : ArePairwiseDistinct4 t 0 2 3 :=
        ⟨ht0, ht2, ht3, by norm_num, by norm_num, by norm_num⟩
      have hspec := hRatio t 0 2 3 (-t) hdist (by ring)
      dsimp [α, β]; linarith
    have h4 : ξ 4 = α * 4 + β := hoff 4 (by norm_num) (by norm_num) (by norm_num)
    have h5 : ξ 5 = α * 5 + β := hoff 5 (by norm_num) (by norm_num) (by norm_num)
    have h2 : ξ 2 = α * 2 + β := by
      have hdist : ArePairwiseDistinct4 2 0 4 5 := by simp [ArePairwiseDistinct4]
      have hspec := hRatio 2 0 4 5 (-2) hdist (by norm_num)
      rw [h4, h5] at hspec; dsimp [β] at hspec ⊢; linarith
    have h3 : ξ 3 = α * 3 + β := by dsimp [α] at h2 ⊢; linarith
    refine ⟨α, β, fun t ↦ ?_⟩
    by_cases ht0 : t = 0
    · subst ht0; dsimp [β]; ring
    · by_cases ht2 : t = 2
      · subst ht2; exact h2
      · by_cases ht3 : t = 3
        · subst ht3; exact h3
        · exact hoff t ht0 ht2 ht3
  · rintro ⟨α, β, hξ⟩ t₁ t₂ t₃ t₄ γ _ hRel
    rw [hξ t₁, hξ t₂, hξ t₃, hξ t₄]
    linear_combination α * hRel

/-- Unrestricted form of `xi_preserves_time_ratio_pairwise_distinct_iff_affine` for arbitrary
quadruples $t_1, t_2, t_3, t_4 \in \mathbb{R}$. -/
theorem xi_preserves_time_ratio_iff_affine (ξ : ℝ → ℝ) :
    (∀ t₁ t₂ t₃ t₄ γ : ℝ,
        t₁ - t₂ = γ * (t₃ - t₄) → ξ t₁ - ξ t₂ - γ * (ξ t₃ - ξ t₄) = 0) ↔
      ∃ α β : ℝ, ∀ t : ℝ, ξ t = α * t + β := by
  constructor
  · intro hRatio
    exact (xi_preserves_time_ratio_pairwise_distinct_iff_affine ξ).mp
      fun t₁ t₂ t₃ t₄ γ _ hRel ↦ hRatio t₁ t₂ t₃ t₄ γ hRel
  · rintro ⟨α, β, hξ⟩ t₁ t₂ t₃ t₄ γ hRel
    rw [hξ t₁, hξ t₂, hξ t₃, hξ t₄]
    linear_combination α * hRel

end Papers.arxiv_2510_25391
end

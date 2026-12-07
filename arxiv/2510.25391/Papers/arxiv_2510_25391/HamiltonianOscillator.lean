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

public import Papers.arxiv_2510_25391.HamiltonianNoether
public import Papers.arxiv_2510_25391.LagrangianOscillator
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Example: The Hamiltonian Delay Oscillator, Symmetries, and First Integrals

Formalizes the first half of Subsection 6.7 of Dorodnitsyn, Kozlov,
and Meleshko (`arXiv:2510.25391v3`), under standard Lean axioms. Non-conservation proofs for
$X_3, X_4, X_5$ and recursive Cauchy integration continue in
`Papers.arxiv-2510.25391.HamiltonianOscillatorIntegration`.

## Main declarations

* Oscillator Hamiltonian, Legendre duality, and canonical system `(6.43)`: `hamOscHamiltonian`,
  `hamOscHamiltonian_eq_quadDelayHamiltonian`, `hamOscHamiltonian_eq_delayLegendreHamiltonian`,
  `hamOsc_legendre_momentum_iff`, `IsHamOscCanonicalSolution`,
  `isDelayCanonicalHamSolution_hamOscHamiltonian_iff`,
  `isLagOscElsgoltsSolution_of_isHamOscCanonicalSolution`,
  `isHamOscCanonicalSolution_iff_isLagOscElsgoltsSolution`, `isHamOscCanonicalSolution_sin_cos`.
* Symmetry operators $X_1..X_5$, prolonged and finite invariance, and $X_5$ non-Lagrangian proof:
  `hamOscXi1`–`hamOscNu5`, `hamOsc_X1_eq_invariance`–`hamOsc_X5_eq_invariance`,
  `hamOsc_X1_group_invariance`–`hamOsc_X5_group_invariance`,
  `hamOsc_X5_not_lagrangian_point_symmetry`.
* Symmetries $X_1$ and $X_2$: divergence invariance, Noether currents $C_1, C_2$, and differential
  first integrals $I_1, I_2$ (`hamOscI1`, `hamOscI2`,
  `isHamDifferentialFirstIntegral_hamOscI1Jet`, `isHamDifferentialFirstIntegral_hamOscI2Jet`).

## Source correspondence

* Subsection 6.7:
  `hamOscHamiltonian` through `isHamDifferentialFirstIntegral_hamOscI2Jet`.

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

/-! ### Delay Oscillator Hamiltonian, Legendre Transform, and Canonical System -/

/-- Delay oscillator Hamiltonian $H = p p^- + q q^-$. -/
def hamOscHamiltonian : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ q qm p pm ↦ p * pm + q * qm
theorem hamOscHamiltonian_def :
    hamOscHamiltonian = fun _ _ q qm p pm ↦ p * pm + q * qm := by rfl
@[simp, grind =] theorem hamOscHamiltonian_apply (t tm q qm p pm : ℝ) :
    hamOscHamiltonian t tm q qm p pm = p * pm + q * qm := by rfl
@[simp, grind =] theorem evalHam_hamOscHamiltonian (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    evalHam τ hamOscHamiltonian q p t = p t * p (t - τ) + q t * q (t - τ) := by
  rw [evalHam_def, hamOscHamiltonian_apply]
theorem hamTilde_hamOscHamiltonian (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamTilde τ 1 0 0 1 hamOscHamiltonian q p t =
      p (t - τ) * deriv q t + p t * deriv q (t - τ) - p t * p (t - τ) - q t * q (t - τ) := by
  rw [hamTilde_def, evalHam_hamOscHamiltonian]; ring
theorem contDiff_uncurry6_hamOscHamiltonian {n : WithTop ℕ∞} :
    ContDiff ℝ n (uncurry6 hamOscHamiltonian) :=
  ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 4).mul (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 5)).add
    ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 2).mul (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 3))

@[simp] theorem hamPartialT_hamOscHamiltonian (t tm q qm p pm : ℝ) :
    hamPartialT hamOscHamiltonian t tm q qm p pm = 0 := by
  rw [hamPartialT_def]; exact deriv_const t (p * pm + q * qm)
@[simp] theorem hamPartialTMinus_hamOscHamiltonian (t tm q qm p pm : ℝ) :
    hamPartialTMinus hamOscHamiltonian t tm q qm p pm = 0 := by
  rw [hamPartialTMinus_def]; exact deriv_const tm (p * pm + q * qm)
@[simp] theorem hamPartialQ_hamOscHamiltonian (t tm q qm p pm : ℝ) :
    hamPartialQ hamOscHamiltonian t tm q qm p pm = qm := by
  have hd : HasDerivAt (fun s ↦ p * pm + s * qm) (0 + 1 * qm) q :=
    (hasDerivAt_const q (p * pm)).add ((hasDerivAt_id q).mul_const qm)
  rw [hamPartialQ_def, hamOscHamiltonian_def, hd.deriv]; ring
@[simp] theorem hamPartialQMinus_hamOscHamiltonian (t tm q qm p pm : ℝ) :
    hamPartialQMinus hamOscHamiltonian t tm q qm p pm = q := by
  have hd : HasDerivAt (fun s ↦ p * pm + q * s) (0 + q * 1) qm :=
    (hasDerivAt_const qm (p * pm)).add ((hasDerivAt_id qm).const_mul q)
  rw [hamPartialQMinus_def, hamOscHamiltonian_def, hd.deriv]; ring
@[simp] theorem hamPartialP_hamOscHamiltonian (t tm q qm p pm : ℝ) :
    hamPartialP hamOscHamiltonian t tm q qm p pm = pm := by
  have hd : HasDerivAt (fun s ↦ s * pm + q * qm) (1 * pm + 0) p :=
    ((hasDerivAt_id p).mul_const pm).add (hasDerivAt_const p (q * qm))
  rw [hamPartialP_def, hamOscHamiltonian_def, hd.deriv]; ring
@[simp] theorem hamPartialPMinus_hamOscHamiltonian (t tm q qm p pm : ℝ) :
    hamPartialPMinus hamOscHamiltonian t tm q qm p pm = p := by
  have hd : HasDerivAt (fun s ↦ p * s + q * qm) (p * 1 + 0) pm :=
    ((hasDerivAt_id pm).const_mul p).add (hasDerivAt_const pm (q * qm))
  rw [hamPartialPMinus_def, hamOscHamiltonian_def, hd.deriv]; ring

theorem lagOscLagrangian_eq_quadDelayLagrangian :
    lagOscLagrangian = quadDelayLagrangian 0 1 0 (fun q qm ↦ q * qm) := by
  ext t tm q qm dq dqm; simp [lagOscLagrangian_apply, quadDelayLagrangian_apply]
theorem hamOscHamiltonian_eq_quadDelayHamiltonian :
    hamOscHamiltonian = quadDelayHamiltonian 0 1 0 1 (fun q qm ↦ q * qm) := by
  ext t tm q qm p pm; simp [hamOscHamiltonian_apply, quadDelayHamiltonian_apply]
theorem hamOscHamiltonian_eq_delayLegendreHamiltonian (t tm q qm p pm : ℝ) :
    delayLegendreHamiltonian 1 0 0 1 lagOscLagrangian
        (fun _ _ _ _ p' _ ↦ p') (fun _ _ _ _ _ pm' ↦ pm') t tm q qm p pm =
      hamOscHamiltonian t tm q qm p pm := by
  rw [delayLegendreHamiltonian_def, lagOscLagrangian_apply, hamOscHamiltonian_apply]; ring
theorem hamOsc_legendre_momentum_iff (t tm q qm dq dqm p pm : ℝ) :
    (1 * pm + 0 * p = lagPartialDu lagOscLagrangian t tm q qm dq dqm ∧
      0 * pm + 1 * p = lagPartialDuMinus lagOscLagrangian t tm q qm dq dqm) ↔
      (p = dq ∧ pm = dqm) := by
  rw [lagPartialDu_lagOscLagrangian, lagPartialDuMinus_lagOscLagrangian]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

@[simp] theorem hamVarP_hamOscHamiltonian (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamVarP τ 1 0 0 1 hamOscHamiltonian q p t =
      deriv q (t + τ) + deriv q (t - τ) - (p (t + τ) + p (t - τ)) := by
  rw [hamVarP_def, evalHam_add_delay, evalHam_def]; simp; ring
@[simp] theorem hamVarQ_hamOscHamiltonian (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamVarQ τ 1 0 0 1 hamOscHamiltonian q p t =
      -(deriv p (t + τ) + deriv p (t - τ) + q (t + τ) + q (t - τ)) := by
  rw [hamVarQ_def, evalHam_add_delay, evalHam_def]; simp; ring

/-- Pointwise canonical Hamiltonian system `(6.43)`:
$\dot{q}^+ + \dot{q}^- = p^+ + p^-$, $\dot{p}^+ + \dot{p}^- = -q^+ - q^-$. -/
def IsHamOscCanonicalSolution (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv q (t + τ) + deriv q (t - τ) = p (t + τ) + p (t - τ) ∧
    deriv p (t + τ) + deriv p (t - τ) = -q (t + τ) - q (t - τ)
@[simp, grind =] theorem isHamOscCanonicalSolution_iff (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    IsHamOscCanonicalSolution τ q p t ↔
      deriv q (t + τ) + deriv q (t - τ) = p (t + τ) + p (t - τ) ∧
        deriv p (t + τ) + deriv p (t - τ) = -q (t + τ) - q (t - τ) := by rfl

theorem isDelayCanonicalHamSolution_hamOscHamiltonian_iff (τ : ℝ) (q p : ℝ → ℝ) :
    IsDelayCanonicalHamSolution τ 1 0 0 1 hamOscHamiltonian q p ↔
      ∀ t : ℝ, IsHamOscCanonicalSolution τ q p t := by
  rw [isDelayCanonicalHamSolution_iff]
  refine forall_congr' fun t ↦ ?_
  rw [hamVarP_hamOscHamiltonian, hamVarQ_hamOscHamiltonian, isHamOscCanonicalSolution_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Any globally canonical solution $(q, p)$ of `(6.43)` whose shifts are differentiable gives an
Elsgolts solution `IsLagOscElsgoltsSolution τ q t`. -/
theorem isLagOscElsgoltsSolution_of_isHamOscCanonicalSolution {τ : ℝ} {q p : ℝ → ℝ} {t : ℝ}
    (hSol : ∀ s : ℝ, IsHamOscCanonicalSolution τ q p s)
    (hdqp : DifferentiableAt ℝ (deriv q) (t + τ)) (hdqm : DifferentiableAt ℝ (deriv q) (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hpm : DifferentiableAt ℝ p (t - τ)) :
    IsLagOscElsgoltsSolution τ q t := by
  have hdq : HasDerivAt (fun s ↦ deriv q (s + τ) + deriv q (s - τ))
      (deriv (deriv q) (t + τ) + deriv (deriv q) (t - τ)) t :=
    (hasDerivAt_add_delay hdqp.hasDerivAt).add (hasDerivAt_sub_delay hdqm.hasDerivAt)
  have hp : HasDerivAt (fun s ↦ p (s + τ) + p (s - τ)) (deriv p (t + τ) + deriv p (t - τ)) t :=
    (hasDerivAt_add_delay hpp.hasDerivAt).add (hasDerivAt_sub_delay hpm.hasDerivAt)
  have heq : (fun s ↦ deriv q (s + τ) + deriv q (s - τ)) = fun s ↦ p (s + τ) + p (s - τ) :=
    funext fun s ↦ (hSol s).1
  have hd : deriv (deriv q) (t + τ) + deriv (deriv q) (t - τ) =
      deriv p (t + τ) + deriv p (t - τ) :=
    hdq.deriv.symm.trans (by rw [heq]; exact hp.deriv)
  have h2 := (hSol t).2
  rw [isLagOscElsgoltsSolution_iff]; linarith

/-- Equivalence between `(6.43)` and the Elsgolts equation `(6.39)` when $p = \dot{q}$. -/
theorem isHamOscCanonicalSolution_iff_isLagOscElsgoltsSolution {τ : ℝ} {q p : ℝ → ℝ}
    (hp : ∀ s : ℝ, p s = deriv q s) (hdq : Differentiable ℝ (deriv q)) :
    (∀ t : ℝ, IsHamOscCanonicalSolution τ q p t) ↔
      (∀ t : ℝ, IsLagOscElsgoltsSolution τ q t) := by
  have h1 := isDelayCanonicalHamSolution_quadDelayHamiltonian_iff τ 0 1 0 1
    (fun q' qm' ↦ q' * qm') q p one_ne_zero one_ne_zero
    ((differentiable_apply 0).mul (differentiable_apply 1)) hdq
  simp only [zero_mul, div_one, one_mul, ← lagOscLagrangian_eq_quadDelayLagrangian,
    ← hamOscHamiltonian_eq_quadDelayHamiltonian,
    isDelayCanonicalHamSolution_hamOscHamiltonian_iff] at h1
  have hL : (∀ t, elsgoltsOperator τ lagOscLagrangian q t = 0) ↔
      ∀ t, IsLagOscElsgoltsSolution τ q t :=
    forall_congr' fun t ↦ elsgoltsOperator_eq_zero_iff_isLagOscElsgoltsSolution τ q t
      (hdq (t - τ)) (hdq (t + τ))
  exact ⟨fun h ↦ hL.mp (h1.mp ⟨h, hp⟩).1, fun h ↦ (h1.mpr ⟨hL.mpr h, hp⟩).1⟩

/-- $(\sin, \cos)$ is a global solution of `(6.43)` for every delay $\tau \in \mathbb{R}$. -/
theorem isHamOscCanonicalSolution_sin_cos (τ t : ℝ) :
    IsHamOscCanonicalSolution τ Real.sin Real.cos t := by
  rw [isHamOscCanonicalSolution_iff, Real.deriv_sin, Real.deriv_cos']
  exact ⟨rfl, by ring⟩
theorem isDelayCanonicalHamSolution_hamOscHamiltonian_sin_cos (τ : ℝ) :
    IsDelayCanonicalHamSolution τ 1 0 0 1 hamOscHamiltonian Real.sin Real.cos :=
  (isDelayCanonicalHamSolution_hamOscHamiltonian_iff τ Real.sin Real.cos).mpr
    (isHamOscCanonicalSolution_sin_cos τ)

/-! ### Symmetry Operators $X_1..X_5$, Invariance of `(6.43)`, and Non-Lagrangian $X_5$ -/

/-- Time generator coefficient $\xi_1 = 0$ for symmetry $X_1$. -/
def hamOscXi1 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
/-- State generator coefficient $\eta_1 = \sin t$ for symmetry $X_1$. -/
noncomputable def hamOscEta1 : ℝ → ℝ → ℝ → ℝ := fun t _ _ ↦ Real.sin t
/-- Momentum generator coefficient $\nu_1 = \cos t$ for symmetry $X_1$. -/
noncomputable def hamOscNu1 : ℝ → ℝ → ℝ → ℝ := fun t _ _ ↦ Real.cos t
/-- Time generator coefficient $\xi_2 = 0$ for symmetry $X_2$. -/
def hamOscXi2 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
/-- State generator coefficient $\eta_2 = \cos t$ for symmetry $X_2$. -/
noncomputable def hamOscEta2 : ℝ → ℝ → ℝ → ℝ := fun t _ _ ↦ Real.cos t
/-- Momentum generator coefficient $\nu_2 = -\sin t$ for symmetry $X_2$. -/
noncomputable def hamOscNu2 : ℝ → ℝ → ℝ → ℝ := fun t _ _ ↦ -Real.sin t
/-- Time generator coefficient $\xi_3 = 1$ for time-translation symmetry $X_3 = \partial_t$. -/
def hamOscXi3 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
/-- State generator coefficient $\eta_3 = 0$ for symmetry $X_3$. -/
def hamOscEta3 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
/-- Momentum generator coefficient $\nu_3 = 0$ for symmetry $X_3$. -/
def hamOscNu3 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
/-- Time generator coefficient $\xi_4 = 0$ for scaling symmetry $X_4$. -/
def hamOscXi4 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
/-- State generator coefficient $\eta_4 = q$ for scaling symmetry $X_4$. -/
def hamOscEta4 : ℝ → ℝ → ℝ → ℝ := fun _ q _ ↦ q
/-- Momentum generator coefficient $\nu_4 = p$ for scaling symmetry $X_4$. -/
def hamOscNu4 : ℝ → ℝ → ℝ → ℝ := fun _ _ p ↦ p
/-- Time generator coefficient $\xi_5 = 0$ for symplectic rotation symmetry $X_5$. -/
def hamOscXi5 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
/-- State generator coefficient $\eta_5 = p$ for symmetry $X_5$. -/
def hamOscEta5 : ℝ → ℝ → ℝ → ℝ := fun _ _ p ↦ p
/-- Momentum generator coefficient $\nu_5 = -q$ for symmetry $X_5$. -/
def hamOscNu5 : ℝ → ℝ → ℝ → ℝ := fun _ q _ ↦ -q
@[simp] theorem hamOscXi1_apply (t q p : ℝ) : hamOscXi1 t q p = 0 := by rfl
@[simp] theorem hamOscEta1_apply (t q p : ℝ) : hamOscEta1 t q p = Real.sin t := by rfl
@[simp] theorem hamOscNu1_apply (t q p : ℝ) : hamOscNu1 t q p = Real.cos t := by rfl
@[simp] theorem hamOscXi2_apply (t q p : ℝ) : hamOscXi2 t q p = 0 := by rfl
@[simp] theorem hamOscEta2_apply (t q p : ℝ) : hamOscEta2 t q p = Real.cos t := by rfl
@[simp] theorem hamOscNu2_apply (t q p : ℝ) : hamOscNu2 t q p = -Real.sin t := by rfl
@[simp] theorem hamOscXi3_apply (t q p : ℝ) : hamOscXi3 t q p = 1 := by rfl
@[simp] theorem hamOscEta3_apply (t q p : ℝ) : hamOscEta3 t q p = 0 := by rfl
@[simp] theorem hamOscNu3_apply (t q p : ℝ) : hamOscNu3 t q p = 0 := by rfl
@[simp] theorem hamOscXi4_apply (t q p : ℝ) : hamOscXi4 t q p = 0 := by rfl
@[simp] theorem hamOscEta4_apply (t q p : ℝ) : hamOscEta4 t q p = q := by rfl
@[simp] theorem hamOscNu4_apply (t q p : ℝ) : hamOscNu4 t q p = p := by rfl
@[simp] theorem hamOscXi5_apply (t q p : ℝ) : hamOscXi5 t q p = 0 := by rfl
@[simp] theorem hamOscEta5_apply (t q p : ℝ) : hamOscEta5 t q p = p := by rfl
@[simp] theorem hamOscNu5_apply (t q p : ℝ) : hamOscNu5 t q p = -q := by rfl

theorem hamOsc_X1_eq_invariance (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamZetaEta hamOscXi1 hamOscEta1 q p (t + τ) + hamZetaEta hamOscXi1 hamOscEta1 q p (t - τ) -
        (hamNu hamOscNu1 q p (t + τ) + hamNu hamOscNu1 q p (t - τ)) = 0 ∧
      hamZetaNu hamOscXi1 hamOscNu1 q p (t + τ) + hamZetaNu hamOscXi1 hamOscNu1 q p (t - τ) +
        (hamEta hamOscEta1 q p (t + τ) + hamEta hamOscEta1 q p (t - τ)) = 0 := by
  have he : hamEta hamOscEta1 q p = Real.sin := by ext _; simp
  have hn : hamNu hamOscNu1 q p = Real.cos := by ext _; simp
  have hx : hamXi hamOscXi1 q p = fun _ ↦ 0 := by ext _; simp
  simp only [hamZetaEta_def, hamZetaNu_def, he, hn, hx, deriv_const, Real.deriv_sin,
    Real.deriv_cos']
  constructor <;> ring
theorem hamOsc_X2_eq_invariance (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamZetaEta hamOscXi2 hamOscEta2 q p (t + τ) + hamZetaEta hamOscXi2 hamOscEta2 q p (t - τ) -
        (hamNu hamOscNu2 q p (t + τ) + hamNu hamOscNu2 q p (t - τ)) = 0 ∧
      hamZetaNu hamOscXi2 hamOscNu2 q p (t + τ) + hamZetaNu hamOscXi2 hamOscNu2 q p (t - τ) +
        (hamEta hamOscEta2 q p (t + τ) + hamEta hamOscEta2 q p (t - τ)) = 0 := by
  have he : hamEta hamOscEta2 q p = Real.cos := by ext _; simp
  have hn : hamNu hamOscNu2 q p = fun s ↦ -Real.sin s := by ext _; simp
  have hx : hamXi hamOscXi2 q p = fun _ ↦ 0 := by ext _; simp
  have hdn : deriv (fun s : ℝ ↦ -Real.sin s) = fun s ↦ -Real.cos s :=
    funext fun s ↦ (Real.hasDerivAt_sin s).neg.deriv
  simp only [hamZetaEta_def, hamZetaNu_def, he, hn, hx, deriv_const, Real.deriv_cos', hdn]
  constructor <;> ring
theorem hamOsc_X3_eq_invariance (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamZetaEta hamOscXi3 hamOscEta3 q p (t + τ) + hamZetaEta hamOscXi3 hamOscEta3 q p (t - τ) -
        (hamNu hamOscNu3 q p (t + τ) + hamNu hamOscNu3 q p (t - τ)) = 0 ∧
      hamZetaNu hamOscXi3 hamOscNu3 q p (t + τ) + hamZetaNu hamOscXi3 hamOscNu3 q p (t - τ) +
        (hamEta hamOscEta3 q p (t + τ) + hamEta hamOscEta3 q p (t - τ)) = 0 := by
  have he : hamEta hamOscEta3 q p = fun _ ↦ 0 := by ext _; simp
  have hn : hamNu hamOscNu3 q p = fun _ ↦ 0 := by ext _; simp
  have hx : hamXi hamOscXi3 q p = fun _ ↦ 1 := by ext _; simp
  simp only [hamZetaEta_def, hamZetaNu_def, he, hn, hx, deriv_const]; norm_num
theorem hamOsc_X4_eq_invariance (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hSol : IsHamOscCanonicalSolution τ q p t) :
    hamZetaEta hamOscXi4 hamOscEta4 q p (t + τ) + hamZetaEta hamOscXi4 hamOscEta4 q p (t - τ) -
        (hamNu hamOscNu4 q p (t + τ) + hamNu hamOscNu4 q p (t - τ)) = 0 ∧
      hamZetaNu hamOscXi4 hamOscNu4 q p (t + τ) + hamZetaNu hamOscXi4 hamOscNu4 q p (t - τ) +
        (hamEta hamOscEta4 q p (t + τ) + hamEta hamOscEta4 q p (t - τ)) = 0 := by
  have he : hamEta hamOscEta4 q p = q := by ext _; simp
  have hn : hamNu hamOscNu4 q p = p := by ext _; simp
  have hx : hamXi hamOscXi4 q p = fun _ ↦ 0 := by ext _; simp
  simp only [hamZetaEta_def, hamZetaNu_def, he, hn, hx, deriv_const]
  rw [isHamOscCanonicalSolution_iff] at hSol; exact ⟨by linarith [hSol.1], by linarith [hSol.2]⟩
theorem hamOsc_X5_eq_invariance (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hSol : IsHamOscCanonicalSolution τ q p t) :
    hamZetaEta hamOscXi5 hamOscEta5 q p (t + τ) + hamZetaEta hamOscXi5 hamOscEta5 q p (t - τ) -
        (hamNu hamOscNu5 q p (t + τ) + hamNu hamOscNu5 q p (t - τ)) = 0 ∧
      hamZetaNu hamOscXi5 hamOscNu5 q p (t + τ) + hamZetaNu hamOscXi5 hamOscNu5 q p (t - τ) +
        (hamEta hamOscEta5 q p (t + τ) + hamEta hamOscEta5 q p (t - τ)) = 0 := by
  have he : hamEta hamOscEta5 q p = p := by ext _; simp
  have hn : hamNu hamOscNu5 q p = fun s ↦ -q s := by ext _; simp
  have hx : hamXi hamOscXi5 q p = fun _ ↦ 0 := by ext _; simp
  have hdn : deriv (fun s ↦ -q s) = fun s ↦ -deriv q s := funext fun s ↦ deriv.neg
  simp only [hamZetaEta_def, hamZetaNu_def, he, hn, hx, deriv_const, hdn]
  rw [isHamOscCanonicalSolution_iff] at hSol; exact ⟨by linarith [hSol.2], by linarith [hSol.1]⟩

theorem hamOsc_X1_group_invariance {τ a : ℝ} {q p : ℝ → ℝ}
    (hq : Differentiable ℝ q) (hp : Differentiable ℝ p)
    (hSol : ∀ t, IsHamOscCanonicalSolution τ q p t) (t : ℝ) :
    IsHamOscCanonicalSolution τ (fun s ↦ q s + a * Real.sin s)
      (fun s ↦ p s + a * Real.cos s) t := by
  have hdq (s) : deriv (fun r ↦ q r + a * Real.sin r) s = deriv q s + a * Real.cos s :=
    ((hq s).hasDerivAt.fun_add ((Real.hasDerivAt_sin s).const_mul a)).deriv
  have hdp (s) : deriv (fun r ↦ p r + a * Real.cos r) s = deriv p s - a * Real.sin s := by
    have h := ((hp s).hasDerivAt.fun_add ((Real.hasDerivAt_cos s).const_mul a)).deriv
    rw [h]; ring
  rw [isHamOscCanonicalSolution_iff, hdq, hdq, hdp, hdp]
  exact ⟨by linarith [(hSol t).1], by linarith [(hSol t).2]⟩
theorem hamOsc_X2_group_invariance {τ a : ℝ} {q p : ℝ → ℝ}
    (hq : Differentiable ℝ q) (hp : Differentiable ℝ p)
    (hSol : ∀ t, IsHamOscCanonicalSolution τ q p t) (t : ℝ) :
    IsHamOscCanonicalSolution τ (fun s ↦ q s + a * Real.cos s)
      (fun s ↦ p s - a * Real.sin s) t := by
  have hdq (s) : deriv (fun r ↦ q r + a * Real.cos r) s = deriv q s - a * Real.sin s := by
    have h := ((hq s).hasDerivAt.fun_add ((Real.hasDerivAt_cos s).const_mul a)).deriv
    rw [h]; ring
  have hdp (s) : deriv (fun r ↦ p r - a * Real.sin r) s = deriv p s - a * Real.cos s :=
    ((hp s).hasDerivAt.fun_sub ((Real.hasDerivAt_sin s).const_mul a)).deriv
  rw [isHamOscCanonicalSolution_iff, hdq, hdq, hdp, hdp]
  exact ⟨by linarith [(hSol t).1], by linarith [(hSol t).2]⟩
theorem hamOsc_X3_group_invariance {τ a : ℝ} {q p : ℝ → ℝ}
    (hSol : ∀ t, IsHamOscCanonicalSolution τ q p t) (t : ℝ) :
    IsHamOscCanonicalSolution τ (fun s ↦ q (s - a)) (fun s ↦ p (s - a)) t := by
  have hdq (s) : deriv (fun r ↦ q (r - a)) s = deriv q (s - a) := deriv_comp_sub_const q a s
  have hdp (s) : deriv (fun r ↦ p (r - a)) s = deriv p (s - a) := deriv_comp_sub_const p a s
  have h := hSol (t - a)
  rw [isHamOscCanonicalSolution_iff, hdq, hdq, hdp, hdp]
  rw [isHamOscCanonicalSolution_iff] at h
  simpa only [show t + τ - a = t - a + τ by ring, show t - τ - a = t - a - τ by ring] using h
theorem hamOsc_X4_group_invariance {τ c : ℝ} {q p : ℝ → ℝ}
    (hSol : ∀ t, IsHamOscCanonicalSolution τ q p t) (t : ℝ) :
    IsHamOscCanonicalSolution τ (fun s ↦ c * q s) (fun s ↦ c * p s) t := by
  have hdq (s) : deriv (fun r ↦ c * q r) s = c * deriv q s := deriv_const_mul_field c
  have hdp (s) : deriv (fun r ↦ c * p r) s = c * deriv p s := deriv_const_mul_field c
  rw [isHamOscCanonicalSolution_iff, hdq, hdq, hdp, hdp]
  exact ⟨by linear_combination c * (hSol t).1, by linear_combination c * (hSol t).2⟩
theorem hamOsc_X5_group_invariance {τ a : ℝ} {q p : ℝ → ℝ}
    (hq : Differentiable ℝ q) (hp : Differentiable ℝ p)
    (hSol : ∀ t, IsHamOscCanonicalSolution τ q p t) (t : ℝ) :
    IsHamOscCanonicalSolution τ (fun s ↦ Real.cos a * q s + Real.sin a * p s)
      (fun s ↦ -Real.sin a * q s + Real.cos a * p s) t := by
  have hdq (s) : deriv (fun r ↦ Real.cos a * q r + Real.sin a * p r) s =
      Real.cos a * deriv q s + Real.sin a * deriv p s :=
    (((hq s).hasDerivAt.const_mul _).add ((hp s).hasDerivAt.const_mul _)).deriv
  have hdp (s) : deriv (fun r ↦ -Real.sin a * q r + Real.cos a * p r) s =
      -Real.sin a * deriv q s + Real.cos a * deriv p s :=
    (((hq s).hasDerivAt.const_mul _).add ((hp s).hasDerivAt.const_mul _)).deriv
  rw [isHamOscCanonicalSolution_iff, hdq, hdq, hdp, hdp]
  exact ⟨by linear_combination Real.cos a * (hSol t).1 + Real.sin a * (hSol t).2,
    by linear_combination -Real.sin a * (hSol t).1 + Real.cos a * (hSol t).2⟩

/-- Symmetry $X_5 = p\,\partial_q - q\,\partial_p$ has no Lagrangian Lie point counterpart because
$\eta_5 = p$ depends non-trivially on $p$. -/
theorem hamOsc_X5_not_lagrangian_point_symmetry :
    ¬ ∃ ηL : ℝ → ℝ → ℝ, ∀ t q p : ℝ, hamOscEta5 t q p = ηL t q := by
  rintro ⟨ηL, hηL⟩; have h0 := hηL 0 0 0; have h1 := hηL 0 0 1; simp at h0 h1; linarith

/-! ### Private Harmonic-Mode Helpers for $X_1$ and $X_2$ -/

private theorem harmonic_ham_div_invariance {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (b s) s)
    (hb : ∀ s, HasDerivAt b (-a s) s) {τ t : ℝ} {q p V : ℝ → ℝ}
    (hV : ∀ s, V s = b (s - τ) * q s + b s * q (s - τ))
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ)) :
    hamInvarianceLHS τ 1 0 0 1 hamOscHamiltonian (fun _ _ _ ↦ 0) (fun s _ _ ↦ a s)
      (fun s _ _ ↦ b s) q p t = deriv V t := by
  have hdV : HasDerivAt (fun s ↦ b (s - τ) * q s + b s * q (s - τ))
      ((-a (t - τ) * q t + b (t - τ) * deriv q t) +
        (-a t * q (t - τ) + b t * deriv q (t - τ))) t :=
    ((hasDerivAt_sub_delay (hb (t - τ))).mul hq.hasDerivAt).add
      ((hb t).mul (hasDerivAt_sub_delay hqm.hasDerivAt))
  rw [funext hV, hdV.deriv, hamInvarianceLHS_eq_expanded,
    show hamEta (fun s _ _ ↦ a s) q p = a from by ext _; simp,
    show hamXi (fun _ _ _ ↦ (0 : ℝ)) q p = fun _ ↦ 0 from by ext _; simp,
    deriv_const, (ha t).deriv, (ha (t - τ)).deriv]
  simp [evalHam_def]; ring

private theorem harmonic_ham_diffTerm {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (b s) s)
    (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian (fun _ _ _ ↦ 0) (fun s _ _ ↦ a s)
      (fun s _ _ ↦ b s) q p t = b (t - τ) * deriv q t - a (t - τ) * q t := by
  rw [hamNoetherDiffTerm_def,
    show hamEta (fun s _ _ ↦ a s) q p = a from by ext _; simp,
    show hamXi (fun _ _ _ ↦ (0 : ℝ)) q p = fun _ ↦ 0 from by ext _; simp,
    deriv_const, (ha (t - τ)).deriv]
  simp [evalHam_def]; ring

private theorem harmonic_ham_dd_relation {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (b s) s)
    (hb : ∀ s, HasDerivAt b (-a s) s) {τ t : ℝ} {q p C : ℝ → ℝ}
    (hC : ∀ s, C s = a s * (p (s + τ) + p (s - τ)) - b (s - τ) * q s - b s * q (s - τ))
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ)) (hSol : IsDelayCanonicalHamSolution τ 1 0 0 1
      hamOscHamiltonian q p) :
    deriv C t = shiftDiffOp τ (hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian (fun _ _ _ ↦ 0)
      (fun s _ _ ↦ a s) (fun s _ _ ↦ b s) q p) t := by
  let V : ℝ → ℝ := fun s ↦ b (s - τ) * q s + b s * q (s - τ)
  have hV : DifferentiableAt ℝ V t :=
    ((hasDerivAt_sub_delay (hb (t - τ))).differentiableAt.mul hq).add
      ((hb t).differentiableAt.mul (hasDerivAt_sub_delay hqm.hasDerivAt).differentiableAt)
  have hNoe := hamiltonian_noether_divergence_canonical_zero_xi τ 1 0 0 1 hamOscHamiltonian
    (fun s _ _ ↦ a s) (fun s _ _ ↦ b s) q p V (fun _ ↦ 0) t hpp hp hpm
    (by rw [hamEta_def]; exact (ha t).differentiableAt) hV
    (by rw [harmonic_ham_div_invariance ha hb (fun _ ↦ rfl) hq hqm]; ring) hSol
  have hEq : (fun s ↦ hamNoetherCurrent τ 1 0 0 1 hamOscHamiltonian (fun _ _ _ ↦ 0)
      (fun s _ _ ↦ a s) q p s - V s) = C := funext fun s ↦ by
    rw [hC, hamNoetherCurrent_zero_xi]; simp [V]; ring
  simpa only [hEq, sub_zero] using hNoe

private theorem harmonic_ham_shiftDiffOp_P {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (b s) s)
    (hb : ∀ s, HasDerivAt b (-a s) s) {τ t : ℝ} {q p Q : ℝ → ℝ}
    (hQ : ∀ s, Q s = b s * q (s + τ) - b (s - τ) * q s)
    (hq : DifferentiableAt ℝ q t) (hqp : DifferentiableAt ℝ q (t + τ)) :
    shiftDiffOp τ (hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian (fun _ _ _ ↦ 0)
      (fun s _ _ ↦ a s) (fun s _ _ ↦ b s) q p) t = deriv Q t := by
  have hd : HasDerivAt (fun s ↦ b s * q (s + τ) - b (s - τ) * q s)
      ((-a t * q (t + τ) + b t * deriv q (t + τ)) -
        (-a (t - τ) * q t + b (t - τ) * deriv q t)) t :=
    ((hb t).mul (hasDerivAt_add_delay hqp.hasDerivAt)).sub
      ((hasDerivAt_sub_delay (hb (t - τ))).mul hq.hasDerivAt)
  rw [funext hQ, hd.deriv, shiftDiffOp_apply, harmonic_ham_diffTerm ha, harmonic_ham_diffTerm ha,
    add_sub_cancel_right]; ring

private theorem harmonic_ham_I_deriv_eq {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (b s) s)
    (hb : ∀ s, HasDerivAt b (-a s) s) {τ t : ℝ} {q p J : ℝ → ℝ}
    (hJ : ∀ s, J s = a s * (p (s + τ) + p (s - τ)) - b s * (q (s + τ) + q (s - τ)))
    (hqp : DifferentiableAt ℝ q (t + τ)) (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hpm : DifferentiableAt ℝ p (t - τ)) :
    deriv J t = a t * (deriv p (t + τ) + deriv p (t - τ) + q (t + τ) + q (t - τ)) -
      b t * (deriv q (t + τ) + deriv q (t - τ) - (p (t + τ) + p (t - τ))) := by
  have hd : HasDerivAt (fun s ↦ a s * (p (s + τ) + p (s - τ)) - b s * (q (s + τ) + q (s - τ)))
      ((b t * (p (t + τ) + p (t - τ)) + a t * (deriv p (t + τ) + deriv p (t - τ))) -
        (-a t * (q (t + τ) + q (t - τ)) + b t * (deriv q (t + τ) + deriv q (t - τ)))) t :=
    ((ha t).mul ((hasDerivAt_add_delay hpp.hasDerivAt).add
      (hasDerivAt_sub_delay hpm.hasDerivAt))).sub
      ((hb t).mul ((hasDerivAt_add_delay hqp.hasDerivAt).add
        (hasDerivAt_sub_delay hqm.hasDerivAt)))
  rw [funext hJ, hd.deriv]; ring

private theorem harmonic_ham_I_via_noether {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (b s) s)
    (hb : ∀ s, HasDerivAt b (-a s) s) {τ t : ℝ} {q p J : ℝ → ℝ}
    (hJ : ∀ s, J s = a s * (p (s + τ) + p (s - τ)) - b s * (q (s + τ) + q (s - τ)))
    (hq : DifferentiableAt ℝ q t) (hqp : DifferentiableAt ℝ q (t + τ))
    (hqm : DifferentiableAt ℝ q (t - τ)) (hpp : DifferentiableAt ℝ p (t + τ))
    (hp : DifferentiableAt ℝ p t) (hpm : DifferentiableAt ℝ p (t - τ))
    (hSol : IsDelayCanonicalHamSolution τ 1 0 0 1 hamOscHamiltonian q p) : deriv J t = 0 := by
  let C := fun s ↦ a s * (p (s + τ) + p (s - τ)) - b (s - τ) * q s - b s * q (s - τ)
  let Q := fun s ↦ b s * q (s + τ) - b (s - τ) * q s
  have hC : DifferentiableAt ℝ C t :=
    (((ha t).differentiableAt.mul ((hasDerivAt_add_delay hpp.hasDerivAt).differentiableAt.add
      (hasDerivAt_sub_delay hpm.hasDerivAt).differentiableAt)).sub
      ((hasDerivAt_sub_delay (hb (t - τ))).differentiableAt.mul hq)).sub
      ((hb t).differentiableAt.mul (hasDerivAt_sub_delay hqm.hasDerivAt).differentiableAt)
  have hQ : DifferentiableAt ℝ Q t :=
    ((hb t).differentiableAt.mul (hasDerivAt_add_delay hqp.hasDerivAt).differentiableAt).sub
      ((hasDerivAt_sub_delay (hb (t - τ))).differentiableAt.mul hq)
  have hsub : HasDerivAt (fun s ↦ C s - Q s) (deriv C t - deriv Q t) t :=
    hC.hasDerivAt.sub hQ.hasDerivAt
  rw [show J = fun s ↦ C s - Q s from funext fun s ↦ by rw [hJ]; dsimp [C, Q]; ring, hsub.deriv,
    harmonic_ham_dd_relation ha hb (fun _ ↦ rfl) hq hqm hpp hp hpm hSol,
    harmonic_ham_shiftDiffOp_P ha hb (fun _ ↦ rfl) hq hqp, sub_self]

private theorem deriv_affine1 (c d e x : ℝ) : deriv (fun s ↦ c + d * (s + e)) x = d := by
  have hd : HasDerivAt (fun s ↦ c + d * (s + e)) (0 + d * (1 + 0)) x :=
    (hasDerivAt_const x c).add (((hasDerivAt_id x).add (hasDerivAt_const x e)).const_mul d)
  rw [hd.deriv]; ring
private theorem deriv_affine2 (c d e x : ℝ) : deriv (fun s ↦ c + d * (e + s)) x = d := by
  rw [show (fun s ↦ c + d * (e + s)) = fun s ↦ c + d * (s + e) from funext fun _ ↦ by ring]
  exact deriv_affine1 c d e x

private theorem harmonic_ham_isHamDifferentialFirstIntegral {a b : ℝ → ℝ}
    (ha : ∀ s, HasDerivAt a (b s) s) (hb : ∀ s, HasDerivAt b (-a s) s) (τ : ℝ)
    {J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hJ : J = fun _ t _ qp _ qm pp _ pm ↦ a t * (pp + pm) - b t * (qp + qm)) :
    IsHamDifferentialFirstIntegral τ 1 0 0 1 hamOscHamiltonian J := by
  rw [hJ, isHamDifferentialFirstIntegral_iff]; intro q p hSol t
  have hS := ((isDelayCanonicalHamSolution_hamOscHamiltonian_iff τ q p).mp hSol t)
  rw [isHamOscCanonicalSolution_iff] at hS
  have hp1 : deriv (fun s ↦ a s * (p (t + τ) + p (t - τ)) -
      b s * (q (t + τ) + q (t - τ))) t =
      b t * (p (t + τ) + p (t - τ)) + a t * (q (t + τ) + q (t - τ)) := by
    have h := ((ha t).mul_const (p (t + τ) + p (t - τ))).fun_sub
      ((hb t).mul_const (q (t + τ) + q (t - τ)))
    rw [h.deriv]; ring
  have hpqp : ∀ e x, deriv (fun s ↦ a t * (p (t + τ) + p (t - τ)) - b t * (s + e)) x = -b t :=
    fun e x ↦ by
      rw [funext fun s ↦ show a t * (p (t + τ) + p (t - τ)) - b t * (s + e) =
        a t * (p (t + τ) + p (t - τ)) + (-b t) * (s + e) by ring]
      exact deriv_affine1 _ _ _ _
  have hpqm : ∀ e x, deriv (fun s ↦ a t * (p (t + τ) + p (t - τ)) - b t * (e + s)) x = -b t :=
    fun e x ↦ by
      rw [funext fun s ↦ show a t * (p (t + τ) + p (t - τ)) - b t * (e + s) =
        a t * (p (t + τ) + p (t - τ)) + (-b t) * (e + s) by ring]
      exact deriv_affine2 _ _ _ _
  have hppp : ∀ e x, deriv (fun s ↦ a t * (s + e) - b t * (q (t + τ) + q (t - τ))) x = a t :=
    fun e x ↦ by
      rw [funext fun s ↦ show a t * (s + e) - b t * (q (t + τ) + q (t - τ)) =
        -(b t * (q (t + τ) + q (t - τ))) + a t * (s + e) by ring]
      exact deriv_affine1 _ _ _ _
  have hppm : ∀ e x, deriv (fun s ↦ a t * (e + s) - b t * (q (t + τ) + q (t - τ))) x = a t :=
    fun e x ↦ by
      rw [funext fun s ↦ show a t * (e + s) - b t * (q (t + τ) + q (t - τ)) =
        -(b t * (q (t + τ) + q (t - τ))) + a t * (e + s) by ring]
      exact deriv_affine2 _ _ _ _
  rw [evalTotalDerivHamFirstOrderJet_def, totalDerivHamFirstOrderJet_def]
  simp only [deriv_const, hp1, hpqp, hpqm, hppp, hppm]
  linear_combination -b t * hS.1 + a t * hS.2

private theorem hasDerivAt_neg_sin (s : ℝ) : HasDerivAt (fun r ↦ -Real.sin r) (-Real.cos s) s :=
  (Real.hasDerivAt_sin s).neg

/-! ### Symmetry $X_1$, Divergence Invariance, and First Integral $I_1$ -/

/-- Divergence jet $V_1 = \cos t^-\,q + \cos t\,q^-$ for $X_1$. -/
noncomputable def hamOscDivJet1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ t tm _ q qm _ _ _ ↦ Real.cos tm * q + Real.cos t * qm
@[simp, grind =] theorem hamOscDivJet1_apply (tp t tm qp q qm pp p pm : ℝ) :
    hamOscDivJet1 tp t tm qp q qm pp p pm = Real.cos tm * q + Real.cos t * qm := by rfl
theorem hamOsc_X1_divergence_invariance (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ)) :
    hamInvarianceLHS τ 1 0 0 1 hamOscHamiltonian hamOscXi1 hamOscEta1 hamOscNu1 q p t =
      deriv (evalHamFirstOrderJet τ q p hamOscDivJet1) t :=
  harmonic_ham_div_invariance Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ ↦ by simp) hq hqm
theorem isDivergenceInvariantDelayHamiltonian_hamOsc_X1 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ)) :
    IsDivergenceInvariantDelayHamiltonian τ 1 0 0 1 hamOscHamiltonian
      hamOscXi1 hamOscEta1 hamOscNu1 hamOscDivJet1 (fun _ _ _ _ _ _ _ _ _ _ ↦ 0) q p t := by
  rw [isDivergenceInvariantDelayHamiltonian_iff, hamOsc_X1_divergence_invariance τ q p t hq hqm]
  simp

/-- Continuous Noether current $C_1 - V_1$ for $X_1$. -/
noncomputable def hamOscC1 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sin t * (p (t + τ) + p (t - τ)) - Real.cos (t - τ) * q t - Real.cos t * q (t - τ)
theorem hamOscC1_def (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : hamOscC1 τ q p t =
    Real.sin t * (p (t + τ) + p (t - τ)) - Real.cos (t - τ) * q t - Real.cos t * q (t - τ) := by
  rfl
theorem hamOscC1_eq_noether_sub_div (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamOscC1 τ q p t = hamNoetherCurrent τ 1 0 0 1 hamOscHamiltonian hamOscXi1 hamOscEta1 q p t -
      evalHamFirstOrderJet τ q p hamOscDivJet1 t := by
  rw [hamOscC1_def, hamNoetherCurrent_def]; simp; ring
theorem hamNoetherDiffTerm_hamOsc_X1 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian hamOscXi1 hamOscEta1 hamOscNu1 q p t =
      Real.cos (t - τ) * deriv q t - Real.sin (t - τ) * q t :=
  harmonic_ham_diffTerm Real.hasDerivAt_sin τ q p t
theorem hamOsc_X1_dd_relation (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hSol : IsDelayCanonicalHamSolution τ 1 0 0 1 hamOscHamiltonian q p) :
    deriv (hamOscC1 τ q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian
        hamOscXi1 hamOscEta1 hamOscNu1 q p) t :=
  harmonic_ham_dd_relation Real.hasDerivAt_sin Real.hasDerivAt_cos
    (hamOscC1_def τ q p) hq hqm hpp hp hpm hSol
theorem hamOsc_X1_shiftDiffOp_P1 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqp : DifferentiableAt ℝ q (t + τ)) :
    shiftDiffOp τ (hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian
        hamOscXi1 hamOscEta1 hamOscNu1 q p) t =
      deriv (fun s ↦ Real.cos s * q (s + τ) - Real.cos (s - τ) * q s) t :=
  harmonic_ham_shiftDiffOp_P Real.hasDerivAt_sin Real.hasDerivAt_cos (fun _ ↦ rfl) hq hqp

/-- Differential first integral $I_1 = \sin t\,(p^+ + p^-) - \cos t\,(q^+ + q^-)$ along $(q, p)$. -/
noncomputable def hamOscI1 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sin t * (p (t + τ) + p (t - τ)) - Real.cos t * (q (t + τ) + q (t - τ))
theorem hamOscI1_def (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : hamOscI1 τ q p t =
    Real.sin t * (p (t + τ) + p (t - τ)) - Real.cos t * (q (t + τ) + q (t - τ)) := by rfl
/-- Nine-argument phase-space jet lift of $I_1$. -/
noncomputable def hamOscI1Jet : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ t _ qp _ qm pp _ pm ↦ Real.sin t * (pp + pm) - Real.cos t * (qp + qm)
@[simp, grind =] theorem hamOscI1Jet_apply (tp t tm qp q qm pp p pm : ℝ) :
    hamOscI1Jet tp t tm qp q qm pp p pm = Real.sin t * (pp + pm) - Real.cos t * (qp + qm) := by rfl
@[grind =] theorem evalHamFirstOrderJet_hamOscI1Jet (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    evalHamFirstOrderJet τ q p hamOscI1Jet t = hamOscI1 τ q p t := by
  rw [evalHamFirstOrderJet_def, hamOscI1Jet_apply, hamOscI1_def]
theorem differentiable_uncurry9_hamOscI1Jet : Differentiable ℝ (uncurry9 hamOscI1Jet) :=
  ((Real.differentiable_sin.comp (differentiable_apply 1)).mul
    ((differentiable_apply 6).add (differentiable_apply 8))).sub
    ((Real.differentiable_cos.comp (differentiable_apply 1)).mul
      ((differentiable_apply 3).add (differentiable_apply 5)))
theorem hamOscI1_deriv_eq (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hqp : DifferentiableAt ℝ q (t + τ)) (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hpm : DifferentiableAt ℝ p (t - τ)) :
    deriv (hamOscI1 τ q p) t =
      Real.sin t * (deriv p (t + τ) + deriv p (t - τ) + q (t + τ) + q (t - τ)) -
        Real.cos t * (deriv q (t + τ) + deriv q (t - τ) - (p (t + τ) + p (t - τ))) :=
  harmonic_ham_I_deriv_eq Real.hasDerivAt_sin Real.hasDerivAt_cos (hamOscI1_def τ q p)
    hqp hqm hpp hpm
theorem hamOscI1_deriv_eq_zero_via_noether (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqp : DifferentiableAt ℝ q (t + τ))
    (hqm : DifferentiableAt ℝ q (t - τ)) (hpp : DifferentiableAt ℝ p (t + τ))
    (hp : DifferentiableAt ℝ p t) (hpm : DifferentiableAt ℝ p (t - τ))
    (hSol : IsDelayCanonicalHamSolution τ 1 0 0 1 hamOscHamiltonian q p) :
    deriv (hamOscI1 τ q p) t = 0 :=
  harmonic_ham_I_via_noether Real.hasDerivAt_sin Real.hasDerivAt_cos (hamOscI1_def τ q p)
    hq hqp hqm hpp hp hpm hSol
theorem isHamDifferentialFirstIntegral_hamOscI1Jet (τ : ℝ) :
    IsHamDifferentialFirstIntegral τ 1 0 0 1 hamOscHamiltonian hamOscI1Jet :=
  harmonic_ham_isHamDifferentialFirstIntegral Real.hasDerivAt_sin Real.hasDerivAt_cos τ rfl

/-! ### Symmetry $X_2$, Divergence Invariance, and First Integral $I_2$ -/

/-- Divergence jet $V_2 = -\sin t^-\,q - \sin t\,q^-$ for $X_2$. -/
noncomputable def hamOscDivJet2 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ t tm _ q qm _ _ _ ↦ -Real.sin tm * q - Real.sin t * qm
@[simp, grind =] theorem hamOscDivJet2_apply (tp t tm qp q qm pp p pm : ℝ) :
    hamOscDivJet2 tp t tm qp q qm pp p pm = -Real.sin tm * q - Real.sin t * qm := by rfl
theorem hamOsc_X2_divergence_invariance (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ)) :
    hamInvarianceLHS τ 1 0 0 1 hamOscHamiltonian hamOscXi2 hamOscEta2 hamOscNu2 q p t =
      deriv (evalHamFirstOrderJet τ q p hamOscDivJet2) t :=
  harmonic_ham_div_invariance Real.hasDerivAt_cos hasDerivAt_neg_sin (fun _ ↦ by simp; ring) hq hqm
theorem isDivergenceInvariantDelayHamiltonian_hamOsc_X2 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ)) :
    IsDivergenceInvariantDelayHamiltonian τ 1 0 0 1 hamOscHamiltonian
      hamOscXi2 hamOscEta2 hamOscNu2 hamOscDivJet2 (fun _ _ _ _ _ _ _ _ _ _ ↦ 0) q p t := by
  rw [isDivergenceInvariantDelayHamiltonian_iff, hamOsc_X2_divergence_invariance τ q p t hq hqm]
  simp

/-- Continuous Noether current $C_2 - V_2$ for $X_2$. -/
noncomputable def hamOscC2 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos t * (p (t + τ) + p (t - τ)) + Real.sin (t - τ) * q t + Real.sin t * q (t - τ)
theorem hamOscC2_def (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : hamOscC2 τ q p t =
    Real.cos t * (p (t + τ) + p (t - τ)) + Real.sin (t - τ) * q t + Real.sin t * q (t - τ) := by
  rfl
theorem hamOscC2_eq_noether_sub_div (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamOscC2 τ q p t = hamNoetherCurrent τ 1 0 0 1 hamOscHamiltonian hamOscXi2 hamOscEta2 q p t -
      evalHamFirstOrderJet τ q p hamOscDivJet2 t := by
  rw [hamOscC2_def, hamNoetherCurrent_def]; simp; ring
theorem hamNoetherDiffTerm_hamOsc_X2 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian hamOscXi2 hamOscEta2 hamOscNu2 q p t =
      -Real.sin (t - τ) * deriv q t - Real.cos (t - τ) * q t := by
  have h := harmonic_ham_diffTerm Real.hasDerivAt_cos τ q p t
  change hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian hamOscXi2 hamOscEta2 hamOscNu2 q p t = _ at h
  linarith
theorem hamOsc_X2_dd_relation (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hpm : DifferentiableAt ℝ p (t - τ))
    (hSol : IsDelayCanonicalHamSolution τ 1 0 0 1 hamOscHamiltonian q p) :
    deriv (hamOscC2 τ q p) t =
      shiftDiffOp τ (hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian
        hamOscXi2 hamOscEta2 hamOscNu2 q p) t :=
  harmonic_ham_dd_relation Real.hasDerivAt_cos hasDerivAt_neg_sin
    (fun s ↦ by rw [hamOscC2_def]; ring) hq hqm hpp hp hpm hSol
theorem hamOsc_X2_shiftDiffOp_P2 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqp : DifferentiableAt ℝ q (t + τ)) :
    shiftDiffOp τ (hamNoetherDiffTerm τ 1 0 1 hamOscHamiltonian
        hamOscXi2 hamOscEta2 hamOscNu2 q p) t =
      deriv (fun s ↦ -Real.sin s * q (s + τ) + Real.sin (s - τ) * q s) t :=
  harmonic_ham_shiftDiffOp_P Real.hasDerivAt_cos hasDerivAt_neg_sin (fun _ ↦ by ring) hq hqp

/-- Differential first integral $I_2 = \cos t\,(p^+ + p^-) + \sin t\,(q^+ + q^-)$ along $(q, p)$. -/
noncomputable def hamOscI2 (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos t * (p (t + τ) + p (t - τ)) + Real.sin t * (q (t + τ) + q (t - τ))
theorem hamOscI2_def (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) : hamOscI2 τ q p t =
    Real.cos t * (p (t + τ) + p (t - τ)) + Real.sin t * (q (t + τ) + q (t - τ)) := by rfl
/-- Nine-argument phase-space jet lift of $I_2$. -/
noncomputable def hamOscI2Jet : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ t _ qp _ qm pp _ pm ↦ Real.cos t * (pp + pm) + Real.sin t * (qp + qm)
@[simp, grind =] theorem hamOscI2Jet_apply (tp t tm qp q qm pp p pm : ℝ) :
    hamOscI2Jet tp t tm qp q qm pp p pm = Real.cos t * (pp + pm) + Real.sin t * (qp + qm) := by rfl
@[grind =] theorem evalHamFirstOrderJet_hamOscI2Jet (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ) :
    evalHamFirstOrderJet τ q p hamOscI2Jet t = hamOscI2 τ q p t := by
  rw [evalHamFirstOrderJet_def, hamOscI2Jet_apply, hamOscI2_def]
theorem differentiable_uncurry9_hamOscI2Jet : Differentiable ℝ (uncurry9 hamOscI2Jet) :=
  ((Real.differentiable_cos.comp (differentiable_apply 1)).mul
    ((differentiable_apply 6).add (differentiable_apply 8))).add
    ((Real.differentiable_sin.comp (differentiable_apply 1)).mul
      ((differentiable_apply 3).add (differentiable_apply 5)))
theorem hamOscI2_deriv_eq (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hqp : DifferentiableAt ℝ q (t + τ)) (hqm : DifferentiableAt ℝ q (t - τ))
    (hpp : DifferentiableAt ℝ p (t + τ)) (hpm : DifferentiableAt ℝ p (t - τ)) :
    deriv (hamOscI2 τ q p) t =
      Real.cos t * (deriv p (t + τ) + deriv p (t - τ) + q (t + τ) + q (t - τ)) +
        Real.sin t * (deriv q (t + τ) + deriv q (t - τ) - (p (t + τ) + p (t - τ))) := by
  have h := harmonic_ham_I_deriv_eq Real.hasDerivAt_cos hasDerivAt_neg_sin (J := hamOscI2 τ q p)
    (fun s ↦ by rw [hamOscI2_def]; ring) hqp hqm hpp hpm
  linarith
theorem hamOscI2_deriv_eq_zero_via_noether (τ : ℝ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqp : DifferentiableAt ℝ q (t + τ))
    (hqm : DifferentiableAt ℝ q (t - τ)) (hpp : DifferentiableAt ℝ p (t + τ))
    (hp : DifferentiableAt ℝ p t) (hpm : DifferentiableAt ℝ p (t - τ))
    (hSol : IsDelayCanonicalHamSolution τ 1 0 0 1 hamOscHamiltonian q p) :
    deriv (hamOscI2 τ q p) t = 0 :=
  harmonic_ham_I_via_noether Real.hasDerivAt_cos hasDerivAt_neg_sin (J := hamOscI2 τ q p)
    (fun s ↦ by rw [hamOscI2_def]; ring) hq hqp hqm hpp hp hpm hSol
theorem isHamDifferentialFirstIntegral_hamOscI2Jet (τ : ℝ) :
    IsHamDifferentialFirstIntegral τ 1 0 0 1 hamOscHamiltonian hamOscI2Jet :=
  harmonic_ham_isHamDifferentialFirstIntegral Real.hasDerivAt_cos hasDerivAt_neg_sin τ
    (by ext; rw [hamOscI2Jet_apply]; ring)

end Papers.arxiv_2510_25391
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Juan Diego Draxl Giannoni,
   Boris Kramer, "Structure-preserving Lift & Learn: Scientific machine learning for nonlinear
   conservative partial differential equations", arXiv:2507.00301 (v2),
   https://arxiv.org/abs/2507.00301. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00301.Defs
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linter.Style

/-!
# Sine-Gordon and Exponential Nonlinear Wave FOM and ROM Models

Formalizes the 1D/2D sine-Gordon models, unbounded FOM energy error growth under unconstrained
standard Lift & Learn, and the 1D exponential nonlinear wave equation from `arXiv:2507.00301v2`.

## Main declarations
- Sine-Gordon: `sineGordonFOMEnergy_conserved`, `sineGordonLiftedEnergy_conserved`,
  `sineGordonLifted_pythagorean_invariant`, `sineGordonLifted_stays_on_manifold`,
  `IsSineGordonLiftedFOMTrajectoryOn.to_fom`, `sineGordonPerturbedEnergy_conserved`,
  `exists_unbounded_fomEnergyError_stdLift`, `periodic1DSineGordon_instantiation`,
  `periodic2DSineGordon_instantiation`.
- Exponential wave: `expWaveFOMEnergy_conserved`, `expWaveLiftedEnergy_conserved`,
  `expWaveLifted_stays_on_manifold`, `IsExpWaveLiftedFOMTrajectoryOn.to_fom`,
  `expWavePerturbedEnergy_conserved`, `dirichletExpWave_instantiation`.

## Source correspondence
- `main.tex` (`arXiv:2507.00301v2`): `sec:motivation`, `eq:sg_pde`,
  `eq:sg_cons`, `eq:sg_lifted` (lines 419–444); `sec:comp_numerical`, `eq:ll_sg` (lines 688–698);
  `sec:exp`, `eq:exp_wave` (lines 732–773); `sec:sg_2d`, `eq:sg_2d_pde` (lines 828–856).
-/

namespace Papers.arxiv_2507_00301

open Matrix
open scoped BigOperators Kronecker

public section

private lemma eq_of_hasDerivAt_zero_on (f : ℝ → ℝ) {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ τ ∈ s, HasDerivAt f 0 τ) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) : f t = f t₀ := by
  simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ (0 : ℝ)) (C := 0) (fun τ hτ ↦ (hf τ hτ).hasDerivWithinAt)
    (fun _ _ ↦ by simp) hs ht₀ ht

private lemma hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ v τ) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t :=
  (HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp hu) i).mul
    ((hasDerivAt_pi.mp hv) i)).congr_deriv (by simp [dotProduct, Finset.sum_add_distrib])

private lemma hasDerivAt_dotProduct_self {ι : Type*} [Fintype ι] {u : ℝ → ι → ℝ} {u' : ι → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) : HasDerivAt (fun τ ↦ u τ ⬝ᵥ u τ) (2 * (u t ⬝ᵥ u')) t :=
  (hasDerivAt_dotProduct hu hu).congr_deriv (by rw [dotProduct_comm u' (u t), two_mul])

private lemma hasDerivAt_quadForm_of_isSymm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {u : ℝ → ι → ℝ} {u' : ι → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ (M *ᵥ u τ)) (2 * ((M *ᵥ u t) ⬝ᵥ u')) t := by
  have hM_u : HasDerivAt (fun τ ↦ M *ᵥ u τ) (M *ᵥ u') t := hasDerivAt_pi.mpr fun i ↦
    HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pi.mp hu) j).const_mul (M i j)
  refine (hasDerivAt_dotProduct hu hM_u).congr_deriv ?_
  have hsym : u t ⬝ᵥ (M *ᵥ u') = (M *ᵥ u t) ⬝ᵥ u' := by
    rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, hM.eq, ← Matrix.mulVec_transpose, hM.eq]
  rw [dotProduct_comm u' (M *ᵥ u t), hsym, two_mul]

private lemma fomEnergy_conserved_aux {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    (g f : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (f x) x) {q p : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : ∀ τ ∈ s, HasDerivAt q (p τ) τ ∧ HasDerivAt p (D *ᵥ q τ - fun i ↦ f (q τ i)) τ)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    (1 / 2 : ℝ) * (p t ⬝ᵥ p t) - (1 / 2 : ℝ) * (q t ⬝ᵥ (D *ᵥ q t)) + ∑ i : ι, g (q t i) =
      (1 / 2 : ℝ) * (p t₀ ⬝ᵥ p t₀) - (1 / 2 : ℝ) * (q t₀ ⬝ᵥ (D *ᵥ q t₀)) +
        ∑ i : ι, g (q t₀ i) := by
  refine eq_of_hasDerivAt_zero_on (fun τ ↦ (1 / 2 : ℝ) * (p τ ⬝ᵥ p τ) -
    (1 / 2 : ℝ) * (q τ ⬝ᵥ (D *ᵥ q τ)) + ∑ i : ι, g (q τ i)) hs (fun τ hτ ↦ ?_) ht ht₀
  obtain ⟨hq, hp⟩ := htraj τ hτ
  have hpot : HasDerivAt (fun θ ↦ ∑ i : ι, g (q θ i)) ((fun i ↦ f (q τ i)) ⬝ᵥ p τ) τ :=
    HasDerivAt.fun_sum fun i _ ↦ (hg (q τ i)).comp τ ((hasDerivAt_pi.mp hq) i)
  refine (((hasDerivAt_dotProduct_self hp).const_mul (1 / 2 : ℝ)).sub
    ((hasDerivAt_quadForm_of_isSymm hD hq).const_mul (1 / 2 : ℝ)) |>.add hpot).congr_deriv ?_
  simp only [dotProduct_sub]
  linarith [dotProduct_comm (p τ) (D *ᵥ q τ), dotProduct_comm (p τ) (fun i ↦ f (q τ i))]

private lemma quadHamiltonian_conserved {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hM : M.IsSymm) (c : ℝ) {q p w f_p f_w : ℝ → α → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : ∀ τ ∈ s, HasDerivAt q (p τ) τ ∧ HasDerivAt p (M *ᵥ q τ + f_p τ) τ ∧
      HasDerivAt w (f_w τ) τ ∧ p τ ⬝ᵥ f_p τ + 2 * c * (w τ ⬝ᵥ f_w τ) = 0)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    (1 / 2 : ℝ) * (p t ⬝ᵥ p t) - (1 / 2 : ℝ) * (q t ⬝ᵥ (M *ᵥ q t)) + c * (w t ⬝ᵥ w t) =
      (1 / 2 : ℝ) * (p t₀ ⬝ᵥ p t₀) - (1 / 2 : ℝ) * (q t₀ ⬝ᵥ (M *ᵥ q t₀)) +
        c * (w t₀ ⬝ᵥ w t₀) := by
  refine eq_of_hasDerivAt_zero_on (fun τ ↦ (1 / 2 : ℝ) * (p τ ⬝ᵥ p τ) -
    (1 / 2 : ℝ) * (q τ ⬝ᵥ (M *ᵥ q τ)) + c * (w τ ⬝ᵥ w τ)) hs (fun τ hτ ↦ ?_) ht ht₀
  obtain ⟨hq, hp, hw, hcancel⟩ := htraj τ hτ
  refine (((hasDerivAt_dotProduct_self hp).const_mul (1 / 2 : ℝ)).sub
    ((hasDerivAt_quadForm_of_isSymm hM hq).const_mul (1 / 2 : ℝ)) |>.add
    ((hasDerivAt_dotProduct_self hw).const_mul c)).congr_deriv ?_
  simp only [dotProduct_add]; linarith [dotProduct_comm (p τ) (M *ᵥ q τ), hcancel]

private lemma mulVec_quadForm_assoc {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (qhat : ρ → ℝ) :
    (Φ *ᵥ qhat) ⬝ᵥ (D *ᵥ (Φ *ᵥ qhat)) = qhat ⬝ᵥ ((Φᵀ * D * Φ) *ᵥ qhat) := by
  symm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma crossProjection_cancel {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V₁ V₂ : Matrix ι ρ ℝ) (p w₁ w₂ : ρ → ℝ) :
    p ⬝ᵥ (Φᵀ *ᵥ ((V₁ *ᵥ w₁) * (V₂ *ᵥ w₂))) = w₁ ⬝ᵥ (V₁ᵀ *ᵥ ((V₂ *ᵥ w₂) * (Φ *ᵥ p))) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_entrywiseMul_rotate]

/-! ### 1. Sine-Gordon FOM, Quadratic Lifted FOM, and Lifting Equivalence -/

/-- Space-discretized nonlinear sine-Gordon FOM energy. -/
@[nolint defsWithUnderscore]
noncomputable def sineGordonFOMEnergy {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (q p : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + ∑ i : ι, (1 - Real.cos (q i))
theorem sineGordonFOMEnergy_def {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (q p : ι → ℝ) :
    sineGordonFOMEnergy D q p = (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) +
      ∑ i : ι, (1 - Real.cos (q i)) := by rfl

/-- Trajectory predicate for the space-discretized sine-Gordon FOM `q̇ = p`, `ṗ = D q - sin(q)`. -/
@[nolint defsWithUnderscore]
def IsSineGordonFOMTrajectoryOn {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (q p : ℝ → ι → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt q (p t) t ∧ HasDerivAt p (D *ᵥ q t - fun i ↦ Real.sin (q t i)) t
@[simp] theorem isSineGordonFOMTrajectoryOn_iff {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (q p : ℝ → ι → ℝ) (s : Set ℝ) : IsSineGordonFOMTrajectoryOn D q p s ↔
      ∀ t ∈ s, HasDerivAt q (p t) t ∧ HasDerivAt p (D *ᵥ q t - fun i ↦ Real.sin (q t i)) t := by rfl

/-- Exact conservation of `sineGordonFOMEnergy` along trajectories on a convex interval `s`. -/
theorem sineGordonFOMEnergy_conserved {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q p : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (htraj : IsSineGordonFOMTrajectoryOn D q p s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    sineGordonFOMEnergy D (q t) (p t) = sineGordonFOMEnergy D (q t₀) (p t₀) :=
  fomEnergy_conserved_aux hD (fun x ↦ 1 - Real.cos x) Real.sin
    (fun x ↦ by simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)) hs htraj ht ht₀

/-- Quadratic lifted energy `E_lift(q, p, w₁) = (1/2) pᵀ p - (1/2) qᵀ D q + 2 w₁ᵀ w₁`. -/
@[nolint defsWithUnderscore]
noncomputable def sineGordonLiftedEnergy {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (q p w₁ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + 2 * (w₁ ⬝ᵥ w₁)
theorem sineGordonLiftedEnergy_def {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (q p w₁ : ι → ℝ) :
    sineGordonLiftedEnergy D q p w₁ =
      (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + 2 * (w₁ ⬝ᵥ w₁) := by rfl

/-- Evaluating `sineGordonLiftedEnergy` on `w₁ = sin(q / 2)` recovers `sineGordonFOMEnergy`. -/
theorem sineGordonLiftedEnergy_lift_eq {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (q p : ι → ℝ) :
    sineGordonLiftedEnergy D q p (fun i ↦ Real.sin (q i / 2)) = sineGordonFOMEnergy D q p := by
  rw [sineGordonLiftedEnergy_def, sineGordonFOMEnergy_def]; congr 1
  rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcos : Real.cos (q i) = 1 - 2 * Real.sin (q i / 2) ^ 2 := by
    conv_lhs => rw [show q i = 2 * (q i / 2) by ring]
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [hcos]; ring

/-- Trajectory predicate for the four-block quadratic lifted sine-Gordon FOM. -/
@[nolint defsWithUnderscore]
def IsSineGordonLiftedFOMTrajectoryOn {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (q p w₁ w₂ : ℝ → ι → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt q (p t) t ∧ HasDerivAt p (D *ᵥ q t - (2 : ℝ) • (w₁ t * w₂ t)) t ∧
    HasDerivAt w₁ ((1 / 2 : ℝ) • (w₂ t * p t)) t ∧ HasDerivAt w₂ ((-1 / 2 : ℝ) • (w₁ t * p t)) t
@[simp] theorem isSineGordonLiftedFOMTrajectoryOn_iff {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (q p w₁ w₂ : ℝ → ι → ℝ) (s : Set ℝ) : IsSineGordonLiftedFOMTrajectoryOn D q p w₁ w₂ s ↔
      ∀ t ∈ s, HasDerivAt q (p t) t ∧ HasDerivAt p (D *ᵥ q t - (2 : ℝ) • (w₁ t * w₂ t)) t ∧
        HasDerivAt w₁ ((1 / 2 : ℝ) • (w₂ t * p t)) t ∧
        HasDerivAt w₂ ((-1 / 2 : ℝ) • (w₁ t * p t)) t := by rfl

/-- Non-degeneracy of the sine-Gordon auxiliary lifting coefficients (`α_w 0 0 = -1/2 ≠ 0`). -/
theorem nonDegenerateLiftCoeffs_sineGordon : NonDegenerateLiftCoeffs (0 : Fin 1 → ℝ)
    (fun _ : Fin 1 ↦ fun i : Fin 2 ↦ if i = 0 then (-1 / 2 : ℝ) else 0) := by
  rw [nonDegenerateLiftCoeffs_iff]; exact fun _ ↦ Or.inr ⟨0, by norm_num⟩

/-- Exact conservation of `sineGordonLiftedEnergy` along any lifted trajectory when `D.IsSymm`. -/
theorem sineGordonLiftedEnergy_conserved {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q p w₁ w₂ : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsSineGordonLiftedFOMTrajectoryOn D q p w₁ w₂ s) {t t₀ : ℝ} (ht : t ∈ s)
    (ht₀ : t₀ ∈ s) : sineGordonLiftedEnergy D (q t) (p t) (w₁ t) =
      sineGordonLiftedEnergy D (q t₀) (p t₀) (w₁ t₀) := by
  refine quadHamiltonian_conserved hD 2 hs (fun τ hτ ↦ ?_) ht ht₀
    (f_p := fun τ ↦ -((2 : ℝ) • (w₁ τ * w₂ τ))) (f_w := fun τ ↦ (1 / 2 : ℝ) • (w₂ τ * p τ))
  obtain ⟨hq, hp, hw₁, _⟩ := htraj τ hτ
  refine ⟨hq, hp.congr_deriv (sub_eq_add_neg _ _), hw₁, ?_⟩; simp [dotProduct_smul, smul_eq_mul]
  linarith [dotProduct_entrywiseMul_rotate (p τ) (w₁ τ) (w₂ τ)]

/-- Nodewise Pythagorean quadratic invariant `w₁(t)_i² + w₂(t)_i² = w₁(t₀)_i² + w₂(t₀)_i²`. -/
theorem sineGordonLifted_pythagorean_invariant {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {q p w₁ w₂ : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsSineGordonLiftedFOMTrajectoryOn D q p w₁ w₂ s) {t t₀ : ℝ} (ht : t ∈ s)
    (ht₀ : t₀ ∈ s) (i : ι) : w₁ t i ^ 2 + w₂ t i ^ 2 = w₁ t₀ i ^ 2 + w₂ t₀ i ^ 2 := by
  simp only [sq]; refine eq_of_hasDerivAt_zero_on (fun τ ↦ w₁ τ i * w₁ τ i + w₂ τ i * w₂ τ i) hs
    (fun τ hτ ↦ ?_) ht ht₀
  obtain ⟨_, _, hw₁, hw₂⟩ := htraj τ hτ
  have hw1_i := (hasDerivAt_pi.mp hw₁) i; have hw2_i := (hasDerivAt_pi.mp hw₂) i
  exact ((hw1_i.mul hw1_i).add (hw2_i.mul hw2_i)).congr_deriv (by simp [smul_eq_mul]; ring)

/-- Every nonlinear sine-Gordon FOM trajectory lifts via `w₁ = sin(q / 2)` and `w₂ = cos(q / 2)`. -/
theorem IsSineGordonFOMTrajectoryOn.to_lifted {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {q p : ℝ → ι → ℝ} {s : Set ℝ} (htraj : IsSineGordonFOMTrajectoryOn D q p s) :
    IsSineGordonLiftedFOMTrajectoryOn D q p
      (fun t i ↦ Real.sin (q t i / 2)) (fun t i ↦ Real.cos (q t i / 2)) s := by
  intro t ht; obtain ⟨hq, hp⟩ := htraj t ht; have hq_i := hasDerivAt_pi.mp hq
  have hp' : D *ᵥ q t - (fun i ↦ Real.sin (q t i)) =
      D *ᵥ q t - (2 : ℝ) • ((fun i ↦ Real.sin (q t i / 2)) * fun i ↦ Real.cos (q t i / 2)) := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    conv_lhs => rw [show q t i = 2 * (q t i / 2) by ring, Real.sin_two_mul]
    ring
  refine ⟨hq, hp.congr_deriv hp', hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
  · exact (((hq_i i).div_const 2).sin).congr_deriv (by simp [smul_eq_mul]; ring)
  · exact (((hq_i i).div_const 2).cos).congr_deriv (by simp [smul_eq_mul]; ring)

/-- Lifted sine-Gordon trajectories starting on `w₁ = sin(q / 2)`, `w₂ = cos(q / 2)` stay on it. -/
theorem sineGordonLifted_stays_on_manifold {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {q p w₁ w₂ : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsSineGordonLiftedFOMTrajectoryOn D q p w₁ w₂ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hw₁₀ : ∀ i, w₁ t₀ i = Real.sin (q t₀ i / 2)) (hw₂₀ : ∀ i, w₂ t₀ i = Real.cos (q t₀ i / 2))
    {t : ℝ} (ht : t ∈ s) (i : ι) :
    w₁ t i = Real.sin (q t i / 2) ∧ w₂ t i = Real.cos (q t i / 2) := by
  let a : ℝ → ℝ := fun τ ↦ w₁ τ i - Real.sin (q τ i / 2)
  let b : ℝ → ℝ := fun τ ↦ w₂ τ i - Real.cos (q τ i / 2)
  have hzero : a t * a t + b t * b t = a t₀ * a t₀ + b t₀ * b t₀ := by
    refine eq_of_hasDerivAt_zero_on (fun τ ↦ a τ * a τ + b τ * b τ) hs (fun τ hτ ↦ ?_) ht ht₀
    obtain ⟨hq, _, hw₁, hw₂⟩ := htraj τ hτ
    have hq_half := ((hasDerivAt_pi.mp hq) i).div_const 2
    have ha := ((hasDerivAt_pi.mp hw₁) i).sub hq_half.sin
    have hb := ((hasDerivAt_pi.mp hw₂) i).sub hq_half.cos
    exact ((ha.mul ha).add (hb.mul hb)).congr_deriv (by simp [smul_eq_mul]; ring)
  rw [show a t₀ = 0 from sub_eq_zero.mpr (hw₁₀ i),
    show b t₀ = 0 from sub_eq_zero.mpr (hw₂₀ i)] at hzero
  have ha0 : a t * a t = 0 := by nlinarith [mul_self_nonneg (a t), mul_self_nonneg (b t)]
  have hb0 : b t * b t = 0 := by nlinarith [mul_self_nonneg (a t), mul_self_nonneg (b t)]
  exact ⟨sub_eq_zero.mp (mul_self_eq_zero.mp ha0), sub_eq_zero.mp (mul_self_eq_zero.mp hb0)⟩

/-- Any lifted sine-Gordon trajectory initialized on the manifold projects to a FOM trajectory. -/
theorem IsSineGordonLiftedFOMTrajectoryOn.to_fom {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {q p w₁ w₂ : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsSineGordonLiftedFOMTrajectoryOn D q p w₁ w₂ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hw₁₀ : ∀ i, w₁ t₀ i = Real.sin (q t₀ i / 2)) (hw₂₀ : ∀ i, w₂ t₀ i = Real.cos (q t₀ i / 2)) :
    IsSineGordonFOMTrajectoryOn D q p s := by
  intro t ht; obtain ⟨hq, hp, _, _⟩ := htraj t ht; refine ⟨hq, hp.congr_deriv ?_⟩; ext i
  obtain ⟨hw₁t, hw₂t⟩ := sineGordonLifted_stays_on_manifold hs htraj ht₀ hw₁₀ hw₂₀ ht i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hw₁t, hw₂t]
  conv_rhs => rw [show q t i = 2 * (q t i / 2) by ring, Real.sin_two_mul]
  ring

/-! ### 2. Sine-Gordon Structure-Preserving Lift & Learn ROM -/

/-- Analytical reduced quadratic operator `Ĥ_p = -2 quadCrossOp Φ V₁ V₂` for sine-Gordon. -/
@[nolint defsWithUnderscore]
def sgHp {ι ρ : Type*} [Fintype ι] (Φ V₁ V₂ : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  (-2 : ℝ) • quadCrossOp Φ V₁ V₂
theorem sgHp_def {ι ρ : Type*} [Fintype ι] (Φ V₁ V₂ : Matrix ι ρ ℝ) :
    sgHp Φ V₁ V₂ = (-2 : ℝ) • quadCrossOp Φ V₁ V₂ := by rfl

/-- Analytical reduced quadratic operator `Ĥ_{w₁} = (1/2) quadCrossOp V₁ V₂ Φ` for sine-Gordon. -/
@[nolint defsWithUnderscore]
noncomputable def sgHw1 {ι ρ : Type*} [Fintype ι] (Φ V₁ V₂ : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  (1 / 2 : ℝ) • quadCrossOp V₁ V₂ Φ
theorem sgHw1_def {ι ρ : Type*} [Fintype ι] (Φ V₁ V₂ : Matrix ι ρ ℝ) :
    sgHw1 Φ V₁ V₂ = (1 / 2 : ℝ) • quadCrossOp V₁ V₂ Φ := by rfl

/-- Analytical reduced quadratic operator `Ĥ_{w₂,₁} = -(1/2) quadCrossOp V₂ V₁ Φ`. -/
@[nolint defsWithUnderscore]
noncomputable def sgHw21 {ι ρ : Type*} [Fintype ι] (Φ V₁ V₂ : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  (-1 / 2 : ℝ) • quadCrossOp V₂ V₁ Φ
theorem sgHw21_def {ι ρ : Type*} [Fintype ι] (Φ V₁ V₂ : Matrix ι ρ ℝ) :
    sgHw21 Φ V₁ V₂ = (-1 / 2 : ℝ) • quadCrossOp V₂ V₁ Φ := by rfl

/-- Trajectory predicate for the four-block sine-Gordon ROM in projected Hadamard form. -/
@[nolint defsWithUnderscore]
def IsSineGordonSpROMHadamardTrajectoryOn {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V₁ V₂ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what₁ what₂ : ℝ → ρ → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt qhat (phat t) t ∧
    HasDerivAt phat (Dhat *ᵥ qhat t - (2 : ℝ) • (Φᵀ *ᵥ ((V₁ *ᵥ what₁ t) * (V₂ *ᵥ what₂ t)))) t ∧
    HasDerivAt what₁ ((1 / 2 : ℝ) • (V₁ᵀ *ᵥ ((V₂ *ᵥ what₂ t) * (Φ *ᵥ phat t)))) t ∧
    HasDerivAt what₂ ((-1 / 2 : ℝ) • (V₂ᵀ *ᵥ ((V₁ *ᵥ what₁ t) * (Φ *ᵥ phat t)))) t
@[simp] theorem isSineGordonSpROMHadamardTrajectoryOn_iff {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V₁ V₂ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what₁ what₂ : ℝ → ρ → ℝ)
    (s : Set ℝ) : IsSineGordonSpROMHadamardTrajectoryOn Φ V₁ V₂ Dhat qhat phat what₁ what₂ s ↔
      ∀ t ∈ s, HasDerivAt qhat (phat t) t ∧
        HasDerivAt phat (Dhat *ᵥ qhat t - (2 : ℝ) • (Φᵀ *ᵥ ((V₁ *ᵥ what₁ t) * (V₂ *ᵥ what₂ t)))) t ∧
        HasDerivAt what₁ ((1 / 2 : ℝ) • (V₁ᵀ *ᵥ ((V₂ *ᵥ what₂ t) * (Φ *ᵥ phat t)))) t ∧
        HasDerivAt what₂ ((-1 / 2 : ℝ) • (V₂ᵀ *ᵥ ((V₁ *ᵥ what₁ t) * (Φ *ᵥ phat t)))) t := by rfl

/-- Trajectory predicate for the four-block sine-Gordon ROM in Kronecker-operator form. -/
@[nolint defsWithUnderscore]
def IsSineGordonSpROMKroneckerTrajectoryOn {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V₁ V₂ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what₁ what₂ : ℝ → ρ → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt qhat (phat t) t ∧
    HasDerivAt phat (Dhat *ᵥ qhat t + sgHp Φ V₁ V₂ *ᵥ vecKronecker (what₁ t) (what₂ t)) t ∧
    HasDerivAt what₁ (sgHw1 Φ V₁ V₂ *ᵥ vecKronecker (what₂ t) (phat t)) t ∧
    HasDerivAt what₂ (sgHw21 Φ V₁ V₂ *ᵥ vecKronecker (what₁ t) (phat t)) t
@[simp] theorem isSineGordonSpROMKroneckerTrajectoryOn_iff {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V₁ V₂ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what₁ what₂ : ℝ → ρ → ℝ)
    (s : Set ℝ) : IsSineGordonSpROMKroneckerTrajectoryOn Φ V₁ V₂ Dhat qhat phat what₁ what₂ s ↔
      ∀ t ∈ s, HasDerivAt qhat (phat t) t ∧
        HasDerivAt phat (Dhat *ᵥ qhat t + sgHp Φ V₁ V₂ *ᵥ vecKronecker (what₁ t) (what₂ t)) t ∧
        HasDerivAt what₁ (sgHw1 Φ V₁ V₂ *ᵥ vecKronecker (what₂ t) (phat t)) t ∧
        HasDerivAt what₂ (sgHw21 Φ V₁ V₂ *ᵥ vecKronecker (what₁ t) (phat t)) t := by rfl

/-- Exact equivalence between Kronecker and Hadamard forms of the sine-Gordon ROM. -/
theorem isSineGordonSpROMKroneckerTrajectoryOn_iff_hadamard {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V₁ V₂ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what₁ what₂ : ℝ → ρ → ℝ)
    (s : Set ℝ) : IsSineGordonSpROMKroneckerTrajectoryOn Φ V₁ V₂ Dhat qhat phat what₁ what₂ s ↔
      IsSineGordonSpROMHadamardTrajectoryOn Φ V₁ V₂ Dhat qhat phat what₁ what₂ s := by
  rw [isSineGordonSpROMKroneckerTrajectoryOn_iff, isSineGordonSpROMHadamardTrajectoryOn_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have hp : Dhat *ᵥ qhat t + sgHp Φ V₁ V₂ *ᵥ vecKronecker (what₁ t) (what₂ t) =
      Dhat *ᵥ qhat t - (2 : ℝ) • (Φᵀ *ᵥ ((V₁ *ᵥ what₁ t) * (V₂ *ᵥ what₂ t))) := by
    rw [sgHp_def, Matrix.smul_mulVec, quadCrossOp_mulVec_vecKronecker]
    ext r; simp [smul_eq_mul]; ring
  rw [hp, sgHw1_def, Matrix.smul_mulVec, quadCrossOp_mulVec_vecKronecker, sgHw21_def,
    Matrix.smul_mulVec, quadCrossOp_mulVec_vecKronecker]

/-- Perturbed lifted sine-Gordon energy conserved by the structure-preserving Lift & Learn ROM. -/
@[nolint defsWithUnderscore]
noncomputable def sineGordonPerturbedEnergy {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (D : Matrix ι ι ℝ) (Φ V₁ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what₁ : ρ → ℝ) : ℝ :=
  sineGordonLiftedEnergy D (Φ *ᵥ qhat) (Φ *ᵥ phat) (V₁ *ᵥ what₁) + deltaLiftedEnergy D Φ Dhat qhat
theorem sineGordonPerturbedEnergy_def {ι ρ : Type*} [Fintype ι] [Fintype ρ] (D : Matrix ι ι ℝ)
    (Φ V₁ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what₁ : ρ → ℝ) :
    sineGordonPerturbedEnergy D Φ V₁ Dhat qhat phat what₁ =
      sineGordonLiftedEnergy D (Φ *ᵥ qhat) (Φ *ᵥ phat) (V₁ *ᵥ what₁) +
        deltaLiftedEnergy D Φ Dhat qhat := by rfl

/-- Intrinsic reduced quadratic form of `sineGordonPerturbedEnergy` under orthonormal bases. -/
theorem sineGordonPerturbedEnergy_eq_intrinsic {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] (D : Matrix ι ι ℝ) {Φ V₁ : Matrix ι ρ ℝ} (hΦ : IsColumnOrthonormal Φ)
    (hV₁ : IsColumnOrthonormal V₁) (Dhat : Matrix ρ ρ ℝ) (qhat phat what₁ : ρ → ℝ) :
    sineGordonPerturbedEnergy D Φ V₁ Dhat qhat phat what₁ = (1 / 2 : ℝ) * (phat ⬝ᵥ phat) -
      (1 / 2 : ℝ) * (qhat ⬝ᵥ (Dhat *ᵥ qhat)) + 2 * (what₁ ⬝ᵥ what₁) := by
  rw [sineGordonPerturbedEnergy_def, sineGordonLiftedEnergy_def, deltaLiftedEnergy_def,
    intrusiveLinearOp_def, hΦ.dotProduct_mulVec, hV₁.dotProduct_mulVec,
    mulVec_quadForm_assoc, sub_mulVec, dotProduct_sub]; ring

/-- Exact conservation of `sineGordonPerturbedEnergy` along the four-block sine-Gordon ROM. -/
theorem sineGordonPerturbedEnergy_conserved {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (D : Matrix ι ι ℝ) {Φ V₁ : Matrix ι ρ ℝ} (V₂ : Matrix ι ρ ℝ) (hΦ : IsColumnOrthonormal Φ)
    (hV₁ : IsColumnOrthonormal V₁) {Dhat : Matrix ρ ρ ℝ} (hDhat : Dhat.IsSymm)
    {qhat phat what₁ what₂ : ℝ → ρ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsSineGordonSpROMKroneckerTrajectoryOn Φ V₁ V₂ Dhat qhat phat what₁ what₂ s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    sineGordonPerturbedEnergy D Φ V₁ Dhat (qhat t) (phat t) (what₁ t) =
      sineGordonPerturbedEnergy D Φ V₁ Dhat (qhat t₀) (phat t₀) (what₁ t₀) := by
  rw [sineGordonPerturbedEnergy_eq_intrinsic D hΦ hV₁,
    sineGordonPerturbedEnergy_eq_intrinsic D hΦ hV₁]
  have hhad :=
    (isSineGordonSpROMKroneckerTrajectoryOn_iff_hadamard Φ V₁ V₂ Dhat qhat phat what₁ what₂ s).mp
      htraj
  refine quadHamiltonian_conserved hDhat 2 hs (fun τ hτ ↦ ?_) ht ht₀
    (f_p := fun τ ↦ -((2 : ℝ) • (Φᵀ *ᵥ ((V₁ *ᵥ what₁ τ) * (V₂ *ᵥ what₂ τ)))))
    (f_w := fun τ ↦ (1 / 2 : ℝ) • (V₁ᵀ *ᵥ ((V₂ *ᵥ what₂ τ) * (Φ *ᵥ phat τ))))
  obtain ⟨hq, hp, hw₁, _⟩ := hhad τ hτ
  refine ⟨hq, hp.congr_deriv (sub_eq_add_neg _ _), hw₁, ?_⟩; simp [dotProduct_smul, smul_eq_mul]
  linarith [crossProjection_cancel Φ V₁ V₂ (phat τ) (what₁ τ) (what₂ τ)]

/-! ### 3. Unbounded Energy Error of Standard Lift & Learn and Periodic Grid Instantiations -/

private def stdLiftMomentumDriftOp (ρ : Type*) [DecidableEq ρ] : Matrix (ρ × Fin 4) (ρ × Fin 4) ℝ :=
  Matrix.of fun u v ↦ if u = v ∧ u.2 = 1 then 1 else 0

/-- Packing four reduced block vectors `(q̂, p̂, ŵ₁, ŵ₂)` into `ρ × Fin 4 → ℝ`. -/
@[nolint defsWithUnderscore]
def packFourBlockState {ρ : Type*} (qhat phat what₁ what₂ : ρ → ℝ) : ρ × Fin 4 → ℝ
  | (r, 0) => qhat r | (r, 1) => phat r | (r, 2) => what₁ r | (r, 3) => what₂ r
theorem packFourBlockState_def {ρ : Type*} (qhat phat what₁ what₂ : ρ → ℝ) :
    packFourBlockState qhat phat what₁ what₂ = fun p ↦ match p.2 with
      | 0 => qhat p.1 | 1 => phat p.1 | 2 => what₁ p.1 | 3 => what₂ p.1 := by
  ext ⟨r, b⟩; fin_cases b <;> rfl

/-- Unconstrained standard Lift & Learn admits quadratic ROMs with unbounded FOM energy error. -/
theorem exists_unbounded_fomEnergyError_stdLift {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] [Nonempty ρ] (D : Matrix ι ι ℝ) {Φ : Matrix ι ρ ℝ}
    (hΦ : IsColumnOrthonormal Φ) :
    ∃ (A_r : Matrix (ρ × Fin 4) (ρ × Fin 4) ℝ)
      (B_r : Matrix (ρ × Fin 4) ((ρ × Fin 4) × (ρ × Fin 4)) ℝ)
      (qhat phat what₁ what₂ : ℝ → ρ → ℝ), phat 0 ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt (fun τ ↦ packFourBlockState (qhat τ) (phat τ) (what₁ τ) (what₂ τ))
        (quadraticLiftRHS A_r B_r (packFourBlockState (qhat t) (phat t) (what₁ t) (what₂ t))) t) ∧
      (∀ M : ℝ, ∃ t ≥ 0, M < fomEnergyError (sineGordonFOMEnergy D) Φ qhat phat t) := by
  obtain ⟨r₀⟩ := ‹Nonempty ρ›
  let p₀ : ρ → ℝ := fun r ↦ if r = r₀ then 1 else 0
  let phat : ℝ → ρ → ℝ := fun t r ↦ Real.exp t * p₀ r
  let z : ℝ → ρ → ℝ := fun _ ↦ 0
  refine ⟨stdLiftMomentumDriftOp ρ, 0, z, phat, z, z,
    fun h0 ↦ by simpa [phat, p₀] using congr_fun h0 r₀,
    fun t ↦ hasDerivAt_pi.mpr fun ⟨r, b⟩ ↦ ?_, fun M ↦ ?_⟩
  · have hrhs : quadraticLiftRHS (stdLiftMomentumDriftOp ρ) 0
        (packFourBlockState (z t) (phat t) (z t) (z t)) (r, b) =
        if b = 1 then Real.exp t * p₀ r else 0 := by
      rw [quadraticLiftRHS_apply, Matrix.zero_mulVec, Pi.zero_apply, add_zero, mulVec, dotProduct]
      simp only [stdLiftMomentumDriftOp, of_apply, ite_mul, one_mul, zero_mul]
      by_cases hb : b = 1
      · subst hb; simp [eq_comm (a := (r, (1 : Fin 4))), packFourBlockState, phat]
      · simp [hb]
    rw [hrhs]; fin_cases b <;>
      first | exact hasDerivAt_const t (0 : ℝ) | exact (Real.hasDerivAt_exp t).mul_const (p₀ r)
  · set t := max 0 (M + 1); refine ⟨t, le_max_left _ _, ?_⟩
    have hp₀_one : p₀ ⬝ᵥ p₀ = 1 := by simp [p₀, dotProduct]
    have henergy : ∀ τ : ℝ, sineGordonFOMEnergy D (Φ *ᵥ z τ) (Φ *ᵥ phat τ) =
        (1 / 2 : ℝ) * Real.exp (2 * τ) := fun τ ↦ by
      rw [sineGordonFOMEnergy_def, hΦ.dotProduct_mulVec]
      have hp_dot : phat τ ⬝ᵥ phat τ = Real.exp (2 * τ) * (p₀ ⬝ᵥ p₀) := by
        simp only [phat, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [two_mul, Real.exp_add]; ring
      simp [z, hp_dot, hp₀_one, Real.cos_zero]
    rw [fomEnergyError_def, henergy t, henergy 0, mul_zero, Real.exp_zero]
    have hexp_ge : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    rw [abs_of_nonneg (by linarith [le_max_left 0 (M + 1)])]; linarith [le_max_right 0 (M + 1)]

/-- Kronecker product of two column-orthonormal basis matrices is column-orthonormal. -/
theorem IsColumnOrthonormal.kronecker {ι₁ ι₂ ρ₁ ρ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ρ₁] [DecidableEq ρ₂] {A : Matrix ι₁ ρ₁ ℝ} {B : Matrix ι₂ ρ₂ ℝ}
    (hA : IsColumnOrthonormal A) (hB : IsColumnOrthonormal B) : IsColumnOrthonormal (A ⊗ₖ B) := by
  rw [isColumnOrthonormal_iff, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    (isColumnOrthonormal_iff A).mp hA, (isColumnOrthonormal_iff B).mp hB]
  exact Matrix.one_kronecker_one

/-- Unit-norm constant-mode basis matrix on the 1D periodic grid `ZMod N`. -/
@[nolint defsWithUnderscore]
noncomputable def periodicUnitModeBasis (N : ℕ) : Matrix (ZMod N) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 / Real.sqrt (N : ℝ)
theorem periodicUnitModeBasis_def (N : ℕ) :
    periodicUnitModeBasis N = Matrix.of fun _ _ ↦ 1 / Real.sqrt (N : ℝ) := by rfl
@[simp] theorem periodicUnitModeBasis_apply (N : ℕ) (i : ZMod N) (r : Fin 1) :
    periodicUnitModeBasis N i r = 1 / Real.sqrt (N : ℝ) := by rfl

/-- `periodicUnitModeBasis N` has orthonormal columns for every nonzero grid size `N`. -/
theorem isColumnOrthonormal_periodicUnitModeBasis (N : ℕ) [NeZero N] :
    IsColumnOrthonormal (periodicUnitModeBasis N) := by
  rw [isColumnOrthonormal_iff]; ext r₁ r₂; fin_cases r₁; fin_cases r₂
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  simp only [transpose_apply, periodicUnitModeBasis_apply, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp; linarith [Real.mul_self_sqrt hN_pos.le]

/-- Concrete 1D periodic sine-Gordon instantiation on `ZMod N` (`[NeZero N]`). -/
theorem periodic1DSineGordon_instantiation (N : ℕ) [NeZero N] :
    let D : Matrix (ZMod N) (ZMod N) ℝ := -Matrix.periodicLaplacian N
    let Φ : Matrix (ZMod N) (Fin 1) ℝ := periodicUnitModeBasis N
    D.IsSymm ∧ (-D).PosSemidef ∧ IsColumnOrthonormal Φ ∧
    IsColumnOrthonormal (liftedBlockBasis Φ ![Φ, Φ]) ∧ (intrusiveLinearOp Φ D).IsSymm ∧
    (∀ {q p : ℝ → ZMod N → ℝ} {s : Set ℝ}, Convex ℝ s → IsSineGordonFOMTrajectoryOn D q p s →
      ∀ {t t₀ : ℝ}, t ∈ s → t₀ ∈ s →
        sineGordonFOMEnergy D (q t) (p t) = sineGordonFOMEnergy D (q t₀) (p t₀)) ∧
    (∀ {Dhat : Matrix (Fin 1) (Fin 1) ℝ}, Dhat.IsSymm →
      ∀ {qhat phat what₁ what₂ : ℝ → Fin 1 → ℝ} {s : Set ℝ}, Convex ℝ s →
        IsSineGordonSpROMKroneckerTrajectoryOn Φ Φ Φ Dhat qhat phat what₁ what₂ s →
        ∀ {t t₀ : ℝ}, t ∈ s → t₀ ∈ s → sineGordonPerturbedEnergy D Φ Φ Dhat (qhat t) (phat t)
          (what₁ t) = sineGordonPerturbedEnergy D Φ Φ Dhat (qhat t₀) (phat t₀) (what₁ t₀)) := by
  intro D Φ; have hD : D.IsSymm := (Matrix.isSymm_periodicLaplacian N).neg
  have hΦ : IsColumnOrthonormal Φ := isColumnOrthonormal_periodicUnitModeBasis N
  have hint : (intrusiveLinearOp Φ D).IsSymm := by
    rw [IsSymm, intrusiveLinearOp_def, transpose_mul, transpose_mul, transpose_transpose, hD.eq,
      Matrix.mul_assoc]
  exact ⟨hD, by simpa [D] using Matrix.posSemidef_periodicLaplacian N, hΦ,
    hΦ.liftedBlockBasis fun j ↦ by fin_cases j <;> exact hΦ, hint, sineGordonFOMEnergy_conserved hD,
    fun hDhat ↦ sineGordonPerturbedEnergy_conserved D Φ hΦ hΦ hDhat⟩

/-- Concrete 2D periodic sine-Gordon instantiation on `ZMod N × ZMod N` (`[NeZero N]`). -/
theorem periodic2DSineGordon_instantiation (N : ℕ) [NeZero N] :
    let D : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ := -Matrix.periodicLaplacian2D N
    let Φ : Matrix (ZMod N × ZMod N) (Fin 1 × Fin 1) ℝ :=
      periodicUnitModeBasis N ⊗ₖ periodicUnitModeBasis N
    D.IsSymm ∧ (-D).PosSemidef ∧ IsColumnOrthonormal Φ ∧
    IsColumnOrthonormal (liftedBlockBasis Φ ![Φ, Φ]) ∧
    (∀ {q p : ℝ → ZMod N × ZMod N → ℝ} {s : Set ℝ}, Convex ℝ s →
      IsSineGordonFOMTrajectoryOn D q p s → ∀ {t t₀ : ℝ}, t ∈ s → t₀ ∈ s →
        sineGordonFOMEnergy D (q t) (p t) = sineGordonFOMEnergy D (q t₀) (p t₀)) ∧
    (∀ {Dhat : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ}, Dhat.IsSymm →
      ∀ {qhat phat what₁ what₂ : ℝ → Fin 1 × Fin 1 → ℝ} {s : Set ℝ}, Convex ℝ s →
        IsSineGordonSpROMKroneckerTrajectoryOn Φ Φ Φ Dhat qhat phat what₁ what₂ s →
        ∀ {t t₀ : ℝ}, t ∈ s → t₀ ∈ s → sineGordonPerturbedEnergy D Φ Φ Dhat (qhat t) (phat t)
          (what₁ t) = sineGordonPerturbedEnergy D Φ Φ Dhat (qhat t₀) (phat t₀) (what₁ t₀)) := by
  intro D Φ; have hD : D.IsSymm := (Matrix.isSymm_periodicLaplacian2D N).neg
  have hΦ : IsColumnOrthonormal Φ := (isColumnOrthonormal_periodicUnitModeBasis N).kronecker
    (isColumnOrthonormal_periodicUnitModeBasis N)
  exact ⟨hD, by simpa [D] using Matrix.posSemidef_periodicLaplacian2D N, hΦ,
    hΦ.liftedBlockBasis fun j ↦ by fin_cases j <;> exact hΦ, sineGordonFOMEnergy_conserved hD,
    fun hDhat ↦ sineGordonPerturbedEnergy_conserved D Φ hΦ hΦ hDhat⟩

/-! ### 4. Nonlinear Wave Equation with Exponential Nonlinearity (FOM, Lifted FOM, and ROM) -/

/-- Space-discretized nonlinear FOM energy for the exponential wave equation. -/
@[nolint defsWithUnderscore]
noncomputable def expWaveFOMEnergy {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (q p : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + ∑ i : ι, Real.exp (-q i)
theorem expWaveFOMEnergy_def {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (q p : ι → ℝ) :
    expWaveFOMEnergy D q p = (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) +
      ∑ i : ι, Real.exp (-q i) := by rfl

/-- Trajectory predicate for the exponential nonlinear wave FOM `q̇ = p`, `ṗ = D q + exp(-q)`. -/
@[nolint defsWithUnderscore]
def IsExpWaveFOMTrajectoryOn {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (q p : ℝ → ι → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt q (p t) t ∧ HasDerivAt p (D *ᵥ q t + fun i ↦ Real.exp (-q t i)) t
@[simp] theorem isExpWaveFOMTrajectoryOn_iff {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (q p : ℝ → ι → ℝ) (s : Set ℝ) : IsExpWaveFOMTrajectoryOn D q p s ↔
      ∀ t ∈ s, HasDerivAt q (p t) t ∧
        HasDerivAt p (D *ᵥ q t + fun i ↦ Real.exp (-q t i)) t := by rfl

/-- Exact conservation of `expWaveFOMEnergy` along trajectories on a convex interval `s`. -/
theorem expWaveFOMEnergy_conserved {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q p : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (htraj : IsExpWaveFOMTrajectoryOn D q p s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    expWaveFOMEnergy D (q t) (p t) = expWaveFOMEnergy D (q t₀) (p t₀) :=
  fomEnergy_conserved_aux hD (fun x ↦ Real.exp (-x)) (fun x ↦ -Real.exp (-x))
    (fun x ↦ by simpa using (hasDerivAt_neg x).exp) hs
    (fun τ hτ ↦ ⟨(htraj τ hτ).1, (htraj τ hτ).2.congr_deriv (by ext i; simp)⟩) ht ht₀

/-- Quadratic lifted energy `E_lift(q, p, w) = (1/2) pᵀ p - (1/2) qᵀ D q + wᵀ w`. -/
@[nolint defsWithUnderscore]
noncomputable def expWaveLiftedEnergy {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (q p w : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + (w ⬝ᵥ w)
theorem expWaveLiftedEnergy_def {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (q p w : ι → ℝ) :
    expWaveLiftedEnergy D q p w =
      (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + (w ⬝ᵥ w) := by rfl

/-- Evaluating `expWaveLiftedEnergy` on `w = exp(-q / 2)` recovers `expWaveFOMEnergy`. -/
theorem expWaveLiftedEnergy_lift_eq {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (q p : ι → ℝ) :
    expWaveLiftedEnergy D q p (fun i ↦ Real.exp (-q i / 2)) = expWaveFOMEnergy D q p := by
  rw [expWaveLiftedEnergy_def, expWaveFOMEnergy_def]; congr 1
  rw [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Real.exp_add]; congr 1; ring

/-- Trajectory predicate for the three-block lifted exponential wave FOM. -/
@[nolint defsWithUnderscore]
def IsExpWaveLiftedFOMTrajectoryOn {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (q p w : ℝ → ι → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt q (p t) t ∧ HasDerivAt p (D *ᵥ q t + w t * w t) t ∧
    HasDerivAt w ((-1 / 2 : ℝ) • (w t * p t)) t
@[simp] theorem isExpWaveLiftedFOMTrajectoryOn_iff {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (q p w : ℝ → ι → ℝ) (s : Set ℝ) : IsExpWaveLiftedFOMTrajectoryOn D q p w s ↔
      ∀ t ∈ s, HasDerivAt q (p t) t ∧ HasDerivAt p (D *ᵥ q t + w t * w t) t ∧
        HasDerivAt w ((-1 / 2 : ℝ) • (w t * p t)) t := by rfl

/-- Exact conservation of `expWaveLiftedEnergy` along any lifted trajectory when `D.IsSymm`. -/
theorem expWaveLiftedEnergy_conserved {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q p w : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsExpWaveLiftedFOMTrajectoryOn D q p w s) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    expWaveLiftedEnergy D (q t) (p t) (w t) = expWaveLiftedEnergy D (q t₀) (p t₀) (w t₀) := by
  simpa only [expWaveLiftedEnergy_def, one_mul] using quadHamiltonian_conserved hD 1 hs
    (fun τ hτ ↦ by
      obtain ⟨hq, hp, hw⟩ := htraj τ hτ; refine ⟨hq, hp, hw, ?_⟩; simp [dotProduct_smul]
      linarith [dotProduct_entrywiseMul_rotate (p τ) (w τ) (w τ)]) ht ht₀

/-- Every nonlinear exponential wave FOM trajectory lifts via `w = exp(-q / 2)`. -/
theorem IsExpWaveFOMTrajectoryOn.to_lifted {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {q p : ℝ → ι → ℝ} {s : Set ℝ} (htraj : IsExpWaveFOMTrajectoryOn D q p s) :
    IsExpWaveLiftedFOMTrajectoryOn D q p (fun t i ↦ Real.exp (-q t i / 2)) s := by
  intro t ht; obtain ⟨hq, hp⟩ := htraj t ht
  have hp' : (D *ᵥ q t + fun i ↦ Real.exp (-q t i)) =
      D *ᵥ q t + (fun i ↦ Real.exp (-q t i / 2)) * fun i ↦ Real.exp (-q t i / 2) := by
    ext i; simp only [Pi.add_apply, Pi.mul_apply, ← Real.exp_add]; congr 1; congr 1; ring
  refine ⟨hq, hp.congr_deriv hp', hasDerivAt_pi.mpr fun i ↦ ?_⟩
  have hneg : HasDerivAt (fun τ ↦ -q τ i / 2) (-p t i / 2) t :=
    ((hasDerivAt_pi.mp hq) i).neg.div_const 2
  exact hneg.exp.congr_deriv (by simp [smul_eq_mul]; ring)

/-- Lifted exponential wave trajectories initialized with `w = exp(-q / 2)` stay on the manifold. -/
theorem expWaveLifted_stays_on_manifold {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {q p w : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsExpWaveLiftedFOMTrajectoryOn D q p w s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hw₀ : ∀ i, w t₀ i = Real.exp (-q t₀ i / 2)) {t : ℝ} (ht : t ∈ s) (i : ι) :
    w t i = Real.exp (-q t i / 2) := by
  have hprod : w t i * Real.exp (q t i / 2) = w t₀ i * Real.exp (q t₀ i / 2) := by
    refine eq_of_hasDerivAt_zero_on (fun τ ↦ w τ i * Real.exp (q τ i / 2)) hs
      (fun τ hτ ↦ ?_) ht ht₀
    obtain ⟨hq, _, hw⟩ := htraj τ hτ
    exact (((hasDerivAt_pi.mp hw) i).mul (((hasDerivAt_pi.mp hq) i).div_const 2).exp).congr_deriv
      (by simp [smul_eq_mul]; ring)
  have ht₀_one : w t₀ i * Real.exp (q t₀ i / 2) = 1 := by
    rw [hw₀ i, ← Real.exp_add, show -q t₀ i / 2 + q t₀ i / 2 = 0 by ring, Real.exp_zero]
  have hid : Real.exp (q t i / 2) * Real.exp (-q t i / 2) = 1 := by
    rw [← Real.exp_add, show q t i / 2 + -q t i / 2 = 0 by ring, Real.exp_zero]
  calc w t i = w t i * (Real.exp (q t i / 2) * Real.exp (-q t i / 2)) := by rw [hid, mul_one]
    _ = (w t i * Real.exp (q t i / 2)) * Real.exp (-q t i / 2) := by ring
    _ = Real.exp (-q t i / 2) := by rw [hprod, ht₀_one, one_mul]

/-- Any lifted exponential wave trajectory initialized on `w = exp(-q / 2)` projects to the FOM. -/
theorem IsExpWaveLiftedFOMTrajectoryOn.to_fom {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {q p w : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsExpWaveLiftedFOMTrajectoryOn D q p w s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hw₀ : ∀ i, w t₀ i = Real.exp (-q t₀ i / 2)) : IsExpWaveFOMTrajectoryOn D q p s := by
  intro t ht; obtain ⟨hq, hp, _⟩ := htraj t ht; refine ⟨hq, hp.congr_deriv ?_⟩; ext i
  simp only [Pi.add_apply, Pi.mul_apply,
    expWaveLifted_stays_on_manifold hs htraj ht₀ hw₀ ht i, ← Real.exp_add]
  congr 1; congr 1; ring

/-- Three-block basis matrix `blkdiag(Φ, Φ, V)` preserving the coupling between `(q, p)` and `w`. -/
@[nolint defsWithUnderscore]
def expWaveBlockBasis {ι ρ : Type*} (Φ V : Matrix ι ρ ℝ) : Matrix (ι × Fin 3) (ρ × Fin 3) ℝ :=
  Matrix.blockDiagonal ![Φ, Φ, V]
theorem expWaveBlockBasis_def {ι ρ : Type*} (Φ V : Matrix ι ρ ℝ) :
    expWaveBlockBasis Φ V = Matrix.blockDiagonal ![Φ, Φ, V] := by rfl

/-- `expWaveBlockBasis Φ V` has orthonormal columns when `Φ` and `V` have orthonormal columns. -/
theorem IsColumnOrthonormal.expWaveBlockBasis {ι ρ : Type*} [Fintype ι] [DecidableEq ρ]
    {Φ V : Matrix ι ρ ℝ} (hΦ : IsColumnOrthonormal Φ) (hV : IsColumnOrthonormal V) :
    IsColumnOrthonormal (Papers.arxiv_2507_00301.expWaveBlockBasis Φ V) := by
  rw [isColumnOrthonormal_iff, expWaveBlockBasis_def, Matrix.blockDiagonal_transpose,
    ← Matrix.blockDiagonal_mul]
  have hblk : (fun b : Fin 3 ↦ (![Φ, Φ, V] b)ᵀ * ![Φ, Φ, V] b) = (1 : Fin 3 → Matrix ρ ρ ℝ) := by
    ext b r₁ r₂; fin_cases b <;> first
      | exact congr_fun (congr_fun ((isColumnOrthonormal_iff Φ).mp hΦ) r₁) r₂
      | exact congr_fun (congr_fun ((isColumnOrthonormal_iff V).mp hV) r₁) r₂
  rw [hblk, Matrix.blockDiagonal_one]

/-- Analytical reduced quadratic operator `Ĥ_p = quadCrossOp Φ V V` for the exponential wave ROM. -/
@[nolint defsWithUnderscore]
def expWaveHp {ι ρ : Type*} [Fintype ι] (Φ V : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  quadCrossOp Φ V V
theorem expWaveHp_def {ι ρ : Type*} [Fintype ι] (Φ V : Matrix ι ρ ℝ) :
    expWaveHp Φ V = quadCrossOp Φ V V := by rfl

/-- Analytical reduced quadratic operator `Ĥ_w = -(1/2) quadCrossOp V V Φ`. -/
@[nolint defsWithUnderscore]
noncomputable def expWaveHw {ι ρ : Type*} [Fintype ι] (Φ V : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  (-1 / 2 : ℝ) • quadCrossOp V V Φ
theorem expWaveHw_def {ι ρ : Type*} [Fintype ι] (Φ V : Matrix ι ρ ℝ) :
    expWaveHw Φ V = (-1 / 2 : ℝ) • quadCrossOp V V Φ := by rfl

/-- Trajectory predicate for the three-block exponential wave ROM in projected Hadamard form. -/
@[nolint defsWithUnderscore]
def IsExpWaveSpROMHadamardTrajectoryOn {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what : ℝ → ρ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt qhat (phat t) t ∧
    HasDerivAt phat (Dhat *ᵥ qhat t + Φᵀ *ᵥ ((V *ᵥ what t) * (V *ᵥ what t))) t ∧
    HasDerivAt what ((-1 / 2 : ℝ) • (Vᵀ *ᵥ ((V *ᵥ what t) * (Φ *ᵥ phat t)))) t
@[simp] theorem isExpWaveSpROMHadamardTrajectoryOn_iff {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what : ℝ → ρ → ℝ) (s : Set ℝ) :
    IsExpWaveSpROMHadamardTrajectoryOn Φ V Dhat qhat phat what s ↔
      ∀ t ∈ s, HasDerivAt qhat (phat t) t ∧
        HasDerivAt phat (Dhat *ᵥ qhat t + Φᵀ *ᵥ ((V *ᵥ what t) * (V *ᵥ what t))) t ∧
        HasDerivAt what ((-1 / 2 : ℝ) • (Vᵀ *ᵥ ((V *ᵥ what t) * (Φ *ᵥ phat t)))) t := by rfl

/-- Trajectory predicate for the three-block exponential wave ROM in Kronecker-operator form. -/
@[nolint defsWithUnderscore]
def IsExpWaveSpROMKroneckerTrajectoryOn {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what : ℝ → ρ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt qhat (phat t) t ∧
    HasDerivAt phat (Dhat *ᵥ qhat t + expWaveHp Φ V *ᵥ vecKronecker (what t) (what t)) t ∧
    HasDerivAt what (expWaveHw Φ V *ᵥ vecKronecker (what t) (phat t)) t
@[simp] theorem isExpWaveSpROMKroneckerTrajectoryOn_iff {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what : ℝ → ρ → ℝ) (s : Set ℝ) :
    IsExpWaveSpROMKroneckerTrajectoryOn Φ V Dhat qhat phat what s ↔
      ∀ t ∈ s, HasDerivAt qhat (phat t) t ∧
        HasDerivAt phat (Dhat *ᵥ qhat t + expWaveHp Φ V *ᵥ vecKronecker (what t) (what t)) t ∧
        HasDerivAt what (expWaveHw Φ V *ᵥ vecKronecker (what t) (phat t)) t := by rfl

/-- Exact equivalence between Kronecker and Hadamard forms of the exponential wave ROM. -/
theorem isExpWaveSpROMKroneckerTrajectoryOn_iff_hadamard {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ V : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what : ℝ → ρ → ℝ) (s : Set ℝ) :
    IsExpWaveSpROMKroneckerTrajectoryOn Φ V Dhat qhat phat what s ↔
      IsExpWaveSpROMHadamardTrajectoryOn Φ V Dhat qhat phat what s := by
  rw [isExpWaveSpROMKroneckerTrajectoryOn_iff, isExpWaveSpROMHadamardTrajectoryOn_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [expWaveHp_def, quadCrossOp_mulVec_vecKronecker, expWaveHw_def, Matrix.smul_mulVec,
    quadCrossOp_mulVec_vecKronecker]

/-- Perturbed lifted energy conserved by the three-block exponential wave Lift & Learn ROM. -/
@[nolint defsWithUnderscore]
noncomputable def expWavePerturbedEnergy {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (D : Matrix ι ι ℝ) (Φ V : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what : ρ → ℝ) : ℝ :=
  expWaveLiftedEnergy D (Φ *ᵥ qhat) (Φ *ᵥ phat) (V *ᵥ what) + deltaLiftedEnergy D Φ Dhat qhat
theorem expWavePerturbedEnergy_def {ι ρ : Type*} [Fintype ι] [Fintype ρ] (D : Matrix ι ι ℝ)
    (Φ V : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat what : ρ → ℝ) :
    expWavePerturbedEnergy D Φ V Dhat qhat phat what =
      expWaveLiftedEnergy D (Φ *ᵥ qhat) (Φ *ᵥ phat) (V *ᵥ what) +
        deltaLiftedEnergy D Φ Dhat qhat := by rfl

/-- Intrinsic reduced quadratic form of `expWavePerturbedEnergy` under orthonormal bases. -/
theorem expWavePerturbedEnergy_eq_intrinsic {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (D : Matrix ι ι ℝ) {Φ V : Matrix ι ρ ℝ} (hΦ : IsColumnOrthonormal Φ)
    (hV : IsColumnOrthonormal V) (Dhat : Matrix ρ ρ ℝ) (qhat phat what : ρ → ℝ) :
    expWavePerturbedEnergy D Φ V Dhat qhat phat what = (1 / 2 : ℝ) * (phat ⬝ᵥ phat) -
      (1 / 2 : ℝ) * (qhat ⬝ᵥ (Dhat *ᵥ qhat)) + (what ⬝ᵥ what) := by
  rw [expWavePerturbedEnergy_def, expWaveLiftedEnergy_def, deltaLiftedEnergy_def,
    intrusiveLinearOp_def, hΦ.dotProduct_mulVec, hV.dotProduct_mulVec,
    mulVec_quadForm_assoc, sub_mulVec, dotProduct_sub]; ring

/-- Exact conservation of `expWavePerturbedEnergy` along the three-block exponential wave ROM. -/
theorem expWavePerturbedEnergy_conserved {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (D : Matrix ι ι ℝ) {Φ V : Matrix ι ρ ℝ} (hΦ : IsColumnOrthonormal Φ)
    (hV : IsColumnOrthonormal V) {Dhat : Matrix ρ ρ ℝ} (hDhat : Dhat.IsSymm)
    {qhat phat what : ℝ → ρ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsExpWaveSpROMKroneckerTrajectoryOn Φ V Dhat qhat phat what s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    expWavePerturbedEnergy D Φ V Dhat (qhat t) (phat t) (what t) =
      expWavePerturbedEnergy D Φ V Dhat (qhat t₀) (phat t₀) (what t₀) := by
  rw [expWavePerturbedEnergy_eq_intrinsic D hΦ hV, expWavePerturbedEnergy_eq_intrinsic D hΦ hV]
  have hhad :=
    (isExpWaveSpROMKroneckerTrajectoryOn_iff_hadamard Φ V Dhat qhat phat what s).mp htraj
  simpa only [one_mul] using quadHamiltonian_conserved hDhat 1 hs (fun τ hτ ↦ by
    obtain ⟨hq, hp, hw⟩ := hhad τ hτ; refine ⟨hq, hp, hw, ?_⟩; simp [dotProduct_smul]
    linarith [crossProjection_cancel Φ V V (phat τ) (what τ) (what τ)]) ht ht₀

/-! ### 5. Concrete Homogeneous Dirichlet Instantiation via Truncated DST-I Bases -/

/-- Tall `m × r` basis formed by the first `r` columns (`r ≤ m`) of `Matrix.dstOneMatrix m`. -/
@[nolint defsWithUnderscore]
noncomputable def dstTruncatedBasis {m r : ℕ} (hr : r ≤ m) : Matrix (Fin m) (Fin r) ℝ :=
  (Matrix.dstOneMatrix m).submatrix id (Fin.castLE hr)
theorem dstTruncatedBasis_def {m r : ℕ} (hr : r ≤ m) :
    dstTruncatedBasis hr = (Matrix.dstOneMatrix m).submatrix id (Fin.castLE hr) := by rfl
@[simp] theorem dstTruncatedBasis_apply {m r : ℕ} (hr : r ≤ m) (i : Fin m) (k : Fin r) :
    dstTruncatedBasis hr i k = Matrix.dstOneMatrix m i (Fin.castLE hr k) := by rfl

/-- Every truncated DST-I basis `dstTruncatedBasis hr` (`r ≤ m`) has orthonormal columns. -/
theorem isColumnOrthonormal_dstTruncatedBasis {m r : ℕ} (hr : r ≤ m) :
    IsColumnOrthonormal (dstTruncatedBasis hr) := by
  rw [isColumnOrthonormal_iff]; ext k₁ k₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ i : Fin m, (dstTruncatedBasis hr)ᵀ k₁ i * dstTruncatedBasis hr i k₂ =
      Matrix.dstOneMatrix m (Fin.castLE hr k₁) i *
        Matrix.dstOneMatrix m i (Fin.castLE hr k₂) := fun i ↦ by
    rw [transpose_apply, dstTruncatedBasis_apply, dstTruncatedBasis_apply,
      (Matrix.isSymm_dstOneMatrix m).apply i (Fin.castLE hr k₁)]
  simp_rw [hterm]
  change (Matrix.dstOneMatrix m * Matrix.dstOneMatrix m) (Fin.castLE hr k₁) (Fin.castLE hr k₂) = _
  rw [Matrix.dstOneMatrix_mul_self, Matrix.one_apply]; simp only [Fin.castLE_inj]

/-- Intrusive projection of `-Matrix.dirichletLaplacian1D m h` onto `dstTruncatedBasis hr`. -/
theorem intrusiveLinearOp_dstTruncatedBasis_neg_dirichletLaplacian1D {m r : ℕ} (hr : r ≤ m)
    (h : ℝ) : intrusiveLinearOp (dstTruncatedBasis hr) (-Matrix.dirichletLaplacian1D m h) =
      Matrix.diagonal fun k : Fin r ↦
        -((1 / h ^ 2) * Matrix.poissonTridiagEig m (Fin.castLE hr k)) := by
  have hQ : Matrix.dstOneMatrix m * (-Matrix.dirichletLaplacian1D m h) * Matrix.dstOneMatrix m =
      Matrix.diagonal fun j : Fin m ↦ -((1 / h ^ 2) * Matrix.poissonTridiagEig m j) := by
    rw [Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, Matrix.mul_neg, Matrix.neg_mul]
    simp only [← Matrix.mul_assoc, Matrix.dstOneMatrix_mul_self, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.dstOneMatrix_mul_self, Matrix.mul_one]
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal_apply_ne]
  ext k₁ k₂; rw [intrusiveLinearOp_def, Matrix.mul_apply]
  have hrow : ∀ j : Fin m, ((dstTruncatedBasis hr)ᵀ * -Matrix.dirichletLaplacian1D m h) k₁ j *
      dstTruncatedBasis hr j k₂ =
    (Matrix.dstOneMatrix m * -Matrix.dirichletLaplacian1D m h) (Fin.castLE hr k₁) j *
      Matrix.dstOneMatrix m j (Fin.castLE hr k₂) := fun j ↦ by
    rw [dstTruncatedBasis_apply, Matrix.mul_apply, Matrix.mul_apply]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [transpose_apply, dstTruncatedBasis_apply,
        (Matrix.isSymm_dstOneMatrix m).apply i (Fin.castLE hr k₁)]
  simp_rw [hrow]
  change (Matrix.dstOneMatrix m * (-Matrix.dirichletLaplacian1D m h) * Matrix.dstOneMatrix m)
      (Fin.castLE hr k₁) (Fin.castLE hr k₂) = _
  rw [hQ]; by_cases hk : k₁ = k₂
  · subst hk; simp
  · rw [Matrix.diagonal_apply_ne _ (Fin.castLE_inj.not.mpr hk), Matrix.diagonal_apply_ne _ hk]

/-- Concrete homogeneous Dirichlet instantiation on `Fin m` (`1 ≤ r`, `r ≤ m`, `h ≠ 0`) for the 1D
exponential wave equation using `D = -Matrix.dirichletLaplacian1D m h` and `dstTruncatedBasis`. -/
theorem dirichletExpWave_instantiation {m r : ℕ} (hr_pos : 1 ≤ r) (hr : r ≤ m)
    {h : ℝ} (hh : h ≠ 0) :
    let D : Matrix (Fin m) (Fin m) ℝ := -Matrix.dirichletLaplacian1D m h
    let Φ : Matrix (Fin m) (Fin r) ℝ := dstTruncatedBasis hr
    Nonempty (Fin r) ∧ Nonempty (Fin m) ∧ D.IsSymm ∧ (-D).PosDef ∧
    IsColumnOrthonormal Φ ∧ IsColumnOrthonormal (expWaveBlockBasis Φ Φ) ∧
    (intrusiveLinearOp Φ D).IsSymm ∧ (-intrusiveLinearOp Φ D).PosDef ∧
    (∀ {q p : ℝ → Fin m → ℝ} {s : Set ℝ}, Convex ℝ s → IsExpWaveFOMTrajectoryOn D q p s →
      ∀ {t t₀ : ℝ}, t ∈ s → t₀ ∈ s →
        expWaveFOMEnergy D (q t) (p t) = expWaveFOMEnergy D (q t₀) (p t₀)) ∧
    (∀ {Dhat : Matrix (Fin r) (Fin r) ℝ}, Dhat.IsSymm →
      ∀ {qhat phat what : ℝ → Fin r → ℝ} {s : Set ℝ}, Convex ℝ s →
        IsExpWaveSpROMKroneckerTrajectoryOn Φ Φ Dhat qhat phat what s →
        ∀ {t t₀ : ℝ}, t ∈ s → t₀ ∈ s → expWavePerturbedEnergy D Φ Φ Dhat (qhat t) (phat t)
          (what t) = expWavePerturbedEnergy D Φ Φ Dhat (qhat t₀) (phat t₀) (what t₀)) := by
  intro D Φ; have hD : D.IsSymm := (Matrix.isSymm_dirichletLaplacian1D m h).neg
  have hΦ : IsColumnOrthonormal Φ := isColumnOrthonormal_dstTruncatedBasis hr
  have hint_eq := intrusiveLinearOp_dstTruncatedBasis_neg_dirichletLaplacian1D hr h
  have hint_symm : (intrusiveLinearOp Φ D).IsSymm := by
    rw [show intrusiveLinearOp Φ D = _ from hint_eq]; exact Matrix.isSymm_diagonal _
  have hint_pd : (-intrusiveLinearOp Φ D).PosDef := by
    have hneg_diag : -intrusiveLinearOp Φ D = Matrix.diagonal fun k : Fin r ↦
        (1 / h ^ 2) * Matrix.poissonTridiagEig m (Fin.castLE hr k) := by
      rw [show intrusiveLinearOp Φ D = _ from hint_eq]
      ext k₁ k₂; by_cases hk : k₁ = k₂ <;> simp [hk, Matrix.diagonal_apply_ne]
    rw [hneg_diag]; exact Matrix.PosDef.diagonal fun k ↦
      mul_pos (by positivity) (Matrix.poissonTridiagEig_pos m (Fin.castLE hr k))
  exact ⟨⟨⟨0, by omega⟩⟩, ⟨⟨0, by omega⟩⟩, hD,
    by simpa [D] using Matrix.posDef_dirichletLaplacian1D m hh, hΦ, hΦ.expWaveBlockBasis hΦ,
    hint_symm, hint_pd, expWaveFOMEnergy_conserved hD,
    fun hDhat ↦ expWavePerturbedEnergy_conserved D hΦ hΦ hDhat⟩

end

end Papers.arxiv_2507_00301

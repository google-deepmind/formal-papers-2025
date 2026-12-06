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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2507_00301.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Energy Conservation and Perturbation Bounds for Structure-Preserving Lift & Learn

This module formalizes the conservation laws, Hadamard–Kronecker reduced-operator identities,
perturbed lifted energy bounds, and concrete intended-domain ROM instantiations from
`arXiv:2507.00301v2`:

- Time-derivative calculus for Euclidean dot products and symmetric quadratic forms.
- Conservation of `conservativeFOMEnergy` and `liftedFOMEnergy`, plus dynamical lifting consistency
  via `energyQuadW1` and `energyQuadW2`.
- Equivalence between `IsSpLiftROMKroneckerTrajectoryOn` and `IsSpLiftROMHadamardTrajectoryOn`.
- Conservation of `romIntrinsicEnergy`, `perturbedLiftedEnergy`, and `intrusiveLiftedEnergy`,
  spectral `L²` operator-norm bounds on `|deltaLiftedEnergy|` and trajectory energy drift, a
  concrete Dirichlet-Laplacian sign counterexample, and a non-constant `r = 2` global trajectory
  instantiation of `perturbedLiftedEnergy_conserved`.

## Main declarations

- `Papers.arxiv_2507_00301.conservativeFOMEnergy_conserved`
- `Papers.arxiv_2507_00301.liftedFOMEnergy_conserved`
- `Papers.arxiv_2507_00301.isSpLiftROMKroneckerTrajectoryOn_iff_hadamard`
- `Papers.arxiv_2507_00301.intrusiveLiftedEnergy_eq`
- `Papers.arxiv_2507_00301.perturbedLiftedEnergy_eq_romIntrinsicEnergy`
- `Papers.arxiv_2507_00301.perturbedLiftedEnergy_conserved`
- `Papers.arxiv_2507_00301.abs_deltaLiftedEnergy_le_opNorm`
- `Papers.arxiv_2507_00301.exists_deltaLiftedEnergy_ne_abs`
- `Papers.arxiv_2507_00301.spLiftROM_dirichlet_instantiation`

## Source correspondence

- `main.tex` (`arXiv:2507.00301v2`):
  - `sec:conservative_model`, `eq:cons_fom` (lines 496–503): nonlinear FOM energy conservation.
  - `sec:splifting_data`, `eq:gen_lift_fom`, `eq: lift_energy` (lines 526–567): lifted FOM energy
    conservation and energy-quadratization lifting consistency.
  - `sec:splifting_opinf`, `eq:learned_lift_rom_odot`, `eq:learned_lift_rom` (lines 572–591):
    Hadamard–Kronecker ROM equivalence.
  - Proposition 1, `eq:pertrubed_energy`, `eq:lift_energy`, Eq. (29) (lines 602–632): conservation
    of `perturbedLiftedEnergy`, intrusive specialization, and `L²` operator-norm perturbation bound.

## Formalization notes

- In `main.tex` lines 629–631 (Eq. (29)), the middle equality writes
  `|\Delta E_{\mathrm{lift}}(\hat{q})| = \frac{1}{2} \hat{q}^\top (\widetilde{D} - \widehat{D})
  \hat{q}` without absolute-value bars around the indefinite quadratic form. The outer bound
  `abs_deltaLiftedEnergy_le_opNorm` holds unconditionally, while `exists_deltaLiftedEnergy_ne_abs`
  exhibits symmetric negative-definite operators `D = -Matrix.dirichletLaplacian1D 2 1` and `Dhat`,
  column-orthonormal `Φ`, and `qhat` for which `deltaLiftedEnergy D Φ Dhat qhat < 0`.
-/

namespace Papers.arxiv_2507_00301

open Matrix
open scoped BigOperators

public section

/-! ### Derivative Calculus for Vector Dot Products and Symmetric Quadratic Forms -/

/-- Product rule for the Euclidean dot product of two differentiable vector-valued curves. -/
theorem hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ v τ) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  simpa only [dotProduct, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hu i).mul (hasDerivAt_pi.mp hv i) :
      HasDerivAt (fun τ ↦ ∑ i : ι, u τ i * v τ i) (∑ i : ι, (u' i * v t i + u t i * v' i)) t)

/-- Time derivative of a constant matrix acting on a differentiable vector-valued curve. -/
theorem hasDerivAt_mulVec {α β : Type*} [Fintype β] (A : Matrix α β ℝ)
    {u : ℝ → β → ℝ} {u' : β → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ A *ᵥ u τ) (A *ᵥ u') t := by
  rw [hasDerivAt_pi]; intro a
  simpa only [Matrix.mulVec, dotProduct] using
    (HasDerivAt.fun_sum fun b _ ↦ (hasDerivAt_pi.mp hu b).const_mul (A a b) :
      HasDerivAt (fun τ ↦ ∑ b : β, A a b * u τ b) (∑ b : β, A a b * u' b) t)

/-- Time derivative of the squared Euclidean norm `τ ↦ w τ ⬝ᵥ w τ`. -/
theorem hasDerivAt_dotProduct_self {ι : Type*} [Fintype ι] {w : ℝ → ι → ℝ} {w' : ι → ℝ} {t : ℝ}
    (hw : HasDerivAt w w' t) : HasDerivAt (fun τ ↦ w τ ⬝ᵥ w τ) (2 * (w t ⬝ᵥ w')) t := by
  convert hasDerivAt_dotProduct hw hw using 1; rw [dotProduct_comm w' (w t)]; ring

/-- Time derivative of the half-squared Euclidean norm `τ ↦ (1 / 2) * (p τ ⬝ᵥ p τ)`. -/
theorem hasDerivAt_half_dotProduct_self {ι : Type*} [Fintype ι] {p : ℝ → ι → ℝ} {p' : ι → ℝ}
    {t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (p τ ⬝ᵥ p τ)) (p t ⬝ᵥ p') t := by
  convert (hasDerivAt_dotProduct_self hp).const_mul (1 / 2 : ℝ) using 1; ring

/-- Adjoint identity for matrix transpose under the Euclidean dot product:
`x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y`. -/
theorem dotProduct_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) : x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Time derivative of `τ ↦ (1 / 2) * (q τ ⬝ᵥ (D *ᵥ q τ))` for symmetric `D`. -/
theorem hasDerivAt_half_symm_quadForm {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {q : ℝ → ι → ℝ} {q' : ι → ℝ} {t : ℝ} (hD : D.IsSymm) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (q τ ⬝ᵥ (D *ᵥ q τ))) ((D *ᵥ q t) ⬝ᵥ q') t := by
  convert (hasDerivAt_dotProduct hq (hasDerivAt_mulVec D hq)).const_mul (1 / 2 : ℝ) using 1
  have hsymm : q t ⬝ᵥ (D *ᵥ q') = (D *ᵥ q t) ⬝ᵥ q' := by
    rw [← hD.eq, dotProduct_transpose_mulVec, hD.eq]
  rw [dotProduct_comm q' (D *ᵥ q t), hsymm]; ring

private lemma eq_of_hasDerivAt_zero_on_convex {f : ℝ → ℝ} {s : Set ℝ} {t t₀ : ℝ}
    (hs : Convex ℝ s) (hf : ∀ τ ∈ s, HasDerivAt f 0 τ) (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    f t = f t₀ := by
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ (0 : ℝ))
    (C := 0) (fun τ hτ ↦ (hf τ hτ).hasDerivWithinAt) (fun _ _ ↦ by simp) hs ht₀ ht
  rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-! ### Space-Discretized Nonlinear Conservative FOM Energy Conservation -/

/-- Zero time derivative of `conservativeFOMEnergy` along trajectories of the space-discretized
nonlinear conservative full-order model when `D` is symmetric and `g' = f_non`. -/
theorem hasDerivAt_conservativeFOMEnergy_zero {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {g f_non : ℝ → ℝ} {q p : ℝ → ι → ℝ} {s : Set ℝ} {t : ℝ} (hD : D.IsSymm)
    (hg : ∀ x, HasDerivAt g (f_non x) x) (htraj : IsConservativeFOMTrajectoryOn D f_non q p s)
    (ht : t ∈ s) : HasDerivAt (fun τ ↦ conservativeFOMEnergy D g (q τ) (p τ)) 0 t := by
  obtain ⟨hq, hp⟩ := (isConservativeFOMTrajectoryOn_iff D f_non q p s).mp htraj t ht
  simp_rw [conservativeFOMEnergy_def]
  have hpot : HasDerivAt (fun τ ↦ ∑ i : ι, g (q τ i)) ((fun i ↦ f_non (q t i)) ⬝ᵥ p t) t := by
    rw [dotProduct]; exact HasDerivAt.fun_sum fun i _ ↦ (hg (q t i)).comp t (hasDerivAt_pi.mp hq i)
  convert ((hasDerivAt_half_dotProduct_self hp).sub (hasDerivAt_half_symm_quadForm hD hq)).add hpot
    using 1
  rw [dotProduct_sub, dotProduct_comm (p t) (D *ᵥ q t),
    dotProduct_comm (p t) (fun i ↦ f_non (q t i))]; ring

/-- Conservation of `conservativeFOMEnergy` across any convex time domain `s`. -/
theorem conservativeFOMEnergy_conserved {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    {g f_non : ℝ → ℝ} {q p : ℝ → ι → ℝ} {s : Set ℝ} {t t₀ : ℝ} (hD : D.IsSymm)
    (hg : ∀ x, HasDerivAt g (f_non x) x) (htraj : IsConservativeFOMTrajectoryOn D f_non q p s)
    (hs : Convex ℝ s) (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    conservativeFOMEnergy D g (q t) (p t) = conservativeFOMEnergy D g (q t₀) (p t₀) :=
  eq_of_hasDerivAt_zero_on_convex hs
    (fun _ hτ ↦ hasDerivAt_conservativeFOMEnergy_zero hD hg htraj hτ) ht ht₀

/-! ### Lifted Quadratic FOM Energy Conservation and Lifting Consistency -/

/-- Zero time derivative of `liftedFOMEnergy` along trajectories of the quadratic lifted FOM. -/
theorem hasDerivAt_liftedFOMEnergy_zero {ι : Type*} {m : ℕ} [Fintype ι] {κ κ_bar : ℝ}
    {D : Matrix ι ι ℝ} {α_q : Fin (m + 1) → ℝ} {α_w : Fin (m + 1) → Fin (m + 2) → ℝ}
    {q p : ℝ → ι → ℝ} {w : Fin (m + 2) → ℝ → ι → ℝ} {s : Set ℝ} {t : ℝ} (hκ : κ ≠ 0)
    (hD : D.IsSymm) (htraj : IsLiftedFOMTrajectoryOn κ κ_bar D α_q α_w q p w s)
    (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ liftedFOMEnergy κ D (q τ) (p τ) (fun k ↦ w k τ)) 0 t := by
  obtain ⟨hq, hp, hw0, -⟩ :=
    (isLiftedFOMTrajectoryOn_iff κ κ_bar D α_q α_w q p w s).mp htraj t ht
  simp_rw [liftedFOMEnergy_def]
  convert ((hasDerivAt_half_dotProduct_self hp).sub (hasDerivAt_half_symm_quadForm hD hq)).add
    ((hasDerivAt_dotProduct_self hw0).const_mul (1 / κ ^ 2)) using 1
  have hsmul : (1 / κ ^ 2) * (2 * (w 0 t ⬝ᵥ ((κ ^ 2 * κ_bar / 2) • (w 1 t * p t)))) =
      κ_bar * (w 0 t ⬝ᵥ (w 1 t * p t)) := by
    rw [dotProduct_smul, smul_eq_mul]
    field_simp [hκ]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hsmul, dotProduct_comm (p t) (D *ᵥ q t),
    dotProduct_entrywiseMul_rotate (p t) (w 0 t) (w 1 t)]
  ring

/-- Conservation of `liftedFOMEnergy` across any convex time domain `s`. -/
theorem liftedFOMEnergy_conserved {ι : Type*} {m : ℕ} [Fintype ι] {κ κ_bar : ℝ}
    {D : Matrix ι ι ℝ} {α_q : Fin (m + 1) → ℝ} {α_w : Fin (m + 1) → Fin (m + 2) → ℝ}
    {q p : ℝ → ι → ℝ} {w : Fin (m + 2) → ℝ → ι → ℝ} {s : Set ℝ} {t t₀ : ℝ} (hκ : κ ≠ 0)
    (hD : D.IsSymm) (htraj : IsLiftedFOMTrajectoryOn κ κ_bar D α_q α_w q p w s)
    (hs : Convex ℝ s) (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    liftedFOMEnergy κ D (q t) (p t) (fun k ↦ w k t) =
      liftedFOMEnergy κ D (q t₀) (p t₀) (fun k ↦ w k t₀) :=
  eq_of_hasDerivAt_zero_on_convex hs
    (fun _ hτ ↦ hasDerivAt_liftedFOMEnergy_zero hκ hD htraj hτ) ht ht₀

/-- Pointwise energy-quadratization consistency between `liftedFOMEnergy` and
`conservativeFOMEnergy` when `κ ≠ 0`, `0 ≤ g (q i)`, and `w 0 i = energyQuadW1 κ g (q i)`. -/
theorem liftedFOMEnergy_eq_conservativeFOMEnergy {ι : Type*} {m : ℕ} [Fintype ι]
    (κ : ℝ) (hκ : κ ≠ 0) (D : Matrix ι ι ℝ) (g : ℝ → ℝ) (q p : ι → ℝ)
    (w : Fin (m + 2) → ι → ℝ) (hg_nonneg : ∀ i : ι, 0 ≤ g (q i))
    (hw0 : ∀ i : ι, w 0 i = energyQuadW1 κ g (q i)) :
    liftedFOMEnergy κ D q p w = conservativeFOMEnergy D g q p := by
  rw [liftedFOMEnergy_def, conservativeFOMEnergy_def]; congr 1
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hw0 i, ← sq, inv_sq_mul_energyQuadW1_sq hκ (hg_nonneg i)]

/-- Dynamical lifting consistency: a conservative FOM trajectory on `0 < g (q t i)` lifts via
`energyQuadW1` and `energyQuadW2` (with nonzero `κ, κ_bar` and quadratically closed higher
auxiliary variables) to a lifted FOM trajectory with identical energy. -/
theorem isLiftedFOMTrajectoryOn_of_conservativeFOM {ι : Type*} {m : ℕ} [Fintype ι]
    {κ κ_bar : ℝ} {D : Matrix ι ι ℝ} {g f_non : ℝ → ℝ} {α_q : Fin (m + 1) → ℝ}
    {α_w : Fin (m + 1) → Fin (m + 2) → ℝ} {q p : ℝ → ι → ℝ} {w : Fin (m + 2) → ℝ → ι → ℝ}
    {s : Set ℝ} (hκ : κ ≠ 0) (hκ_bar : κ_bar ≠ 0) (hg : ∀ x, HasDerivAt g (f_non x) x)
    (htraj : IsConservativeFOMTrajectoryOn D f_non q p s)
    (hg_pos : ∀ t ∈ s, ∀ i : ι, 0 < g (q t i)) (hw0 : w 0 = fun t i ↦ energyQuadW1 κ g (q t i))
    (hw1 : ∀ t ∈ s, ∀ i : ι, w 1 t i = energyQuadW2 κ κ_bar g f_non (q t i))
    (hw_succ : ∀ t ∈ s, ∀ j : Fin (m + 1),
      HasDerivAt (w j.succ) ((α_q j • q t + ∑ i : Fin (m + 2), α_w j i • w i t) * p t) t) :
    IsLiftedFOMTrajectoryOn κ κ_bar D α_q α_w q p w s ∧
      ∀ t ∈ s,
        liftedFOMEnergy κ D (q t) (p t) (fun k ↦ w k t) =
          conservativeFOMEnergy D g (q t) (p t) := by
  refine ⟨(isLiftedFOMTrajectoryOn_iff κ κ_bar D α_q α_w q p w s).mpr fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · obtain ⟨hq, hp⟩ := (isConservativeFOMTrajectoryOn_iff D f_non q p s).mp htraj t ht
    refine ⟨hq, ?_, ?_, hw_succ t ht⟩
    · have hprod : κ_bar • (w 0 t * w 1 t) = fun i ↦ f_non (q t i) := by
        ext i
        rw [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hw0, hw1 t ht i,
          energyQuadW1_mul_W2 hκ hκ_bar (hg_pos t ht i)]
      rwa [hprod]
    · rw [hw0, hasDerivAt_pi]; intro i
      simpa only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hw1 t ht i, mul_assoc] using
        hasDerivAt_energyQuadW1 (q := fun τ ↦ q τ i) (p := fun τ ↦ p τ i)
          hκ_bar (hg_pos t ht i) (hg (q t i)) (hasDerivAt_pi.mp hq i)
  · exact liftedFOMEnergy_eq_conservativeFOMEnergy κ hκ D g (q t) (p t) (fun k ↦ w k t)
      (fun i ↦ (hg_pos t ht i).le) (fun i ↦ congr_fun (congr_fun hw0 t) i)

/-! ### Hadamard–Kronecker Reduced-Order Model Equivalence -/

/-- Action of `spLiftHp` on a Kronecker product vector. -/
theorem spLiftHp_mulVec_vecKronecker {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (κ_bar : ℝ) (Φ V₁ V₂ : Matrix ι ρ ℝ) (w₁ w₂ : ρ → ℝ) :
    spLiftHp κ_bar Φ V₁ V₂ *ᵥ vecKronecker w₁ w₂ =
      (-κ_bar) • (Φᵀ *ᵥ ((V₁ *ᵥ w₁) * (V₂ *ᵥ w₂))) := by
  rw [spLiftHp_def, Matrix.smul_mulVec, quadCrossOp_mulVec_vecKronecker]

/-- Action of `spLiftHw1` on a Kronecker product vector. -/
theorem spLiftHw1_mulVec_vecKronecker {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (κ κ_bar : ℝ) (Φ V₁ V₂ : Matrix ι ρ ℝ) (w₂ phat : ρ → ℝ) :
    spLiftHw1 κ κ_bar Φ V₁ V₂ *ᵥ vecKronecker w₂ phat =
      (κ ^ 2 * κ_bar / 2) • (V₁ᵀ *ᵥ ((V₂ *ᵥ w₂) * (Φ *ᵥ phat))) := by
  rw [spLiftHw1_def, Matrix.smul_mulVec, quadCrossOp_mulVec_vecKronecker]

/-- Action of `spLiftHwq` on a Kronecker product vector. -/
theorem spLiftHwq_mulVec_vecKronecker {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (α_j : ℝ) (Φ V_j : Matrix ι ρ ℝ) (qhat phat : ρ → ℝ) :
    spLiftHwq α_j Φ V_j *ᵥ vecKronecker qhat phat =
      α_j • (V_jᵀ *ᵥ ((Φ *ᵥ qhat) * (Φ *ᵥ phat))) := by
  rw [spLiftHwq_def, Matrix.smul_mulVec, quadCrossOp_mulVec_vecKronecker]

/-- Action of `spLiftHww` on a Kronecker product vector. -/
theorem spLiftHww_mulVec_vecKronecker {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (α_ji : ℝ) (Φ V_j V_i : Matrix ι ρ ℝ) (what_i phat : ρ → ℝ) :
    spLiftHww α_ji Φ V_j V_i *ᵥ vecKronecker what_i phat =
      α_ji • (V_jᵀ *ᵥ ((V_i *ᵥ what_i) * (Φ *ᵥ phat))) := by
  rw [spLiftHww_def, Matrix.smul_mulVec, quadCrossOp_mulVec_vecKronecker]

/-- Equivalence between the Kronecker-operator formulation and the projected Hadamard-product
formulation of the structure-preserving Lift & Learn reduced-order model. -/
theorem isSpLiftROMKroneckerTrajectoryOn_iff_hadamard {ι ρ : Type*} {m : ℕ}
    [Fintype ι] [Fintype ρ] (κ κ_bar : ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (α_q : Fin (m + 1) → ℝ) (α_w : Fin (m + 1) → Fin (m + 2) → ℝ) (Dhat : Matrix ρ ρ ℝ)
    (qhat phat : ℝ → ρ → ℝ) (what : Fin (m + 2) → ℝ → ρ → ℝ) (s : Set ℝ) :
    IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s ↔
      IsSpLiftROMHadamardTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s := by
  rw [isSpLiftROMKroneckerTrajectoryOn_iff, isSpLiftROMHadamardTrajectoryOn_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · rw [spLiftHp_mulVec_vecKronecker, neg_smul, sub_eq_add_neg]
  · rw [spLiftHw1_mulVec_vecKronecker]
  · refine forall_congr' fun j ↦ ?_
    have hrhs :
        spLiftHwq (α_q j) Φ (V j.succ) *ᵥ vecKronecker (qhat t) (phat t) +
            ∑ i : Fin (m + 2),
              spLiftHww (α_w j i) Φ (V j.succ) (V i) *ᵥ vecKronecker (what i t) (phat t) =
          (V j.succ)ᵀ *ᵥ
            ((α_q j • (Φ *ᵥ qhat t) + ∑ i : Fin (m + 2), α_w j i • (V i *ᵥ what i t)) *
              (Φ *ᵥ phat t)) := by
      have hvec :
          (α_q j • (Φ *ᵥ qhat t) + ∑ i : Fin (m + 2), α_w j i • (V i *ᵥ what i t)) *
              (Φ *ᵥ phat t) =
            α_q j • ((Φ *ᵥ qhat t) * (Φ *ᵥ phat t)) +
              ∑ i : Fin (m + 2), α_w j i • ((V i *ᵥ what i t) * (Φ *ᵥ phat t)) := by
        ext l
        simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          add_mul, Finset.sum_mul, mul_assoc]
      rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, ← spLiftHwq_mulVec_vecKronecker,
        ← Matrix.mulVecLin_apply ((V j.succ)ᵀ), map_sum]
      simp_rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, spLiftHww_mulVec_vecKronecker]
    rw [hrhs]

/-! ### Perturbed Lifted FOM Energy Conservation -/

/-- Under column-orthonormality of `Φ` and `V 0`, `intrusiveLiftedEnergy` reduces to the quadratic
form in `(qhat, phat, what 0)` governed by `intrusiveLinearOp Φ D`. -/
theorem intrusiveLiftedEnergy_eq {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (κ : ℝ) (D : Matrix ι ι ℝ) {Φ : Matrix ι ρ ℝ} {V : Fin (m + 2) → Matrix ι ρ ℝ}
    (hΦ : IsColumnOrthonormal Φ) (hV0 : IsColumnOrthonormal (V 0))
    (qhat phat : ρ → ℝ) (what : Fin (m + 2) → ρ → ℝ) :
    intrusiveLiftedEnergy κ D Φ V qhat phat what =
      (1 / 2 : ℝ) * (phat ⬝ᵥ phat) - (1 / 2 : ℝ) * (qhat ⬝ᵥ (intrusiveLinearOp Φ D *ᵥ qhat)) +
        (1 / κ ^ 2) * (what 0 ⬝ᵥ what 0) := by
  rw [intrusiveLiftedEnergy_def, liftedFOMEnergy_def, intrusiveLinearOp_def,
    hΦ.dotProduct_mulVec phat phat, hV0.dotProduct_mulVec (what 0) (what 0)]
  rw [← dotProduct_transpose_mulVec Φ qhat (D *ᵥ (Φ *ᵥ qhat)), Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Under column-orthonormality of `Φ` and `V 0`, `perturbedLiftedEnergy` equals the intrinsic
reduced quadratic energy `romIntrinsicEnergy`. -/
theorem perturbedLiftedEnergy_eq_romIntrinsicEnergy {ι ρ : Type*} {m : ℕ}
    [Fintype ι] [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (D : Matrix ι ι ℝ) {Φ : Matrix ι ρ ℝ}
    {V : Fin (m + 2) → Matrix ι ρ ℝ} (hΦ : IsColumnOrthonormal Φ)
    (hV0 : IsColumnOrthonormal (V 0)) (Dhat : Matrix ρ ρ ℝ) (qhat phat : ρ → ℝ)
    (what : Fin (m + 2) → ρ → ℝ) :
    perturbedLiftedEnergy κ D Φ V Dhat qhat phat what =
      romIntrinsicEnergy κ Dhat qhat phat what := by
  rw [perturbedLiftedEnergy_def, intrusiveLiftedEnergy_eq κ D hΦ hV0, deltaLiftedEnergy_def,
    romIntrinsicEnergy_def, Matrix.sub_mulVec, dotProduct_sub]; ring

/-- For symmetric `Dhat` and nonzero `κ`, `romIntrinsicEnergy` has zero time derivative along every
trajectory of `IsSpLiftROMKroneckerTrajectoryOn`. -/
theorem hasDerivAt_romIntrinsicEnergy_zero {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    {κ κ_bar : ℝ} {Φ : Matrix ι ρ ℝ} {V : Fin (m + 2) → Matrix ι ρ ℝ}
    {α_q : Fin (m + 1) → ℝ} {α_w : Fin (m + 1) → Fin (m + 2) → ℝ}
    {Dhat : Matrix ρ ρ ℝ} {qhat phat : ℝ → ρ → ℝ}
    {what : Fin (m + 2) → ℝ → ρ → ℝ} {s : Set ℝ} {t : ℝ} (hκ : κ ≠ 0) (hDhat : Dhat.IsSymm)
    (htraj : IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s)
    (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ romIntrinsicEnergy κ Dhat (qhat τ) (phat τ) (fun i ↦ what i τ)) 0 t := by
  have hhad :=
    (isSpLiftROMKroneckerTrajectoryOn_iff_hadamard κ κ_bar Φ V α_q α_w Dhat qhat phat what s).mp
      htraj
  obtain ⟨hq, hp, hw0, -⟩ :=
    (isSpLiftROMHadamardTrajectoryOn_iff κ κ_bar Φ V α_q α_w Dhat qhat phat what s).mp hhad t ht
  simp_rw [romIntrinsicEnergy_def]
  convert ((hasDerivAt_half_dotProduct_self hp).sub (hasDerivAt_half_symm_quadForm hDhat hq)).add
    ((hasDerivAt_dotProduct_self hw0).const_mul (1 / κ ^ 2)) using 1
  have hsmul :
      (1 / κ ^ 2) *
          (2 * (what 0 t ⬝ᵥ
            ((κ ^ 2 * κ_bar / 2) • ((V 0)ᵀ *ᵥ ((V 1 *ᵥ what 1 t) * (Φ *ᵥ phat t)))))) =
        κ_bar * (what 0 t ⬝ᵥ ((V 0)ᵀ *ᵥ ((V 1 *ᵥ what 1 t) * (Φ *ᵥ phat t)))) := by
    rw [dotProduct_smul, smul_eq_mul]
    field_simp [hκ]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hsmul,
    dotProduct_comm (phat t) (Dhat *ᵥ qhat t),
    dotProduct_transpose_mulVec Φ (phat t) ((V 0 *ᵥ what 0 t) * (V 1 *ᵥ what 1 t)),
    dotProduct_transpose_mulVec (V 0) (what 0 t) ((V 1 *ᵥ what 1 t) * (Φ *ᵥ phat t)),
    dotProduct_entrywiseMul_rotate (Φ *ᵥ phat t) (V 0 *ᵥ what 0 t) (V 1 *ᵥ what 1 t)]
  ring

/-- Conservation of `romIntrinsicEnergy` across any convex time domain `s` when `κ ≠ 0` and
`Dhat` is symmetric. -/
theorem romIntrinsicEnergy_conserved {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    {κ κ_bar : ℝ} {Φ : Matrix ι ρ ℝ} {V : Fin (m + 2) → Matrix ι ρ ℝ}
    {α_q : Fin (m + 1) → ℝ} {α_w : Fin (m + 1) → Fin (m + 2) → ℝ}
    {Dhat : Matrix ρ ρ ℝ} {qhat phat : ℝ → ρ → ℝ}
    {what : Fin (m + 2) → ℝ → ρ → ℝ} {s : Set ℝ} {t t₀ : ℝ} (hκ : κ ≠ 0) (hDhat : Dhat.IsSymm)
    (htraj : IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s)
    (hs : Convex ℝ s) (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    romIntrinsicEnergy κ Dhat (qhat t) (phat t) (fun i ↦ what i t) =
      romIntrinsicEnergy κ Dhat (qhat t₀) (phat t₀) (fun i ↦ what i t₀) :=
  eq_of_hasDerivAt_zero_on_convex hs
    (fun _ hτ ↦ hasDerivAt_romIntrinsicEnergy_zero hκ hDhat htraj hτ) ht ht₀

/-- Under nonzero `κ`, column-orthonormality of `Φ` and `V 0`, and symmetry of `Dhat`,
`perturbedLiftedEnergy` has zero time derivative along every structure-preserving Lift & Learn
ROM trajectory. -/
theorem hasDerivAt_perturbedLiftedEnergy_zero {ι ρ : Type*} {m : ℕ}
    [Fintype ι] [Fintype ρ] [DecidableEq ρ] {κ κ_bar : ℝ} (D : Matrix ι ι ℝ)
    {Φ : Matrix ι ρ ℝ} {V : Fin (m + 2) → Matrix ι ρ ℝ} {α_q : Fin (m + 1) → ℝ}
    {α_w : Fin (m + 1) → Fin (m + 2) → ℝ} {Dhat : Matrix ρ ρ ℝ} {qhat phat : ℝ → ρ → ℝ}
    {what : Fin (m + 2) → ℝ → ρ → ℝ} {s : Set ℝ} {t : ℝ} (hκ : κ ≠ 0)
    (hΦ : IsColumnOrthonormal Φ) (hV0 : IsColumnOrthonormal (V 0)) (hDhat : Dhat.IsSymm)
    (htraj : IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s)
    (ht : t ∈ s) :
    HasDerivAt
      (fun τ ↦ perturbedLiftedEnergy κ D Φ V Dhat (qhat τ) (phat τ) (fun i ↦ what i τ)) 0 t := by
  have heq :
      (fun τ ↦ perturbedLiftedEnergy κ D Φ V Dhat (qhat τ) (phat τ) (fun i ↦ what i τ)) =
        fun τ ↦ romIntrinsicEnergy κ Dhat (qhat τ) (phat τ) (fun i ↦ what i τ) :=
    funext fun τ ↦
      perturbedLiftedEnergy_eq_romIntrinsicEnergy κ D hΦ hV0 Dhat (qhat τ) (phat τ)
        (fun i ↦ what i τ)
  rw [heq]; exact hasDerivAt_romIntrinsicEnergy_zero hκ hDhat htraj ht

/-- Conservation of `perturbedLiftedEnergy` across any convex time domain `s` along trajectories of
the structure-preserving Lift & Learn ROM with nonzero `κ`, column-orthonormal `Φ`, `V 0`, and
symmetric `Dhat`. -/
theorem perturbedLiftedEnergy_conserved {ι ρ : Type*} {m : ℕ}
    [Fintype ι] [Fintype ρ] [DecidableEq ρ] {κ κ_bar : ℝ} (D : Matrix ι ι ℝ)
    {Φ : Matrix ι ρ ℝ} {V : Fin (m + 2) → Matrix ι ρ ℝ} {α_q : Fin (m + 1) → ℝ}
    {α_w : Fin (m + 1) → Fin (m + 2) → ℝ} {Dhat : Matrix ρ ρ ℝ} {qhat phat : ℝ → ρ → ℝ}
    {what : Fin (m + 2) → ℝ → ρ → ℝ} {s : Set ℝ} {t t₀ : ℝ} (hκ : κ ≠ 0)
    (hΦ : IsColumnOrthonormal Φ) (hV0 : IsColumnOrthonormal (V 0)) (hDhat : Dhat.IsSymm)
    (htraj : IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s)
    (hs : Convex ℝ s) (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    perturbedLiftedEnergy κ D Φ V Dhat (qhat t) (phat t) (fun i ↦ what i t) =
      perturbedLiftedEnergy κ D Φ V Dhat (qhat t₀) (phat t₀) (fun i ↦ what i t₀) :=
  eq_of_hasDerivAt_zero_on_convex hs
    (fun _ hτ ↦ hasDerivAt_perturbedLiftedEnergy_zero D hκ hΦ hV0 hDhat htraj hτ) ht ht₀

/-! ### Intrusive Projection, Operator-Norm Perturbation Bound, and Sign Counterexample -/

/-- Intrusive Galerkin projection `intrusiveLinearOp Φ D = Φᵀ D Φ` preserves symmetry of `D`. -/
theorem intrusiveLinearOp_isSymm {ι ρ : Type*} [Fintype ι] (Φ : Matrix ι ρ ℝ) {D : Matrix ι ι ℝ}
    (hD : D.IsSymm) : (intrusiveLinearOp Φ D).IsSymm := by
  rw [Matrix.IsSymm, intrusiveLinearOp_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hD.eq, Matrix.mul_assoc]

@[simp]
theorem deltaLiftedEnergy_intrusive_eq_zero {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (qhat : ρ → ℝ) :
    deltaLiftedEnergy D Φ (intrusiveLinearOp Φ D) qhat = 0 := by simp [deltaLiftedEnergy_def]

@[simp]
theorem perturbedLiftedEnergy_intrusive_eq {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    (κ : ℝ) (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (qhat phat : ρ → ℝ) (what : Fin (m + 2) → ρ → ℝ) :
    perturbedLiftedEnergy κ D Φ V (intrusiveLinearOp Φ D) qhat phat what =
      intrusiveLiftedEnergy κ D Φ V qhat phat what := by
  rw [perturbedLiftedEnergy_def, deltaLiftedEnergy_intrusive_eq_zero, add_zero]

/-- Exact conservation of `intrusiveLiftedEnergy` when `Dhat = intrusiveLinearOp Φ D`, `κ ≠ 0`,
and `D` is symmetric. -/
theorem intrusiveLiftedEnergy_conserved {ι ρ : Type*} {m : ℕ}
    [Fintype ι] [Fintype ρ] [DecidableEq ρ] {κ κ_bar : ℝ} {D : Matrix ι ι ℝ}
    {Φ : Matrix ι ρ ℝ} {V : Fin (m + 2) → Matrix ι ρ ℝ} {α_q : Fin (m + 1) → ℝ}
    {α_w : Fin (m + 1) → Fin (m + 2) → ℝ} {qhat phat : ℝ → ρ → ℝ}
    {what : Fin (m + 2) → ℝ → ρ → ℝ} {s : Set ℝ} {t t₀ : ℝ} (hκ : κ ≠ 0) (hD : D.IsSymm)
    (hΦ : IsColumnOrthonormal Φ) (hV0 : IsColumnOrthonormal (V 0))
    (htraj : IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w
      (intrusiveLinearOp Φ D) qhat phat what s)
    (hs : Convex ℝ s) (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    intrusiveLiftedEnergy κ D Φ V (qhat t) (phat t) (fun i ↦ what i t) =
      intrusiveLiftedEnergy κ D Φ V (qhat t₀) (phat t₀) (fun i ↦ what i t₀) := by
  simpa only [perturbedLiftedEnergy_intrusive_eq] using
    perturbedLiftedEnergy_conserved D hκ hΦ hV0 (intrusiveLinearOp_isSymm Φ hD) htraj hs ht ht₀

/-- Exact drift of `intrusiveLiftedEnergy` along an sp Lift & Learn ROM trajectory equals the
negated increment of `deltaLiftedEnergy`. -/
theorem intrusiveLiftedEnergy_sub_eq_deltaLiftedEnergy_sub {ι ρ : Type*} {m : ℕ}
    [Fintype ι] [Fintype ρ] [DecidableEq ρ] {κ κ_bar : ℝ} (D : Matrix ι ι ℝ)
    {Φ : Matrix ι ρ ℝ} {V : Fin (m + 2) → Matrix ι ρ ℝ} {α_q : Fin (m + 1) → ℝ}
    {α_w : Fin (m + 1) → Fin (m + 2) → ℝ} {Dhat : Matrix ρ ρ ℝ} {qhat phat : ℝ → ρ → ℝ}
    {what : Fin (m + 2) → ℝ → ρ → ℝ} {s : Set ℝ} {t t₀ : ℝ} (hκ : κ ≠ 0)
    (hΦ : IsColumnOrthonormal Φ) (hV0 : IsColumnOrthonormal (V 0)) (hDhat : Dhat.IsSymm)
    (htraj : IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s)
    (hs : Convex ℝ s) (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    intrusiveLiftedEnergy κ D Φ V (qhat t) (phat t) (fun i ↦ what i t) -
        intrusiveLiftedEnergy κ D Φ V (qhat t₀) (phat t₀) (fun i ↦ what i t₀) =
      deltaLiftedEnergy D Φ Dhat (qhat t₀) - deltaLiftedEnergy D Φ Dhat (qhat t) := by
  have hcons := perturbedLiftedEnergy_conserved D hκ hΦ hV0 hDhat htraj hs ht ht₀
  simp only [perturbedLiftedEnergy_def] at hcons; linarith

/-- Euclidean continuous-linear-map operator-norm bound on `|deltaLiftedEnergy D Φ Dhat qhat|`. -/
theorem abs_deltaLiftedEnergy_le_toEuclideanCLM {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat : ρ → ℝ) :
    |deltaLiftedEnergy D Φ Dhat qhat| ≤
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (intrusiveLinearOp Φ D - Dhat)‖ *
        ‖(WithLp.toLp 2 qhat : EuclideanSpace ℝ ρ)‖ ^ 2 := by
  let x : EuclideanSpace ℝ ρ := WithLp.toLp 2 qhat
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (intrusiveLinearOp Φ D - Dhat)
  rw [deltaLiftedEnergy_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Matrix.inner_toEuclideanCLM (intrusiveLinearOp Φ D - Dhat) x x]
  have hcs : |inner ℝ x (T x)| ≤ ‖T‖ * ‖x‖ ^ 2 := calc
    |inner ℝ x (T x)| ≤ ‖x‖ * ‖T x‖ := abs_real_inner_le_norm x (T x)
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring
  linarith

section L2OperatorBound

open scoped Matrix.Norms.L2Operator

/-- Spectral `L²` operator-norm bound on the energy perturbation:
`|deltaLiftedEnergy D Φ Dhat qhat| ≤ (1 / 2) * ‖intrusiveLinearOp Φ D - Dhat‖ * ‖qhat‖₂²`. -/
theorem abs_deltaLiftedEnergy_le_opNorm {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat : ρ → ℝ) :
    |deltaLiftedEnergy D Φ Dhat qhat| ≤
      (1 / 2 : ℝ) * ‖intrusiveLinearOp Φ D - Dhat‖ *
        ‖(WithLp.toLp 2 qhat : EuclideanSpace ℝ ρ)‖ ^ 2 := by
  simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
    abs_deltaLiftedEnergy_le_toEuclideanCLM D Φ Dhat qhat

/-- Trajectory-level bound on the drift of `intrusiveLiftedEnergy` in terms of the `L²` operator
discrepancy `‖intrusiveLinearOp Φ D - Dhat‖`. -/
theorem abs_intrusiveLiftedEnergy_sub_le_opNorm {ι ρ : Type*} {m : ℕ}
    [Fintype ι] [Fintype ρ] [DecidableEq ρ] {κ κ_bar : ℝ} (D : Matrix ι ι ℝ)
    {Φ : Matrix ι ρ ℝ} {V : Fin (m + 2) → Matrix ι ρ ℝ} {α_q : Fin (m + 1) → ℝ}
    {α_w : Fin (m + 1) → Fin (m + 2) → ℝ} {Dhat : Matrix ρ ρ ℝ} {qhat phat : ℝ → ρ → ℝ}
    {what : Fin (m + 2) → ℝ → ρ → ℝ} {s : Set ℝ} {t t₀ : ℝ} (hκ : κ ≠ 0)
    (hΦ : IsColumnOrthonormal Φ) (hV0 : IsColumnOrthonormal (V 0)) (hDhat : Dhat.IsSymm)
    (htraj : IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s)
    (hs : Convex ℝ s) (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    |intrusiveLiftedEnergy κ D Φ V (qhat t) (phat t) (fun i ↦ what i t) -
        intrusiveLiftedEnergy κ D Φ V (qhat t₀) (phat t₀) (fun i ↦ what i t₀)| ≤
      (1 / 2 : ℝ) * ‖intrusiveLinearOp Φ D - Dhat‖ *
        (‖(WithLp.toLp 2 (qhat t) : EuclideanSpace ℝ ρ)‖ ^ 2 +
          ‖(WithLp.toLp 2 (qhat t₀) : EuclideanSpace ℝ ρ)‖ ^ 2) := by
  rw [intrusiveLiftedEnergy_sub_eq_deltaLiftedEnergy_sub D hκ hΦ hV0 hDhat htraj hs ht ht₀]
  have htri := abs_sub (deltaLiftedEnergy D Φ Dhat (qhat t₀)) (deltaLiftedEnergy D Φ Dhat (qhat t))
  have hb₀ := abs_deltaLiftedEnergy_le_opNorm D Φ Dhat (qhat t₀)
  have hb₁ := abs_deltaLiftedEnergy_le_opNorm D Φ Dhat (qhat t)
  linarith

end L2OperatorBound

/-- Concrete finite-difference Dirichlet-Laplacian witness (`D = -Matrix.dirichletLaplacian1D 2 1`)
showing that `deltaLiftedEnergy D Φ Dhat qhat` can be strictly negative under symmetric negative-
definite `D` and `Dhat` and column-orthonormal `Φ`, so its absolute value differs from the raw
quadratic form. -/
theorem exists_deltaLiftedEnergy_ne_abs :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (Φ : Matrix (Fin 2) (Fin 1) ℝ)
      (Dhat : Matrix (Fin 1) (Fin 1) ℝ) (qhat : Fin 1 → ℝ),
      D.IsSymm ∧ (-D).PosDef ∧ IsColumnOrthonormal Φ ∧ Dhat.IsSymm ∧ (-Dhat).PosDef ∧
        deltaLiftedEnergy D Φ Dhat qhat < 0 ∧
        |deltaLiftedEnergy D Φ Dhat qhat| ≠
          (1 / 2 : ℝ) * (qhat ⬝ᵥ ((intrusiveLinearOp Φ D - Dhat) *ᵥ qhat)) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.dirichletLaplacian1D 2 1
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
  let Dhat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let qhat : Fin 1 → ℝ := fun _ ↦ 1
  have hval : deltaLiftedEnergy D Φ Dhat qhat = -(1 / 2 : ℝ) := by
    simp [deltaLiftedEnergy_def, intrusiveLinearOp_def, D, Φ, Dhat, qhat,
      Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, Matrix.mulVec,
      Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨D, Φ, Dhat, qhat, (Matrix.isSymm_dirichletLaplacian1D 2 1).neg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [D] using Matrix.posDef_dirichletLaplacian1D 2 one_ne_zero
  · rw [isColumnOrthonormal_iff]; ext a b; fin_cases a; fin_cases b; simp [Φ, Matrix.mul_apply]
  · ext a b; fin_cases a; fin_cases b; rfl
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext a b; fin_cases a; fin_cases b; simp [Dhat]) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    simpa [Dhat, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using mul_self_pos.mpr hx0
  · linarith
  · rw [← deltaLiftedEnergy_def, hval, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num

/-! ### Joint `r = 2` Non-Constant Trajectory Instantiation on `Fin 4` -/

private def dirichletTwoColBasis : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i r ↦ if i.1 = r.1 then 1 else 0

private lemma isColumnOrthonormal_dirichletTwoColBasis :
    IsColumnOrthonormal dirichletTwoColBasis := by
  rw [isColumnOrthonormal_iff]; ext r₁ r₂
  fin_cases r₁ <;> fin_cases r₂ <;>
    simp [dirichletTwoColBasis, Matrix.mul_apply, Fin.sum_univ_four]

private lemma dirichletTwoColBasis_quad_mulVec (u v : Fin 2 → ℝ) :
    dirichletTwoColBasisᵀ *ᵥ ((dirichletTwoColBasis *ᵥ u) * (dirichletTwoColBasis *ᵥ v)) =
      u * v := by
  ext r; fin_cases r <;>
    simp [dirichletTwoColBasis, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.mul_apply, Fin.sum_univ_four]

/-- Concrete `r = 2` non-constant global smooth trajectory instantiation on the `Fin 4`
Dirichlet-Laplacian grid (`D = -Matrix.dirichletLaplacian1D 4 1`, `m = 0`) for any nonzero
lifting parameters `κ, κ_bar`, jointly inhabiting all hypotheses of
`perturbedLiftedEnergy_conserved` with active quadratic ROM coupling, non-zero auxiliary state,
non-zero energy perturbation, and exact conservation across `ℝ`. -/
theorem spLiftROM_dirichlet_instantiation (κ κ_bar : ℝ) (hκ : κ ≠ 0) (hκ_bar : κ_bar ≠ 0) :
    let D : Matrix (Fin 4) (Fin 4) ℝ := -Matrix.dirichletLaplacian1D 4 1
    let Φ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i r ↦ if i.1 = r.1 then 1 else 0
    let V : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ Φ
    let α_q : Fin 1 → ℝ := 0
    let α_w : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 / (2 * κ ^ 2 * κ_bar) else 0
    let Dhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, -1]
    ∃ (qhat phat : ℝ → Fin 2 → ℝ) (what : Fin 2 → ℝ → Fin 2 → ℝ),
      D.IsSymm ∧ (-D).PosDef ∧ IsColumnOrthonormal Φ ∧ (∀ k, IsColumnOrthonormal (V k)) ∧
      IsColumnOrthonormal (liftedBlockBasis Φ V) ∧ Dhat.IsSymm ∧ Dhat ≠ 0 ∧
      NonDegenerateLiftCoeffs α_q α_w ∧
      IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what Set.univ ∧
      qhat 1 ≠ qhat 0 ∧ what 0 0 ≠ 0 ∧
      spLiftHp κ_bar Φ (V 0) (V 1) *ᵥ vecKronecker (what 0 0) (what 1 0) ≠ 0 ∧
      deltaLiftedEnergy D Φ Dhat (qhat 0) ≠ 0 ∧
      ∀ t : ℝ, perturbedLiftedEnergy κ D Φ V Dhat (qhat t) (phat t) (fun i ↦ what i t) =
        perturbedLiftedEnergy κ D Φ V Dhat (qhat 0) (phat 0) (fun i ↦ what i 0) := by
  intro D Φ V α_q α_w Dhat
  have hΦ_eq : Φ = dirichletTwoColBasis := rfl
  have hΦ : IsColumnOrthonormal Φ := isColumnOrthonormal_dirichletTwoColBasis
  have hV : ∀ k : Fin 2, IsColumnOrthonormal (V k) := fun _ ↦ hΦ
  have hDhat : Dhat.IsSymm := Matrix.isSymm_diagonal _
  have hDhat_ne : Dhat ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun h0 1) 1; simp [Dhat] at this
  have hα : NonDegenerateLiftCoeffs α_q α_w :=
    (nonDegenerateLiftCoeffs_iff α_q α_w).mpr fun _ ↦ Or.inr ⟨0, by simp [α_w, hκ, hκ_bar]⟩
  let qhat : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * Real.log (Real.cosh t), Real.cos t]
  let phat : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * Real.tanh t, -Real.sin t]
  let what : Fin 2 → ℝ → Fin 2 → ℝ := fun k t ↦
    if k = 0 then ![κ * Real.sqrt 2 / Real.cosh t, 0]
    else ![-(Real.sqrt 2 / (κ * κ_bar)) / Real.cosh t, 0]
  have hhad :
      IsSpLiftROMHadamardTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what Set.univ := by
    rw [isSpLiftROMHadamardTrajectoryOn_iff]
    intro t _
    have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hc_ne : Real.cosh t ≠ 0 := hc_pos.ne'
    have htanh : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
      rw [funext Real.tanh_eq_sinh_div_cosh]
      refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc_ne).congr_deriv ?_
      rw [show Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 by
        linarith [Real.cosh_sq_sub_sinh_sq t]]
    have hq0 : HasDerivAt (fun τ ↦ 2 * Real.log (Real.cosh τ)) (2 * Real.tanh t) t := by
      refine (((Real.hasDerivAt_cosh t).log hc_ne).const_mul 2).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]
    have hp0 : HasDerivAt (fun τ ↦ 2 * Real.tanh τ)
        (-(κ_bar * ((κ * Real.sqrt 2 / Real.cosh t) *
          (-(Real.sqrt 2 / (κ * κ_bar)) / Real.cosh t)))) t := by
      refine (htanh.const_mul 2).congr_deriv ?_
      field_simp [hc_ne, hκ, hκ_bar]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hw0_d : HasDerivAt (fun τ ↦ κ * Real.sqrt 2 / Real.cosh τ)
        ((κ ^ 2 * κ_bar / 2) *
          ((-(Real.sqrt 2 / (κ * κ_bar)) / Real.cosh t) * (2 * Real.tanh t))) t := by
      refine ((hasDerivAt_const t (κ * Real.sqrt 2)).div
        (Real.hasDerivAt_cosh t) hc_ne).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc_ne, hκ, hκ_bar]; ring
    have hw1_d : HasDerivAt (fun τ ↦ -(Real.sqrt 2 / (κ * κ_bar)) / Real.cosh τ)
        (((1 / (2 * κ ^ 2 * κ_bar)) * (κ * Real.sqrt 2 / Real.cosh t)) * (2 * Real.tanh t)) t := by
      refine ((hasDerivAt_const t (-(Real.sqrt 2 / (κ * κ_bar)))).div
        (Real.hasDerivAt_cosh t) hc_ne).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc_ne, hκ, hκ_bar]; ring
    refine ⟨hasDerivAt_pi.mpr fun r ↦ ?_, hasDerivAt_pi.mpr fun r ↦ ?_,
      hasDerivAt_pi.mpr fun r ↦ ?_, fun j ↦ hasDerivAt_pi.mpr fun r ↦ ?_⟩
    · fin_cases r
      · exact hq0
      · exact Real.hasDerivAt_cos t
    · simp only [V, hΦ_eq, dirichletTwoColBasis_quad_mulVec]
      fin_cases r
      · simpa [Dhat, qhat, phat, what, Matrix.mulVec_diagonal] using hp0
      · simpa [Dhat, qhat, phat, what, Matrix.mulVec_diagonal] using (Real.hasDerivAt_sin t).fun_neg
    · simp only [V, hΦ_eq, dirichletTwoColBasis_quad_mulVec]
      fin_cases r
      · simpa [what, phat] using hw0_d
      · simpa [what, phat] using hasDerivAt_const t (0 : ℝ)
    · rw [Fin.eq_zero j]
      have hlin : α_q 0 • (Φ *ᵥ qhat t) + ∑ i : Fin 2, α_w 0 i • (V i *ᵥ what i t) =
          Φ *ᵥ ((1 / (2 * κ ^ 2 * κ_bar)) • what 0 t) := by
        simp [α_q, α_w, V, Matrix.mulVec_smul]
      rw [hlin]
      simp only [V, hΦ_eq, dirichletTwoColBasis_quad_mulVec]
      fin_cases r
      · simpa [what, phat] using hw1_d
      · simpa [what, phat] using hasDerivAt_const t (0 : ℝ)
  have htraj := (isSpLiftROMKroneckerTrajectoryOn_iff_hadamard κ κ_bar Φ V α_q α_w Dhat
    qhat phat what Set.univ).mpr hhad
  have hq_ne : qhat 1 ≠ qhat 0 := fun heq ↦ by
    have h0 := congrFun heq 0
    simp only [qhat, Matrix.cons_val_zero, Real.cosh_zero, Real.log_one, mul_zero] at h0
    have hgt : 0 < Real.log (Real.cosh 1) :=
      Real.log_pos (Real.one_lt_cosh.mpr one_ne_zero)
    linarith
  have hw_ne : what 0 0 ≠ 0 := fun heq ↦ by
    have h0 := congrFun heq 0
    simp only [what, ite_true, Matrix.cons_val_zero, Real.cosh_zero, div_one, Pi.zero_apply] at h0
    exact mul_ne_zero hκ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' h0
  have hHp_ne :
      spLiftHp κ_bar Φ (V 0) (V 1) *ᵥ vecKronecker (what 0 0) (what 1 0) ≠ 0 := fun heq ↦ by
    simp only [spLiftHp_mulVec_vecKronecker, V, hΦ_eq, dirichletTwoColBasis_quad_mulVec] at heq
    have h0 := congrFun heq 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, what, ite_true, one_ne_zero, ite_false,
      Matrix.cons_val_zero, Real.cosh_zero, div_one, Pi.zero_apply] at h0
    have hval : (-κ_bar) * (κ * Real.sqrt 2 * -(Real.sqrt 2 / (κ * κ_bar))) = 2 := by
      field_simp [hκ, hκ_bar]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hdelta_ne : deltaLiftedEnergy D Φ Dhat (qhat 0) ≠ 0 := by
    have hval : deltaLiftedEnergy D Φ Dhat (qhat 0) = -(1 / 2 : ℝ) := by
      simp [deltaLiftedEnergy_def, intrusiveLinearOp_def, D, Φ, Dhat, qhat,
        Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, Matrix.mulVec,
        Matrix.mul_apply, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Function.swap]
      norm_num
    rw [hval]; norm_num
  exact ⟨qhat, phat, what, (Matrix.isSymm_dirichletLaplacian1D 4 1).neg,
    by simpa [D] using Matrix.posDef_dirichletLaplacian1D 4 one_ne_zero,
    hΦ, hV, hΦ.liftedBlockBasis hV, hDhat, hDhat_ne, hα, htraj, hq_ne, hw_ne, hHp_ne, hdelta_ne,
    fun t ↦ perturbedLiftedEnergy_conserved D hκ hΦ (hV 0) hDhat htraj convex_univ
      (Set.mem_univ t) (Set.mem_univ 0)⟩

end

end Papers.arxiv_2507_00301

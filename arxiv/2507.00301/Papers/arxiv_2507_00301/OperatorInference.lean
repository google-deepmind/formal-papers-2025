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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2507_00301.Defs
import Papers.arxiv_2507_00301.EnergyConservation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Constrained Symmetric Operator Inference and Evaluation Metrics

This module formalizes the Hamiltonian Operator Inference comparison, constrained symmetric
Frobenius-norm Operator Inference optimization theory, and numerical evaluation metrics from
`arXiv:2507.00301v2`:

- Reduced Hamiltonian conservation along trajectories of `IsHOpInfROMTrajectoryOn`.
- Convexity of `{ Dhat : Matrix ρ ρ ℝ | Dhat.IsSymm }` and `spLiftOpInfObjective`, existence of
  global symmetric minimizers for `spLiftOpInfObjective`, `hopInfQObjective`, and
  `hopInfPObjective`, uniqueness under invertible reduced snapshot Gramian `Qhat * Qhatᵀ`, and
  exact noiseless recovery.
- Nonnegativity, exact zero characterization, Pythagorean projection decomposition, and unit upper
  bound for `relativeStateError`, positivity of `romEfficacy`, and properties of `fomEnergyError`.

## Main declarations

- `Papers.arxiv_2507_00301.hasDerivAt_hopInfHamiltonian_zero`
- `Papers.arxiv_2507_00301.convex_setOf_isSymm`
- `Papers.arxiv_2507_00301.convexOn_spLiftOpInfObjective`
- `Papers.arxiv_2507_00301.exists_isSymm_minimizer_spLiftOpInf`
- `Papers.arxiv_2507_00301.exists_isSymm_minimizer_hopInfQ`
- `Papers.arxiv_2507_00301.exists_isSymm_minimizer_hopInfP`
- `Papers.arxiv_2507_00301.existsUnique_isSymm_minimizer_spLiftOpInf`
- `Papers.arxiv_2507_00301.eq_of_isSymm_minimizer_spLiftOpInf_of_exact`
- `Papers.arxiv_2507_00301.frobenius_norm_sq_sub_projectSnapshots`
- `Papers.arxiv_2507_00301.relativeStateError_projectSnapshots_le_one`

## Source correspondence

- `main.tex` (`arXiv:2507.00301v2`):
  - `sec:splifting_opinf`, Eq. (26) (lines 596–599): constrained symmetric Operator Inference
    minimization for `Dhat`.
  - `sec:comp`, `eq:lopinf_rom`, Eq. (30)–(31) (lines 645–659): Hamiltonian Operator Inference ROM
    and decoupled symmetric least-squares problems.
  - `sec:numerical`, `eq:err_state`, `eq:eff`, `eq:err_fom` (lines 715–729): relative state error,
    ROM efficacy, and FOM energy error metrics.

-/

namespace Papers.arxiv_2507_00301

open Matrix
open scoped BigOperators

public section

/-! ### Hamiltonian Operator Inference Conservation and Constrained Optimization -/

/-- Along any trajectory of `IsHOpInfROMTrajectoryOn` with symmetric `Dhat_q` and `Dhat_p` and
potential density `g` satisfying `g' = f_s`, the reduced Hamiltonian
`(1 / 2) phatᵀ Dhat_q phat - (1 / 2) qhatᵀ Dhat_p qhat - ∑ i, g ((Φ qhat)_i)` has zero time
derivative. -/
theorem hasDerivAt_hopInfHamiltonian_zero {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    {Φ : Matrix ι ρ ℝ} {g f_s : ℝ → ℝ} {Dhat_q Dhat_p : Matrix ρ ρ ℝ}
    {qhat phat : ℝ → ρ → ℝ} {s : Set ℝ} {t : ℝ} (hDq : Dhat_q.IsSymm) (hDp : Dhat_p.IsSymm)
    (hg : ∀ x, HasDerivAt g (f_s x) x)
    (htraj : IsHOpInfROMTrajectoryOn Φ (fun u i ↦ f_s (u i)) Dhat_q Dhat_p qhat phat s)
    (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (phat τ ⬝ᵥ (Dhat_q *ᵥ phat τ)) -
      (1 / 2 : ℝ) * (qhat τ ⬝ᵥ (Dhat_p *ᵥ qhat τ)) - ∑ i : ι, g ((Φ *ᵥ qhat τ) i)) 0 t := by
  obtain ⟨hq, hp⟩ :=
    (isHOpInfROMTrajectoryOn_iff Φ (fun u i ↦ f_s (u i)) Dhat_q Dhat_p qhat phat s).mp htraj t ht
  have hΦq : HasDerivAt (fun τ ↦ Φ *ᵥ qhat τ) (Φ *ᵥ (Dhat_q *ᵥ phat t)) t := hasDerivAt_mulVec Φ hq
  have hpot : HasDerivAt (fun τ ↦ ∑ i : ι, g ((Φ *ᵥ qhat τ) i))
      ((fun i ↦ f_s ((Φ *ᵥ qhat t) i)) ⬝ᵥ (Φ *ᵥ (Dhat_q *ᵥ phat t))) t := by
    rw [dotProduct]
    exact HasDerivAt.fun_sum fun i _ ↦ (hg ((Φ *ᵥ qhat t) i)).comp t (hasDerivAt_pi.mp hΦq i)
  convert ((hasDerivAt_half_symm_quadForm hDq hp).sub (hasDerivAt_half_symm_quadForm hDp hq)).sub
    hpot using 1
  rw [dotProduct_add, dotProduct_comm (Dhat_q *ᵥ phat t) (Dhat_p *ᵥ qhat t),
    dotProduct_transpose_mulVec Φ (Dhat_q *ᵥ phat t) (fun i ↦ f_s ((Φ *ᵥ qhat t) i)),
    dotProduct_comm (Φ *ᵥ (Dhat_q *ᵥ phat t)) (fun i ↦ f_s ((Φ *ᵥ qhat t) i))]; ring

section OpInfAndMetrics

open scoped Matrix.Norms.Frobenius

/-- The set `{ Dhat : Matrix ρ ρ ℝ | Dhat.IsSymm }` of symmetric reduced matrices is convex. -/
theorem convex_setOf_isSymm (ρ : Type*) : Convex ℝ { Dhat : Matrix ρ ρ ℝ | Dhat.IsSymm } :=
  fun _ hD₁ _ hD₂ a b _ _ _ ↦ (hD₁.smul a).add (hD₂.smul b)

private def symmSubmodule (ρ : Type*) : Submodule ℝ (Matrix ρ ρ ℝ) where
  carrier := { Dhat : Matrix ρ ρ ℝ | Dhat.IsSymm }
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hA := hA.smul c

private lemma convexOn_norm_sub_mul {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (B Qhat : Matrix ρ κ ℝ) {s : Set (Matrix ρ ρ ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun Dhat : Matrix ρ ρ ℝ ↦ ‖B - Dhat * Qhat‖) := by
  refine ⟨hs, fun D₁ _ D₂ _ a b ha hb hab ↦ ?_⟩
  have hdecomp : B - (a • D₁ + b • D₂) * Qhat = a • (B - D₁ * Qhat) + b • (B - D₂ * Qhat) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_mul,
      Matrix.smul_mul, smul_eq_mul]
    calc B i j - (a * (D₁ * Qhat) i j + b * (D₂ * Qhat) i j)
      _ = (a + b) * B i j - (a * (D₁ * Qhat) i j + b * (D₂ * Qhat) i j) := by rw [hab, one_mul]
      _ = a * (B i j - (D₁ * Qhat) i j) + b * (B i j - (D₂ * Qhat) i j) := by ring
  dsimp only; rw [hdecomp]
  calc ‖a • (B - D₁ * Qhat) + b • (B - D₂ * Qhat)‖
    _ ≤ ‖a • (B - D₁ * Qhat)‖ + ‖b • (B - D₂ * Qhat)‖ := norm_add_le _ _
    _ = a • ‖B - D₁ * Qhat‖ + b • ‖B - D₂ * Qhat‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul,
        smul_eq_mul]

/-- Convexity of `spLiftOpInfObjective` on `{ Dhat | Dhat.IsSymm }`. -/
theorem convexOn_spLiftOpInfObjective {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Phatdot : Matrix ρ κ ℝ) (Hp : Matrix ρ (ρ × ρ) ℝ) (What₁ What₂ Qhat : Matrix ρ κ ℝ) :
    ConvexOn ℝ { Dhat : Matrix ρ ρ ℝ | Dhat.IsSymm }
      (spLiftOpInfObjective Phatdot Hp What₁ What₂ Qhat) := by
  rw [funext (spLiftOpInfObjective_def Phatdot Hp What₁ What₂ Qhat)]
  exact convexOn_norm_sub_mul (Phatdot - Hp * khatriRao What₁ What₂) Qhat (convex_setOf_isSymm ρ)

private lemma exists_isSymm_mul_norm_sub_minimizer {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (B Qhat : Matrix ρ κ ℝ) :
    ∃ Dhat_star : Matrix ρ ρ ℝ, Dhat_star.IsSymm ∧
      ∀ Dhat : Matrix ρ ρ ℝ, Dhat.IsSymm → ‖B - Dhat_star * Qhat‖ ≤ ‖B - Dhat * Qhat‖ := by
  classical
  let L : Matrix ρ ρ ℝ →ₗ[ℝ] Matrix ρ κ ℝ :=
    { toFun := fun Dhat ↦ Dhat * Qhat
      map_add' := fun D₁ D₂ ↦ Matrix.add_mul D₁ D₂ Qhat
      map_smul' := fun c D₁ ↦ Matrix.smul_mul c D₁ Qhat }
  let W : Submodule ℝ (Matrix ρ κ ℝ) := (symmSubmodule ρ).map L
  obtain ⟨Y, ⟨Dhat_star, hDstar, rfl⟩, hdist⟩ :=
    W.isClosed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, W.zero_mem⟩ B
  refine ⟨Dhat_star, hDstar, fun Dhat hDhat ↦ ?_⟩
  have hle : dist B (L Dhat_star) ≤ dist B (L Dhat) := by
    rw [← hdist]; exact Metric.infDist_le_dist_of_mem ⟨Dhat, hDhat, rfl⟩
  simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, dist_eq_norm] using hle

/-- Existence of a global symmetric minimizer for `spLiftOpInfObjective`. -/
theorem exists_isSymm_minimizer_spLiftOpInf {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Phatdot : Matrix ρ κ ℝ) (Hp : Matrix ρ (ρ × ρ) ℝ) (What₁ What₂ Qhat : Matrix ρ κ ℝ) :
    ∃ Dhat_star : Matrix ρ ρ ℝ, Dhat_star.IsSymm ∧
      ∀ Dhat : Matrix ρ ρ ℝ, Dhat.IsSymm →
        spLiftOpInfObjective Phatdot Hp What₁ What₂ Qhat Dhat_star ≤
          spLiftOpInfObjective Phatdot Hp What₁ What₂ Qhat Dhat := by
  simpa only [spLiftOpInfObjective_def] using
    exists_isSymm_mul_norm_sub_minimizer (Phatdot - Hp * khatriRao What₁ What₂) Qhat

/-- Existence of a global symmetric minimizer for `hopInfQObjective`. -/
theorem exists_isSymm_minimizer_hopInfQ {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Qhatdot Phat : Matrix ρ κ ℝ) :
    ∃ Dhat_q : Matrix ρ ρ ℝ, Dhat_q.IsSymm ∧
      ∀ Dhat : Matrix ρ ρ ℝ, Dhat.IsSymm →
        hopInfQObjective Qhatdot Phat Dhat_q ≤ hopInfQObjective Qhatdot Phat Dhat := by
  simpa only [hopInfQObjective_def] using exists_isSymm_mul_norm_sub_minimizer Qhatdot Phat

/-- Existence of a global symmetric minimizer for `hopInfPObjective`. -/
theorem exists_isSymm_minimizer_hopInfP {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Phatdot Fhat_non Qhat : Matrix ρ κ ℝ) :
    ∃ Dhat_p : Matrix ρ ρ ℝ, Dhat_p.IsSymm ∧
      ∀ Dhat : Matrix ρ ρ ℝ, Dhat.IsSymm →
        hopInfPObjective Phatdot Fhat_non Qhat Dhat_p ≤
          hopInfPObjective Phatdot Fhat_non Qhat Dhat := by
  simpa only [hopInfPObjective_def] using
    exists_isSymm_mul_norm_sub_minimizer (Phatdot - Fhat_non) Qhat

private lemma frobenius_norm_sq_eq_sum {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    ‖A‖ ^ 2 = ∑ i : α, ∑ j : β, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : α, ∑ j : β, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]; norm_num

/-- Exact noiseless residual vanishing when `Phatdot = Dhat_true * Qhat + Hp * (What₁ ⊗ What₂)`. -/
theorem spLiftOpInfObjective_eq_zero_of_exact {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    {Phatdot : Matrix ρ κ ℝ} {Hp : Matrix ρ (ρ × ρ) ℝ} {What₁ What₂ Qhat : Matrix ρ κ ℝ}
    {Dhat_true : Matrix ρ ρ ℝ} (hexact : Phatdot = Dhat_true * Qhat + Hp * khatriRao What₁ What₂) :
    spLiftOpInfObjective Phatdot Hp What₁ What₂ Qhat Dhat_true = 0 := by
  rw [spLiftOpInfObjective_def, hexact, add_sub_cancel_right, sub_self, norm_zero]

private lemma eq_of_mul_eq_of_isUnit_mul_transpose {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {A B : Matrix ρ ρ ℝ} {Qhat : Matrix ρ κ ℝ} (hQ : IsUnit (Qhat * Qhatᵀ))
    (hAB : A * Qhat = B * Qhat) : A = B := by
  rcases hQ with ⟨u, hu⟩
  have hmul : A * (Qhat * Qhatᵀ) = B * (Qhat * Qhatᵀ) := by
    rw [← Matrix.mul_assoc, hAB, Matrix.mul_assoc]
  rw [← hu] at hmul
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using
    congr_arg (· * (↑u⁻¹ : Matrix ρ ρ ℝ)) hmul

/-- When the reduced snapshot Gramian `Qhat * Qhatᵀ` is invertible, `spLiftOpInfObjective` admits a
unique global minimizer over symmetric matrices `{ Dhat | Dhat.IsSymm }`. -/
theorem existsUnique_isSymm_minimizer_spLiftOpInf {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (Phatdot : Matrix ρ κ ℝ) (Hp : Matrix ρ (ρ × ρ) ℝ) (What₁ What₂ : Matrix ρ κ ℝ)
    {Qhat : Matrix ρ κ ℝ} (hQ : IsUnit (Qhat * Qhatᵀ)) :
    ∃! Dhat_star : Matrix ρ ρ ℝ, Dhat_star.IsSymm ∧
      ∀ Dhat : Matrix ρ ρ ℝ, Dhat.IsSymm →
        spLiftOpInfObjective Phatdot Hp What₁ What₂ Qhat Dhat_star ≤
          spLiftOpInfObjective Phatdot Hp What₁ What₂ Qhat Dhat := by
  obtain ⟨D₁, hD₁, hmin₁⟩ := exists_isSymm_minimizer_spLiftOpInf Phatdot Hp What₁ What₂ Qhat
  refine ⟨D₁, ⟨hD₁, hmin₁⟩, fun D₂ ⟨hD₂, hmin₂⟩ ↦ ?_⟩
  let B := Phatdot - Hp * khatriRao What₁ What₂
  have hnorm_eq : ‖B - D₂ * Qhat‖ = ‖B - D₁ * Qhat‖ := by
    have h₁₂ := hmin₁ D₂ hD₂; have h₂₁ := hmin₂ D₁ hD₁
    simp only [spLiftOpInfObjective_def] at h₁₂ h₂₁; exact le_antisymm h₂₁ h₁₂
  let Dmid : Matrix ρ ρ ℝ := (1 / 2 : ℝ) • D₁ + (1 / 2 : ℝ) • D₂
  have hmid_sq : ‖B - D₁ * Qhat‖ ^ 2 ≤ ‖B - Dmid * Qhat‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [spLiftOpInfObjective_def, B] using hmin₁ Dmid ((hD₁.smul _).add (hD₂.smul _)))
      2
  have hpara : ‖B - Dmid * Qhat‖ ^ 2 + (1 / 4 : ℝ) * ‖(D₁ - D₂) * Qhat‖ ^ 2 =
      (‖B - D₁ * Qhat‖ ^ 2 + ‖B - D₂ * Qhat‖ ^ 2) / 2 := by
    simp_rw [frobenius_norm_sq_eq_sum]; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Dmid, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_mul,
      Matrix.sub_mul, Matrix.smul_mul, smul_eq_mul]; ring
  rw [hnorm_eq] at hpara
  have hsq_nonneg : 0 ≤ ‖(D₁ - D₂) * Qhat‖ ^ 2 := sq_nonneg _
  have hsub : (D₁ - D₂) * Qhat = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [Matrix.sub_mul, sub_eq_zero] at hsub
  exact eq_of_mul_eq_of_isUnit_mul_transpose hQ hsub.symm

/-- Exact noiseless operator recovery under full row rank of `Qhat`. -/
theorem eq_of_isSymm_minimizer_spLiftOpInf_of_exact {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {Phatdot : Matrix ρ κ ℝ} {Hp : Matrix ρ (ρ × ρ) ℝ}
    {What₁ What₂ Qhat : Matrix ρ κ ℝ} {Dhat_true Dhat_star : Matrix ρ ρ ℝ}
    (hQ : IsUnit (Qhat * Qhatᵀ)) (htrue_symm : Dhat_true.IsSymm)
    (hexact : Phatdot = Dhat_true * Qhat + Hp * khatriRao What₁ What₂)
    (hmin : ∀ Dhat : Matrix ρ ρ ℝ, Dhat.IsSymm →
      spLiftOpInfObjective Phatdot Hp What₁ What₂ Qhat Dhat_star ≤
        spLiftOpInfObjective Phatdot Hp What₁ What₂ Qhat Dhat) :
    Dhat_star = Dhat_true := by
  have hle := hmin Dhat_true htrue_symm
  rw [spLiftOpInfObjective_eq_zero_of_exact hexact, spLiftOpInfObjective_def] at hle
  have hzero : Phatdot - Hp * khatriRao What₁ What₂ - Dhat_star * Qhat = 0 :=
    norm_le_zero_iff.mp hle
  rw [hexact, add_sub_cancel_right, sub_eq_zero] at hzero
  exact (eq_of_mul_eq_of_isUnit_mul_transpose hQ hzero).symm

/-! ### Evaluation Metrics: Relative State Error, ROM Efficacy, and FOM Energy Error -/

/-- Nonnegativity of `relativeStateError`. -/
theorem relativeStateError_nonneg {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ]
    (Q : Matrix ι κ ℝ) (Φ : Matrix ι ρ ℝ) (Qhat : Matrix ρ κ ℝ) :
    0 ≤ relativeStateError Q Φ Qhat := by rw [relativeStateError_def]; positivity

/-- For nonzero `Q`, `relativeStateError Q Φ Qhat = 0` iff `Φ * Qhat = Q`. -/
theorem relativeStateError_eq_zero_iff {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ]
    {Q : Matrix ι κ ℝ} (hQ : Q ≠ 0) (Φ : Matrix ι ρ ℝ) (Qhat : Matrix ρ κ ℝ) :
    relativeStateError Q Φ Qhat = 0 ↔ Φ * Qhat = Q := by
  have hQ_pos : 0 < ‖Q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hQ)
  rw [relativeStateError_def, div_eq_zero_iff]
  refine ⟨?_, fun heq ↦ Or.inl (by rw [heq, sub_self, norm_zero, zero_pow two_ne_zero])⟩
  rintro (hnum | hden)
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnum))).symm
  · linarith

/-- Frobenius Pythagorean identity for orthogonal Galerkin snapshot projection: when `Φ` has
orthonormal columns, `‖Q - Φ * projectSnapshots Φ Q‖_F² + ‖projectSnapshots Φ Q‖_F² = ‖Q‖_F²`. -/
theorem frobenius_norm_sq_sub_projectSnapshots {ι ρ κ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {Φ : Matrix ι ρ ℝ} (hΦ : IsColumnOrthonormal Φ)
    (Q : Matrix ι κ ℝ) :
    ‖Q - Φ * projectSnapshots Φ Q‖ ^ 2 + ‖projectSnapshots Φ Q‖ ^ 2 = ‖Q‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_sum, projectSnapshots_def]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)),
    Finset.sum_comm (s := (Finset.univ : Finset ρ)),
    Finset.sum_comm (s := (Finset.univ : Finset ι)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let q_s : ι → ℝ := fun i ↦ Q i s
  let qhat_s : ρ → ℝ := Φᵀ *ᵥ q_s
  have hcol_proj : ∀ r : ρ, (Φᵀ * Q) r s = qhat_s r := fun _ ↦ by
    simp only [qhat_s, q_s, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hcol_rec : ∀ i : ι, (Φ * (Φᵀ * Q)) i s = (Φ *ᵥ qhat_s) i := fun _ ↦ by
    simp only [Matrix.mul_apply, hcol_proj, Matrix.mulVec, dotProduct]
  have horth : (q_s - Φ *ᵥ qhat_s) ⬝ᵥ (Φ *ᵥ qhat_s) = 0 := by
    rw [sub_dotProduct, hΦ.dotProduct_mulVec, dotProduct_comm q_s (Φ *ᵥ qhat_s),
      ← dotProduct_transpose_mulVec Φ qhat_s q_s, sub_self]
  have hpyth : (q_s - Φ *ᵥ qhat_s) ⬝ᵥ (q_s - Φ *ᵥ qhat_s) + qhat_s ⬝ᵥ qhat_s = q_s ⬝ᵥ q_s := by
    have hexp : q_s ⬝ᵥ q_s =
        ((q_s - Φ *ᵥ qhat_s) + Φ *ᵥ qhat_s) ⬝ᵥ ((q_s - Φ *ᵥ qhat_s) + Φ *ᵥ qhat_s) := by
      rw [sub_add_cancel]
    rw [hexp, add_dotProduct, dotProduct_add, dotProduct_add, horth,
      dotProduct_comm (Φ *ᵥ qhat_s) (q_s - Φ *ᵥ qhat_s), horth,
      hΦ.dotProduct_mulVec qhat_s qhat_s]; ring
  simpa only [Matrix.sub_apply, hcol_rec, hcol_proj, dotProduct, Pi.sub_apply, sq] using hpyth

/-- Orthogonal Galerkin snapshot projection satisfies `relativeStateError Q Φ (projectSnapshots Φ Q)
≤ 1` for every column-orthonormal basis `Φ` and nonzero snapshot matrix `Q`. -/
theorem relativeStateError_projectSnapshots_le_one {ι ρ κ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {Φ : Matrix ι ρ ℝ} (hΦ : IsColumnOrthonormal Φ)
    {Q : Matrix ι κ ℝ} (hQ : Q ≠ 0) :
    relativeStateError Q Φ (projectSnapshots Φ Q) ≤ 1 := by
  have hQ_pos : 0 < ‖Q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hQ)
  rw [relativeStateError_def, div_le_one hQ_pos]
  have hpyth := frobenius_norm_sq_sub_projectSnapshots hΦ Q
  have hnn : 0 ≤ ‖projectSnapshots Φ Q‖ ^ 2 := sq_nonneg _
  linarith

/-- Strictly positive relative state error and wall-clock time yield strictly positive ROM
efficacy. -/
theorem romEfficacy_pos {relErr wallClockTime : ℝ} (herr : 0 < relErr) (htime : 0 < wallClockTime) :
    0 < romEfficacy relErr wallClockTime := by rw [romEfficacy_def]; positivity

/-- Instantaneous FOM energy error is always nonnegative. -/
theorem fomEnergyError_nonneg {ι ρ : Type*} [Fintype ρ] (E : (ι → ℝ) → (ι → ℝ) → ℝ)
    (Φ : Matrix ι ρ ℝ) (qhat phat : ℝ → ρ → ℝ) (t : ℝ) : 0 ≤ fomEnergyError E Φ qhat phat t := by
  rw [fomEnergyError_def]; exact abs_nonneg _

@[simp]
theorem fomEnergyError_zero {ι ρ : Type*} [Fintype ρ] (E : (ι → ℝ) → (ι → ℝ) → ℝ)
    (Φ : Matrix ι ρ ℝ) (qhat phat : ℝ → ρ → ℝ) : fomEnergyError E Φ qhat phat 0 = 0 := by
  simp [fomEnergyError_def]

end OpInfAndMetrics

end

end Papers.arxiv_2507_00301

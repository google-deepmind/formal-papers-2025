module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.PositionMarginal

/-!
# Homogeneous General Unitary Coins: Gauge Reduction and Feynman Formula

This file formalizes the homogeneous one-dimensional quantum walk driven by an arbitrary `2 × 2`
unitary coin `exp(i ϕ) Z_β exp(i θ σ₁) Z_α` (`‖β‖ = ‖α‖ = 1`), its unitary gauge intertwining with
the pure rotation quantum walk `rotQuantumWalk θ`, its `n`-step Feynman-path series expansion, its
probabilistic Feynman formula in both `(S_n, X_n, Z_n)` and `(S_n, T_n)` forms, and the exact
phase relation for basis-started states `basisVec 0 ξ`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».generalWalkOp`, `Papers.«arxiv-2510.12038».generalQuantumWalk`:
  one-step walk operator and `n`-step iterate for `generalCoin ϕ β α θ`.
* `Papers.«arxiv-2510.12038».gaugeTwistState`,
  `Papers.«arxiv-2510.12038».generalQuantumWalk_eq_rotQuantumWalk_gaugeTwist`: unitary gauge
  reduction expressing `generalQuantumWalk` via `rotQuantumWalk`.
* `Papers.«arxiv-2510.12038».generalQuantumWalk_eq_tsum_fin`: `n`-step Feynman-path series
  expansion for general unitary coins.
* `Papers.«arxiv-2510.12038».feynman_formula_generalCoin`,
  `Papers.«arxiv-2510.12038».feynman_formula_generalCoin_maAdditive`: Feynman formula for general
  unitary coins in `(S_n, X_n, Z_n)` and `(S_n, T_n)` coordinates.
* `Papers.«arxiv-2510.12038».generalQuantumWalk_basisVec_eq`: exact phase relation between
  basis-started general-coin amplitudes and pure rotation amplitudes.

## Source correspondence

Formalizes the discrete-time formulas of Section 5.1 of `arXiv:2510.12038v2`:
* Section 5.1, Theorem (`\label{eqns: Feynman_Forumla_general_coin}`,
  `\label{eqns: general_coin_expansion}`, `Section5.tex` lines 33–53):
  `generalWalkOp`, `generalQuantumWalk`, `generalQuantumWalk_eq_tsum_fin`,
  `feynman_formula_generalCoin`.
* Section 5.1 (`\label{eqns: general_rotation_coin_relation}`, lines 54–58):
  `generalQuantumWalk_basisVec_eq`.
* Section 5.1 (`\label{eqns: Feynman_Forumla_general_coin_T_n}`, lines 86–89):
  `feynman_formula_generalCoin_maAdditive`.
-/

public section

open scoped NNReal ENNReal Nat ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2510_12038

/-! ### Homogeneous general-coin walk operator and gauge intertwining -/

/-- The homogeneous one-step quantum walk operator with general unitary coin
`exp(i ϕ) Z_β exp(i θ σ₁) Z_α`. -/
noncomputable def generalWalkOp (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ) :
    StateSpace →L[ℂ] StateSpace :=
  homWalkOp (generalCoinUnitary ϕ hβ hα θ)

theorem generalWalkOp_def (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ) :
    generalWalkOp ϕ hβ hα θ = homWalkOp (generalCoinUnitary ϕ hβ hα θ) := by rfl

@[simp]
theorem generalWalkOp_apply (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    generalWalkOp ϕ hβ hα θ ψ (x, z) =
      ∑ w : ℤˣ, generalCoin ϕ β α θ z w * ψ (x - (z : ℤ), w) := by
  rw [generalWalkOp_def, homWalkOp_apply, generalCoinUnitary_coe]

/-- The `n`-th state `ψ_n^{ϕ; β, α; θ}` of the homogeneous quantum walk with general unitary coin
`generalCoin ϕ β α θ`. -/
noncomputable def generalQuantumWalk (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ₀ : StateSpace) (n : ℕ) : StateSpace :=
  (generalWalkOp ϕ hβ hα θ)^[n] ψ₀

theorem generalQuantumWalk_def (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ₀ : StateSpace) (n : ℕ) :
    generalQuantumWalk ϕ hβ hα θ ψ₀ n = (generalWalkOp ϕ hβ hα θ)^[n] ψ₀ := by rfl

@[simp]
theorem generalQuantumWalk_zero (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ₀ : StateSpace) :
    generalQuantumWalk ϕ hβ hα θ ψ₀ 0 = ψ₀ := by rfl

@[simp]
theorem generalQuantumWalk_succ (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ₀ : StateSpace) (n : ℕ) :
    generalQuantumWalk ϕ hβ hα θ ψ₀ (n + 1) =
      generalWalkOp ϕ hβ hα θ (generalQuantumWalk ϕ hβ hα θ ψ₀ n) :=
  Function.iterate_succ_apply' (generalWalkOp ϕ hβ hα θ) n ψ₀

/-- At every step `n`, `generalQuantumWalk` preserves the `ℓ²` norm of `ψ₀`. -/
@[simp]
theorem norm_generalQuantumWalk (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ₀ : StateSpace) (n : ℕ) :
    ‖generalQuantumWalk ϕ hβ hα θ ψ₀ n‖ = ‖ψ₀‖ := by
  rw [generalQuantumWalk_def, generalWalkOp_def, homWalkOp_def, ← quantumWalk_def, norm_quantumWalk]

/-- Specializing `(ϕ, β, α) = (0, 1, 1)` recovers `rotQuantumWalk θ`. -/
@[simp]
theorem generalQuantumWalk_zero_one_one (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    generalQuantumWalk 0 (norm_one : ‖(1 : ℂ)‖ = 1) (norm_one : ‖(1 : ℂ)‖ = 1) θ ψ₀ n =
      rotQuantumWalk θ ψ₀ n := by
  have hop : generalWalkOp 0 (norm_one : ‖(1 : ℂ)‖ = 1) (norm_one : ‖(1 : ℂ)‖ = 1) θ =
      rotWalkOp θ := by
    ext ψ ⟨x, z⟩
    simp [rotWalkOp_def]
  rw [generalQuantumWalk_def, hop, rotQuantumWalk_def]

private lemma memℓp_gaugeTwist {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (ψ : StateSpace) :
    Memℓp (fun p : ℤ × ℤˣ ↦ (α * β) ^ (-p.1) * α ^ (p.2 : ℤ) * ψ p) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine (summable_norm_sq_state ψ).congr fun p ↦ ?_
  have hab : ‖α * β‖ = 1 := by rw [norm_mul, hα, hβ, mul_one]
  rw [norm_mul, norm_mul, norm_zpow, hab, one_zpow, one_mul, norm_zpow, hα, one_zpow, one_mul]

/-- Unitary gauge twist `(gaugeTwistState hβ hα ψ) (x, z) = (α * β) ^ (-x) * α ^ z * ψ (x, z)`
intertwining `generalWalkOp` with `rotWalkOp`. -/
noncomputable def gaugeTwistState {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (ψ : StateSpace) :
    StateSpace :=
  ⟨fun p ↦ (α * β) ^ (-p.1) * α ^ (p.2 : ℤ) * ψ p, memℓp_gaugeTwist hβ hα ψ⟩

@[simp]
theorem gaugeTwistState_apply {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (ψ : StateSpace)
    (x : ℤ) (z : ℤˣ) :
    gaugeTwistState hβ hα ψ (x, z) = (α * β) ^ (-x) * α ^ (z : ℤ) * ψ (x, z) := by rfl

/-- Exact `n`-step gauge reduction expressing `generalQuantumWalk ϕ hβ hα θ ψ₀ n` in terms of
`rotQuantumWalk θ (gaugeTwistState hβ hα ψ₀) n`. -/
theorem generalQuantumWalk_eq_rotQuantumWalk_gaugeTwist (ϕ : ℝ) {β α : ℂ}
    (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    generalQuantumWalk ϕ hβ hα θ ψ₀ n (x, z) =
      Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x * α ^ (-(z : ℤ)) *
        rotQuantumWalk θ (gaugeTwistState hβ hα ψ₀) n (x, z) := by
  have ha0 : α ≠ 0 := by intro h; simp [h] at hα
  have hb0 : β ≠ 0 := by intro h; simp [h] at hβ
  induction n generalizing x z with
  | zero =>
    simp only [generalQuantumWalk_zero, rotQuantumWalk_zero, Nat.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul, gaugeTwistState_apply]
    calc
      ψ₀ (x, z)
        = ((α * β) ^ x * (α * β) ^ (-x)) * (α ^ (-(z : ℤ)) * α ^ (z : ℤ)) * ψ₀ (x, z) := by
            rw [← zpow_add₀ (mul_ne_zero ha0 hb0), add_neg_cancel, zpow_zero, one_mul,
              ← zpow_add₀ ha0, neg_add_cancel, zpow_zero, one_mul]
      _ = (α * β) ^ x * α ^ (-(z : ℤ)) * ((α * β) ^ (-x) * α ^ (z : ℤ) * ψ₀ (x, z)) := by ring
  | succ n ih =>
    rw [generalQuantumWalk_succ, generalWalkOp_apply, rotQuantumWalk_succ, rotWalkOp_def,
      homWalkOp_apply]
    simp_rw [ih (x - (z : ℤ)), rotationCoinUnitary_coe, generalCoin_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hexp :
        Complex.exp (Complex.I * (ϕ : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) =
          Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (ϕ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hzpow_ab :
        β ^ (z : ℤ) * (α * β) ^ (x - (z : ℤ)) = (α * β) ^ x * α ^ (-(z : ℤ)) := by
      rw [mul_zpow, mul_zpow, show x - (z : ℤ) = x + -(z : ℤ) by omega, zpow_add₀ ha0,
        zpow_add₀ hb0]
      calc
        β ^ (z : ℤ) * (α ^ x * α ^ (-(z : ℤ)) * (β ^ x * β ^ (-(z : ℤ))))
          = α ^ x * β ^ x * α ^ (-(z : ℤ)) * (β ^ (z : ℤ) * β ^ (-(z : ℤ))) := by ring
        _ = α ^ x * β ^ x * α ^ (-(z : ℤ)) := by
            rw [← zpow_add₀ hb0, add_neg_cancel, zpow_zero, mul_one]
    have hzpow_a : α ^ (w : ℤ) * α ^ (-(w : ℤ)) = 1 := by
      rw [← zpow_add₀ ha0, add_neg_cancel, zpow_zero]
    calc
      Complex.exp (Complex.I * (ϕ : ℂ)) * β ^ (z : ℤ) * rotationCoin θ z w * α ^ (w : ℤ) *
          (Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ (x - (z : ℤ)) *
            α ^ (-(w : ℤ)) * rotQuantumWalk θ (gaugeTwistState hβ hα ψ₀) n (x - (z : ℤ), w))
        = (Complex.exp (Complex.I * (ϕ : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ))) *
            (β ^ (z : ℤ) * (α * β) ^ (x - (z : ℤ))) * (α ^ (w : ℤ) * α ^ (-(w : ℤ))) *
            rotationCoin θ z w *
            rotQuantumWalk θ (gaugeTwistState hβ hα ψ₀) n (x - (z : ℤ), w) := by ring
      _ = Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (ϕ : ℂ)) * (α * β) ^ x * α ^ (-(z : ℤ)) *
            (rotationCoin θ z w *
              rotQuantumWalk θ (gaugeTwistState hβ hα ψ₀) n (x - (z : ℤ), w)) := by
          rw [hexp, hzpow_ab, hzpow_a]; ring

/-! ### Series expansion, Feynman formula, and basis-state phase relation -/

/-- `n`-step Feynman-path series expansion for `generalQuantumWalk`. -/
theorem generalQuantumWalk_eq_tsum_fin (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    generalQuantumWalk ϕ hβ hα θ ψ₀ n (x, z) =
      Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) *
        ∑' k : Fin n → ℕ,
          ((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
            (α * β) ^ (x - pathXFin x z k) * α ^ ((pathZFin z k : ℤ) - (z : ℤ)) *
            ψ₀ (pathXFin x z k, pathZFin z k) := by
  have ha0 : α ≠ 0 := by intro h; simp [h] at hα
  have hb0 : β ≠ 0 := by intro h; simp [h] at hβ
  rw [generalQuantumWalk_eq_rotQuantumWalk_gaugeTwist, rotQuantumWalk_eq_tsum_fin]
  have hpull :
      (α * β) ^ x * α ^ (-(z : ℤ)) *
          ∑' k : Fin n → ℕ,
            ((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
              gaugeTwistState hβ hα ψ₀ (pathXFin x z k, pathZFin z k) =
        ∑' k : Fin n → ℕ,
          ((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
            (α * β) ^ (x - pathXFin x z k) * α ^ ((pathZFin z k : ℤ) - (z : ℤ)) *
            ψ₀ (pathXFin x z k, pathZFin z k) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [gaugeTwistState_apply]
    have hab : (α * β) ^ x * (α * β) ^ (-pathXFin x z k) = (α * β) ^ (x - pathXFin x z k) := by
      rw [← zpow_add₀ (mul_ne_zero ha0 hb0), sub_eq_add_neg]
    have ha : α ^ (-(z : ℤ)) * α ^ (pathZFin z k : ℤ) = α ^ ((pathZFin z k : ℤ) - (z : ℤ)) := by
      rw [← zpow_add₀ ha0, sub_eq_add_neg, add_comm]
    calc
      (α * β) ^ x * α ^ (-(z : ℤ)) *
          (((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
            ((α * β) ^ (-pathXFin x z k) * α ^ (pathZFin z k : ℤ) *
              ψ₀ (pathXFin x z k, pathZFin z k)))
        = ((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
            ((α * β) ^ x * (α * β) ^ (-pathXFin x z k)) *
            (α ^ (-(z : ℤ)) * α ^ (pathZFin z k : ℤ)) *
            ψ₀ (pathXFin x z k, pathZFin z k) := by ring
      _ = ((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
            (α * β) ^ (x - pathXFin x z k) * α ^ ((pathZFin z k : ℤ) - (z : ℤ)) *
            ψ₀ (pathXFin x z k, pathZFin z k) := by rw [hab, ha]
  calc
    Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x * α ^ (-(z : ℤ)) *
        ∑' k : Fin n → ℕ,
          ((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
            gaugeTwistState hβ hα ψ₀ (pathXFin x z k, pathZFin z k)
      = Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) *
          ((α * β) ^ x * α ^ (-(z : ℤ)) *
            ∑' k : Fin n → ℕ,
              ((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
                gaugeTwistState hβ hα ψ₀ (pathXFin x z k, pathZFin z k)) := by ring
    _ = _ := by rw [hpull]

/-- Feynman formula for the homogeneous quantum walk with general unitary coin
`exp(i ϕ) Z_β exp(i θ σ₁) Z_α`. -/
theorem feynman_formula_generalCoin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    generalQuantumWalk ϕ hβ hα (θ : ℝ) ψ₀ n (x, z) =
      Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * Complex.exp ((n : ℂ) * (θ : ℝ)) *
        ∫ ω, Complex.I ^ (maState N n ω).val *
          (α * β) ^ (x - maPos N x z n ω) * α ^ ((maDir N z n ω : ℤ) - (z : ℤ)) *
          ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P := by
  have ha0 : α ≠ 0 := by intro h; simp [h] at hα
  have hb0 : β ≠ 0 := by intro h; simp [h] at hβ
  rw [generalQuantumWalk_eq_rotQuantumWalk_gaugeTwist,
    feynman_formula θ N hInd hLaw (gaugeTwistState hβ hα ψ₀) n x z]
  have hpull :
      (α * β) ^ x * α ^ (-(z : ℤ)) *
          (∫ ω, Complex.I ^ (maState N n ω).val *
            gaugeTwistState hβ hα ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P) =
        ∫ ω, Complex.I ^ (maState N n ω).val *
          (α * β) ^ (x - maPos N x z n ω) * α ^ ((maDir N z n ω : ℤ) - (z : ℤ)) *
          ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [gaugeTwistState_apply]
    have hab : (α * β) ^ x * (α * β) ^ (-maPos N x z n ω) = (α * β) ^ (x - maPos N x z n ω) := by
      rw [← zpow_add₀ (mul_ne_zero ha0 hb0), sub_eq_add_neg]
    have ha : α ^ (-(z : ℤ)) * α ^ (maDir N z n ω : ℤ) = α ^ ((maDir N z n ω : ℤ) - (z : ℤ)) := by
      rw [← zpow_add₀ ha0, sub_eq_add_neg, add_comm]
    calc
      (α * β) ^ x * α ^ (-(z : ℤ)) *
          (Complex.I ^ (maState N n ω).val *
            ((α * β) ^ (-maPos N x z n ω) * α ^ (maDir N z n ω : ℤ) *
              ψ₀ (maPos N x z n ω, maDir N z n ω)))
        = Complex.I ^ (maState N n ω).val *
            ((α * β) ^ x * (α * β) ^ (-maPos N x z n ω)) *
            (α ^ (-(z : ℤ)) * α ^ (maDir N z n ω : ℤ)) *
            ψ₀ (maPos N x z n ω, maDir N z n ω) := by ring
      _ = Complex.I ^ (maState N n ω).val *
            (α * β) ^ (x - maPos N x z n ω) * α ^ ((maDir N z n ω : ℤ) - (z : ℤ)) *
            ψ₀ (maPos N x z n ω, maDir N z n ω) := by rw [hab, ha]
  calc
    Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x * α ^ (-(z : ℤ)) *
        (Complex.exp ((n : ℂ) * (θ : ℝ)) *
          ∫ ω, Complex.I ^ (maState N n ω).val *
            gaugeTwistState hβ hα ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P)
      = Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * Complex.exp ((n : ℂ) * (θ : ℝ)) *
          ((α * β) ^ x * α ^ (-(z : ℤ)) *
            ∫ ω, Complex.I ^ (maState N n ω).val *
              gaugeTwistState hβ hα ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P) := by ring
    _ = _ := by rw [hpull]

/-- Feynman formula for general unitary coins expressed via `(S_n, T_n) = (maState, maAdditive)`. -/
theorem feynman_formula_generalCoin_maAdditive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    generalQuantumWalk ϕ hβ hα (θ : ℝ) ψ₀ n (x, z) =
      Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * Complex.exp ((n : ℂ) * (θ : ℝ)) *
        ∫ ω, Complex.I ^ (maState N n ω).val *
          (α * β) ^ ((z : ℤ) * maAdditive N n ω) *
          α ^ ((((-1 : ℤˣ) ^ (maState N n ω).val * z : ℤˣ) : ℤ) - (z : ℤ)) *
          ψ₀ (x - (z : ℤ) * maAdditive N n ω, (-1 : ℤˣ) ^ (maState N n ω).val * z) ∂P := by
  rw [feynman_formula_generalCoin ϕ hβ hα θ N hInd hLaw ψ₀ n x z]
  congr 1
  refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp only
  have hsub : x - maPos N x z n ω = (z : ℤ) * maAdditive N n ω := by
    rw [maPos_eq_sub_mul_maAdditive]; ring
  rw [hsub, maPos_eq_sub_mul_maAdditive, maDir_def]

private lemma rotQuantumWalk_smul (θ : ℝ) (c : ℂ) (ψ₀ : StateSpace) (n : ℕ) :
    rotQuantumWalk θ (c • ψ₀) n = c • rotQuantumWalk θ ψ₀ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Exact phase relation between basis-started general-coin amplitudes and pure rotation
amplitudes: `ψ_n^{ξ; ϕ; β, α; θ}(x, z) = exp(i n ϕ) (α β)^x α^{ξ - z} ψ_n^{ξ; θ}(x, z)`. -/
theorem generalQuantumWalk_basisVec_eq (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    (θ : ℝ) (ξ : ℤˣ) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    generalQuantumWalk ϕ hβ hα θ (basisVec 0 ξ) n (x, z) =
      Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x *
        α ^ ((ξ : ℤ) - (z : ℤ)) * rotQuantumWalk θ (basisVec 0 ξ) n (x, z) := by
  have ha0 : α ≠ 0 := by intro h; simp [h] at hα
  have htwist : gaugeTwistState hβ hα (basisVec 0 ξ) = α ^ (ξ : ℤ) • basisVec 0 ξ := by
    ext ⟨y, w⟩
    rw [gaugeTwistState_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply]
    split_ifs with h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · simp
  rw [generalQuantumWalk_eq_rotQuantumWalk_gaugeTwist, htwist, rotQuantumWalk_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have ha : α ^ (-(z : ℤ)) * α ^ (ξ : ℤ) = α ^ ((ξ : ℤ) - (z : ℤ)) := by
    rw [← zpow_add₀ ha0, sub_eq_add_neg, add_comm]
  calc
    Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x * α ^ (-(z : ℤ)) *
        (α ^ (ξ : ℤ) * rotQuantumWalk θ (basisVec 0 ξ) n (x, z))
      = Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x *
          (α ^ (-(z : ℤ)) * α ^ (ξ : ℤ)) * rotQuantumWalk θ (basisVec 0 ξ) n (x, z) := by ring
    _ = _ := by rw [ha]

end Papers.arxiv_2510_12038

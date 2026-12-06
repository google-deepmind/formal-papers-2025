module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2511_11997.CanonicalEigenbasis
public import Papers.arxiv_2511_11997.LyapunovLmiDefs
public import Papers.arxiv_2511_11997.LyapunovStability
public import TauCeti.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convex LMI Synthesis, Congruence Linearization, and ADMM Certificate Optimization

Formalizes the Schur-complement and congruence-linearization synthesis LMIs from Section 4.E
(`main.tex` lines 1146--1189, Eqs. (38)--(42)) and the constrained imitation-learning
convexification and ADMM stability-certificate optimization from Section 4.F (`main.tex`
lines 1296--1346, Eqs. (43)--(45) and Algorithm 1) of Biazetto, Fiacchini, Prieur, and de Andrade
(`arXiv:2511.11997v1`), proved under standard Lean axioms.

## Main declarations & source correspondence (`main.tex`)

- Section 4.E Schur complement & congruence linearization (lines 1146--1189, Eqs. (38)--(42)):
  `thetaP`, `schurNvCol`, `schurLmiP`,
  `schurLmiP_posDef_iff`, `thetaH`, `synthesisLMI`, `synthesisLMI_posDef_iff`,
  `stateConstraintLmiH1`, `stateConstraintLmiH1_posSemidef_iff`, `gammaStarMatrix`,
  `neg_gammaStarMatrix_posSemidef_iff`, `hlmi2_of_neg_gammaStarMatrix_posSemidef`,
  `residualAlphaFeasibleSet`, `convex_residualAlphaFeasibleSet`,
  `tildeRnu_gram_sub_tildeRu_gram_posSemidef`, `residualAlpha_of_tildeRnu_bound`.
- Section 4.F Convexify & Algorithm 1 (lines 1296--1346, Eqs. (43)--(45)):
  `SynthesisCertVars`, `coupling_eq_iff`,
  `isLinearMap_synthesisLMI`, `convex_synthesisFeasibleSet`, `frobeniusNormSq`,
  `augmentedLagrangian`, `convexOn_augmentedLagrangian_cert`, `admmDualUpdate`,
  `admmDualUpdate_fixedPoint_iff`, `admm_converged_certificate_soundness`,
  `admm_converged_roa_and_stability`, `nonvacuous_convex_synthesis_and_admm`.
- Formalization notes (`main.tex` lines 1184, 1189): `counterexample_residual_op2_decay_rate`,
  `counterexample_line1189_always_feasible`.
-/

public section
namespace Papers.arxiv_2511_11997
open scoped Matrix

/-! ### Schur-complement reformulation in $(P, \Lambda, \tilde{N})$ -/

/-- Upper-left Lyapunov-control block
$\Theta_P = A^T P + P A + P B \tilde{N}_{uz} + \tilde{N}_{uz}^T B^T P + (2\delta + \tau) P$. -/
def thetaP {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (P : Matrix (Fin n₀) (Fin n₀) ℝ) (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    Matrix (Fin n₀) (Fin n₀) ℝ :=
  Aᵀ * P + P * A + P * B * tildeN.tildeNuz + tildeN.tildeNuzᵀ * Bᵀ * P + (2 * δ + τ) • P
theorem thetaP_def {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) (δ τ : ℝ)
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    thetaP A B P δ τ tildeN = Aᵀ * P + P * A + P * B * tildeN.tildeNuz +
      tildeN.tildeNuzᵀ * Bᵀ * P + (2 * δ + τ) • P := by rfl
/-- Symmetry of `thetaP A B P δ τ tildeN` whenever $P$ is symmetric. -/
theorem isSymm_thetaP {n₀ nᵤ nφ : ℕ} {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    {B : Matrix (Fin n₀) (Fin nᵤ) ℝ} {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.IsSymm)
    (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    (thetaP A B P δ τ tildeN).IsSymm := by
  rw [thetaP_def A B P δ τ tildeN, Matrix.IsSymm]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, hP.eq, Matrix.mul_assoc]; ac_rfl
/-- Upper-right column block $[\tilde{N}_{\nu z}^T; \tilde{N}_{\nu x}^T]$ of `schurLmiP`. -/
def schurNvCol {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    Matrix (Fin n₀ ⊕ Fin nφ) (Fin nφ) ℝ :=
  Matrix.of fun r c ↦ Sum.casesOn r (fun i ↦ tildeN.tildeNvz c i) (fun j ↦ tildeN.tildeNvx c j)
theorem schurNvCol_def {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    schurNvCol tildeN = Matrix.of fun r c ↦
      Sum.casesOn r (fun i ↦ tildeN.tildeNvz c i) (fun j ↦ tildeN.tildeNvx c j) := by rfl
@[simp, grind =] theorem schurNvCol_inl {n₀ nᵤ nφ : ℕ}
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) (i : Fin n₀) (c : Fin nφ) :
    schurNvCol tildeN (Sum.inl i) c = tildeN.tildeNvz c i := by rfl
@[simp, grind =] theorem schurNvCol_inr {n₀ nᵤ nφ : ℕ}
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) (j : Fin nφ) (c : Fin nφ) :
    schurNvCol tildeN (Sum.inr j) c = tildeN.tildeNvx c j := by rfl
/-- Block $3 \times 3$ Schur-complement matrix in $(P, \Lambda, \tilde{N})$. -/
noncomputable def schurLmiP {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) (lam : Fin nφ → ℝ)
    (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    Matrix ((Fin n₀ ⊕ Fin nφ) ⊕ Fin nφ) ((Fin n₀ ⊕ Fin nφ) ⊕ Fin nφ) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (-thetaP A B P δ τ tildeN) (-(P * B * tildeN.tildeNux))
      (-(tildeN.tildeNuxᵀ * (Bᵀ * P))) ((1 - τ) • Matrix.diagonal lam))
    (schurNvCol tildeN) (schurNvCol tildeN)ᵀ (Matrix.diagonal fun i ↦ (lam i)⁻¹)
theorem schurLmiP_def {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) (lam : Fin nφ → ℝ)
    (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    schurLmiP A B P lam δ τ tildeN =
      Matrix.fromBlocks
        (Matrix.fromBlocks (-thetaP A B P δ τ tildeN) (-(P * B * tildeN.tildeNux))
          (-(tildeN.tildeNuxᵀ * (Bᵀ * P))) ((1 - τ) • Matrix.diagonal lam))
        (schurNvCol tildeN) (schurNvCol tildeN)ᵀ (Matrix.diagonal fun i ↦ (lam i)⁻¹) := by rfl
/-- Symmetry of `schurLmiP` whenever $P$ is symmetric. -/
theorem isSymm_schurLmiP {n₀ nᵤ nφ : ℕ} {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    {B : Matrix (Fin n₀) (Fin nᵤ) ℝ} {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.IsSymm)
    (lam : Fin nφ → ℝ) (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    (schurLmiP A B P lam δ τ tildeN).IsSymm := by
  rw [schurLmiP_def]; refine Matrix.IsSymm.fromBlocks ?_ rfl (Matrix.isSymm_diagonal _)
  refine Matrix.IsSymm.fromBlocks (isSymm_thetaP hP δ τ tildeN).neg ?_
    ((Matrix.isSymm_diagonal lam).smul (1 - τ))
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, hP.eq]
private lemma posDef_fromBlocks₂₂_iff {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ}
    (hD : D.PosDef) : (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Invertible D := hD.isUnit.invertible
  have hBH : Bᴴ = Bᵀ := by simp
  rw [← hBH]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu := (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂
      (A := A) (B := B) (C := Bᴴ) (D := D)).mp h.isUnit
    rw [Matrix.invOf_eq_nonsing_inv] at hu
    exact ((Matrix.PosDef.fromBlocks₂₂ A B hD).mp h.posSemidef).posDef_iff_isUnit.mpr hu
  · have hu : IsUnit (A - B * ⅟D * Bᴴ) := by rw [Matrix.invOf_eq_nonsing_inv]; exact h.isUnit
    exact ((Matrix.PosDef.fromBlocks₂₂ A B hD).mpr h.posSemidef).posDef_iff_isUnit.mpr
      (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂.mpr hu)
private lemma schurNvCol_mul_diagonal_mul_transpose {n₀ nᵤ nφ : ℕ} (lam : Fin nφ → ℝ)
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    schurNvCol tildeN * Matrix.diagonal lam * (schurNvCol tildeN)ᵀ =
      Matrix.fromBlocks
        (tildeN.tildeNvzᵀ * Matrix.diagonal lam * tildeN.tildeNvz)
        (tildeN.tildeNvzᵀ * Matrix.diagonal lam * tildeN.tildeNvx)
        (tildeN.tildeNvxᵀ * Matrix.diagonal lam * tildeN.tildeNvz)
        (tildeN.tildeNvxᵀ * Matrix.diagonal lam * tildeN.tildeNvx) := by
  ext r c; rcases r with i | i <;> rcases c with j | j <;>
    simp only [Matrix.mul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
      schurNvCol_inl, schurNvCol_inr]
private lemma inv_diagonal_pos {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hd i).ne'
private lemma posDef_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 :=
  ⟨Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
   Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)⟩
/-- Exact Schur-complement equivalence between positive definiteness of `schurLmiP` and
negative definiteness of `coreLyapunovMatrix` whenever $\lambda > 0$ coordinatewise. -/
theorem schurLmiP_posDef_iff {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) {lam : Fin nφ → ℝ}
    (hlam : ∀ i, 0 < lam i) (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    (schurLmiP A B P lam δ τ tildeN).PosDef ↔
      (- coreLyapunovMatrix A B P lam δ τ tildeN).PosDef := by
  have hlamInv : ∀ i, 0 < (lam i)⁻¹ := fun i ↦ inv_pos.mpr (hlam i)
  have hD : (Matrix.diagonal fun i ↦ (lam i)⁻¹).PosDef := Matrix.PosDef.diagonal hlamInv
  have hDinv : (Matrix.diagonal fun i ↦ (lam i)⁻¹)⁻¹ = Matrix.diagonal lam := by
    rw [inv_diagonal_pos hlamInv]; ext i j; simp [Matrix.diagonal_apply]
  rw [schurLmiP_def, posDef_fromBlocks₂₂_iff _ _ hD, hDinv, schurNvCol_mul_diagonal_mul_transpose]
  suffices hEq :
      Matrix.fromBlocks (-thetaP A B P δ τ tildeN) (-(P * B * tildeN.tildeNux))
        (-(tildeN.tildeNuxᵀ * (Bᵀ * P))) ((1 - τ) • Matrix.diagonal lam) -
      Matrix.fromBlocks (tildeN.tildeNvzᵀ * Matrix.diagonal lam * tildeN.tildeNvz)
        (tildeN.tildeNvzᵀ * Matrix.diagonal lam * tildeN.tildeNvx)
        (tildeN.tildeNvxᵀ * Matrix.diagonal lam * tildeN.tildeNvz)
        (tildeN.tildeNvxᵀ * Matrix.diagonal lam * tildeN.tildeNvx) =
      - coreLyapunovMatrix A B P lam δ τ tildeN by rw [hEq]
  rw [coreLyapunovMatrix_eq_fromBlocks, thetaP_def]
  ext r c; rcases r with i | i <;> rcases c with j | j <;>
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc] <;> ring

/-! ### Congruence linearization $\mathrm{LMI}(\bar{H}, \bar{L}) \succ 0$ -/

/-- Linearized LMI certificate variables $(\bar{H}, \bar{L}) = (H_1, h_2, L_1, L_2, L_3, L_4)$
with diagonal $H_2 = \mathrm{diag}(h_2)$. -/
@[ext] structure SynthesisCertVars (n₀ nᵤ nφ : ℕ) where
  /-- Inverse Lyapunov matrix variable $H_1 = P^{-1} \in \mathbb{R}^{n_0 \times n_0}$. -/
  H1 : Matrix (Fin n₀) (Fin n₀) ℝ
  /-- Diagonal inverse sector-multiplier entries $h_2 \in \mathbb{R}^{n_\phi}$. -/
  h2 : Fin nφ → ℝ
  /-- Linearized state-to-control gain $L_1 = \tilde{N}_{uz} H_1$. -/
  L1 : Matrix (Fin nᵤ) (Fin n₀) ℝ
  /-- Linearized nonlinearity-to-control gain $L_2 = \tilde{N}_{ux} H_2$. -/
  L2 : Matrix (Fin nᵤ) (Fin nφ) ℝ
  /-- Linearized state-to-pre-activation gain $L_3 = \tilde{N}_{\nu z} H_1$. -/
  L3 : Matrix (Fin nφ) (Fin n₀) ℝ
  /-- Linearized nonlinearity-to-pre-activation gain $L_4 = \tilde{N}_{\nu x} H_2$. -/
  L4 : Matrix (Fin nφ) (Fin nφ) ℝ
namespace SynthesisCertVars
section AlgebraicInstances
variable {n₀ nᵤ nφ : ℕ}
instance instZero : Zero (SynthesisCertVars n₀ nᵤ nφ) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance instAdd : Add (SynthesisCertVars n₀ nᵤ nφ) :=
  ⟨fun u v ↦ ⟨u.H1 + v.H1, u.h2 + v.h2, u.L1 + v.L1, u.L2 + v.L2, u.L3 + v.L3, u.L4 + v.L4⟩⟩
instance instNeg : Neg (SynthesisCertVars n₀ nᵤ nφ) :=
  ⟨fun u ↦ ⟨-u.H1, -u.h2, -u.L1, -u.L2, -u.L3, -u.L4⟩⟩
instance instSub : Sub (SynthesisCertVars n₀ nᵤ nφ) :=
  ⟨fun u v ↦ ⟨u.H1 - v.H1, u.h2 - v.h2, u.L1 - v.L1, u.L2 - v.L2, u.L3 - v.L3, u.L4 - v.L4⟩⟩
instance instSMulReal : SMul ℝ (SynthesisCertVars n₀ nᵤ nφ) :=
  ⟨fun c u ↦ ⟨c • u.H1, c • u.h2, c • u.L1, c • u.L2, c • u.L3, c • u.L4⟩⟩
@[simp, grind =] theorem zero_H1 : (0 : SynthesisCertVars n₀ nᵤ nφ).H1 = 0 := by rfl
@[simp, grind =] theorem zero_h2 : (0 : SynthesisCertVars n₀ nᵤ nφ).h2 = 0 := by rfl
@[simp, grind =] theorem zero_L1 : (0 : SynthesisCertVars n₀ nᵤ nφ).L1 = 0 := by rfl
@[simp, grind =] theorem zero_L2 : (0 : SynthesisCertVars n₀ nᵤ nφ).L2 = 0 := by rfl
@[simp, grind =] theorem zero_L3 : (0 : SynthesisCertVars n₀ nᵤ nφ).L3 = 0 := by rfl
@[simp, grind =] theorem zero_L4 : (0 : SynthesisCertVars n₀ nᵤ nφ).L4 = 0 := by rfl
@[simp, grind =] theorem add_H1 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u + v).H1 = u.H1 + v.H1 := by rfl
@[simp, grind =] theorem add_h2 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u + v).h2 = u.h2 + v.h2 := by rfl
@[simp, grind =] theorem add_L1 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u + v).L1 = u.L1 + v.L1 := by rfl
@[simp, grind =] theorem add_L2 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u + v).L2 = u.L2 + v.L2 := by rfl
@[simp, grind =] theorem add_L3 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u + v).L3 = u.L3 + v.L3 := by rfl
@[simp, grind =] theorem add_L4 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u + v).L4 = u.L4 + v.L4 := by rfl
@[simp, grind =] theorem neg_H1 (u : SynthesisCertVars n₀ nᵤ nφ) : (-u).H1 = -u.H1 := by rfl
@[simp, grind =] theorem neg_h2 (u : SynthesisCertVars n₀ nᵤ nφ) : (-u).h2 = -u.h2 := by rfl
@[simp, grind =] theorem neg_L1 (u : SynthesisCertVars n₀ nᵤ nφ) : (-u).L1 = -u.L1 := by rfl
@[simp, grind =] theorem neg_L2 (u : SynthesisCertVars n₀ nᵤ nφ) : (-u).L2 = -u.L2 := by rfl
@[simp, grind =] theorem neg_L3 (u : SynthesisCertVars n₀ nᵤ nφ) : (-u).L3 = -u.L3 := by rfl
@[simp, grind =] theorem neg_L4 (u : SynthesisCertVars n₀ nᵤ nφ) : (-u).L4 = -u.L4 := by rfl
@[simp, grind =] theorem sub_H1 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u - v).H1 = u.H1 - v.H1 := by rfl
@[simp, grind =] theorem sub_h2 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u - v).h2 = u.h2 - v.h2 := by rfl
@[simp, grind =] theorem sub_L1 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u - v).L1 = u.L1 - v.L1 := by rfl
@[simp, grind =] theorem sub_L2 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u - v).L2 = u.L2 - v.L2 := by rfl
@[simp, grind =] theorem sub_L3 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u - v).L3 = u.L3 - v.L3 := by rfl
@[simp, grind =] theorem sub_L4 (u v : SynthesisCertVars n₀ nᵤ nφ) :
    (u - v).L4 = u.L4 - v.L4 := by rfl
@[simp, grind =] theorem smul_H1 (c : ℝ) (u : SynthesisCertVars n₀ nᵤ nφ) :
    (c • u).H1 = c • u.H1 := by rfl
@[simp, grind =] theorem smul_h2 (c : ℝ) (u : SynthesisCertVars n₀ nᵤ nφ) :
    (c • u).h2 = c • u.h2 := by rfl
@[simp, grind =] theorem smul_L1 (c : ℝ) (u : SynthesisCertVars n₀ nᵤ nφ) :
    (c • u).L1 = c • u.L1 := by rfl
@[simp, grind =] theorem smul_L2 (c : ℝ) (u : SynthesisCertVars n₀ nᵤ nφ) :
    (c • u).L2 = c • u.L2 := by rfl
@[simp, grind =] theorem smul_L3 (c : ℝ) (u : SynthesisCertVars n₀ nᵤ nφ) :
    (c • u).L3 = c • u.L3 := by rfl
@[simp, grind =] theorem smul_L4 (c : ℝ) (u : SynthesisCertVars n₀ nᵤ nφ) :
    (c • u).L4 = c • u.L4 := by rfl
instance instAddCommGroup : AddCommGroup (SynthesisCertVars n₀ nᵤ nφ) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
instance instModuleReal : Module ℝ (SynthesisCertVars n₀ nᵤ nφ) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp
end AlgebraicInstances
section Blocks
variable {n₀ nᵤ nφ : ℕ} (v : SynthesisCertVars n₀ nᵤ nφ)
/-- Diagonal matrix $H_2 = \mathrm{diag}(h_2)$ associated with `v`. -/
def H2 : Matrix (Fin nφ) (Fin nφ) ℝ := Matrix.diagonal v.h2
theorem H2_def : v.H2 = Matrix.diagonal v.h2 := by rfl
/-- Combined block-diagonal scaling matrix $H = \mathrm{diag}(H_1, H_2)$. -/
def certBlockH : Matrix (Fin n₀ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ := Matrix.fromBlocks v.H1 0 0 v.H2
theorem certBlockH_def : v.certBlockH = Matrix.fromBlocks v.H1 0 0 v.H2 := by rfl
/-- Combined linearized gain block $L = \begin{bmatrix} L_1 & L_2 \\ L_3 & L_4 \end{bmatrix}$. -/
def certBlockL : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ :=
  Matrix.fromBlocks v.L1 v.L2 v.L3 v.L4
theorem certBlockL_def : v.certBlockL = Matrix.fromBlocks v.L1 v.L2 v.L3 v.L4 := by rfl
/-- Normalized controller block $\tilde{N} = L H^{-1}$ recovered from `v`. -/
noncomputable def recoveredBlock : NormalizedControllerBlock n₀ nᵤ nφ :=
  ⟨v.L1 * v.H1⁻¹, v.L2 * v.H2⁻¹, v.L3 * v.H1⁻¹, v.L4 * v.H2⁻¹⟩
theorem recoveredBlock_def : v.recoveredBlock =
    ⟨v.L1 * v.H1⁻¹, v.L2 * v.H2⁻¹, v.L3 * v.H1⁻¹, v.L4 * v.H2⁻¹⟩ := by rfl
@[simp, grind =] theorem recoveredBlock_tildeNuz :
    v.recoveredBlock.tildeNuz = v.L1 * v.H1⁻¹ := by rfl
@[simp, grind =] theorem recoveredBlock_tildeNux :
    v.recoveredBlock.tildeNux = v.L2 * v.H2⁻¹ := by rfl
@[simp, grind =] theorem recoveredBlock_tildeNvz :
    v.recoveredBlock.tildeNvz = v.L3 * v.H1⁻¹ := by rfl
@[simp, grind =] theorem recoveredBlock_tildeNvx :
    v.recoveredBlock.tildeNvx = v.L4 * v.H2⁻¹ := by rfl
end Blocks
end SynthesisCertVars

/-- Explicit inverse of `v.certBlockH` when $H_1 \succ 0$ and $h_2 > 0$. -/
theorem certBlockH_inv_eq {n₀ nᵤ nφ : ℕ} {v : SynthesisCertVars n₀ nᵤ nφ}
    (hH1 : v.H1.PosDef) (hh2 : ∀ i, 0 < v.h2 i) :
    (v.certBlockH)⁻¹ = Matrix.fromBlocks v.H1⁻¹ 0 0 v.H2⁻¹ := by
  have hH2 : v.H2.PosDef := SynthesisCertVars.H2_def v ▸ Matrix.PosDef.diagonal hh2
  refine Matrix.inv_eq_right_inv ?_
  rw [SynthesisCertVars.certBlockH_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, (posDef_mul_inv hH1).1,
    (posDef_mul_inv hH2).1, Matrix.fromBlocks_one]
/-- Block factorization $L H^{-1} = \tilde{N}$ for `v.recoveredBlock`. -/
theorem certBlockL_mul_certBlockH_inv {n₀ nᵤ nφ : ℕ} {v : SynthesisCertVars n₀ nᵤ nφ}
    (hH1 : v.H1.PosDef) (hh2 : ∀ i, 0 < v.h2 i) :
    v.certBlockL * (v.certBlockH)⁻¹ = v.recoveredBlock.tildeN := by
  rw [certBlockH_inv_eq hH1 hh2, SynthesisCertVars.certBlockL_def,
    NormalizedControllerBlock.tildeN_def, Matrix.fromBlocks_multiply]; simp
/-- Exact equivalence between $\tilde{N} H = L$ and $\tilde{N} = \mathrm{recoveredBlock}(v)$
when $H_1 \succ 0$ and $h_2 > 0$. -/
theorem coupling_eq_iff {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ)
    {v : SynthesisCertVars n₀ nᵤ nφ} (hH1 : v.H1.PosDef) (hh2 : ∀ i, 0 < v.h2 i) :
    tildeN.tildeN * v.certBlockH = v.certBlockL ↔ tildeN = v.recoveredBlock := by
  obtain ⟨h1R, h1L⟩ := posDef_mul_inv hH1
  obtain ⟨h2R, h2L⟩ := posDef_mul_inv (SynthesisCertVars.H2_def v ▸ Matrix.PosDef.diagonal hh2)
  rw [NormalizedControllerBlock.tildeN_def, SynthesisCertVars.certBlockH_def,
    SynthesisCertVars.certBlockL_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.fromBlocks_inj,
    NormalizedControllerBlock.ext_iff, SynthesisCertVars.recoveredBlock_tildeNuz,
    SynthesisCertVars.recoveredBlock_tildeNux, SynthesisCertVars.recoveredBlock_tildeNvz,
    SynthesisCertVars.recoveredBlock_tildeNvx]
  refine ⟨fun ⟨e1, e2, e3, e4⟩ ↦ ⟨by rw [← e1, Matrix.mul_assoc, h1R, Matrix.mul_one],
      by rw [← e2, Matrix.mul_assoc, h2R, Matrix.mul_one],
      by rw [← e3, Matrix.mul_assoc, h1R, Matrix.mul_one],
      by rw [← e4, Matrix.mul_assoc, h2R, Matrix.mul_one]⟩,
    fun ⟨e1, e2, e3, e4⟩ ↦ ⟨by rw [e1, Matrix.mul_assoc, h1L, Matrix.mul_one],
      by rw [e2, Matrix.mul_assoc, h2L, Matrix.mul_one],
      by rw [e3, Matrix.mul_assoc, h1L, Matrix.mul_one],
      by rw [e4, Matrix.mul_assoc, h2L, Matrix.mul_one]⟩⟩
/-- Linearized upper-left Lyapunov block
$\Theta_H = H_1 A^T + A H_1 + B L_1 + L_1^T B^T + (2\delta + \tau) H_1$. -/
def thetaH {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ) (v : SynthesisCertVars n₀ nᵤ nφ) :
    Matrix (Fin n₀) (Fin n₀) ℝ :=
  v.H1 * Aᵀ + A * v.H1 + B * v.L1 + v.L1ᵀ * Bᵀ + (2 * δ + τ) • v.H1
theorem thetaH_def {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ) (v : SynthesisCertVars n₀ nᵤ nφ) :
    thetaH A B δ τ v =
      v.H1 * Aᵀ + A * v.H1 + B * v.L1 + v.L1ᵀ * Bᵀ + (2 * δ + τ) • v.H1 := by rfl
/-- Upper-right column block $[L_3^T; L_4^T]$ of `synthesisLMI`. -/
def synthesisL34Col {n₀ nᵤ nφ : ℕ} (v : SynthesisCertVars n₀ nᵤ nφ) :
    Matrix (Fin n₀ ⊕ Fin nφ) (Fin nφ) ℝ :=
  Matrix.of fun r c ↦ Sum.casesOn r (fun i ↦ v.L3 c i) (fun j ↦ v.L4 c j)
theorem synthesisL34Col_def {n₀ nᵤ nφ : ℕ} (v : SynthesisCertVars n₀ nᵤ nφ) :
    synthesisL34Col v =
      Matrix.of fun r c ↦ Sum.casesOn r (fun i ↦ v.L3 c i) (fun j ↦ v.L4 c j) := by rfl
@[simp, grind =] theorem synthesisL34Col_inl {n₀ nᵤ nφ : ℕ} (v : SynthesisCertVars n₀ nᵤ nφ)
    (i : Fin n₀) (c : Fin nφ) : synthesisL34Col v (Sum.inl i) c = v.L3 c i := by rfl
@[simp, grind =] theorem synthesisL34Col_inr {n₀ nᵤ nφ : ℕ} (v : SynthesisCertVars n₀ nᵤ nφ)
    (j : Fin nφ) (c : Fin nφ) : synthesisL34Col v (Sum.inr j) c = v.L4 c j := by rfl
/-- Convexified synthesis matrix $\mathrm{LMI}(\bar{H}, \bar{L})$ on
`(Fin n₀ ⊕ Fin nφ) ⊕ Fin nφ`. -/
def synthesisLMI {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ) (v : SynthesisCertVars n₀ nᵤ nφ) :
    Matrix ((Fin n₀ ⊕ Fin nφ) ⊕ Fin nφ) ((Fin n₀ ⊕ Fin nφ) ⊕ Fin nφ) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (-thetaH A B δ τ v) (-(B * v.L2)) (-(v.L2ᵀ * Bᵀ)) ((1 - τ) • v.H2))
    (synthesisL34Col v) (synthesisL34Col v)ᵀ v.H2
theorem synthesisLMI_def {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ) (v : SynthesisCertVars n₀ nᵤ nφ) :
    synthesisLMI A B δ τ v =
      Matrix.fromBlocks
        (Matrix.fromBlocks (-thetaH A B δ τ v) (-(B * v.L2)) (-(v.L2ᵀ * Bᵀ)) ((1 - τ) • v.H2))
        (synthesisL34Col v) (synthesisL34Col v)ᵀ v.H2 := by rfl
/-- Congruence identity relating `synthesisLMI` and `schurLmiP` via $\mathrm{diag}(H_1, H_2, I)$. -/
theorem synthesisLMI_eq_congruence {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ) {v : SynthesisCertVars n₀ nᵤ nφ}
    (hH1 : v.H1.PosDef) (hh2 : ∀ i, 0 < v.h2 i) :
    let C : Matrix ((Fin n₀ ⊕ Fin nφ) ⊕ Fin nφ) ((Fin n₀ ⊕ Fin nφ) ⊕ Fin nφ) ℝ :=
      Matrix.fromBlocks v.certBlockH 0 0 1
    synthesisLMI A B δ τ v =
      Cᵀ * schurLmiP A B v.H1⁻¹ (fun i ↦ (v.h2 i)⁻¹) δ τ v.recoveredBlock * C := by
  intro C
  have hH1Symm : v.H1ᵀ = v.H1 := by simpa [Matrix.IsHermitian] using hH1.isHermitian
  have hPSymm : (v.H1⁻¹)ᵀ = v.H1⁻¹ := by simpa [Matrix.IsHermitian] using hH1.inv.isHermitian
  obtain ⟨h1R, h1L⟩ := posDef_mul_inv hH1
  have hH2Symm : v.H2ᵀ = v.H2 := SynthesisCertVars.H2_def v ▸ Matrix.diagonal_transpose v.h2
  have hH2Inv : v.H2⁻¹ = Matrix.diagonal fun i ↦ (v.h2 i)⁻¹ := by
    rw [SynthesisCertVars.H2_def, inv_diagonal_pos hh2]
  have hH2InvSymm : (v.H2⁻¹)ᵀ = v.H2⁻¹ := hH2Inv ▸ Matrix.diagonal_transpose _
  obtain ⟨h2R, h2L⟩ := posDef_mul_inv (SynthesisCertVars.H2_def v ▸ Matrix.PosDef.diagonal hh2)
  have hCSymm : Cᵀ = C := by
    simp [C, SynthesisCertVars.certBlockH_def, Matrix.fromBlocks_transpose, hH1Symm, hH2Symm]
  have hCol : v.certBlockH * schurNvCol v.recoveredBlock = synthesisL34Col v := by
    ext r c; rcases r with i | j
    · have hsum : (v.certBlockH * schurNvCol v.recoveredBlock) (Sum.inl i) c =
          ((v.L3 * v.H1⁻¹) * v.H1) c i := by
        rw [SynthesisCertVars.certBlockH_def, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          zero_mul, Finset.sum_const_zero, add_zero, schurNvCol_inl,
          SynthesisCertVars.recoveredBlock_tildeNvz, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show v.H1 i k = v.H1 k i from congrFun (congrFun hH1Symm.symm i) k, mul_comm]
      rw [hsum, Matrix.mul_assoc, h1L, Matrix.mul_one, synthesisL34Col_inl]
    · have hsum : (v.certBlockH * schurNvCol v.recoveredBlock) (Sum.inr j) c =
          ((v.L4 * v.H2⁻¹) * v.H2) c j := by
        rw [SynthesisCertVars.certBlockH_def, Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          zero_mul, Finset.sum_const_zero, zero_add, schurNvCol_inr,
          SynthesisCertVars.recoveredBlock_tildeNvx, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show v.H2 j k = v.H2 k j from congrFun (congrFun hH2Symm.symm j) k, mul_comm]
      rw [hsum, Matrix.mul_assoc, h2L, Matrix.mul_one, synthesisL34Col_inr]
  have hRow : (schurNvCol v.recoveredBlock)ᵀ * v.certBlockH = (synthesisL34Col v)ᵀ := by
    have hH : v.certBlockHᵀ = v.certBlockH := by
      simp [SynthesisCertVars.certBlockH_def, Matrix.fromBlocks_transpose, hH1Symm, hH2Symm]
    rw [← hH, ← Matrix.transpose_mul, hCol]
  have hTheta : v.H1 * (-thetaP A B v.H1⁻¹ δ τ v.recoveredBlock) * v.H1 = -thetaH A B δ τ v := by
    rw [Matrix.mul_neg, Matrix.neg_mul, neg_inj, thetaP_def, thetaH_def,
      SynthesisCertVars.recoveredBlock_tildeNuz]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_mul, hPSymm,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    have e1 : v.H1 * (Aᵀ * (v.H1⁻¹ * v.H1)) = v.H1 * Aᵀ := by rw [h1L, Matrix.mul_one]
    have e2 : v.H1 * (v.H1⁻¹ * (A * v.H1)) = A * v.H1 := by
      rw [← Matrix.mul_assoc, h1R, Matrix.one_mul]
    have e3 : v.H1 * (v.H1⁻¹ * (B * (v.L1 * (v.H1⁻¹ * v.H1)))) = B * v.L1 := by
      rw [h1L, Matrix.mul_one, ← Matrix.mul_assoc, h1R, Matrix.one_mul]
    have e4 : v.H1 * (v.H1⁻¹ * (v.L1ᵀ * (Bᵀ * (v.H1⁻¹ * v.H1)))) = v.L1ᵀ * Bᵀ := by
      rw [h1L, Matrix.mul_one, ← Matrix.mul_assoc, h1R, Matrix.one_mul]
    have e5 : (2 * δ + τ) • (v.H1 * (v.H1⁻¹ * v.H1)) = (2 * δ + τ) • v.H1 := by
      rw [h1L, Matrix.mul_one]
    rw [e1, e2, e3, e4, e5]
  have h12 : v.H1 * -(v.H1⁻¹ * B * v.recoveredBlock.tildeNux) * v.H2 = -(B * v.L2) := by
    rw [SynthesisCertVars.recoveredBlock_tildeNux, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    simp only [Matrix.mul_assoc, h2L, Matrix.mul_one]; rw [← Matrix.mul_assoc, h1R, Matrix.one_mul]
  have h21 : v.H2 * -(v.recoveredBlock.tildeNuxᵀ * (Bᵀ * v.H1⁻¹)) * v.H1 = -(v.L2ᵀ * Bᵀ) := by
    rw [SynthesisCertVars.recoveredBlock_tildeNux, Matrix.transpose_mul, hH2InvSymm,
      Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    simp only [Matrix.mul_assoc, h1L, Matrix.mul_one]; rw [← Matrix.mul_assoc, h2R, Matrix.one_mul]
  have h22 : v.H2 * ((1 - τ) • Matrix.diagonal fun i ↦ (v.h2 i)⁻¹) * v.H2 = (1 - τ) • v.H2 := by
    rw [← hH2Inv, Matrix.mul_smul, Matrix.smul_mul, h2R, Matrix.one_mul]
  have hDiagInv : (Matrix.diagonal fun i ↦ ((v.h2 i)⁻¹)⁻¹) = v.H2 := by
    rw [SynthesisCertVars.H2_def]; ext i j; simp [Matrix.diagonal_apply]
  rw [hCSymm]
  simp only [C, synthesisLMI_def, schurLmiP_def, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, hCol, hRow, hDiagInv]
  congr 1
  simp only [SynthesisCertVars.certBlockH_def, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, hTheta, h12, h21, h22]
/-- Exact congruence equivalence between `synthesisLMI A B δ τ v` and negative definiteness of
`coreLyapunovMatrix` at $P = H_1^{-1}$, $\lambda = h_2^{-1}$, and
$\tilde{N} = \mathrm{recoveredBlock}(v)$. -/
theorem synthesisLMI_posDef_iff {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ) {v : SynthesisCertVars n₀ nᵤ nφ}
    (hH1 : v.H1.PosDef) (hh2 : ∀ i, 0 < v.h2 i) :
    (synthesisLMI A B δ τ v).PosDef ↔
      (- coreLyapunovMatrix A B v.H1⁻¹ (fun i ↦ (v.h2 i)⁻¹) δ τ v.recoveredBlock).PosDef := by
  let C : Matrix ((Fin n₀ ⊕ Fin nφ) ⊕ Fin nφ) ((Fin n₀ ⊕ Fin nφ) ⊕ Fin nφ) ℝ :=
    Matrix.fromBlocks v.certBlockH 0 0 1
  have hH2 : v.H2.PosDef := SynthesisCertVars.H2_def v ▸ Matrix.PosDef.diagonal hh2
  have hCH : IsUnit v.certBlockH := by
    rw [SynthesisCertVars.certBlockH_def, Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨hH1.isUnit, hH2.isUnit⟩
  have hC : IsUnit C := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hCH, isUnit_one⟩
  have hCong : synthesisLMI A B δ τ v =
      star C * schurLmiP A B v.H1⁻¹ (fun i ↦ (v.h2 i)⁻¹) δ τ v.recoveredBlock * C := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact synthesisLMI_eq_congruence A B δ τ hH1 hh2
  rw [hCong, Matrix.IsUnit.posDef_star_left_conjugate_iff hC,
    schurLmiP_posDef_iff A B v.H1⁻¹ (fun i ↦ inv_pos.mpr (hh2 i)) δ τ v.recoveredBlock]
/-- Linearized polyhedral ellipsoid-inclusion LMI block
$\begin{bmatrix} s_i^2 & (H_1 S_i)^T \\ H_1 S_i & H_1 \end{bmatrix}$ in $H_1 = P^{-1}$. -/
def stateConstraintLmiH1 {n_z n₀ : ℕ} (H1 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) (i : Fin n_z) :
    Matrix (Fin 1 ⊕ Fin n₀) (Fin 1 ⊕ Fin n₀) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (s i) ^ 2)
    (Matrix.of fun _ k ↦ (H1 *ᵥ S i) k) (Matrix.of fun k _ ↦ (H1 *ᵥ S i) k) H1
theorem stateConstraintLmiH1_def {n_z n₀ : ℕ} (H1 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) (i : Fin n_z) :
    stateConstraintLmiH1 H1 S s i =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (s i) ^ 2)
        (Matrix.of fun _ k ↦ (H1 *ᵥ S i) k) (Matrix.of fun k _ ↦ (H1 *ᵥ S i) k) H1 := by rfl
/-- Exact congruence equivalence between `stateConstraintLmiH1 H1 S s i` and
`stateConstraintLMI H1⁻¹ S s i` whenever $H_1 \succ 0$. -/
theorem stateConstraintLmiH1_posSemidef_iff {n_z n₀ : ℕ} {H1 : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hH1 : H1.PosDef) (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) (i : Fin n_z) :
    (stateConstraintLmiH1 H1 S s i).PosSemidef ↔ (stateConstraintLMI H1⁻¹ S s i).PosSemidef := by
  let U : Matrix (Fin 1 ⊕ Fin n₀) (Fin 1 ⊕ Fin n₀) ℝ := Matrix.fromBlocks 1 0 0 H1
  have hH1Symm : H1ᵀ = H1 := by simpa [Matrix.IsHermitian] using hH1.isHermitian
  have hU : IsUnit U := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, hH1.isUnit⟩
  have hCong : stateConstraintLmiH1 H1 S s i = star U * stateConstraintLMI H1⁻¹ S s i * U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [U, stateConstraintLmiH1_def, stateConstraintLMI_def, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, hH1Symm, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    have hR : (Matrix.of fun _ : Fin 1 ↦ fun k ↦ S i k) * H1 =
        Matrix.of fun _ k ↦ (H1 *ᵥ S i) k := by
      ext r c; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show H1 k c = H1 c k from congrFun (congrFun hH1Symm.symm k) c, mul_comm]
    have hL : H1 * (Matrix.of fun k ↦ fun _ : Fin 1 ↦ S i k) =
        Matrix.of fun k _ ↦ (H1 *ᵥ S i) k := by
      ext r c; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hR, hL, (posDef_mul_inv hH1).1, Matrix.one_mul]
  rw [hCong, Matrix.IsUnit.posSemidef_star_left_conjugate_iff hU]
/-- Tail-mode Schur-complement matrix
$\Gamma_{n_0+1}^* = \begin{bmatrix} 2\gamma(-\lambda_{n_0+1} + q_c + \delta) & 1 \\
1 & -\alpha \end{bmatrix}$. -/
def gammaStarMatrix (γ lamNext qc δ α : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ 2 * γ * (-lamNext + qc + δ))
    (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ -α)
theorem gammaStarMatrix_def (γ lamNext qc δ α : ℝ) :
    gammaStarMatrix γ lamNext qc δ α =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ 2 * γ * (-lamNext + qc + δ))
        (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ -α) := by rfl
private lemma finOne_posSemidef_iff (c : ℝ) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).PosSemidef ↔ 0 ≤ c := by
  refine ⟨fun h ↦ by simpa [dotProduct, Matrix.mulVec] using
    h.dotProduct_mulVec_nonneg (fun _ ↦ 1), fun hc ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i; fin_cases j; simp)
    fun x ↦ ?_
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.of_apply]
  nlinarith [sq_nonneg (x 0)]
/-- Exact Schur-complement equivalence for $-\Gamma_{n_0+1}^* \succeq 0$ when $\alpha > 0$. -/
theorem neg_gammaStarMatrix_posSemidef_iff (γ lamNext qc δ : ℝ) {α : ℝ} (hα : 0 < α) :
    (-gammaStarMatrix γ lamNext qc δ α).PosSemidef ↔
      2 * γ * (-lamNext + qc + δ) + 1 / α ≤ 0 := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ α
  have hD_diag : D = Matrix.diagonal fun _ : Fin 1 ↦ α := by ext i j; fin_cases i; fin_cases j; rfl
  have hD : D.PosDef := hD_diag ▸ Matrix.PosDef.diagonal fun _ ↦ hα
  let _ : Invertible D := hD.isUnit.invertible
  have hDinv : D⁻¹ = Matrix.of fun _ _ ↦ α⁻¹ := by
    rw [hD_diag, inv_diagonal_pos (fun _ ↦ hα)]; ext i j; fin_cases i; fin_cases j; rfl
  let B1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  have hNeg : - gammaStarMatrix γ lamNext qc δ α =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ -(2 * γ * (-lamNext + qc + δ))) B1 B1ᴴ D := by
    ext r c; rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [gammaStarMatrix_def, B1, D]
  rw [hNeg, Matrix.PosDef.fromBlocks₂₂ _ B1 hD]
  have hComp : Matrix.of (fun _ _ : Fin 1 ↦ -(2 * γ * (-lamNext + qc + δ))) -
      B1 * D⁻¹ * B1ᴴ = Matrix.of (fun _ _ : Fin 1 ↦ -(2 * γ * (-lamNext + qc + δ)) - α⁻¹) := by
    ext i j; fin_cases i; fin_cases j; simp [B1, hDinv, Matrix.mul_apply]
  rw [hComp, finOne_posSemidef_iff, one_div]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Convexity of synthesis feasible cone and ADMM stability-certificate objective -/

/-- Linearity of `thetaH A B δ τ` over $\mathbb{R}$. -/
theorem isLinearMap_thetaH {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ) :
    IsLinearMap ℝ (thetaH (nφ := nφ) A B δ τ) where
  map_add u w := by
    ext i j; simp only [thetaH_def, SynthesisCertVars.add_H1, SynthesisCertVars.add_L1,
      Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, smul_add, Matrix.add_apply]; ring
  map_smul c u := by
    ext i j; simp only [thetaH_def, SynthesisCertVars.smul_H1, SynthesisCertVars.smul_L1,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
/-- Linearity of `synthesisLMI A B δ τ` over $\mathbb{R}$. -/
theorem isLinearMap_synthesisLMI {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ) :
    IsLinearMap ℝ (synthesisLMI (nφ := nφ) A B δ τ) where
  map_add u w := by
    have hTh := (isLinearMap_thetaH (nφ := nφ) A B δ τ).map_add u w
    have hd : (u + w).H2 = u.H2 + w.H2 := by
      ext i j; by_cases hij : i = j <;> simp [SynthesisCertVars.H2_def, hij]
    ext r c; rcases r with (i | i) | i <;> rcases c with (j | j) | j <;>
      simp [synthesisLMI_def, hTh, hd, Matrix.mul_add, Matrix.add_mul] <;> ring
  map_smul k u := by
    have hTh := (isLinearMap_thetaH (nφ := nφ) A B δ τ).map_smul k u
    have hd := Matrix.diagonal_smul k u.h2
    ext r c; rcases r with (i | i) | i <;> rcases c with (j | j) | j <;>
      simp [synthesisLMI_def, hTh, SynthesisCertVars.H2_def, hd, Matrix.mul_smul,
        Matrix.smul_mul]; ring
/-- Linearity of `SynthesisCertVars.certBlockH` over $\mathbb{R}$. -/
theorem isLinearMap_certBlockH {n₀ nᵤ nφ : ℕ} :
    IsLinearMap ℝ (SynthesisCertVars.certBlockH (n₀ := n₀) (nᵤ := nᵤ) (nφ := nφ)) where
  map_add u w := by
    have hd : (u + w).H2 = u.H2 + w.H2 := by
      ext i j; by_cases hij : i = j <;> simp [SynthesisCertVars.H2_def, hij]
    ext r c; rcases r with i | i <;> rcases c with j | j <;>
      simp [SynthesisCertVars.certBlockH_def, hd]
  map_smul k u := by
    ext r c; rcases r with i | i <;> rcases c with j | j <;>
      simp [SynthesisCertVars.certBlockH_def, SynthesisCertVars.H2_def]
/-- Linearity of `SynthesisCertVars.certBlockL` over $\mathbb{R}$. -/
theorem isLinearMap_certBlockL {n₀ nᵤ nφ : ℕ} :
    IsLinearMap ℝ (SynthesisCertVars.certBlockL (n₀ := n₀) (nᵤ := nᵤ) (nφ := nφ)) where
  map_add u w := by simp [SynthesisCertVars.certBlockL_def, ← Matrix.fromBlocks_add]
  map_smul k u := by simp [SynthesisCertVars.certBlockL_def, ← Matrix.fromBlocks_smul]
/-- Convexity of the LMI synthesis feasible cone
$\{v \mid H_1 \succ 0 \land h_2 > 0 \land \mathrm{LMI}(\bar{H}, \bar{L}) \succ 0\}$. -/
theorem convex_synthesisFeasibleSet {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ) :
    Convex ℝ {v : SynthesisCertVars n₀ nᵤ nφ |
      v.H1.PosDef ∧ (∀ i, 0 < v.h2 i) ∧ (synthesisLMI A B δ τ v).PosDef} := by
  intro u ⟨hu1, hu2, hu3⟩ w ⟨hw1, hw2, hw3⟩ a b ha hb hab
  have hH1 : (a • u.H1 + b • w.H1).PosDef :=
    TauCeti.convex_setOfPred_posDef (𝕜 := ℝ) (R := ℝ) hu1 hw1 ha hb hab
  have hLmi : (a • synthesisLMI A B δ τ u + b • synthesisLMI A B δ τ w).PosDef :=
    TauCeti.convex_setOfPred_posDef (𝕜 := ℝ) (R := ℝ) hu3 hw3 ha hb hab
  refine ⟨hH1, fun i ↦ ?_, ?_⟩
  · simp only [SynthesisCertVars.add_h2, SynthesisCertVars.smul_h2, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hw2 i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hu2 i)) (mul_nonneg hb (hw2 i).le)
  · rw [(isLinearMap_synthesisLMI A B δ τ).map_add, (isLinearMap_synthesisLMI A B δ τ).map_smul,
      (isLinearMap_synthesisLMI A B δ τ).map_smul]; exact hLmi
/-- Convexity of $\{H_1 \mid \mathrm{stateConstraintLmiH1}(H_1, S, s, i) \succeq 0\}$. -/
theorem convex_stateConstraintLmiH1_set {n_z n₀ : ℕ} (S : Matrix (Fin n_z) (Fin n₀) ℝ)
    (s : Fin n_z → ℝ) (i : Fin n_z) :
    Convex ℝ {H1 : Matrix (Fin n₀) (Fin n₀) ℝ | (stateConstraintLmiH1 H1 S s i).PosSemidef} := by
  intro H1 h1 H1' h2 a b ha hb hab
  have hAff : stateConstraintLmiH1 (a • H1 + b • H1') S s i =
      a • stateConstraintLmiH1 H1 S s i + b • stateConstraintLmiH1 H1' S s i := by
    ext r c; rcases r with r0 | r0 <;> rcases c with c0 | c0
    · simp only [stateConstraintLmiH1_def, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination ((s i) ^ 2) * hab.symm
    · simp [stateConstraintLmiH1_def, Matrix.add_mulVec, Matrix.smul_mulVec]
    · simp [stateConstraintLmiH1_def, Matrix.add_mulVec, Matrix.smul_mulVec]
    · simp [stateConstraintLmiH1_def]
  change (stateConstraintLmiH1 (a • H1 + b • H1') S s i).PosSemidef
  rw [hAff]; exact (h1.smul ha).add (h2.smul hb)
/-- Squared Frobenius norm $\|M\|_F^2 = \mathrm{tr}(M^T M)$. -/
def frobeniusNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) : ℝ :=
  (Mᵀ * M).trace
theorem frobeniusNormSq_def {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    frobeniusNormSq M = (Mᵀ * M).trace := by rfl
/-- Entrywise sum-of-squares expansion $\|M\|_F^2 = \sum_{i, j} M_{ij}^2$. -/
theorem frobeniusNormSq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    frobeniusNormSq M = ∑ i : ι, ∑ j : κ, (M i j) ^ 2 := by
  rw [frobeniusNormSq_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm
/-- Nonnegativity of the squared Frobenius norm. -/
theorem frobeniusNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    0 ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp, grind =] theorem frobeniusNormSq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    frobeniusNormSq (0 : Matrix ι κ ℝ) = 0 := by simp [frobeniusNormSq_eq_sum_sq]
/-- Zero-iff characterization $\|M\|_F^2 = 0 \iff M = 0$. -/
@[simp, grind =] theorem frobeniusNormSq_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι κ ℝ} : frobeniusNormSq M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ frobeniusNormSq_zero⟩
  rw [frobeniusNormSq_eq_sum_sq] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))).mp h
  ext i j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (M i k)).mp
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))
/-- Augmented Lagrangian $\mathcal{L}_a(N, H, L, Y) = \eta_1 \mathcal{L}(N) - \eta_2 \log\det(H_1)
+ \mathrm{tr}(Y^T (\mathcal{F}(N) H - L)) + \frac{\rho}{2} \|\mathcal{F}(N) H - L\|_F^2$. -/
noncomputable def augmentedLagrangian {n₀ nᵤ nφ : ℕ}
    (lossVal η₁ η₂ ρ : ℝ) (FN Y : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ)
    (v : SynthesisCertVars n₀ nᵤ nφ) : ℝ :=
  η₁ * lossVal - η₂ * Real.log v.H1.det + (Yᵀ * (FN * v.certBlockH - v.certBlockL)).trace +
    (ρ / 2) * frobeniusNormSq (FN * v.certBlockH - v.certBlockL)
theorem augmentedLagrangian_def {n₀ nᵤ nφ : ℕ}
    (lossVal η₁ η₂ ρ : ℝ) (FN Y : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ)
    (v : SynthesisCertVars n₀ nᵤ nφ) :
    augmentedLagrangian lossVal η₁ η₂ ρ FN Y v =
      η₁ * lossVal - η₂ * Real.log v.H1.det + (Yᵀ * (FN * v.certBlockH - v.certBlockL)).trace +
        (ρ / 2) * frobeniusNormSq (FN * v.certBlockH - v.certBlockL) := by rfl
/-- Under $\mathcal{F}(N) H = L$, `augmentedLagrangian` reduces to
$\eta_1 \mathcal{L}(N) - \eta_2 \log\det(H_1)$. -/
theorem augmentedLagrangian_of_coupling_eq {n₀ nᵤ nφ : ℕ}
    (lossVal η₁ η₂ ρ : ℝ) {FN : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ}
    (Y : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ)
    {v : SynthesisCertVars n₀ nᵤ nφ} (hCoupl : FN * v.certBlockH = v.certBlockL) :
    augmentedLagrangian lossVal η₁ η₂ ρ FN Y v = η₁ * lossVal - η₂ * Real.log v.H1.det := by
  rw [augmentedLagrangian_def, sub_eq_zero.mpr hCoupl, Matrix.mul_zero, Matrix.trace_zero,
    frobeniusNormSq_zero, mul_zero, add_zero, add_zero]
/-- Convexity of the ADMM stability-certificate objective `augmentedLagrangian` on the feasible
cone $\{v \mid H_1 \succ 0 \land h_2 > 0 \land \mathrm{LMI}(\bar{H}, \bar{L}) \succ 0\}$ for any
fixed $\mathcal{F}(N)$, $Y$, $\eta_2 \ge 0$, and $\rho \ge 0$. -/
theorem convexOn_augmentedLagrangian_cert {n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ)
    (lossVal η₁ : ℝ) {η₂ ρ : ℝ} (hη₂ : 0 ≤ η₂) (hρ : 0 ≤ ρ)
    (FN Y : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ) :
    ConvexOn ℝ {v : SynthesisCertVars n₀ nᵤ nφ |
      v.H1.PosDef ∧ (∀ i, 0 < v.h2 i) ∧ (synthesisLMI A B δ τ v).PosDef}
      (augmentedLagrangian lossVal η₁ η₂ ρ FN Y) := by
  refine ⟨convex_synthesisFeasibleSet A B δ τ, fun u hu w hw a b ha hb hab ↦ ?_⟩
  let R : SynthesisCertVars n₀ nᵤ nφ → Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ :=
    fun v ↦ FN * v.certBlockH - v.certBlockL
  have hR_comb : R (a • u + b • w) = a • R u + b • R w := by
    simp only [R, isLinearMap_certBlockH.map_add, isLinearMap_certBlockH.map_smul,
      isLinearMap_certBlockL.map_add, isLinearMap_certBlockL.map_smul,
      Matrix.mul_add, Matrix.mul_smul]
    ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hLog : -η₂ * Real.log (a • u + b • w).H1.det ≤
      a * (-η₂ * Real.log u.H1.det) + b * (-η₂ * Real.log w.H1.det) := by
    have h0 := mul_le_mul_of_nonneg_left
      (Matrix.neg_log_det_convex_combination_le hu.1 hw.1 ha hb hab) hη₂
    simp only [SynthesisCertVars.add_H1, SynthesisCertVars.smul_H1]; linarith
  have hTr : (Yᵀ * R (a • u + b • w)).trace =
      a * (Yᵀ * R u).trace + b * (Yᵀ * R w).trace := by
    rw [hR_comb, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hFrob : frobeniusNormSq (R (a • u + b • w)) ≤
      a * frobeniusNormSq (R u) + b * frobeniusNormSq (R w) := by
    rw [hR_comb, frobeniusNormSq_eq_sum_sq, frobeniusNormSq_eq_sum_sq, frobeniusNormSq_eq_sum_sq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hdiff : a * (R u r c) ^ 2 + b * (R w r c) ^ 2 - (a * R u r c + b * R w r c) ^ 2 =
        a * b * (R u r c - R w r c) ^ 2 := by
      linear_combination (a * (R u r c) ^ 2 + b * (R w r c) ^ 2) * hab.symm
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (R u r c - R w r c))]
  have hPen : (ρ / 2) * frobeniusNormSq (R (a • u + b • w)) ≤
      a * ((ρ / 2) * frobeniusNormSq (R u)) + b * ((ρ / 2) * frobeniusNormSq (R w)) := by
    linarith [mul_le_mul_of_nonneg_left hFrob (div_nonneg hρ zero_le_two)]
  have hConst : η₁ * lossVal = a * (η₁ * lossVal) + b * (η₁ * lossVal) := by
    linear_combination (η₁ * lossVal) * hab.symm
  simp only [augmentedLagrangian_def, smul_eq_mul]
  change η₁ * lossVal - η₂ * Real.log (a • u + b • w).H1.det +
      (Yᵀ * R (a • u + b • w)).trace + (ρ / 2) * frobeniusNormSq (R (a • u + b • w)) ≤
    a * (η₁ * lossVal - η₂ * Real.log u.H1.det +
      (Yᵀ * R u).trace + (ρ / 2) * frobeniusNormSq (R u)) +
    b * (η₁ * lossVal - η₂ * Real.log w.H1.det +
      (Yᵀ * R w).trace + (ρ / 2) * frobeniusNormSq (R w))
  linarith
/-- ADMM dual Lagrange multiplier update
$Y^{k+1} = Y^k + \rho (\mathcal{F}(N^{k+1}) H^{k+1} - L^{k+1})$. -/
def admmDualUpdate {n₀ nᵤ nφ : ℕ} (ρ : ℝ)
    (FN : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ) (v : SynthesisCertVars n₀ nᵤ nφ)
    (Y : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ) :
    Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ :=
  Y + ρ • (FN * v.certBlockH - v.certBlockL)
theorem admmDualUpdate_def {n₀ nᵤ nφ : ℕ} (ρ : ℝ)
    (FN : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ) (v : SynthesisCertVars n₀ nᵤ nφ)
    (Y : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ) :
    admmDualUpdate ρ FN v Y = Y + ρ • (FN * v.certBlockH - v.certBlockL) := by rfl
/-- For $\rho \ne 0$, $Y$ is a fixed point of `admmDualUpdate` iff $\mathcal{F}(N) H = L$. -/
theorem admmDualUpdate_fixedPoint_iff {n₀ nᵤ nφ : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (FN : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ) (v : SynthesisCertVars n₀ nᵤ nφ)
    (Y : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ) :
    admmDualUpdate ρ FN v Y = Y ↔ FN * v.certBlockH = v.certBlockL := by
  rw [admmDualUpdate_def ρ FN v Y, add_eq_left, smul_eq_zero, or_iff_right hρ, sub_eq_zero]
/-- Post-training scalar $\alpha$-verification feasible set for fixed $\gamma, R_\beta^2$, and
converged $(P, \lambda, \tilde{N})$. -/
def residualAlphaFeasibleSet {n₀ nᵤ nφ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (lam : Fin nφ → ℝ) (τ γ RβSq lamNext qc δ : ℝ)
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) : Set ℝ :=
  {α : ℝ | 0 < α ∧
    (lyapunovQ3 P lam τ - (α * γ * RβSq) • ((tildeRu tildeN)ᵀ * tildeRu tildeN)).PosSemidef ∧
    (-gammaStarMatrix γ lamNext qc δ α).PosSemidef}
theorem residualAlphaFeasibleSet_def {n₀ nᵤ nφ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (lam : Fin nφ → ℝ) (τ γ RβSq lamNext qc δ : ℝ)
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    residualAlphaFeasibleSet P lam τ γ RβSq lamNext qc δ tildeN =
      {α : ℝ | 0 < α ∧
        (lyapunovQ3 P lam τ - (α * γ * RβSq) • ((tildeRu tildeN)ᵀ * tildeRu tildeN)).PosSemidef ∧
        (-gammaStarMatrix γ lamNext qc δ α).PosSemidef} := by rfl
/-- Convexity of the post-training scalar $\alpha$-verification feasible set. -/
theorem convex_residualAlphaFeasibleSet {n₀ nᵤ nφ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (lam : Fin nφ → ℝ) (τ γ RβSq lamNext qc δ : ℝ)
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    Convex ℝ (residualAlphaFeasibleSet P lam τ γ RβSq lamNext qc δ tildeN) := by
  intro α₁ ⟨hα₁, hQ₁, hG₁⟩ α₂ ⟨hα₂, hQ₂, hG₂⟩ a b ha hb hab
  have hα : 0 < a * α₁ + b * α₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hα₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hα₁) (mul_nonneg hb hα₂.le)
  refine ⟨by simpa [smul_eq_mul] using hα, ?_, ?_⟩
  · have hAffQ : lyapunovQ3 P lam τ -
        ((a * α₁ + b * α₂) * γ * RβSq) • ((tildeRu tildeN)ᵀ * tildeRu tildeN) =
      a • (lyapunovQ3 P lam τ - (α₁ * γ * RβSq) • ((tildeRu tildeN)ᵀ * tildeRu tildeN)) +
      b • (lyapunovQ3 P lam τ - (α₂ * γ * RβSq) • ((tildeRu tildeN)ᵀ * tildeRu tildeN)) := by
      ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (lyapunovQ3 P lam τ r c) * hab.symm
    simp only [smul_eq_mul]; rw [hAffQ]; exact (hQ₁.smul ha).add (hQ₂.smul hb)
  · have hAffG : - gammaStarMatrix γ lamNext qc δ (a * α₁ + b * α₂) =
        a • (-gammaStarMatrix γ lamNext qc δ α₁) +
        b • (-gammaStarMatrix γ lamNext qc δ α₂) := by
      ext r c; rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp only [gammaStarMatrix_def, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, smul_eq_mul]
      · linear_combination (-(2 * γ * (-lamNext + qc + δ))) * hab.symm
      · linear_combination (-1 : ℝ) * hab.symm
      · linear_combination (-1 : ℝ) * hab.symm
      · ring
    simp only [smul_eq_mul]; rw [hAffG]; exact (hG₁.smul ha).add (hG₂.smul hb)

/-- Since $\tilde{R}_\nu \begin{bmatrix} Z \\ x \end{bmatrix} = \begin{bmatrix} Z \\ u_\phi
\end{bmatrix}$ and $\tilde{R}_u \begin{bmatrix} Z \\ x \end{bmatrix} = u_\phi$, the difference
$\tilde{R}_\nu^T \tilde{R}_\nu - \tilde{R}_u^T \tilde{R}_u$ has quadratic form $\|Z\|_2^2$ and is
positive semidefinite. -/
theorem tildeRnu_gram_sub_tildeRu_gram_posSemidef {n₀ nᵤ nφ : ℕ}
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    ((tildeRnu tildeN)ᵀ * tildeRnu tildeN - (tildeRu tildeN)ᵀ * tildeRu tildeN).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext r c
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, ← Sum.elim_comp_inl_inr v,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      tildeRnu_mulVec_sumElim tildeN, sumElim_dotProduct_sumElim,
      tildeRu_gram_quadForm_eq tildeN]
    simp only [add_sub_cancel_right]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Any $\alpha > 0$ satisfying the more conservative $\tilde{R}_\nu^T \tilde{R}_\nu$ bound from
the residual LMI (`main.tex` line 1184) together with $-\Gamma_{n_0+1}^* \succeq 0$ belongs to
`residualAlphaFeasibleSet`. -/
theorem residualAlpha_of_tildeRnu_bound {n₀ nᵤ nφ : ℕ} {P : Matrix (Fin n₀) (Fin n₀) ℝ}
    {lam : Fin nφ → ℝ} {τ γ RβSq lamNext qc δ α : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) (hR : 0 ≤ RβSq)
    {tildeN : NormalizedControllerBlock n₀ nᵤ nφ}
    (hnu : (lyapunovQ3 P lam τ -
      (α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN)).PosSemidef)
    (hgam : (-gammaStarMatrix γ lamNext qc δ α).PosSemidef) :
    α ∈ residualAlphaFeasibleSet P lam τ γ RβSq lamNext qc δ tildeN := by
  refine ⟨hα, ?_, hgam⟩
  have heq : lyapunovQ3 P lam τ - (α * γ * RβSq) • ((tildeRu tildeN)ᵀ * tildeRu tildeN) =
      (lyapunovQ3 P lam τ - (α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN)) +
        (α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN -
          (tildeRu tildeN)ᵀ * tildeRu tildeN) := by
    rw [smul_sub]; ext r c; simp [sub_eq_add_neg]
  rw [heq]
  exact hnu.add ((tildeRnu_gram_sub_tildeRu_gram_posSemidef tildeN).smul
    (mul_nonneg (mul_nonneg hα.le hγ) hR))

/-- Soundness of any converged ADMM certificate $(v, Y)$: dual stationarity with $\rho \ne 0$ and
feasibility of `synthesisLMI` yield $P = H_1^{-1} \succ 0$, $\lambda = h_2^{-1} > 0$,
$\tilde{N} = \mathrm{recoveredBlock}(v)$, negative definiteness of `coreLyapunovMatrix`,
$\log\det(H_1^{-1}) = -\log\det(H_1)$, and exact polyhedral LMI equivalence. -/
theorem admm_converged_certificate_soundness {n_z n₀ nᵤ nφ : ℕ}
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (δ τ : ℝ)
    (lossVal η₁ η₂ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ)
    (Y : Matrix (Fin nᵤ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ) {v : SynthesisCertVars n₀ nᵤ nφ}
    (hH1 : v.H1.PosDef) (hh2 : ∀ i, 0 < v.h2 i) (hlmi : (synthesisLMI A B δ τ v).PosDef)
    (hfixed : admmDualUpdate ρ tildeN.tildeN v Y = Y)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) :
    let P := v.H1⁻¹
    let lam := fun i ↦ (v.h2 i)⁻¹
    P.PosDef ∧ (∀ i, 0 < lam i) ∧ tildeN = v.recoveredBlock ∧
      (- coreLyapunovMatrix A B P lam δ τ tildeN).PosDef ∧
      augmentedLagrangian lossVal η₁ η₂ ρ tildeN.tildeN Y v =
        η₁ * lossVal + η₂ * Real.log P.det ∧
      ((∀ i : Fin n_z, (stateConstraintLmiH1 v.H1 S s i).PosSemidef) ↔
        (∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef)) := by
  dsimp only
  have hCoupl := (admmDualUpdate_fixedPoint_iff hρ tildeN.tildeN v Y).mp hfixed
  have hRec : tildeN = v.recoveredBlock := (coupling_eq_iff tildeN hH1 hh2).mp hCoupl
  have hCore : (- coreLyapunovMatrix A B v.H1⁻¹ (fun i ↦ (v.h2 i)⁻¹) δ τ tildeN).PosDef := by
    rw [hRec]; exact (synthesisLMI_posDef_iff A B δ τ hH1 hh2).mp hlmi
  have hDetMul : (v.H1⁻¹).det * v.H1.det = 1 := by
    rw [← Matrix.det_mul, (posDef_mul_inv hH1).2, Matrix.det_one]
  refine ⟨hH1.inv, fun i ↦ inv_pos.mpr (hh2 i), hRec, hCore, ?_,
    forall_congr' fun i ↦ stateConstraintLmiH1_posSemidef_iff hH1 S s i⟩
  rw [augmentedLagrangian_of_coupling_eq lossVal η₁ η₂ ρ Y hCoupl,
    eq_inv_of_mul_eq_one_left hDetMul, Real.log_inv]; ring

/-- When $0 < \gamma \le 1$, $\alpha > 0$, and $(\lambda_n)_{n \in \mathbb{N}}$ is monotone,
$-\Gamma_{n_0+1}^* \succeq 0$ implies the uniform tail dissipation bound
$2(-\lambda_{k+n_0} + q_c + \delta) + 1/\alpha \le 0$ for every $k \in \mathbb{N}$. -/
theorem hlmi2_of_neg_gammaStarMatrix_posSemidef {n₀ : ℕ} {lamSys : ℕ → ℝ}
    (hmono : Monotone lamSys) {γ qc δ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hα : 0 < α)
    (hgam : (-gammaStarMatrix γ (lamSys n₀) qc δ α).PosSemidef) (k : ℕ) :
    2 * (-lamSys (k + n₀) + qc + δ) + 1 / α ≤ 0 := by
  have h0 : 2 * γ * (-lamSys n₀ + qc + δ) + 1 / α ≤ 0 :=
    (neg_gammaStarMatrix_posSemidef_iff γ (lamSys n₀) qc δ hα).mp hgam
  have hα_inv : 0 < 1 / α := one_div_pos.mpr hα
  have h2γ : 0 < 2 * γ := by positivity
  have hneg : -lamSys n₀ + qc + δ ≤ 0 := by nlinarith
  have hγ_le : 2 * (-lamSys n₀ + qc + δ) ≤ 2 * γ * (-lamSys n₀ + qc + δ) := by nlinarith
  have hlam : lamSys n₀ ≤ lamSys (k + n₀) := hmono (Nat.le_add_left n₀ k)
  linarith

/-- End-to-end stability and ROA soundness of a converged ADMM certificate $(v, Y)$ for arbitrary
equilibrium-preserving biases (`nn.eval 0 = 0`, `0 ∈ hypercubeSet zMin zMax`): if $\rho \ne 0$,
$H_1 \succ 0$, $h_2 > 0$, $\mathrm{LMI}(\bar{H}, \bar{L}) \succ 0$, `admmDualUpdate` fixes $Y$
for `nn.toIsolated.shiftedTanhNormalizedBlock`, and `stateConstraintLmiH1` holds on all rows of
$-s \le S Z \le s$, then $\mathcal{E}(H_1^{-1}) \subseteq \mathcal{R}$ and every
infinite-dimensional closed-loop modal trajectory starting in $\mathcal{E}(H_1^{-1}) \cap \ell^2$
decays exponentially in $\ell^2$ at rate $2\delta$. -/
theorem admm_converged_roa_and_stability {n_z n₀ ℓ : ℕ}
    (nn : FeedforwardController n₀ 1 ℓ) (hφ : nn.φ = Real.tanh)
    (lamSys β : ℕ → ℝ) (qc : ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    (h0 : (0 : Fin n₀ → ℝ) ∈ hypercubeSet zMin zMax) (heq0 : nn.eval 0 = 0)
    {δ τ ρ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hρ : ρ ≠ 0)
    (Y : Matrix (Fin 1 ⊕ Fin nn.totalNeurons) (Fin n₀ ⊕ Fin nn.totalNeurons) ℝ)
    {v : SynthesisCertVars n₀ 1 nn.totalNeurons}
    (hH1 : v.H1.PosDef) (hh2 : ∀ i, 0 < v.h2 i)
    (hlmi : (synthesisLMI (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β) δ τ v).PosDef)
    (hfixed : admmDualUpdate ρ
      (nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated
        zMin zMax).tildeN
      v Y = Y)
    (hstate : ∀ i : Fin n_z, (stateConstraintLmiH1 v.H1 S s i).PosSemidef)
    (hstab : ∀ k ≥ n₀, -lamSys k + qc < -δ)
    (hres_sum : Summable (fun k : ℕ ↦ (β (k + n₀) / (lamSys (k + n₀) - qc - δ)) ^ 2)) :
    let P := v.H1⁻¹
    let A := truncStateMatrix n₀ lamSys qc
    let B := truncInputMatrix n₀ β
    ellipsoidSet P ⊆ symmetricPolytope S s ∧
      ellipsoidSet P ⊆ roaSet A B nn.toIsolated nn.isStrictLowerTriangular_toIsolated S s ∧
      ∀ z : ℕ → ℝ → ℝ,
        IsModalClosedLoopSol n₀ lamSys β qc nn.toIsolated nn.isStrictLowerTriangular_toIsolated z →
        (fun i : Fin n₀ ↦ z i.val 0) ∈ ellipsoidSet P →
        Summable (fun n : ℕ ↦ (z n 0) ^ 2) →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, (∑' n : ℕ, (z n t) ^ 2) ≤ C * Real.exp (-2 * δ * t)) ∧
        Filter.Tendsto (fun t ↦ ∑' n : ℕ, (z n t) ^ 2) Filter.atTop (nhds 0) := by
  dsimp only
  set P := v.H1⁻¹
  set lam := fun i ↦ (v.h2 i)⁻¹
  set A := truncStateMatrix n₀ lamSys qc
  set B := truncInputMatrix n₀ β
  let tildeN :=
    nn.toIsolated.shiftedTanhNormalizedBlock nn.isStrictLowerTriangular_toIsolated zMin zMax
  obtain ⟨hP, hlam_pos, -, hCore, -, hstate_iff⟩ :=
    admm_converged_certificate_soundness A B δ τ 0 0 0 hρ tildeN Y hH1 hh2 hlmi hfixed S s
  have hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef := hstate_iff.mp hstate
  have hpoly : ellipsoidSet P ⊆ symmetricPolytope S s :=
    (ellipsoidSet_subset_symmetricPolytope_iff hP S hs).mpr hlmi4
  have hdir := nn.theorem_lyapunov_stability_dirichlet_resolvent hφ lamSys β qc S hs
    zMin zMax hBox h0 heq0 hP (fun i ↦ (hlam_pos i).le) hδ hτ hCore hlmi4 hstab hres_sum
  exact ⟨hpoly, hdir.1, fun z hz hz0 hsum ↦
    ⟨(hdir.2 z hz hz0 hsum).2.2.1, (hdir.2 z hz hz0 hsum).2.2.2⟩⟩

/-- Joint non-vacuity certificate on a strictly unstable plant ($A = [2] > 0$) with nonzero
control and pre-activation gains, verifying simultaneous satisfiability of `synthesisLMI`,
`stateConstraintLmiH1`, `gammaStarMatrix`, `augmentedLagrangian`, and ADMM recovery. -/
theorem nonvacuous_convex_synthesis_and_admm :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let v : SynthesisCertVars 1 1 1 :=
      ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1, Matrix.of fun _ _ ↦ -5, 0,
        Matrix.of fun _ _ ↦ (1 / 2 : ℝ), 0⟩
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let s : Fin 1 → ℝ := fun _ ↦ 2
    0 < A 0 0 ∧ v.L1 ≠ 0 ∧ v.L3 ≠ 0 ∧ v.H1.PosDef ∧ (∀ i, 0 < v.h2 i) ∧
      (synthesisLMI A B 1 (1 / 2) v).PosDef ∧
      (- coreLyapunovMatrix A B v.H1⁻¹ (fun i ↦ (v.h2 i)⁻¹) 1 (1 / 2) v.recoveredBlock).PosDef ∧
      (stateConstraintLmiH1 v.H1 S s 0).PosSemidef ∧
      (stateConstraintLMI v.H1⁻¹ S s 0).PosSemidef ∧
      (-gammaStarMatrix 1 5 2 1 1).PosSemidef ∧
      1 ∈ residualAlphaFeasibleSet v.H1⁻¹ (fun i ↦ (v.h2 i)⁻¹) (1 / 2) 1 (1 / 100) 5 2 1
        v.recoveredBlock := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let v : SynthesisCertVars 1 1 1 :=
    ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1, Matrix.of fun _ _ ↦ -5, 0,
      Matrix.of fun _ _ ↦ (1 / 2 : ℝ), 0⟩
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let s : Fin 1 → ℝ := fun _ ↦ 2
  have hH1eq : v.H1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by ext i j; fin_cases i; fin_cases j; rfl
  have hH1 : v.H1.PosDef := hH1eq ▸ Matrix.PosDef.one
  have hH1inv : v.H1⁻¹ = 1 := Matrix.inv_eq_right_inv (by rw [hH1eq, mul_one])
  have hh2 : ∀ i : Fin 1, 0 < v.h2 i := fun _ ↦ one_pos
  have hL1 : v.L1 ≠ 0 := fun h ↦ by have := congrFun (congrFun h 0) 0; norm_num [v] at this
  have hL3 : v.L3 ≠ 0 := fun h ↦ by have := congrFun (congrFun h 0) 0; norm_num [v] at this
  have hSynth : (synthesisLMI A B 1 (1 / 2) v).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext r c; rcases r with (i | i) | i <;> rcases c with (j | j) | j <;>
        fin_cases i <;> fin_cases j <;>
        simp [synthesisLMI_def, thetaH_def, SynthesisCertVars.H2_def, A, B, v, Matrix.mul_apply]
    · have hquad : star x ⬝ᵥ synthesisLMI A B 1 (1 / 2) v *ᵥ x =
          (13 / 4 : ℝ) * (x (Sum.inl (Sum.inl 0))) ^ 2 +
            (1 / 2 : ℝ) * (x (Sum.inl (Sum.inr 0))) ^ 2 +
            (x (Sum.inr 0) + x (Sum.inl (Sum.inl 0)) / 2) ^ 2 := by
        simp [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.mul_apply, synthesisLMI_def,
          thetaH_def, SynthesisCertVars.H2_def, A, B, v]; ring
      rw [hquad]; by_contra! hle
      have hx1 : x (Sum.inl (Sum.inl 0)) = 0 := by
        nlinarith [sq_nonneg (x (Sum.inl (Sum.inl 0))), sq_nonneg (x (Sum.inl (Sum.inr 0))),
          sq_nonneg (x (Sum.inr 0) + x (Sum.inl (Sum.inl 0)) / 2)]
      have hx2 : x (Sum.inl (Sum.inr 0)) = 0 := by
        nlinarith [sq_nonneg (x (Sum.inl (Sum.inr 0))),
          sq_nonneg (x (Sum.inr 0) + x (Sum.inl (Sum.inl 0)) / 2)]
      have hx3 : x (Sum.inr 0) = 0 := by
        have h3 : (x (Sum.inr 0) + x (Sum.inl (Sum.inl 0)) / 2) ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg (x (Sum.inl (Sum.inl 0))), sq_nonneg (x (Sum.inl (Sum.inr 0)))]
        linarith [sq_eq_zero_iff.mp (le_antisymm h3 (sq_nonneg _))]
      refine hx ?_; ext r; rcases r with (i | i) | i <;> fin_cases i <;> assumption
  have hCore := (synthesisLMI_posDef_iff A B 1 (1 / 2) hH1 hh2).mp hSynth
  have hStateH1 : (stateConstraintLmiH1 v.H1 S s 0).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext r c; rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [stateConstraintLmiH1_def, v, S, s, Matrix.mulVec, dotProduct]
    · have hq : star x ⬝ᵥ stateConstraintLmiH1 v.H1 S s 0 *ᵥ x =
          3 * (x (Sum.inl 0)) ^ 2 + (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 := by
        simp [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, stateConstraintLmiH1_def, v, S, s]
        ring
      rw [hq]; nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0))]
  have hStateP := (stateConstraintLmiH1_posSemidef_iff hH1 S s 0).mp hStateH1
  have hGamma : (-gammaStarMatrix 1 5 2 1 1).PosSemidef := by
    rw [neg_gammaStarMatrix_posSemidef_iff 1 5 2 1 one_pos]; norm_num
  have hRes : 1 ∈ residualAlphaFeasibleSet v.H1⁻¹ (fun i ↦ (v.h2 i)⁻¹) (1 / 2) 1 (1 / 100) 5 2 1
      v.recoveredBlock := by
    rw [residualAlphaFeasibleSet_def]; refine ⟨one_pos, ?_, hGamma⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext r c; rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [lyapunovQ3_def, tildeRu_def, hH1inv, v, Matrix.mul_apply]
    · have hquad : star x ⬝ᵥ (lyapunovQ3 v.H1⁻¹ (fun i ↦ (v.h2 i)⁻¹) (1 / 2) -
          ((1 : ℝ) * 1 * (1 / 100)) •
            ((tildeRu v.recoveredBlock)ᵀ * tildeRu v.recoveredBlock)) *ᵥ x =
          (1 / 4 : ℝ) * (x (Sum.inl 0)) ^ 2 + (1 / 2 : ℝ) * (x (Sum.inr 0)) ^ 2 := by
        simp [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.mul_apply, lyapunovQ3_def,
          tildeRu_def, hH1inv, v]
        ring
      rw [hquad]; nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 0))]
  exact ⟨by norm_num [A], hL1, hL3, hH1, hh2, hSynth, hCore, hStateH1, hStateP, hGamma, hRes⟩

/-- Genuine-carrier dynamical counterexample ($n_0 = n_u = n_\phi = 1$, $A = [-3/4]$, $B = [1]$,
$P = [1]$, $\delta = 1$, $\tau = 1/2$, $\lambda = [1]$, $\alpha = 1/4$, $\gamma = 1$,
$R_\beta^2 = 1$, zero controller) refuting the literal $-\delta V_1$ decay inequality in
the residual operator inequality (`main.tex` line 1184): $Z(t) = e^{-3t/4} Z_0$ satisfies the
scalarized residual inequality with $-\delta V_1$ everywhere, yet violates
`V₁(t) ≤ Real.exp (-2 * δ * t) * V₁(0)` and `‖Z t‖ ≤ Real.exp (-δ * t) * ‖Z 0‖` for all $t > 0$,
as well as `(-coreLyapunovMatrix ...).PosDef`. -/
theorem counterexample_residual_op2_decay_rate :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (-3 / 4 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let δ : ℝ := 1
    let τ : ℝ := 1 / 2
    let α : ℝ := 1 / 4
    let γ : ℝ := 1
    let RβSq : ℝ := 1
    let tildeN : NormalizedControllerBlock 1 1 1 := ⟨0, 0, 0, 0⟩
    let Z : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-(3 / 4 : ℝ) * t)
    let V₁ : ℝ → ℝ := fun t ↦ dotProduct (Z t) (P *ᵥ Z t)
    let V₁' : ℝ → ℝ := fun t ↦
      dotProduct (A *ᵥ Z t + B *ᵥ (0 : Fin 1 → ℝ)) (P *ᵥ Z t) +
        dotProduct (Z t) (P *ᵥ (A *ᵥ Z t + B *ᵥ (0 : Fin 1 → ℝ)))
    P.PosDef ∧ 0 < δ ∧ 0 < α ∧ 0 < γ ∧ 0 < RβSq ∧
      (∀ t : ℝ, HasDerivAt Z (A *ᵥ Z t) t ∧ HasDerivAt V₁ (V₁' t) t) ∧
      (∀ t : ℝ,
        V₁' t +
          dotProduct (Sum.elim (Z t) (0 : Fin 1 → ℝ))
            (((tildeRphi tildeN)ᵀ * normalizedSectorMatrix lam * tildeRphi tildeN) *ᵥ
              Sum.elim (Z t) 0) +
          (α * γ * RβSq) *
            dotProduct (Sum.elim (Z t) 0)
              (((tildeRnu tildeN)ᵀ * tildeRnu tildeN) *ᵥ Sum.elim (Z t) 0) ≤
          -δ * V₁ t) ∧
      (∀ t > 0, Real.exp (-2 * δ * t) * V₁ 0 < V₁ t ∧
        Real.exp (-δ * t) * ‖Z 0‖ < ‖Z t‖) ∧
      ¬ (-coreLyapunovMatrix A B P lam δ τ tildeN).PosDef := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := (-3 / 4 : ℝ) • 1
  set B : Matrix (Fin 1) (Fin 1) ℝ := 1
  set P : Matrix (Fin 1) (Fin 1) ℝ := 1
  set lam : Fin 1 → ℝ := fun _ ↦ 1
  set tildeN : NormalizedControllerBlock 1 1 1 := ⟨0, 0, 0, 0⟩
  let Z : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-(3 / 4 : ℝ) * t)
  let V₁ : ℝ → ℝ := fun t ↦ dotProduct (Z t) (P *ᵥ Z t)
  let V₁' : ℝ → ℝ := fun t ↦
    dotProduct (A *ᵥ Z t + B *ᵥ (0 : Fin 1 → ℝ)) (P *ᵥ Z t) +
      dotProduct (Z t) (P *ᵥ (A *ᵥ Z t + B *ᵥ (0 : Fin 1 → ℝ)))
  have hV1_eq : ∀ t : ℝ, V₁ t = (Real.exp (-(3 / 4 : ℝ) * t)) ^ 2 := fun t ↦ by
    simp [V₁, Z, P, dotProduct, Matrix.mulVec, sq]
  have hV1'_eq : ∀ t : ℝ, V₁' t = -(3 / 2 : ℝ) * (Real.exp (-(3 / 4 : ℝ) * t)) ^ 2 := fun t ↦ by
    simp [V₁', Z, A, B, P, dotProduct, Matrix.mulVec]; ring
  have hderiv : ∀ t : ℝ, HasDerivAt Z (A *ᵥ Z t) t ∧ HasDerivAt V₁ (V₁' t) t := fun t ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-(3 / 4 : ℝ) * r))
        (Real.exp (-(3 / 4 : ℝ) * t) * (-(3 / 4 : ℝ))) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-(3 / 4 : ℝ))).exp
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i
      refine hexp.congr_deriv ?_
      simp [A, Z, Matrix.mulVec, dotProduct]; ring
    · have hsq : HasDerivAt V₁
          (2 * Real.exp (-(3 / 4 : ℝ) * t) *
            (Real.exp (-(3 / 4 : ℝ) * t) * (-(3 / 4 : ℝ)))) t := by
        have hfun : V₁ = fun r ↦ Real.exp (-(3 / 4 : ℝ) * r) * Real.exp (-(3 / 4 : ℝ) * r) :=
          funext fun r ↦ by rw [hV1_eq r, sq]
        rw [hfun]; exact (hexp.mul hexp).congr_deriv (by ring)
      refine hsq.congr_deriv ?_
      rw [hV1'_eq]; ring
  refine ⟨Matrix.PosDef.one, one_pos, by norm_num, one_pos, one_pos, hderiv, fun t ↦ ?_,
      fun t ht ↦ ?_, ?_⟩
  · have hq2 : dotProduct (Sum.elim (Z t) (0 : Fin 1 → ℝ))
        (((tildeRphi tildeN)ᵀ * normalizedSectorMatrix lam * tildeRphi tildeN) *ᵥ
          Sum.elim (Z t) 0) = 0 := by
      have hrphi : tildeRphi tildeN *ᵥ Sum.elim (Z t) (0 : Fin 1 → ℝ) = 0 := by
        ext k; rcases k with i | i <;> fin_cases i <;>
          simp [tildeRphi_mulVec_sumElim, tildeN, Matrix.zero_mulVec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, hrphi, zero_dotProduct]
    have hrnu : dotProduct (Sum.elim (Z t) (0 : Fin 1 → ℝ))
        (((tildeRnu tildeN)ᵀ * tildeRnu tildeN) *ᵥ Sum.elim (Z t) 0) = V₁ t := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        tildeRnu_mulVec_sumElim, sumElim_dotProduct_sumElim]
      simp [tildeN, V₁, P, Matrix.zero_mulVec, Matrix.one_mulVec]
    change V₁' t + _ + _ ≤ -1 * V₁ t
    rw [hq2, hrnu, hV1'_eq, hV1_eq]
    have hsq_nn : 0 ≤ (Real.exp (-(3 / 4 : ℝ) * t)) ^ 2 := sq_nonneg _
    nlinarith
  · have hZ0_norm : ‖Z 0‖ = 1 := by
      rw [Pi.norm_def]
      simp [Z]
    have hZt_norm : ‖Z t‖ = Real.exp (-(3 / 4 : ℝ) * t) := by
      rw [Pi.norm_def]
      simp [Z, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hV1_exp : V₁ t = Real.exp (-(3 / 2 : ℝ) * t) := by
      rw [hV1_eq, sq, ← Real.exp_add]; congr 1; ring
    have hV0 : V₁ 0 = 1 := by simp [hV1_eq]
    refine ⟨?_, ?_⟩
    · change Real.exp (-2 * 1 * t) * V₁ 0 < V₁ t
      rw [hV0, mul_one, hV1_exp]; exact Real.exp_lt_exp.mpr (by linarith)
    · rw [hZ0_norm, mul_one, hZt_norm]; exact Real.exp_lt_exp.mpr (by linarith)
  · intro hpd
    let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) 0
    have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h (Sum.inl 0)
    have hpos := hpd.dotProduct_mulVec_pos hv
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hpos
    have hquad_eq : v ⬝ᵥ coreLyapunovMatrix A B P lam 1 (1 / 2) tildeN *ᵥ v = 1 := by
      have hq := coreLyapunovMatrix_quadForm_eq A B P lam 1 (1 / 2) tildeN (fun _ ↦ 1) 0
      dsimp only at hq
      rw [lyapunovQ1Star_quadForm_eq, lyapunovQ1_quadForm_eq,
        normalizedSectorMatrix_quadForm_eq] at hq
      dsimp only [v]
      rw [hq]
      simp only [tildeN, A, B, P, lam, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, sub_zero, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      have hdot1 : dotProduct (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
        simp [dotProduct]
      rw [hdot1]; ring
    change 0 < -(v ⬝ᵥ coreLyapunovMatrix A B P lam 1 (1 / 2) tildeN *ᵥ v) at hpos
    rw [hquad_eq] at hpos
    linarith

/-- Refutation of the universal large-$n_0$ feasibility claim (`main.tex` line 1189) for
LMIs (1)--(4) and the residual Schur operator bound: for every $n_0 > 0$: (1) literal LMI (3)
is infeasible for any $\alpha, \gamma > 0, R_\beta^2 \ge 0$ and any controller
$\tilde{N}$; (2) for canonical Dirichlet actuation ($p \equiv 1, b(x) = -x^2$),
$\sum_{k \ge 0} \beta_{k + n_0}^2$ diverges so $\|\mathcal{R}_\beta\|_{L^2(0,1)}^2$ is never
finite; and (3) for $\alpha = \gamma = R_\beta^2 = 1$, $P = I_{n_0}$, and $0 < \tau < 1$, the
matrix $Q_3 - \alpha\gamma R_\beta^2 \tilde{R}_\nu^T\tilde{R}_\nu$ is never positive semidefinite.
-/
theorem counterexample_line1189_always_feasible {n₀ nᵤ nφ : ℕ} (hn₀ : 0 < n₀)
    (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    (∀ {α γ RβSq : ℝ}, 0 < α → 0 < γ → 0 ≤ RβSq →
      ¬ (-((α * γ * RβSq) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN))).PosDef) ∧
    (¬ Summable (fun k : ℕ ↦ (canonicalBeta (k + n₀)) ^ 2)) ∧
    (∀ (lam : Fin nφ → ℝ) {τ : ℝ}, 0 < τ → τ < 1 →
      ¬ (lyapunovQ3 (1 : Matrix (Fin n₀) (Fin n₀) ℝ) lam τ -
        ((1 : ℝ) * 1 * 1) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN)).PosSemidef) := by
  refine ⟨fun hα hγ hR ↦ counterexample_literal_lmi3_infeasible hn₀ tildeN hα hγ hR,
    not_summable_canonicalBeta_sq n₀, fun lam τ hτ hτ1 hpsd ↦ ?_⟩
  let e₀ : Fin n₀ → ℝ := Pi.single ⟨0, hn₀⟩ (1 : ℝ)
  let v : Fin n₀ ⊕ Fin nφ → ℝ := Sum.elim e₀ 0
  have hnn := hpsd.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
  have hQ3 : dotProduct v (lyapunovQ3 (1 : Matrix (Fin n₀) (Fin n₀) ℝ) lam τ *ᵥ v) = τ := by
    dsimp only [v]
    rw [lyapunovQ3_quadForm_eq]
    have he₀_sq : dotProduct e₀ e₀ = 1 := by
      rw [dotProduct, Finset.sum_eq_single ⟨0, hn₀⟩
        (fun j _ hj ↦ by simp [e₀, hj]) (by simp)]
      simp [e₀]
    simp [he₀_sq]
  have hRnu : 1 ≤ dotProduct v
      ((((1 : ℝ) * 1 * 1) • ((tildeRnu tildeN)ᵀ * tildeRnu tildeN)) *ᵥ v) := by
    dsimp only [v]
    rw [one_mul, one_mul, one_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, tildeRnu_mulVec_sumElim, sumElim_dotProduct_sumElim]
    have he₀_sq : dotProduct e₀ e₀ = 1 := by
      rw [dotProduct, Finset.sum_eq_single ⟨0, hn₀⟩
        (fun j _ hj ↦ by simp [e₀, hj]) (by simp)]
      simp [e₀]
    have htail : 0 ≤ dotProduct (tildeN.tildeNuz *ᵥ e₀ + tildeN.tildeNux *ᵥ 0)
        (tildeN.tildeNuz *ᵥ e₀ + tildeN.tildeNux *ᵥ 0) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith [he₀_sq, htail]
  linarith [hnn, hQ3, hRnu]

end Papers.arxiv_2511_11997

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.01060v1, https://arxiv.org/abs/2503.01060v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01060.ComplexityAndBacktracking

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Source Discrepancy Counterexample: Geometric Backtracking (`arXiv:2503.01060v1`)

Compiling counterexample for Algorithm 2 (`backtracking_alg`) of `arXiv:2503.01060v1` when
`1 < ζ₁ < ζ₂`: even with Step 4 warm-starting (`IsBacktrackingSeq`), bounded iterates,
smooth convex-domain objectives, uniform transversality, `βMax t = 2 ρ_t = O(ρ_t)`
(satisfying Remark 2's `β ≤ 2 L_ψ(ρ_t)` bound), and nonnegative Lyapunov values (`PBar = 0`),
setting `ρ₀ = 2`, `ζ₁ = 2`, `ζ₂ = 4`, `K₀ = 1` fails to reach a `(1 / 2)`-KKT point at
every outer trial `t` and every inner iteration `k ∈ [1, K_t]`.

## Main declarations

- `ceBProblem`, `ceBInit`, `ceBX`, `ceBY`, `ceBLam`, `ceBBeta`, `ceBTheta`, `ceBBetaMax`
- `ceBProblem_isBacktrackingSeq`, `ceBProblem_satisfiesSmoothAssump`,
  `ceBProblem_hasLipschitzNormalCone`, `ceBProblem_hasUniformTransversality`,
  `ceB_mem_compact`, `ceB_lyapunov_nonneg`, `counterexample_alg2_zeta1_lt_zeta2`

## Source correspondence

Corresponds to Algorithm 2 (`backtracking_alg`, `revision1.tex:1258–1284`) of `arXiv:2503.01060v1`
(`revision1.tex`), complementing
`ConstrainedOptProblem.backtracking_terminates_of_zeta_ge` (`1 < ζ₂ ≤ ζ₁`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped RealInnerProductSpace

public section

/-! ### Private Linear-Algebra and Calculus Helpers -/

private lemma matrixCLM_one_one_smul_bt (c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    matrixCLM !![c] y = c • y := by
  ext i; fin_cases i
  simp [matrixCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]

private lemma minSingularValue_one_one_bt :
    (!![(1 : ℝ)]).transpose.minSingularValue = 1 := by
  have htr : (!![(1 : ℝ)]).transpose = !![1] := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [htr, Matrix.minSingularValue_def, Fintype.card_fin]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp [finrank_euclideanSpace]
  have hunit : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hsing := (!![(1 : ℝ)]).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfin hunit
  have h0 : (!![(1 : ℝ)]).toEuclideanLin.singularValues 0 =
      ‖(!![(1 : ℝ)]).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ := by
    rw [hsing, Finsupp.single_eq_same]
  have happ : (!![(1 : ℝ)]).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simpa [matrixCLM_apply] using
      matrixCLM_one_one_smul_bt 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [h0, happ, hunit]

private lemma gradient_const_zero_bt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : gradient (fun _ : E ↦ (0 : ℝ)) x = 0 :=
  ((hasGradientAt_iff_hasFDerivAt.2 (by simpa using hasFDerivAt_const (0 : ℝ) x)) :
    HasGradientAt (fun _ : E ↦ (0 : ℝ)) (0 : E) x).gradient

private lemma eucl1_norm_bt (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma eucl2_norm_sq_bt (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma eucl2_inner_bt (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma zero_mem_innerLimitingSubdiff_of_isLocalMin_bt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {x : H} (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (hmin : IsLocalMin φ x) :
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

/-! ### Erratum 6: Counterexample to Algorithm 2 when `1 < ζ₁ < ζ₂` -/

section CounterexampleBacktracking

/-- Two-dimensional primal-1 problem with `f(x) = 1/2 (x 0)²`, `g = 0`, `h = 0`,
`F(x) = [x 1]`, `G = [1]`, and `Y = ℝ`. -/
noncomputable def ceBProblem : ConstrainedOptProblem 2 1 1 where
  f := fun x ↦ 1 / 2 * (x 0) ^ 2
  g := fun _ ↦ (0 : EReal)
  h := fun _ ↦ 0
  F := fun x ↦ WithLp.toLp 2 ![x 1]
  G := !![(1 : ℝ)]
  Y := Set.univ

/-- Initial `x₀`-coordinate at the start of outer trial `t`, warm-started recursively from trial
`t - 1` after `K_{t-1} = 2^{t-1}` inner steps: `a₀ = 1` and
`a_{t+1} = a_t * (1 - 1 / 4^{t+1})^{2^t}`. -/
noncomputable def ceBInit : ℕ → ℝ
  | 0 => 1
  | t + 1 => ceBInit t * (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (2 ^ t)

/-- Inner trial primal `x`-sequence `x_{t,k} = (a_t (1 - 1 / 4^{t+1})^k, 0)`. -/
noncomputable def ceBX (t k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ceBInit t * (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ k, 0]

/-- Inner trial primal `y`-sequence `y_{t,k} = 0`. -/
def ceBY (_t _k : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

/-- Inner trial dual multiplier sequence `λ_{t,k} = 0`. -/
def ceBLam (_t _k : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

/-- Trial-dependent proximal weight `β_{t,k} = 4 * 4^t = 2 * ρ_t` (`≤ 2 L_ψ(ρ_t)`). -/
noncomputable def ceBBeta (t _k : ℕ) : ℝ := 4 * (4 : ℝ) ^ t

/-- Constant second-block proximal weight `θ_{t,k} = 2`. -/
def ceBTheta (_t _k : ℕ) : ℝ := 2

/-- Upper bound `βMax t = 4 * 4^t = 2 * ρ_t`. -/
noncomputable def ceBBetaMax (t : ℕ) : ℝ := 4 * (4 : ℝ) ^ t

private lemma ceB_trialRho (t : ℕ) : trialRho 2 4 t = 2 * (4 : ℝ) ^ t := by
  rw [trialRho_apply]; ring

private lemma ceB_trialIters (t : ℕ) : trialIters 1 2 t = 2 ^ t := by
  rw [trialIters_apply, Nat.cast_one, mul_one]
  have hceil : ⌈(2 : ℝ) ^ t⌉₊ = 2 ^ t := by exact_mod_cast Nat.ceil_natCast (2 ^ t)
  rw [hceil, max_eq_right (Nat.one_le_pow t 2 (by norm_num))]

private lemma ceBX_zero (t k : ℕ) :
    ceBX t k 0 = ceBInit t * (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ k := rfl

private lemma ceBX_one (t k : ℕ) : ceBX t k 1 = 0 := rfl

private lemma ceBX_succ_zero (t k : ℕ) :
    ceBX t (k + 1) 0 = (1 - 1 / (4 : ℝ) ^ (t + 1)) * ceBX t k 0 := by
  simp only [ceBX_zero, pow_succ]; ring

private lemma ceB_step_factor_pos (t : ℕ) : 0 < (1 - 1 / (4 : ℝ) ^ (t + 1)) := by
  have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ (t + 1) := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos t)
    simpa using this
  have hle : 1 / (4 : ℝ) ^ (t + 1) ≤ 1 / 4 := by
    exact one_div_le_one_div_of_le (by norm_num) hpow
  linarith

private lemma ceB_step_factor_le_one (t : ℕ) : 1 - 1 / (4 : ℝ) ^ (t + 1) ≤ 1 := by
  have : 0 ≤ 1 / (4 : ℝ) ^ (t + 1) := by positivity
  linarith

private lemma ceBProblem_hasGradientAt_f (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ceBProblem.f (WithLp.toLp 2 ![x 0, 0]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  dsimp only [ceBProblem]
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hfd := (hproj.pow 2).const_mul (1 / 2 : ℝ)
  convert hfd using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, eucl2_inner_bt, smul_apply, PiLp.proj_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma ceBProblem_grad_f (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ceBProblem.f x = WithLp.toLp 2 ![x 0, 0] :=
  (ceBProblem_hasGradientAt_f x).gradient

private lemma ceBProblem_hasFDerivAt_F (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ceBProblem.F
      (ContinuousLinearMap.smulRight (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hfun : ceBProblem.F = fun z : EuclideanSpace ℝ (Fin 2) ↦
      z 1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext z i; fin_cases i; simp [ceBProblem]
  rw [hfun]
  exact hproj.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma ceBProblem_fderiv_F (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ceBProblem.F x =
      (ContinuousLinearMap.smulRight (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :=
  (ceBProblem_hasFDerivAt_F x).fderiv

private lemma ceBProblem_fderiv_F_norm (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ ceBProblem.F x‖ ≤ 1 := by
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro v
  rw [ceBProblem_fderiv_F, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, one_mul,
    norm_smul, Real.norm_eq_abs, show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by
      simp [PiLp.norm_single], mul_one]
  have hsq : |v 1| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [eucl2_norm_sq_bt, sq_abs]; nlinarith [sq_nonneg (v 0)]
  nlinarith [abs_nonneg (v 1), norm_nonneg v]

private lemma ceBProblem_adjoint_F (x : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 1)) :
    (fderiv ℝ ceBProblem.F x).adjoint w = WithLp.toLp 2 ![0, w 0] := by
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, ceBProblem_fderiv_F,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, eucl2_inner_bt,
    PiLp.inner_apply]
  simp [mul_comm]

private lemma ceBProblem_linAugLag_at_zero (ρ : ℝ) (x xBar : EuclideanSpace ℝ (Fin 2)) :
    ceBProblem.linAugLag ρ x 0 0 xBar 0 =
      ((1 / 2 * (xBar 0) ^ 2 + xBar 0 * (x 0 - xBar 0) +
        ρ / 2 * (x 1) ^ 2 : ℝ) : EReal) := by
  rw [ConstrainedOptProblem.linAugLag_def]
  have hgf := ceBProblem_grad_f xBar
  have hgh : gradient ceBProblem.h (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    dsimp only [ceBProblem]; exact gradient_const_zero_bt 0
  have hlinf : linearizeScalar ceBProblem.f x xBar =
      1 / 2 * (xBar 0) ^ 2 + xBar 0 * (x 0 - xBar 0) := by
    rw [linearizeScalar_def, hgf, eucl2_inner_bt]
    change 1 / 2 * (xBar 0) ^ 2 + (xBar 0 * (x 0 - xBar 0) + 0 * (x 1 - xBar 1)) = _
    ring
  have hlinh : linearizeScalar ceBProblem.h 0 0 = 0 := by
    rw [linearizeScalar_def, hgh]; simp [ceBProblem]
  have hlinF : linearizeMap ceBProblem.F x xBar = WithLp.toLp 2 ![x 1] := by
    rw [linearizeMap_def, ceBProblem_fderiv_F]
    ext i; fin_cases i
    simp [ceBProblem]
  rw [hlinf, hlinh, hlinF]
  simp only [ceBProblem, map_zero, add_zero, inner_zero_left, zero_add]
  congr 1
  have hnorm : ‖WithLp.toLp 2 ![x 1]‖ ^ 2 = (x 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  rw [hnorm]

private lemma ceBProblem_inner_seq (t : ℕ) :
    ceBProblem.IsILADMMSeq (trialRho 2 4 t) 1 2 (ceBBetaMax t) 2 1
      (ceBX t) (ceBY t) (ceBLam t) (ceBBeta t) (ceBTheta t) where
  rho_pos := by rw [ceB_trialRho]; positivity
  beta0_pos := one_pos
  theta0_pos := by norm_num
  alpha_pos := one_pos
  mem_dom := fun _ ↦ by simp [Convex.mem_effectiveDomain_iff, ceBProblem]
  mem_Y := fun _ ↦ trivial
  beta_bounds := fun _ ↦ by
    dsimp only [ceBBeta, ceBBetaMax]
    exact ⟨by have : (1 : ℝ) ≤ (4 : ℝ) ^ t := one_le_pow₀ (by norm_num); linarith, le_rfl⟩
  theta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  step4_inexact := fun k ↦ by
    refine ⟨0, ?_, by simp⟩
    have hmin : ∀ x' : EuclideanSpace ℝ (Fin 2),
        ceBProblem.linAugLag (trialRho 2 4 t) (ceBX t (k + 1)) (ceBY t k) (ceBLam t k)
            (ceBX t k) (ceBY t k) +
          ((ceBBeta t (k + 1) / 2 * ‖ceBX t (k + 1) - ceBX t k‖ ^ 2 : ℝ) : EReal) ≤
        ceBProblem.linAugLag (trialRho 2 4 t) x' (ceBY t k) (ceBLam t k)
            (ceBX t k) (ceBY t k) +
          ((ceBBeta t (k + 1) / 2 * ‖x' - ceBX t k‖ ^ 2 : ℝ) : EReal) := by
      intro x'
      change ceBProblem.linAugLag (trialRho 2 4 t) (ceBX t (k + 1)) 0 0 (ceBX t k) 0 + _ ≤
        ceBProblem.linAugLag (trialRho 2 4 t) x' 0 0 (ceBX t k) 0 + _
      rw [ceBProblem_linAugLag_at_zero, ceBProblem_linAugLag_at_zero,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        eucl2_norm_sq_bt, eucl2_norm_sq_bt]
      simp only [PiLp.sub_apply, ceBX_one, sub_zero]
      have hβ : ceBBeta t (k + 1) = (4 : ℝ) ^ (t + 1) := by
        dsimp only [ceBBeta]; rw [pow_succ']
      have hρ := ceB_trialRho t
      rw [hβ, hρ, ceBX_succ_zero]
      set a : ℝ := ceBX t k 0
      set r : ℝ := 1 / (4 : ℝ) ^ (t + 1)
      have hr : r * (4 : ℝ) ^ (t + 1) = 1 := by
        dsimp only [r]; exact one_div_mul_cancel (by positivity)
      have hdiff :
          (1 / 2 * a ^ 2 + a * (x' 0 - a) + 2 * (4 : ℝ) ^ t / 2 * (x' 1) ^ 2 +
            (4 : ℝ) ^ (t + 1) / 2 * ((x' 0 - a) ^ 2 + (x' 1) ^ 2)) -
          (1 / 2 * a ^ 2 + a * ((1 - r) * a - a) + 2 * (4 : ℝ) ^ t / 2 * 0 ^ 2 +
            (4 : ℝ) ^ (t + 1) / 2 * (((1 - r) * a - a) ^ 2 + 0 ^ 2)) =
          (4 : ℝ) ^ (t + 1) / 2 * (x' 0 - (1 - r) * a) ^ 2 +
            (2 * (4 : ℝ) ^ t / 2 + (4 : ℝ) ^ (t + 1) / 2) * (x' 1) ^ 2 := by
        have hsq : a * (x' 0 - a) - a * ((1 - r) * a - a) +
            (4 : ℝ) ^ (t + 1) / 2 * ((x' 0 - a) ^ 2 - ((1 - r) * a - a) ^ 2) =
            (4 : ℝ) ^ (t + 1) / 2 * (x' 0 - (1 - r) * a) ^ 2 := by
          calc a * (x' 0 - a) - a * ((1 - r) * a - a) +
                (4 : ℝ) ^ (t + 1) / 2 * ((x' 0 - a) ^ 2 - ((1 - r) * a - a) ^ 2)
              = (x' 0 - (1 - r) * a) *
                  (a + (4 : ℝ) ^ (t + 1) / 2 * (x' 0 + (1 - r) * a - 2 * a)) := by ring
            _ = (x' 0 - (1 - r) * a) * ((1 - r * (4 : ℝ) ^ (t + 1)) * a +
                (4 : ℝ) ^ (t + 1) / 2 * (x' 0 - (1 - r) * a)) := by ring
            _ = (4 : ℝ) ^ (t + 1) / 2 * (x' 0 - (1 - r) * a) ^ 2 := by
                rw [hr, sub_self, zero_mul, zero_add]; ring
        linarith
      have hnn : 0 ≤ (4 : ℝ) ^ (t + 1) / 2 * (x' 0 - (1 - r) * a) ^ 2 +
          (2 * (4 : ℝ) ^ t / 2 + (4 : ℝ) ^ (t + 1) / 2) * (x' 1) ^ 2 := by positivity
      linarith
    exact zero_mem_innerLimitingSubdiff_of_isLocalMin_bt
      (by
        change ceBProblem.linAugLag (trialRho 2 4 t) (ceBX t (k + 1)) 0 0 (ceBX t k) 0 + _ ≠ ⊥
        rw [ceBProblem_linAugLag_at_zero, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by
        change ceBProblem.linAugLag (trialRho 2 4 t) (ceBX t (k + 1)) 0 0 (ceBX t k) 0 + _ ≠ ⊤
        rw [ceBProblem_linAugLag_at_zero, ← EReal.coe_add]; exact EReal.coe_ne_top _)
      (Eventually.of_forall hmin)
  step4_curv := fun k ↦ by
    change ceBProblem.psiRho (trialRho 2 4 t) (ceBX t (k + 1)) 0 0 -
        ceBProblem.linearizePsi (trialRho 2 4 t) (ceBX t (k + 1)) 0 0 (ceBX t k) ≤
      ceBBeta t (k + 1) / 4 * ‖ceBX t (k + 1) - ceBX t k‖ ^ 2
    rw [ConstrainedOptProblem.linearizePsi_def, ConstrainedOptProblem.psiRho_def,
      ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.gradXPsiRho_def,
      ConstrainedOptProblem.residual_def, ConstrainedOptProblem.residual_def]
    have hgf := ceBProblem_grad_f (ceBX t k)
    have hres0 : ∀ j, ceBProblem.F (ceBX t j) + matrixCLM ceBProblem.G 0 = 0 := fun j ↦ by
      ext i; fin_cases i; simp [ceBProblem, ceBX_one]
    rw [hgf, hres0 k, hres0 (k + 1)]
    simp only [ceBProblem, smul_zero, add_zero, map_zero, inner_zero_left, norm_zero,
      zero_pow two_ne_zero, mul_zero]
    rw [eucl2_inner_bt, eucl2_norm_sq_bt]
    simp only [PiLp.sub_apply, ceBX_one, sub_zero, zero_mul, add_zero, zero_pow two_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hid : 1 / 2 * (ceBX t (k + 1) 0) ^ 2 -
        (1 / 2 * (ceBX t k 0) ^ 2 + ceBX t k 0 * (ceBX t (k + 1) 0 - ceBX t k 0)) =
        1 / 2 * (ceBX t (k + 1) 0 - ceBX t k 0) ^ 2 := by ring
    have hβ : (1 / 2 : ℝ) ≤ ceBBeta t (k + 1) / 4 := by
      dsimp only [ceBBeta]
      have : (1 : ℝ) ≤ (4 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      linarith
    rw [hid]
    exact mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
  step4_descent := fun k ↦ by
    change ceBProblem.linAugLag (trialRho 2 4 t) (ceBX t (k + 1)) 0 0 (ceBX t k) 0 +
        ((ceBBeta t (k + 1) / 2 * ‖ceBX t (k + 1) - ceBX t k‖ ^ 2 : ℝ) : EReal) ≤
      ceBProblem.linAugLag (trialRho 2 4 t) (ceBX t k) 0 0 (ceBX t k) 0
    rw [ceBProblem_linAugLag_at_zero, ceBProblem_linAugLag_at_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff, eucl2_norm_sq_bt]
    simp only [PiLp.sub_apply, ceBX_one, sub_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    have hβ : ceBBeta t (k + 1) = (4 : ℝ) ^ (t + 1) := by
      dsimp only [ceBBeta]; rw [pow_succ']
    rw [hβ, ceBX_succ_zero]
    set a : ℝ := ceBX t k 0
    set r : ℝ := 1 / (4 : ℝ) ^ (t + 1)
    have hr : r * (4 : ℝ) ^ (t + 1) = 1 := by
      dsimp only [r]; exact one_div_mul_cancel (by positivity)
    have hr_nn : 0 ≤ r := by positivity
    have hid : a * ((1 - r) * a - a) + (4 : ℝ) ^ (t + 1) / 2 * ((1 - r) * a - a) ^ 2 =
        -(r / 2) * a ^ 2 := by
      calc a * ((1 - r) * a - a) + (4 : ℝ) ^ (t + 1) / 2 * ((1 - r) * a - a) ^ 2
          = -r * a ^ 2 + (r * (4 : ℝ) ^ (t + 1)) * (r / 2) * a ^ 2 := by ring
        _ = -(r / 2) * a ^ 2 := by rw [hr]; ring
    nlinarith [sq_nonneg a]
  step5_min := fun k y' _ ↦ by
    change ceBProblem.linAugLag (trialRho 2 4 t) (ceBX t (k + 1)) 0 0 (ceBX t (k + 1)) 0 + _ ≤
      ceBProblem.linAugLag (trialRho 2 4 t) (ceBX t (k + 1)) y' 0 (ceBX t (k + 1)) 0 + _
    have hgh : gradient ceBProblem.h (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      dsimp only [ceBProblem]; exact gradient_const_zero_bt 0
    have hlinh : ∀ y : EuclideanSpace ℝ (Fin 1), linearizeScalar ceBProblem.h y 0 = 0 := fun y ↦ by
      rw [linearizeScalar_def, hgh]; simp [ceBProblem]
    have hlinF : linearizeMap ceBProblem.F (ceBX t (k + 1)) (ceBX t (k + 1)) = 0 := by
      rw [linearizeMap_def]; ext i; fin_cases i; simp [ceBProblem, ceBX_one]
    rw [ConstrainedOptProblem.linAugLag_def, ConstrainedOptProblem.linAugLag_def,
      hlinF, hlinh 0, hlinh y']
    simp only [ceBProblem, ceBY, ceBTheta, zero_add, add_zero, sub_self, inner_zero_left,
      norm_zero, zero_pow two_ne_zero, mul_zero, matrixCLM_one_one_smul_bt, one_smul]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hρ := ceB_trialRho t
    nlinarith [sq_nonneg ‖y'‖, show 0 ≤ trialRho 2 4 t / 2 by rw [hρ]; positivity]
  step5_curv := fun _ ↦ by simp [ceBY, ceBProblem, ceBTheta, linearizeScalar_self]
  step6_dual := fun k ↦ by
    ext i; fin_cases i
    simp [ceBLam, ceBY, ConstrainedOptProblem.residual_def, ceBProblem, ceBX_one]

/-- The sequence `(ceBX, ceBY, ceBLam)` satisfies `IsBacktrackingSeq` (including Step 4
warm-starting) with `ρ₀ = 2`, `ζ₁ = 2`, `ζ₂ = 4`, `K₀ = 1`, and `βMax t = 4 * 4^t = 2 ρ_t`. -/
theorem ceBProblem_isBacktrackingSeq :
    ceBProblem.IsBacktrackingSeq 2 2 4 1 2 ceBBetaMax 2 1 1 ceBX ceBY ceBLam ceBBeta ceBTheta where
  rho0_pos := by norm_num
  zeta1_gt_one := by norm_num
  zeta2_gt_one := by norm_num
  K0_pos := le_rfl
  inner_seq := ceBProblem_inner_seq
  warm_x := fun t ↦ by
    rw [ceB_trialIters]
    ext i; fin_cases i
    · change ceBX (t + 1) 0 0 = ceBX t (2 ^ t) 0
      simp only [ceBX_zero, pow_zero, mul_one, ceBInit]
    · simp [ceBX_one]
  warm_y := fun _ ↦ rfl
  warm_lam := fun _ ↦ rfl

private lemma one_sub_pow_ge_one_sub_mul {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 0 ≤ (1 - u) ^ m := pow_nonneg (by linarith) m
    have h2 : (1 - (m : ℝ) * u) * (1 - u) ≤ (1 - u) ^ m * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (m : ℝ) * u ^ 2 := by positivity
    rw [pow_succ]
    push_cast
    linarith

private lemma ceBInit_ge (t : ℕ) : (1 / 2 : ℝ) + 1 / (2 : ℝ) ^ (t + 1) ≤ ceBInit t := by
  induction t with
  | zero => simp [ceBInit]; norm_num
  | succ t ih =>
    have hpow2 : (2 : ℝ) ^ t > 0 := by positivity
    have h4t : (4 : ℝ) ^ (t + 1) = 4 * (2 : ℝ) ^ t * (2 : ℝ) ^ t := by
      have : (4 : ℝ) ^ (t + 1) = (2 : ℝ) ^ (2 * (t + 1)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [this, show 2 * (t + 1) = 2 + t + t by ring, pow_add, pow_add]
      norm_num
    have hbern : 1 - 1 / (4 * (2 : ℝ) ^ t) ≤ (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (2 ^ t) := by
      have h1 := one_sub_pow_ge_one_sub_mul (u := 1 / (4 : ℝ) ^ (t + 1))
        (by positivity) (by
          have : (1 : ℝ) ≤ (4 : ℝ) ^ (t + 1) := one_le_pow₀ (by norm_num)
          exact div_le_one_of_le₀ this (by positivity)) (2 ^ t)
      have heq : (((2 ^ t : ℕ) : ℝ)) * (1 / (4 : ℝ) ^ (t + 1)) = 1 / (4 * (2 : ℝ) ^ t) := by
        push_cast; rw [h4t]; field_simp [hpow2.ne']
      rwa [heq] at h1
    have hfac_nn : 0 ≤ 1 - 1 / (4 * (2 : ℝ) ^ t) := by
      have hle : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ t := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        linarith
      exact sub_nonneg.2 (div_le_one_of_le₀ hle (by positivity))
    have hmul : (1 / 2 + 1 / (2 : ℝ) ^ (t + 1)) * (1 - 1 / (4 * (2 : ℝ) ^ t)) ≤
        ceBInit t * (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (2 ^ t) :=
      mul_le_mul ih hbern hfac_nn (le_trans (by positivity) ih)
    have hexpand :
        (1 / 2 + 1 / (2 : ℝ) ^ (t + 1)) * (1 - 1 / (4 * (2 : ℝ) ^ t)) -
          (1 / 2 + 1 / (2 : ℝ) ^ (t + 2)) =
        ((2 : ℝ) ^ t - 1) / (8 * (2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
      have h2t1 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ]; ring
      have h2t2 : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by rw [pow_succ, pow_succ]; ring
      rw [h2t1, h2t2]; field_simp [hpow2.ne']; ring
    have hdiff_nn : 0 ≤ ((2 : ℝ) ^ t - 1) / (8 * (2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      exact div_nonneg (by linarith) (by positivity)
    change _ ≤ ceBInit t * (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (2 ^ t)
    linarith

private lemma ceBInit_le_one (t : ℕ) : ceBInit t ≤ 1 := by
  induction t with
  | zero => simp [ceBInit]
  | succ t ih =>
    change ceBInit t * (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (2 ^ t) ≤ 1
    have hfac : (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (2 ^ t) ≤ 1 :=
      pow_le_one₀ (ceB_step_factor_pos t).le (ceB_step_factor_le_one t)
    have hnn : 0 ≤ ceBInit t := le_trans (by positivity) (ceBInit_ge t)
    nlinarith

private lemma ceBX_zero_bounds {t k : ℕ} (hk : k ≤ trialIters 1 2 t) :
    1 / 2 < ceBX t (k + 1) 0 ∧ ceBX t (k + 1) 0 ≤ 1 := by
  have hk_lt : k + 1 ≤ 2 ^ t + 1 := by rw [ceB_trialIters] at hk; omega
  have hpow_ge : (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (2 ^ t + 1) ≤
      (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (k + 1) :=
    pow_le_pow_of_le_one (ceB_step_factor_pos t).le (ceB_step_factor_le_one t) hk_lt
  have hinit_nn : 0 ≤ ceBInit t := le_trans (by positivity) (ceBInit_ge t)
  have hlow : ceBInit (t + 1) * (1 - 1 / (4 : ℝ) ^ (t + 1)) ≤ ceBX t (k + 1) 0 := by
    rw [ceBX_zero]
    change ceBInit t * (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (2 ^ t) * (1 - 1 / (4 : ℝ) ^ (t + 1)) ≤ _
    rw [mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left hpow_ge hinit_nn
  have hstrict : (1 / 2 : ℝ) < ceBInit (t + 1) * (1 - 1 / (4 : ℝ) ^ (t + 1)) := by
    have h1 := ceBInit_ge (t + 1)
    have hmul : (1 / 2 + 1 / (2 : ℝ) ^ (t + 2)) * (1 - 1 / (4 : ℝ) ^ (t + 1)) ≤
        ceBInit (t + 1) * (1 - 1 / (4 : ℝ) ^ (t + 1)) :=
      mul_le_mul_of_nonneg_right h1 (ceB_step_factor_pos t).le
    have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have h4t : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
    have hle_pow : (2 : ℝ) ^ t ≤ (4 : ℝ) ^ t :=
      pow_le_pow_left₀ (by positivity) (by norm_num) t
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hdiff :
        (1 / 2 + 1 / (2 : ℝ) ^ (t + 2)) * (1 - 1 / (4 : ℝ) ^ (t + 1)) - 1 / 2 =
        (4 * (4 : ℝ) ^ t - 2 * (2 : ℝ) ^ t - 1) / (16 * (2 : ℝ) ^ t * (4 : ℝ) ^ t) := by
      have h2t2 : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by rw [pow_succ, pow_succ]; ring
      have h4t1 : (4 : ℝ) ^ (t + 1) = 4 * (4 : ℝ) ^ t := by rw [pow_succ]; ring
      rw [h2t2, h4t1]; field_simp [h2t.ne', h4t.ne']; ring
    have hpos : 0 < (4 * (4 : ℝ) ^ t - 2 * (2 : ℝ) ^ t - 1) / (16 * (2 : ℝ) ^ t * (4 : ℝ) ^ t) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hle1 : ceBX t (k + 1) 0 ≤ 1 := by
    rw [ceBX_zero]
    have hpow1 : (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (ceB_step_factor_pos t).le (ceB_step_factor_le_one t)
    nlinarith [ceBInit_le_one t]
  exact ⟨lt_of_lt_of_le hstrict hlow, hle1⟩

private lemma ceBX_zero_mem_unit (t k : ℕ) : 0 ≤ ceBX t k 0 ∧ ceBX t k 0 ≤ 1 := by
  rw [ceBX_zero]
  have hinit_nn : 0 ≤ ceBInit t := le_trans (by positivity) (ceBInit_ge t)
  have hpow_nn : 0 ≤ (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ k :=
    pow_nonneg (ceB_step_factor_pos t).le k
  have hpow1 : (1 - 1 / (4 : ℝ) ^ (t + 1)) ^ k ≤ 1 :=
    pow_le_one₀ (ceB_step_factor_pos t).le (ceB_step_factor_le_one t)
  exact ⟨mul_nonneg hinit_nn hpow_nn, by nlinarith [ceBInit_le_one t]⟩

/-- `ceBProblem` satisfies `SatisfiesSmoothAssump` on `closedBall 0 1 × closedBall 0 1`
with `σ = L_f = L_h = L_F = 1`. -/
theorem ceBProblem_satisfiesSmoothAssump :
    ceBProblem.SatisfiesSmoothAssump (Metric.closedBall 0 1) (Metric.closedBall 0 1) 1 1 1 1 where
  compact_Sx := isCompact_closedBall 0 1
  Sx_sub_dom := fun _ _ ↦ by simp [Convex.mem_effectiveDomain_iff, ceBProblem]
  compact_Sy := isCompact_closedBall 0 1
  Sy_sub_Y := fun _ _ ↦ trivial
  sigma_pos := one_pos
  Lf_pos := one_pos
  Lh_pos := one_pos
  LF_pos := one_pos
  diff_f := fun x _ ↦ (ceBProblem_hasGradientAt_f x).differentiableAt
  diff_h := fun _ _ ↦ differentiableAt_const _
  diff_F := fun x _ ↦ (ceBProblem_hasFDerivAt_F x).differentiableAt
  lip_grad_f := fun x _ x' _ ↦ by
    rw [ceBProblem_grad_f x, ceBProblem_grad_f x']
    have hsq : ‖WithLp.toLp 2 ![x 0, (0 : ℝ)] - WithLp.toLp 2 ![x' 0, (0 : ℝ)]‖ ^ 2 ≤
        ‖x - x'‖ ^ 2 := by
      rw [eucl2_norm_sq_bt, eucl2_norm_sq_bt]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x 1 - x' 1)]
    have hle : ‖WithLp.toLp 2 ![x 0, (0 : ℝ)] - WithLp.toLp 2 ![x' 0, (0 : ℝ)]‖ ≤ ‖x - x'‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, (0 : ℝ)] - WithLp.toLp 2 ![x' 0, (0 : ℝ)]),
        norm_nonneg (x - x')]
    simpa [one_mul] using hle
  lip_grad_h := fun y _ y' _ ↦ by
    dsimp only [ceBProblem]
    rw [gradient_const_zero_bt y, gradient_const_zero_bt y']; simp [norm_nonneg]
  lip_fderiv_F := fun x _ x' _ ↦ by
    rw [ceBProblem_fderiv_F x, ceBProblem_fderiv_F x', sub_self, norm_zero]; positivity
  sigma_le := by
    change 1 ≤ (!![(1 : ℝ)]).transpose.minSingularValue
    rw [minSingularValue_one_one_bt]

/-- `ceBProblem.Y = Set.univ` satisfies `HasLipschitzNormalCone` with constant `1`. -/
theorem ceBProblem_hasLipschitzNormalCone :
    HasLipschitzNormalCone ceBProblem.Y (boundedNormalConeBall ceBProblem.Y 1) 1 := by
  have hball : ∀ y : EuclideanSpace ℝ (Fin 1),
      boundedNormalConeBall ceBProblem.Y 1 y = {0} := fun y ↦ by
    ext w
    simp only [mem_boundedNormalConeBall_iff, ceBProblem,
      VariationalAnalysis.innerLimitingNormalCone_univ, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
  rw [hasLipschitzNormalCone_iff]
  refine ⟨one_pos, fun y _ ↦ ?_, fun y _ y' _ ↦ ?_⟩
  · rw [hball y]
    refine ⟨⟨0, rfl⟩, Bornology.isBounded_singleton, ?_⟩
    simp [ceBProblem, VariationalAnalysis.innerLimitingNormalCone_univ]
  · rw [hball y, hball y', Metric.hausdorffDist_self_zero]; positivity

/-- `ceBProblem` satisfies uniform normal-cone transversality on `closedBall 0 1` with `σ = 1`. -/
theorem ceBProblem_hasUniformTransversality :
    ceBProblem.HasUniformTransversality (Metric.closedBall 0 1) 1 := by
  rw [ConstrainedOptProblem.hasUniformTransversality_iff]
  refine ⟨one_pos, fun y _ lam v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  simp only [ceBProblem, VariationalAnalysis.innerLimitingNormalCone_univ,
    Set.mem_singleton_iff] at hv₁ hv₂
  subst hv₁ hv₂
  have htr : (!![(1 : ℝ)]).transpose = !![1] := by
    ext i j; fin_cases i; fin_cases j; rfl
  simp only [ceBProblem, htr, sub_self, add_zero, one_mul]
  change ‖lam‖ ≤ ‖matrixCLM !![(1 : ℝ)] lam‖
  rw [matrixCLM_one_one_smul_bt, one_smul]

/-- Every iterate `(ceBX t k, ceBY t k)` lies in `closedBall 0 1 × closedBall 0 1`. -/
theorem ceB_mem_compact (t k : ℕ) :
    ceBX t k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      ceBY t k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  refine ⟨?_, by simp [ceBY]⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have ⟨h0, h1⟩ := ceBX_zero_mem_unit t k
  have hsq : ‖ceBX t k‖ ^ 2 ≤ 1 ^ 2 := by
    rw [eucl2_norm_sq_bt, ceBX_one]; nlinarith
  nlinarith [norm_nonneg (ceBX t k)]

/-- Uniform Lyapunov lower bound `0 ≤ P_{t,k}` for all `t` and `k ≥ 1`. -/
theorem ceB_lyapunov_nonneg (t k : ℕ) :
    0 ≤ ceBProblem.lyapunovReal (trialRho 2 4 t) (ceBX t k) (ceBY t k) (ceBLam t k)
      (ceBY t (k - 1)) (ceBTheta t k / 4) := by
  rw [ConstrainedOptProblem.lyapunovReal_def, ConstrainedOptProblem.augLagReal_def,
    ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.residual_def]
  simp only [ceBProblem, ceBY, ceBLam, ceBTheta, map_zero, add_zero, inner_zero_left, zero_add,
    sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.toReal_zero, ceBX_one]
  have hnorm0 : ‖WithLp.toLp 2 ![(0 : ℝ)]‖ = 0 := by simp
  rw [ceB_trialRho, hnorm0]; positivity

/-- Disproof of Algorithm 2 (`backtracking_alg`) termination when `1 < ζ₁ < ζ₂`:
for `ρ₀ = 2`, `ζ₁ = 2`, `ζ₂ = 4`, `K₀ = 1`, `ε = 1 / 2`, every trial `t` and every inner
iteration `k ∈ [1, trialIters 1 2 t]` fails to produce a `(1 / 2)`-KKT point. -/
theorem counterexample_alg2_zeta1_lt_zeta2 :
    ∀ t : ℕ, ∀ k ∈ Set.Icc 1 (trialIters 1 2 t),
      ¬ ceBProblem.IsEpsKKTPoint (1 / 2) (ceBX t (k + 1)) (ceBY t (k + 1)) := by
  intro t k hk heps
  rw [ConstrainedOptProblem.isEpsKKTPoint_iff] at heps
  obtain ⟨_, _, _, _, _, lamStar, _, hinf, _, _, _⟩ := heps
  have hsubg : VariationalAnalysis.innerLimitingSubdiff ceBProblem.g (ceBX t (k + 1)) = {0} := by
    have hzero : ceBProblem.g = fun _ : EuclideanSpace ℝ (Fin 2) ↦ ((0 : ℝ) : EReal) := rfl
    rw [VariationalAnalysis.innerLimitingSubdiff_def, hzero,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (contDiff_const (c := (0 : ℝ))).contDiffAt,
      (hasFDerivAt_const (0 : ℝ) (ceBX t (k + 1))).fderiv]
    ext v
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hv
      have h0 : ⟪v, v⟫ = 0 := by
        simpa [innerSL_apply_apply] using
          congr_arg (fun φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ φ v) hv
      exact inner_self_eq_zero.1 h0
    · rintro rfl; simp
  rw [hsubg, Metric.infDist_singleton, dist_eq_norm, sub_zero] at hinf
  have hnorm : ‖-gradient ceBProblem.f (ceBX t (k + 1)) -
      (fderiv ℝ ceBProblem.F (ceBX t (k + 1))).adjoint lamStar‖ ^ 2 =
      (ceBX t (k + 1) 0) ^ 2 + (lamStar 0) ^ 2 := by
    rw [ceBProblem_grad_f, ceBProblem_adjoint_F, eucl2_norm_sq_bt]
    simp only [PiLp.sub_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hlt := (ceBX_zero_bounds hk.2).1
  have hsq_le : ‖-gradient ceBProblem.f (ceBX t (k + 1)) -
      (fderiv ℝ ceBProblem.F (ceBX t (k + 1))).adjoint lamStar‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (-gradient ceBProblem.f (ceBX t (k + 1)) -
      (fderiv ℝ ceBProblem.F (ceBX t (k + 1))).adjoint lamStar)]) hinf
  rw [hnorm] at hsq_le
  nlinarith [sq_nonneg (lamStar 0)]

/-- Linear-growth Lipschitz bound `L_ψ(ρ_t) = 2 + 2 ρ_t` for `∇_x ψ_{ρ_t}` on `ceBProblem`,
together with Remark 2's bound `ceBBetaMax t = 2 ρ_t ≤ 2 (2 + 2 ρ_t)`. -/
theorem ceB_gradXPsiRho_lip_and_betaMax_le (t : ℕ) :
    (∀ x₁ x₂ y₁ y₂ l₁ l₂,
      ‖ceBProblem.gradXPsiRho (trialRho 2 4 t) x₁ y₁ l₁ -
          ceBProblem.gradXPsiRho (trialRho 2 4 t) x₂ y₂ l₂‖ ≤
        (2 + 2 * trialRho 2 4 t) * ‖pdMk x₁ y₁ l₁ - pdMk x₂ y₂ l₂‖) ∧
      ceBBetaMax t ≤ 2 * (2 + 2 * trialRho 2 4 t) := by
  set ρ := trialRho 2 4 t
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; rw [ceB_trialRho]; positivity
  refine ⟨fun x₁ x₂ y₁ y₂ l₁ l₂ ↦ ?_, ?_⟩
  · have hcoord : ∀ x y l, ceBProblem.gradXPsiRho ρ x y l =
        WithLp.toLp 2 ![x 0, l 0 + ρ * (x 1 + y 0)] := fun x y l ↦ by
      rw [ConstrainedOptProblem.gradXPsiRho_def, ceBProblem_grad_f, ceBProblem_adjoint_F,
        ConstrainedOptProblem.residual_def]
      ext i; fin_cases i
      · simp [ceBProblem]
      · simp [ceBProblem, Matrix.vecHead]; ring
    rw [hcoord x₁ y₁ l₁, hcoord x₂ y₂ l₂]
    set dx0 := x₁ 0 - x₂ 0
    set dx1 := x₁ 1 - x₂ 1
    set dy0 := y₁ 0 - y₂ 0
    set dl0 := l₁ 0 - l₂ 0
    have h1 : ‖WithLp.toLp 2 ![x₁ 0, l₁ 0 + ρ * (x₁ 1 + y₁ 0)] -
        WithLp.toLp 2 ![x₂ 0, l₂ 0 + ρ * (x₂ 1 + y₂ 0)]‖ ^ 2 =
        dx0 ^ 2 + (dl0 + ρ * dx1 + ρ * dy0) ^ 2 := by
      rw [eucl2_norm_sq_bt]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hsub1 : l₁ 0 + ρ * (x₁ 1 + y₁ 0) - (l₂ 0 + ρ * (x₂ 1 + y₂ 0)) =
          dl0 + ρ * dx1 + ρ * dy0 := by dsimp [dx1, dy0, dl0]; ring
      rw [hsub1]
    have hpd : ‖pdMk x₁ y₁ l₁ - pdMk x₂ y₂ l₂‖ ^ 2 =
        dx0 ^ 2 + dx1 ^ 2 + dy0 ^ 2 + dl0 ^ 2 := by
      rw [pdMk_sub_pdMk, norm_pdMk_sq, eucl2_norm_sq_bt, eucl1_norm_bt, eucl1_norm_bt,
        sq_abs, sq_abs]
      simp [dx0, dx1, dy0, dl0]
    have hcs : (dl0 + ρ * dx1 + ρ * dy0) ^ 2 ≤
        3 * (dl0 ^ 2 + ρ ^ 2 * dx1 ^ 2 + ρ ^ 2 * dy0 ^ 2) := by
      nlinarith [sq_nonneg (dl0 - ρ * dx1), sq_nonneg (dl0 - ρ * dy0),
        sq_nonneg (ρ * dx1 - ρ * dy0)]
    have hle_c : dx0 ^ 2 + 3 * (dl0 ^ 2 + ρ ^ 2 * dx1 ^ 2 + ρ ^ 2 * dy0 ^ 2) ≤
        (2 + 2 * ρ) ^ 2 * (dx0 ^ 2 + dx1 ^ 2 + dy0 ^ 2 + dl0 ^ 2) := by
      have h1_le : 1 ≤ (2 + 2 * ρ) ^ 2 := by nlinarith
      have h3_le : 3 ≤ (2 + 2 * ρ) ^ 2 := by nlinarith
      have h3r_le : 3 * ρ ^ 2 ≤ (2 + 2 * ρ) ^ 2 := by nlinarith [sq_nonneg ρ]
      nlinarith [sq_nonneg dx0, sq_nonneg dx1, sq_nonneg dy0, sq_nonneg dl0]
    have hsq : ‖WithLp.toLp 2 ![x₁ 0, l₁ 0 + ρ * (x₁ 1 + y₁ 0)] -
        WithLp.toLp 2 ![x₂ 0, l₂ 0 + ρ * (x₂ 1 + y₂ 0)]‖ ^ 2 ≤
        ((2 + 2 * ρ) * ‖pdMk x₁ y₁ l₁ - pdMk x₂ y₂ l₂‖) ^ 2 := by
      rw [h1, mul_pow, hpd]; linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  · rw [ceBBetaMax]; dsimp [ρ]; rw [ceB_trialRho]
    have h4t : (0 : ℝ) ≤ (4 : ℝ) ^ t := by positivity
    linarith

end CounterexampleBacktracking

end

end Papers.arxiv_2503_01060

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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2503_01060.Stationarity

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# First-Order Complexity and Penalty Backtracking for iL-ADMM (`arXiv:2503.01060v1`)

Explicit `O(ε⁻²)` iteration complexity bound to reach an `ε`-KKT point (Theorem 2) and finite
termination of the geometric penalty backtracking outer algorithm (Algorithm 2).

## Main declarations

- `Papers.arxiv_2503_01060.ConstrainedOptProblem.isEpsKKTPoint_of_norm_subdiff_augLag_le`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.exists_isEpsKKTPoint_of_iter`:
  `O(ε⁻²)` first-order complexity rate.
- `Papers.arxiv_2503_01060.trialRho`, `Papers.arxiv_2503_01060.trialIters`,
  `Papers.arxiv_2503_01060.trialRho_tendsto_atTop`,
  `Papers.arxiv_2503_01060.eventually_cubic_le_trialIters`,
  `Papers.arxiv_2503_01060.eventually_quadratic_le_trialIters`:
  geometric penalty and inner iteration-budget schedules.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.IsBacktrackingSeq`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.backtracking_terminates_of_cubic_growth`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.backtracking_terminates_of_bounded_lyapunov_gap`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.backtracking_terminates_of_zeta_ge`:
  Algorithm 2 outer backtracking model with Step 4 warm-start and `βMax t = O(ρ_t)`, and finite
  termination under `ζ₁ > ζ₂³`, `ζ₁ > ζ₂²`, and general `1 < ζ₂ ≤ ζ₁`.

## Source correspondence

Formalizes Section 4.2 (`main_result`) and Section 4.4 (`backtracking_alg`) of `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped Topology RealInnerProductSpace

public section

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-! ### Section 1: First-Order `O(ε⁻²)` Complexity Rate (Theorem 2) -/

/-- Any point `(x, y, λ) ∈ dom g × Y × ℝ^m` admitting a limiting subgradient `v ∈ ∂L_ρ(x, y, λ)`
with `‖v‖ ≤ ε` yields an `ε`-KKT point `(x, y)` with shifted multiplier `λ + ρ (F(x) + G y)`. -/
theorem isEpsKKTPoint_of_norm_subdiff_augLag_le (ρ ε : ℝ)
    {xEps : EuclideanSpace ℝ (Fin n)} {yEps : EuclideanSpace ℝ (Fin p)}
    {lam0 : EuclideanSpace ℝ (Fin m)} {v : PrimalDualSpace n p m}
    (hx : xEps ∈ Convex.effectiveDomain P.g) (hy : yEps ∈ P.Y)
    (hf : ContDiffAt ℝ 1 P.f xEps) (hh : ContDiffAt ℝ 1 P.h yEps) (hF : ContDiffAt ℝ 1 P.F xEps)
    (hv_mem : v ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) (pdMk xEps yEps lam0))
    (hv_bd : ‖v‖ ≤ ε) : P.IsEpsKKTPoint ε xEps yEps := by
  obtain ⟨hsg, hwy, hres⟩ :=
    (P.mem_innerLimitingSubdiff_augLag_iff ρ hx hy hf hh hF).1 (by rwa [pdMk_eta])
  let lamEps := lam0 + ρ • P.residual xEps yEps
  refine P.isEpsKKTPoint_iff.2 ⟨hx, hy, hf.differentiableAt one_ne_zero,
    hh.differentiableAt one_ne_zero, hF.differentiableAt one_ne_zero, lamEps,
    ⟨_, hsg⟩, ?_, ⟨_, hwy⟩, ?_, hres ▸ (norm_pdLam_le v).trans hv_bd⟩
  · refine (Metric.infDist_le_dist_of_mem hsg).trans ?_
    rw [dist_eq_norm, show (-gradient P.f xEps - ContinuousLinearMap.adjoint (fderiv ℝ P.F xEps)
      lamEps) - (pdX v - P.gradXPsiRho ρ xEps yEps lam0) = -pdX v by
      dsimp only [lamEps]; rw [gradXPsiRho_def]; abel, norm_neg]
    exact (norm_pdX_le v).trans hv_bd
  · refine (Metric.infDist_le_dist_of_mem hwy).trans ?_
    rw [dist_eq_norm, show (-gradient P.h yEps - matrixCLM P.G.transpose lamEps) -
      (pdY v - (gradient P.h yEps + P.gradYPsiRho ρ xEps yEps lam0)) = -pdY v by
      dsimp only [lamEps]; rw [gradYPsiRho_def]; abel, norm_neg]
    exact (norm_pdY_le v).trans hv_bd

/-- Explicit `O(ε⁻²)` iteration complexity bound: after `K ≥ 16 c² (1 + 2(θMax + max Lh κ)/σ)²
((P₁ - PBar) / (ubarGamma β₀ θ₀ * ε²))` iterations (`K ≥ 1`), the inexact linearized ADMM
method produces an `ε`-KKT point `(x_{k*+1}, y_{k*+1})` with `1 ≤ k* ≤ K`. -/
theorem exists_isEpsKKTPoint_of_iter {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ PBar MF Lψ ε : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hyS : ∀ k, y k ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ) (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)
    (hP_lb : ∀ k, 1 ≤ k →
      PBar ≤ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4))
    (hf_diff : ∀ k, ContDiffAt ℝ 1 P.f (x k)) (hh_diff : ∀ k, ContDiffAt ℝ 1 P.h (y k))
    (hF_diff : ∀ k, ContDiffAt ℝ 1 P.F (x k)) (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hψ_lip : ∀ k, ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
        P.gradXPsiRho ρ (x k) (y k) (lam k)‖ ≤
      Lψ * ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖)
    (hε : 0 < ε) (K : ℕ) (hK_ge : 1 ≤ K)
    (hK_bound : 16 * (P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax) ^ 2 *
        (1 + 2 * (θMax + max Lh κ) / σ) ^ 2 *
        ((P.lyapunovReal ρ (x 1) (y 1) (lam 1) (y 0) (θ 1 / 4) - PBar) /
          (ubarGamma β₀ θ₀ * ε ^ 2)) ≤ (K : ℝ)) :
    ∃ kStar ∈ Set.Icc 1 K, P.IsEpsKKTPoint ε (x (kStar + 1)) (y (kStar + 1)) := by
  set gap := P.lyapunovReal ρ (x 1) (y 1) (lam 1) (y 0) (θ 1 / 4) - PBar
  let S : ℕ → ℝ := fun i ↦
    ‖x (i + 2) - x (i + 1)‖ ^ 2 + ‖y (i + 2) - y (i + 1)‖ ^ 2 + ‖y (i + 1) - y i‖ ^ 2
  have hsum_gap :=
    P.sum_steps_sq_le_lyapunov_gap hseq hsmooth hyS hlips hNBar_mem htrans hρ hP_lb K
  have hγ_pos := ubarGamma_pos hseq.beta0_pos hseq.theta0_pos
  have hsum_γ : ∑ i ∈ Finset.range K, (ubarGamma β₀ θ₀ / 16 * S i) ≤ gap := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsum_gap; rw [ubarGamma_def]; dsimp only [S]
    linarith [mul_le_mul_of_nonneg_right (show min (4 * β₀) θ₀ / 16 ≤ β₀ / 4 by
        linarith [min_le_left (4 * β₀) θ₀]) (sq_nonneg ‖x (i + 2) - x (i + 1)‖),
      mul_le_mul_of_nonneg_right (show min (4 * β₀) θ₀ / 16 ≤ θ₀ / 16 by
        linarith [min_le_right (4 * β₀) θ₀]) (sq_nonneg ‖y (i + 2) - y (i + 1)‖),
      mul_le_mul_of_nonneg_right (show min (4 * β₀) θ₀ / 16 ≤ θ₀ / 16 by
        linarith [min_le_right (4 * β₀) θ₀]) (sq_nonneg ‖y (i + 1) - y i‖)]
  obtain ⟨iStar, hiStar_mem, hiStar_min⟩ :=
    (Finset.range K).exists_min_image S (Finset.nonempty_range_iff.2 (by omega))
  let kStar := iStar + 1
  have hkStar_mem : kStar ∈ Set.Icc 1 K := ⟨Nat.succ_pos iStar, Finset.mem_range.1 hiStar_mem⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK_ge)
  have hK_sum : (K : ℝ) * (ubarGamma β₀ θ₀ / 16 * S iStar) ≤ gap := by
    refine le_trans ?_ hsum_γ
    calc (K : ℝ) * (ubarGamma β₀ θ₀ / 16 * S iStar)
        = ∑ _i ∈ Finset.range K, (ubarGamma β₀ θ₀ / 16 * S iStar) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range K, (ubarGamma β₀ θ₀ / 16 * S i) := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hiStar_min i hi) (by positivity)
  have hdual_sq := P.dual_step_sq_bound hseq hsmooth hyS hlips hNBar_mem htrans hkStar_mem.1
  let a := (θMax + max Lh κ) / σ
  have hκ_pos := (hasLipschitzNormalCone_iff.1 hlips).1
  have ha_nn : 0 ≤ a := div_nonneg (add_nonneg (hseq.theta0_pos.le.trans
    (le_trans (hseq.theta_bounds 0).1 (hseq.theta_bounds 0).2))
    (hsmooth.Lh_pos.le.trans (le_max_left _ _))) hsmooth.sigma_pos.le
  have hcoeff : ∀ {θv c : ℝ}, 0 ≤ θv + c → θv + c ≤ θMax + max Lh κ →
      (θv + c) ^ 2 / σ ^ 2 ≤ a ^ 2 := fun h0 h1 ↦ by
    rw [show a ^ 2 = (θMax + max Lh κ) ^ 2 / σ ^ 2 by dsimp only [a]; rw [div_pow]]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hθ_lo := (hseq.theta_bounds (kStar - 1)).1
  have hθ_hi := (hseq.theta_bounds (kStar - 1)).2
  rw [Nat.sub_add_cancel hkStar_mem.1] at hθ_lo hθ_hi
  have hcoeff1 := hcoeff (by linarith [(hseq.theta_bounds kStar).1, hseq.theta0_pos, hκ_pos])
    (add_le_add (hseq.theta_bounds kStar).2 (le_max_right _ _))
  have hcoeff0 := hcoeff (by linarith [hθ_lo, hseq.theta0_pos, hsmooth.Lh_pos])
    (add_le_add hθ_hi (le_max_left _ _))
  let dz := pdMk (x (kStar + 1)) (y (kStar + 1)) (lam (kStar + 1)) -
    pdMk (x kStar) (y kStar) (lam kStar)
  have hdz_sq : ‖dz‖ ^ 2 ≤ (1 + 2 * a) ^ 2 * S iStar := by
    have hdl_le : ‖lam (kStar + 1) - lam kStar‖ ^ 2 ≤
        2 * a ^ 2 * (‖y (kStar + 1) - y kStar‖ ^ 2 + ‖y kStar - y (kStar - 1)‖ ^ 2) := by
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff1 zero_le_two)
          (sq_nonneg ‖y (kStar + 1) - y kStar‖),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff0 zero_le_two)
          (sq_nonneg ‖y kStar - y (kStar - 1)‖)]
    have hdz_decomp : ‖dz‖ ^ 2 = ‖x (kStar + 1) - x kStar‖ ^ 2 +
        ‖y (kStar + 1) - y kStar‖ ^ 2 + ‖lam (kStar + 1) - lam kStar‖ ^ 2 := by
      dsimp only [dz]; rw [pdMk_sub_pdMk, norm_pdMk_sq]
    have hS_eq : S iStar = ‖x (kStar + 1) - x kStar‖ ^ 2 +
        ‖y (kStar + 1) - y kStar‖ ^ 2 + ‖y kStar - y (kStar - 1)‖ ^ 2 := by
      dsimp only [S, kStar]; simp
    have hm1 := mul_nonneg (by positivity : 0 ≤ 2 * a ^ 2) (sq_nonneg ‖x (kStar + 1) - x kStar‖)
    have h12 : ‖dz‖ ^ 2 ≤ (1 + 2 * a ^ 2) * S iStar := by
      rw [hdz_decomp, hS_eq]; nlinarith [sq_nonneg ‖y kStar - y (kStar - 1)‖]
    exact h12.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by dsimp only [S]; positivity))
  obtain ⟨v, hv_mem, hv_bd⟩ :=
    P.subdiff_augLag_bound hseq hsmooth hyS hf_diff hh_diff hF_diff hMF hψ_lip kStar
  let c := P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax
  have hv_le_eps : ‖v‖ ≤ ε := by
    by_cases hdz0 : ‖dz‖ = 0
    · have h' : ‖v‖ ≤ c * ‖dz‖ := hv_bd; rw [hdz0, mul_zero] at h'; exact h'.trans hε.le
    · rw [show 2 * (θMax + max Lh κ) / σ = 2 * a by dsimp only [a]; ring] at hK_bound
      have hdiv : 16 * c ^ 2 * (1 + 2 * a) ^ 2 * gap ≤ ε ^ 2 * ((K : ℝ) * ubarGamma β₀ θ₀) := by
        have h' := mul_le_mul_of_nonneg_right hK_bound (by positivity : 0 ≤ ubarGamma β₀ θ₀ * ε ^ 2)
        have heq : 16 * c ^ 2 * (1 + 2 * a) ^ 2 * (gap / (ubarGamma β₀ θ₀ * ε ^ 2)) *
            (ubarGamma β₀ θ₀ * ε ^ 2) = 16 * c ^ 2 * (1 + 2 * a) ^ 2 * gap := by
          field_simp [hγ_pos.ne', hε.ne']
        linarith
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdz_sq (sq_nonneg c))
        (by positivity : 0 ≤ (K : ℝ) * ubarGamma β₀ θ₀)
      have h2 := mul_le_mul_of_nonneg_left hK_sum (by positivity : 0 ≤ 16 * c ^ 2 * (1 + 2 * a) ^ 2)
      have hmul_eps : (c * ‖dz‖) ^ 2 * ((K : ℝ) * ubarGamma β₀ θ₀) ≤
          ε ^ 2 * ((K : ℝ) * ubarGamma β₀ θ₀) := by
        have heq1 : (c * ‖dz‖) ^ 2 * ((K : ℝ) * ubarGamma β₀ θ₀) =
            c ^ 2 * ‖dz‖ ^ 2 * ((K : ℝ) * ubarGamma β₀ θ₀) := by ring
        have heq2 : 16 * c ^ 2 * (1 + 2 * a) ^ 2 * ((K : ℝ) * (ubarGamma β₀ θ₀ / 16 * S iStar)) =
            c ^ 2 * ((1 + 2 * a) ^ 2 * S iStar) * ((K : ℝ) * ubarGamma β₀ θ₀) := by ring
        linarith
      exact hv_bd.trans (abs_le_of_sq_le_sq'
        (le_of_mul_le_mul_right hmul_eps (mul_pos hK_pos hγ_pos)) hε.le).2
  exact ⟨kStar, hkStar_mem, P.isEpsKKTPoint_of_norm_subdiff_augLag_le ρ ε
    (hseq.mem_dom (kStar + 1)) (hseq.mem_Y (kStar + 1))
    (hf_diff (kStar + 1)) (hh_diff (kStar + 1)) (hF_diff (kStar + 1)) hv_mem hv_le_eps⟩

end ConstrainedOptProblem

/-! ### Section 2: Geometric Penalty Backtracking Schedule and Finite Termination (Algorithm 2) -/

/-- Geometric penalty schedule `ρ_t = ζ₂^t ρ₀` for the outer backtracking algorithm. -/
def trialRho (ρ₀ ζ₂ : ℝ) (t : ℕ) : ℝ := ζ₂ ^ t * ρ₀

/-- Definitional unfolding of `trialRho`. -/
theorem trialRho_def : trialRho = fun ρ₀ ζ₂ t ↦ ζ₂ ^ t * ρ₀ := by rfl

@[simp] theorem trialRho_apply (ρ₀ ζ₂ : ℝ) (t : ℕ) : trialRho ρ₀ ζ₂ t = ζ₂ ^ t * ρ₀ := by rfl

/-- Geometric inner iteration budget `K_t = max 1 ⌈ζ₁^t K₀⌉₊` for the outer backtracking
algorithm. -/
noncomputable def trialIters (K₀ : ℕ) (ζ₁ : ℝ) (t : ℕ) : ℕ := max 1 ⌈ζ₁ ^ t * (K₀ : ℝ)⌉₊

/-- Definitional unfolding of `trialIters`. -/
theorem trialIters_def : trialIters = fun (K₀ : ℕ) ζ₁ t ↦ max 1 ⌈ζ₁ ^ t * (K₀ : ℝ)⌉₊ := by rfl

@[simp] theorem trialIters_apply (K₀ : ℕ) (ζ₁ : ℝ) (t : ℕ) :
    trialIters K₀ ζ₁ t = max 1 ⌈ζ₁ ^ t * (K₀ : ℝ)⌉₊ := by rfl

/-- When `0 < ρ₀` and `1 < ζ₂`, the trial penalty sequence `trialRho ρ₀ ζ₂ t` diverges to `+∞`.
-/
theorem trialRho_tendsto_atTop {ρ₀ ζ₂ : ℝ} (hρ₀ : 0 < ρ₀) (hζ₂ : 1 < ζ₂) :
    Tendsto (trialRho ρ₀ ζ₂) atTop atTop := by
  rw [trialRho_def]; exact (tendsto_pow_atTop_atTop_of_one_lt hζ₂).atTop_mul_const hρ₀

private lemma eventually_pow_mul_le_trialIters {ζ₁ ζ₂ : ℝ} {K₀ d : ℕ}
    (hζ₂ : 1 < ζ₂) (hK₀ : 1 ≤ K₀) (hζ : ζ₂ ^ d < ζ₁) (M : ℝ) :
    ∀ᶠ t in atTop, M * (ζ₂ ^ d) ^ t ≤ (trialIters K₀ ζ₁ t : ℝ) := by
  have hζ₂_nn : 0 ≤ ζ₂ := by linarith
  have hζ₁_pos : 0 < ζ₁ := lt_of_le_of_lt (pow_nonneg hζ₂_nn d) hζ
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK₀)
  have hlim : Tendsto (fun t : ℕ ↦ (M / (K₀ : ℝ)) * (ζ₂ ^ d / ζ₁) ^ t) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (pow_nonneg hζ₂_nn d) hζ₁_pos.le) ((div_lt_one hζ₁_pos).2 hζ)).const_mul
      (M / (K₀ : ℝ))
  refine (hlim.eventually (Iic_mem_nhds zero_lt_one)).mono fun t ht ↦ ?_
  have hζ₁t_pos : 0 < ζ₁ ^ t := pow_pos hζ₁_pos t
  rw [div_pow] at ht
  have h1 := mul_le_mul_of_nonneg_right ht (mul_pos hK₀_pos hζ₁t_pos).le
  have heq : (M / (K₀ : ℝ)) * ((ζ₂ ^ d) ^ t / ζ₁ ^ t) * ((K₀ : ℝ) * ζ₁ ^ t) =
      M * (ζ₂ ^ d) ^ t := by field_simp [hK₀_pos.ne', hζ₁t_pos.ne']
  have hmax : (⌈ζ₁ ^ t * (K₀ : ℝ)⌉₊ : ℝ) ≤ (trialIters K₀ ζ₁ t : ℝ) := by
    rw [trialIters_apply]; exact_mod_cast le_max_right 1 ⌈ζ₁ ^ t * (K₀ : ℝ)⌉₊
  exact (show M * (ζ₂ ^ d) ^ t ≤ ζ₁ ^ t * (K₀ : ℝ) by linarith).trans ((Nat.le_ceil _).trans hmax)

private lemma trialRho_lin_sq_le {ρ₀ ζ₂ A₁ A₀ : ℝ} (hρ₀ : 0 < ρ₀) (hζ₂ : 1 < ζ₂)
    (hA₁ : 0 ≤ A₁) (hA₀ : 0 ≤ A₀) (t : ℕ) :
    (A₁ * trialRho ρ₀ ζ₂ t + A₀) ^ 2 ≤ ((A₁ * ρ₀ + A₀) * ζ₂ ^ t) ^ 2 := by
  have hA : A₁ * trialRho ρ₀ ζ₂ t + A₀ ≤ (A₁ * ρ₀ + A₀) * ζ₂ ^ t := by
    rw [trialRho_apply]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hζ₂.le : (1 : ℝ) ≤ ζ₂ ^ t) hA₀]
  have h0 : 0 ≤ A₁ * trialRho ρ₀ ζ₂ t + A₀ := by rw [trialRho_apply]; positivity
  nlinarith

/-- When `ζ₂ ^ 3 < ζ₁`, the geometric iteration budget `trialIters K₀ ζ₁ t` eventually dominates
any cubic polynomial in `trialRho ρ₀ ζ₂ t`. -/
theorem eventually_cubic_le_trialIters {ρ₀ ζ₁ ζ₂ C₀ A₁ A₀ B₁ B₀ : ℝ} {K₀ : ℕ}
    (hρ₀ : 0 < ρ₀) (hζ₂ : 1 < ζ₂) (hK₀ : 1 ≤ K₀) (hζ : ζ₂ ^ 3 < ζ₁)
    (hC₀ : 0 ≤ C₀) (hA₁ : 0 ≤ A₁) (hA₀ : 0 ≤ A₀) (hB₁ : 0 ≤ B₁) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ t in atTop,
      C₀ * (A₁ * trialRho ρ₀ ζ₂ t + A₀) ^ 2 * (B₁ * trialRho ρ₀ ζ₂ t + B₀) ≤
        (trialIters K₀ ζ₁ t : ℝ) := by
  refine (eventually_pow_mul_le_trialIters (d := 3) hζ₂ hK₀ hζ
    (C₀ * (A₁ * ρ₀ + A₀) ^ 2 * (B₁ * ρ₀ + B₀))).mono fun t ht ↦ le_trans ?_ ht
  have hB : B₁ * trialRho ρ₀ ζ₂ t + B₀ ≤ (B₁ * ρ₀ + B₀) * ζ₂ ^ t := by
    rw [trialRho_apply]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hζ₂.le : (1 : ℝ) ≤ ζ₂ ^ t) hB₀]
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left
    (trialRho_lin_sq_le hρ₀ hζ₂ hA₁ hA₀ t) hC₀) hB (by rw [trialRho_apply]; positivity)
    (by positivity)
  have heq : C₀ * ((A₁ * ρ₀ + A₀) * ζ₂ ^ t) ^ 2 * ((B₁ * ρ₀ + B₀) * ζ₂ ^ t) =
      C₀ * (A₁ * ρ₀ + A₀) ^ 2 * (B₁ * ρ₀ + B₀) * (ζ₂ ^ 3) ^ t := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    calc _ = C₀ * (A₁ * ρ₀ + A₀) ^ 2 * (B₁ * ρ₀ + B₀) * (ζ₂ ^ (t * 2) * ζ₂ ^ t) := by ring
      _ = _ := by rw [← pow_add, show t * 2 + t = 3 * t by ring]
  linarith

/-- When `ζ₂ ^ 2 < ζ₁`, the geometric iteration budget `trialIters K₀ ζ₁ t` eventually dominates
any quadratic polynomial in `trialRho ρ₀ ζ₂ t`. -/
theorem eventually_quadratic_le_trialIters {ρ₀ ζ₁ ζ₂ C₀ A₁ A₀ B₀ : ℝ} {K₀ : ℕ}
    (hρ₀ : 0 < ρ₀) (hζ₂ : 1 < ζ₂) (hK₀ : 1 ≤ K₀) (hζ : ζ₂ ^ 2 < ζ₁)
    (hC₀ : 0 ≤ C₀) (hA₁ : 0 ≤ A₁) (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ t in atTop,
      C₀ * (A₁ * trialRho ρ₀ ζ₂ t + A₀) ^ 2 * B₀ ≤ (trialIters K₀ ζ₁ t : ℝ) := by
  refine (eventually_pow_mul_le_trialIters (d := 2) hζ₂ hK₀ hζ
    (C₀ * (A₁ * ρ₀ + A₀) ^ 2 * B₀)).mono fun t ht ↦ le_trans ?_ ht
  have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (trialRho_lin_sq_le hρ₀ hζ₂ hA₁ hA₀ t) hC₀) hB₀
  have heq : C₀ * ((A₁ * ρ₀ + A₀) * ζ₂ ^ t) ^ 2 * B₀ =
      C₀ * (A₁ * ρ₀ + A₀) ^ 2 * B₀ * (ζ₂ ^ 2) ^ t := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t 2]; ring
  linarith

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-- Outer backtracking iterate sequence for Algorithm 2 (`backtracking_alg`): trial `t` runs
Algorithm 1 (`IsILADMMSeq`) with penalty `trialRho ρ₀ ζ₂ t = ζ₂^t * ρ₀`, iteration budget
`trialIters K₀ ζ₁ t`, and `t`-dependent first-block proximal upper bound `βMax t`, warm-started
from the terminal iterate of trial `t - 1`. -/
structure IsBacktrackingSeq (ρ₀ ζ₁ ζ₂ β₀ θ₀ : ℝ) (βMax : ℕ → ℝ) (θMax α : ℝ) (K₀ : ℕ)
    (x : ℕ → ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → ℕ → EuclideanSpace ℝ (Fin p))
    (lam : ℕ → ℕ → EuclideanSpace ℝ (Fin m)) (β θ : ℕ → ℕ → ℝ) : Prop where
  /-- Positivity of the initial penalty parameter `ρ₀`. -/
  rho0_pos : 0 < ρ₀
  /-- Geometric growth factor `ζ₁ > 1` for the inner iteration budget `K_t`. -/
  zeta1_gt_one : 1 < ζ₁
  /-- Geometric growth factor `ζ₂ > 1` for the penalty parameter `ρ_t`. -/
  zeta2_gt_one : 1 < ζ₂
  /-- Positivity of the initial inner iteration budget `K₀ ≥ 1`. -/
  K0_pos : 1 ≤ K₀
  /-- Trial `t` runs Algorithm 1 (`IsILADMMSeq`) with penalty `ρ_t` and bound `βMax t`. -/
  inner_seq : ∀ t,
    P.IsILADMMSeq (trialRho ρ₀ ζ₂ t) β₀ θ₀ (βMax t) θMax α (x t) (y t) (lam t) (β t) (θ t)
  /-- Step 4 warm-start for `x`: trial `t + 1` starts at the terminal `x` of trial `t`. -/
  warm_x : ∀ t, x (t + 1) 0 = x t (trialIters K₀ ζ₁ t)
  /-- Step 4 warm-start for `y`: trial `t + 1` starts at the terminal `y` of trial `t`. -/
  warm_y : ∀ t, y (t + 1) 0 = y t (trialIters K₀ ζ₁ t)
  /-- Step 4 warm-start for `λ`: trial `t + 1` starts at the terminal `λ` of trial `t`. -/
  warm_lam : ∀ t, lam (t + 1) 0 = lam t (trialIters K₀ ζ₁ t)

private lemma iladmm_params_nonneg {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF MF : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF) :
    0 < ubarGamma β₀ θ₀ ∧ 0 ≤ Lh ∧ 0 ≤ MF ∧ 0 ≤ βMax ∧ 0 ≤ θMax ∧ 0 ≤ α :=
  ⟨ubarGamma_pos hseq.beta0_pos hseq.theta0_pos, hsmooth.Lh_pos.le,
    (norm_nonneg _).trans (hMF 0),
    hseq.beta0_pos.le.trans (le_trans (hseq.beta_bounds 0).1 (hseq.beta_bounds 0).2),
    hseq.theta0_pos.le.trans (le_trans (hseq.theta_bounds 0).1 (hseq.theta_bounds 0).2),
    hseq.alpha_pos.le⟩

private lemma backtracking_terminates_of_growth
    {ρ₀ ζ₁ ζ₂ β₀ θ₀ θMax α σ Lf Lh LF κ MF Lψ₁ Lψ₀ Bβ₁ Bβ₀ ε : ℝ} {K₀ : ℕ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {βMax PBar Lψ g : ℕ → ℝ}
    {x : ℕ → ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℕ → ℝ}
    (hbt : P.IsBacktrackingSeq ρ₀ ζ₁ ζ₂ β₀ θ₀ βMax θMax α K₀ x y lam β θ)
    (hε : 0 < ε)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hyS : ∀ t k, y t k ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ t k, -gradient P.h (y t k) - matrixCLM P.G.transpose (lam t (k + 1)) -
      θ t (k + 1) • (y t (k + 1) - y t k) ∈ NBar (y t (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    (hP_lb : ∀ t k, 1 ≤ k → PBar t ≤ P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t k) (y t k)
      (lam t k) (y t (k - 1)) (θ t k / 4))
    (hgap_le : ∀ t, P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t 1) (y t 1) (lam t 1)
      (y t 0) (θ t 1 / 4) - PBar t ≤ g t)
    (hf_diff : ∀ t k, ContDiffAt ℝ 1 P.f (x t k)) (hh_diff : ∀ t k, ContDiffAt ℝ 1 P.h (y t k))
    (hF_diff : ∀ t k, ContDiffAt ℝ 1 P.F (x t k)) (hMF : ∀ t k, ‖fderiv ℝ P.F (x t k)‖ ≤ MF)
    (hLψ_nn : ∀ t, 0 ≤ Lψ t) (hLψ_le : ∀ t, Lψ t ≤ Lψ₁ * trialRho ρ₀ ζ₂ t + Lψ₀)
    (hβMax_le : ∀ t, βMax t ≤ Bβ₁ * trialRho ρ₀ ζ₂ t + Bβ₀)
    (hψ_lip : ∀ t k, ‖P.gradXPsiRho (trialRho ρ₀ ζ₂ t) (x t (k + 1)) (y t (k + 1)) (lam t (k + 1))
      - P.gradXPsiRho (trialRho ρ₀ ζ₂ t) (x t k) (y t k) (lam t k)‖ ≤
      Lψ t * ‖pdMk (x t (k + 1)) (y t (k + 1)) (lam t (k + 1)) - pdMk (x t k) (y t k) (lam t k)‖)
    (hev_iters : ∀ᶠ t in atTop,
      (16 * (1 + 2 * (θMax + max Lh κ) / σ) ^ 2 / (ubarGamma β₀ θ₀ * ε ^ 2)) *
        ((Lψ₁ + MF ^ 2 + Bβ₁) * trialRho ρ₀ ζ₂ t +
          (Lψ₀ + Bβ₀ + α + Lh + θMax + ‖matrixCLM P.G‖ + ρ₀⁻¹)) ^ 2 * g t ≤
        (trialIters K₀ ζ₁ t : ℝ)) :
    ∃ t : ℕ, ∃ kStar ∈ Set.Icc 1 (trialIters K₀ ζ₁ t),
      P.IsEpsKKTPoint ε (x t (kStar + 1)) (y t (kStar + 1)) := by
  have hρ₀ := hbt.rho0_pos
  have hζ₂ := hbt.zeta2_gt_one
  rcases P.iladmm_params_nonneg (hbt.inner_seq 0) hsmooth (hMF 0) with ⟨_, _, _, _, _, _⟩
  obtain ⟨t, ht_rho, ht_iters⟩ := (((trialRho_tendsto_atTop hρ₀ hζ₂).eventually_ge_atTop
    (rhoThreshold θMax Lh κ θ₀ σ)).and hev_iters).exists
  have hinv_le : (trialRho ρ₀ ζ₂ t)⁻¹ ≤ ρ₀⁻¹ := inv_anti₀ hρ₀
    (by rw [trialRho_apply]; exact le_mul_of_one_le_left hρ₀.le (one_le_pow₀ hζ₂.le))
  let c := P.subdiffBoundConst (Lψ t) (βMax t) α (trialRho ρ₀ ζ₂ t) MF Lh θMax
  have hc_nn : 0 ≤ c := by
    have hLψt := hLψ_nn t
    have hρt := (hbt.inner_seq t).rho_pos.le
    have hβt := (hbt.inner_seq t).beta0_pos.le.trans
      (le_trans ((hbt.inner_seq t).beta_bounds 0).1 ((hbt.inner_seq t).beta_bounds 0).2)
    dsimp only [c]; rw [subdiffBoundConst_def]; positivity
  have hc_sq : c ^ 2 ≤ ((Lψ₁ + MF ^ 2 + Bβ₁) * trialRho ρ₀ ζ₂ t +
      (Lψ₀ + Bβ₀ + α + Lh + θMax + ‖matrixCLM P.G‖ + ρ₀⁻¹)) ^ 2 := by
    have hle : c ≤ (Lψ₁ + MF ^ 2 + Bβ₁) * trialRho ρ₀ ζ₂ t +
        (Lψ₀ + Bβ₀ + α + Lh + θMax + ‖matrixCLM P.G‖ + ρ₀⁻¹) := by
      dsimp only [c]; rw [subdiffBoundConst_def]; linarith [hLψ_le t, hβMax_le t]
    nlinarith
  have hgap_nn : 0 ≤ P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t 1) (y t 1) (lam t 1)
      (y t 0) (θ t 1 / 4) - PBar t := by
    have h1 := hP_lb t 1 le_rfl; simp only [Nat.sub_self] at h1; linarith
  let C₀ := 16 * (1 + 2 * (θMax + max Lh κ) / σ) ^ 2 / (ubarGamma β₀ θ₀ * ε ^ 2)
  have hbound : 16 * c ^ 2 * (1 + 2 * (θMax + max Lh κ) / σ) ^ 2 *
      ((P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t 1) (y t 1) (lam t 1) (y t 0)
        (θ t 1 / 4) - PBar t) / (ubarGamma β₀ θ₀ * ε ^ 2)) ≤ (trialIters K₀ ζ₁ t : ℝ) := by
    have hmul := (mul_le_mul (mul_le_mul_of_nonneg_left hc_sq (by positivity))
      (hgap_le t) hgap_nn (by positivity)).trans ht_iters
    have heq : 16 * c ^ 2 * (1 + 2 * (θMax + max Lh κ) / σ) ^ 2 *
        ((P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t 1) (y t 1) (lam t 1) (y t 0)
          (θ t 1 / 4) - PBar t) / (ubarGamma β₀ θ₀ * ε ^ 2)) =
        C₀ * c ^ 2 * (P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t 1) (y t 1) (lam t 1) (y t 0)
          (θ t 1 / 4) - PBar t) := by dsimp only [C₀]; ring
    linarith
  obtain ⟨kStar, hkStar, heps⟩ := P.exists_isEpsKKTPoint_of_iter (hbt.inner_seq t) hsmooth (hyS t)
    hlips (hNBar_mem t) htrans ht_rho (hP_lb t) (hf_diff t) (hh_diff t) (hF_diff t) (hMF t)
    (hψ_lip t) hε (trialIters K₀ ζ₁ t) (by rw [trialIters_apply]; exact le_max_left _ _) hbound
  exact ⟨t, kStar, hkStar, heps⟩

/-- Finite termination of the outer geometric penalty backtracking algorithm when `ζ₁ > ζ₂³`,
`Lψ(ρ) = O(ρ)`, `βMax(ρ) = O(ρ)`, and the Lyapunov gap `P₁(ρ) - PBar(ρ) = O(ρ)` grows at most
linearly in `ρ`. (The threshold `ζ₁ > ζ₂³` repairs Algorithm 2's stated `ζ₁, ζ₂ > 1`.) -/
theorem backtracking_terminates_of_cubic_growth
    {ρ₀ ζ₁ ζ₂ β₀ θ₀ θMax α σ Lf Lh LF κ MF Lψ₁ Lψ₀ Bβ₁ Bβ₀ B₁ B₀ ε : ℝ} {K₀ : ℕ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {βMax PBar Lψ : ℕ → ℝ}
    {x : ℕ → ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℕ → ℝ}
    (hbt : P.IsBacktrackingSeq ρ₀ ζ₁ ζ₂ β₀ θ₀ βMax θMax α K₀ x y lam β θ)
    (hζ : ζ₂ ^ 3 < ζ₁) (hε : 0 < ε)
    (hLψ₁ : 0 ≤ Lψ₁) (hLψ₀ : 0 ≤ Lψ₀) (hBβ₁ : 0 ≤ Bβ₁) (hBβ₀ : 0 ≤ Bβ₀)
    (hB₁ : 0 ≤ B₁) (hB₀ : 0 ≤ B₀)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hyS : ∀ t k, y t k ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ t k, -gradient P.h (y t k) - matrixCLM P.G.transpose (lam t (k + 1)) -
      θ t (k + 1) • (y t (k + 1) - y t k) ∈ NBar (y t (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    (hP_lb : ∀ t k, 1 ≤ k →
      PBar t ≤ P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t k) (y t k) (lam t k)
        (y t (k - 1)) (θ t k / 4))
    (hgap_le : ∀ t, P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t 1) (y t 1) (lam t 1)
      (y t 0) (θ t 1 / 4) - PBar t ≤ B₁ * trialRho ρ₀ ζ₂ t + B₀)
    (hf_diff : ∀ t k, ContDiffAt ℝ 1 P.f (x t k)) (hh_diff : ∀ t k, ContDiffAt ℝ 1 P.h (y t k))
    (hF_diff : ∀ t k, ContDiffAt ℝ 1 P.F (x t k)) (hMF : ∀ t k, ‖fderiv ℝ P.F (x t k)‖ ≤ MF)
    (hLψ_nn : ∀ t, 0 ≤ Lψ t) (hLψ_le : ∀ t, Lψ t ≤ Lψ₁ * trialRho ρ₀ ζ₂ t + Lψ₀)
    (hβMax_le : ∀ t, βMax t ≤ Bβ₁ * trialRho ρ₀ ζ₂ t + Bβ₀)
    (hψ_lip : ∀ t k,
      ‖P.gradXPsiRho (trialRho ρ₀ ζ₂ t) (x t (k + 1)) (y t (k + 1)) (lam t (k + 1)) -
        P.gradXPsiRho (trialRho ρ₀ ζ₂ t) (x t k) (y t k) (lam t k)‖ ≤
      Lψ t * ‖pdMk (x t (k + 1)) (y t (k + 1)) (lam t (k + 1)) -
        pdMk (x t k) (y t k) (lam t k)‖) :
    ∃ t : ℕ, ∃ kStar ∈ Set.Icc 1 (trialIters K₀ ζ₁ t),
      P.IsEpsKKTPoint ε (x t (kStar + 1)) (y t (kStar + 1)) := by
  have hρ₀ := hbt.rho0_pos
  rcases P.iladmm_params_nonneg (hbt.inner_seq 0) hsmooth (hMF 0) with ⟨_, _, _, _, _, _⟩
  exact P.backtracking_terminates_of_growth hbt hε hsmooth hyS hlips hNBar_mem htrans
    hP_lb hgap_le hf_diff hh_diff hF_diff hMF hLψ_nn hLψ_le hβMax_le hψ_lip
    (eventually_cubic_le_trialIters hρ₀ hbt.zeta2_gt_one hbt.K0_pos hζ
      (by positivity) (by positivity) (by positivity) hB₁ hB₀)

/-- Finite termination of the outer geometric penalty backtracking algorithm when `ζ₁ > ζ₂²`,
`Lψ(ρ) = O(ρ)`, `βMax(ρ) = O(ρ)`, and the Lyapunov gap `P₁(ρ) - PBar(ρ) ≤ B₀` is uniformly
bounded in `ρ`. (The threshold `ζ₁ > ζ₂²` repairs Algorithm 2's stated `ζ₁, ζ₂ > 1`.) -/
theorem backtracking_terminates_of_bounded_lyapunov_gap
    {ρ₀ ζ₁ ζ₂ β₀ θ₀ θMax α σ Lf Lh LF κ MF Lψ₁ Lψ₀ Bβ₁ Bβ₀ B₀ ε : ℝ} {K₀ : ℕ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {βMax PBar Lψ : ℕ → ℝ}
    {x : ℕ → ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℕ → ℝ}
    (hbt : P.IsBacktrackingSeq ρ₀ ζ₁ ζ₂ β₀ θ₀ βMax θMax α K₀ x y lam β θ)
    (hζ : ζ₂ ^ 2 < ζ₁) (hε : 0 < ε)
    (hLψ₁ : 0 ≤ Lψ₁) (hLψ₀ : 0 ≤ Lψ₀) (hBβ₁ : 0 ≤ Bβ₁) (hBβ₀ : 0 ≤ Bβ₀) (hB₀ : 0 ≤ B₀)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hyS : ∀ t k, y t k ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ t k, -gradient P.h (y t k) - matrixCLM P.G.transpose (lam t (k + 1)) -
      θ t (k + 1) • (y t (k + 1) - y t k) ∈ NBar (y t (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    (hP_lb : ∀ t k, 1 ≤ k →
      PBar t ≤ P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t k) (y t k) (lam t k)
        (y t (k - 1)) (θ t k / 4))
    (hgap_le : ∀ t, P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t 1) (y t 1) (lam t 1)
      (y t 0) (θ t 1 / 4) - PBar t ≤ B₀)
    (hf_diff : ∀ t k, ContDiffAt ℝ 1 P.f (x t k)) (hh_diff : ∀ t k, ContDiffAt ℝ 1 P.h (y t k))
    (hF_diff : ∀ t k, ContDiffAt ℝ 1 P.F (x t k)) (hMF : ∀ t k, ‖fderiv ℝ P.F (x t k)‖ ≤ MF)
    (hLψ_nn : ∀ t, 0 ≤ Lψ t) (hLψ_le : ∀ t, Lψ t ≤ Lψ₁ * trialRho ρ₀ ζ₂ t + Lψ₀)
    (hβMax_le : ∀ t, βMax t ≤ Bβ₁ * trialRho ρ₀ ζ₂ t + Bβ₀)
    (hψ_lip : ∀ t k,
      ‖P.gradXPsiRho (trialRho ρ₀ ζ₂ t) (x t (k + 1)) (y t (k + 1)) (lam t (k + 1)) -
        P.gradXPsiRho (trialRho ρ₀ ζ₂ t) (x t k) (y t k) (lam t k)‖ ≤
      Lψ t * ‖pdMk (x t (k + 1)) (y t (k + 1)) (lam t (k + 1)) -
        pdMk (x t k) (y t k) (lam t k)‖) :
    ∃ t : ℕ, ∃ kStar ∈ Set.Icc 1 (trialIters K₀ ζ₁ t),
      P.IsEpsKKTPoint ε (x t (kStar + 1)) (y t (kStar + 1)) := by
  have hρ₀ := hbt.rho0_pos
  rcases P.iladmm_params_nonneg (hbt.inner_seq 0) hsmooth (hMF 0) with ⟨_, _, _, _, _, _⟩
  exact P.backtracking_terminates_of_growth hbt hε hsmooth hyS hlips hNBar_mem htrans
    hP_lb hgap_le hf_diff hh_diff hF_diff hMF hLψ_nn hLψ_le hβMax_le hψ_lip
    (eventually_quadratic_le_trialIters hρ₀ hbt.zeta2_gt_one hbt.K0_pos hζ
      (by positivity) (by positivity) (by positivity) hB₀)

private lemma norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Cx : Set (EuclideanSpace ℝ (Fin n))} {x x' : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : 0 ≤ L) (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (x' - x) ∈ Cx)
    (hdiff : ∀ z ∈ Cx, DifferentiableAt ℝ F z)
    (hlip : ∀ y ∈ Cx, ∀ z ∈ Cx, ‖fderiv ℝ F y - fderiv ℝ F z‖ ≤ L * ‖y - z‖) :
    ‖F x' - F x - fderiv ℝ F x (x' - x)‖ ≤ L / 2 * ‖x' - x‖ ^ 2 := by
  set r := F x' - F x - fderiv ℝ F x (x' - x)
  by_cases hr : r = 0
  · rw [hr, norm_zero]; positivity
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr
    let u : EuclideanSpace ℝ (Fin m) := ‖r‖⁻¹ • r
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hu_r : ⟪u, r⟫ = ‖r‖ := by
      simp only [u, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hr_pos.ne']
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪u, F z⟫
    have hφ_fd : ∀ z ∈ Cx, HasFDerivAt φ ((innerSL ℝ u).comp (fderiv ℝ F z)) z :=
      fun z hz ↦ (innerSL ℝ u).hasFDerivAt.comp z (hdiff z hz).hasFDerivAt
    have hφ_lip : ∀ y ∈ Cx, ∀ z ∈ Cx, ‖fderiv ℝ φ y - fderiv ℝ φ z‖ ≤ L * ‖y - z‖ :=
      fun y hy z hz ↦ by
        rw [(hφ_fd y hy).fderiv, (hφ_fd z hz).fderiv, ← ContinuousLinearMap.comp_sub]
        refine ((innerSL ℝ u).opNorm_comp_le _).trans ?_
        have hnu : ‖innerSL ℝ u‖ = 1 := by
          rw [show innerSL ℝ u = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u from rfl,
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).norm_map]
          exact hu_norm
        rw [hnu, one_mul]; exact hlip y hy z hz
    have hrem := Optimization.abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment zero_le_one hseg
      (fun z hz ↦ (hφ_fd z hz).differentiableAt) hφ_lip
    have hxCx : x ∈ Cx := by simpa using hseg 0 (Set.left_mem_Icc.mpr zero_le_one)
    have hval : φ (x + (1 : ℝ) • (x' - x)) - φ x - 1 * fderiv ℝ φ x (x' - x) = ‖r‖ := by
      rw [one_smul, add_sub_cancel, one_mul, (hφ_fd x hxCx).fderiv]
      simp only [φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [← inner_sub_right, ← inner_sub_right]
      exact hu_r
    rw [hval, one_pow, mul_one] at hrem
    exact (abs_le.1 hrem).2

private lemma psiRho_sub_linearizePsi_eq (ρ : ℝ) (x x' : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    P.psiRho ρ x' y lam - P.linearizePsi ρ x' y lam x =
      (P.f x' - linearizeScalar P.f x' x) +
        ⟪lam + ρ • P.residual x y, P.F x' - linearizeMap P.F x' x⟫ +
        ρ / 2 * ‖P.F x' - P.F x‖ ^ 2 := by
  rw [linearizePsi_def, psiRho_def, psiRho_def, gradXPsiRho_def, linearizeScalar_def,
    linearizeMap_def]
  set r := P.residual x y
  set dF := P.F x' - P.F x
  set df := fderiv ℝ P.F x (x' - x)
  have hr' : P.residual x' y = r + dF := by
    simp only [r, dF, residual_def]; abel
  have hnorm : ‖P.residual x' y‖ ^ 2 = ‖r‖ ^ 2 + 2 * ⟪r, dF⟫ + ‖dF‖ ^ 2 := by
    rw [hr', norm_add_sq_real]
  have hin_lam : ⟪lam, P.residual x' y⟫ = ⟪lam, r⟫ + ⟪lam, dF⟫ := by
    rw [hr', inner_add_right]
  have hin_grad : ⟪gradient P.f x + (fderiv ℝ P.F x).adjoint (lam + ρ • r), x' - x⟫ =
      ⟪gradient P.f x, x' - x⟫ + ⟪lam + ρ • r, df⟫ := by
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left]
  have hin_lin : ⟪lam + ρ • r, P.F x' - (P.F x + df)⟫ =
      ⟪lam, dF⟫ + ρ * ⟪r, dF⟫ - ⟪lam + ρ • r, df⟫ := by
    rw [show P.F x' - (P.F x + df) = dF - df by dsimp [dF]; abel, inner_sub_right,
      inner_add_left, inner_smul_left, conj_trivial]
  rw [hnorm, hin_lam, hin_grad, hin_lin]
  ring

private lemma hasFDerivAt_half_norm_sq_sub_bt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (y₀ y : E) :
    HasFDerivAt (fun y' : E ↦ c / 2 * ‖y' - y₀‖ ^ 2) (innerSL ℝ (c • (y - y₀))) y := by
  have h1 : HasFDerivAt (fun y' : E ↦ ‖y' - y₀‖ ^ 2) ((2 : ℕ) • innerSL ℝ (y - y₀)) y := by
    simpa [Function.comp_def] using (hasStrictFDerivAt_norm_sq (y - y₀)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const y₀)
  convert h1.const_mul (c / 2) using 1; ext v; simp [Nat.cast_ofNat]; ring

private lemma step4_subdiff_g_mem {ρ β₀ θ₀ βMax θMax α : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ) (k : ℕ) :
    ∃ s : EuclideanSpace ℝ (Fin n),
      s - (P.gradXPsiRho ρ (x k) (y k) (lam k) + β (k + 1) • (x (k + 1) - x k) +
          ρ • (fderiv ℝ P.F (x k)).adjoint (fderiv ℝ P.F (x k) (x (k + 1) - x k))) ∈
        VariationalAnalysis.innerLimitingSubdiff P.g (x (k + 1)) ∧
      ‖s‖ ≤ α * ‖x (k + 1) - x k‖ := by
  obtain ⟨s, hs_mem, hs_bd⟩ := hseq.step4_inexact k
  let xk := x k; let yk := y k; let lk := lam k; let x1 := x (k + 1); let βv := β (k + 1)
  let A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x' ↦ P.residual xk yk + fderiv ℝ P.F xk (x' - xk)
  have hA_eq : ∀ x', linearizeMap P.F x' xk + matrixCLM P.G yk = A x' := fun x' ↦ by
    simp only [A, linearizeMap_def, residual_def]; abel
  have hA_c1 : ContDiff ℝ 1 A :=
    contDiff_const.add ((fderiv ℝ P.F xk).contDiff.comp (contDiff_id.sub contDiff_const))
  have hlin_f : ContDiff ℝ 1 (fun x' ↦ linearizeScalar P.f x' xk) := by
    simp_rw [linearizeScalar_def]
    exact contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦
    linearizeScalar P.f x' xk + linearizeScalar P.h yk yk +
      ⟪lk, linearizeMap P.F x' xk + matrixCLM P.G yk⟫ +
      ρ / 2 * ‖linearizeMap P.F x' xk + matrixCLM P.G yk‖ ^ 2 + βv / 2 * ‖x' - xk‖ ^ 2
  have hq_eq : q = fun x' ↦ linearizeScalar P.f x' xk + linearizeScalar P.h yk yk +
      ⟪lk, A x'⟫ + ρ / 2 * ‖A x'‖ ^ 2 + βv / 2 * ‖x' - xk‖ ^ 2 := by
    ext x'; simp only [q, hA_eq]
  have hq_c1 : ContDiffAt ℝ 1 q x1 := by
    rw [hq_eq]
    exact ((((hlin_f.add contDiff_const).add (contDiff_const.inner ℝ hA_c1)).add
      (contDiff_const.mul (hA_c1.norm_sq ℝ))).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).contDiffAt
  have hA_fd : HasFDerivAt A (fderiv ℝ P.F xk) x1 :=
    ((hasFDerivAt_const (P.residual xk yk) x1).fun_add
      ((fderiv ℝ P.F xk).hasFDerivAt.comp x1 ((hasFDerivAt_id x1).sub_const xk))).congr_fderiv
      (by ext v; simp)
  have hf_fd :
      HasFDerivAt (fun x' ↦ linearizeScalar P.f x' xk) (innerSL ℝ (gradient P.f xk)) x1 := by
    have h1 := (hasFDerivAt_const (P.f xk) x1).fun_add
      ((innerSL ℝ (gradient P.f xk)).hasFDerivAt.comp x1 ((hasFDerivAt_id x1).sub_const xk))
    convert h1 using 1 <;> [ext x'; ext v] <;> simp [linearizeScalar_def]
  have hq_fd : HasFDerivAt q (innerSL ℝ (P.gradXPsiRho ρ xk yk lk + βv • (x1 - xk) +
      ρ • (fderiv ℝ P.F xk).adjoint (fderiv ℝ P.F xk (x1 - xk)))) x1 := by
    rw [hq_eq]
    have htot := (((hf_fd.fun_add (hasFDerivAt_const (linearizeScalar P.h yk yk) x1)).fun_add
      ((innerSL ℝ lk).hasFDerivAt.comp x1 hA_fd)).fun_add
      (((hasStrictFDerivAt_norm_sq (A x1)).hasFDerivAt.comp x1 hA_fd).const_mul (ρ / 2))).fun_add
      (hasFDerivAt_half_norm_sq_sub_bt βv xk x1)
    convert htot using 1
    · rfl
    · ext v
      simp only [add_apply, zero_apply, ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul,
        Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul, gradXPsiRho_def, inner_add_left,
        inner_smul_left, conj_trivial, ContinuousLinearMap.adjoint_inner_left]
      rw [show A x1 = P.residual xk yk + fderiv ℝ P.F xk (x1 - xk) from rfl, inner_add_left]
      ring
  have hfun4 : (fun x' : EuclideanSpace ℝ (Fin n) ↦
      P.linAugLag ρ x' yk lk xk yk + ((βv / 2 * ‖x' - xk‖ ^ 2 : ℝ) : EReal)) =
      fun x' ↦ P.g x' + (q x' : EReal) := by
    ext x'; simp only [q, linAugLag_def, add_assoc, ← EReal.coe_add]
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hfun4,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq_c1, hq_fd.fderiv,
    ← map_sub, ← VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hs_mem
  exact ⟨s, hs_mem, hs_bd⟩

private lemma lyapunovReal_warm_start_le {ρ₀ ζ₁ ζ₂ β₀ θ₀ θMax α B' : ℝ} {K₀ : ℕ}
    {βMax : ℕ → ℝ} {x : ℕ → ℕ → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → ℕ → EuclideanSpace ℝ (Fin p)} {lam : ℕ → ℕ → EuclideanSpace ℝ (Fin m)}
    {β θ : ℕ → ℕ → ℝ}
    (hbt : P.IsBacktrackingSeq ρ₀ ζ₁ ζ₂ β₀ θ₀ βMax θMax α K₀ x y lam β θ)
    (hB : 0 ≤ B') (hlam : ∀ t k, ‖lam t k‖ ≤ B') (t : ℕ) :
    P.lyapunovReal (trialRho ρ₀ ζ₂ (t + 1)) (x (t + 1) 1) (y (t + 1) 1) (lam (t + 1) 1)
        (y (t + 1) 0) (θ (t + 1) 1 / 4) ≤
      P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t (trialIters K₀ ζ₁ t)) (y t (trialIters K₀ ζ₁ t))
          (lam t (trialIters K₀ ζ₁ t)) (y t (trialIters K₀ ζ₁ t - 1))
          (θ t (trialIters K₀ ζ₁ t) / 4) +
        2 * (ζ₂ - 1 + 2 / ζ₂) * B' ^ 2 / trialRho ρ₀ ζ₂ t := by
  let K := trialIters K₀ ζ₁ t
  have hK : 1 ≤ K := by dsimp only [K]; rw [trialIters_apply]; exact le_max_left _ _
  have hρt : 0 < trialRho ρ₀ ζ₂ t := (hbt.inner_seq t).rho_pos
  have hρt1 : 0 < trialRho ρ₀ ζ₂ (t + 1) := (hbt.inner_seq (t + 1)).rho_pos
  have hζ₂ := hbt.zeta2_gt_one
  have hρ_succ : trialRho ρ₀ ζ₂ (t + 1) = ζ₂ * trialRho ρ₀ ζ₂ t := by
    rw [trialRho_apply, trialRho_apply, pow_succ']; ring
  have hdx0 : P.augLagReal (trialRho ρ₀ ζ₂ (t + 1)) (x (t + 1) 1) (y (t + 1) 0)
        (lam (t + 1) 0) ≤
      P.augLagReal (trialRho ρ₀ ζ₂ (t + 1)) (x (t + 1) 0) (y (t + 1) 0) (lam (t + 1) 0) := by
    have h := P.augLagReal_descent_x (hbt.inner_seq (t + 1)) 0
    have hβ1 : 0 ≤ β (t + 1) 1 :=
      (hbt.inner_seq (t + 1)).beta0_pos.le.trans ((hbt.inner_seq (t + 1)).beta_bounds 0).1
    have hnn : 0 ≤ β (t + 1) 1 / 2 * ‖x (t + 1) 1 - x (t + 1) 0‖ ^ 2 := by positivity
    linarith
  have hdy0 := P.augLagReal_descent_y (hbt.inner_seq (t + 1)) 0
  have hstep6_next := (hbt.inner_seq (t + 1)).step6_dual 0
  have haug_lam : P.augLagReal (trialRho ρ₀ ζ₂ (t + 1)) (x (t + 1) 1) (y (t + 1) 1)
        (lam (t + 1) 1) =
      P.augLagReal (trialRho ρ₀ ζ₂ (t + 1)) (x (t + 1) 1) (y (t + 1) 1) (lam (t + 1) 0) +
        (1 / trialRho ρ₀ ζ₂ (t + 1)) * ‖lam (t + 1) 1 - lam (t + 1) 0‖ ^ 2 := by
    rw [augLagReal_def, augLagReal_def, psiRho_def, psiRho_def]
    have hres_eq : P.residual (x (t + 1) 1) (y (t + 1) 1) =
        (trialRho ρ₀ ζ₂ (t + 1))⁻¹ • (lam (t + 1) 1 - lam (t + 1) 0) := by
      rw [hstep6_next, add_sub_cancel_left, inv_smul_smul₀ hρt1.ne']
    have hin : ⟪lam (t + 1) 1, P.residual (x (t + 1) 1) (y (t + 1) 1)⟫ =
        ⟪lam (t + 1) 0, P.residual (x (t + 1) 1) (y (t + 1) 1)⟫ +
        (1 / trialRho ρ₀ ζ₂ (t + 1)) * ‖lam (t + 1) 1 - lam (t + 1) 0‖ ^ 2 := by
      calc ⟪lam (t + 1) 1, P.residual (x (t + 1) 1) (y (t + 1) 1)⟫
          = ⟪lam (t + 1) 0 + (lam (t + 1) 1 - lam (t + 1) 0),
              P.residual (x (t + 1) 1) (y (t + 1) 1)⟫ := by rw [add_sub_cancel]
        _ = ⟪lam (t + 1) 0, P.residual (x (t + 1) 1) (y (t + 1) 1)⟫ +
            ⟪lam (t + 1) 1 - lam (t + 1) 0, P.residual (x (t + 1) 1) (y (t + 1) 1)⟫ :=
              inner_add_left _ _ _
        _ = ⟪lam (t + 1) 0, P.residual (x (t + 1) 1) (y (t + 1) 1)⟫ +
            ⟪lam (t + 1) 1 - lam (t + 1) 0,
              (trialRho ρ₀ ζ₂ (t + 1))⁻¹ • (lam (t + 1) 1 - lam (t + 1) 0)⟫ := by
              conv_lhs => rhs; rw [hres_eq]
        _ = _ := by rw [inner_smul_right, real_inner_self_eq_norm_sq, one_div]
    linarith
  have hdlam1_bd : ‖lam (t + 1) 1 - lam (t + 1) 0‖ ^ 2 ≤ (2 * B') ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (lam (t + 1) 1 - lam (t + 1) 0)])
      ((norm_sub_le _ _).trans (by linarith [hlam (t + 1) 1, hlam (t + 1) 0]))
  have hterm_lam : (1 / trialRho ρ₀ ζ₂ (t + 1)) * ‖lam (t + 1) 1 - lam (t + 1) 0‖ ^ 2 ≤
      4 * B' ^ 2 / (ζ₂ * trialRho ρ₀ ζ₂ t) := by
    calc (1 / trialRho ρ₀ ζ₂ (t + 1)) * ‖lam (t + 1) 1 - lam (t + 1) 0‖ ^ 2
        ≤ (1 / trialRho ρ₀ ζ₂ (t + 1)) * (2 * B') ^ 2 :=
          mul_le_mul_of_nonneg_left hdlam1_bd (by positivity)
      _ = 4 * B' ^ 2 / (ζ₂ * trialRho ρ₀ ζ₂ t) := by rw [hρ_succ]; ring
  have hstep6_prev := (hbt.inner_seq t).step6_dual (K - 1)
  rw [Nat.sub_add_cancel hK] at hstep6_prev
  have hres_prev : P.residual (x t K) (y t K) =
      (trialRho ρ₀ ζ₂ t)⁻¹ • (lam t K - lam t (K - 1)) := by
    rw [hstep6_prev, add_sub_cancel_left, inv_smul_smul₀ hρt.ne']
  have hres_prev_sq : ‖P.residual (x t K) (y t K)‖ ^ 2 ≤ (2 * B') ^ 2 / trialRho ρ₀ ζ₂ t ^ 2 := by
    have hnorm : ‖P.residual (x t K) (y t K)‖ =
        (trialRho ρ₀ ζ₂ t)⁻¹ * ‖lam t K - lam t (K - 1)‖ := by
      rw [hres_prev, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρt.le)]
    have hbd : ‖lam t K - lam t (K - 1)‖ ≤ 2 * B' :=
      (norm_sub_le _ _).trans (by linarith [hlam t K, hlam t (K - 1)])
    rw [hnorm, mul_pow, inv_pow, div_eq_mul_inv, mul_comm ((2 * B') ^ 2)]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (lam t K - lam t (K - 1))])
      hbd) (by positivity)
  have haug_rho : P.augLagReal (trialRho ρ₀ ζ₂ (t + 1)) (x (t + 1) 0) (y (t + 1) 0)
        (lam (t + 1) 0) ≤
      P.augLagReal (trialRho ρ₀ ζ₂ t) (x t K) (y t K) (lam t K) +
        2 * (ζ₂ - 1) * B' ^ 2 / trialRho ρ₀ ζ₂ t := by
    rw [hbt.warm_x t, hbt.warm_y t, hbt.warm_lam t, augLagReal_def, augLagReal_def, psiRho_def,
      psiRho_def]
    have hdiff : ((trialRho ρ₀ ζ₂ (t + 1) - trialRho ρ₀ ζ₂ t) / 2) *
        ‖P.residual (x t K) (y t K)‖ ^ 2 ≤ 2 * (ζ₂ - 1) * B' ^ 2 / trialRho ρ₀ ζ₂ t := by
      have hpos_d : 0 ≤ (trialRho ρ₀ ζ₂ (t + 1) - trialRho ρ₀ ζ₂ t) / 2 := by
        rw [hρ_succ]; nlinarith
      calc ((trialRho ρ₀ ζ₂ (t + 1) - trialRho ρ₀ ζ₂ t) / 2) * ‖P.residual (x t K) (y t K)‖ ^ 2
          ≤ ((trialRho ρ₀ ζ₂ (t + 1) - trialRho ρ₀ ζ₂ t) / 2) *
              ((2 * B') ^ 2 / trialRho ρ₀ ζ₂ t ^ 2) :=
            mul_le_mul_of_nonneg_left hres_prev_sq hpos_d
        _ = 2 * (ζ₂ - 1) * B' ^ 2 / trialRho ρ₀ ζ₂ t := by
            rw [hρ_succ]; field_simp [hρt.ne']
    linarith
  have hθ1_nn : 0 ≤ θ (t + 1) 1 :=
    (hbt.inner_seq (t + 1)).theta0_pos.le.trans ((hbt.inner_seq (t + 1)).theta_bounds 0).1
  have hθK_nn : 0 ≤ θ t K := by
    have h := ((hbt.inner_seq t).theta_bounds (K - 1)).1
    rw [Nat.sub_add_cancel hK] at h
    exact (hbt.inner_seq t).theta0_pos.le.trans h
  have hquad1 : 0 ≤ θ (t + 1) 1 / 8 * ‖y (t + 1) 1 - y (t + 1) 0‖ ^ 2 := by positivity
  have hquadK : 0 ≤ θ t K / 4 / 2 * ‖y t K - y t (K - 1)‖ ^ 2 := by positivity
  have hconst_eq : 4 * B' ^ 2 / (ζ₂ * trialRho ρ₀ ζ₂ t) +
      2 * (ζ₂ - 1) * B' ^ 2 / trialRho ρ₀ ζ₂ t =
      2 * (ζ₂ - 1 + 2 / ζ₂) * B' ^ 2 / trialRho ρ₀ ζ₂ t := by
    field_simp [hρt.ne', (zero_lt_one.trans hζ₂).ne']; ring
  rw [lyapunovReal_def, lyapunovReal_def]
  linarith

private lemma d_sum_tendsto_zero {D E : ℕ → ℝ} {ρ₀ ζ₂ C : ℝ} {T₀ : ℕ}
    (hρ₀ : 0 < ρ₀) (hζ₂ : 1 < ζ₂) (hC : 0 ≤ C) (hD_nn : ∀ t, T₀ ≤ t → 0 ≤ D t)
    (hE_nn : ∀ t, T₀ ≤ t → 0 ≤ E t)
    (hstep : ∀ t, T₀ ≤ t → D t ≤ E t - E (t + 1) + C / trialRho ρ₀ ζ₂ t) :
    Tendsto D atTop (𝓝 0) := by
  have hζ₂_pos : 0 < ζ₂ := zero_lt_one.trans hζ₂
  have hsumm : Summable (fun j : ℕ ↦ C / trialRho ρ₀ ζ₂ (T₀ + j)) := by
    have heq : (fun j : ℕ ↦ C / trialRho ρ₀ ζ₂ (T₀ + j)) =
        fun j ↦ (C / (ζ₂ ^ T₀ * ρ₀)) * (ζ₂⁻¹) ^ j := by
      ext j; rw [trialRho_apply, pow_add, inv_pow]; field_simp [hρ₀.ne', hζ₂_pos.ne']
    rw [heq]
    exact (summable_geometric_of_lt_one (inv_nonneg.2 hζ₂_pos.le)
      (inv_lt_one_of_one_lt₀ hζ₂)).mul_left _
  have hD_sum : Summable (fun j : ℕ ↦ D (T₀ + j)) := by
    refine summable_of_sum_range_le (c := E T₀ + ∑' j : ℕ, C / trialRho ρ₀ ζ₂ (T₀ + j))
      (fun j ↦ hD_nn (T₀ + j) (Nat.le_add_right T₀ j)) fun N ↦ ?_
    calc ∑ j ∈ Finset.range N, D (T₀ + j)
        ≤ ∑ j ∈ Finset.range N, (E (T₀ + j) - E (T₀ + (j + 1)) + C / trialRho ρ₀ ζ₂ (T₀ + j)) :=
          Finset.sum_le_sum fun j _ ↦ by
            simpa [Nat.add_assoc] using hstep (T₀ + j) (Nat.le_add_right T₀ j)
      _ = (E T₀ - E (T₀ + N)) + ∑ j ∈ Finset.range N, C / trialRho ρ₀ ζ₂ (T₀ + j) := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun j ↦ E (T₀ + j)) N, add_zero]
      _ ≤ E T₀ + ∑' j : ℕ, C / trialRho ρ₀ ζ₂ (T₀ + j) := by
          linarith [hE_nn (T₀ + N) (Nat.le_add_right T₀ N),
            hsumm.sum_le_tsum (Finset.range N) fun j _ ↦ by rw [trialRho_apply]; positivity]
  exact (tendsto_add_atTop_iff_nat T₀).1 (by simpa [Nat.add_comm] using hD_sum.tendsto_atTop_zero)

private lemma zeta_ge_infDist_x_le
    {ρ₀ ζ₁ ζ₂ β₀ θ₀ θMax α σ Lf Lh LF B' MF' Bβ₁' Bβ₀' LfC LFC ηval rηval dlVal : ℝ}
    {K₀ : ℕ} {Sx Cx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {βMax : ℕ → ℝ}
    {x : ℕ → ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℕ → ℝ}
    (hbt : P.IsBacktrackingSeq ρ₀ ζ₁ ζ₂ β₀ θ₀ βMax θMax α K₀ x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ t k, x t k ∈ Sx) (hCx_conv : Convex ℝ Cx) (hSx_sub : Sx ⊆ Cx)
    (hf_diff : ∀ x' ∈ Cx, DifferentiableAt ℝ P.f x')
    (hF_diff : ∀ x' ∈ Cx, DifferentiableAt ℝ P.F x')
    (hf_lip_Cx : ∀ u ∈ Cx, ∀ v ∈ Cx, ‖gradient P.f u - gradient P.f v‖ ≤ LfC * ‖u - v‖)
    (hF_lip_Cx : ∀ u ∈ Cx, ∀ v ∈ Cx, ‖fderiv ℝ P.F u - fderiv ℝ P.F v‖ ≤ LFC * ‖u - v‖)
    (hlam' : ∀ t k, ‖lam t k‖ ≤ B') (hB'_nn : 0 ≤ B')
    (hMF' : ∀ t k, ‖fderiv ℝ P.F (x t k)‖ ≤ MF') (hMF'_nn : 0 ≤ MF')
    (hBβ₁'_nn : 0 ≤ Bβ₁') (hBβ₀'_nn : 0 ≤ Bβ₀') (hLfC_nn : 0 ≤ LfC) (hLFC_nn : 0 ≤ LFC)
    (hβMax_le : ∀ t, βMax t ≤ Bβ₁' * trialRho ρ₀ ζ₂ t + Bβ₀')
    {t kStar : ℕ} (hkStar_ge1 : 1 ≤ kStar)
    (hρη_le : trialRho ρ₀ ζ₂ t * ηval ≤ rηval)
    (hβ_dx_sq : β t (kStar + 1) * ‖x t (kStar + 1) - x t kStar‖ ^ 2 ≤ 16 * ηval)
    (hdl1_bd : ‖lam t (kStar + 1) - lam t kStar‖ ≤ dlVal)
    (hdl0_bd : ‖lam t kStar - lam t (kStar - 1)‖ ≤ dlVal) :
    ∃ s ∈ VariationalAnalysis.innerLimitingSubdiff P.g (x t (kStar + 1)),
      Metric.infDist
        (-gradient P.f (x t (kStar + 1)) -
          (fderiv ℝ P.F (x t (kStar + 1))).adjoint (lam t (kStar + 1)))
        (VariationalAnalysis.innerLimitingSubdiff P.g (x t (kStar + 1))) ≤
      (Lf + 3 * B' * LF + α) * Real.sqrt (16 / β₀ * ηval) + 2 * MF' * dlVal +
        Real.sqrt (16 * Bβ₁' * rηval + 16 * Bβ₀' * ηval) +
        MF' * (Real.sqrt ((8 + (LfC + 3 * B' * LFC) * (16 / β₀)) * rηval) +
          LFC / 2 * (16 / β₀) * rηval) := by
  have hβ₀ := (hbt.inner_seq 0).beta0_pos
  have hα := (hbt.inner_seq 0).alpha_pos
  have hρ_t : 0 < trialRho ρ₀ ζ₂ t := (hbt.inner_seq t).rho_pos
  have hβ_k : β₀ ≤ β t (kStar + 1) := ((hbt.inner_seq t).beta_bounds kStar).1
  let ρt := trialRho ρ₀ ζ₂ t
  let xk := x t kStar; let x1 := x t (kStar + 1); let yk := y t kStar
  let lk := lam t kStar; let lamEps := lam t (kStar + 1); let dx := x1 - xk
  have hdx_sq : ‖dx‖ ^ 2 ≤ 16 / β₀ * ηval := by
    have h1 : β₀ * ‖dx‖ ^ 2 ≤ 16 * ηval :=
      (mul_le_mul_of_nonneg_right hβ_k (sq_nonneg _)).trans hβ_dx_sq
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ₀]; linarith
  have hdx_bd : ‖dx‖ ≤ Real.sqrt (16 / β₀ * ηval) := by
    have h := Real.sqrt_le_sqrt hdx_sq
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  obtain ⟨s, hvg_mem, hs_bd⟩ := P.step4_subdiff_g_mem (hbt.inner_seq t) kStar
  have hlhat_eq : lk + ρt • P.residual xk yk = (2 : ℝ) • lk - lam t (kStar - 1) := by
    have hd := (hbt.inner_seq t).step6_dual (kStar - 1)
    rw [Nat.sub_add_cancel hkStar_ge1] at hd
    dsimp only [lk, ρt, xk, yk]
    rw [hd]; module
  have hlhat_bd : ‖lk + ρt • P.residual xk yk‖ ≤ 3 * B' := by
    rw [hlhat_eq]
    have h1 := norm_sub_le ((2 : ℝ) • lk) (lam t (kStar - 1))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    dsimp only [lk] at h1
    linarith [hlam' t kStar, hlam' t (kStar - 1)]
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, xk + τ • dx ∈ Cx := fun τ hτ ↦ by
    have heq : xk + τ • dx = (1 - τ) • xk + τ • x1 := by dsimp only [dx]; module
    rw [heq]
    exact hCx_conv (hSx_sub (hxS t kStar)) (hSx_sub (hxS t (kStar + 1)))
      (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel _ _)
  have hf_rem : |P.f x1 - linearizeScalar P.f x1 xk| ≤ LfC / 2 * ‖dx‖ ^ 2 := by
    have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
      zero_le_one hseg hf_diff hf_lip_Cx
    have hx1_eq : xk + (1 : ℝ) • dx = x1 := by dsimp only [dx]; module
    rw [hx1_eq, one_mul, one_pow, mul_one] at hrem
    simpa only [linearizeScalar_def, sub_sub] using hrem
  have hF_rem : ‖P.F x1 - linearizeMap P.F x1 xk‖ ≤ LFC / 2 * ‖dx‖ ^ 2 := by
    have hrem := norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment hLFC_nn hseg hF_diff
      fun u hu v hv ↦ hF_lip_Cx u hu v hv
    simpa only [linearizeMap_def, sub_sub] using hrem
  have hcurv_eq :
      P.psiRho ρt x1 yk lk - P.linearizePsi ρt x1 yk lk xk ≤ β t (kStar + 1) / 4 * ‖dx‖ ^ 2 :=
    (hbt.inner_seq t).step4_curv kStar
  rw [psiRho_sub_linearizePsi_eq] at hcurv_eq
  have hF_sq : ρt / 2 * ‖P.F x1 - P.F xk‖ ^ 2 ≤
      β t (kStar + 1) / 4 * ‖dx‖ ^ 2 + LfC / 2 * ‖dx‖ ^ 2 + 3 * B' * (LFC / 2 * ‖dx‖ ^ 2) := by
    have h1 : P.f x1 - linearizeScalar P.f x1 xk ≥ -(LfC / 2 * ‖dx‖ ^ 2) := (abs_le.1 hf_rem).1
    have h2 : |⟪lk + ρt • P.residual xk yk, P.F x1 - linearizeMap P.F x1 xk⟫| ≤
        3 * B' * (LFC / 2 * ‖dx‖ ^ 2) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hlhat_bd hF_rem (norm_nonneg _)
        (by positivity))
    linarith [(abs_le.1 h2).1]
  have hρdx_sq : ρt * ‖dx‖ ^ 2 ≤ 16 / β₀ * rηval := by
    calc ρt * ‖dx‖ ^ 2 ≤ ρt * (16 / β₀ * ηval) := mul_le_mul_of_nonneg_left hdx_sq hρ_t.le
      _ = 16 / β₀ * (ρt * ηval) := by ring
      _ ≤ 16 / β₀ * rηval := mul_le_mul_of_nonneg_left hρη_le (by positivity)
  have hρ_dF_sq : (ρt * ‖P.F x1 - P.F xk‖) ^ 2 ≤
      (8 + (LfC + 3 * B' * LFC) * (16 / β₀)) * rηval := by
    have h2ρ : (ρt * ‖P.F x1 - P.F xk‖) ^ 2 = 2 * ρt * (ρt / 2 * ‖P.F x1 - P.F xk‖ ^ 2) := by ring
    have hmul := mul_le_mul_of_nonneg_left hF_sq (by positivity : 0 ≤ 2 * ρt)
    have hρβdx : 2 * ρt * (β t (kStar + 1) / 4 * ‖dx‖ ^ 2) ≤ 8 * rηval := by
      calc 2 * ρt * (β t (kStar + 1) / 4 * ‖dx‖ ^ 2)
          = ρt / 2 * (β t (kStar + 1) * ‖dx‖ ^ 2) := by ring
        _ ≤ ρt / 2 * (16 * ηval) := mul_le_mul_of_nonneg_left hβ_dx_sq (by positivity)
        _ = 8 * (ρt * ηval) := by ring
        _ ≤ 8 * rηval := mul_le_mul_of_nonneg_left hρη_le (by norm_num)
    have hlin : 2 * ρt * (LfC / 2 * ‖dx‖ ^ 2 + 3 * B' * (LFC / 2 * ‖dx‖ ^ 2)) =
        (LfC + 3 * B' * LFC) * (ρt * ‖dx‖ ^ 2) := by ring
    have hlin2 : (LfC + 3 * B' * LFC) * (ρt * ‖dx‖ ^ 2) ≤
        (LfC + 3 * B' * LFC) * (16 / β₀ * rηval) :=
      mul_le_mul_of_nonneg_left hρdx_sq (by positivity)
    have hring : 2 * ρt * (β t (kStar + 1) / 4 * ‖dx‖ ^ 2 + LfC / 2 * ‖dx‖ ^ 2 +
          3 * B' * (LFC / 2 * ‖dx‖ ^ 2)) =
        2 * ρt * (β t (kStar + 1) / 4 * ‖dx‖ ^ 2) +
          2 * ρt * (LfC / 2 * ‖dx‖ ^ 2 + 3 * B' * (LFC / 2 * ‖dx‖ ^ 2)) := by ring
    have hrhs : 8 * rηval + (LfC + 3 * B' * LFC) * (16 / β₀ * rηval) =
        (8 + (LfC + 3 * B' * LFC) * (16 / β₀)) * rηval := by ring
    linarith
  have hρ_dF_bd : ρt * ‖P.F x1 - P.F xk‖ ≤
      Real.sqrt ((8 + (LfC + 3 * B' * LFC) * (16 / β₀)) * rηval) := by
    have h := Real.sqrt_le_sqrt hρ_dF_sq
    rwa [Real.sqrt_sq (mul_nonneg hρ_t.le (norm_nonneg _))] at h
  have hρ_Frem_bd : ρt * ‖P.F x1 - linearizeMap P.F x1 xk‖ ≤ LFC / 2 * (16 / β₀) * rηval := by
    calc ρt * ‖P.F x1 - linearizeMap P.F x1 xk‖
        ≤ ρt * (LFC / 2 * ‖dx‖ ^ 2) := mul_le_mul_of_nonneg_left hF_rem hρ_t.le
      _ = LFC / 2 * (ρt * ‖dx‖ ^ 2) := by ring
      _ ≤ LFC / 2 * (16 / β₀ * rηval) := mul_le_mul_of_nonneg_left hρdx_sq (by positivity)
      _ = LFC / 2 * (16 / β₀) * rηval := by ring
  have hDFdx_bd : ‖ρt • (fderiv ℝ P.F xk).adjoint (fderiv ℝ P.F xk dx)‖ ≤
      MF' * (Real.sqrt ((8 + (LfC + 3 * B' * LFC) * (16 / β₀)) * rηval) +
        LFC / 2 * (16 / β₀) * rηval) := by
    have hlin_eq : fderiv ℝ P.F xk dx = (P.F x1 - P.F xk) - (P.F x1 - linearizeMap P.F x1 xk) := by
      rw [linearizeMap_def]; dsimp only [dx]; abel
    rw [norm_smul, Real.norm_of_nonneg hρ_t.le]
    have h1 := (fderiv ℝ P.F xk).adjoint.le_opNorm (fderiv ℝ P.F xk dx)
    rw [ContinuousLinearMap.adjoint.norm_map] at h1
    have h2 : ‖fderiv ℝ P.F xk dx‖ ≤ ‖P.F x1 - P.F xk‖ + ‖P.F x1 - linearizeMap P.F x1 xk‖ := by
      rw [hlin_eq]; exact norm_sub_le _ _
    have h4 : ‖(fderiv ℝ P.F xk).adjoint (fderiv ℝ P.F xk dx)‖ ≤
        MF' * ‖fderiv ℝ P.F xk dx‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (hMF' t kStar) (norm_nonneg _))
    have h6 : ρt * ‖(fderiv ℝ P.F xk).adjoint (fderiv ℝ P.F xk dx)‖ ≤
        ρt * (MF' * (‖P.F x1 - P.F xk‖ + ‖P.F x1 - linearizeMap P.F x1 xk‖)) :=
      mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h2 hMF'_nn)) hρ_t.le
    have h3 : ρt * ‖(fderiv ℝ P.F xk).adjoint (fderiv ℝ P.F xk dx)‖ ≤
        MF' * (ρt * ‖P.F x1 - P.F xk‖ + ρt * ‖P.F x1 - linearizeMap P.F x1 xk‖) := by
      have heq : ρt * (MF' * (‖P.F x1 - P.F xk‖ + ‖P.F x1 - linearizeMap P.F x1 xk‖)) =
          MF' * (ρt * ‖P.F x1 - P.F xk‖ + ρt * ‖P.F x1 - linearizeMap P.F x1 xk‖) := by ring
      exact h6.trans_eq heq
    exact h3.trans (mul_le_mul_of_nonneg_left (add_le_add hρ_dF_bd hρ_Frem_bd) hMF'_nn)
  have hbeta_dx_bd : ‖β t (kStar + 1) • dx‖ ≤ Real.sqrt (16 * Bβ₁' * rηval + 16 * Bβ₀' * ηval) := by
    have hβ_nn : 0 ≤ β t (kStar + 1) := hβ₀.le.trans hβ_k
    have hβ_hi : β t (kStar + 1) ≤ Bβ₁' * ρt + Bβ₀' :=
      ((hbt.inner_seq t).beta_bounds kStar).2.trans (hβMax_le t)
    have hsq : ‖β t (kStar + 1) • dx‖ ^ 2 ≤ 16 * Bβ₁' * rηval + 16 * Bβ₀' * ηval := by
      rw [norm_smul, Real.norm_of_nonneg hβ_nn, mul_pow]
      have hmul : 16 * Bβ₁' * (ρt * ηval) ≤ 16 * Bβ₁' * rηval :=
        mul_le_mul_of_nonneg_left hρη_le (by positivity : 0 ≤ 16 * Bβ₁')
      calc β t (kStar + 1) ^ 2 * ‖dx‖ ^ 2
          = β t (kStar + 1) * (β t (kStar + 1) * ‖dx‖ ^ 2) := by ring
        _ ≤ (Bβ₁' * ρt + Bβ₀') * (16 * ηval) :=
            mul_le_mul hβ_hi hβ_dx_sq (by positivity) (by positivity)
        _ = 16 * Bβ₁' * (ρt * ηval) + 16 * Bβ₀' * ηval := by ring
        _ ≤ 16 * Bβ₁' * rηval + 16 * Bβ₀' * ηval := by linarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  refine ⟨_, hvg_mem, (Metric.infDist_le_dist_of_mem hvg_mem).trans ?_⟩
  rw [dist_eq_norm]
  have hidx : (-gradient P.f x1 - (fderiv ℝ P.F x1).adjoint lamEps) -
      (s - (P.gradXPsiRho ρt xk yk lk + β t (kStar + 1) • dx +
        ρt • (fderiv ℝ P.F xk).adjoint (fderiv ℝ P.F xk dx))) =
      (gradient P.f xk - gradient P.f x1) +
        (fderiv ℝ P.F xk - fderiv ℝ P.F x1).adjoint (lk + ρt • P.residual xk yk) +
        (fderiv ℝ P.F x1).adjoint ((lk + ρt • P.residual xk yk) - lamEps) - s +
        β t (kStar + 1) • dx + ρt • (fderiv ℝ P.F xk).adjoint (fderiv ℝ P.F xk dx) := by
    rw [gradXPsiRho_def]; simp only [map_sub, sub_apply]; abel
  rw [hidx]
  have h1 : ‖gradient P.f xk - gradient P.f x1‖ ≤ Lf * Real.sqrt (16 / β₀ * ηval) :=
    (hsmooth.lip_grad_f xk (hxS t kStar) x1 (hxS t (kStar + 1))).trans
      (by rw [norm_sub_rev xk x1]; exact mul_le_mul_of_nonneg_left hdx_bd hsmooth.Lf_pos.le)
  have h2 : ‖(fderiv ℝ P.F xk - fderiv ℝ P.F x1).adjoint (lk + ρt • P.residual xk yk)‖ ≤
      3 * B' * LF * Real.sqrt (16 / β₀ * ηval) := by
    have hno := (fderiv ℝ P.F xk - fderiv ℝ P.F x1).adjoint.le_opNorm (lk + ρt • P.residual xk yk)
    rw [ContinuousLinearMap.adjoint.norm_map] at hno
    have hF := hsmooth.lip_fderiv_F xk (hxS t kStar) x1 (hxS t (kStar + 1))
    rw [norm_sub_rev xk x1] at hF
    calc ‖(fderiv ℝ P.F xk - fderiv ℝ P.F x1).adjoint (lk + ρt • P.residual xk yk)‖
        ≤ LF * ‖dx‖ * (3 * B') := hno.trans (mul_le_mul hF hlhat_bd (norm_nonneg _)
            (by have := hsmooth.LF_pos; positivity))
      _ = 3 * B' * LF * ‖dx‖ := by ring
      _ ≤ 3 * B' * LF * Real.sqrt (16 / β₀ * ηval) :=
          mul_le_mul_of_nonneg_left hdx_bd (by have := hsmooth.LF_pos; positivity)
  have h3 :
      ‖(fderiv ℝ P.F x1).adjoint ((lk + ρt • P.residual xk yk) - lamEps)‖ ≤
        2 * MF' * dlVal := by
    have hno := (fderiv ℝ P.F x1).adjoint.le_opNorm ((lk + ρt • P.residual xk yk) - lamEps)
    rw [ContinuousLinearMap.adjoint.norm_map] at hno
    have hsub : ‖(lk + ρt • P.residual xk yk) - lamEps‖ ≤ 2 * dlVal := by
      rw [hlhat_eq, show (2 : ℝ) • lk - lam t (kStar - 1) - lamEps =
        (lk - lam t (kStar - 1)) - (lamEps - lk) by module]
      exact (norm_sub_le _ _).trans (by linarith)
    calc ‖(fderiv ℝ P.F x1).adjoint ((lk + ρt • P.residual xk yk) - lamEps)‖
        ≤ MF' * (2 * dlVal) :=
          hno.trans (mul_le_mul (hMF' t (kStar + 1)) hsub (norm_nonneg _) hMF'_nn)
      _ = 2 * MF' * dlVal := by ring
  have h4 : ‖s‖ ≤ α * Real.sqrt (16 / β₀ * ηval) :=
    hs_bd.trans (mul_le_mul_of_nonneg_left hdx_bd hα.le)
  have h12 : ‖(gradient P.f xk - gradient P.f x1) +
      (fderiv ℝ P.F xk - fderiv ℝ P.F x1).adjoint (lk + ρt • P.residual xk yk)‖ ≤
      (Lf + 3 * B' * LF) * Real.sqrt (16 / β₀ * ηval) := by
    calc _ ≤ ‖gradient P.f xk - gradient P.f x1‖ +
          ‖(fderiv ℝ P.F xk - fderiv ℝ P.F x1).adjoint (lk + ρt • P.residual xk yk)‖ :=
          norm_add_le _ _
      _ ≤ Lf * Real.sqrt (16 / β₀ * ηval) + 3 * B' * LF * Real.sqrt (16 / β₀ * ηval) :=
          add_le_add h1 h2
      _ = (Lf + 3 * B' * LF) * Real.sqrt (16 / β₀ * ηval) := by ring
  have h123 : ‖(gradient P.f xk - gradient P.f x1) +
      (fderiv ℝ P.F xk - fderiv ℝ P.F x1).adjoint (lk + ρt • P.residual xk yk) +
      (fderiv ℝ P.F x1).adjoint ((lk + ρt • P.residual xk yk) - lamEps)‖ ≤
      (Lf + 3 * B' * LF) * Real.sqrt (16 / β₀ * ηval) + 2 * MF' * dlVal :=
    (norm_add_le _ _).trans (add_le_add h12 h3)
  have h1234 : ‖(gradient P.f xk - gradient P.f x1) +
      (fderiv ℝ P.F xk - fderiv ℝ P.F x1).adjoint (lk + ρt • P.residual xk yk) +
      (fderiv ℝ P.F x1).adjoint ((lk + ρt • P.residual xk yk) - lamEps) - s‖ ≤
      (Lf + 3 * B' * LF + α) * Real.sqrt (16 / β₀ * ηval) + 2 * MF' * dlVal := by
    calc _ ≤ _ + ‖s‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [h123, h4]
  have h12345 : ‖(gradient P.f xk - gradient P.f x1) +
      (fderiv ℝ P.F xk - fderiv ℝ P.F x1).adjoint (lk + ρt • P.residual xk yk) +
      (fderiv ℝ P.F x1).adjoint ((lk + ρt • P.residual xk yk) - lamEps) - s +
      β t (kStar + 1) • dx‖ ≤
      (Lf + 3 * B' * LF + α) * Real.sqrt (16 / β₀ * ηval) + 2 * MF' * dlVal +
      Real.sqrt (16 * Bβ₁' * rηval + 16 * Bβ₀' * ηval) :=
    (norm_add_le _ _).trans (add_le_add h1234 hbeta_dx_bd)
  exact (norm_add_le _ _).trans (add_le_add h12345 hDFdx_bd)

private lemma isEpsKKTPoint_of_zeta_ge_step
    {ρ₀ ζ₁ ζ₂ β₀ θ₀ θMax α σ Lf Lh LF κ B' MF' Bβ₁' Bβ₀' LfC LFC ηval rηval ε : ℝ}
    {K₀ : ℕ} {Sx Cx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {βMax : ℕ → ℝ}
    {x : ℕ → ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℕ → ℝ}
    (hbt : P.IsBacktrackingSeq ρ₀ ζ₁ ζ₂ β₀ θ₀ βMax θMax α K₀ x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ t k, x t k ∈ Sx) (hyS : ∀ t k, y t k ∈ Sy)
    (hCx_conv : Convex ℝ Cx) (hSx_sub : Sx ⊆ Cx)
    (hf_diff : ∀ x' ∈ Cx, DifferentiableAt ℝ P.f x')
    (hF_diff : ∀ x' ∈ Cx, DifferentiableAt ℝ P.F x')
    (hf_lip_Cx : ∀ u ∈ Cx, ∀ v ∈ Cx, ‖gradient P.f u - gradient P.f v‖ ≤ LfC * ‖u - v‖)
    (hF_lip_Cx : ∀ u ∈ Cx, ∀ v ∈ Cx, ‖fderiv ℝ P.F u - fderiv ℝ P.F v‖ ≤ LFC * ‖u - v‖)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ t k, -gradient P.h (y t k) - matrixCLM P.G.transpose (lam t (k + 1)) -
      θ t (k + 1) • (y t (k + 1) - y t k) ∈ NBar (y t (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    (hlam' : ∀ t k, ‖lam t k‖ ≤ B') (hB'_nn : 0 ≤ B')
    (hMF' : ∀ t k, ‖fderiv ℝ P.F (x t k)‖ ≤ MF') (hMF'_nn : 0 ≤ MF')
    (hBβ₁'_nn : 0 ≤ Bβ₁') (hBβ₀'_nn : 0 ≤ Bβ₀') (hLfC_nn : 0 ≤ LfC) (hLFC_nn : 0 ≤ LFC)
    (hβMax_le : ∀ t, βMax t ≤ Bβ₁' * trialRho ρ₀ ζ₂ t + Bβ₀')
    {t kStar : ℕ} (hkStar_ge2 : 2 ≤ kStar)
    (hρη_le : trialRho ρ₀ ζ₂ t * ηval ≤ rηval)
    (hβ_dx_sq : β t (kStar + 1) * ‖x t (kStar + 1) - x t kStar‖ ^ 2 ≤ 16 * ηval)
    (hdy1_sq : ‖y t (kStar + 1) - y t kStar‖ ^ 2 ≤ 64 / θ₀ * ηval)
    (hdy0_sq : ‖y t kStar - y t (kStar - 1)‖ ^ 2 ≤ 64 / θ₀ * ηval)
    (hdym1_sq : ‖y t (kStar - 1) - y t (kStar - 2)‖ ^ 2 ≤ 64 / θ₀ * ηval)
    (htF : 2 * B' / trialRho ρ₀ ζ₂ t ≤ ε)
    (htY : (Lh + θMax) * Real.sqrt (64 / θ₀ * ηval) ≤ ε)
    (htX : (Lf + 3 * B' * LF + α) * Real.sqrt (16 / β₀ * ηval) +
      2 * MF' * (((κ + θMax + (θMax + Lh)) / σ) * Real.sqrt (64 / θ₀ * ηval)) +
      Real.sqrt (16 * Bβ₁' * rηval + 16 * Bβ₀' * ηval) +
      MF' * (Real.sqrt ((8 + (LfC + 3 * B' * LFC) * (16 / β₀)) * rηval) +
        LFC / 2 * (16 / β₀) * rηval) ≤ ε) :
    P.IsEpsKKTPoint ε (x t (kStar + 1)) (y t (kStar + 1)) := by
  have hkStar_ge1 : 1 ≤ kStar := by omega
  have hθ₀ := (hbt.inner_seq 0).theta0_pos
  have hκ := (hasLipschitzNormalCone_iff.1 hlips).1
  have hθMax_nn : 0 ≤ θMax := hθ₀.le.trans (le_trans ((hbt.inner_seq 0).theta_bounds 0).1
    ((hbt.inner_seq 0).theta_bounds 0).2)
  have hρ_t : 0 < trialRho ρ₀ ζ₂ t := (hbt.inner_seq t).rho_pos
  let dyB := Real.sqrt (64 / θ₀ * ηval)
  let dlB := ((κ + θMax + (θMax + Lh)) / σ) * dyB
  have hdy1_bd : ‖y t (kStar + 1) - y t kStar‖ ≤ dyB := by
    have h := Real.sqrt_le_sqrt hdy1_sq; rwa [Real.sqrt_sq (norm_nonneg _)] at h
  have hdy0_bd : ‖y t kStar - y t (kStar - 1)‖ ≤ dyB := by
    have h := Real.sqrt_le_sqrt hdy0_sq; rwa [Real.sqrt_sq (norm_nonneg _)] at h
  have hdym1_bd : ‖y t (kStar - 1) - y t (kStar - 2)‖ ≤ dyB := by
    have h := Real.sqrt_le_sqrt hdym1_sq; rwa [Real.sqrt_sq (norm_nonneg _)] at h
  have hres_le : ‖P.residual (x t (kStar + 1)) (y t (kStar + 1))‖ ≤ ε := by
    have hres_eq : P.residual (x t (kStar + 1)) (y t (kStar + 1)) =
        (trialRho ρ₀ ζ₂ t)⁻¹ • (lam t (kStar + 1) - lam t kStar) := by
      rw [show lam t (kStar + 1) = lam t kStar +
        trialRho ρ₀ ζ₂ t • P.residual (x t (kStar + 1)) (y t (kStar + 1)) from
        (hbt.inner_seq t).step6_dual kStar, add_sub_cancel_left, inv_smul_smul₀ hρ_t.ne']
    rw [hres_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_t.le), inv_mul_eq_div]
    have hdl : ‖lam t (kStar + 1) - lam t kStar‖ ≤ 2 * B' :=
      (norm_sub_le _ _).trans (by linarith [hlam' t (kStar + 1), hlam' t kStar])
    exact (div_le_div_of_nonneg_right hdl hρ_t.le).trans htF
  have hstep5 := P.step5_firstOrder_opt (hbt.inner_seq t) kStar
  have hy_inf_le : Metric.infDist
      (-gradient P.h (y t (kStar + 1)) - matrixCLM P.G.transpose (lam t (kStar + 1)))
      (VariationalAnalysis.innerLimitingNormalCone P.Y (y t (kStar + 1))) ≤ ε := by
    refine (Metric.infDist_le_dist_of_mem hstep5).trans ?_
    rw [dist_eq_norm]
    have hidy : (-gradient P.h (y t (kStar + 1)) - matrixCLM P.G.transpose (lam t (kStar + 1))) -
        (-gradient P.h (y t kStar) - matrixCLM P.G.transpose (lam t (kStar + 1)) -
          θ t (kStar + 1) • (y t (kStar + 1) - y t kStar)) =
        (gradient P.h (y t kStar) - gradient P.h (y t (kStar + 1))) +
          θ t (kStar + 1) • (y t (kStar + 1) - y t kStar) := by abel
    rw [hidy]
    have hlip_h :=
      hsmooth.lip_grad_h (y t kStar) (hyS t kStar) (y t (kStar + 1)) (hyS t (kStar + 1))
    rw [norm_sub_rev (y t kStar) (y t (kStar + 1))] at hlip_h
    have hθ_pos : 0 ≤ θ t (kStar + 1) := hθ₀.le.trans ((hbt.inner_seq t).theta_bounds kStar).1
    have hθ_hi : θ t (kStar + 1) ≤ θMax := ((hbt.inner_seq t).theta_bounds kStar).2
    have htri := norm_add_le (gradient P.h (y t kStar) - gradient P.h (y t (kStar + 1)))
      (θ t (kStar + 1) • (y t (kStar + 1) - y t kStar))
    rw [norm_smul, Real.norm_of_nonneg hθ_pos] at htri
    calc ‖(gradient P.h (y t kStar) - gradient P.h (y t (kStar + 1))) +
          θ t (kStar + 1) • (y t (kStar + 1) - y t kStar)‖
        ≤ Lh * ‖y t (kStar + 1) - y t kStar‖ + θMax * ‖y t (kStar + 1) - y t kStar‖ := by
            linarith [mul_le_mul_of_nonneg_right hθ_hi (norm_nonneg (y t (kStar + 1) - y t kStar))]
      _ = (Lh + θMax) * ‖y t (kStar + 1) - y t kStar‖ := by ring
      _ ≤ (Lh + θMax) * dyB :=
          mul_le_mul_of_nonneg_left hdy1_bd (add_nonneg hsmooth.Lh_pos.le hθMax_nn)
      _ ≤ ε := htY
  have hdl1_bd : ‖lam t (kStar + 1) - lam t kStar‖ ≤ dlB := by
    have hb := P.dual_step_bound (hbt.inner_seq t) hsmooth (hyS t) hlips (hNBar_mem t)
      htrans hkStar_ge1
    have hθ1 : θ t (kStar + 1) ≤ θMax := ((hbt.inner_seq t).theta_bounds kStar).2
    have hθ0 : θ t kStar ≤ θMax := by
      have h := ((hbt.inner_seq t).theta_bounds (kStar - 1)).2
      rwa [Nat.sub_add_cancel hkStar_ge1] at h
    calc ‖lam t (kStar + 1) - lam t kStar‖
        ≤ ((κ + θ t (kStar + 1)) * ‖y t (kStar + 1) - y t kStar‖ +
            (θ t kStar + Lh) * ‖y t kStar - y t (kStar - 1)‖) / σ := hb
      _ ≤ ((κ + θMax) * dyB + (θMax + Lh) * dyB) / σ := by
            refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hsmooth.sigma_pos.le
            · exact mul_le_mul (by linarith) hdy1_bd (norm_nonneg _) (by positivity)
            · exact mul_le_mul (by linarith) hdy0_bd (norm_nonneg _)
                (by linarith [hθMax_nn, hsmooth.Lh_pos])
      _ = dlB := by dsimp only [dlB]; ring
  have hdl0_bd : ‖lam t kStar - lam t (kStar - 1)‖ ≤ dlB := by
    have hk_m1 : 1 ≤ kStar - 1 := by omega
    have hb := P.dual_step_bound (hbt.inner_seq t) hsmooth (hyS t) hlips (hNBar_mem t)
      htrans hk_m1
    rw [Nat.sub_add_cancel hkStar_ge1, show kStar - 1 - 1 = kStar - 2 from rfl] at hb
    have hθ0 : θ t kStar ≤ θMax := by
      have h := ((hbt.inner_seq t).theta_bounds (kStar - 1)).2
      rwa [Nat.sub_add_cancel hkStar_ge1] at h
    have hθm1 : θ t (kStar - 1) ≤ θMax := by
      have h := ((hbt.inner_seq t).theta_bounds (kStar - 2)).2
      rwa [show kStar - 2 + 1 = kStar - 1 from by omega] at h
    calc ‖lam t kStar - lam t (kStar - 1)‖
        ≤ ((κ + θ t kStar) * ‖y t kStar - y t (kStar - 1)‖ +
            (θ t (kStar - 1) + Lh) * ‖y t (kStar - 1) - y t (kStar - 2)‖) / σ := hb
      _ ≤ ((κ + θMax) * dyB + (θMax + Lh) * dyB) / σ := by
            refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hsmooth.sigma_pos.le
            · exact mul_le_mul (by linarith) hdy0_bd (norm_nonneg _) (by positivity)
            · exact mul_le_mul (by linarith) hdym1_bd (norm_nonneg _)
                (by linarith [hθMax_nn, hsmooth.Lh_pos])
      _ = dlB := by dsimp only [dlB]; ring
  obtain ⟨s, hvg_mem, hx_inf_le⟩ := P.zeta_ge_infDist_x_le hbt hsmooth hxS hCx_conv hSx_sub
    hf_diff hF_diff hf_lip_Cx hF_lip_Cx hlam' hB'_nn hMF' hMF'_nn hBβ₁'_nn hBβ₀'_nn hLfC_nn
    hLFC_nn hβMax_le hkStar_ge1 hρη_le hβ_dx_sq hdl1_bd hdl0_bd
  exact P.isEpsKKTPoint_iff.2
    ⟨(hbt.inner_seq t).mem_dom (kStar + 1), (hbt.inner_seq t).mem_Y (kStar + 1),
      hsmooth.diff_f _ (hxS t (kStar + 1)), hsmooth.diff_h _ (hyS t (kStar + 1)),
      hsmooth.diff_F _ (hxS t (kStar + 1)),
      lam t (kStar + 1), ⟨_, hvg_mem⟩, hx_inf_le.trans htX, ⟨_, hstep5⟩, hy_inf_le, hres_le⟩

/-- Finite termination of Algorithm 2 (`backtracking_alg`) for **all `1 < ζ₂ ≤ ζ₁`** under Step 4
warm-start (`IsBacktrackingSeq`), bounded iterates, differentiable `f, h, F` with Lipschitz
gradients/Jacobians on `Sx, Sy` and convex `Cx ⊇ Sx`, uniform normal-cone transversality, uniform
Lyapunov lower bound `PBar`, and `βMax t = O(ρ_t)`. -/
theorem backtracking_terminates_of_zeta_ge
    {ρ₀ ζ₁ ζ₂ β₀ θ₀ θMax α σ Lf Lh LF κ PBar MF Bβ₁ Bβ₀ LfCx LFCx ε : ℝ} {K₀ : ℕ}
    {Sx Cx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {βMax : ℕ → ℝ}
    {x : ℕ → ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℕ → ℝ}
    (hbt : P.IsBacktrackingSeq ρ₀ ζ₁ ζ₂ β₀ θ₀ βMax θMax α K₀ x y lam β θ)
    (hζ : ζ₂ ≤ ζ₁) (hε : 0 < ε)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ t k, x t k ∈ Sx) (hyS : ∀ t k, y t k ∈ Sy)
    (hlam_bdd : ∃ B, ∀ t k, ‖lam t k‖ ≤ B)
    (hCx_conv : Convex ℝ Cx) (hSx_sub : Sx ⊆ Cx)
    (hf_diff : ∀ x' ∈ Cx, DifferentiableAt ℝ P.f x')
    (hF_diff : ∀ x' ∈ Cx, DifferentiableAt ℝ P.F x')
    (hf_lip_Cx : ∀ u ∈ Cx, ∀ v ∈ Cx, ‖gradient P.f u - gradient P.f v‖ ≤ LfCx * ‖u - v‖)
    (hF_lip_Cx : ∀ u ∈ Cx, ∀ v ∈ Cx, ‖fderiv ℝ P.F u - fderiv ℝ P.F v‖ ≤ LFCx * ‖u - v‖)
    (hMF : ∀ t k, ‖fderiv ℝ P.F (x t k)‖ ≤ MF)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ t k, -gradient P.h (y t k) - matrixCLM P.G.transpose (lam t (k + 1)) -
      θ t (k + 1) • (y t (k + 1) - y t k) ∈ NBar (y t (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    (hP_lb : ∀ t k, 1 ≤ k →
      PBar ≤ P.lyapunovReal (trialRho ρ₀ ζ₂ t) (x t k) (y t k) (lam t k)
        (y t (k - 1)) (θ t k / 4))
    (hβMax_le : ∀ t, βMax t ≤ Bβ₁ * trialRho ρ₀ ζ₂ t + Bβ₀) :
    ∃ t : ℕ, ∃ kStar ∈ Set.Icc 1 (trialIters K₀ ζ₁ t),
      P.IsEpsKKTPoint ε (x t (kStar + 1)) (y t (kStar + 1)) := by
  obtain ⟨B, hB_lam⟩ := hlam_bdd
  let B' := max B 0; let MF' := max MF 0; let Bβ₁' := max Bβ₁ 0; let Bβ₀' := max Bβ₀ 0
  let LfC := max LfCx 0; let LFC := max LFCx 0
  have hB'_nn : 0 ≤ B' := le_max_right _ _
  have hlam' : ∀ t k, ‖lam t k‖ ≤ B' := fun t k ↦ (hB_lam t k).trans (le_max_left _ _)
  have hMF'_nn : 0 ≤ MF' := le_max_right _ _
  have hMF' : ∀ t k, ‖fderiv ℝ P.F (x t k)‖ ≤ MF' := fun t k ↦ (hMF t k).trans (le_max_left _ _)
  have hBβ₁'_nn : 0 ≤ Bβ₁' := le_max_right _ _
  have hBβ₀'_nn : 0 ≤ Bβ₀' := le_max_right _ _
  have hLfC_nn : 0 ≤ LfC := le_max_right _ _
  have hLFC_nn : 0 ≤ LFC := le_max_right _ _
  have hβMax_le' : ∀ t, βMax t ≤ Bβ₁' * trialRho ρ₀ ζ₂ t + Bβ₀' := fun t ↦
    (hβMax_le t).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hbt.inner_seq t).rho_pos.le)
      (le_max_left _ _))
  have hρ₀ := hbt.rho0_pos; have hζ₂ := hbt.zeta2_gt_one; have hζ₁ := hbt.zeta1_gt_one
  have hK₀ := hbt.K0_pos
  have hβ₀ := (hbt.inner_seq 0).beta0_pos; have hθ₀ := (hbt.inner_seq 0).theta0_pos
  have hκ := (hasLipschitzNormalCone_iff.1 hlips).1
  have hθMax_nn : 0 ≤ θMax := hθ₀.le.trans (le_trans ((hbt.inner_seq 0).theta_bounds 0).1
    ((hbt.inner_seq 0).theta_bounds 0).2)
  let K : ℕ → ℕ := fun t ↦ trialIters K₀ ζ₁ t
  let ρ : ℕ → ℝ := fun t ↦ trialRho ρ₀ ζ₂ t
  let Q : ℕ → ℕ → ℝ := fun t k ↦
    P.lyapunovReal (ρ t) (x t k) (y t k) (lam t k) (y t (k - 1)) (θ t k / 4)
  let D : ℕ → ℝ := fun t ↦ Q t 1 - Q t (K t)
  let E : ℕ → ℝ := fun t ↦ Q t 1 - PBar
  have hK_tend : Tendsto (fun t ↦ (K t : ℝ)) atTop atTop := by
    have hge : ∀ t, ζ₁ ^ t * (K₀ : ℝ) ≤ (K t : ℝ) := fun t ↦ by
      rw [show (K t : ℝ) = (trialIters K₀ ζ₁ t : ℝ) from rfl, trialIters_apply]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈ζ₁ ^ t * (K₀ : ℝ)⌉₊)
    refine tendsto_atTop_mono hge ((tendsto_pow_atTop_atTop_of_one_lt hζ₁).atTop_mul_const
      (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK₀) : (0 : ℝ) < K₀))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (((trialRho_tendsto_atTop hρ₀ hζ₂).eventually_ge_atTop
      (rhoThreshold θMax Lh κ θ₀ σ)).and (hK_tend.eventually_ge_atTop 4))
  have hρ_thresh : ∀ t, T₀ ≤ t → rhoThreshold θMax Lh κ θ₀ σ ≤ ρ t := fun t ht ↦ (hT₀ t ht).1
  have hK_ge4 : ∀ t, T₀ ≤ t → 4 ≤ K t := fun t ht ↦ by
    have h : (4 : ℝ) ≤ (K t : ℝ) := (hT₀ t ht).2; exact_mod_cast h
  have hsum_step : ∀ t, T₀ ≤ t →
      ∑ i ∈ Finset.range (K t - 1),
          (β t (i + 2) / 4 * ‖x t (i + 2) - x t (i + 1)‖ ^ 2 +
            θ₀ / 16 * ‖y t (i + 2) - y t (i + 1)‖ ^ 2 +
            θ₀ / 16 * ‖y t (i + 1) - y t i‖ ^ 2) ≤ D t := fun t ht ↦ by
    have hK_pos : 1 ≤ K t := by have := hK_ge4 t ht; omega
    have hdec : ∑ i ∈ Finset.range (K t - 1),
        (β t (i + 2) / 4 * ‖x t (i + 2) - x t (i + 1)‖ ^ 2 +
          θ₀ / 16 * ‖y t (i + 2) - y t (i + 1)‖ ^ 2 +
          θ₀ / 16 * ‖y t (i + 1) - y t i‖ ^ 2) ≤
        ∑ i ∈ Finset.range (K t - 1), (Q t (i + 1) - Q t (i + 2)) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hd := P.lyapunov_decrease (hbt.inner_seq t) hsmooth (hyS t) hlips (hNBar_mem t) htrans
          (hρ_thresh t ht) (Nat.succ_pos i)
        rw [show i.succ + 1 = i + 2 from rfl, show i.succ = i + 1 from rfl, Nat.add_sub_cancel]
          at hd
        have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          ((hbt.inner_seq t).theta_bounds (i + 1)).1 (by norm_num : (0 : ℝ) ≤ 16))
          (sq_nonneg ‖y t (i + 2) - y t (i + 1)‖)
        have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          ((hbt.inner_seq t).theta_bounds i).1 (by norm_num : (0 : ℝ) ≤ 16))
          (sq_nonneg ‖y t (i + 1) - y t i‖)
        dsimp only [Q, ρ]
        rw [show i + 1 + 1 = i + 2 from rfl] at h2
        rw [Nat.add_sub_cancel, show i + 2 - 1 = i + 1 from rfl]
        linarith
    rw [Finset.sum_range_sub' (fun i ↦ Q t (i + 1)) (K t - 1), zero_add,
      show K t - 1 + 1 = K t from Nat.sub_add_cancel hK_pos] at hdec
    exact hdec
  have hD_nn : ∀ t, T₀ ≤ t → 0 ≤ D t := fun t ht ↦
    le_trans (Finset.sum_nonneg fun i _ ↦ by
      have hβi : 0 ≤ β t (i + 2) := hβ₀.le.trans ((hbt.inner_seq t).beta_bounds (i + 1)).1
      positivity) (hsum_step t ht)
  have hE_nn : ∀ t, T₀ ≤ t → 0 ≤ E t := fun t _ ↦ by
    have h := hP_lb t 1 le_rfl; simp only [Nat.sub_self] at h; dsimp only [E, Q]; linarith
  have hD_tend : Tendsto D atTop (𝓝 0) := by
    refine d_sum_tendsto_zero hρ₀ hζ₂ (by positivity : 0 ≤ 2 * (ζ₂ - 1 + 2 / ζ₂) * B' ^ 2)
      hD_nn hE_nn fun t _ ↦ ?_
    have hwarm := P.lyapunovReal_warm_start_le hbt hB'_nn hlam' t
    dsimp only [D, E, Q, ρ, K]
    linarith [hwarm]
  have hratio_le : ∀ t, ρ t / (K t : ℝ) ≤ ρ₀ / (K₀ : ℝ) := fun t ↦ by
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK₀)
    have hKt_ge : ζ₂ ^ t * (K₀ : ℝ) ≤ (K t : ℝ) := by
      have hpow : ζ₂ ^ t ≤ ζ₁ ^ t := pow_le_pow_left₀ (zero_lt_one.trans hζ₂).le hζ t
      have h1 : ζ₂ ^ t * (K₀ : ℝ) ≤ ζ₁ ^ t * (K₀ : ℝ) :=
        mul_le_mul_of_nonneg_right hpow hK₀_pos.le
      have h2 : ζ₁ ^ t * (K₀ : ℝ) ≤ (K t : ℝ) := by
        rw [show (K t : ℝ) = (trialIters K₀ ζ₁ t : ℝ) from rfl, trialIters_apply]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈ζ₁ ^ t * (K₀ : ℝ)⌉₊)
      exact h1.trans h2
    have hKt_pos : (0 : ℝ) < (K t : ℝ) :=
      lt_of_lt_of_le (mul_pos (pow_pos (zero_lt_one.trans hζ₂) t) hK₀_pos) hKt_ge
    rw [div_le_div_iff₀ hKt_pos hK₀_pos, show ρ t = ζ₂ ^ t * ρ₀ from rfl]
    nlinarith [mul_le_mul_of_nonneg_left hKt_ge hρ₀.le]
  have hK_ge1 : ∀ t, 1 ≤ K t := fun t ↦ by
    rw [show K t = trialIters K₀ ζ₁ t from rfl, trialIters_apply]; exact le_max_left _ _
  let η : ℕ → ℝ := fun t ↦ D t / (K t : ℝ)
  have hη_tend : Tendsto η atTop (𝓝 0) :=
    squeeze_zero'
      ((eventually_ge_atTop T₀).mono fun t ht ↦ div_nonneg (hD_nn t ht) (Nat.cast_nonneg _))
      ((eventually_ge_atTop T₀).mono fun t ht ↦
        div_le_self (hD_nn t ht) (by exact_mod_cast hK_ge1 t))
      hD_tend
  let dxBound : ℕ → ℝ := fun t ↦ Real.sqrt (16 / β₀ * η t)
  let dyBound : ℕ → ℝ := fun t ↦ Real.sqrt (64 / θ₀ * η t)
  let dlBound : ℕ → ℝ := fun t ↦ ((κ + θMax + (θMax + Lh)) / σ) * dyBound t
  let termBeta : ℕ → ℝ := fun t ↦
    Real.sqrt (16 * Bβ₁' * ((ρ₀ / (K₀ : ℝ)) * D t) + 16 * Bβ₀' * η t)
  let termDF1 : ℕ → ℝ := fun t ↦
    Real.sqrt ((8 + (LfC + 3 * B' * LFC) * (16 / β₀)) * ((ρ₀ / (K₀ : ℝ)) * D t))
  let termDF2 : ℕ → ℝ := fun t ↦ LFC / 2 * (16 / β₀) * ((ρ₀ / (K₀ : ℝ)) * D t)
  let errF : ℕ → ℝ := fun t ↦ 2 * B' / ρ t
  let errY : ℕ → ℝ := fun t ↦ (Lh + θMax) * dyBound t
  let errX : ℕ → ℝ := fun t ↦
    (Lf + 3 * B' * LF + α) * dxBound t + 2 * MF' * dlBound t + termBeta t +
      MF' * (termDF1 t + termDF2 t)
  have hdx_tend : Tendsto dxBound atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 16 / β₀ * η t) atTop (𝓝 0) := by
      simpa [mul_zero] using hη_tend.const_mul (16 / β₀)
    simpa [dxBound, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp h1
  have hdy_tend : Tendsto dyBound atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 64 / θ₀ * η t) atTop (𝓝 0) := by
      simpa [mul_zero] using hη_tend.const_mul (64 / θ₀)
    simpa [dyBound, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp h1
  have hdl_tend : Tendsto dlBound atTop (𝓝 0) := by
    simpa [dlBound, mul_zero] using hdy_tend.const_mul ((κ + θMax + (θMax + Lh)) / σ)
  have htB_tend : Tendsto termBeta atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 16 * Bβ₁' * ((ρ₀ / (K₀ : ℝ)) * D t) + 16 * Bβ₀' * η t)
        atTop (𝓝 0) := by
      simpa [mul_zero, add_zero] using
        ((hD_tend.const_mul (ρ₀ / (K₀ : ℝ))).const_mul (16 * Bβ₁')).add
          (hη_tend.const_mul (16 * Bβ₀'))
    simpa [termBeta, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp h1
  have htF1_tend : Tendsto termDF1 atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ (8 + (LfC + 3 * B' * LFC) * (16 / β₀)) *
        ((ρ₀ / (K₀ : ℝ)) * D t)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (hD_tend.const_mul (ρ₀ / (K₀ : ℝ))).const_mul (8 + (LfC + 3 * B' * LFC) * (16 / β₀))
    simpa [termDF1, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp h1
  have htF2_tend : Tendsto termDF2 atTop (𝓝 0) := by
    simpa [termDF2, mul_zero] using
      (hD_tend.const_mul (ρ₀ / (K₀ : ℝ))).const_mul (LFC / 2 * (16 / β₀))
  have herrF_tend : Tendsto errF atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (trialRho_tendsto_atTop hρ₀ hζ₂)
  have herrY_tend : Tendsto errY atTop (𝓝 0) := by
    simpa [errY, mul_zero] using hdy_tend.const_mul (Lh + θMax)
  have herrX_tend : Tendsto errX atTop (𝓝 0) := by
    have h1 := ((hdx_tend.const_mul (Lf + 3 * B' * LF + α)).add
      (hdl_tend.const_mul (2 * MF'))).add htB_tend
    have h2 := h1.add ((htF1_tend.add htF2_tend).const_mul MF')
    simpa [errX, add_zero, mul_zero] using h2
  obtain ⟨t, ht_ge, htF, htY, htX⟩ := ((eventually_ge_atTop T₀).and
    ((herrF_tend.eventually (Iic_mem_nhds hε)).and
      ((herrY_tend.eventually (Iic_mem_nhds hε)).and
        (herrX_tend.eventually (Iic_mem_nhds hε))))).exists
  have hK4 : 4 ≤ K t := hK_ge4 t ht_ge
  have hD_t : 0 ≤ D t := hD_nn t ht_ge
  have hKt_pos : (0 : ℝ) < (K t : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hK_ge1 t))
  have hρη_le : ρ t * η t ≤ (ρ₀ / (K₀ : ℝ)) * D t := by
    calc ρ t * η t = (ρ t / (K t : ℝ)) * D t := by dsimp only [η]; ring
      _ ≤ (ρ₀ / (K₀ : ℝ)) * D t := mul_le_mul_of_nonneg_right (hratio_le t) hD_t
  let term : ℕ → ℝ := fun i ↦
    β t (i + 2) / 4 * ‖x t (i + 2) - x t (i + 1)‖ ^ 2 +
      θ₀ / 16 * ‖y t (i + 2) - y t (i + 1)‖ ^ 2 + θ₀ / 16 * ‖y t (i + 1) - y t i‖ ^ 2
  let T : ℕ → ℝ := fun j ↦
    β t (j + 3) / 4 * ‖x t (j + 3) - x t (j + 2)‖ ^ 2 +
      θ₀ / 16 * (‖y t (j + 3) - y t (j + 2)‖ ^ 2 + ‖y t (j + 2) - y t (j + 1)‖ ^ 2 +
        ‖y t (j + 1) - y t j‖ ^ 2)
  have hterm_nn : ∀ i, 0 ≤ term i := fun i ↦ by
    have hβi : 0 ≤ β t (i + 2) := hβ₀.le.trans ((hbt.inner_seq t).beta_bounds (i + 1)).1
    dsimp only [term]; positivity
  have hT_nn : ∀ j, 0 ≤ T j := fun j ↦ by
    have hβj : 0 ≤ β t (j + 3) := hβ₀.le.trans ((hbt.inner_seq t).beta_bounds (j + 2)).1
    dsimp only [T]; positivity
  have hT_sum : ∑ j ∈ Finset.range (K t - 2), T j ≤ 2 * D t := by
    have hT_le : ∀ j, T j ≤ term (j + 1) + term j := fun j ↦ by
      have hβj : 0 ≤ β t (j + 2) := hβ₀.le.trans ((hbt.inner_seq t).beta_bounds (j + 1)).1
      have hθ_nn : 0 ≤ θ₀ / 16 * ‖y t (j + 2) - y t (j + 1)‖ ^ 2 := by positivity
      have hβ_nn : 0 ≤ β t (j + 2) / 4 * ‖x t (j + 2) - x t (j + 1)‖ ^ 2 := by positivity
      dsimp only [T, term]
      simp only [Nat.add_assoc, show 1 + 2 = 3 from rfl, show 1 + 1 = 2 from rfl]
      linarith
    have hsplit : K t - 1 = K t - 2 + 1 := by omega
    have hs1 :
        ∑ j ∈ Finset.range (K t - 2), term (j + 1) ≤ ∑ i ∈ Finset.range (K t - 1), term i := by
      rw [hsplit, Finset.sum_range_succ']
      linarith [hterm_nn 0]
    have hs2 : ∑ j ∈ Finset.range (K t - 2), term j ≤ ∑ i ∈ Finset.range (K t - 1), term i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ ↦ hterm_nn i
    have hstep_t : ∑ i ∈ Finset.range (K t - 1), term i ≤ D t := hsum_step t ht_ge
    calc ∑ j ∈ Finset.range (K t - 2), T j
        ≤ ∑ j ∈ Finset.range (K t - 2), (term (j + 1) + term j) :=
          Finset.sum_le_sum fun j _ ↦ hT_le j
      _ = ∑ j ∈ Finset.range (K t - 2), term (j + 1) +
          ∑ j ∈ Finset.range (K t - 2), term j := Finset.sum_add_distrib
      _ ≤ 2 * D t := by linarith
  obtain ⟨jStar, hjStar_mem, hjStar_min⟩ := (Finset.range (K t - 2)).exists_min_image T
    (Finset.nonempty_range_iff.2 (by omega))
  have hjStar_lt : jStar < K t - 2 := Finset.mem_range.1 hjStar_mem
  have hT_min : T jStar ≤ 4 * η t := by
    have hmul : ((K t - 2 : ℕ) : ℝ) * T jStar ≤ 2 * D t := by
      calc ((K t - 2 : ℕ) : ℝ) * T jStar
          = ∑ _j ∈ Finset.range (K t - 2), T jStar := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (K t - 2), T j :=
            Finset.sum_le_sum fun j hj ↦ hjStar_min j hj
        _ ≤ 2 * D t := hT_sum
    have hK_le : (K t : ℝ) ≤ 2 * ((K t - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K t ≤ 2 * (K t - 2))
    have hK2 : (K t : ℝ) / 2 * T jStar ≤ 2 * D t := by
      have h1 := mul_le_mul_of_nonneg_right hK_le (hT_nn jStar)
      linarith
    have hdiv : (K t : ℝ) * T jStar ≤ 4 * D t := by linarith
    dsimp only [η]
    rw [← mul_div_assoc, le_div_iff₀ hKt_pos]
    linarith
  let kStar := jStar + 2
  have hkStar_ge2 : 2 ≤ kStar := by dsimp only [kStar]; omega
  have hkStar_mem : kStar ∈ Set.Icc 1 (K t) := ⟨by omega, by dsimp only [kStar]; omega⟩
  have hT_k : β t (kStar + 1) / 4 * ‖x t (kStar + 1) - x t kStar‖ ^ 2 +
      θ₀ / 16 * (‖y t (kStar + 1) - y t kStar‖ ^ 2 + ‖y t kStar - y t (kStar - 1)‖ ^ 2 +
        ‖y t (kStar - 1) - y t (kStar - 2)‖ ^ 2) ≤ 4 * η t := by
    simpa [T, kStar, show jStar + 2 - 1 = jStar + 1 from rfl,
      show jStar + 2 - 2 = jStar from rfl] using hT_min
  have hβ_k : β₀ ≤ β t (kStar + 1) := ((hbt.inner_seq t).beta_bounds kStar).1
  have hβ_dx_sq : β t (kStar + 1) * ‖x t (kStar + 1) - x t kStar‖ ^ 2 ≤ 16 * η t := by
    have hnn : 0 ≤ θ₀ / 16 * (‖y t (kStar + 1) - y t kStar‖ ^ 2 +
        ‖y t kStar - y t (kStar - 1)‖ ^ 2 +
        ‖y t (kStar - 1) - y t (kStar - 2)‖ ^ 2) := by positivity
    linarith
  have hdy_sum_nn : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      β t (kStar + 1) / 4 * ‖x t (kStar + 1) - x t kStar‖ ^ 2 +
        θ₀ / 16 * (a + b + c) ≤ 4 * η t →
      a ≤ 64 / θ₀ * η t ∧ b ≤ 64 / θ₀ * η t ∧ c ≤ 64 / θ₀ * η t := fun a b c ha hb hc htot ↦ by
    have hβ1 : 0 ≤ β t (kStar + 1) / 4 * ‖x t (kStar + 1) - x t kStar‖ ^ 2 := by
      have := hβ₀.le.trans hβ_k; positivity
    have hθa : θ₀ * a ≤ 64 * η t := by linarith [mul_nonneg hθ₀.le hb, mul_nonneg hθ₀.le hc]
    have hθb : θ₀ * b ≤ 64 * η t := by linarith [mul_nonneg hθ₀.le ha, mul_nonneg hθ₀.le hc]
    have hθc : θ₀ * c ≤ 64 * η t := by linarith [mul_nonneg hθ₀.le ha, mul_nonneg hθ₀.le hb]
    refine ⟨?_, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, le_div_iff₀ hθ₀] <;> linarith
  obtain ⟨hdy1_sq, hdy0_sq, hdym1_sq⟩ := hdy_sum_nn _ _ _ (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) hT_k
  refine ⟨t, kStar, hkStar_mem, P.isEpsKKTPoint_of_zeta_ge_step hbt hsmooth hxS hyS hCx_conv hSx_sub
    hf_diff hF_diff
    (fun u hu v hv ↦ (hf_lip_Cx u hu v hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun u hu v hv ↦ (hF_lip_Cx u hu v hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    hlips hNBar_mem htrans hlam' hB'_nn hMF' hMF'_nn
    hBβ₁'_nn hBβ₀'_nn hLfC_nn hLFC_nn hβMax_le' hkStar_ge2 hρη_le hβ_dx_sq hdy1_sq
    hdy0_sq hdym1_sq htF htY ?_⟩
  simpa only [errX, dxBound, dlBound, dyBound, termBeta, termDF1, termDF2] using htX

end ConstrainedOptProblem

end

end Papers.arxiv_2503_01060


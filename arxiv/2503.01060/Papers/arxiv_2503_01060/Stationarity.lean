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

public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2503_01060.SubdiffBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Relaxed Descent and Global Asymptotic Stationarity for iL-ADMM (`arXiv:2503.01060v1`)

Relaxed first-block descent (Remark 3), equivalence between augmented-Lagrangian criticality
and KKT stationarity, uniform finite lower bounds and step-sum bounds on the Lyapunov potential,
vanishing step sizes, and global asymptotic stationarity of cluster points (Theorem 1).

## Main declarations

- `Papers.arxiv_2503_01060.ConstrainedOptProblem.augLagReal_descent_x_of_relaxed_descent`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.lyapunov_decrease_of_relaxed_descent`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.lyapunov_decrease_of_relaxed_descent_ge`:
  relaxed first-block descent and Lyapunov decrease.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.mem_crit_augLag_iff_isKKTWith`:
  criticality of `L_ρ` equals KKT stationarity.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.exists_lyapunovReal_lowerBound`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.sum_steps_sq_le_lyapunov_gap`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.tendsto_steps_zero_of_isILADMMSeq`:
  lower bound on `P_k`, telescoping step-square bound, and vanishing primal-dual steps.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.isKKTPoint_of_mem_clusterSet_augLag`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem`
    `.isKKTPoint_of_mem_clusterSet_augLag_of_continuousAt`:
  every cluster point where `g` is continuous within `Sx` is a critical point of `L_ρ` and a KKT
  point of `P`.

## Source correspondence

Formalizes Section 3 (`optimal`) and Section 4.1 (`unused_lemma`) of `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped Topology RealInnerProductSpace

public section

/-! ### Private Product-Space and Telescoping Helpers -/

private noncomputable def pdProdEquiv {n p m : ℕ} : PrimalDualSpace n p m ≃L[ℝ]
    (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).trans
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p))
        (EuclideanSpace ℝ (Fin m))))

private noncomputable def pdXCLM {n p m : ℕ} :
    PrimalDualSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ _ _).comp pdProdEquiv.toContinuousLinearMap

private noncomputable def pdYCLM {n p m : ℕ} :
    PrimalDualSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _).comp
      pdProdEquiv.toContinuousLinearMap)

private noncomputable def pdLamCLM {n p m : ℕ} :
    PrimalDualSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _).comp
      pdProdEquiv.toContinuousLinearMap)

private lemma sum_range_sub_eq (f : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (f i - f (i + 1)) = f 0 - f K := by
  induction K with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

private lemma dual_step_sq_bound_of {θ₀ θMax σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {y : ℕ → EuclideanSpace ℝ (Fin p)} {lam : ℕ → EuclideanSpace ℝ (Fin m)} {θ : ℕ → ℝ}
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hθ₀ : 0 < θ₀) (hy_Y : ∀ j, y j ∈ P.Y)
    (hyS : ∀ j, y j ∈ Sy) (hθ_bounds : ∀ j, θ₀ ≤ θ (j + 1) ∧ θ (j + 1) ≤ θMax)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ j, -gradient P.h (y j) - matrixCLM P.G.transpose (lam (j + 1)) -
      θ (j + 1) • (y (j + 1) - y j) ∈ NBar (y (j + 1)))
    (htrans : P.HasUniformTransversality Sy σ) {k : ℕ} (hk : 1 ≤ k) :
    ‖lam (k + 1) - lam k‖ ^ 2 ≤
      2 * ((θ (k + 1) + κ) ^ 2 / σ ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        2 * ((θ k + Lh) ^ 2 / σ ^ 2) * ‖y k - y (k - 1)‖ ^ 2 := by
  rw [hasLipschitzNormalCone_iff] at hlips; rw [hasUniformTransversality_iff] at htrans
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  set w1 := -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
    θ (k + 1) • (y (k + 1) - y k)
  set w0 := -gradient P.h (y (k - 1)) - matrixCLM P.G.transpose (lam k) -
    θ k • (y k - y (k - 1))
  have hw0_mem : w0 ∈ NBar (y k) := by simpa only [w0, hk_eq] using hNBar_mem (k - 1)
  have hY0 := hlips.2.1 (y k) (hy_Y k); have hY1 := hlips.2.1 (y (k + 1)) (hy_Y (k + 1))
  have hinf_le : Metric.infDist w0 (NBar (y (k + 1))) ≤ κ * ‖y (k + 1) - y k‖ := by
    have hhd := hlips.2.2 (y k) (hy_Y k) (y (k + 1)) (hy_Y (k + 1)); rw [norm_sub_rev] at hhd
    exact (Metric.infDist_le_hausdorffDist_of_mem hw0_mem
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hY0.1 hY1.1 hY0.2.1 hY1.2.1)).trans hhd
  have hθ1_nn : 0 ≤ θ (k + 1) := hθ₀.le.trans (hθ_bounds k).1
  have hθ0_nn : 0 ≤ θ k := hθ₀.le.trans (hk_eq ▸ (hθ_bounds (k - 1)).1)
  have hmul_le : σ * ‖lam (k + 1) - lam k‖ ≤
      (κ + θ (k + 1)) * ‖y (k + 1) - y k‖ + (θ k + Lh) * ‖y k - y (k - 1)‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨wT, hwT_mem, hwT_dist⟩ :=
      (Metric.infDist_lt_iff hY1.1).1 (hinf_le.trans_lt (lt_add_of_pos_right _ hε))
    rw [dist_eq_norm] at hwT_dist
    have hid : matrixCLM P.G.transpose (lam (k + 1) - lam k) + (w1 - wT) =
        (w0 - wT) - (gradient P.h (y k) - gradient P.h (y (k - 1))) -
          θ (k + 1) • (y (k + 1) - y k) + θ k • (y k - y (k - 1)) := by
      rw [map_sub]; dsimp only [w1, w0]; abel
    have htr := htrans.2 (y (k + 1)) (hyS (k + 1)) (lam (k + 1) - lam k)
      w1 (hY1.2.2 (hNBar_mem k)) wT (hY1.2.2 hwT_mem)
    have h1 := norm_add_le ((w0 - wT) - (gradient P.h (y k) - gradient P.h (y (k - 1))) -
      θ (k + 1) • (y (k + 1) - y k)) (θ k • (y k - y (k - 1)))
    have h2 := norm_sub_le ((w0 - wT) - (gradient P.h (y k) - gradient P.h (y (k - 1))))
      (θ (k + 1) • (y (k + 1) - y k))
    have h3 := norm_sub_le (w0 - wT) (gradient P.h (y k) - gradient P.h (y (k - 1)))
    rw [← hid] at h1; rw [norm_smul, Real.norm_of_nonneg hθ1_nn] at h2
    rw [norm_smul, Real.norm_of_nonneg hθ0_nn] at h1
    linarith [hsmooth.lip_grad_h (y k) (hyS k) (y (k - 1)) (hyS (k - 1))]
  set a := (κ + θ (k + 1)) * ‖y (k + 1) - y k‖ / σ; set b := (θ k + Lh) * ‖y k - y (k - 1)‖ / σ
  have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg (by linarith [hlips.1]) (norm_nonneg _))
    hsmooth.sigma_pos.le
  have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg (by linarith [hsmooth.Lh_pos]) (norm_nonneg _))
    hsmooth.sigma_pos.le
  have hsq := sq_le_sq' (by linarith [norm_nonneg (lam (k + 1) - lam k)])
    (by rw [← add_div, le_div_iff₀ hsmooth.sigma_pos]; linarith : ‖lam (k + 1) - lam k‖ ≤ a + b)
  nlinarith [sq_nonneg (a - b), show 2 * a ^ 2 + 2 * b ^ 2 =
    2 * ((θ (k + 1) + κ) ^ 2 / σ ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
      2 * ((θ k + Lh) ^ 2 / σ ^ 2) * ‖y k - y (k - 1)‖ ^ 2 by dsimp only [a, b]; ring]

/-! ### Section 1: Relaxed First-Block Descent (Remark 3) -/

/-- Descent of the real augmented Lagrangian with respect to the first primal block under the
relaxed first-block descent condition with tolerance `(α / 4) ‖x_{k+1} - x_k‖²`. -/
theorem augLagReal_descent_x_of_relaxed_descent {ρ α : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β : ℕ → ℝ} {k : ℕ}
    (hρ : 0 < ρ) (hx0 : x k ∈ Convex.effectiveDomain P.g)
    (hx1 : x (k + 1) ∈ Convex.effectiveDomain P.g)
    (hcurv : P.psiRho ρ (x (k + 1)) (y k) (lam k) -
      P.linearizePsi ρ (x (k + 1)) (y k) (lam k) (x k) ≤
      β (k + 1) / 4 * ‖x (k + 1) - x k‖ ^ 2)
    (hdesc : P.linAugLag ρ (x (k + 1)) (y k) (lam k) (x k) (y k) +
      ((β (k + 1) / 2 * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤
      P.linAugLag ρ (x k) (y k) (lam k) (x k) (y k) +
        ((α / 4 * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal)) :
    P.augLagReal ρ (x (k + 1)) (y k) (lam k) ≤
      P.augLagReal ρ (x k) (y k) (lam k) - (β (k + 1) - α) / 4 * ‖x (k + 1) - x k‖ ^ 2 := by
  have hdom1 := Convex.mem_effectiveDomain_iff.1 hx1
  have hdom0 := Convex.mem_effectiveDomain_iff.1 hx0
  rw [linAugLag_def, linAugLag_def, (EReal.coe_toReal hdom1.2 hdom1.1).symm,
    (EReal.coe_toReal hdom0.2 hdom0.1).symm, linearizeScalar_self, linearizeScalar_self,
    linearizeMap_self, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hdesc
  set dx := x (k + 1) - x k; set r := P.residual (x k) (y k); set dF := fderiv ℝ P.F (x k) dx
  have hr_eq : P.F (x k) + matrixCLM P.G (y k) = r := (P.residual_def (x k) (y k)).symm
  have hlinF : linearizeMap P.F (x (k + 1)) (x k) + matrixCLM P.G (y k) = r + dF := by
    rw [linearizeMap_def, ← hr_eq, add_right_comm]
  have hadj : ⟪P.gradXPsiRho ρ (x k) (y k) (lam k), dx⟫ =
      ⟪gradient P.f (x k), dx⟫ + ⟪lam k, dF⟫ + ρ * ⟪r, dF⟫ := by
    rw [gradXPsiRho_def, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      inner_add_left, inner_smul_left]; simp only [conj_trivial, dF, r]; ring
  rw [linearizeScalar_def, hlinF, inner_add_right, norm_add_sq_real r dF, hr_eq] at hdesc
  have hF_nn : 0 ≤ ρ / 2 * ‖dF‖ ^ 2 := by positivity
  rw [linearizePsi_def] at hcurv; rw [augLagReal_def, augLagReal_def]; linarith

/-- Sufficient decrease of the Lyapunov potential under the relaxed first-block descent condition,
replacing `β (k + 1)` by `β (k + 1) - α`. -/
theorem lyapunov_decrease_of_relaxed_descent {ρ θ₀ θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hρ : 0 < ρ) (hθ₀ : 0 < θ₀) (hx_dom : ∀ j, x j ∈ Convex.effectiveDomain P.g)
    (hy_Y : ∀ j, y j ∈ P.Y)
    (hθ_bounds : ∀ j, θ₀ ≤ θ (j + 1) ∧ θ (j + 1) ≤ θMax)
    (hstep4_curv : ∀ j, P.psiRho ρ (x (j + 1)) (y j) (lam j) -
      P.linearizePsi ρ (x (j + 1)) (y j) (lam j) (x j) ≤
      β (j + 1) / 4 * ‖x (j + 1) - x j‖ ^ 2)
    (hstep4_desc : ∀ j, P.linAugLag ρ (x (j + 1)) (y j) (lam j) (x j) (y j) +
      ((β (j + 1) / 2 * ‖x (j + 1) - x j‖ ^ 2 : ℝ) : EReal) ≤
      P.linAugLag ρ (x j) (y j) (lam j) (x j) (y j) +
        ((α / 4 * ‖x (j + 1) - x j‖ ^ 2 : ℝ) : EReal))
    (hstep5_min : ∀ j, IsMinOn
      (fun y' ↦ P.linAugLag ρ (x (j + 1)) y' (lam j) (x (j + 1)) (y j) +
        ((θ (j + 1) / 2 * ‖y' - y j‖ ^ 2 : ℝ) : EReal)) P.Y (y (j + 1)))
    (hstep5_curv : ∀ j, P.h (y (j + 1)) - linearizeScalar P.h (y (j + 1)) (y j) ≤
      θ (j + 1) / 4 * ‖y (j + 1) - y j‖ ^ 2)
    (hstep6_dual : ∀ j, lam (j + 1) = lam j + ρ • P.residual (x (j + 1)) (y (j + 1)))
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hyS : ∀ j, y j ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ j, -gradient P.h (y j) - matrixCLM P.G.transpose (lam (j + 1)) -
      θ (j + 1) • (y (j + 1) - y j) ∈ NBar (y (j + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    (hρ_thresh : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ) {k : ℕ} (hk : 1 ≤ k) :
    P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4) -
      P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) ≤
      -((β (k + 1) - α) / 4) * ‖x (k + 1) - x k‖ ^ 2 -
        θ (k + 1) / 16 * ‖y (k + 1) - y k‖ ^ 2 - θ k / 16 * ‖y k - y (k - 1)‖ ^ 2 := by
  have hdx := P.augLagReal_descent_x_of_relaxed_descent hρ (hx_dom k) (hx_dom (k + 1))
    (hstep4_curv k) (hstep4_desc k)
  have hdy : P.augLagReal ρ (x (k + 1)) (y (k + 1)) (lam k) ≤
      P.augLagReal ρ (x (k + 1)) (y k) (lam k) - θ (k + 1) / 4 * ‖y (k + 1) - y k‖ ^ 2 := by
    have hmin : P.linAugLag ρ (x (k + 1)) (y (k + 1)) (lam k) (x (k + 1)) (y k) +
        ((θ (k + 1) / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
        P.linAugLag ρ (x (k + 1)) (y k) (lam k) (x (k + 1)) (y k) +
          ((θ (k + 1) / 2 * ‖y k - y k‖ ^ 2 : ℝ) : EReal) := hstep5_min k (hy_Y k)
    have hdom1 := Convex.mem_effectiveDomain_iff.1 (hx_dom (k + 1))
    rw [linAugLag_def, linAugLag_def, (EReal.coe_toReal hdom1.2 hdom1.1).symm,
      linearizeScalar_self, linearizeScalar_self, linearizeMap_self, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    have hcurv := hstep5_curv k
    rw [augLagReal_def, augLagReal_def, psiRho_def, psiRho_def, residual_def, residual_def]
    linarith
  have hdlam_diff : P.augLagReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
      P.augLagReal ρ (x (k + 1)) (y (k + 1)) (lam k) = 1 / ρ * ‖lam (k + 1) - lam k‖ ^ 2 := by
    rw [augLagReal_def, augLagReal_def, psiRho_def, psiRho_def]
    have hstep : lam (k + 1) - lam k = ρ • P.residual (x (k + 1)) (y (k + 1)) := by
      rw [hstep6_dual k, add_sub_cancel_left]
    have hinner : ⟪lam (k + 1), P.residual (x (k + 1)) (y (k + 1))⟫ -
        ⟪lam k, P.residual (x (k + 1)) (y (k + 1))⟫ = 1 / ρ * ‖lam (k + 1) - lam k‖ ^ 2 := by
      rw [← inner_sub_left, hstep, inner_smul_left, norm_smul, Real.norm_of_nonneg hρ.le,
        real_inner_self_eq_norm_sq, conj_trivial]; field_simp [hρ.ne']
    linarith
  have hdlam_div : 1 / ρ * ‖lam (k + 1) - lam k‖ ^ 2 ≤
      2 * (θ (k + 1) + κ) ^ 2 / (ρ * σ ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        2 * (θ k + Lh) ^ 2 / (ρ * σ ^ 2) * ‖y k - y (k - 1)‖ ^ 2 := by
    convert mul_le_mul_of_nonneg_left
      (P.dual_step_sq_bound_of hsmooth hθ₀ hy_Y hyS hθ_bounds hlips hNBar_mem htrans hk)
      (one_div_nonneg.2 hρ.le) using 1; ring
  have hρ_mul : 32 * (θMax + max Lh κ) ^ 2 ≤ ρ * (θ₀ * σ ^ 2) :=
    (div_le_iff₀ (mul_pos hθ₀ (sq_pos_of_pos hsmooth.sigma_pos))).1
      (rhoThreshold_def θMax Lh κ θ₀ σ ▸ hρ_thresh)
  obtain ⟨hθ0_lo, hθ0_hi⟩ := hθ_bounds (k - 1); rw [Nat.sub_add_cancel hk] at hθ0_lo hθ0_hi
  have hκ_pos := (hasLipschitzNormalCone_iff.1 hlips).1
  have hden_pos : 0 < ρ * σ ^ 2 := mul_pos hρ (sq_pos_of_pos hsmooth.sigma_pos)
  have hcoeff : ∀ {θval c : ℝ}, θ₀ ≤ θval → θval ≤ θMax → 0 ≤ θval + c →
      θval + c ≤ θMax + max Lh κ → 2 * (θval + c) ^ 2 / (ρ * σ ^ 2) ≤ θval / 16 :=
    fun hlo hhi h0 h1 ↦ by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 16)]
      nlinarith [mul_le_mul_of_nonneg_right hlo hden_pos.le]
  have hy1 := mul_le_mul_of_nonneg_right (hcoeff (hθ_bounds k).1 (hθ_bounds k).2
    (by linarith [hθ₀, (hθ_bounds k).1, hκ_pos]) (add_le_add (hθ_bounds k).2 (le_max_right _ _)))
    (sq_nonneg ‖y (k + 1) - y k‖)
  have hy0 := mul_le_mul_of_nonneg_right (hcoeff hθ0_lo hθ0_hi
    (by linarith [hθ₀, hθ0_lo, hsmooth.Lh_pos]) (add_le_add hθ0_hi (le_max_left _ _)))
    (sq_nonneg ‖y k - y (k - 1)‖)
  rw [lyapunovReal_def, lyapunovReal_def]; linarith

/-- Under `β₀ + α ≤ β (k + 1)`, the relaxed first-block Lyapunov decrease recovers the full
`-(β₀/4)` quadratic descent in `x_{k+1} - x_k`. -/
theorem lyapunov_decrease_of_relaxed_descent_ge {ρ β₀ θ₀ θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hρ : 0 < ρ) (hθ₀ : 0 < θ₀) (hx_dom : ∀ j, x j ∈ Convex.effectiveDomain P.g)
    (hy_Y : ∀ j, y j ∈ P.Y)
    (hθ_bounds : ∀ j, θ₀ ≤ θ (j + 1) ∧ θ (j + 1) ≤ θMax) (hβ_ge : ∀ j, β₀ + α ≤ β (j + 1))
    (hstep4_curv : ∀ j, P.psiRho ρ (x (j + 1)) (y j) (lam j) -
      P.linearizePsi ρ (x (j + 1)) (y j) (lam j) (x j) ≤
      β (j + 1) / 4 * ‖x (j + 1) - x j‖ ^ 2)
    (hstep4_desc : ∀ j, P.linAugLag ρ (x (j + 1)) (y j) (lam j) (x j) (y j) +
      ((β (j + 1) / 2 * ‖x (j + 1) - x j‖ ^ 2 : ℝ) : EReal) ≤
      P.linAugLag ρ (x j) (y j) (lam j) (x j) (y j) +
        ((α / 4 * ‖x (j + 1) - x j‖ ^ 2 : ℝ) : EReal))
    (hstep5_min : ∀ j, IsMinOn
      (fun y' ↦ P.linAugLag ρ (x (j + 1)) y' (lam j) (x (j + 1)) (y j) +
        ((θ (j + 1) / 2 * ‖y' - y j‖ ^ 2 : ℝ) : EReal)) P.Y (y (j + 1)))
    (hstep5_curv : ∀ j, P.h (y (j + 1)) - linearizeScalar P.h (y (j + 1)) (y j) ≤
      θ (j + 1) / 4 * ‖y (j + 1) - y j‖ ^ 2)
    (hstep6_dual : ∀ j, lam (j + 1) = lam j + ρ • P.residual (x (j + 1)) (y (j + 1)))
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hyS : ∀ j, y j ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ j, -gradient P.h (y j) - matrixCLM P.G.transpose (lam (j + 1)) -
      θ (j + 1) • (y (j + 1) - y j) ∈ NBar (y (j + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    (hρ_thresh : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ) {k : ℕ} (hk : 1 ≤ k) :
    P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4) -
      P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) ≤
      -(β₀ / 4) * ‖x (k + 1) - x k‖ ^ 2 -
        θ (k + 1) / 16 * ‖y (k + 1) - y k‖ ^ 2 - θ k / 16 * ‖y k - y (k - 1)‖ ^ 2 := by
  have hdec := P.lyapunov_decrease_of_relaxed_descent hρ hθ₀ hx_dom hy_Y hθ_bounds hstep4_curv
    hstep4_desc hstep5_min hstep5_curv hstep6_dual hsmooth hyS hlips hNBar_mem htrans hρ_thresh hk
  have hβk : β₀ ≤ β (k + 1) - α := by linarith [hβ_ge k]
  nlinarith [sq_nonneg ‖x (k + 1) - x k‖]

/-! ### Section 2: Stationarity Equivalence, Lyapunov Lower Bound, and Cluster Stationarity -/

/-- A point `(x*, y*, λ*) ∈ dom g × Y × ℝ^m` is a critical point of the augmented Lagrangian
`L_ρ` (`0 ∈ ∂L_ρ(x*, y*, λ*)`) if and only if `(x*, y*, λ*)` satisfies the KKT conditions. -/
theorem mem_crit_augLag_iff_isKKTWith (ρ : ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin p)}
    {lamStar : EuclideanSpace ℝ (Fin m)} (hx : xStar ∈ Convex.effectiveDomain P.g)
    (hy : yStar ∈ P.Y)
    (hf : ContDiffAt ℝ 1 P.f xStar) (hh : ContDiffAt ℝ 1 P.h yStar)
    (hF : ContDiffAt ℝ 1 P.F xStar) :
    (0 : PrimalDualSpace n p m) ∈
        VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) (pdMk xStar yStar lamStar) ↔
      P.IsKKTWith xStar yStar lamStar := by
  rw [← pdMk_zero, P.mem_innerLimitingSubdiff_augLag_iff ρ hx hy hf hh hF, isKKTWith_iff]
  constructor
  · rintro ⟨hgx, hgy, hres⟩; have hres' : P.residual xStar yStar = 0 := hres.symm
    rw [gradXPsiRho_def, hres', smul_zero, add_zero, zero_sub, neg_add, ← sub_eq_add_neg] at hgx
    rw [gradYPsiRho_def, hres', smul_zero, add_zero, zero_sub, neg_add, ← sub_eq_add_neg] at hgy
    exact ⟨hx, hy, hf.differentiableAt one_ne_zero, hh.differentiableAt one_ne_zero,
      hF.differentiableAt one_ne_zero, hgx, hgy, hres'⟩
  · rintro ⟨_, _, _, _, _, hgx, hgy, hres⟩; refine ⟨?_, ?_, hres.symm⟩
    · rwa [gradXPsiRho_def, hres, smul_zero, add_zero, zero_sub, neg_add, ← sub_eq_add_neg]
    · rwa [gradYPsiRho_def, hres, smul_zero, add_zero, zero_sub, neg_add, ← sub_eq_add_neg]

/-- Existence of a uniform finite lower bound `PBar ≤ P_k` (`k ≥ 1`) on the Lyapunov merit
sequence when `g` is lower semicontinuous on compact `Sx`, `f` and `h` are continuous on `Sx` and
`Sy`, the dual iterates are bounded, `0 < ρ`, and `0 ≤ θ k` for `1 ≤ k`. -/
theorem exists_lyapunovReal_lowerBound {ρ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))} {σ Lf Lh LF : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {θ : ℕ → ℝ}
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy)
    (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B) (hg_lsc : LowerSemicontinuousOn P.g Sx)
    (hf_cont : ContinuousOn P.f Sx) (hh_cont : ContinuousOn P.h Sy)
    (hρ : 0 < ρ) (hθ : ∀ k, 1 ≤ k → 0 ≤ θ k) :
    ∃ PBar : ℝ, ∀ k, 1 ≤ k →
      PBar ≤ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) := by
  obtain ⟨B, hB⟩ := hlam_bdd
  obtain ⟨x_g, hx_g, hg_min⟩ := hg_lsc.exists_isMinOn ⟨x 1, hxS 1⟩ hsmooth.compact_Sx
  obtain ⟨x_f, _, hf_min⟩ := hsmooth.compact_Sx.exists_isMinOn ⟨x 1, hxS 1⟩ hf_cont
  obtain ⟨y_h, _, hh_min⟩ := hsmooth.compact_Sy.exists_isMinOn ⟨y 1, hyS 1⟩ hh_cont
  refine ⟨(P.g x_g).toReal + P.h y_h + P.f x_f - 1 / (2 * ρ) * B ^ 2, fun k hk ↦ ?_⟩
  have hdg := Convex.mem_effectiveDomain_iff.1 (hsmooth.Sx_sub_dom hx_g)
  have hdk := Convex.mem_effectiveDomain_iff.1 (hsmooth.Sx_sub_dom (hxS k))
  have hg_le : (P.g x_g).toReal ≤ (P.g (x k)).toReal := by
    have hle : P.g x_g ≤ P.g (x k) := hg_min (hxS k)
    rwa [← EReal.coe_toReal hdg.2 hdg.1, ← EReal.coe_toReal hdk.2 hdk.1,
      EReal.coe_le_coe_iff] at hle
  have hf_le : P.f x_f ≤ P.f (x k) := hf_min (hxS k)
  have hh_le : P.h y_h ≤ P.h (y k) := hh_min (hyS k)
  have hsq : 0 ≤ ρ / 2 * ‖P.residual (x k) (y k) + ρ⁻¹ • lam k‖ ^ 2 := by positivity
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
    real_inner_comm] at hsq
  have hre : ρ / 2 * (‖P.residual (x k) (y k)‖ ^ 2 +
      2 * (ρ⁻¹ * ⟪lam k, P.residual (x k) (y k)⟫) + (ρ⁻¹ * ‖lam k‖) ^ 2) =
      ⟪lam k, P.residual (x k) (y k)⟫ + ρ / 2 * ‖P.residual (x k) (y k)‖ ^ 2 +
      1 / (2 * ρ) * ‖lam k‖ ^ 2 := by field_simp [hρ.ne']; ring
  have h2 := mul_le_mul_of_nonneg_left
    (sq_le_sq' (by linarith [norm_nonneg (lam k), hB k]) (hB k)) (by positivity : 0 ≤ 1 / (2 * ρ))
  have hquad_y := mul_nonneg (show 0 ≤ θ k / 4 / 2 by linarith [hθ k hk])
    (sq_nonneg ‖y k - y (k - 1)‖)
  rw [lyapunovReal_def, augLagReal_def, psiRho_def]; linarith

/-- Telescoping bound on the sum of squared primal steps over `i ∈ Finset.range K` in terms of
the Lyapunov gap `P₁ - PBar`. -/
theorem sum_steps_sq_le_lyapunov_gap {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ PBar : ℝ}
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
      PBar ≤ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4)) (K : ℕ) :
    ∑ i ∈ Finset.range K,
        (β₀ / 4 * ‖x (i + 2) - x (i + 1)‖ ^ 2 +
          θ₀ / 16 * ‖y (i + 2) - y (i + 1)‖ ^ 2 +
          θ₀ / 16 * ‖y (i + 1) - y i‖ ^ 2) ≤
      P.lyapunovReal ρ (x 1) (y 1) (lam 1) (y 0) (θ 1 / 4) - PBar := by
  let Q : ℕ → ℝ := fun i ↦
    P.lyapunovReal ρ (x (i + 1)) (y (i + 1)) (lam (i + 1)) (y i) (θ (i + 1) / 4)
  have hsum_le : ∑ i ∈ Finset.range K, (β₀ / 4 * ‖x (i + 2) - x (i + 1)‖ ^ 2 +
      θ₀ / 16 * ‖y (i + 2) - y (i + 1)‖ ^ 2 + θ₀ / 16 * ‖y (i + 1) - y i‖ ^ 2) ≤
      ∑ i ∈ Finset.range K, (Q i - Q (i + 1)) := Finset.sum_le_sum fun i _ ↦ by
    have hdec := P.lyapunov_decrease hseq hsmooth hyS hlips hNBar_mem htrans hρ (Nat.succ_pos i)
    rw [show i.succ + 1 = i + 2 from rfl, show i.succ = i + 1 from rfl, Nat.add_sub_cancel]
      at hdec
    have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (hseq.beta_bounds (i + 1)).1 (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg ‖x (i + 2) - x (i + 1)‖)
    have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (hseq.theta_bounds (i + 1)).1 (by norm_num : (0 : ℝ) ≤ 16))
      (sq_nonneg ‖y (i + 2) - y (i + 1)‖)
    have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (hseq.theta_bounds i).1 (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg ‖y (i + 1) - y i‖)
    change _ ≤ Q i - Q (i + 1); dsimp only [Q]; linarith
  rw [sum_range_sub_eq Q K] at hsum_le
  have hPK : PBar ≤ Q K := by simpa only [Nat.add_sub_cancel] using hP_lb (K + 1) (Nat.succ_pos K)
  change _ ≤ Q 0 - PBar; linarith

/-- Consecutive primal and primal-dual iterate differences converge to `0` along any iL-ADMM
sequence whose Lyapunov sequence is bounded below. -/
theorem tendsto_steps_zero_of_isILADMMSeq {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ PBar : ℝ}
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
      PBar ≤ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4)) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
        pdMk (x k) (y k) (lam k)‖) atTop (𝓝 0) := by
  have hβ := hseq.beta0_pos; have hθ := hseq.theta0_pos
  let a : ℕ → ℝ := fun i ↦ β₀ / 4 * ‖x (i + 2) - x (i + 1)‖ ^ 2 +
    θ₀ / 16 * ‖y (i + 2) - y (i + 1)‖ ^ 2 + θ₀ / 16 * ‖y (i + 1) - y i‖ ^ 2
  have ha0 : Tendsto a atTop (𝓝 0) := (summable_of_sum_range_le (fun i ↦ by positivity) fun K ↦
    P.sum_steps_sq_le_lyapunov_gap hseq hsmooth hyS hlips hNBar_mem htrans hρ
      hP_lb K).tendsto_atTop_zero
  have hsq_zero : ∀ {f : ℕ → ℝ} {c : ℝ}, (∀ k, 0 ≤ f k) → 0 < c → (∀ i, c * f i ^ 2 ≤ a i) →
      Tendsto f atTop (𝓝 0) := fun {f c} hnn hc hle ↦ by
    have hf2 : Tendsto (fun k ↦ f k ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
        (by simpa [zero_mul] using ha0.const_mul c⁻¹)
      have := mul_le_mul_of_nonneg_left (hle i) (inv_nonneg.2 hc.le)
      have heq : c⁻¹ * (c * f i ^ 2) = f i ^ 2 := by field_simp [hc.ne']
      linarith
    simpa only [Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hf2).congr fun k ↦ Real.sqrt_sq (hnn k)
  have hdx_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hsq_zero (fun _ ↦ norm_nonneg _) (by positivity : 0 < β₀ / 4) fun i ↦ by
      have : 0 ≤ θ₀ / 16 * ‖y (i + 2) - y (i + 1)‖ ^ 2 + θ₀ / 16 * ‖y (i + 1) - y i‖ ^ 2 := by
        positivity
      dsimp only [a]; linarith
  have hdy_zero : Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) :=
    hsq_zero (fun _ ↦ norm_nonneg _) (by positivity : 0 < θ₀ / 16) fun i ↦ by
      have : 0 ≤ β₀ / 4 * ‖x (i + 2) - x (i + 1)‖ ^ 2 + θ₀ / 16 * ‖y (i + 2) - y (i + 1)‖ ^ 2 := by
        positivity
      dsimp only [a]; linarith
  have hdl_zero : Tendsto (fun k ↦ ‖lam (k + 1) - lam k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (by
      simpa [mul_zero, add_zero, zero_div] using (((hdy_zero.comp
        (tendsto_add_atTop_nat 1)).const_mul (κ + θMax)).add
        (hdy_zero.const_mul (θMax + Lh))).div_const σ)
    have hbd := P.dual_step_bound hseq hsmooth hyS hlips hNBar_mem htrans (Nat.succ_pos j)
    rw [show j.succ + 1 = j + 2 from rfl, show j.succ = j + 1 from rfl, Nat.add_sub_cancel] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (by linarith [(hseq.theta_bounds (j + 1)).2]) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith [(hseq.theta_bounds j).2]) (norm_nonneg _)))
      hsmooth.sigma_pos.le)
  refine ⟨hdx_zero, hdy_zero, squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa [add_zero] using (hdx_zero.add hdy_zero).add hdl_zero)⟩
  rw [pdMk_sub_pdMk]; exact norm_pdMk_le_add _ _ _

/-- Every cluster point `z* = (x*, y*, λ*)` of a bounded iL-ADMM iterate sequence where `g` is
lower semicontinuous on compact `Sx` and continuous within `Sx` at `x*` is a critical point of the
augmented Lagrangian `L_ρ` and a KKT point of `P`. -/
theorem isKKTPoint_of_mem_clusterSet_augLag {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ} {zStar : PrimalDualSpace n p m}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy) (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ) (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)
    (hf_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.f x') (hh_diff : ∀ y' ∈ Sy, ContDiffAt ℝ 1 P.h y')
    (hF_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.F x') (hg_lsc : LowerSemicontinuousOn P.g Sx)
    (hg_cont : ContinuousWithinAt P.g Sx (pdX zStar))
    (hz : zStar ∈ Optimization.clusterSet (fun k ↦ pdMk (x k) (y k) (lam k))) :
    pdX zStar ∈ Sx ∧ pdY zStar ∈ Sy ∧
      (0 : PrimalDualSpace n p m) ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) zStar ∧
      P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧
      P.IsKKTPoint (pdX zStar) (pdY zStar) := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (Optimization.mem_clusterSet_iff.1 hz).tendsto_subseq
  obtain ⟨PBar, hP_lb⟩ := P.exists_lyapunovReal_lowerBound (θ := θ) hsmooth hxS hyS hlam_bdd
    hg_lsc (fun x' hx' ↦ (hf_diff x' hx').continuousAt.continuousWithinAt)
    (fun y' hy' ↦ (hh_diff y' hy').continuousAt.continuousWithinAt) hseq.rho_pos fun k hk ↦ by
      have h := (hseq.theta_bounds (k - 1)).1; rw [Nat.sub_add_cancel hk] at h
      exact hseq.theta0_pos.le.trans h
  obtain ⟨_, _, hdz_zero⟩ :=
    P.tendsto_steps_zero_of_isILADMMSeq hseq hsmooth hyS hlips hNBar_mem htrans hρ hP_lb
  have hxStar_Sx : pdX zStar ∈ Sx := hsmooth.compact_Sx.isClosed.mem_of_tendsto
    ((pdXCLM.continuous.tendsto zStar).comp hφ_lim) (Eventually.of_forall fun j ↦ hxS (φ j))
  have hyStar_Sy : pdY zStar ∈ Sy := hsmooth.compact_Sy.isClosed.mem_of_tendsto
    ((pdYCLM.continuous.tendsto zStar).comp hφ_lim) (Eventually.of_forall fun j ↦ hyS (φ j))
  have hxStar_dom := hsmooth.Sx_sub_dom hxStar_Sx; have hyStar_Y := hsmooth.Sy_sub_Y hyStar_Sy
  obtain ⟨_, _, MF, _, _, hMF_bd⟩ := P.exists_grad_bounds_of_smoothAssump hsmooth
  obtain ⟨B, hB⟩ := hlam_bdd
  obtain ⟨Lψ, _, hψ_lip⟩ := P.exists_gradXPsiRho_lip_on_compact ρ hseq.rho_pos.le hsmooth
    hF_diff hMF_bd ((norm_nonneg (lam 0)).trans (hB 0))
  choose v hv_mem hv_bd using P.subdiff_augLag_bound hseq hsmooth hyS
    (fun j ↦ hf_diff (x j) (hxS j)) (fun j ↦ hh_diff (y j) (hyS j))
    (fun j ↦ hF_diff (x j) (hxS j)) (fun j ↦ hMF_bd (x j) (hxS j)) fun j ↦
      hψ_lip (x (j + 1)) (hxS (j + 1)) (x j) (hxS j) (y (j + 1)) (hyS (j + 1)) (y j) (hyS j)
        (lam (j + 1)) (by simpa [Metric.mem_closedBall, dist_zero_right] using hB (j + 1))
        (lam j) (by simpa [Metric.mem_closedBall, dist_zero_right] using hB j)
  let u : ℕ → PrimalDualSpace n p m := fun j ↦ pdMk (x (φ j + 1)) (y (φ j + 1)) (lam (φ j + 1))
  have hu_lim : Tendsto u atTop (𝓝 zStar) := by
    have hdz_sub : Tendsto (fun j ↦ u j - pdMk (x (φ j)) (y (φ j)) (lam (φ j))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (hdz_zero.comp hφ_mono.tendsto_atTop)
    simpa [u] using hφ_lim.add hdz_sub
  have hv_lim : Tendsto (fun j ↦ v (φ j)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hv_bd (φ j))
      (by simpa [mul_zero] using (hdz_zero.comp hφ_mono.tendsto_atTop).const_mul _))
  have hux := (pdXCLM.continuous.tendsto zStar).comp hu_lim
  have huy := (pdYCLM.continuous.tendsto zStar).comp hu_lim
  have hul := (pdLamCLM.continuous.tendsto zStar).comp hu_lim
  have hres_lim : Tendsto (fun j ↦ P.residual (x (φ j + 1)) (y (φ j + 1))) atTop
      (𝓝 (P.residual (pdX zStar) (pdY zStar))) := by
    simp_rw [residual_def]; exact ((hF_diff (pdX zStar) hxStar_Sx).continuousAt.tendsto.comp
      hux).add (((matrixCLM P.G).continuous.tendsto (pdY zStar)).comp huy)
  have hstar := P.augLag_eq_coe_augLagReal ρ (pdLam zStar) hxStar_dom hyStar_Y
  rw [pdMk_eta] at hstar
  have hval_lim : Tendsto (fun j ↦ (P.augLag ρ (u j)).toReal) atTop
      (𝓝 (P.augLag ρ zStar).toReal) := by
    have hg_toReal := (EReal.tendsto_toReal (Convex.mem_effectiveDomain_iff.1 hxStar_dom).2
      (Convex.mem_effectiveDomain_iff.1 hxStar_dom).1).comp (hg_cont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hux
        (Eventually.of_forall fun j ↦ hxS (φ j + 1))))
    have hpsi : Tendsto (fun j ↦ P.psiRho ρ (x (φ j + 1)) (y (φ j + 1)) (lam (φ j + 1)))
        atTop (𝓝 (P.psiRho ρ (pdX zStar) (pdY zStar) (pdLam zStar))) := by
      simp_rw [psiRho_def]; exact (((hf_diff (pdX zStar) hxStar_Sx).continuousAt.tendsto.comp
        hux).add (hul.inner hres_lim)).add (tendsto_const_nhds.mul ((hres_lim.norm).pow 2))
    have heq_j : ∀ j, (P.augLag ρ (u j)).toReal = (P.g (x (φ j + 1))).toReal +
        P.h (y (φ j + 1)) + P.psiRho ρ (x (φ j + 1)) (y (φ j + 1)) (lam (φ j + 1)) := fun j ↦ by
      rw [P.augLag_eq_coe_augLagReal ρ (lam (φ j + 1)) (hseq.mem_dom (φ j + 1))
        (hseq.mem_Y (φ j + 1)), EReal.toReal_coe, augLagReal_def]
    simp_rw [heq_j, hstar, EReal.toReal_coe, augLagReal_def]
    exact (hg_toReal.add ((hh_diff (pdY zStar) hyStar_Sy).continuousAt.tendsto.comp huy)).add hpsi
  have h0_mem : (0 : PrimalDualSpace n p m) ∈
      VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) zStar := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto
      (hstar ▸ EReal.coe_ne_bot _) (hstar ▸ EReal.coe_ne_top _)
      (fun j ↦ (VariationalAnalysis.mem_innerLimitingSubdiff_iff).1 (hv_mem (φ j)))
      hu_lim hval_lim (by simpa only [Function.comp_def, map_zero] using
        ((innerSL ℝ).continuous.tendsto 0).comp hv_lim)
  have hkkt_with : P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) :=
    (P.mem_crit_augLag_iff_isKKTWith ρ hxStar_dom hyStar_Y (hf_diff (pdX zStar) hxStar_Sx)
      (hh_diff (pdY zStar) hyStar_Sy) (hF_diff (pdX zStar) hxStar_Sx)).1
      (by simpa only [pdMk_eta] using h0_mem)
  exact ⟨hxStar_Sx, hyStar_Sy, h0_mem, hkkt_with, P.isKKTPoint_iff.2 ⟨pdLam zStar, hkkt_with⟩⟩

/-- Corollary of `isKKTPoint_of_mem_clusterSet_augLag` when `g` is `ContinuousAt` at `pdX zStar`.
-/
theorem isKKTPoint_of_mem_clusterSet_augLag_of_continuousAt {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ} {zStar : PrimalDualSpace n p m}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy) (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ) (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)
    (hf_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.f x') (hh_diff : ∀ y' ∈ Sy, ContDiffAt ℝ 1 P.h y')
    (hF_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.F x') (hg_lsc : LowerSemicontinuousOn P.g Sx)
    (hg_cont : ContinuousAt P.g (pdX zStar))
    (hz : zStar ∈ Optimization.clusterSet (fun k ↦ pdMk (x k) (y k) (lam k))) :
    pdX zStar ∈ Sx ∧ pdY zStar ∈ Sy ∧
      (0 : PrimalDualSpace n p m) ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) zStar ∧
      P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧
      P.IsKKTPoint (pdX zStar) (pdY zStar) :=
  P.isKKTPoint_of_mem_clusterSet_augLag hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ
    hf_diff hh_diff hF_diff hg_lsc hg_cont.continuousWithinAt hz

end ConstrainedOptProblem

end

end Papers.arxiv_2503_01060

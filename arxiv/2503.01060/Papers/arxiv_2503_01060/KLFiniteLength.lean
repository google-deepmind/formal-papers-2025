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
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2503_01060.Stationarity

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lyapunov Subdifferential Bounds, Cluster Criticality, and KL Finite Length (`arXiv:2503.01060v1`)

Stepwise subdifferential norm bounds on the Lyapunov merit function `P`, reformulated quadratic
descent in primal-dual steps and subgradients, cluster-set compactness and criticality, and the
finite-length and global convergence theorems under the Kurdyka–Łojasiewicz (`KL`) property.

## Main declarations

- `Papers.arxiv_2503_01060.ConstrainedOptProblem.lyapunov_subdiff_bound`:
  stepwise norm bound `‖p_{k+1}‖ ≤ ((2c + θ + D_S) / 2) ‖z_{k+1} - z_k‖` on `∂P(u_{k+1})`.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.step_norm_sq_le_coupling`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.lyapunov_decrease_step_norm_sq`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.lyapunov_decrease_subdiff_sq`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.lyapunov_decrease_subdiff_sq_of_psiLipConst`:
  coupled step-norm bound and Lyapunov descent in squared primal-dual steps and subgradients.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.exists_lyapunovReal_limit_and_clusterSet`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.critLyapunov_isKKTPoint`:
  convergence of `P_k` to `P*`, compactness and criticality of `Ω`, and KKT stationarity on
  `critLyapunov`.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.kl_telescoping_step`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.tsum_steps_tail_le_of_uniform_subdiffKL`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.finite_length_of_uniform_subdiffKL`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.finite_length_of_hasLocalSubdiffKLAt`:
  KL telescoping step, summable-tail distance bound, and finite-length global convergence.

## Source correspondence

Formalizes Section 4.3 (Lemma 8 `bounded_grad`, equations (35) `rate` and (38) `llyap`,
Lemma 9 `added_lemma`, and Lemma 10 `finite_length`) of `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped Topology RealInnerProductSpace

public section

/-! ### Private Projection, Quadratic Derivative, and Metric Helpers -/

private noncomputable def pdProdEquiv {n p m : ℕ} : PrimalDualSpace n p m ≃L[ℝ]
    (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) _).trans
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))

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

private noncomputable def lyapZCLM {n p m : ℕ} :
    LyapunovSpace n p m →L[ℝ] PrimalDualSpace n p m :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalDualSpace n p m)
      (WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))).toContinuousLinearMap

private noncomputable def lyapTailCLM {n p m : ℕ} :
    LyapunovSpace n p m →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalDualSpace n p m)
      (WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))).toContinuousLinearMap

private noncomputable def lyapYBarCLM {n p m : ℕ} :
    LyapunovSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p))
      ℝ).toContinuousLinearMap.comp lyapTailCLM)

private noncomputable def lyapGammaCLM {n p m : ℕ} : LyapunovSpace n p m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p))
      ℝ).toContinuousLinearMap.comp lyapTailCLM)

private noncomputable def lyapDiffCLM {n p m : ℕ} :
    LyapunovSpace n p m →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  pdYCLM.comp lyapZCLM - lyapYBarCLM

private noncomputable def lyapQuad {n p m : ℕ} (w : LyapunovSpace n p m) : ℝ :=
  lyapGamma w / 2 * ‖pdY (lyapZ w) - lyapYBar w‖ ^ 2

private noncomputable def lyapQuadGrad {n p m : ℕ}
    (u : LyapunovSpace n p m) : LyapunovSpace n p m :=
  lyapMk (pdMk 0 (lyapGamma u • (pdY (lyapZ u) - lyapYBar u)) 0)
    (-(lyapGamma u • (pdY (lyapZ u) - lyapYBar u))) (‖pdY (lyapZ u) - lyapYBar u‖ ^ 2 / 2)

private lemma lyapQuad_eq {n p m : ℕ} :
    (lyapQuad (n := n) (p := p) (m := m)) =
      fun w ↦ (1 / 2 : ℝ) * lyapGammaCLM w * ‖lyapDiffCLM w‖ ^ 2 := by
  ext w; change lyapGamma w / 2 * ‖pdY (lyapZ w) - lyapYBar w‖ ^ 2 =
    1 / 2 * lyapGamma w * ‖pdY (lyapZ w) - lyapYBar w‖ ^ 2; ring

private lemma contDiff_lyapQuad {n p m : ℕ} :
    ContDiff ℝ 1 (lyapQuad (n := n) (p := p) (m := m)) := by
  rw [lyapQuad_eq]
  exact (contDiff_const.mul lyapGammaCLM.contDiff).mul (lyapDiffCLM.contDiff.norm_sq ℝ)

private lemma hasFDerivAt_lyapQuad {n p m : ℕ} (u : LyapunovSpace n p m) :
    HasFDerivAt (lyapQuad (n := n) (p := p) (m := m)) (innerSL ℝ (lyapQuadGrad u)) u := by
  rw [lyapQuad_eq]
  have h1 : HasFDerivAt (fun w : LyapunovSpace n p m ↦ (1 / 2 : ℝ) * lyapGammaCLM w)
      ((1 / 2 : ℝ) • lyapGammaCLM) u := lyapGammaCLM.hasFDerivAt.const_mul (1 / 2 : ℝ)
  have h2 :=
    (hasStrictFDerivAt_norm_sq (lyapDiffCLM u)).hasFDerivAt.comp u lyapDiffCLM.hasFDerivAt
  refine (h1.mul h2).congr_fderiv ?_; ext dw
  have hD : ∀ w : LyapunovSpace n p m, lyapDiffCLM w = pdY (lyapZ w) - lyapYBar w := fun _ ↦ rfl
  have hG : ∀ w : LyapunovSpace n p m, lyapGammaCLM w = lyapGamma w := fun _ ↦ rfl
  conv_rhs => rw [← lyapMk_eta dw, ← pdMk_eta (lyapZ dw)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, hD, hG, lyapQuadGrad,
    inner_lyapMk, inner_pdMk, inner_zero_left, zero_add, add_zero]
  rw [inner_sub_right, inner_smul_left, inner_neg_left, inner_smul_left, conj_trivial]; ring

private lemma exists_diam_bound_of_isCompact {p : ℕ} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    (hSy : IsCompact Sy) : ∃ D_S ≥ (0 : ℝ), ∀ y ∈ Sy, ∀ y' ∈ Sy, ‖y - y'‖ ≤ D_S := by
  obtain ⟨R, hR⟩ := hSy.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin p))
  refine ⟨2 * max R 0, by positivity, fun y hy y' hy' ↦ ?_⟩
  have hbd : ∀ z ∈ Sy, ‖z‖ ≤ max R 0 := fun z hz ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using (hR hz).trans (le_max_left R 0)
  linarith [norm_sub_le y y', hbd y hy, hbd y' hy']

private lemma sum_range_sub_eq (f : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (f i - f (i + 1)) = f 0 - f K := by
  induction K with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

private lemma mem_innerLimitingSubdiff_lyapunovFun_iff (ρ : ℝ) (u q : LyapunovSpace n p m) :
    q ∈ VariationalAnalysis.innerLimitingSubdiff (P.lyapunovFun ρ) u ↔
      lyapZ q - lyapZ (lyapQuadGrad u) ∈
          VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) (lyapZ u) ∧
        lyapYBar q = lyapYBar (lyapQuadGrad u) ∧
        lyapGamma q = lyapGamma (lyapQuadGrad u) := by
  have hfun : P.lyapunovFun ρ =
      fun w : LyapunovSpace n p m ↦ P.augLag ρ w.fst + (lyapQuad w : EReal) := by
    ext w; rw [lyapunovFun_def]; rfl
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hfun,
    VariationalAnalysis.mem_limitingSubdiff_withLp_fst_add_coe_iff contDiff_lyapQuad.contDiffAt,
    (hasFDerivAt_lyapQuad u).fderiv, ← map_sub]
  have hinl : ∀ w : LyapunovSpace n p m,
      (innerSL ℝ w).comp (((WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalDualSpace n p m)
        (WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))).symm :
          (PrimalDualSpace n p m × WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) →L[ℝ]
            LyapunovSpace n p m).comp
        (ContinuousLinearMap.inl ℝ (PrimalDualSpace n p m) _)) = innerSL ℝ (lyapZ w) := fun w ↦ by
    ext dz; change ⟪w, lyapMk dz 0 0⟫ = ⟪lyapZ w, dz⟫
    rw [← lyapMk_eta w, inner_lyapMk, lyapZ_lyapMk]; simp
  rw [hinl (q - lyapQuadGrad u), ← VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  change lyapZ q - lyapZ (lyapQuadGrad u) ∈
      VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) (lyapZ u) ∧ _ ↔ _
  refine and_congr_right fun _ ↦ ⟨fun heq ↦ ⟨ext_inner_right ℝ fun dy ↦ ?_, ?_⟩, ?_⟩
  · have happ := congrArg (· (WithLp.toLp 2 (dy, (0 : ℝ)))) heq
    change ⟪q, lyapMk 0 dy 0⟫ = ⟪lyapQuadGrad u, lyapMk 0 dy 0⟫ at happ
    rw [← lyapMk_eta q, ← lyapMk_eta (lyapQuadGrad u), inner_lyapMk, inner_lyapMk] at happ
    simpa using happ
  · have happ := congrArg (· (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin p)), (1 : ℝ)))) heq
    change ⟪q, lyapMk 0 0 1⟫ = ⟪lyapQuadGrad u, lyapMk 0 0 1⟫ at happ
    rw [← lyapMk_eta q, ← lyapMk_eta (lyapQuadGrad u), inner_lyapMk, inner_lyapMk] at happ
    simpa using happ
  · rintro ⟨hy, hg⟩; ext ⟨dy, dg⟩
    change ⟪q, lyapMk 0 dy dg⟫ = ⟪lyapQuadGrad u, lyapMk 0 dy dg⟫
    rw [← lyapMk_eta q, ← lyapMk_eta (lyapQuadGrad u), inner_lyapMk, inner_lyapMk, hy, hg]
    simp [inner_zero_right]

private lemma mem_dom_and_mem_Y_of_mem_innerLimitingSubdiff_augLag {ρ : ℝ}
    {z v : PrimalDualSpace n p m}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) z) :
    pdX z ∈ Convex.effectiveDomain P.g ∧ pdY z ∈ P.Y := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hv
  have hbot := VariationalAnalysis.ne_bot_of_mem_limitingSubdiff hv
  have htop := VariationalAnalysis.ne_top_of_mem_limitingSubdiff hv
  have hy : pdY z ∈ P.Y := by_contra fun hny ↦ by
    have hst : P.augLag ρ z = ⊤ ∨ P.augLag ρ z = ⊥ := by
      rw [augLag_def, VariationalAnalysis.charIndicator_of_notMem hny]; cases P.g (pdX z) <;> simp
    rcases hst with h | h <;> [exact htop h; exact hbot h]
  refine ⟨(Convex.mem_effectiveDomain_iff.2 ⟨fun hb ↦ hbot ?_, fun ht ↦ htop ?_⟩), hy⟩
  · simp [augLag_def, VariationalAnalysis.charIndicator_of_mem hy, hb]
  · simp [augLag_def, VariationalAnalysis.charIndicator_of_mem hy, ht]

/-! ### Section 4.3: Lemma 8 (`bounded_grad`), Eq. (35) (`rate`), and Eq. (38) (`llyap`) -/

/-- **Lemma 8 (`bounded_grad`)**: stepwise subdifferential norm bound
`‖p_{k+1}‖ ≤ ((2c + θ + D_S) / 2) ‖z_{k+1} - z_k‖` for some `p_{k+1} ∈ ∂P(u_{k+1})`. -/
theorem lyapunov_subdiff_bound {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF MF Lψ D_S : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hyS : ∀ k, y k ∈ Sy)
    (hf_diff : ∀ k, ContDiffAt ℝ 1 P.f (x k)) (hh_diff : ∀ k, ContDiffAt ℝ 1 P.h (y k))
    (hF_diff : ∀ k, ContDiffAt ℝ 1 P.F (x k)) (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hψ_lip : ∀ k, ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
        P.gradXPsiRho ρ (x k) (y k) (lam k)‖ ≤
      Lψ * ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖)
    (hDS : ∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S) (k : ℕ) :
    ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (P.lyapunovFun ρ)
        (lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k) (θ (k + 1) / 4)),
      ‖p‖ ≤ (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) / 2 *
        ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ := by
  let z1 := pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))
  let dz := z1 - pdMk (x k) (y k) (lam k)
  let u1 := lyapMk z1 (y k) (θ (k + 1) / 4)
  obtain ⟨v, hv_mem, hv_bd⟩ :=
    P.subdiff_augLag_bound hseq hsmooth hyS hf_diff hh_diff hF_diff hMF hψ_lip k
  let q := lyapMk v (0 : EuclideanSpace ℝ (Fin p)) (0 : ℝ) + lyapQuadGrad u1
  have hq_mem : q ∈ VariationalAnalysis.innerLimitingSubdiff (P.lyapunovFun ρ) u1 := by
    rw [P.mem_innerLimitingSubdiff_lyapunovFun_iff]
    refine ⟨?_, show lyapYBar q = _ from zero_add _, show lyapGamma q = _ from zero_add _⟩
    change (v + lyapZ (lyapQuadGrad u1)) - lyapZ (lyapQuadGrad u1) ∈ _; rwa [add_sub_cancel_right]
  have hnorm_v0 : ‖lyapMk v (0 : EuclideanSpace ℝ (Fin p)) (0 : ℝ)‖ = ‖v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [norm_lyapMk_sq]; simp)
  have hdy_le_dz : ‖y (k + 1) - y k‖ ≤ ‖dz‖ := by
    simpa [dz, z1, pdMk_sub_pdMk] using norm_pdY_le dz
  have hdy_le_DS := hDS (y (k + 1)) (hyS (k + 1)) (y k) (hyS k)
  have hθ_nn := hseq.theta0_pos.le.trans (hseq.theta_bounds k).1
  have hθ_le := (hseq.theta_bounds k).2
  have hgq_bd : ‖lyapQuadGrad u1‖ ≤ ((θMax + D_S) / 2) * ‖dz‖ := by
    have h1 := norm_lyapMk_le_add (pdMk (0 : EuclideanSpace ℝ (Fin n))
      ((θ (k + 1) / 4) • (y (k + 1) - y k)) (0 : EuclideanSpace ℝ (Fin m)))
      (-((θ (k + 1) / 4) • (y (k + 1) - y k))) (‖y (k + 1) - y k‖ ^ 2 / 2)
    have hpd : ‖pdMk (0 : EuclideanSpace ℝ (Fin n)) ((θ (k + 1) / 4) • (y (k + 1) - y k))
        (0 : EuclideanSpace ℝ (Fin m))‖ = (θ (k + 1) / 4) * ‖y (k + 1) - y k‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [norm_pdMk_sq, norm_smul, Real.norm_of_nonneg (by positivity)]; simp
    have hneg : ‖-((θ (k + 1) / 4) • (y (k + 1) - y k))‖ = (θ (k + 1) / 4) * ‖y (k + 1) - y k‖ :=
      by rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    have habs : |‖y (k + 1) - y k‖ ^ 2 / 2| = ‖y (k + 1) - y k‖ ^ 2 / 2 :=
      abs_of_nonneg (by positivity)
    have hsq_le : ‖y (k + 1) - y k‖ ^ 2 / 2 ≤ (D_S / 2) * ‖dz‖ := by
      nlinarith [norm_nonneg (y (k + 1) - y k)]
    have hlin : (θ (k + 1) / 4) * ‖y (k + 1) - y k‖ ≤ (θMax / 4) * ‖dz‖ :=
      mul_le_mul (by linarith) hdy_le_dz (norm_nonneg _) (by linarith)
    change ‖lyapMk (pdMk 0 ((θ (k + 1) / 4) • (y (k + 1) - y k)) 0)
      (-((θ (k + 1) / 4) • (y (k + 1) - y k))) (‖y (k + 1) - y k‖ ^ 2 / 2)‖ ≤ _; linarith
  refine ⟨q, hq_mem, (norm_add_le _ _).trans ?_⟩; rw [hnorm_v0]; linarith

/-- Coupled step-norm bound (eq. (37) / `z_k`):
`‖Δz_{k+1}‖² ≤ dualCouplingFactor θMax Lh κ σ * (‖Δx_{k+1}‖² + ‖Δy_{k+1}‖² + ‖Δy_k‖²)`. -/
theorem step_norm_sq_le_coupling {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hyS : ∀ k, y k ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ) {k : ℕ} (hk : 1 ≤ k) :
    ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ ^ 2 ≤
      dualCouplingFactor θMax Lh κ σ *
        (‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2) := by
  have hdl := P.dual_step_sq_bound hseq hsmooth hyS hlips hNBar_mem htrans hk
  have hκ_pos : 0 < κ := (hasLipschitzNormalCone_iff.1 hlips).1
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hsq : ∀ {a : ℝ}, 0 ≤ a → a ≤ θMax + max Lh κ →
      a ^ 2 / σ ^ 2 ≤ ((θMax + max Lh κ) / σ) ^ 2 := fun ha hle ↦ by
    rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg σ)
  have hc1 := hsq (add_nonneg (hseq.theta0_pos.le.trans (hseq.theta_bounds k).1) hκ_pos.le)
    (add_le_add (hseq.theta_bounds k).2 (le_max_right Lh κ))
  have hc0 := hsq (add_nonneg (hseq.theta0_pos.le.trans (hk_eq ▸ (hseq.theta_bounds (k - 1)).1))
    hsmooth.Lh_pos.le) (add_le_add (hk_eq ▸ (hseq.theta_bounds (k - 1)).2) (le_max_left Lh κ))
  have hy1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖y (k + 1) - y k‖)
  have hy0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0 (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖y k - y (k - 1)‖)
  have hq : 0 ≤ 2 * ((θMax + max Lh κ) / σ) ^ 2 := by positivity
  rw [pdMk_sub_pdMk, norm_pdMk_sq, dualCouplingFactor_def]
  have hid : (2 * ((θMax + max Lh κ) / σ) ^ 2 + 1) *
      (‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2) =
      ‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2 +
        2 * ((θMax + max Lh κ) / σ) ^ 2 * ‖y (k + 1) - y k‖ ^ 2 +
        2 * ((θMax + max Lh κ) / σ) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
        2 * ((θMax + max Lh κ) / σ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2 := by
    ring
  linarith [mul_nonneg hq (sq_nonneg ‖x (k + 1) - x k‖), sq_nonneg ‖y k - y (k - 1)‖]

/-- **Equation (38) (`llyap`)**: Lyapunov decrease in squared primal-dual step norm `‖Δz_{k+1}‖²`
with repaired coupling factor `dualCouplingFactor θMax Lh κ σ`. -/
theorem lyapunov_decrease_step_norm_sq {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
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
    {k : ℕ} (hk : 1 ≤ k) :
    P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4) -
      P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) ≤
      -(ubarGamma β₀ θ₀ / (16 * dualCouplingFactor θMax Lh κ σ)) *
        ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ ^ 2 := by
  have hdec := P.lyapunov_decrease hseq hsmooth hyS hlips hNBar_mem htrans hρ hk
  have hcoup := P.step_norm_sq_le_coupling hseq hsmooth hyS hlips hNBar_mem htrans hk
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hubar_nn : 0 ≤ ubarGamma β₀ θ₀ / 16 :=
    div_nonneg (ubarGamma_pos hseq.beta0_pos hseq.theta0_pos).le (by norm_num)
  have hsum_le :
      ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ ^ 2 /
          dualCouplingFactor θMax Lh κ σ ≤
        ‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2 :=
    (div_le_iff₀ (dualCouplingFactor_pos θMax Lh κ σ)).2 (by simpa only [mul_comm] using hcoup)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hubar_nn
  rw [ubarGamma_def] at hmul hubar_nn ⊢
  have h1 := mul_le_mul_of_nonneg_right (show min (4 * β₀) θ₀ / 16 ≤ β (k + 1) / 4 by
    linarith [min_le_left (4 * β₀) θ₀, (hseq.beta_bounds k).1]) (sq_nonneg ‖x (k + 1) - x k‖)
  have h2 := mul_le_mul_of_nonneg_right (show min (4 * β₀) θ₀ / 16 ≤ θ (k + 1) / 16 by
    linarith [min_le_right (4 * β₀) θ₀, (hseq.theta_bounds k).1]) (sq_nonneg ‖y (k + 1) - y k‖)
  have h3 := mul_le_mul_of_nonneg_right (show min (4 * β₀) θ₀ / 16 ≤ θ k / 16 by
    linarith [min_le_right (4 * β₀) θ₀, hk_eq ▸ (hseq.theta_bounds (k - 1)).1])
    (sq_nonneg ‖y k - y (k - 1)‖)
  linarith [show min (4 * β₀) θ₀ / 16 *
      (‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ ^ 2 /
        dualCouplingFactor θMax Lh κ σ) =
      min (4 * β₀) θ₀ / (16 * dualCouplingFactor θMax Lh κ σ) *
        ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ ^ 2 by ring]

/-- **Equation (35) (`rate`, repaired)**: existence of `p_{k+1} ∈ ∂P(u_{k+1})` satisfying Lemma 8
and quadratic Lyapunov descent in `‖p_{k+1}‖²`. -/
theorem lyapunov_decrease_subdiff_sq {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ MF Lψ D_S : ℝ}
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
    (hf_diff : ∀ k, ContDiffAt ℝ 1 P.f (x k)) (hh_diff : ∀ k, ContDiffAt ℝ 1 P.h (y k))
    (hF_diff : ∀ k, ContDiffAt ℝ 1 P.F (x k)) (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hψ_lip : ∀ k, ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
        P.gradXPsiRho ρ (x k) (y k) (lam k)‖ ≤
      Lψ * ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖)
    (hLψ : 0 ≤ Lψ) (hDS : ∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (P.lyapunovFun ρ)
        (lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k) (θ (k + 1) / 4)),
      ‖p‖ ≤ (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) / 2 *
          ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ ∧
        P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4) -
          P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) ≤
          -(ubarGamma β₀ θ₀ / (4 * dualCouplingFactor θMax Lh κ σ *
            (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) ^ 2)) * ‖p‖ ^ 2 := by
  obtain ⟨p, hp_mem, hp_bd⟩ :=
    P.lyapunov_subdiff_bound hseq hsmooth hyS hf_diff hh_diff hF_diff hMF hψ_lip hDS k
  have hdec := P.lyapunov_decrease_step_norm_sq hseq hsmooth hyS hlips hNBar_mem htrans hρ hk
  have hDS_nn : 0 ≤ D_S := by simpa using hDS (y 0) (hyS 0) (y 0) (hyS 0)
  have hβ_pos := hseq.beta0_pos.trans_le ((hseq.beta_bounds 0).1.trans (hseq.beta_bounds 0).2)
  have hθ_pos := hseq.theta0_pos.trans_le ((hseq.theta_bounds 0).1.trans (hseq.theta_bounds 0).2)
  have hc_pos : 0 < P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax := by
    rw [subdiffBoundConst_def]
    have := hseq.alpha_pos; have := hseq.rho_pos; have := hsmooth.Lh_pos; positivity
  set M : ℝ := 2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S
  have hM_pos : 0 < M := by linarith
  set dz := pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)
  have hp_sq : ‖p‖ ^ 2 ≤ M ^ 2 / 4 * ‖dz‖ ^ 2 := by
    have := sq_le_sq'
      (by linarith [norm_nonneg p, mul_nonneg (half_pos hM_pos).le (norm_nonneg dz)]) hp_bd
    linarith [show (M / 2 * ‖dz‖) ^ 2 = M ^ 2 / 4 * ‖dz‖ ^ 2 by ring]
  have hdz_ge : 4 / M ^ 2 * ‖p‖ ^ 2 ≤ ‖dz‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hp_sq (by positivity : 0 ≤ 4 / M ^ 2)
    have hid : 4 / M ^ 2 * (M ^ 2 / 4 * ‖dz‖ ^ 2) = ‖dz‖ ^ 2 := by field_simp [hM_pos.ne']
    linarith
  have hub := ubarGamma_pos hseq.beta0_pos hseq.theta0_pos
  have hdc := dualCouplingFactor_pos θMax Lh κ σ
  have hmul_dec := mul_le_mul_of_nonneg_left hdz_ge
    (by positivity : 0 ≤ ubarGamma β₀ θ₀ / (16 * dualCouplingFactor θMax Lh κ σ))
  have hid2 : ubarGamma β₀ θ₀ / (16 * dualCouplingFactor θMax Lh κ σ) * (4 / M ^ 2 * ‖p‖ ^ 2) =
      ubarGamma β₀ θ₀ / (4 * dualCouplingFactor θMax Lh κ σ * M ^ 2) * ‖p‖ ^ 2 := by
    field_simp [hM_pos.ne', hdc.ne']; ring
  exact ⟨p, hp_mem, hp_bd, by linarith⟩

private lemma sum5_sq_le_sq {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 ≤ (a + b + c + d + e) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg ha he,
    mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hb he,
    mul_nonneg hc hd, mul_nonneg hc he, mul_nonneg hd he]

private lemma eq35_subdiff_sq_algebraic
    {Lf Lh LF MF Mw nG σ κ θ₀ θ β α ρ Lψ DS dx dy1 dy0 dlam : ℝ}
    (hm_or : dlam = 0 ∨ σ ≤ nG) (hσ : 0 < σ) (hnG : 0 ≤ nG)
    (hθ0 : 0 < θ₀) (hθ : θ₀ ≤ θ) (hLh : 0 ≤ Lh) (_hκ : 0 ≤ κ)
    (hLf : 0 ≤ Lf) (hLF : 0 ≤ LF) (hMw : 0 ≤ Mw) (hMF : 0 ≤ MF)
    (hβ : 0 ≤ β) (hα : 0 ≤ α) (hDS : 0 ≤ DS)
    (hdx : 0 ≤ dx) (hdy1 : 0 ≤ dy1) (_hdy0 : 0 ≤ dy0) (hdlam : 0 ≤ dlam)
    (hρ : 32 * (θ + max Lh κ) ^ 2 / (θ₀ * σ ^ 2) ≤ ρ)
    (hLψ : Lf + LF * Mw + (MF + nG) * (2 + ρ * (MF + nG)) ≤ Lψ)
    (h_dlam_sq : dlam ^ 2 ≤ 2 * ((θ + max Lh κ) / σ) ^ 2 * (dy1 ^ 2 + dy0 ^ 2)) :
    ((Lf + LF * Mw + 2 * ρ * MF ^ 2 + β + α) * dx + ρ * MF * nG * dy1 + MF * dlam) ^ 2 +
      ((Lh + θ + θ / 4) * dy1 + nG * dlam) ^ 2 + (ρ⁻¹ * dlam) ^ 2 + ((θ / 4) * dy1) ^ 2 +
      ((DS / 2) * dy1) ^ 2 ≤
      ((2 * (Lψ + β + α + ρ * MF ^ 2 + Lh + θ + nG + ρ⁻¹) + θ + DS) / 2) ^ 2 *
        (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) := by
  set c := Lψ + β + α + ρ * MF ^ 2 + Lh + θ + nG + ρ⁻¹
  set px := (Lf + LF * Mw + 2 * ρ * MF ^ 2 + β + α) * dx + ρ * MF * nG * dy1 + MF * dlam
  set py := (Lh + θ + θ / 4) * dy1 + nG * dlam
  set plam := ρ⁻¹ * dlam
  set pybar := (θ / 4) * dy1
  set pgamma := (DS / 2) * dy1
  have hθ_nn : 0 ≤ θ := hθ0.le.trans hθ
  have hM : 0 < θ + max Lh κ := by linarith [le_max_left Lh κ]
  have hA_pos : 0 < (θ + max Lh κ) / σ := div_pos hM hσ
  have hθ0_le_Aσ : θ₀ ≤ ((θ + max Lh κ) / σ) * σ := by
    rw [div_mul_cancel₀ _ hσ.ne']; linarith [le_max_left Lh κ]
  have hρ_A : 32 * ((θ + max Lh κ) / σ) ^ 2 / θ₀ ≤ ρ := by
    have : 32 * ((θ + max Lh κ) / σ) ^ 2 / θ₀ = 32 * (θ + max Lh κ) ^ 2 / (θ₀ * σ ^ 2) := by ring
    linarith
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (div_pos (by positivity) hθ0) hρ_A
  have hD_nn : 0 ≤ Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) := Real.sqrt_nonneg _
  have hDsq : (Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2)) ^ 2 = dx ^ 2 + dy1 ^ 2 + dy0 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hdx_le_D : dx ≤ Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) :=
    calc dx = Real.sqrt (dx ^ 2) := (Real.sqrt_sq hdx).symm
      _ ≤ Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg dy1, sq_nonneg dy0])
  have hdy1_le_D : dy1 ≤ Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) :=
    calc dy1 = Real.sqrt (dy1 ^ 2) := (Real.sqrt_sq hdy1).symm
      _ ≤ Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg dx, sq_nonneg dy0])
  have hClD : (MF + nG + ρ⁻¹) * dlam ≤
      (ρ * MF * nG + ρ * nG ^ 2 + nG) * Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) := by
    rcases hm_or with hd0 | hσG
    · rw [hd0, mul_zero]; positivity
    · have h32A_le_ρσ : 32 * ((θ + max Lh κ) / σ) ≤ ρ * σ := by
        have h1 : 32 * ((θ + max Lh κ) / σ) ^ 2 ≤ ρ * θ₀ := (div_le_iff₀ hθ0).mp hρ_A
        have h2 : ρ * θ₀ ≤ ρ * (((θ + max Lh κ) / σ) * σ) :=
          mul_le_mul_of_nonneg_left hθ0_le_Aσ hρ_pos.le
        have h3 : ((θ + max Lh κ) / σ) * (32 * ((θ + max Lh κ) / σ)) ≤
            ((θ + max Lh κ) / σ) * (ρ * σ) := by linarith
        exact le_of_mul_le_mul_left h3 hA_pos
      have h32A_le_ρG : 32 * ((θ + max Lh κ) / σ) ≤ ρ * nG := by
        have : ρ * σ ≤ ρ * nG := mul_le_mul_of_nonneg_left hσG hρ_pos.le
        linarith
      have hA_invρ : ((θ + max Lh κ) / σ) * ρ⁻¹ ≤ nG / 32 := by
        have h2 : 32 * (((θ + max Lh κ) / σ) * ρ⁻¹) ≤ nG := by
          rw [show 32 * (((θ + max Lh κ) / σ) * ρ⁻¹) =
            (32 * ((θ + max Lh κ) / σ)) / ρ by ring, div_le_iff₀ hρ_pos]
          linarith
        linarith
      have hA_G : ((θ + max Lh κ) / σ) * nG ≤ ρ * nG ^ 2 / 32 := by
        have := mul_le_mul_of_nonneg_right h32A_le_ρG hnG; linarith
      have hA_MF : ((θ + max Lh κ) / σ) * MF ≤ ρ * MF * nG / 32 := by
        have := mul_le_mul_of_nonneg_right h32A_le_ρG hMF; linarith
      have hClA : 2 * ((θ + max Lh κ) / σ) * (MF + nG + ρ⁻¹) ≤
          ρ * MF * nG + ρ * nG ^ 2 + nG := by
        have hexp : 2 * ((θ + max Lh κ) / σ) * (MF + nG + ρ⁻¹) =
            2 * (((θ + max Lh κ) / σ) * MF) + 2 * (((θ + max Lh κ) / σ) * nG) +
            2 * (((θ + max Lh κ) / σ) * ρ⁻¹) := by ring
        have h1 : 0 ≤ ρ * MF * nG := by positivity
        have h2 : 0 ≤ ρ * nG ^ 2 := by positivity
        linarith
      have hdlam_le_2AD :
          dlam ≤ 2 * ((θ + max Lh κ) / σ) * Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        · rw [mul_pow, hDsq]
          have hstep : 2 * ((θ + max Lh κ) / σ) ^ 2 * (dy1 ^ 2 + dy0 ^ 2) ≤
              4 * ((θ + max Lh κ) / σ) ^ 2 * (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) := by
            have hsq : 0 ≤ ((θ + max Lh κ) / σ) ^ 2 := sq_nonneg _
            have hdx2 : 0 ≤ dx ^ 2 := sq_nonneg _
            have hdy12 : 0 ≤ dy1 ^ 2 := sq_nonneg _
            have hdy02 : 0 ≤ dy0 ^ 2 := sq_nonneg _
            nlinarith
          have h4 : (2 * ((θ + max Lh κ) / σ)) ^ 2 * (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) =
              4 * ((θ + max Lh κ) / σ) ^ 2 * (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) := by ring
          linarith
      have hCl_nn : 0 ≤ MF + nG + ρ⁻¹ := by positivity
      calc (MF + nG + ρ⁻¹) * dlam
          ≤ (MF + nG + ρ⁻¹) *
            (2 * ((θ + max Lh κ) / σ) * Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2)) :=
            mul_le_mul_of_nonneg_left hdlam_le_2AD hCl_nn
        _ = 2 * ((θ + max Lh κ) / σ) * (MF + nG + ρ⁻¹) *
            Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) := by ring
        _ ≤ (ρ * MF * nG + ρ * nG ^ 2 + nG) * Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) :=
            mul_le_mul_of_nonneg_right hClA hD_nn
  have hK_ge :
      (Lf + LF * Mw + 2 * ρ * MF ^ 2 + β + α) +
      (ρ * MF * nG + Lh + θ + θ / 2 + DS / 2) +
      (ρ * MF * nG + ρ * nG ^ 2 + nG) ≤ (2 * c + θ + DS) / 2 := by
    have hLψ' : Lf + LF * Mw + 2 * MF + 2 * nG + ρ * MF ^ 2 +
        2 * ρ * MF * nG + ρ * nG ^ 2 ≤ Lψ := by linarith
    have hρinv : 0 ≤ ρ⁻¹ := by positivity
    have hc_eq : (2 * c + θ + DS) / 2 =
        Lψ + β + α + ρ * MF ^ 2 + Lh + θ + nG + ρ⁻¹ + θ / 2 + DS / 2 := by
      dsimp only [c]; ring
    rw [hc_eq]; linarith
  have hpx_nn : 0 ≤ px := by dsimp only [px]; positivity
  have hpy_nn : 0 ≤ py := by dsimp only [py]; positivity
  have hplam_nn : 0 ≤ plam := by dsimp only [plam]; positivity
  have hpybar_nn : 0 ≤ pybar := by dsimp only [pybar]; positivity
  have hpgamma_nn : 0 ≤ pgamma := by dsimp only [pgamma]; positivity
  have h_sum_eq : px + py + plam + pybar + pgamma =
      (Lf + LF * Mw + 2 * ρ * MF ^ 2 + β + α) * dx +
      (ρ * MF * nG + Lh + θ + θ / 2 + DS / 2) * dy1 +
      (MF + nG + ρ⁻¹) * dlam := by
    dsimp only [px, py, plam, pybar, pgamma]; ring
  have h_sum_le : px + py + plam + pybar + pgamma ≤
      (2 * c + θ + DS) / 2 * Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2) := by
    rw [h_sum_eq]
    have hCx_nn : 0 ≤ Lf + LF * Mw + 2 * ρ * MF ^ 2 + β + α := by positivity
    have hCy_nn : 0 ≤ ρ * MF * nG + Lh + θ + θ / 2 + DS / 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hdx_le_D hCx_nn
    have h2 := mul_le_mul_of_nonneg_left hdy1_le_D hCy_nn
    have h4 := mul_le_mul_of_nonneg_right hK_ge hD_nn
    linarith
  have h1 : px ^ 2 + py ^ 2 + plam ^ 2 + pybar ^ 2 + pgamma ^ 2 ≤
      (px + py + plam + pybar + pgamma) ^ 2 :=
    sum5_sq_le_sq hpx_nn hpy_nn hplam_nn hpybar_nn hpgamma_nn
  have hsum_nn : 0 ≤ px + py + plam + pybar + pgamma := by
    linarith [hpx_nn, hpy_nn, hplam_nn, hpybar_nn, hpgamma_nn]
  have h2 : (px + py + plam + pybar + pgamma) ^ 2 ≤
      ((2 * c + θ + DS) / 2 * Real.sqrt (dx ^ 2 + dy1 ^ 2 + dy0 ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hsum_nn h_sum_le 2
  rw [mul_pow, hDsq] at h2
  exact h1.trans h2

/-- **Equation (35) (`rate`, exact constant under Remark 1's `L_ψ`)**: when `L_ψ` satisfies
Remark 1's explicit formula `Lf + LF * Mw + (MF + ‖G‖)(2 + ρ(MF + ‖G‖)) ≤ L_ψ` (with `F`
being `MF`-Lipschitz along steps and `‖λ_k + ρ(F(x_k) + G y_k)‖ ≤ Mw`), there exists
`p_{k+1} ∈ ∂P(u_{k+1})` satisfying both Lemma 8 (`bounded_grad`) and Eq. (35) as written
without any extra `dualCouplingFactor` denominator. -/
theorem lyapunov_decrease_subdiff_sq_of_psiLipConst
    {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ MF Mw Lψ D_S : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ) (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)
    (hf_diff : ∀ k, ContDiffAt ℝ 1 P.f (x k)) (hh_diff : ∀ k, ContDiffAt ℝ 1 P.h (y k))
    (hF_diff : ∀ k, ContDiffAt ℝ 1 P.F (x k)) (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hF_lip : ∀ k, ‖P.F (x (k + 1)) - P.F (x k)‖ ≤ MF * ‖x (k + 1) - x k‖)
    (hMw : ∀ k, ‖lam k + ρ • P.residual (x k) (y k)‖ ≤ Mw)
    (hLψ : P.psiLipConst Lf LF MF Mw ρ ≤ Lψ)
    (hDS : ∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (P.lyapunovFun ρ)
        (lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k) (θ (k + 1) / 4)),
      ‖p‖ ≤ (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) / 2 *
          ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖ ∧
        P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4) -
          P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) ≤
          -(ubarGamma β₀ θ₀ /
            (4 * (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) ^ 2)) *
            ‖p‖ ^ 2 := by
  obtain ⟨vx, vy, vlam, hv_mem, hvx_bd, hvy_bd, hvy_shift_bd, hvlam_bd⟩ :=
    P.subdiff_augLag_bound_components hseq hsmooth hxS hyS hf_diff hh_diff hF_diff hMF hF_lip
      hMw k
  set z1 := pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))
  set dz := z1 - pdMk (x k) (y k) (lam k)
  set u1 := lyapMk z1 (y k) (θ (k + 1) / 4)
  set dxV := x (k + 1) - x k
  set dyV := y (k + 1) - y k
  set dlV := lam (k + 1) - lam k
  let q := lyapMk (pdMk vx vy vlam) (0 : EuclideanSpace ℝ (Fin p)) (0 : ℝ) + lyapQuadGrad u1
  have hq_mem : q ∈ VariationalAnalysis.innerLimitingSubdiff (P.lyapunovFun ρ) u1 := by
    rw [P.mem_innerLimitingSubdiff_lyapunovFun_iff]
    refine ⟨?_, show lyapYBar q = _ from zero_add _, show lyapGamma q = _ from zero_add _⟩
    change (pdMk vx vy vlam + lyapZ (lyapQuadGrad u1)) - lyapZ (lyapQuadGrad u1) ∈ _
    rwa [add_sub_cancel_right]
  have hMF_nn : 0 ≤ MF := (norm_nonneg _).trans (hMF k)
  have hMw_nn : 0 ≤ Mw := (norm_nonneg _).trans (hMw k)
  have hG_nn : 0 ≤ ‖matrixCLM P.G‖ := norm_nonneg _
  have hβ_le : β (k + 1) ≤ βMax := (hseq.beta_bounds k).2
  have hθ_nn : 0 ≤ θ (k + 1) := hseq.theta0_pos.le.trans (hseq.theta_bounds k).1
  have hθ_le : θ (k + 1) ≤ θMax := (hseq.theta_bounds k).2
  have hβ_nnMax : 0 ≤ βMax := hseq.beta0_pos.le.trans ((hseq.beta_bounds k).1.trans hβ_le)
  have hθ_nnMax : 0 ≤ θMax := hθ_nn.trans hθ_le
  have hDS_nn : 0 ≤ D_S := by simpa using hDS (y 0) (hyS 0) (y 0) (hyS 0)
  have hκ_pos : 0 < κ := (hasLipschitzNormalCone_iff.1 hlips).1
  have hdx_le : ‖dxV‖ ≤ ‖dz‖ := by simpa [dxV, dz, z1] using norm_pdX_le dz
  have hdy_le : ‖dyV‖ ≤ ‖dz‖ := by simpa [dyV, dz, z1] using norm_pdY_le dz
  have hdl_le : ‖dlV‖ ≤ ‖dz‖ := by simpa [dlV, dz, z1] using norm_pdLam_le dz
  have hybar_comp : ‖-((θ (k + 1) / 4) • dyV)‖ ≤ (θMax / 4) * ‖dyV‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hgamma_comp : ‖‖dyV‖ ^ 2 / 2‖ ≤ (D_S / 2) * ‖dyV‖ := by
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (hDS (y (k + 1)) (hyS (k + 1)) (y k) (hyS k))
      (norm_nonneg dyV)
    linarith
  have hq_step : ‖q‖ ≤ (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) / 2 *
      ‖dz‖ := by
    have hnorm_v0 : ‖lyapMk (pdMk vx vy vlam) (0 : EuclideanSpace ℝ (Fin p)) (0 : ℝ)‖ =
        ‖pdMk vx vy vlam‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [norm_lyapMk_sq]; simp)
    have hψ_sub : Lf + LF * Mw + ρ * MF ^ 2 + ρ * MF * ‖matrixCLM P.G‖ + MF ≤ Lψ := by
      have h1 : Lf + LF * Mw + (MF + ‖matrixCLM P.G‖) * (2 + ρ * (MF + ‖matrixCLM P.G‖)) ≤ Lψ :=
        (psiLipConst_def P Lf LF MF Mw ρ).symm.le.trans hLψ
      have hexp : (MF + ‖matrixCLM P.G‖) * (2 + ρ * (MF + ‖matrixCLM P.G‖)) =
          2 * MF + 2 * ‖matrixCLM P.G‖ + ρ * MF ^ 2 + 2 * ρ * MF * ‖matrixCLM P.G‖ +
            ρ * ‖matrixCLM P.G‖ ^ 2 := by ring
      have ha : 0 ≤ ρ * MF * ‖matrixCLM P.G‖ :=
        mul_nonneg (mul_nonneg hseq.rho_pos.le hMF_nn) hG_nn
      have hb : 0 ≤ ρ * ‖matrixCLM P.G‖ ^ 2 := mul_nonneg hseq.rho_pos.le (sq_nonneg _)
      linarith
    have hvx_dz : ‖vx‖ ≤ (Lψ + βMax + α + ρ * MF ^ 2) * ‖dz‖ := by
      have h1 : (Lf + LF * Mw + 2 * ρ * MF ^ 2 + βMax + α) * ‖dxV‖ ≤
          (Lf + LF * Mw + 2 * ρ * MF ^ 2 + βMax + α) * ‖dz‖ := by
        have := hsmooth.Lf_pos.le; have := hsmooth.LF_pos.le; have := hseq.rho_pos.le
        have := hseq.alpha_pos.le
        exact mul_le_mul_of_nonneg_left hdx_le (by positivity)
      have h2 : ρ * MF * ‖matrixCLM P.G‖ * ‖dyV‖ ≤ ρ * MF * ‖matrixCLM P.G‖ * ‖dz‖ :=
        mul_le_mul_of_nonneg_left hdy_le (mul_nonneg (mul_nonneg hseq.rho_pos.le hMF_nn) hG_nn)
      have h3 : MF * ‖dlV‖ ≤ MF * ‖dz‖ := mul_le_mul_of_nonneg_left hdl_le hMF_nn
      have h4 : (Lf + LF * Mw + 2 * ρ * MF ^ 2 + βMax + α +
          ρ * MF * ‖matrixCLM P.G‖ + MF) * ‖dz‖ ≤ (Lψ + βMax + α + ρ * MF ^ 2) * ‖dz‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hβx : β (k + 1) * ‖dxV‖ ≤ βMax * ‖dxV‖ :=
        mul_le_mul_of_nonneg_right hβ_le (norm_nonneg _)
      linarith
    have hvy_dz : ‖vy‖ ≤ (Lh + θMax + ‖matrixCLM P.G‖) * ‖dz‖ := by
      have h1 : (Lh + θMax) * ‖dyV‖ ≤ (Lh + θMax) * ‖dz‖ :=
        mul_le_mul_of_nonneg_left hdy_le (add_nonneg hsmooth.Lh_pos.le hθ_nnMax)
      have h2 : ‖matrixCLM P.G‖ * ‖dlV‖ ≤ ‖matrixCLM P.G‖ * ‖dz‖ :=
        mul_le_mul_of_nonneg_left hdl_le hG_nn
      have hθy : θ (k + 1) * ‖dyV‖ ≤ θMax * ‖dyV‖ :=
        mul_le_mul_of_nonneg_right hθ_le (norm_nonneg _)
      linarith
    have hvlam_dz : ‖vlam‖ ≤ ρ⁻¹ * ‖dz‖ := by
      rw [hvlam_bd]; exact mul_le_mul_of_nonneg_left hdl_le (inv_nonneg.2 hseq.rho_pos.le)
    have hv_dz : ‖pdMk vx vy vlam‖ ≤ P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax * ‖dz‖ := by
      rw [subdiffBoundConst_def]
      exact (norm_pdMk_le_add vx vy vlam).trans (by linarith)
    have hquad_dz : ‖lyapQuadGrad u1‖ ≤ ((θMax + D_S) / 2) * ‖dz‖ := by
      have h1 := norm_lyapMk_le_add (pdMk (0 : EuclideanSpace ℝ (Fin n))
        ((θ (k + 1) / 4) • dyV) (0 : EuclideanSpace ℝ (Fin m)))
        (-((θ (k + 1) / 4) • dyV)) (‖dyV‖ ^ 2 / 2)
      have hpd : ‖pdMk (0 : EuclideanSpace ℝ (Fin n)) ((θ (k + 1) / 4) • dyV)
          (0 : EuclideanSpace ℝ (Fin m))‖ = (θ (k + 1) / 4) * ‖dyV‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [norm_pdMk_sq, norm_smul, Real.norm_of_nonneg (by positivity)]; simp
      have hsq_le : ‖dyV‖ ^ 2 / 2 ≤ (D_S / 2) * ‖dz‖ := by
        rw [← Real.norm_of_nonneg (by positivity : 0 ≤ ‖dyV‖ ^ 2 / 2)]
        exact hgamma_comp.trans (mul_le_mul_of_nonneg_left hdy_le (by positivity))
      have hlin : (θ (k + 1) / 4) * ‖dyV‖ ≤ (θMax / 4) * ‖dz‖ :=
        mul_le_mul (by linarith) hdy_le (norm_nonneg _) (by linarith)
      have hybar_dz : ‖-((θ (k + 1) / 4) • dyV)‖ ≤ (θMax / 4) * ‖dz‖ :=
        hybar_comp.trans (mul_le_mul_of_nonneg_left hdy_le (by linarith))
      change ‖lyapMk (pdMk 0 ((θ (k + 1) / 4) • dyV) 0) (-((θ (k + 1) / 4) • dyV))
        (‖dyV‖ ^ 2 / 2)‖ ≤ _
      rw [abs_of_nonneg (by positivity)] at h1
      linarith
    exact (norm_add_le _ _).trans (by rw [hnorm_v0]; linarith)
  have hm_or : ‖dlV‖ = 0 ∨ σ ≤ ‖matrixCLM P.G‖ := by
    by_cases hm0 : m = 0
    · left
      subst hm0
      dsimp only [dlV]
      rw [Subsingleton.elim (lam (k + 1)) (lam k), sub_self, norm_zero]
    · right
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm_pos⟩ (1 : ℝ)
      have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
      have hv_memN : -gradient P.h (y 0) - matrixCLM P.G.transpose (lam 1) -
          θ 1 • (y 1 - y 0) ∈ VariationalAnalysis.innerLimitingNormalCone P.Y (y 1) :=
        ((hasLipschitzNormalCone_iff.1 hlips).2.1 (y 1) (hsmooth.Sy_sub_Y (hyS 1))).2.2
          (hNBar_mem 0)
      have htr := (P.hasUniformTransversality_iff.1 htrans).2 (y 1) (hyS 1) e0 _ hv_memN _ hv_memN
      rw [sub_self, add_zero, he0_norm, mul_one] at htr
      have hGno : ‖matrixCLM P.G.transpose e0‖ ≤ ‖matrixCLM P.G‖ := by
        have hno : ‖matrixCLM P.G.transpose‖ = ‖matrixCLM P.G‖ := by
          rw [← adjoint_matrixCLM, ContinuousLinearMap.adjoint.norm_map]
        simpa [he0_norm, mul_one, hno] using (matrixCLM P.G.transpose).le_opNorm e0
      exact htr.trans hGno
  have hdl_sq := P.dual_step_sq_bound hseq hsmooth hyS hlips hNBar_mem htrans hk
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have h_dlam_sq : ‖dlV‖ ^ 2 ≤ 2 * ((θMax + max Lh κ) / σ) ^ 2 *
      (‖dyV‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2) := by
    have hsq : ∀ {a : ℝ}, 0 ≤ a → a ≤ θMax + max Lh κ →
        a ^ 2 / σ ^ 2 ≤ ((θMax + max Lh κ) / σ) ^ 2 := fun ha hle ↦ by
      rw [div_pow]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hle 2) (sq_nonneg σ)
    have hc1 := hsq (add_nonneg hθ_nn hκ_pos.le) (add_le_add hθ_le (le_max_right Lh κ))
    have hc0 := hsq (add_nonneg (hseq.theta0_pos.le.trans (hk_eq ▸ (hseq.theta_bounds (k - 1)).1))
      hsmooth.Lh_pos.le) (add_le_add (hk_eq ▸ (hseq.theta_bounds (k - 1)).2) (le_max_left Lh κ))
    have hy1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc1 (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ‖dyV‖)
    have hy0 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc0 (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg ‖y k - y (k - 1)‖)
    linarith [hdl_sq]
  have hq_sq_eq : ‖q‖ ^ 2 = ‖vx‖ ^ 2 + ‖vy + (θ (k + 1) / 4) • dyV‖ ^ 2 + ‖vlam‖ ^ 2 +
      ‖-((θ (k + 1) / 4) • dyV)‖ ^ 2 + ‖‖dyV‖ ^ 2 / 2‖ ^ 2 := by
    have hadd_eq : lyapMk (pdMk vx vy vlam) (0 : EuclideanSpace ℝ (Fin p)) (0 : ℝ) +
        lyapMk (pdMk 0 ((θ (k + 1) / 4) • dyV) 0) (-((θ (k + 1) / 4) • dyV))
          (‖dyV‖ ^ 2 / 2) =
        lyapMk (pdMk vx (vy + (θ (k + 1) / 4) • dyV) vlam) (-((θ (k + 1) / 4) • dyV))
          (‖dyV‖ ^ 2 / 2) := by
      apply lyap_ext
      · change pdMk vx vy vlam + pdMk 0 ((θ (k + 1) / 4) • dyV) 0 = _
        rw [pdMk_add_pdMk, add_zero, add_zero]; rfl
      · change (0 : EuclideanSpace ℝ (Fin p)) + _ = _; exact zero_add _
      · change (0 : ℝ) + _ = _; exact zero_add _
    change ‖lyapMk (pdMk vx vy vlam) 0 0 +
      lyapMk (pdMk 0 ((θ (k + 1) / 4) • dyV) 0) (-((θ (k + 1) / 4) • dyV))
        (‖dyV‖ ^ 2 / 2)‖ ^ 2 = _
    rw [hadd_eq, norm_lyapMk_sq, norm_pdMk_sq]
  have halg := eq35_subdiff_sq_algebraic hm_or hsmooth.sigma_pos hG_nn hseq.theta0_pos
    ((hseq.theta_bounds k).1.trans hθ_le) hsmooth.Lh_pos.le hκ_pos.le
    hsmooth.Lf_pos.le hsmooth.LF_pos.le hMw_nn hMF_nn hβ_nnMax hseq.alpha_pos.le hDS_nn
    (norm_nonneg dxV) (norm_nonneg dyV) (norm_nonneg (y k - y (k - 1))) (norm_nonneg dlV)
    ((rhoThreshold_def θMax Lh κ θ₀ σ).symm.le.trans hρ)
    ((psiLipConst_def P Lf LF MF Mw ρ).symm.le.trans hLψ) h_dlam_sq
  have hq_sq_le : ‖q‖ ^ 2 ≤
      ((2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) / 2) ^ 2 *
        (‖dxV‖ ^ 2 + ‖dyV‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2) := by
    have hvx_le' : ‖vx‖ ≤ (Lf + LF * Mw + 2 * ρ * MF ^ 2 + βMax + α) * ‖dxV‖ +
        ρ * MF * ‖matrixCLM P.G‖ * ‖dyV‖ + MF * ‖dlV‖ :=
      hvx_bd.trans (by linarith [mul_le_mul_of_nonneg_right hβ_le (norm_nonneg dxV)])
    have hvy_le' : ‖vy + (θ (k + 1) / 4) • dyV‖ ≤
        (Lh + θMax + θMax / 4) * ‖dyV‖ + ‖matrixCLM P.G‖ * ‖dlV‖ :=
      hvy_shift_bd.trans (by linarith [mul_le_mul_of_nonneg_right hθ_le (norm_nonneg dyV)])
    have h1 : ‖vx‖ ^ 2 ≤ ((Lf + LF * Mw + 2 * ρ * MF ^ 2 + βMax + α) * ‖dxV‖ +
        ρ * MF * ‖matrixCLM P.G‖ * ‖dyV‖ + MF * ‖dlV‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg vx) hvx_le' 2
    have h2 : ‖vy + (θ (k + 1) / 4) • dyV‖ ^ 2 ≤
        ((Lh + θMax + θMax / 4) * ‖dyV‖ + ‖matrixCLM P.G‖ * ‖dlV‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hvy_le' 2
    have h3 : ‖vlam‖ ^ 2 = (ρ⁻¹ * ‖dlV‖) ^ 2 := by rw [hvlam_bd]
    have h4 : ‖-((θ (k + 1) / 4) • dyV)‖ ^ 2 ≤ ((θMax / 4) * ‖dyV‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hybar_comp 2
    have h5 : ‖‖dyV‖ ^ 2 / 2‖ ^ 2 ≤ ((D_S / 2) * ‖dyV‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgamma_comp 2
    have hsum : ‖q‖ ^ 2 ≤ ((Lf + LF * Mw + 2 * ρ * MF ^ 2 + βMax + α) * ‖dxV‖ +
          ρ * MF * ‖matrixCLM P.G‖ * ‖dyV‖ + MF * ‖dlV‖) ^ 2 +
        ((Lh + θMax + θMax / 4) * ‖dyV‖ + ‖matrixCLM P.G‖ * ‖dlV‖) ^ 2 +
        (ρ⁻¹ * ‖dlV‖) ^ 2 + ((θMax / 4) * ‖dyV‖) ^ 2 + ((D_S / 2) * ‖dyV‖) ^ 2 := by
      rw [hq_sq_eq, h3]
      linarith
    rw [subdiffBoundConst_def]
    exact hsum.trans halg
  have hdec := P.lyapunov_decrease hseq hsmooth hyS hlips hNBar_mem htrans hρ hk
  have hub_pos := ubarGamma_pos hseq.beta0_pos hseq.theta0_pos
  have hprimal_dec : P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4) -
      P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) ≤
      -(ubarGamma β₀ θ₀ / 16) * (‖dxV‖ ^ 2 + ‖dyV‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2) := by
    rw [ubarGamma_def]
    have h1 := mul_le_mul_of_nonneg_right (show min (4 * β₀) θ₀ / 16 ≤ β (k + 1) / 4 by
      linarith [min_le_left (4 * β₀) θ₀, (hseq.beta_bounds k).1]) (sq_nonneg ‖dxV‖)
    have h2 := mul_le_mul_of_nonneg_right (show min (4 * β₀) θ₀ / 16 ≤ θ (k + 1) / 16 by
      linarith [min_le_right (4 * β₀) θ₀, (hseq.theta_bounds k).1]) (sq_nonneg ‖dyV‖)
    have h3 := mul_le_mul_of_nonneg_right (show min (4 * β₀) θ₀ / 16 ≤ θ k / 16 by
      linarith [min_le_right (4 * β₀) θ₀, hk_eq ▸ (hseq.theta_bounds (k - 1)).1])
      (sq_nonneg ‖y k - y (k - 1)‖)
    linarith
  set M : ℝ := 2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S
  have hc_pos : 0 < P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax := by
    have hLψ_pos : 0 < Lψ := by
      have h1 := (psiLipConst_def P Lf LF MF Mw ρ).symm.le.trans hLψ
      have := hseq.rho_pos
      have h2 : 0 ≤ (MF + ‖matrixCLM P.G‖) * (2 + ρ * (MF + ‖matrixCLM P.G‖)) := by positivity
      linarith [hsmooth.Lf_pos, mul_nonneg hsmooth.LF_pos.le hMw_nn]
    rw [subdiffBoundConst_def]
    have := hseq.alpha_pos; have := hseq.rho_pos; have := hsmooth.Lh_pos; positivity
  have hM_pos : 0 < M := by linarith
  have hsum_ge : 4 / M ^ 2 * ‖q‖ ^ 2 ≤ ‖dxV‖ ^ 2 + ‖dyV‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2 := by
    have hq_sq_le' : ‖q‖ ^ 2 ≤ M ^ 2 / 4 * (‖dxV‖ ^ 2 + ‖dyV‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2) := by
      linarith [show (M / 2) ^ 2 = M ^ 2 / 4 by ring]
    have hmul := mul_le_mul_of_nonneg_left hq_sq_le' (by positivity : 0 ≤ 4 / M ^ 2)
    have hid : 4 / M ^ 2 * (M ^ 2 / 4 * (‖dxV‖ ^ 2 + ‖dyV‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2)) =
        ‖dxV‖ ^ 2 + ‖dyV‖ ^ 2 + ‖y k - y (k - 1)‖ ^ 2 := by field_simp [hM_pos.ne']
    linarith
  have hmul_dec := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ ubarGamma β₀ θ₀ / 16)
  have hid2 : ubarGamma β₀ θ₀ / 16 * (4 / M ^ 2 * ‖q‖ ^ 2) =
      ubarGamma β₀ θ₀ / (4 * M ^ 2) * ‖q‖ ^ 2 := by
    field_simp [hM_pos.ne']; ring
  exact ⟨q, hq_mem, hq_step, by linarith⟩

/-! ### Section 4.3: Lemma 9 (`added_lemma`) -/

/-- **Lemma 9(i)–(ii) (`added_lemma`)**: under boundedness and continuity of `g` on `Sx`, the
cluster set `Ω` of `(x_{k+1}, y_{k+1}, λ_{k+1}, y_k, θ_{k+1}/4)` is nonempty, compact, contained in
`critLyapunov ρ`, attracts `u_k` in `infDist`, and `P` is constant on `Ω` equal to `lim P_k`. -/
theorem exists_lyapunovReal_limit_and_clusterSet {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy) (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ) (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)
    (hf_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.f x') (hh_diff : ∀ y' ∈ Sy, ContDiffAt ℝ 1 P.h y')
    (hF_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.F x') (hg_cont : ContinuousOn P.g Sx) :
    let uSeq : ℕ → LyapunovSpace n p m :=
      fun k ↦ lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k) (θ (k + 1) / 4)
    let PSeq : ℕ → ℝ :=
      fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4)
    (Optimization.clusterSet uSeq).Nonempty ∧ IsCompact (Optimization.clusterSet uSeq) ∧
      Optimization.clusterSet uSeq ⊆ P.critLyapunov ρ ∧
      Tendsto (fun k ↦ Metric.infDist (uSeq k) (Optimization.clusterSet uSeq)) atTop (𝓝 0) ∧
      ∃ PStar : ℝ, Antitone PSeq ∧ Tendsto PSeq atTop (𝓝 PStar) ∧
        ∀ u ∈ Optimization.clusterSet uSeq, P.lyapunovFun ρ u = (PStar : EReal) := by
  dsimp only
  set uSeq : ℕ → LyapunovSpace n p m :=
    fun k ↦ lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k) (θ (k + 1) / 4)
  set PSeq : ℕ → ℝ :=
    fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4)
  obtain ⟨PBar, hP_lb⟩ := P.exists_lyapunovReal_lowerBound (θ := θ) hsmooth hxS hyS hlam_bdd
    hg_cont.lowerSemicontinuousOn (fun x' hx' ↦ (hf_diff x' hx').continuousAt.continuousWithinAt)
    (fun y' hy' ↦ (hh_diff y' hy').continuousAt.continuousWithinAt) hseq.rho_pos fun k hk ↦ by
      have h := (hseq.theta_bounds (k - 1)).1; rw [Nat.sub_add_cancel hk] at h
      exact hseq.theta0_pos.le.trans h
  have hP_anti : Antitone PSeq := antitone_nat_of_succ_le fun k ↦ by
    have hdec := P.lyapunov_decrease hseq hsmooth hyS hlips hNBar_mem htrans hρ (Nat.succ_pos k)
    rw [show k.succ + 1 = k + 2 from rfl, show k.succ = k + 1 from rfl, Nat.add_sub_cancel] at hdec
    have h1 := mul_nonneg (div_nonneg (hseq.beta0_pos.le.trans (hseq.beta_bounds (k + 1)).1)
      (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg ‖x (k + 2) - x (k + 1)‖)
    have h2 := mul_nonneg (div_nonneg (hseq.theta0_pos.le.trans (hseq.theta_bounds (k + 1)).1)
      (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg ‖y (k + 2) - y (k + 1)‖)
    have h3 := mul_nonneg (div_nonneg (hseq.theta0_pos.le.trans (hseq.theta_bounds k).1)
      (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg ‖y (k + 1) - y k‖)
    change PSeq (k + 1) - PSeq k ≤ _ at hdec; linarith
  have hP_bdd : BddBelow (Set.range PSeq) := ⟨PBar, fun _ ⟨k, hk⟩ ↦
    hk ▸ by simpa only [Nat.add_sub_cancel] using hP_lb (k + 1) (Nat.succ_pos k)⟩
  set PStar : ℝ := ⨅ k, PSeq k
  have hP_lim : Tendsto PSeq atTop (𝓝 PStar) := tendsto_atTop_ciInf hP_anti hP_bdd
  obtain ⟨Rx, hRx⟩ := hsmooth.compact_Sx.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨Ry, hRy⟩ := hsmooth.compact_Sy.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin p))
  obtain ⟨B, hB⟩ := hlam_bdd
  let Ru : ℝ := max Rx 0 + max Ry 0 + max B 0 + max Ry 0 + max θMax 0 / 4
  have hu_ball : ∀ k, uSeq k ∈ Metric.closedBall (0 : LyapunovSpace n p m) Ru := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbx := (Metric.mem_closedBall.1 (hRx (hxS (k + 1)))).trans (le_max_left Rx 0)
    have hby1 := (Metric.mem_closedBall.1 (hRy (hyS (k + 1)))).trans (le_max_left Ry 0)
    have hby0 := (Metric.mem_closedBall.1 (hRy (hyS k))).trans (le_max_left Ry 0)
    rw [dist_zero_right] at hbx hby1 hby0
    have hl_bd := (hB (k + 1)).trans (le_max_left B 0)
    have hθ_abs : |θ (k + 1) / 4| ≤ max θMax 0 / 4 := by
      rw [abs_of_nonneg (div_nonneg (hseq.theta0_pos.le.trans (hseq.theta_bounds k).1)
        (by norm_num))]
      exact div_le_div_of_nonneg_right ((hseq.theta_bounds k).2.trans (le_max_left θMax 0))
        (by norm_num)
    dsimp only [uSeq, Ru]
    exact (norm_lyapMk_le_add _ _ _).trans
      (by linarith [norm_pdMk_le_add (x (k + 1)) (y (k + 1)) (lam (k + 1))])
  have hK_comp : IsCompact (Metric.closedBall (0 : LyapunovSpace n p m) Ru) :=
    isCompact_closedBall 0 Ru
  have hΩ_ne : (Optimization.clusterSet uSeq).Nonempty :=
    Optimization.clusterSet_nonempty_of_isCompact hK_comp (Eventually.of_forall hu_ball)
  have hΩ_comp : IsCompact (Optimization.clusterSet uSeq) :=
    Optimization.isCompact_clusterSet_of_isCompact hK_comp (Eventually.of_forall hu_ball)
  have hinf0 :=
    Optimization.tendsto_infDist_clusterSet_zero_of_isCompact hK_comp (Eventually.of_forall hu_ball)
  obtain ⟨_, _, hdz_zero⟩ :=
    P.tendsto_steps_zero_of_isILADMMSeq hseq hsmooth hyS hlips hNBar_mem htrans hρ hP_lb
  obtain ⟨_, _, MF, _, _, hMF_bd⟩ := P.exists_grad_bounds_of_smoothAssump hsmooth
  obtain ⟨Lψ, _, hψ_lip⟩ := P.exists_gradXPsiRho_lip_on_compact ρ hseq.rho_pos.le hsmooth
    hF_diff hMF_bd ((norm_nonneg (lam 0)).trans (hB 0))
  obtain ⟨D_S, _, hDS⟩ := exists_diam_bound_of_isCompact hsmooth.compact_Sy
  choose p hp_mem hp_bd using P.lyapunov_subdiff_bound hseq hsmooth hyS
    (fun j ↦ hf_diff (x j) (hxS j)) (fun j ↦ hh_diff (y j) (hyS j))
    (fun j ↦ hF_diff (x j) (hxS j)) (fun j ↦ hMF_bd (x j) (hxS j))
    (fun j ↦ hψ_lip (x (j + 1)) (hxS (j + 1)) (x j) (hxS j) (y (j + 1)) (hyS (j + 1))
      (y j) (hyS j) (lam (j + 1))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hB (j + 1))
      (lam j) (by simpa [Metric.mem_closedBall, dist_zero_right] using hB j)) hDS
  have hΩ_prop : ∀ u ∈ Optimization.clusterSet uSeq,
      P.lyapunovFun ρ u = (PStar : EReal) ∧ u ∈ P.critLyapunov ρ := fun u hu ↦ by
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := (Optimization.mem_clusterSet_iff.1 hu).tendsto_subseq
    have hux := ((pdXCLM.comp lyapZCLM).continuous.tendsto u).comp hφ_lim
    have huy := ((pdYCLM.comp lyapZCLM).continuous.tendsto u).comp hφ_lim
    have huyb := (lyapYBarCLM.continuous.tendsto u).comp hφ_lim
    have hug := (lyapGammaCLM.continuous.tendsto u).comp hφ_lim
    have hul := ((pdLamCLM.comp lyapZCLM).continuous.tendsto u).comp hφ_lim
    have hx_Sx : pdX (lyapZ u) ∈ Sx := hsmooth.compact_Sx.isClosed.mem_of_tendsto hux
      (Eventually.of_forall fun j ↦ hxS (φ j + 1))
    have hy_Sy : pdY (lyapZ u) ∈ Sy := hsmooth.compact_Sy.isClosed.mem_of_tendsto huy
      (Eventually.of_forall fun j ↦ hyS (φ j + 1))
    have hx_dom := hsmooth.Sx_sub_dom hx_Sx; have hy_Y := hsmooth.Sy_sub_Y hy_Sy
    have hg_toReal := (EReal.tendsto_toReal (Convex.mem_effectiveDomain_iff.1 hx_dom).2
      (Convex.mem_effectiveDomain_iff.1 hx_dom).1).comp
      ((hg_cont (pdX (lyapZ u)) hx_Sx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hux
          (Eventually.of_forall fun j ↦ hxS (φ j + 1))))
    have hres_lim : Tendsto (fun j ↦ P.residual (x (φ j + 1)) (y (φ j + 1))) atTop
        (𝓝 (P.residual (pdX (lyapZ u)) (pdY (lyapZ u)))) := by
      simp_rw [residual_def]
      exact ((hF_diff (pdX (lyapZ u)) hx_Sx).continuousAt.tendsto.comp hux).add
        (((matrixCLM P.G).continuous.tendsto _).comp huy)
    have hpsi_lim : Tendsto (fun j ↦ P.psiRho ρ (x (φ j + 1)) (y (φ j + 1)) (lam (φ j + 1)))
        atTop (𝓝 (P.psiRho ρ (pdX (lyapZ u)) (pdY (lyapZ u)) (pdLam (lyapZ u)))) := by
      simp_rw [psiRho_def]
      exact (((hf_diff (pdX (lyapZ u)) hx_Sx).continuousAt.tendsto.comp hux).add
        (hul.inner hres_lim)).add (tendsto_const_nhds.mul (hres_lim.norm.pow 2))
    have hPSeq_lim_u : Tendsto (fun j ↦ PSeq (φ j)) atTop
        (𝓝 (P.lyapunovReal ρ (pdX (lyapZ u)) (pdY (lyapZ u)) (pdLam (lyapZ u))
          (lyapYBar u) (lyapGamma u))) := by
      simp_rw [PSeq, lyapunovReal_def, augLagReal_def]
      exact ((hg_toReal.add ((hh_diff (pdY (lyapZ u)) hy_Sy).continuousAt.tendsto.comp
        huy)).add hpsi_lim).add ((hug.div_const 2).mul ((huy.sub huyb).norm.pow 2))
    have hu_val : P.lyapunovFun ρ u = (PStar : EReal) := by
      conv_lhs => rw [← lyapMk_eta u, ← pdMk_eta (lyapZ u)]
      rw [P.lyapunovFun_eq_coe_lyapunovReal ρ (pdLam (lyapZ u)) (lyapYBar u) (lyapGamma u)
        hx_dom hy_Y, tendsto_nhds_unique hPSeq_lim_u (hP_lim.comp hφ_mono.tendsto_atTop)]
    have hp_lim : Tendsto (fun j ↦ p (φ j)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hp_bd (φ j))
        (by simpa [mul_zero] using (hdz_zero.comp hφ_mono.tendsto_atTop).const_mul _))
    have hval_j : ∀ j, (P.lyapunovFun ρ (uSeq (φ j))).toReal = PSeq (φ j) := fun j ↦ by
      dsimp only [uSeq, PSeq]
      rw [P.lyapunovFun_eq_coe_lyapunovReal ρ (lam (φ j + 1)) (y (φ j)) (θ (φ j + 1) / 4)
        (hseq.mem_dom (φ j + 1)) (hseq.mem_Y (φ j + 1)), EReal.toReal_coe]
    have hcrit : u ∈ P.critLyapunov ρ := by
      rw [mem_critLyapunov_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
      refine VariationalAnalysis.mem_limitingSubdiff_of_tendsto
        (hu_val ▸ EReal.coe_ne_bot _) (hu_val ▸ EReal.coe_ne_top _)
        (fun j ↦ (VariationalAnalysis.mem_innerLimitingSubdiff_iff).1 (hp_mem (φ j)))
        hφ_lim ?_ (by simpa only [Function.comp_def, map_zero] using
          ((innerSL ℝ).continuous.tendsto 0).comp hp_lim)
      rw [hu_val, EReal.toReal_coe]
      exact (hP_lim.comp hφ_mono.tendsto_atTop).congr (fun j ↦ (hval_j j).symm)
    exact ⟨hu_val, hcrit⟩
  exact ⟨hΩ_ne, hΩ_comp, fun u hu ↦ (hΩ_prop u hu).2, hinf0, PStar, hP_anti, hP_lim,
    fun u hu ↦ (hΩ_prop u hu).1⟩

/-- **Lemma 9(iii) (`added_lemma`)**: every critical point `u` of `P` satisfies `ȳ = y`,
`0 ∈ ∂L_ρ(z)`, and `(x, y, λ)` is a KKT point of the constrained problem. -/
theorem critLyapunov_isKKTPoint (ρ : ℝ) {u : LyapunovSpace n p m}
    (hf : ContDiffAt ℝ 1 P.f (pdX (lyapZ u)))
    (hh : ContDiffAt ℝ 1 P.h (pdY (lyapZ u)))
    (hF : ContDiffAt ℝ 1 P.F (pdX (lyapZ u)))
    (hu : u ∈ P.critLyapunov ρ) :
    lyapYBar u = pdY (lyapZ u) ∧
      (0 : PrimalDualSpace n p m) ∈
        VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) (lyapZ u) ∧
      P.IsKKTWith (pdX (lyapZ u)) (pdY (lyapZ u)) (pdLam (lyapZ u)) ∧
      P.IsKKTPoint (pdX (lyapZ u)) (pdY (lyapZ u)) := by
  rw [mem_critLyapunov_iff, P.mem_innerLimitingSubdiff_lyapunovFun_iff] at hu
  rcases hu with ⟨hz_mem, _, hg_eq⟩
  have hy_eq : lyapYBar u = pdY (lyapZ u) := by
    have hsq : ‖pdY (lyapZ u) - lyapYBar u‖ ^ 2 = 0 := by
      change (0 : ℝ) = ‖pdY (lyapZ u) - lyapYBar u‖ ^ 2 / 2 at hg_eq; linarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))).symm
  have hzg : lyapZ (lyapQuadGrad u) = 0 := by
    change pdMk 0 (lyapGamma u • (pdY (lyapZ u) - lyapYBar u)) 0 = 0
    rw [hy_eq, sub_self, smul_zero, pdMk_zero]
  have h0_mem : (0 : PrimalDualSpace n p m) ∈
      VariationalAnalysis.innerLimitingSubdiff (P.augLag ρ) (lyapZ u) := by
    have hz0 : (lyapZ (0 : LyapunovSpace n p m) : PrimalDualSpace n p m) = 0 := rfl
    rwa [hz0, hzg, sub_zero] at hz_mem
  obtain ⟨hx_dom, hy_Y⟩ := P.mem_dom_and_mem_Y_of_mem_innerLimitingSubdiff_augLag h0_mem
  have hkkt : P.IsKKTWith (pdX (lyapZ u)) (pdY (lyapZ u)) (pdLam (lyapZ u)) :=
    (P.mem_crit_augLag_iff_isKKTWith ρ hx_dom hy_Y hf hh hF).1
      (by simpa only [pdMk_eta] using h0_mem)
  exact ⟨hy_eq, h0_mem, hkkt, P.isKKTPoint_iff.2 ⟨pdLam (lyapZ u), hkkt⟩⟩

/-! ### Section 4.3: KL Telescoping Step, Tail Distance Bound, and Lemma 10 (`finite_length`) -/

/-- One-step KL telescoping bound (eq. (41) / `used_later`): whenever `u_{j+1} ∈ U` and
`0 < P_{j+1} - P* < τ` with `0 ≤ P_{j+2} - P*`,
`s_{j+1} ≤ ((32 * dc / ubar) * η) * (ψ(E_{j+1}) - ψ(E_{j+2})) + ((2c + θMax + D_S) / η) * s_j`.
-/
theorem kl_telescoping_step {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ MF Lψ D_S : ℝ}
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
    (hf_diff : ∀ k, ContDiffAt ℝ 1 P.f (x k)) (hh_diff : ∀ k, ContDiffAt ℝ 1 P.h (y k))
    (hF_diff : ∀ k, ContDiffAt ℝ 1 P.F (x k)) (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hψ_lip : ∀ k, ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
        P.gradXPsiRho ρ (x k) (y k) (lam k)‖ ≤
      Lψ * ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖)
    (hDS : ∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S)
    {U : Set (LyapunovSpace n p m)} {PStar τ η : ℝ} {ψ : ℝ → ℝ}
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ) U PStar τ ψ)
    (hη : 0 < η) {j : ℕ}
    (hu_mem : lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4) ∈ U)
    (hE_pos : 0 < P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4) -
      PStar)
    (hE_lt : P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4) -
      PStar < τ)
    (hE1_nn : 0 ≤ P.lyapunovReal ρ (x (j + 2)) (y (j + 2)) (lam (j + 2)) (y (j + 1))
      (θ (j + 2) / 4) - PStar) :
    ‖x (j + 2) - x (j + 1)‖ + ‖y (j + 2) - y (j + 1)‖ + ‖lam (j + 2) - lam (j + 1)‖ ≤
      (32 * dualCouplingFactor θMax Lh κ σ / ubarGamma β₀ θ₀) * η *
        (ψ (P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j)
            (θ (j + 1) / 4) - PStar) -
          ψ (P.lyapunovReal ρ (x (j + 2)) (y (j + 2)) (lam (j + 2)) (y (j + 1))
            (θ (j + 2) / 4) - PStar)) +
      ((2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) / η) *
        (‖x (j + 1) - x j‖ + ‖y (j + 1) - y j‖ + ‖lam (j + 1) - lam j‖) := by
  set u1 := lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4)
  set P1 := P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4)
  set P2 := P.lyapunovReal ρ (x (j + 2)) (y (j + 2)) (lam (j + 2)) (y (j + 1)) (θ (j + 2) / 4)
  set dz0 := pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1)) - pdMk (x j) (y j) (lam j)
  set dz1 := pdMk (x (j + 2)) (y (j + 2)) (lam (j + 2)) - pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))
  set s0 := ‖x (j + 1) - x j‖ + ‖y (j + 1) - y j‖ + ‖lam (j + 1) - lam j‖
  set s1 := ‖x (j + 2) - x (j + 1)‖ + ‖y (j + 2) - y (j + 1)‖ + ‖lam (j + 2) - lam (j + 1)‖
  set C0 : ℝ := 16 * dualCouplingFactor θMax Lh κ σ / ubarGamma β₀ θ₀
  set M : ℝ := 2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S
  have hub_pos := ubarGamma_pos hseq.beta0_pos hseq.theta0_pos
  have hdc_pos := dualCouplingFactor_pos θMax Lh κ σ
  have hC0_pos : 0 < C0 := by positivity
  obtain ⟨p, hp_mem, hp_bd⟩ :=
    P.lyapunov_subdiff_bound hseq hsmooth hyS hf_diff hh_diff hF_diff hMF hψ_lip hDS j
  have hdec := P.lyapunov_decrease_step_norm_sq hseq hsmooth hyS hlips hNBar_mem htrans hρ
    (Nat.succ_pos j)
  rw [show j.succ + 1 = j + 2 from rfl, show j.succ = j + 1 from rfl, Nat.add_sub_cancel] at hdec
  have hu1_val : P.lyapunovFun ρ u1 = (P1 : EReal) :=
    P.lyapunovFun_eq_coe_lyapunovReal ρ (lam (j + 1)) (y j) (θ (j + 1) / 4)
      (hseq.mem_dom (j + 1)) (hseq.mem_Y (j + 1))
  have hkl_ineq : 1 ≤ deriv ψ (P1 - PStar) * ‖p‖ := by
    have h1 := hkl.2 u1 hu_mem (hu1_val ▸ EReal.coe_ne_bot _) (hu1_val ▸ EReal.coe_ne_top _)
      (by rw [hu1_val, EReal.toReal_coe]; exact ⟨by linarith, by linarith⟩)
      (innerSL ℝ p) ((VariationalAnalysis.mem_innerLimitingSubdiff_iff).1 hp_mem)
    rwa [hu1_val, EReal.toReal_coe, innerSL_apply_norm] at h1
  have hdz_le_diff : ‖dz1‖ ^ 2 ≤ C0 * (P1 - P2) := by
    have hmul := mul_le_mul_of_nonneg_left (show ubarGamma β₀ θ₀ /
        (16 * dualCouplingFactor θMax Lh κ σ) * ‖dz1‖ ^ 2 ≤ P1 - P2 by linarith) hC0_pos.le
    have hid : C0 * (ubarGamma β₀ θ₀ / (16 * dualCouplingFactor θMax Lh κ σ) * ‖dz1‖ ^ 2) =
        ‖dz1‖ ^ 2 := by dsimp [C0]; field_simp [hub_pos.ne', hdc_pos.ne']
    linarith
  have hP2_le_P1 : P2 ≤ P1 := by nlinarith [sq_nonneg ‖dz1‖]
  have hconc := hkl.1.mul_sub_le_sub hE1_nn (by linarith) hE_lt hE_pos
  rw [show (P1 - PStar) - (P2 - PStar) = P1 - P2 by ring] at hconc
  set d : ℝ := C0 * (ψ (P1 - PStar) - ψ (P2 - PStar))
  have hd_nn : 0 ≤ d := mul_nonneg hC0_pos.le (sub_nonneg.2
    (hkl.1.strictMonoOn.monotoneOn ⟨hE1_nn, by linarith⟩ ⟨hE_pos.le, hE_lt⟩ (by linarith)))
  have hprod_le : ‖x (j + 2) - x (j + 1)‖ ^ 2 + ‖y (j + 2) - y (j + 1)‖ ^ 2 +
      ‖lam (j + 2) - lam (j + 1)‖ ^ 2 ≤ d * ‖p‖ := by
    have hdz_sq : ‖dz1‖ ^ 2 = ‖x (j + 2) - x (j + 1)‖ ^ 2 + ‖y (j + 2) - y (j + 1)‖ ^ 2 +
        ‖lam (j + 2) - lam (j + 1)‖ ^ 2 := by rw [← norm_pdMk_sq]; rfl
    have h1 := hdz_le_diff.trans (le_mul_of_one_le_left
      (mul_nonneg hC0_pos.le (sub_nonneg.2 hP2_le_P1)) hkl_ineq)
    have hfac := mul_le_mul_of_nonneg_left hconc (mul_nonneg (norm_nonneg p) hC0_pos.le)
    linarith
  have hsqrt : s1 ≤ 2 * η * d + (2 / η) * ‖p‖ := by
    have hcs : s1 ^ 2 ≤ 4 * (‖x (j + 2) - x (j + 1)‖ ^ 2 + ‖y (j + 2) - y (j + 1)‖ ^ 2 +
        ‖lam (j + 2) - lam (j + 1)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x (j + 2) - x (j + 1)‖ - ‖y (j + 2) - y (j + 1)‖),
        sq_nonneg (‖y (j + 2) - y (j + 1)‖ - ‖lam (j + 2) - lam (j + 1)‖),
        sq_nonneg (‖lam (j + 2) - lam (j + 1)‖ - ‖x (j + 2) - x (j + 1)‖)]
    have hη_sq : (2 * η * d + (2 / η) * ‖p‖) ^ 2 =
        4 * η ^ 2 * d ^ 2 + 8 * d * ‖p‖ + 4 / η ^ 2 * ‖p‖ ^ 2 := by field_simp [hη.ne']; ring
    have hsq : s1 ^ 2 ≤ (2 * η * d + (2 / η) * ‖p‖) ^ 2 := by
      have : 0 ≤ 4 * η ^ 2 * d ^ 2 := by positivity
      have : 0 ≤ 4 / η ^ 2 * ‖p‖ ^ 2 := by positivity
      linarith [mul_nonneg hd_nn (norm_nonneg p)]
    nlinarith [norm_nonneg (x (j + 2) - x (j + 1)), norm_nonneg (y (j + 2) - y (j + 1)),
      norm_nonneg (lam (j + 2) - lam (j + 1)), show 0 ≤ 2 * η * d + (2 / η) * ‖p‖ by positivity]
  have hp_s : (2 / η) * ‖p‖ ≤ (M / η) * s0 := by
    change ‖p‖ ≤ M / 2 * ‖dz0‖ at hp_bd
    by_cases hdz0 : ‖dz0‖ = 0
    · have hdz0' : dz0 = 0 := norm_eq_zero.1 hdz0
      have hs0 : s0 = 0 := by
        simp [s0, show x (j + 1) - x j = 0 from (congrArg pdX hdz0').trans rfl,
          show y (j + 1) - y j = 0 from (congrArg pdY hdz0').trans rfl,
          show lam (j + 1) - lam j = 0 from (congrArg pdLam hdz0').trans rfl]
      have hp0 : ‖p‖ = 0 := le_antisymm (by simpa [hdz0] using hp_bd) (norm_nonneg p)
      rw [hp0, hs0]; simp
    · have hdz0_pos : 0 < ‖dz0‖ := lt_of_le_of_ne (norm_nonneg dz0) (Ne.symm hdz0)
      have hM_nn : 0 ≤ M / 2 := by nlinarith [norm_nonneg p]
      have hdz_le : ‖dz0‖ ≤ s0 := by
        change ‖pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1)) - pdMk (x j) (y j) (lam j)‖ ≤ s0
        rw [pdMk_sub_pdMk]; exact norm_pdMk_le_add _ _ _
      have h2 := mul_le_mul_of_nonneg_left (hp_bd.trans (mul_le_mul_of_nonneg_left hdz_le hM_nn))
        (by positivity : 0 ≤ 2 / η)
      rwa [show 2 / η * (M / 2 * s0) = M / η * s0 by field_simp [hη.ne']] at h2
  have hd_eq : 2 * η * d = (32 * dualCouplingFactor θMax Lh κ σ / ubarGamma β₀ θ₀) * η *
      (ψ (P1 - PStar) - ψ (P2 - PStar)) := by dsimp only [d, C0]; ring
  linarith

/-- Reusable finite-length and tail-distance theorem under a uniform KL inequality on an
`ε`-neighborhood of `Ω`: gives `Summable s`, full convergence `z_k → z*` to a KKT point in
`Sx × Sy`, and the tail bound `‖z_k - z*‖ ≤ C₁ ψ(P_k - P*) + C₂ s_{k-1}` for `k ≥ k₁ ≥ 2`. -/
theorem tsum_steps_tail_le_of_uniform_subdiffKL {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy) (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ) (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)
    (hf_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.f x') (hh_diff : ∀ y' ∈ Sy, ContDiffAt ℝ 1 P.h y')
    (hF_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.F x') (hg_cont : ContinuousOn P.g Sx)
    {PStar ε τ : ℝ} {ψ : ℝ → ℝ}
    (hP_lim : Tendsto (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1))
      (y k) (θ (k + 1) / 4)) atTop (𝓝 PStar))
    (hε : 0 < ε)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ)
      {u | Metric.infDist u (Optimization.clusterSet (fun k ↦
        lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k) (θ (k + 1) / 4))) < ε}
      PStar τ ψ) :
    let s : ℕ → ℝ := fun l ↦ ‖x (l + 1) - x l‖ + ‖y (l + 1) - y l‖ + ‖lam (l + 1) - lam l‖
    Summable s ∧
      ∃ zStar : PrimalDualSpace n p m,
        Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar) ∧
        pdX zStar ∈ Sx ∧ pdY zStar ∈ Sy ∧
        P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧
        P.IsKKTPoint (pdX zStar) (pdY zStar) ∧
        ∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k ≥ k₁,
          ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤
            C₁ * ψ (P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar) +
            C₂ * s (k - 1) := by
  dsimp only
  set s : ℕ → ℝ := fun l ↦ ‖x (l + 1) - x l‖ + ‖y (l + 1) - y l‖ + ‖lam (l + 1) - lam l‖
  set zSeq : ℕ → PrimalDualSpace n p m := fun k ↦ pdMk (x k) (y k) (lam k)
  set PSeq : ℕ → ℝ :=
    fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4)
  obtain ⟨_, _, _, hinf0, _, hP_anti, _, _⟩ :=
    P.exists_lyapunovReal_limit_and_clusterSet hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem
      htrans hρ hf_diff hh_diff hF_diff hg_cont
  have hP_ge : ∀ k, PStar ≤ PSeq k := fun k ↦
    le_of_tendsto hP_lim (eventually_atTop.2 ⟨k, fun _ hm ↦ hP_anti hm⟩)
  have hs_nn : ∀ l, 0 ≤ s l := fun l ↦ by dsimp [s]; positivity
  have finish : Summable s →
      (∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k ≥ k₁,
        ∀ zStar, Tendsto zSeq atTop (𝓝 zStar) →
          ‖zSeq k - zStar‖ ≤ C₁ * ψ (P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1))
            (θ k / 4) - PStar) + C₂ * s (k - 1)) →
      Summable s ∧ ∃ zStar : PrimalDualSpace n p m, Tendsto zSeq atTop (𝓝 zStar) ∧
        pdX zStar ∈ Sx ∧ pdY zStar ∈ Sy ∧
        P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧
        P.IsKKTPoint (pdX zStar) (pdY zStar) ∧
        ∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k ≥ k₁,
          ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤ C₁ * ψ (P.lyapunovReal ρ (x k) (y k) (lam k)
            (y (k - 1)) (θ k / 4) - PStar) + C₂ * s (k - 1) :=
      fun hs_sum htail ↦ by
    obtain ⟨k₁, hk₁, C₁, hC₁, C₂, hC₂, hbd⟩ := htail
    have hdist_sum : Summable (fun l ↦ dist (zSeq l) (zSeq (l + 1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun l ↦ by
        rw [dist_eq_norm, norm_sub_rev]
        simpa only [zSeq, pdMk_sub_pdMk] using norm_pdMk_le_add (x (l + 1) - x l)
          (y (l + 1) - y l) (lam (l + 1) - lam l)) hs_sum
    obtain ⟨zStar, hz_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist_sum)
    have hxStar_Sx : pdX zStar ∈ Sx := hsmooth.compact_Sx.isClosed.mem_of_tendsto
      ((pdXCLM.continuous.tendsto zStar).comp hz_lim) (Eventually.of_forall hxS)
    obtain ⟨hx_Sx, hy_Sy, _, hkkt_with, hkkt_pt⟩ :=
      P.isKKTPoint_of_mem_clusterSet_augLag hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem
        htrans hρ hf_diff hh_diff hF_diff hg_cont.lowerSemicontinuousOn
        (hg_cont (pdX zStar) hxStar_Sx) (Optimization.mem_clusterSet_iff.2 hz_lim.mapClusterPt)
    exact ⟨hs_sum, zStar, hz_lim, hx_Sx, hy_Sy, hkkt_with, hkkt_pt,
      k₁, hk₁, C₁, hC₁, C₂, hC₂, fun k hk ↦ hbd k hk zStar hz_lim⟩
  by_cases hcase1 : ∃ K : ℕ, PSeq K = PStar
  · obtain ⟨K, hPK⟩ := hcase1
    have hP_const : ∀ m ≥ K, PSeq m = PStar := fun m hm ↦
      le_antisymm (hPK ▸ hP_anti hm) (hP_ge m)
    have hz_const : ∀ l ≥ K + 1, zSeq (l + 1) = zSeq l ∧ s l = 0 := fun l hl ↦ by
      have hdec := P.lyapunov_decrease_step_norm_sq hseq hsmooth hyS hlips hNBar_mem htrans hρ
        (by omega : 1 ≤ l)
      have hPl1 : P.lyapunovReal ρ (x l) (y l) (lam l) (y (l - 1)) (θ l / 4) = PSeq (l - 1) := by
        dsimp only [PSeq]; rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]
      rw [hPl1] at hdec
      change PSeq l - PSeq (l - 1) ≤ -(ubarGamma β₀ θ₀ / (16 * dualCouplingFactor θMax Lh κ σ)) *
        ‖zSeq (l + 1) - zSeq l‖ ^ 2 at hdec
      rw [hP_const l (by omega), hP_const (l - 1) (by omega), sub_self] at hdec
      have hpos : 0 < ubarGamma β₀ θ₀ / (16 * dualCouplingFactor θMax Lh κ σ) :=
        div_pos (ubarGamma_pos hseq.beta0_pos hseq.theta0_pos)
          (mul_pos (by norm_num) (dualCouplingFactor_pos θMax Lh κ σ))
      have hsq0 : ‖zSeq (l + 1) - zSeq l‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖zSeq (l + 1) - zSeq l‖]
      have heq : zSeq (l + 1) = zSeq l := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
      exact ⟨heq, by simp [s, show x (l + 1) = x l from by simpa [zSeq] using congrArg pdX heq,
        show y (l + 1) = y l from by simpa [zSeq] using congrArg pdY heq,
        show lam (l + 1) = lam l from by simpa [zSeq] using congrArg pdLam heq]⟩
    have hs_sum : Summable s := by
      rw [← summable_nat_add_iff (K + 1)]
      exact (summable_zero (α := ℝ)).congr fun m ↦ (hz_const (m + (K + 1)) (by omega)).2.symm
    refine finish hs_sum ⟨max K 1 + 1, by omega, 1, one_pos, 1, one_pos, fun k hk zStar hz_lim ↦ ?_⟩
    have hzk : ∀ m ≥ K + 1, zSeq m = zSeq (K + 1) := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih => rw [(hz_const m hm).1, ih]
    have hzStar_eq : zStar = zSeq (K + 1) := tendsto_nhds_unique hz_lim
      (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K + 1, fun m hm ↦ (hzk m hm).symm⟩))
    have hPk : P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) = PStar := by
      simpa only [PSeq, Nat.sub_add_cancel (by omega : 1 ≤ k)] using hP_const (k - 1) (by omega)
    rw [hzk k (by omega), hzStar_eq, sub_self, norm_zero, hPk, sub_self, hkl.1.map_zero,
      mul_zero, zero_add, one_mul]
    exact hs_nn (k - 1)
  · push Not at hcase1
    have hE_pos : ∀ j, 0 < PSeq j - PStar := fun j ↦
      sub_pos.2 (lt_of_le_of_ne (hP_ge j) (Ne.symm (hcase1 j)))
    obtain ⟨B, hB⟩ := hlam_bdd
    obtain ⟨_, _, MF, _, _, hMF_bd⟩ := P.exists_grad_bounds_of_smoothAssump hsmooth
    obtain ⟨Lψ, _, hψ_lip⟩ := P.exists_gradXPsiRho_lip_on_compact ρ hseq.rho_pos.le hsmooth
      hF_diff hMF_bd ((norm_nonneg (lam 0)).trans (hB 0))
    obtain ⟨D_S, _, hDS⟩ := exists_diam_bound_of_isCompact hsmooth.compact_Sy
    have hβ_pos := hseq.beta0_pos.trans_le ((hseq.beta_bounds 0).1.trans (hseq.beta_bounds 0).2)
    have hθ_pos := hseq.theta0_pos.trans_le ((hseq.theta_bounds 0).1.trans (hseq.theta_bounds 0).2)
    have hc_pos : 0 < P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax := by
      rw [subdiffBoundConst_def]; have := hseq.alpha_pos; have := hseq.rho_pos
      have := hsmooth.Lh_pos; positivity
    set M : ℝ := 2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S
    have hM_pos : 0 < M := by linarith
    set η : ℝ := 2 * M
    have hη_pos : 0 < η := by positivity
    set A : ℝ := (32 * dualCouplingFactor θMax Lh κ σ / ubarGamma β₀ θ₀) * η
    have hA_pos : 0 < A := mul_pos (div_pos (mul_pos (by norm_num)
      (dualCouplingFactor_pos θMax Lh κ σ)) (ubarGamma_pos hseq.beta0_pos hseq.theta0_pos)) hη_pos
    have hM_η : M / η = 1 / 2 := by dsimp [η]; field_simp [hM_pos.ne']
    obtain ⟨K_inf, hK_inf⟩ := eventually_atTop.1 (hinf0.eventually (Iio_mem_nhds hε))
    obtain ⟨K_tau, hK_tau⟩ := eventually_atTop.1
      ((hP_lim.sub_const PStar).eventually (Iio_mem_nhds (by simpa using hkl.1.eta_pos)))
    let K₀ := max K_inf K_tau; let k₁ := max K₀ 1 + 1
    have hstep_K₀ : ∀ j ≥ K₀, s (j + 1) ≤
        A * (ψ (PSeq j - PStar) - ψ (PSeq (j + 1) - PStar)) + (1 / 2) * s j := fun j hj ↦ by
      have htele := P.kl_telescoping_step hseq hsmooth hyS hlips hNBar_mem htrans hρ
        (fun l ↦ hf_diff (x l) (hxS l)) (fun l ↦ hh_diff (y l) (hyS l))
        (fun l ↦ hF_diff (x l) (hxS l)) (fun l ↦ hMF_bd (x l) (hxS l))
        (fun l ↦ hψ_lip (x (l + 1)) (hxS (l + 1)) (x l) (hxS l) (y (l + 1)) (hyS (l + 1))
          (y l) (hyS l) (lam (l + 1))
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hB (l + 1))
          (lam l) (by simpa [Metric.mem_closedBall, dist_zero_right] using hB l))
        hDS hkl hη_pos (hK_inf j ((le_max_left K_inf K_tau).trans hj))
        (hE_pos j) (by simpa [PSeq] using hK_tau j ((le_max_right K_inf K_tau).trans hj))
        (hE_pos (j + 1)).le
      simpa only [s, A, M, hM_η] using htele
    have hrange_le : ∀ k ≥ k₁, ∀ K : ℕ, ∑ i ∈ Finset.range K, s (k + i) ≤
        (2 * A) * ψ (PSeq (k - 1) - PStar) + 1 * s (k - 1) := fun k hk K ↦ by
      have hsum_step : ∑ i ∈ Finset.range K, s (k + i) ≤
          A * ∑ i ∈ Finset.range K, (ψ (PSeq ((k - 1) + i) - PStar) -
            ψ (PSeq ((k - 1) + i + 1) - PStar)) +
          (1 / 2) * ∑ i ∈ Finset.range K, s ((k - 1) + i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [show (k - 1) + i + 1 = k + i by omega] using
          hstep_K₀ ((k - 1) + i) (by omega)
      have htele_sum : ∑ i ∈ Finset.range K, (ψ (PSeq ((k - 1) + i) - PStar) -
          ψ (PSeq ((k - 1) + i + 1) - PStar)) =
          ψ (PSeq (k - 1) - PStar) - ψ (PSeq ((k - 1) + K) - PStar) := by
        simpa [Nat.add_assoc] using sum_range_sub_eq (fun i ↦ ψ (PSeq ((k - 1) + i) - PStar)) K
      have hψ_K_nn : 0 ≤ ψ (PSeq ((k - 1) + K) - PStar) :=
        hkl.1.nonneg ⟨(hE_pos _).le, by simpa [PSeq] using hK_tau ((k - 1) + K) (by omega)⟩
      have hs_shift : ∑ i ∈ Finset.range K, s ((k - 1) + i) ≤
          s (k - 1) + ∑ i ∈ Finset.range K, s (k + i) := by
        have h1 : ∑ i ∈ Finset.range (K + 1), s ((k - 1) + i) =
            s (k - 1) + ∑ i ∈ Finset.range K, s (k + i) := by
          rw [Finset.sum_range_succ']
          simp only [show ∀ i, (k - 1) + (i + 1) = k + i by intro i; omega, Nat.add_zero]
          ring
        have h2 : ∑ i ∈ Finset.range K, s ((k - 1) + i) ≤
            ∑ i ∈ Finset.range (K + 1), s ((k - 1) + i) := by
          rw [Finset.sum_range_succ]; linarith [hs_nn ((k - 1) + K)]
        linarith
      rw [htele_sum] at hsum_step; nlinarith
    have hs_sum : Summable s := (summable_nat_add_iff k₁).1
      (summable_of_sum_range_le (fun i ↦ hs_nn (i + k₁))
        (fun K ↦ by simpa only [Nat.add_comm k₁] using hrange_le k₁ le_rfl K))
    refine finish hs_sum ⟨k₁, by omega, 2 * A, by linarith, 1, one_pos, fun k hk zStar hz_lim ↦ ?_⟩
    have hs_k : Summable (fun i ↦ s (k + i)) := by
      simpa only [Nat.add_comm k] using (summable_nat_add_iff k).2 hs_sum
    have htsum_le : ∑' i, s (k + i) ≤
        (2 * A) * ψ (P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar) +
          1 * s (k - 1) := by
      have heq : PSeq (k - 1) = P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) := by
        dsimp only [PSeq]; rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [← heq]
      exact le_of_tendsto hs_k.hasSum.tendsto_sum_nat (Eventually.of_forall (hrange_le k hk))
    have hnorm_le_tsum : ‖zSeq k - zStar‖ ≤ ∑' i, s (k + i) := by
      have hN_le : ∀ N : ℕ, ‖zSeq k - zSeq (k + N)‖ ≤ ∑' i, s (k + i) := fun N ↦ by
        have hsum_N : ‖zSeq k - zSeq (k + N)‖ ≤ ∑ i ∈ Finset.range N, s (k + i) := by
          induction N with
          | zero => simp
          | succ N ih =>
            have htri := norm_sub_le_norm_sub_add_norm_sub (zSeq k) (zSeq (k + N))
              (zSeq (k + (N + 1)))
            have hstep : ‖zSeq (k + N) - zSeq (k + (N + 1))‖ ≤ s (k + N) := by
              rw [norm_sub_rev, show k + (N + 1) = (k + N) + 1 by omega]
              simpa only [zSeq, pdMk_sub_pdMk] using norm_pdMk_le_add
                (x ((k + N) + 1) - x (k + N)) (y ((k + N) + 1) - y (k + N))
                (lam ((k + N) + 1) - lam (k + N))
            rw [Finset.sum_range_succ]; linarith
        exact hsum_N.trans (hs_k.sum_le_tsum _ fun i _ ↦ hs_nn (k + i))
      exact le_of_tendsto ((tendsto_const_nhds.sub (hz_lim.comp (tendsto_add_atTop_nat k))).norm)
        (Eventually.of_forall fun N ↦ by
          simpa only [Function.comp_apply, Nat.add_comm N k] using hN_le N)
    exact hnorm_le_tsum.trans htsum_le

/-- Finite-length property and full-sequence convergence to a KKT point under a uniform KL
inequality on an `ε`-neighborhood of `Ω`. -/
theorem finite_length_of_uniform_subdiffKL {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy) (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ) (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)
    (hf_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.f x') (hh_diff : ∀ y' ∈ Sy, ContDiffAt ℝ 1 P.h y')
    (hF_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.F x') (hg_cont : ContinuousOn P.g Sx)
    {PStar ε τ : ℝ} {ψ : ℝ → ℝ}
    (hP_lim : Tendsto (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1))
      (y k) (θ (k + 1) / 4)) atTop (𝓝 PStar))
    (hε : 0 < ε)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ)
      {u | Metric.infDist u (Optimization.clusterSet (fun k ↦
        lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k) (θ (k + 1) / 4))) < ε}
      PStar τ ψ) :
    Summable (fun l ↦ ‖x (l + 1) - x l‖ + ‖y (l + 1) - y l‖ + ‖lam (l + 1) - lam l‖) ∧
      ∃ zStar : PrimalDualSpace n p m,
        Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar) ∧
        pdX zStar ∈ Sx ∧ pdY zStar ∈ Sy ∧
        P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧
        P.IsKKTPoint (pdX zStar) (pdY zStar) := by
  obtain ⟨hs_sum, zStar, hz_lim, hx_Sx, hy_Sy, hkkt_with, hkkt_pt, _⟩ :=
    P.tsum_steps_tail_le_of_uniform_subdiffKL hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem
      htrans hρ hf_diff hh_diff hF_diff hg_cont hP_lim hε hkl
  exact ⟨hs_sum, zStar, hz_lim, hx_Sx, hy_Sy, hkkt_with, hkkt_pt⟩

/-- **Lemma 10 (`finite_length`)**: if `P` satisfies the local subdifferential KL property at every
cluster point `u ∈ Ω`, then `∑_k (‖Δx_k‖ + ‖Δy_k‖ + ‖Δλ_k‖) < ∞` and `(x_k, y_k, λ_k)` converges
to a KKT point of the constrained problem. -/
theorem finite_length_of_hasLocalSubdiffKLAt {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hxS : ∀ k, x k ∈ Sx) (hyS : ∀ k, y k ∈ Sy) (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ) (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)
    (hf_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.f x') (hh_diff : ∀ y' ∈ Sy, ContDiffAt ℝ 1 P.h y')
    (hF_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.F x') (hg_cont : ContinuousOn P.g Sx)
    (hkl : ∀ u ∈ Optimization.clusterSet (fun k ↦
        lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k) (θ (k + 1) / 4)),
      VariationalAnalysis.HasLocalSubdiffKLAt (P.lyapunovFun ρ) u) :
    Summable (fun l ↦ ‖x (l + 1) - x l‖ + ‖y (l + 1) - y l‖ + ‖lam (l + 1) - lam l‖) ∧
      ∃ zStar : PrimalDualSpace n p m,
        Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar) ∧
        pdX zStar ∈ Sx ∧ pdY zStar ∈ Sy ∧
        P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧
        P.IsKKTPoint (pdX zStar) (pdY zStar) := by
  obtain ⟨hΩ_ne, hΩ_comp, _, _, PStar, _, hP_lim, hP_const⟩ :=
    P.exists_lyapunovReal_limit_and_clusterSet hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem
      htrans hρ hf_diff hh_diff hF_diff hg_cont
  obtain ⟨ε, hε, τ, ψ, hsat⟩ :=
    VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact hΩ_comp hΩ_ne hP_const hkl
  exact P.finite_length_of_uniform_subdiffKL hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem
    htrans hρ hf_diff hh_diff hF_diff hg_cont hP_lim hε hsat

end ConstrainedOptProblem

end

end Papers.arxiv_2503_01060

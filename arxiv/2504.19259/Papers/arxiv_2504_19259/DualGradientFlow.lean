module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adwait Datar, Nihat Ay, "Convergence
   Properties of Natural Gradient Descent for Minimizing KL Divergence", arXiv:2504.19259 (v2),
   https://arxiv.org/abs/2504.19259. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2504_19259.ContinuousFlow
public import Papers.arxiv_2504_19259.NoiseRobustness
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
/-!
# Dual KL Divergence Gradient Flows and Exponential Convergence

Continuous-time Euclidean (`η`-, `θ`-coordinate) and Fisher–Rao natural gradient flows minimizing
the dual (reverse) Kullback–Leibler divergence `L^*_p(q) = D(q ‖ p)` on `openSimplex n` from
`arXiv:2504.19259v2` under standard Lean axioms (`gradient_flow_of_L_star.tex`, lines 1–92):
1. **Local compactness and convexity of dual KL sublevel sets**: Pinsker localization in mixture
   coordinates (`convex_sublevelOn_lossLStarEta`, `sublevelOn_lossLStarEta_subset_closedBall`,
   `isCompact_sublevelOn_lossLStarEta_of_le`, `exists_delta_isCompact_sublevelOn_lossLStarEta`),
   local positive-definite Hessian bounds `0 ≺ m^*_θ I ≼ ∇²L^*_p(θ) ≼ L^*_θ I ≺ I` near `φ_e(p)`
   (`exists_local_hessianMat_bounds_lossLStarTheta`, `eq:local_hessian_bounds`), and global
   sublevel localization in exponential coordinates (`exists_delta_lossLStarTheta_mem_closedBall`,
   `exists_delta_isCompact_convex_sublevelOn_lossLStarTheta`).
2. **Dual gradient flows and exponential convergence (`thm_conv_analysis_L_star`)**: exact natural
   gradient flow `natGradFlowThetaLStar` (`eq:grad_flow_natural_soln_L_star`), ODE derivative
   `hasDerivAt_natGradFlowThetaLStar`, uniqueness `natGradFlowThetaLStar_eqOn`, quadratic sandwich
   `quad_sandwich_lossLStarTheta_natGradFlow` (`eq:sandwich_KL_L_star`), canonical Euclidean flows
   `etaGradFlowLStar` and `thetaGradFlowLStar`, and full dual rate comparison
   `thm_conv_analysis_L_star` (`theom:conv_analysis_L_star`).
3. **End-to-end paper-wide joint non-vacuity (`paper_joint_nonvacuity`)**: concrete witness on
   `openSimplex 2` simultaneously inhabiting all primal, discrete, conditioning, noise-robustness,
   and dual convergence theorems.

Source discrepancies: None.
-/
public section
namespace Papers.arxiv_2504_19259
open Filter InnerProductSpace Matrix MeasureTheory Optimization ProbabilityTheory Real Set
open scoped Gradient Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Topology
local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "Δ[" m "]" => Fin (m + 1) → ℝ
local notation "𝗠[" m "]" => Matrix (Fin m) (Fin m) ℝ
local notation "S[" m "]" => openSimplex m
local notation "E[" m "]" => etaDomain m

private noncomputable def coordCLM {n : ℕ} (i : Fin n) : 𝔼[n] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
@[simp] private lemma coordCLM_apply {n : ℕ} (i : Fin n) (w : 𝔼[n]) :
    coordCLM i w = w.ofLp i := rfl
private lemma cdLStarEta {n : ℕ} {p : Δ[n]} (hp : p ∈ S[n]) :
    ContDiffOn ℝ 2 (lossLStarEta p) E[n] := (contDiffOn_lossLStarEta hp).of_le (by norm_num)
private lemma cdLStarTheta {n : ℕ} {p : Δ[n]} (hp : p ∈ S[n]) :
    ContDiffOn ℝ 2 (lossLStarTheta p) univ :=
  (contDiff_lossLStarTheta hp).contDiffOn.of_le (by norm_num)
private lemma lossLStarEta_min {n : ℕ} {p : Δ[n]} (hp : p ∈ S[n]) {η : 𝔼[n]} (hη : η ∈ E[n]) :
    lossLStarEta p (phiM p) ≤ lossLStarEta p η := by
  rw [lossLStarEta_phiM_self hp, lossLStarEta_def]
  exact simplexKL_nonneg (phiMInv_mem_openSimplex hη) hp
private lemma lossLStarTheta_min {n : ℕ} {p : Δ[n]} (hp : p ∈ S[n]) (θ : 𝔼[n]) :
    lossLStarTheta p (phiE p) ≤ lossLStarTheta p θ := by
  rw [lossLStarTheta_phiE_self hp, lossLStarTheta_def]
  exact simplexKL_nonneg (phiEInv_mem_openSimplex θ) hp
private lemma lossLStarEta_phiM_eq {n : ℕ} {p q₀ : Δ[n]} (hq₀ : q₀ ∈ S[n]) :
    lossLStarEta p (phiM q₀) = simplexKL q₀ p := by rw [lossLStarEta_def, phiMInv_phiM hq₀]
private lemma lossLStarTheta_phiE_eq {n : ℕ} {p q₀ : Δ[n]} (hq₀ : q₀ ∈ S[n]) :
    lossLStarTheta p (phiE q₀) = simplexKL q₀ p := by rw [lossLStarTheta_def, phiEInv_phiE hq₀]

/-! ### 1. Local Compactness and Convexity of Dual KL Sublevel Sets -/
section DualSublevelSets
variable {n : ℕ} {p : Δ[n]}
/-- Every sublevel set of `lossLStarEta p` (`p ∈ openSimplex n`) in `etaDomain n` is convex. -/
theorem convex_sublevelOn_lossLStarEta (hp : p ∈ S[n]) (C : ℝ) :
    Convex ℝ (sublevelOn E[n] (lossLStarEta p) C) := by
  rw [sublevelOn_def]; exact (convexOn_lossLStarEta hp).convex_le C
/-- Pinsker localization: for `r ≥ 0` and `C ≤ (1 / 2) r²`, the dual mixture sublevel set
`sublevelOn (etaDomain n) (lossLStarEta p) C` lies inside `Metric.closedBall (phiM p) r`. -/
theorem sublevelOn_lossLStarEta_subset_closedBall (hp : p ∈ S[n]) {r C : ℝ} (hr : 0 ≤ r)
    (hC : C ≤ (1 / 2 : ℝ) * r ^ 2) :
    sublevelOn E[n] (lossLStarEta p) C ⊆ Metric.closedBall (phiM p) r := by
  intro η hη; rw [mem_sublevelOn_iff] at hη
  have hpin := half_norm_phiM_sub_sq_le_simplexKL (phiMInv_mem_openSimplex hη.1) hp
  rw [phiM_phiMInv, ← lossLStarEta_def] at hpin; rw [Metric.mem_closedBall, dist_eq_norm]
  exact (abs_le_of_sq_le_sq' (by linarith [hη.2] : ‖η - phiM p‖ ^ 2 ≤ r ^ 2) hr).2
/-- Whenever `Metric.closedBall (phiM p) r ⊆ etaDomain n` (`r ≥ 0`) and `C ≤ (1 / 2) r²`, the dual
mixture sublevel set `sublevelOn (etaDomain n) (lossLStarEta p) C` is compact. -/
theorem isCompact_sublevelOn_lossLStarEta_of_le (hp : p ∈ S[n]) {r C : ℝ} (hr : 0 ≤ r)
    (hball : Metric.closedBall (phiM p) r ⊆ E[n]) (hC : C ≤ (1 / 2 : ℝ) * r ^ 2) :
    IsCompact (sublevelOn E[n] (lossLStarEta p) C) := by
  have hsub := sublevelOn_lossLStarEta_subset_closedBall hp hr hC
  rw [show sublevelOn E[n] (lossLStarEta p) C =
      Metric.closedBall (phiM p) r ∩ (lossLStarEta p) ⁻¹' Iic C from
    Subset.antisymm (fun η hη ↦ ⟨hsub hη, (mem_sublevelOn_iff.mp hη).2⟩)
      fun η hη ↦ mem_sublevelOn_iff.mpr ⟨hball hη.1, hη.2⟩]
  exact (isCompact_closedBall (phiM p) r).of_isClosed_subset
    (((contDiffOn_lossLStarEta hp).continuousOn.mono hball).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall isClosed_Iic) inter_subset_left
/-- Existence of a threshold `δ_η > 0` below which every sublevel set of `lossLStarEta p` on
`etaDomain n` is simultaneously compact and convex. -/
theorem exists_delta_isCompact_sublevelOn_lossLStarEta (hp : p ∈ S[n]) :
    ∃ δ_η > 0, ∀ C ≤ δ_η, IsCompact (sublevelOn E[n] (lossLStarEta p) C) ∧
      Convex ℝ (sublevelOn E[n] (lossLStarEta p) C) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_etaDomain n).mem_nhds (phiM_mem_etaDomain hp))
  exact ⟨(1 / 2 : ℝ) * r ^ 2, mul_pos (by norm_num) (sq_pos_of_pos hr_pos), fun C hC ↦
    ⟨isCompact_sublevelOn_lossLStarEta_of_le hp hr_pos.le hball hC,
      convex_sublevelOn_lossLStarEta hp C⟩⟩

private lemma continuous_hessianMat_of_contDiff {f : 𝔼[n] → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (hessianMat f) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun x ↦ by
    have hc := ContDiffAt.continuousAt_fderiv_gradient (hf.contDiffAt (x := x)) le_rfl
    let evalCLM := (coordCLM i).comp
      (ContinuousLinearMap.apply ℝ 𝔼[n] (EuclideanSpace.single j (1 : ℝ)))
    have heq (y : 𝔼[n]) : hessianMat f y i j = evalCLM (fderiv ℝ (∇ f) y) := by
      have hv := congrArg (· i) (hessianMat_mulVec f y (EuclideanSpace.single j (1 : ℝ)))
      rw [← TauCeti.fderiv_gradient] at hv; simpa [evalCLM, Matrix.mulVec, dotProduct] using hv
    simpa only [Function.comp_def, ← heq] using evalCLM.continuous.continuousAt.comp hc
private lemma continuous_minEigenvalue [NeZero n] {M : 𝔼[n] → 𝗠[n]} (hM : Continuous M)
    (hH : ∀ x, (M x).IsHermitian) : Continuous (fun x ↦ (hH x).minEigenvalue) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ tendsto_iff_dist_tendsto_zero.mpr ?_
  let supD (x : 𝔼[n]) : ℝ := (Fintype.card (Fin n) : ℝ) * Finset.univ.sup' Finset.univ_nonempty
    (fun q : Fin n × Fin n ↦ ‖M x q.1 q.2 - M x₀ q.1 q.2‖)
  have hsup : Tendsto supD (𝓝 x₀) (𝓝 0) := by
    have hc : Continuous (fun x : 𝔼[n] ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun q : Fin n × Fin n ↦ ‖M x q.1 q.2 - M x₀ q.1 q.2‖)) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun q _ ↦
        (((continuous_apply q.2).comp ((continuous_apply q.1).comp hM)).sub continuous_const).norm
    simpa [supD] using (hc.const_mul (Fintype.card (Fin n) : ℝ)).tendsto x₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup (fun _ ↦ dist_nonneg)
    fun x ↦ Real.dist_eq _ _ ▸ (hH x).abs_minEigenvalue_sub_le_card_mul_sup'_entry (hH x₀)

/-- Local uniform Hessian sandwich `0 < m^*_θ ≤ L^*_θ < 1` and strict convexity of
`lossLStarTheta p` on `Metric.ball (phiE p) (2 * ε)` around `phiE p`. -/
theorem exists_local_hessianMat_bounds_lossLStarTheta [NeZero n] (hp : p ∈ S[n]) :
    ∃ ε > 0, ∃ mStar_θ LStar_θ : ℝ, 0 < mStar_θ ∧ mStar_θ ≤ LStar_θ ∧ LStar_θ < 1 ∧
      StrictConvexOn ℝ (Metric.ball (phiE p) (2 * ε)) (lossLStarTheta p) ∧
      ∀ θ ∈ Metric.closedBall (phiE p) ε,
        (hessianMat (lossLStarTheta p) θ - mStar_θ • 1).PosSemidef ∧
        (LStar_θ • 1 - hessianMat (lossLStarTheta p) θ).PosSemidef ∧
        (hessianMat (lossLStarTheta p) θ).PosDef := by
  have hcd2 : ContDiff ℝ 2 (lossLStarTheta p) := (contDiff_lossLStarTheta hp).of_le (by norm_num)
  have hM₁ : Continuous (hessianMat (lossLStarTheta p)) := continuous_hessianMat_of_contDiff hcd2
  have hH₁ (θ : 𝔼[n]) : (hessianMat (lossLStarTheta p) θ).IsHermitian :=
    isHermitian_hessianMat hcd2.contDiffAt
  have hH₂ (θ : 𝔼[n]) : ((1 : 𝗠[n]) - hessianMat (lossLStarTheta p) θ).IsHermitian :=
    Matrix.isHermitian_one.sub (hH₁ θ)
  have hpd₁ : (hessianMat (lossLStarTheta p) (phiE p)).PosDef :=
    hessianMat_lossLStarTheta_at_opt hp ▸ posDef_hessianMat_psi (phiE p)
  have hpd₂ : ((1 : 𝗠[n]) - hessianMat (lossLStarTheta p) (phiE p)).PosDef :=
    hessianMat_lossLStarTheta_at_opt hp ▸ posDef_one_sub_hessianMat_psi (phiE p)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((continuous_minEigenvalue hM₁ hH₁).continuousAt (x := phiE p)).eventually
      (Ioi_mem_nhds ((hH₁ (phiE p)).posDef_iff_minEigenvalue_pos.mp hpd₁)))
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((continuous_minEigenvalue (continuous_const.sub hM₁) hH₂).continuousAt
      (x := phiE p)).eventually
        (Ioi_mem_nhds ((hH₂ (phiE p)).posDef_iff_minEigenvalue_pos.mp hpd₂)))
  set ε := min r₁ r₂ / 3; have hε : 0 < ε := div_pos (lt_min hr₁ hr₂) (by norm_num)
  set K := Metric.closedBall (phiE p) (2 * ε)
  have hK_pd₁ (θ : 𝔼[n]) (hθ : θ ∈ K) : (hessianMat (lossLStarTheta p) θ).PosDef := by
    refine (hH₁ θ).posDef_iff_minEigenvalue_pos.mpr (hb₁ ?_)
    rw [Metric.mem_closedBall] at hθ ⊢; dsimp only [ε] at hθ
    linarith [min_le_left r₁ r₂, lt_min hr₁ hr₂]
  have hK_pd₂ (θ : 𝔼[n]) (hθ : θ ∈ K) :
      ((1 : ℝ) • (1 : 𝗠[n]) - hessianMat (lossLStarTheta p) θ).PosDef := by
    rw [one_smul]; refine (hH₂ θ).posDef_iff_minEigenvalue_pos.mpr (hb₂ ?_)
    rw [Metric.mem_closedBall] at hθ ⊢; dsimp only [ε] at hθ
    linarith [min_le_right r₁ r₂, lt_min hr₁ hr₂]
  obtain ⟨mStar_θ, LStar_θ, hmL, hpsd, hm_pos, _, hL_lt1⟩ :=
    exists_hessianMat_eigenvalue_bounds_of_isCompact isOpen_univ (cdLStarTheta hp)
      (isCompact_closedBall (phiE p) (2 * ε)) ⟨phiE p, Metric.mem_closedBall_self (by positivity)⟩
      (subset_univ K)
  have hsc : StrictConvexOn ℝ (Metric.ball (phiE p) (2 * ε)) (lossLStarTheta p) :=
    strictConvexOn_of_posDef_hessianMat Metric.isOpen_ball (convex_ball (phiE p) (2 * ε))
      (cdLStarTheta hp |>.mono (subset_univ _))
      fun θ hθ ↦ hK_pd₁ θ (Metric.ball_subset_closedBall hθ)
  refine ⟨ε, hε, mStar_θ, LStar_θ, hm_pos hK_pd₁, hmL, hL_lt1 1 hK_pd₂, hsc, fun θ hθ ↦ ?_⟩
  have hθK : θ ∈ K := Metric.closedBall_subset_closedBall (by linarith) hθ
  exact ⟨(hpsd θ hθK).1, (hpsd θ hθK).2, hK_pd₁ θ hθK⟩
/-- Global sublevel localization for `lossLStarTheta p`: for every `ε > 0`, there exists `δ_θ > 0`
such that every `θ ∈ EuclideanSpace ℝ (Fin n)` with `lossLStarTheta p θ ≤ δ_θ` belongs to
`Metric.closedBall (phiE p) ε`. -/
theorem exists_delta_lossLStarTheta_mem_closedBall (hp : p ∈ S[n]) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_θ > 0, ∀ θ : 𝔼[n], lossLStarTheta p θ ≤ δ_θ → θ ∈ Metric.closedBall (phiE p) ε := by
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousWithinAt_iff.mp (continuousOn_phiE n p hp) ε hε
  refine ⟨(1 / 4 : ℝ) * ρ ^ 2, mul_pos (by norm_num) (sq_pos_of_pos hρ_pos), fun θ hloss ↦ ?_⟩
  set q := phiEInv θ; have hq : q ∈ S[n] := phiEInv_mem_openSimplex θ
  have hpin := half_l1_sq_le_simplexKL hq hp; rw [← lossLStarTheta_def] at hpin
  have hsq_lt : (∑ i, |q i - p i|) ^ 2 < ρ ^ 2 := by nlinarith [sq_pos_of_pos hρ_pos]
  have hsum_nonneg : 0 ≤ ∑ i, |q i - p i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_lt : ∑ i, |q i - p i| < ρ := by nlinarith [sq_nonneg (∑ i, |q i - p i| - ρ)]
  have hdist_q : dist q p < ρ := by
    rw [dist_eq_norm]; exact (pi_norm_le_iff_of_nonneg hsum_nonneg).mpr (fun i ↦ by
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (q j - p j)) (Finset.mem_univ i))
      |>.trans_lt hsum_lt
  have hdist_θ : dist (phiE q) (phiE p) < ε := hρ hq hdist_q
  rw [phiE_phiEInv] at hdist_θ; exact Metric.mem_closedBall.mpr hdist_θ.le
/-- Combined local curvature and global sublevel localization for `lossLStarTheta p`: below `δ_θ`,
every global sublevel set `sublevelOn Set.univ (lossLStarTheta p) C` lies in
`Metric.closedBall (phiE p) ε` and is both compact and convex. -/
theorem exists_delta_isCompact_convex_sublevelOn_lossLStarTheta [NeZero n] (hp : p ∈ S[n]) :
    ∃ ε > 0, ∃ δ_θ > 0, ∃ mStar_θ LStar_θ : ℝ,
      0 < mStar_θ ∧ mStar_θ ≤ LStar_θ ∧ LStar_θ < 1 ∧
      (∀ θ ∈ Metric.closedBall (phiE p) ε,
        (hessianMat (lossLStarTheta p) θ - mStar_θ • 1).PosSemidef ∧
        (LStar_θ • 1 - hessianMat (lossLStarTheta p) θ).PosSemidef ∧
        (hessianMat (lossLStarTheta p) θ).PosDef) ∧
      ∀ C ≤ δ_θ, sublevelOn univ (lossLStarTheta p) C ⊆ Metric.closedBall (phiE p) ε ∧
        IsCompact (sublevelOn univ (lossLStarTheta p) C) ∧
        Convex ℝ (sublevelOn univ (lossLStarTheta p) C) := by
  obtain ⟨ε, hε, mStar_θ, LStar_θ, hm, hmL, hL, hsc, hH⟩ :=
    exists_local_hessianMat_bounds_lossLStarTheta hp
  obtain ⟨δ_θ, hδ_θ, hloc⟩ := exists_delta_lossLStarTheta_mem_closedBall hp hε
  refine ⟨ε, hε, δ_θ, hδ_θ, mStar_θ, LStar_θ, hm, hmL, hL, hH, fun C hC ↦ ?_⟩
  have hsub : sublevelOn univ (lossLStarTheta p) C ⊆ Metric.closedBall (phiE p) ε :=
    fun θ hθ ↦ hloc θ ((mem_sublevelOn_iff.mp hθ).2.trans hC)
  have hclosed : IsClosed (sublevelOn univ (lossLStarTheta p) C) := by
    rw [sublevelOn_def]
    exact isClosed_univ.inter (isClosed_Iic.preimage (contDiff_lossLStarTheta hp).continuous)
  have heq_ball : sublevelOn univ (lossLStarTheta p) C =
      sublevelOn (Metric.ball (phiE p) (2 * ε)) (lossLStarTheta p) C :=
    Subset.antisymm (fun θ hθ ↦ mem_sublevelOn_iff.mpr
      ⟨Metric.closedBall_subset_ball (by linarith) (hsub hθ), (mem_sublevelOn_iff.mp hθ).2⟩)
      fun θ hθ ↦ mem_sublevelOn_iff.mpr ⟨mem_univ θ, (mem_sublevelOn_iff.mp hθ).2⟩
  exact ⟨hsub, (isCompact_closedBall (phiE p) ε).of_isClosed_subset hclosed hsub, by
    rw [heq_ball, sublevelOn_def]; exact hsc.convexOn.convex_le C⟩
end DualSublevelSets

/-! ### 2. Dual Gradient Flow Trajectories and Exponential Convergence -/
section DualFlows
variable {n : ℕ}
/-- Closed-form Fisher–Rao natural gradient flow `φ_e(p) + e^{-t} (φ_e(q₀) - φ_e(p))` of the dual
KL divergence `lossLStarTheta p` in exponential coordinates. -/
noncomputable def natGradFlowThetaLStar (p q₀ : Δ[n]) (t : ℝ) : 𝔼[n] :=
  phiE p + exp (-t) • (phiE q₀ - phiE p)
theorem natGradFlowThetaLStar_def (p q₀ : Δ[n]) :
    natGradFlowThetaLStar p q₀ = fun t ↦ phiE p + exp (-t) • (phiE q₀ - phiE p) := by rfl
@[simp, grind =] theorem natGradFlowThetaLStar_apply (p q₀ : Δ[n]) (t : ℝ) (i : Fin n) :
    (natGradFlowThetaLStar p q₀ t).ofLp i =
      Real.log (p i.castSucc / p (Fin.last n)) + exp (-t) *
        (Real.log (q₀ i.castSucc / q₀ (Fin.last n)) -
          Real.log (p i.castSucc / p (Fin.last n))) := by simp [natGradFlowThetaLStar_def]
@[simp] theorem natGradFlowThetaLStar_zero (p q₀ : Δ[n]) :
    natGradFlowThetaLStar p q₀ 0 = phiE q₀ := by ext i; simp [natGradFlowThetaLStar_def]
/-- `natGradFlowThetaLStar p q₀` converges to `phiE p` as `t → ∞`. -/
theorem tendsto_natGradFlowThetaLStar (p q₀ : Δ[n]) :
    Tendsto (natGradFlowThetaLStar p q₀) atTop (𝓝 (phiE p)) := by
  have hexp : Tendsto (fun t : ℝ ↦ exp (-t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa [natGradFlowThetaLStar_def] using (hexp.smul_const (phiE q₀ - phiE p)).const_add (phiE p)
/-- `natGradFlowThetaLStar p q₀` solves `θ_ng'(t) = -natGradLStarTheta p (θ_ng(t))`. -/
theorem hasDerivAt_natGradFlowThetaLStar {p : Δ[n]} (hp : p ∈ S[n]) (q₀ : Δ[n]) (t : ℝ) :
    HasDerivAt (natGradFlowThetaLStar p q₀)
      (-natGradLStarTheta p (natGradFlowThetaLStar p q₀ t)) t := by
  rw [natGradLStarTheta_eq_sub hp]
  have hd : HasDerivAt (fun s : ℝ ↦ phiE p + exp (-s) • (phiE q₀ - phiE p))
      ((-exp (-t)) • (phiE q₀ - phiE p)) t := by
    simpa using (((hasDerivAt_id t).fun_neg.exp).smul_const (phiE q₀ - phiE p)).const_add (phiE p)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp [natGradFlowThetaLStar_def])
/-- Uniqueness on `[0, ∞)` of solutions to `θ_ng'(t) = -natGradLStarTheta p (θ_ng(t))` starting at
`phiE q₀`. -/
theorem natGradFlowThetaLStar_eqOn {p q₀ : Δ[n]} {θ_ng : ℝ → 𝔼[n]} (hp : p ∈ S[n])
    (h0 : θ_ng 0 = phiE q₀)
    (hng : ∀ t ≥ 0, HasDerivWithinAt θ_ng (-natGradLStarTheta p (θ_ng t)) (Ici 0) t) :
    EqOn θ_ng (natGradFlowThetaLStar p q₀) (Ici 0) := by
  set w : ℝ → 𝔼[n] := fun t ↦ exp t • (θ_ng t - phiE p); intro t ht
  have hw_d (s : ℝ) (hs : s ≥ 0) : HasDerivWithinAt w 0 (Ici 0) s := by
    have hd := (hng s hs).sub_const (phiE p); rw [natGradLStarTheta_eq_sub hp] at hd
    exact ((Real.hasDerivAt_exp s).hasDerivWithinAt.smul hd).congr_deriv
      (by simp only [neg_sub]; rw [← smul_add]; simp)
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs ↦ (hw_d s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hw_d s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t (right_mem_Icc.mpr ht)
  simp only [w, exp_zero, one_smul, h0] at hconst; have hmul := congrArg (exp (-t) • ·) hconst
  simp only [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul] at hmul
  rw [natGradFlowThetaLStar_def]; dsimp; rw [← hmul, add_sub_cancel]

private def DualFlowHyp (U : Set 𝔼[n]) (f : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 f U ∧ x₀ ∈ U ∧ IsCompact (sublevelOn U f (f x₀))
private lemma DualFlowHyp.ex {U : Set 𝔼[n]} {f : 𝔼[n] → ℝ} {x₀ : 𝔼[n]} (h : DualFlowHyp U f x₀) :
    ∃ x : ℝ → 𝔼[n], x 0 = x₀ ∧ ∀ t ≥ 0, x t ∈ U ∧ HasDerivAt x (-∇ f (x t)) t :=
  exists_gradFlowOn_of_isCompact_sublevel (t₀ := 0) h.1 h.2.1 h.2.2.1 h.2.2.2
private noncomputable def mkDualFlow (U : Set 𝔼[n]) (f : 𝔼[n] → ℝ) (x₀ : 𝔼[n])
    (t : ℝ) : 𝔼[n] := by
  classical exact if h : DualFlowHyp U f x₀ then h.ex.choose t else x₀
private lemma mkDualFlow_zero (U : Set 𝔼[n]) (f : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) :
    mkDualFlow U f x₀ 0 = x₀ := by
  classical dsimp only [mkDualFlow]; split_ifs with h <;> [exact h.ex.choose_spec.1; rfl]
private lemma mkDualFlow_isGradFlowOn {U : Set 𝔼[n]} {f : 𝔼[n] → ℝ} {x₀ : 𝔼[n]}
    (h : DualFlowHyp U f x₀) : IsGradFlowOn f U 0 x₀ (mkDualFlow U f x₀) := by
  classical
  have heq : mkDualFlow U f x₀ = h.ex.choose := funext fun _ ↦ by simp [mkDualFlow, h]
  exact IsGradFlowOn.of_hasDerivAt (mkDualFlow_zero U f x₀)
    fun t ht ↦ heq ▸ h.ex.choose_spec.2 t ht
/-- Canonical mixture-coordinate gradient flow of `lossLStarEta p` starting at `phiM q₀`. -/
noncomputable def etaGradFlowLStar (p q₀ : Δ[n]) (t : ℝ) : 𝔼[n] :=
  mkDualFlow E[n] (lossLStarEta p) (phiM q₀) t
@[simp] theorem etaGradFlowLStar_zero (p q₀ : Δ[n]) : etaGradFlowLStar p q₀ 0 = phiM q₀ :=
  mkDualFlow_zero ..
/-- Canonical exponential-coordinate gradient flow of `lossLStarTheta p` starting at `phiE q₀`. -/
noncomputable def thetaGradFlowLStar (p q₀ : Δ[n]) (t : ℝ) : 𝔼[n] :=
  mkDualFlow univ (lossLStarTheta p) (phiE q₀) t
@[simp] theorem thetaGradFlowLStar_zero (p q₀ : Δ[n]) : thetaGradFlowLStar p q₀ 0 = phiE q₀ :=
  mkDualFlow_zero ..
/-- Quadratic sandwich `(m / 2) ‖θ_ng(t) - φ_e(p)‖² ≤ L^*_p(θ_ng(t))` and upper bound
`L^*_p(θ_ng(t)) ≤ (L / 2) ‖θ_ng(t) - φ_e(p)‖²` when `phiE q₀ ∈ Metric.closedBall (phiE p) ε`. -/
theorem quad_sandwich_lossLStarTheta_natGradFlow {p q₀ : Δ[n]} (hp : p ∈ S[n]) {ε m L : ℝ}
    (hε : 0 ≤ ε) (hq₀_ball : phiE q₀ ∈ Metric.closedBall (phiE p) ε)
    (hH : ∀ θ ∈ Metric.closedBall (phiE p) ε,
      (hessianMat (lossLStarTheta p) θ - m • 1).PosSemidef ∧
      (L • 1 - hessianMat (lossLStarTheta p) θ).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (m / 2) * ‖natGradFlowThetaLStar p q₀ t - phiE p‖ ^ 2 ≤
        lossLStarTheta p (natGradFlowThetaLStar p q₀ t) ∧
      lossLStarTheta p (natGradFlowThetaLStar p q₀ t) ≤
        (L / 2) * ‖natGradFlowThetaLStar p q₀ t - phiE p‖ ^ 2 := by
  have hmem_t : natGradFlowThetaLStar p q₀ t ∈ Metric.closedBall (phiE p) ε := by
    rw [Metric.mem_closedBall, dist_eq_norm, natGradFlowThetaLStar_def]; dsimp
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    have hq₀_norm : ‖phiE q₀ - phiE p‖ ≤ ε := by
      rwa [Metric.mem_closedBall, dist_eq_norm] at hq₀_ball
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (exp_le_one_iff.mpr (by linarith))).trans hq₀_norm
  have hgrad0 : ∇ (lossLStarTheta p) (phiE p) = 0 := by
    rw [gradient_lossLStarTheta hp (phiE p), sub_self, map_zero, neg_zero]
  have hquad := quad_sandwich_of_hessianMat_bounds isOpen_univ (cdLStarTheta hp) (subset_univ _)
    (convex_closedBall (phiE p) ε) (Metric.mem_closedBall_self hε) hgrad0 hH hmem_t
  rwa [lossLStarTheta_phiE_self hp, sub_zero] at hquad
/-- Dual convergence analysis on `openSimplex n` for sufficiently small initial divergence
`simplexKL q₀ p < δ`: global ODE existence and uniqueness on `[0, ∞)` for `etaGradFlowLStar` and
`thetaGradFlowLStar`, slow exponential decay (`rate < 2`) in `θ`-coordinates, fast exponential
decay (`rate > 2`) in `η`-coordinates, and exact `rate = 2` exponential decay along the Fisher–Rao
natural gradient flow. -/
theorem thm_conv_analysis_L_star [NeZero n] {p : Δ[n]} (hp : p ∈ S[n]) :
    ∃ δ > 0, ∀ q₀ ∈ S[n], q₀ ≠ p → simplexKL q₀ p < δ →
      (IsGradFlowOn (lossLStarEta p) E[n] 0 (phiM q₀) (etaGradFlowLStar p q₀) ∧
        ∀ η₁ η₂, IsGradFlowOn (lossLStarEta p) E[n] 0 (phiM q₀) η₁ →
          IsGradFlowOn (lossLStarEta p) E[n] 0 (phiM q₀) η₂ → EqOn η₁ η₂ (Ici 0)) ∧
      (IsGradFlowOn (lossLStarTheta p) univ 0 (phiE q₀) (thetaGradFlowLStar p q₀) ∧
        ∀ θ₁ θ₂, IsGradFlowOn (lossLStarTheta p) univ 0 (phiE q₀) θ₁ →
          IsGradFlowOn (lossLStarTheta p) univ 0 (phiE q₀) θ₂ → EqOn θ₁ θ₂ (Ici 0)) ∧
      ∀ (η θ θ_ng : ℝ → 𝔼[n]),
        IsGradFlowOn (lossLStarEta p) E[n] 0 (phiM q₀) η →
        IsGradFlowOn (lossLStarTheta p) univ 0 (phiE q₀) θ →
        (θ_ng 0 = phiE q₀ ∧
          ∀ t ≥ 0, HasDerivWithinAt θ_ng (-natGradLStarTheta p (θ_ng t)) (Ici 0) t) →
        (∃ mStar_θ LStar_θ cStar_θ cBarStar_θ : ℝ,
          0 < mStar_θ ∧ mStar_θ ≤ LStar_θ ∧ LStar_θ < 1 ∧ 0 < cStar_θ ∧ 0 < cBarStar_θ ∧
          ∀ t ≥ 0, cStar_θ * exp (-2 * t) ≤ cStar_θ * exp (-2 * LStar_θ * t) ∧
            cStar_θ * exp (-2 * LStar_θ * t) ≤ lossLStarTheta p (θ t) ∧
            lossLStarTheta p (θ t) ≤ cBarStar_θ * exp (-2 * mStar_θ * t)) ∧
        (∃ mStar_η LStar_η cStar_η : ℝ, 1 < mStar_η ∧ mStar_η ≤ LStar_η ∧ 0 < cStar_η ∧
          ∀ t ≥ 0, cStar_η * exp (-2 * LStar_η * t) ≤ lossLStarEta p (η t) ∧
            lossLStarEta p (η t) ≤ cStar_η * exp (-2 * mStar_η * t) ∧
            cStar_η * exp (-2 * mStar_η * t) ≤ cStar_η * exp (-2 * t)) ∧
        (∃ cStar₁ cStar₂ : ℝ, 0 < cStar₁ ∧ 0 < cStar₂ ∧
          ∀ t ≥ 0, cStar₁ * exp (-2 * t) ≤ lossLStarTheta p (θ_ng t) ∧
            lossLStarTheta p (θ_ng t) ≤ cStar₂ * exp (-2 * t)) := by
  obtain ⟨δ_η, hδ_η, hS_η⟩ := exists_delta_isCompact_sublevelOn_lossLStarEta hp
  obtain ⟨ε, hε, δ_θ, hδ_θ, mStar_θ, LStar_θ, hm_θ, hmL_θ, hL_θ, hH_θ, hS_θ⟩ :=
    exists_delta_isCompact_convex_sublevelOn_lossLStarTheta hp
  refine ⟨min δ_η δ_θ, lt_min hδ_η hδ_θ, fun q₀ hq₀ hq₀p hkl ↦ ?_⟩
  obtain ⟨hcomp_η, hconv_η⟩ :=
    hS_η _ ((lossLStarEta_phiM_eq hq₀).trans_le (hkl.le.trans (min_le_left _ _)))
  obtain ⟨hsub_θ, hcomp_θ, hconv_θ⟩ :=
    hS_θ _ ((lossLStarTheta_phiE_eq hq₀).trans_le (hkl.le.trans (min_le_right _ _)))
  have hhyp_η : DualFlowHyp E[n] (lossLStarEta p) (phiM q₀) :=
    ⟨isOpen_etaDomain n, cdLStarEta hp, phiM_mem_etaDomain hq₀, hcomp_η⟩
  have hhyp_θ : DualFlowHyp univ (lossLStarTheta p) (phiE q₀) :=
    ⟨isOpen_univ, cdLStarTheta hp, mem_univ _, hcomp_θ⟩
  have hc_pos : 0 < simplexKL q₀ p := simplexKL_pos_of_ne hq₀ hp hq₀p
  refine ⟨⟨mkDualFlow_isGradFlowOn hhyp_η,
      fun _ _ h₁ h₂ ↦ gradFlowOn_eqOn_of_isCompact_sublevel (isOpen_etaDomain n) (cdLStarEta hp)
        hcomp_η h₁ h₂⟩,
    ⟨mkDualFlow_isGradFlowOn hhyp_θ,
      fun _ _ h₁ h₂ ↦ gradFlowOn_eqOn_of_isCompact_sublevel isOpen_univ (cdLStarTheta hp)
        hcomp_θ h₁ h₂⟩,
    fun η θ θ_ng hη hθ hng ↦ ⟨?_, ?_, ?_⟩⟩
  · have hH_sub : ∀ y ∈ sublevelOn univ (lossLStarTheta p) (lossLStarTheta p (phiE q₀)),
        (hessianMat (lossLStarTheta p) y - mStar_θ • 1).PosSemidef ∧
        (LStar_θ • 1 - hessianMat (lossLStarTheta p) y).PosSemidef :=
      fun y hy ↦ ⟨(hH_θ y (hsub_θ hy)).1, (hH_θ y (hsub_θ hy)).2.1⟩
    have hdec := (prop_exp_decay_rate_gen isOpen_univ (cdLStarTheta hp) (mem_univ (phiE p))
      (fun y _ ↦ lossLStarTheta_min hp y) hm_θ hconv_θ hH_sub hθ).2
    have hc_θ : 0 < lossLStarTheta p (phiE q₀) := (lossLStarTheta_phiE_eq hq₀).symm ▸ hc_pos
    refine ⟨mStar_θ, LStar_θ, lossLStarTheta p (phiE q₀), lossLStarTheta p (phiE q₀),
      hm_θ, hmL_θ, hL_θ, hc_θ, hc_θ, fun t ht ↦ ?_⟩
    have hdt := hdec t ht; simp only [lossLStarTheta_phiE_self hp, sub_zero] at hdt
    exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hc_θ.le, hdt.1, hdt.2⟩
  · obtain ⟨mStar_η, LStar_η, hmL_η, hH_η, _, hgt1_η, _⟩ :=
      exists_hessianMat_eigenvalue_bounds_of_isCompact (isOpen_etaDomain n) (cdLStarEta hp)
        hcomp_η ⟨phiM q₀, mem_sublevelOn_iff.mpr ⟨phiM_mem_etaDomain hq₀, le_rfl⟩⟩
        fun _ hy ↦ (mem_sublevelOn_iff.mp hy).1
    have hm1_η : 1 < mStar_η := hgt1_η 1 fun y hy ↦ by
      simpa [one_smul] using
        posDef_hessianMat_lossLStarEta_sub_one hp (mem_sublevelOn_iff.mp hy).1
    have hdec := (prop_exp_decay_rate_gen (isOpen_etaDomain n) (cdLStarEta hp)
      (phiM_mem_etaDomain hp) (fun _ hy ↦ lossLStarEta_min hp hy) (zero_lt_one.trans hm1_η)
      hconv_η hH_η hη).2
    have hc_η : 0 < lossLStarEta p (phiM q₀) := (lossLStarEta_phiM_eq hq₀).symm ▸ hc_pos
    refine ⟨mStar_η, LStar_η, lossLStarEta p (phiM q₀), hm1_η, hmL_η, hc_η, fun t ht ↦ ?_⟩
    have hdt := hdec t ht; simp only [lossLStarEta_phiM_self hp, sub_zero] at hdt
    exact ⟨hdt.1, hdt.2, mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hc_η.le⟩
  · have heq := natGradFlowThetaLStar_eqOn hp hng.1 hng.2
    have hq₀_ball : phiE q₀ ∈ Metric.closedBall (phiE p) ε :=
      hsub_θ (mem_sublevelOn_iff.mpr ⟨mem_univ _, le_rfl⟩)
    have hnorm_pos : 0 < ‖phiE q₀ - phiE p‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hq₀p (injOn_phiE n hq₀ hp h)))
    refine ⟨(mStar_θ / 2) * ‖phiE q₀ - phiE p‖ ^ 2, (LStar_θ / 2) * ‖phiE q₀ - phiE p‖ ^ 2,
      by positivity, by nlinarith, fun t ht ↦ ?_⟩
    have hquad := quad_sandwich_lossLStarTheta_natGradFlow hp hε.le hq₀_ball
      (fun z hz ↦ ⟨(hH_θ z hz).1, (hH_θ z hz).2.1⟩) ht
    have hnsq :
        ‖natGradFlowThetaLStar p q₀ t - phiE p‖ ^ 2 = exp (-2 * t) * ‖phiE q₀ - phiE p‖ ^ 2 := by
      rw [natGradFlowThetaLStar_def]; dsimp
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_pow,
        ← exp_nat_mul]; congr 2; ring
    rw [hnsq] at hquad; rw [heq ht]; exact ⟨by linarith [hquad.1], by linarith [hquad.2]⟩
/-- Specialization of `thm_conv_analysis_L_star` directly to the canonical trajectories
`thetaGradFlowLStar p q₀`, `etaGradFlowLStar p q₀`, and `natGradFlowThetaLStar p q₀`. -/
theorem thm_conv_analysis_L_star_flows [NeZero n] {p : Δ[n]} (hp : p ∈ S[n]) :
    ∃ δ > 0, ∀ q₀ ∈ S[n], q₀ ≠ p → simplexKL q₀ p < δ →
      IsGradFlowOn (lossLStarEta p) E[n] 0 (phiM q₀) (etaGradFlowLStar p q₀) ∧
      IsGradFlowOn (lossLStarTheta p) univ 0 (phiE q₀) (thetaGradFlowLStar p q₀) ∧
      (∃ mStar_θ LStar_θ cStar_θ cBarStar_θ : ℝ,
        0 < mStar_θ ∧ mStar_θ ≤ LStar_θ ∧ LStar_θ < 1 ∧ 0 < cStar_θ ∧ 0 < cBarStar_θ ∧
        ∀ t ≥ 0, cStar_θ * exp (-2 * t) ≤ cStar_θ * exp (-2 * LStar_θ * t) ∧
          cStar_θ * exp (-2 * LStar_θ * t) ≤ lossLStarTheta p (thetaGradFlowLStar p q₀ t) ∧
          lossLStarTheta p (thetaGradFlowLStar p q₀ t) ≤ cBarStar_θ * exp (-2 * mStar_θ * t)) ∧
      (∃ mStar_η LStar_η cStar_η : ℝ, 1 < mStar_η ∧ mStar_η ≤ LStar_η ∧ 0 < cStar_η ∧
        ∀ t ≥ 0, cStar_η * exp (-2 * LStar_η * t) ≤ lossLStarEta p (etaGradFlowLStar p q₀ t) ∧
          lossLStarEta p (etaGradFlowLStar p q₀ t) ≤ cStar_η * exp (-2 * mStar_η * t) ∧
          cStar_η * exp (-2 * mStar_η * t) ≤ cStar_η * exp (-2 * t)) ∧
      (∃ cStar₁ cStar₂ : ℝ, 0 < cStar₁ ∧ 0 < cStar₂ ∧
        ∀ t ≥ 0, cStar₁ * exp (-2 * t) ≤ lossLStarTheta p (natGradFlowThetaLStar p q₀ t) ∧
          lossLStarTheta p (natGradFlowThetaLStar p q₀ t) ≤ cStar₂ * exp (-2 * t)) := by
  obtain ⟨δ, hδ, hmain⟩ := thm_conv_analysis_L_star hp
  refine ⟨δ, hδ, fun q₀ hq₀ hq₀p hkl ↦ ?_⟩
  obtain ⟨⟨hη, _⟩, ⟨hθ, _⟩, hrates⟩ := hmain q₀ hq₀ hq₀p hkl
  obtain ⟨h₁, h₂, h₃⟩ := hrates _ _ _ hη hθ ⟨natGradFlowThetaLStar_zero p q₀,
    fun t _ ↦ (hasDerivAt_natGradFlowThetaLStar hp q₀ t).hasDerivWithinAt⟩
  exact ⟨hη, hθ, h₁, h₂, h₃⟩
end DualFlows

/-! ### 3. End-to-End Paper-Wide Joint Non-Vacuity -/
private lemma exists_perturbation_simplexKL_lt {n : ℕ} {p q₁ : Δ[n]} (hp : p ∈ S[n])
    (hq₁ : q₁ ∈ S[n]) (hne : q₁ ≠ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ ∈ S[n], q₀ ≠ p ∧ simplexKL q₀ p < δ := by
  let γ (s : ℝ) : Δ[n] := (1 - s) • p + s • q₁
  have hγ_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ S[n] :=
    convex_openSimplex n hp hq₁ (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hp_pos (i : Fin (n + 1)) : 0 < p i := (mem_openSimplex_iff.mp hp).1 i
  have hterm (i : Fin (n + 1)) :
      Tendsto (fun s : ℝ ↦ γ s i * Real.log (γ s i / p i)) (𝓝 0) (𝓝 0) := by
    have hc_i : Continuous (fun s : ℝ ↦ γ s i) := by
      dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    simpa [γ, div_self (hp_pos i).ne'] using Filter.Tendsto.mul (hc_i.continuousAt (x := 0))
      (((hc_i.div_const (p i)).continuousAt (x := 0)).log (by simp [γ, (hp_pos i).ne']))
  have hsum : ∀ u : Finset (Fin (n + 1)),
      Tendsto (fun s : ℝ ↦ ∑ i ∈ u, γ s i * Real.log (γ s i / p i)) (𝓝 0) (𝓝 0) := fun u ↦ by
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simpa [Finset.sum_insert ha] using (hterm a).add ih
  have htend : Tendsto (fun s : ℝ ↦ simplexKL (γ s) p) (𝓝 0) (𝓝 0) := by
    rw [funext fun s ↦ simplexKL_def (γ s) p]; exact hsum Finset.univ
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.mp htend δ hδ
  set s₀ := min (r / 2) (1 / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hr_pos) (by norm_num)
  have hs₀_Icc : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀_pos.le, (min_le_right _ _).trans (by norm_num)⟩
  have hγ_ne : γ s₀ ≠ p := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne; intro heq; have hi := congrFun heq i₀
    dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact mul_ne_zero hs₀_pos.ne' (sub_ne_zero.mpr hi₀) (by linarith)
  have hkl_dist := hr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (simplexKL_nonneg (hγ_mem hs₀_Icc) hp)] at hkl_dist
  exact ⟨γ s₀, hγ_mem hs₀_Icc, hγ_ne, hkl_dist⟩
/-- Paper-wide joint intended-domain non-vacuity on `openSimplex 2`: a single concrete pair
`(p, q₀)` with `p = lemma6CounterDist`, `q₀ ∈ openSimplex 2`, `q₀ ≠ p`, and `simplexKL q₀ p < δ`
for the dual-flow threshold `δ > 0`, paired with `(stdGaussianIIDMeasure 2, stdGaussianIIDSeq 2)`,
simultaneously inhabits all hypotheses and conclusions of primal gradient-flow convergence,
discrete-time convex-quadratic rates, nontrivial Hessian conditioning (`1 < cond`), multiplicative
and additive noise robustness, and dual KL gradient-flow convergence. -/
theorem paper_joint_nonvacuity :
    let p := lemma6CounterDist; let H_η := hessianMat varphi (phiM p)
    let μ := stdGaussianIIDMeasure 2; let δ_noise := stdGaussianIIDSeq 2
    ∃ hp : p ∈ S[2], ∃ δ > 0,
      (∀ q ∈ S[2], q ≠ p → simplexKL q p < δ →
        IsGradFlowOn (lossLStarEta p) E[2] 0 (phiM q) (etaGradFlowLStar p q) ∧
        IsGradFlowOn (lossLStarTheta p) univ 0 (phiE q) (thetaGradFlowLStar p q)) ∧
      ∃ q₀ ∈ S[2], q₀ ≠ p ∧ simplexKL q₀ p < δ ∧ IsZeroMeanUnitCovIID μ δ_noise ∧
        1 < H_η.l2CondNumber ∧
        ((∃ m_η L_η c_η cBar_η T : ℝ, 0 < T ∧ 1 < m_η ∧ m_η ≤ L_η ∧ 0 < c_η ∧ 0 < cBar_η ∧
            ∀ t ≥ T, c_η * exp (-2 * L_η * t) ≤ lossLqEta p (etaGradFlow p q₀ t) ∧
              lossLqEta p (etaGradFlow p q₀ t) ≤ cBar_η * exp (-2 * m_η * t) ∧
              cBar_η * exp (-2 * m_η * t) ≤ cBar_η * exp (-2 * t)) ∧
          (∃ m_θ L_θ c_θ : ℝ, 0 < m_θ ∧ m_θ ≤ L_θ ∧ L_θ < 1 ∧ 0 < c_θ ∧ ∀ t ≥ 0,
            c_θ * exp (-2 * t) ≤ c_θ * exp (-2 * L_θ * t) ∧
              c_θ * exp (-2 * L_θ * t) ≤ lossLqTheta p (thetaGradFlow p q₀ t) ∧
              lossLqTheta p (thetaGradFlow p q₀ t) ≤ c_θ * exp (-2 * m_θ * t)) ∧
          (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ≥ 0,
            c₁ * exp (-2 * t) ≤ lossLqEta p (natGradFlowEta p q₀ t) ∧
              lossLqEta p (natGradFlowEta p q₀ t) ≤ c₂ * exp (-2 * t))) ∧
        (let hQ_η := posDef_hessianMat_varphi (phiM_mem_etaDomain hp);
          ConvergesDiscreteRate (fun k ↦ quadObj H_η (phiM p)
            (quadGDTraj H_η (phiM p) (optimalQuadStep hQ_η) (phiM q₀) k))
            0 ((1 - 2 / (H_η.l2CondNumber + 1)) ^ 2) ∧
          ConvergesDiscreteRate (fun k ↦ quadObj 1 (phiM p) (natGradLinTrajEta p (1 / 2) q₀ k))
            0 ((1 - (1 / 2 : ℝ)) ^ 2)) ∧
        (Tendsto (fun k ↦
            ‖natGradRelPerturbedTrajEta p (fun _ ↦ (1 / 2 : ℝ) • (1 : 𝗠[2])) q₀ k - phiM p‖)
            atTop (𝓝 0) ∧
          (∃ Δ_η : 𝗠[2], ‖Δ_η‖ = 1 / H_η.l2CondNumber ∧ ∃ p_η ∈ S[2],
            ¬ Tendsto (fun k ↦ ‖etaRelPerturbedTraj hp (fun _ ↦ Δ_η) p_η k - phiM p‖)
              atTop (𝓝 0)) ∧
          Tendsto (fun k ↦
            secondMomentMatrix μ (fun ω ↦ etaAddNoiseTraj hp q₀ δ_noise k ω - phiM p))
            atTop (𝓝 (sigmaEta hp)) ∧
          (∀ k ≥ 1, secondMomentMatrix μ
            (fun ω ↦ natGradAddNoiseTrajEta p q₀ δ_noise k ω - phiM p) = 1)) ∧
        ((∃ mStar_θ LStar_θ cStar_θ cBarStar_θ : ℝ, 0 < mStar_θ ∧ mStar_θ ≤ LStar_θ ∧
            LStar_θ < 1 ∧ 0 < cStar_θ ∧ 0 < cBarStar_θ ∧ ∀ t ≥ 0,
              cStar_θ * exp (-2 * t) ≤ cStar_θ * exp (-2 * LStar_θ * t) ∧
              cStar_θ * exp (-2 * LStar_θ * t) ≤ lossLStarTheta p (thetaGradFlowLStar p q₀ t) ∧
              lossLStarTheta p (thetaGradFlowLStar p q₀ t) ≤
                cBarStar_θ * exp (-2 * mStar_θ * t)) ∧
          (∃ mStar_η LStar_η cStar_η : ℝ, 1 < mStar_η ∧ mStar_η ≤ LStar_η ∧ 0 < cStar_η ∧
            ∀ t ≥ 0, cStar_η * exp (-2 * LStar_η * t) ≤ lossLStarEta p (etaGradFlowLStar p q₀ t) ∧
              lossLStarEta p (etaGradFlowLStar p q₀ t) ≤ cStar_η * exp (-2 * mStar_η * t) ∧
              cStar_η * exp (-2 * mStar_η * t) ≤ cStar_η * exp (-2 * t)) ∧
          (∃ cStar₁ cStar₂ : ℝ, 0 < cStar₁ ∧ 0 < cStar₂ ∧ ∀ t ≥ 0,
            cStar₁ * exp (-2 * t) ≤ lossLStarTheta p (natGradFlowThetaLStar p q₀ t) ∧
              lossLStarTheta p (natGradFlowThetaLStar p q₀ t) ≤ cStar₂ * exp (-2 * t))) := by
  intro p H_η μ δ_noise; have hp : p ∈ S[2] := lemma6CounterDist_mem_openSimplex
  have hu : uniformDist 2 ∈ S[2] := uniformDist_mem_openSimplex 2
  have hu_ne : uniformDist 2 ≠ p := fun h ↦ by
    have h0 := congrFun h 0
    simp only [p, uniformDist_apply, lemma6CounterDist_def] at h0; norm_num at h0
  obtain ⟨δ, hδ, hdual⟩ := thm_conv_analysis_L_star_flows hp
  obtain ⟨q₀, hq₀, hq₀p, hkl⟩ := exists_perturbation_simplexKL_lt hp hu hu_ne hδ
  obtain ⟨_, _, hd_θ, hd_η, hd_ng⟩ := hdual q₀ hq₀ hq₀p hkl
  have hnorm_half : ∀ _ : ℕ, ‖(1 / 2 : ℝ) • (1 : 𝗠[2])‖ < 1 - (1 / 4 : ℝ) := fun _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_one]; norm_num
  obtain ⟨hrob_nat, Δ_η, _, hΔ_η, _, _, _, hp_η, _⟩ := thm_robustness hp
  have hadd := thm_robustness_additive hp q₀ (isZeroMeanUnitCovIID_stdGaussian 2)
  have hQ_η := posDef_hessianMat_varphi (phiM_mem_etaDomain hp)
  exact ⟨hp, δ, hδ, fun q hq hqp hkl' ↦ ⟨(hdual q hq hqp hkl').1, (hdual q hq hqp hkl').2.1⟩,
    q₀, hq₀, hq₀p, hkl, isZeroMeanUnitCovIID_stdGaussian 2,
    one_lt_l2CondNumber_hessianMat_lossLq (by decide) hp,
    theom_conv_analysis hp hq₀ hq₀p,
    ⟨(thm_nesterov_convex_quadratics hQ_η (phiM p) (phiM q₀)).2,
      (convergesDiscreteRate_natGradLinTrajEta p q₀ (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 2)).2.2⟩,
    ⟨hrob_nat q₀ hq₀ _ (by norm_num) hnorm_half, ⟨Δ_η, hΔ_η, hp_η⟩, hadd.1, hadd.2.2.2.2.2.1⟩,
    ⟨hd_θ, hd_η, hd_ng⟩⟩
end Papers.arxiv_2504_19259

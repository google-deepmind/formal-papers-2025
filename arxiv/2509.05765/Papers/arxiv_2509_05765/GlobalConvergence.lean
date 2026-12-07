module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.ClusterProperties

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global Convergence of Algorithm 1 (PGSSN)

This module formalizes Theorem 4.1, Remark 4.1(ii), and the
repaired closed-endpoint theorem (`θ = 1 / (2 - ϱ)` under eventually positive semidefinite `H_k`)
of Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton
Method for Prox-regular Optimization Problems* (`arXiv:2509.05765v1`), under standard Lean axioms.

## Main declarations

- `summable_increments_and_tendsto_of_hasSubdiffLojasiewiczAt`: finite-length summability of
  `{‖x^{k+1} - x^k‖}` and `{‖y^{k+1} - y^k‖}` and full convergence `x^k, y^k → x* ∈ 𝒳*` for
  `θ ∈ [1 / 2, 1 / (2 - ϱ))`.
- `summable_increments_and_tendsto_of_hasSubdiffLojasiewiczAt_mono`: Remark 4.1(ii) extension
  for any `θ₀ ∈ (0, 1 / (2 - ϱ))`.
- `summable_increments_and_tendsto_endpoint_of_eventually_psd`: repaired closed-endpoint convergence
  at `θ = 1 / (2 - ϱ)` when `H_k` is eventually positive semidefinite.

## Source correspondence

- Theorem 4.1 (`Final_version.tex:653-724`).
- Remark 4.1(ii) (`Final_version.tex:729`).

## Source clarifications

- Theorem 4.1 (`Final_version.tex:654, 701`) includes the closed right endpoint `θ = 1 / (2 - ϱ)`,
  at which the scalar desingularizing function `\widetilde{\phi}` in `Final_version.tex:701` has
  zero denominator `1 - θ (2 - ϱ) = 0`; we prove Theorem 4.1 on `[1 / 2, 1 / (2 - ϱ))` and extend
  it to the closed endpoint `θ = 1 / (2 - ϱ)` whenever `H_k` is eventually positive semidefinite.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {n : ℕ}

section Helpers

private lemma rpow_sub_rpow_ge_mul_deriv {a b q : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    q * a ^ (q - 1) * (a - b) ≤ a ^ q - b ^ q := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  · have hd : ∀ t ∈ Icc b a, HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le ht.1).ne')
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ q)
      (fun t ↦ q * t ^ (q - 1)) hlt (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
    have hca : a ^ (q - 1) ≤ c ^ (q - 1) := by
      have hc_pos : 0 < c := hb.trans hc.1
      rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg hc_pos.le, Real.rpow_neg (hb.trans hlt).le]
      rcases eq_or_lt_of_le hq1 with rfl | hq_lt
      · simp
      · rw [inv_le_inv₀ (Real.rpow_pos_of_pos (hb.trans hlt) _) (Real.rpow_pos_of_pos hc_pos _)]
        exact Real.rpow_le_rpow hc_pos.le hc.2.le (sub_pos.2 hq_lt).le
    exact (le_div_iff₀ (sub_pos.2 hlt)).1 ((mul_le_mul_of_nonneg_left hca hq0.le).trans_eq hc_eq)

end Helpers

/-! ### Theorem 4.1, Remark 4.1(ii), and Endpoint Analysis -/

section GlobalConvergence

variable {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EReal}
  {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
  {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m l : ℕ → ℕ}

private lemma run_const
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l) :
    IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh :=
  (isPGSSNRun_iff.1 hrun).1

private lemma run_step
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l) (k : ℕ) :
    y k ∈ O ∧ γ k ∈ Icc (1 / (L + α)) γBar ∧ x k ∈ pgMap f g (γ k) (y k) ∧
      (compositeObj f g (x k)).toReal ≤
        (forwardBackwardEnvelope f g (γ k) (y k)).toReal - (α / 2) * ‖x k - y k‖ ^ 2 ∧
      γTilde k = lTilde⁻¹ * β ^ m k ∧
      IsLeast {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g (lTilde⁻¹ * β ^ j)) (x k)}
        (m k) ∧
      H k ∈ fbeGenHessian f g (γTilde k) (x k) ∧ σ k ∈ Icc σLow σHigh ∧ ς k ∈ Icc ςLow ςHigh ∧
      d k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        (ς k * ‖pgResidual f g (γTilde k) (x k)‖ ^ ϱ) ∧
      IsMinOn (ssnSubproblemObj f g (γTilde k) τ (σ k) (x k) (H k))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
          (ς k * ‖pgResidual f g (γTilde k) (x k)‖ ^ ϱ)) (d k) ∧
      IsLeast {j : ℕ | IsSSNLineSearchAccepted O f g β L (γTilde k) (x k) (d k) j} (l k) ∧
      y (k + 1) = ssnTrialPoint f g β (γTilde k) (x k) (d k) (l k) := by
  have hs := (isPGSSNRun_iff.1 hrun).2 k
  rwa [isPGSSNStep_def] at hs

private lemma summable_norm_x_sub_y_of_kl
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x))
    {θ : ℝ} (hKL : ∀ xStar ∈ seqClusterSet x, HasSubdiffLojasiewiczAt (compositeObj f g) xStar θ) :
    Summable (fun k ↦ ‖x k - y k‖) := by
  let FBar : ℝ := ⨅ k, (compositeObj f g (x k)).toReal
  have hreg_copy := hreg
  have hprox_copy := hprox
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, hdom, hL, _, hfc2, hlip, _, hg_prop, _, _⟩
  rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _⟩
  have hanti_F := antitone_toReal_compositeObj hreg_copy hprox_copy hrun
  have hbdd_F := bddBelow_toReal_compositeObj hreg_copy hrun
  have hlim_F := tendsto_toReal_compositeObj hreg_copy hprox_copy hrun
  have hFBar_le : ∀ k : ℕ, FBar ≤ (compositeObj f g (x k)).toReal := fun k ↦ ciInf_le hbdd_F k
  by_cases hhit : ∃ k₀ : ℕ, (compositeObj f g (x k₀)).toReal = FBar
  · obtain ⟨k₀, hk₀⟩ := hhit
    have hzero : ∀ k ≥ k₀ + 1, ‖x k - y k‖ = 0 := fun k hk ↦ by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hdesc := toReal_compositeObj_succ_le_sub hreg_copy hprox_copy hrun j
      have hle_j : (compositeObj f g (x j)).toReal ≤ FBar := hk₀ ▸ hanti_F (by omega)
      have hge_j1 : FBar ≤ (compositeObj f g (x (j + 1))).toReal := hFBar_le (j + 1)
      have hsq0 : ‖x (j + 1) - y (j + 1)‖ ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
    rw [← summable_nat_add_iff (k₀ + 1)]
    refine (summable_zero (α := ℝ)).congr fun j ↦ ?_
    exact (hzero (j + (k₀ + 1)) (by omega)).symm
  · push Not at hhit
    have ht_pos : ∀ k : ℕ, 0 < (compositeObj f g (x k)).toReal - FBar := fun k ↦
      sub_pos.2 (lt_of_le_of_ne (hFBar_le k) (Ne.symm (hhit k)))
    have hsupp := (toReal_compositeObj_eq_and_tendsto_fbeStar_of_mem_seqClusterSet
      hreg_copy hprox_copy hrun hbdd).1
    have hcover : ∀ xStar : EuclideanSpace ℝ (Fin n),
        ∃ r η c : ℝ, xStar ∈ seqClusterSet x →
          0 < r ∧ 0 < η ∧ 0 < c ∧ θ ∈ Set.Ioo 0 1 ∧
          ∀ z ∈ Metric.ball xStar r,
            compositeObj f g z ≠ ⊥ → compositeObj f g z ≠ ⊤ →
              (compositeObj f g z).toReal ∈ Ioo FBar (FBar + η) →
              ∀ ξ ∈ limitingSubdiff (compositeObj f g) z,
                c * ((compositeObj f g z).toReal - FBar) ^ θ ≤ ‖ξ‖ := by
      intro xStar
      by_cases hx : xStar ∈ seqClusterSet x
      · obtain ⟨hθ, _, _, U, hU, η, hη, c, hc, hkl⟩ :=
          hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.1 (hKL xStar hx)
        obtain ⟨r, hr, hball_U⟩ := Metric.mem_nhds_iff.1 hU
        have hF_eq : (compositeObj f g xStar).toReal = FBar := (hsupp xStar hx).1
        refine ⟨r, η, c, fun _ ↦ ⟨hr, hη, hc, hθ, fun z hz hbot htop hzval ξ hξ ↦ ?_⟩⟩
        rw [← hF_eq] at hzval ⊢
        exact hkl z (hball_U hz) hbot htop hzval ξ hξ
      · exact ⟨1, 1, 1, fun h ↦ absurd h hx⟩
    choose r η c hc_spec using hcover
    obtain ⟨x₀, hx₀⟩ := seqClusterSet_nonempty_of_isBounded hbdd
    have hθ_Ioo : θ ∈ Set.Ioo 0 1 := (hc_spec x₀ hx₀).2.2.2.1
    have hcomp_ω := isCompact_seqClusterSet_of_isBounded hbdd
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hcomp_ω.elim_finite_subcover_image
      (fun xStar _ ↦ Metric.isOpen_ball)
      fun xStar hxStar ↦ mem_biUnion hxStar (Metric.mem_ball_self (hc_spec xStar hxStar).1)
    let sFin : Finset (EuclideanSpace ℝ (Fin n)) := hs_fin.toFinset
    have hs_ne : sFin.Nonempty := by
      rcases mem_iUnion₂.1 (hs_cov hx₀) with ⟨z, hzs, _⟩
      exact ⟨z, hs_fin.mem_toFinset.2 hzs⟩
    let ηStar : ℝ := sFin.inf' hs_ne η
    let cStar : ℝ := sFin.inf' hs_ne c
    have hηStar : 0 < ηStar := (Finset.lt_inf'_iff hs_ne).2 fun z hz ↦
      (hc_spec z (hs_sub (hs_fin.mem_toFinset.1 hz))).2.1
    have hcStar : 0 < cStar := (Finset.lt_inf'_iff hs_ne).2 fun z hz ↦
      (hc_spec z (hs_sub (hs_fin.mem_toFinset.1 hz))).2.2.1
    let U_cov : Set (EuclideanSpace ℝ (Fin n)) := ⋃ z ∈ s, Metric.ball z (r z)
    have hU_open : IsOpen U_cov := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hev_U := eventually_mem_open_of_seqClusterSet_subset hbdd hU_open hs_cov
    have hev_val : ∀ᶠ k in atTop, (compositeObj f g (x k)).toReal < FBar + ηStar :=
      (Metric.tendsto_nhds.1 hlim_F ηStar hηStar).mono fun k hk ↦ by
        rw [Real.dist_eq, abs_lt] at hk; linarith
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hev_U.and hev_val)
    let t : ℕ → ℝ := fun k ↦ (compositeObj f g (x k)).toReal - FBar
    let Δ : ℕ → ℝ := fun k ↦ (t k) ^ (1 - θ)
    have ht_anti : Antitone t := fun a b hab ↦ sub_le_sub_right (hanti_F hab) FBar
    have hinv_pos : 0 < 1 / (L + α) := div_pos one_pos (by linarith)
    have hkl_k : ∀ k ≥ K, cStar * (t k) ^ θ ≤ 2 * lTilde * ‖x k - y k‖ := fun k hk ↦ by
      obtain ⟨z, hzs, hball⟩ := mem_iUnion₂.1 (hK k hk).1
      have hz_mem : z ∈ sFin := hs_fin.mem_toFinset.2 hzs
      have hz_ω : z ∈ seqClusterSet x := hs_sub hzs
      have hc_le : cStar ≤ c z := Finset.inf'_le c hz_mem
      have hη_le : ηStar ≤ η z := Finset.inf'_le η hz_mem
      have htop_F : compositeObj f g (x k) ≠ ⊤ := by
        rw [compositeObj_apply]
        exact EReal.add_ne_top (EReal.coe_ne_top _)
          (mem_effDom_iff.1 (pgSSNRun_x_mem_effDom hrun k))
      have hbot_F : compositeObj f g (x k) ≠ ⊥ := by
        rw [compositeObj_apply]
        exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg_prop.ne_bot _⟩
      have hval_mem : (compositeObj f g (x k)).toReal ∈ Ioo FBar (FBar + η z) :=
        ⟨lt_of_le_of_ne (hFBar_le k) (Ne.symm (hhit k)), by linarith [(hK k hk).2]⟩
      have hγ_ge : 1 / (L + α) ≤ γ k := (run_step hrun k).2.1.1
      have hγ_pos : 0 < γ k := hinv_pos.trans_le hγ_ge
      let u_k := y k - γ k • gradient f (y k)
      let v_k := (γ k)⁻¹ • (u_k - x k)
      have hv_g : innerSL ℝ v_k ∈ limitingSubdiff g (x k) := by
        have hf_sub := frechetSubdiff_subset_limitingSubdiff _ _
          (mem_frechetSubdiff_of_mem_highOrderProxOp one_lt_two hγ_pos
            (mem_pgMap_iff.1 (run_step hrun k).2.2.1))
        have h_eq : ((1 / γ k) * ‖u_k - x k‖ ^ ((2 : ℝ) - 2)) • innerSL ℝ (u_k - x k) =
            innerSL ℝ v_k := by
          rw [show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, mul_one, one_div]
          exact (map_smul (innerSL ℝ) (γ k)⁻¹ (u_k - x k)).symm
        rwa [h_eq] at hf_sub
      have hfc1 : ContDiffAt ℝ 1 f (x k) :=
        ((hfc2.contDiffAt (hO.mem_nhds (hdom (pgSSNRun_x_mem_effDom hrun k)))).of_le one_le_two)
      have hξ_mem :
          innerSL ℝ (v_k + gradient f (x k)) ∈ limitingSubdiff (compositeObj f g) (x k) := by
        have hcomp_eq : compositeObj f g = fun w ↦ g w + ((f w : ℝ) : EReal) :=
          funext fun w ↦ by rw [compositeObj_apply, add_comm]
        rw [hcomp_eq, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hfc1]
        have hf_fd : fderiv ℝ f (x k) = innerSL ℝ (gradient f (x k)) :=
          (hasGradientAt_iff_hasFDerivAt.1
            (hfc1.differentiableAt one_ne_zero).hasGradientAt).fderiv
        have hin_eq : innerSL ℝ (v_k + gradient f (x k)) -
            fderiv ℝ f (x k) = innerSL ℝ v_k := by
          rw [hf_fd]
          ext w
          simp only [sub_apply, innerSL_apply_apply, inner_add_left]
          ring
        rwa [hin_eq]
      have hkl_z := (hc_spec z hz_ω).2.2.2.2 (x k) hball hbot_F htop_F hval_mem _ hξ_mem
      have hnorm_ξ : ‖innerSL ℝ (v_k + gradient f (x k))‖ ≤ 2 * lTilde * ‖x k - y k‖ := by
        have hnorm_id : ‖innerSL ℝ (v_k + gradient f (x k))‖ = ‖v_k + gradient f (x k)‖ :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map _
        rw [hnorm_id]
        have hv_eq : v_k + gradient f (x k) =
            (γ k)⁻¹ • (y k - x k) + (gradient f (x k) - gradient f (y k)) := by
          dsimp only [v_k, u_k]
          rw [show (y k - γ k • gradient f (y k)) - x k =
            (y k - x k) - γ k • gradient f (y k) by abel,
            smul_sub, inv_smul_smul₀ hγ_pos.ne']
          abel
        rw [hv_eq]
        have h1 : ‖(γ k)⁻¹ • (y k - x k)‖ ≤ (L + α) * ‖x k - y k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ_pos.le), norm_sub_rev]
          exact mul_le_mul_of_nonneg_right
            (by simpa [one_div] using inv_anti₀ hinv_pos hγ_ge) (norm_nonneg _)
        have h2 : ‖gradient f (x k) - gradient f (y k)‖ ≤ L * ‖x k - y k‖ :=
          hlip (x k) (hdom (pgSSNRun_x_mem_effDom hrun k)) (y k) (run_step hrun k).1
        calc ‖(γ k)⁻¹ • (y k - x k) + (gradient f (x k) - gradient f (y k))‖
            ≤ ‖(γ k)⁻¹ • (y k - x k)‖ + ‖gradient f (x k) - gradient f (y k)‖ := norm_add_le _ _
          _ ≤ (L + α) * ‖x k - y k‖ + L * ‖x k - y k‖ := add_le_add h1 h2
          _ ≤ 2 * lTilde * ‖x k - y k‖ := by
              have hnn := norm_nonneg (x k - y k)
              nlinarith
      exact (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (ht_pos k).le θ)).trans
        (hkl_z.trans hnorm_ξ)
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ_Ioo.2
    have hlTilde_pos : 0 < lTilde := by linarith
    let C : ℝ := 4 * lTilde / (cStar * (1 - θ) * α)
    have hC_pos : 0 < C := div_pos (by positivity) (mul_pos (mul_pos hcStar h1θ) hα)
    have hstep_ineq : ∀ k ≥ K,
        2 * ‖x (k + 1) - y (k + 1)‖ ≤ C * (Δ k - Δ (k + 1)) + ‖x k - y k‖ := fun k hk ↦ by
      have hdiff_pow : (1 - θ) * (t k) ^ (-θ) * (t k - t (k + 1)) ≤ Δ k - Δ (k + 1) := by
        have hd := rpow_sub_rpow_ge_mul_deriv (ht_pos (k + 1)) (ht_anti (Nat.le_succ k)) h1θ
          (by linarith [hθ_Ioo.1])
        have he1 : (1 - θ : ℝ) - 1 = -θ := by ring
        change (1 - θ) * (t k) ^ (-θ) * (t k - t (k + 1)) ≤
          (t k) ^ (1 - θ) - (t (k + 1)) ^ (1 - θ)
        rwa [← he1]
      have hpow_mul : (t k) ^ θ * (t k) ^ (-θ) = 1 := by
        rw [← Real.rpow_add (ht_pos k), add_neg_cancel, Real.rpow_zero]
      have htkθ_pos : 0 < (t k) ^ θ := Real.rpow_pos_of_pos (ht_pos k) θ
      have hmul_c : cStar * (1 - θ) * (t k - t (k + 1)) ≤
          (cStar * (t k) ^ θ) * (Δ k - Δ (k + 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hdiff_pow (mul_pos hcStar htkθ_pos).le
        have hlhs : cStar * (t k) ^ θ * ((1 - θ) * (t k) ^ (-θ) * (t k - t (k + 1))) =
            cStar * (1 - θ) * (t k - t (k + 1)) := by
          calc cStar * (t k) ^ θ * ((1 - θ) * (t k) ^ (-θ) * (t k - t (k + 1)))
              = cStar * (1 - θ) * ((t k) ^ θ * (t k) ^ (-θ)) * (t k - t (k + 1)) := by ring
            _ = cStar * (1 - θ) * (t k - t (k + 1)) := by rw [hpow_mul, mul_one]
        linarith
      have hΔ_nn : 0 ≤ Δ k - Δ (k + 1) := by
        have : 0 ≤ t k - t (k + 1) := sub_nonneg.2 (ht_anti (Nat.le_succ k))
        exact (mul_nonneg (mul_nonneg h1θ.le (Real.rpow_nonneg (ht_pos k).le (-θ))) this).trans
          hdiff_pow
      have hdesc_xy : (α / 2) * ‖x (k + 1) - y (k + 1)‖ ^ 2 ≤ t k - t (k + 1) := by
        have hd := toReal_compositeObj_succ_le_sub hreg_copy hprox_copy hrun k
        dsimp only [t]; linarith
      have hsq_le : ‖x (k + 1) - y (k + 1)‖ ^ 2 ≤ (C * (Δ k - Δ (k + 1))) * ‖x k - y k‖ := by
        have h1 : (cStar * (1 - θ) * (α / 2)) * ‖x (k + 1) - y (k + 1)‖ ^ 2 ≤
            cStar * (1 - θ) * (t k - t (k + 1)) := by
          rw [mul_assoc (cStar * (1 - θ))]
          exact mul_le_mul_of_nonneg_left hdesc_xy (mul_pos hcStar h1θ).le
        have h2 : (cStar * (t k) ^ θ) * (Δ k - Δ (k + 1)) ≤
            (2 * lTilde * ‖x k - y k‖) * (Δ k - Δ (k + 1)) :=
          mul_le_mul_of_nonneg_right (hkl_k k hk) hΔ_nn
        have h3 : (cStar * (1 - θ) * (α / 2)) * ‖x (k + 1) - y (k + 1)‖ ^ 2 ≤
            (2 * lTilde * (Δ k - Δ (k + 1))) * ‖x k - y k‖ := by linarith
        have hden : 0 < cStar * (1 - θ) * (α / 2) :=
          mul_pos (mul_pos hcStar h1θ) (half_pos hα)
        have h4 := div_le_div_of_nonneg_right h3 hden.le
        rw [mul_div_cancel_left₀ _ hden.ne'] at h4
        have hC_eq : 2 * lTilde * (Δ k - Δ (k + 1)) * ‖x k - y k‖ / (cStar * (1 - θ) * (α / 2)) =
            C * (Δ k - Δ (k + 1)) * ‖x k - y k‖ := by
          dsimp only [C]; field_simp [hcStar.ne', h1θ.ne', hα.ne']; ring
        rwa [hC_eq] at h4
      have hsq_sum : (2 * ‖x (k + 1) - y (k + 1)‖) ^ 2 ≤
          (C * (Δ k - Δ (k + 1)) + ‖x k - y k‖) ^ 2 := by
        have := sq_nonneg (C * (Δ k - Δ (k + 1)) - ‖x k - y k‖)
        nlinarith
      exact le_of_sq_le_sq hsq_sum (by positivity)
    have hsum_bdd : ∀ N : ℕ, ∑ j ∈ Finset.range N, ‖x (K + 1 + j) - y (K + 1 + j)‖ ≤
        ‖x K - y K‖ + C * Δ K := fun N ↦ by
      have hsum_step : ∑ j ∈ Finset.range N, (2 * ‖x (K + j + 1) - y (K + j + 1)‖) ≤
          ∑ j ∈ Finset.range N, (C * (Δ (K + j) - Δ (K + j + 1)) + ‖x (K + j) - y (K + j)‖) :=
        Finset.sum_le_sum fun j _ ↦ hstep_ineq (K + j) (by omega)
      simp_rw [Nat.add_assoc K _ 1] at hsum_step
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_range_sub' (fun j ↦ Δ (K + j)) N, add_zero] at hsum_step
      have hΔN : 0 ≤ Δ (K + N) := Real.rpow_nonneg (ht_pos (K + N)).le (1 - θ)
      have htele_Δ : C * (Δ K - Δ (K + N)) ≤ C * Δ K :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hΔN) hC_pos.le
      have hshift_xy : ∑ j ∈ Finset.range N, ‖x (K + j) - y (K + j)‖ ≤
          ‖x K - y K‖ + ∑ j ∈ Finset.range N, ‖x (K + (j + 1)) - y (K + (j + 1))‖ := by
        have h1 : (∑ j ∈ Finset.range N, ‖x (K + (j + 1)) - y (K + (j + 1))‖) -
            (∑ j ∈ Finset.range N, ‖x (K + j) - y (K + j)‖) =
            ‖x (K + N) - y (K + N)‖ - ‖x K - y K‖ := by
          simpa using (Finset.sum_range_sub (fun j ↦ ‖x (K + j) - y (K + j)‖) N)
        have hnn : 0 ≤ ‖x (K + N) - y (K + N)‖ := norm_nonneg _
        linarith
      have hrew : (∑ j ∈ Finset.range N, ‖x (K + 1 + j) - y (K + 1 + j)‖) =
          ∑ j ∈ Finset.range N, ‖x (K + (j + 1)) - y (K + (j + 1))‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [show K + 1 + j = K + (j + 1) by omega]
      rw [hrew]; linarith
    rw [← summable_nat_add_iff (K + 1)]
    refine summable_of_sum_range_le (c := ‖x K - y K‖ + C * Δ K)
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    simpa only [add_comm _ (K + 1)] using hsum_bdd N

private lemma summable_norm_pgResidualStar_rpow_of_mul_lt_one
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {θ μ : ℝ} (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hmul : θ * (2 - μ) < 1)
    (hKL : ∀ xStar ∈ seqClusterSet x, HasSubdiffLojasiewiczAt (compositeObj f g) xStar θ) :
    Summable (fun k ↦ ‖pgResidualStar f g lTilde (x k)‖ ^ μ) := by
  let FBar : ℝ := ⨅ k, (compositeObj f g (x k)).toReal
  have hreg_copy := hreg
  have hprox_copy := hprox
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, hdom, hL, _, hfc2, hlip, _, hg_prop, hg_lsc, _⟩
  rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _⟩
  have hlTilde_pos : 0 < lTilde := by linarith
  have hinv_pos : 0 < lTilde⁻¹ := inv_pos.2 hlTilde_pos
  have hinv_lt_L : lTilde⁻¹ < 1 / L := by
    rw [one_div]; exact inv_strictAnti₀ hL (by linarith)
  have hinvL : lTilde⁻¹ * L < 1 :=
    (mul_lt_mul_of_pos_right hinv_lt_L hL).trans_eq (one_div_mul_cancel hL.ne')
  have hinv_thresh : ENNReal.ofReal lTilde⁻¹ < highOrderProxThreshold g 2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hL)).2 hinv_lt_L).trans_le
      (isProxRegularObjective_iff.1 hprox_copy).2
  obtain ⟨kBar, hkBar⟩ := eventually_m_eq_zero_and_gammaTilde_eq_inv_lTilde
    hreg_copy hprox_copy hrun hbdd hmod
  obtain ⟨c₁Bar, hc₁, hdesc⟩ := exists_descent_const_pgSSNRun hreg_copy hprox_copy hrun hbdd
  have hanti_tail : Antitone (fun j ↦ (fbeStar f g lTilde (x (kBar + 1 + j))).toReal) := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    have hk1 : kBar < kBar + 1 + j := by omega
    have hk2 : kBar < kBar + 1 + (j + 1) := by omega
    have hd := (le_max_right _ _).trans (hdesc (kBar + 1 + j))
    have hγ1 := (hkBar (kBar + 1 + j) hk1).2.1
    have hγ2 := (hkBar (kBar + 1 + (j + 1)) hk2).2.1
    rw [show kBar + 1 + j + 1 = kBar + 1 + (j + 1) by omega, hγ1, hγ2] at hd
    have hnn : 0 ≤ c₁Bar * ‖pgResidual f g lTilde⁻¹ (x (kBar + 1 + j))‖ ^ 2 := by positivity
    rw [fbeStar_apply, fbeStar_apply]
    linarith
  have hsupp := toReal_compositeObj_eq_and_tendsto_fbeStar_of_mem_seqClusterSet
    hreg_copy hprox_copy hrun hbdd
  have hlim_fbe : Tendsto (fun k ↦ (fbeStar f g lTilde (x k)).toReal) atTop (𝓝 FBar) := hsupp.2
  have hFBar_le_tail : ∀ k > kBar, FBar ≤ (fbeStar f g lTilde (x k)).toReal := fun k hk ↦ by
    have hk_eq : k = kBar + 1 + (k - (kBar + 1)) := by omega
    have hlim_tail : Tendsto (fun j ↦ (fbeStar f g lTilde (x (kBar + 1 + j))).toReal)
        atTop (𝓝 FBar) := by
      have h := (tendsto_add_atTop_iff_nat (kBar + 1)).2 hlim_fbe
      simpa only [add_comm _ (kBar + 1)] using h
    have hge : FBar ≤ (fbeStar f g lTilde (x (kBar + 1 + (k - (kBar + 1))))).toReal :=
      le_of_tendsto hlim_tail (eventually_atTop.2 ⟨k - (kBar + 1), fun j hj ↦ hanti_tail hj⟩)
    rwa [← hk_eq] at hge
  by_cases hhit : ∃ k₀ > kBar, (fbeStar f g lTilde (x k₀)).toReal = FBar
  · obtain ⟨k₀, hk₀, hhit₀⟩ := hhit
    have hzero : ∀ k ≥ k₀, ‖pgResidualStar f g lTilde (x k)‖ ^ μ = 0 := fun k hk ↦ by
      have hk1 : kBar < k := lt_of_lt_of_le hk₀ hk
      have hk2 : kBar < k + 1 := by omega
      have hle_k : (fbeStar f g lTilde (x k)).toReal ≤ FBar := by
        have hk0_eq : k₀ = kBar + 1 + (k₀ - (kBar + 1)) := by omega
        have hk_eq : k = kBar + 1 + (k - (kBar + 1)) := by omega
        have ha := hanti_tail (show k₀ - (kBar + 1) ≤ k - (kBar + 1) by omega)
        dsimp only at ha
        rw [← hk0_eq, ← hk_eq] at ha
        linarith
      have hge_k1 : FBar ≤ (fbeStar f g lTilde (x (k + 1))).toReal := hFBar_le_tail (k + 1) hk2
      have hd := (le_max_right _ _).trans (hdesc k)
      have hγ1 := (hkBar k hk1).2.1
      have hγ2 := (hkBar (k + 1) hk2).2.1
      rw [hγ1, hγ2] at hd
      rw [fbeStar_apply] at hle_k hge_k1
      have hsq0 : ‖pgResidualStar f g lTilde (x k)‖ ^ 2 ≤ 0 := by
        rw [pgResidualStar_apply]; nlinarith
      have hnorm0 : ‖pgResidualStar f g lTilde (x k)‖ = 0 :=
        sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
      rw [hnorm0, Real.zero_rpow hμ.1.ne']
    rw [← summable_nat_add_iff k₀]
    exact (summable_zero (α := ℝ)).congr fun j ↦ (hzero (j + k₀) (by omega)).symm
  · push Not at hhit
    have hs_pos : ∀ k > kBar, 0 < (fbeStar f g lTilde (x k)).toReal - FBar := fun k hk ↦
      sub_pos.2 (lt_of_le_of_ne (hFBar_le_tail k hk) (Ne.symm (hhit k hk)))
    have hcover : ∀ xStar : EuclideanSpace ℝ (Fin n),
        ∃ r η c : ℝ, xStar ∈ seqClusterSet x →
          0 < r ∧ 0 < η ∧ 0 < c ∧
          ∀ z ∈ Metric.ball xStar r,
            fbeStar f g lTilde z ≠ ⊥ → fbeStar f g lTilde z ≠ ⊤ →
              (fbeStar f g lTilde z).toReal ∈ Ioo FBar (FBar + η) →
              ∀ ξ ∈ limitingSubdiff (fbeStar f g lTilde) z,
                c * ((fbeStar f g lTilde z).toReal - FBar) ^ θ ≤ ‖ξ‖ := by
      intro xStar
      by_cases hx : xStar ∈ seqClusterSet x
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hxStar_pg, _⟩ :=
          exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
            hreg_copy hprox_copy hrun hbdd hmod hx
        have hxStar_mem :
            xStar ∈ highOrderProxOp g 2 lTilde⁻¹ (xStar - lTilde⁻¹ • gradient f xStar) := by
          have : xStar ∈ pgMapStar f g lTilde xStar := by rw [hxStar_pg]; exact Set.mem_singleton _
          simpa [pgMapStar_apply] using this
        have hxStar_O : xStar ∈ O :=
          hdom (seqClusterSet_subset_effDom hreg_copy hprox_copy hrun hbdd hx)
        have hfbe_kl : HasSubdiffLojasiewiczAt (fbeStar f g lTilde) xStar θ := by
          have hdom_raw : {z | g z ≠ ⊤} ⊆ O := fun z hz ↦ hdom (mem_effDom_iff.2 hz)
          have hcomp_eq : (fun x ↦ (f x : EReal) + g x) = compositeObj f g :=
            funext fun x ↦ (compositeObj_apply f g x).symm
          have hkl_raw : HasSubdiffLojasiewiczAt (fun x ↦ (f x : EReal) + g x) xStar θ := by
            rw [hcomp_eq]; exact hKL xStar hx
          rw [fbeStar_def]
          exact hasSubdiffLojasiewiczAt_forwardBackwardEnvelope hO hg_prop hg_lsc hdom_raw
            hL.le hinv_pos hinv_thresh hinvL hfc2 hlip hxStar_O hxStar_mem hθ hkl_raw
        obtain ⟨_, _, _, U, hU, η, hη, c, hc, hkl⟩ :=
          hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.1 hfbe_kl
        obtain ⟨r, hr, hball_U⟩ := Metric.mem_nhds_iff.1 hU
        have hF_eq : (fbeStar f g lTilde xStar).toReal = FBar := (hsupp.1 xStar hx).2
        refine ⟨r, η, c, fun _ ↦ ⟨hr, hη, hc, fun z hz hbot htop hzval ξ hξ ↦ ?_⟩⟩
        rw [← hF_eq] at hzval ⊢
        exact hkl z (hball_U hz) hbot htop hzval ξ hξ
      · exact ⟨1, 1, 1, fun h ↦ absurd h hx⟩
    choose r η c hc_spec using hcover
    obtain ⟨x₀, hx₀⟩ := seqClusterSet_nonempty_of_isBounded hbdd
    have hcomp_ω := isCompact_seqClusterSet_of_isBounded hbdd
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hcomp_ω.elim_finite_subcover_image
      (fun xStar _ ↦ Metric.isOpen_ball)
      fun xStar hxStar ↦ mem_biUnion hxStar (Metric.mem_ball_self (hc_spec xStar hxStar).1)
    let sFin : Finset (EuclideanSpace ℝ (Fin n)) := hs_fin.toFinset
    have hs_ne : sFin.Nonempty := by
      rcases mem_iUnion₂.1 (hs_cov hx₀) with ⟨z, hzs, _⟩
      exact ⟨z, hs_fin.mem_toFinset.2 hzs⟩
    let ηStar : ℝ := sFin.inf' hs_ne η
    let cStar : ℝ := sFin.inf' hs_ne c
    have hηStar : 0 < ηStar := (Finset.lt_inf'_iff hs_ne).2 fun z hz ↦
      (hc_spec z (hs_sub (hs_fin.mem_toFinset.1 hz))).2.1
    have hcStar : 0 < cStar := (Finset.lt_inf'_iff hs_ne).2 fun z hz ↦
      (hc_spec z (hs_sub (hs_fin.mem_toFinset.1 hz))).2.2.1
    let U_cov : Set (EuclideanSpace ℝ (Fin n)) := ⋃ z ∈ s, Metric.ball z (r z)
    have hU_open : IsOpen U_cov := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hev_U := eventually_mem_open_of_seqClusterSet_subset hbdd hU_open hs_cov
    have hev_val : ∀ᶠ k in atTop, (fbeStar f g lTilde (x k)).toReal < FBar + ηStar :=
      (Metric.tendsto_nhds.1 hlim_fbe ηStar hηStar).mono fun k hk ↦ by
        rw [Real.dist_eq, abs_lt] at hk; linarith
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hev_U.and hev_val)
    let K : ℕ := max K₀ (kBar + 1)
    have hK_gt : ∀ k ≥ K, kBar < k := fun k hk ↦ by omega
    let sSeq : ℕ → ℝ := fun k ↦ (fbeStar f g lTilde (x k)).toReal - FBar
    have hsSeq_anti : ∀ k ≥ K, sSeq (k + 1) ≤ sSeq k := fun k hk ↦ by
      have h1 : kBar + 1 ≤ k := hK_gt k hk
      have hk_eq : k = kBar + 1 + (k - (kBar + 1)) := by omega
      have hk1_eq : k + 1 = kBar + 1 + (k - (kBar + 1) + 1) := by omega
      dsimp only [sSeq]
      have ha := hanti_tail (Nat.le_succ (k - (kBar + 1)))
      dsimp only at ha
      rw [← hk_eq, ← hk1_eq] at ha; linarith
    have hkl_k : ∀ k ≥ K, cStar * (sSeq k) ^ θ ≤ 2 * ‖pgResidualStar f g lTilde (x k)‖ :=
      fun k hk ↦ by
      have hk0 : K₀ ≤ k := (le_max_left K₀ (kBar + 1)).trans hk
      obtain ⟨z, hzs, hball⟩ := mem_iUnion₂.1 (hK₀ k hk0).1
      have hz_mem : z ∈ sFin := hs_fin.mem_toFinset.2 hzs
      have hz_ω : z ∈ seqClusterSet x := hs_sub hzs
      have hc_le : cStar ≤ c z := Finset.inf'_le c hz_mem
      have hη_le : ηStar ≤ η z := Finset.inf'_le η hz_mem
      have htop_f : fbeStar f g lTilde (x k) ≠ ⊤ := by
        rw [fbeStar_apply]; exact forwardBackwardEnvelope_ne_top f hg_prop hinv_pos (x k)
      have hbot_f : fbeStar f g lTilde (x k) ≠ ⊥ := by
        rw [fbeStar_apply]
        exact forwardBackwardEnvelope_ne_bot f hg_prop hinv_pos hinv_thresh (x k)
      have hval_mem : (fbeStar f g lTilde (x k)).toReal ∈ Ioo FBar (FBar + η z) :=
        ⟨lt_of_le_of_ne (hFBar_le_tail k (hK_gt k hk)) (Ne.symm (hhit k (hK_gt k hk))),
          by linarith [(hK₀ k hk0).2]⟩
      let q_k := hessianShift f lTilde⁻¹ (x k) (pgResidualStar f g lTilde (x k))
      have hq_sub : q_k ∈ innerLimitingSubdiff (fbeStar f g lTilde) (x k) := by
        rw [(hkBar k (hK_gt k hk)).2.2.2.2.2]; exact Set.mem_singleton _
      have hξ_sub : innerSL ℝ q_k ∈ limitingSubdiff (fbeStar f g lTilde) (x k) :=
        mem_innerLimitingSubdiff_iff.1 hq_sub
      have hkl_z := (hc_spec z hz_ω).2.2.2 (x k) hball hbot_f htop_f hval_mem _ hξ_sub
      have hnorm_q : ‖innerSL ℝ q_k‖ ≤ 2 * ‖pgResidualStar f g lTilde (x k)‖ := by
        have hdual : ‖innerSL ℝ q_k‖ = ‖q_k‖ :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map q_k
        rw [hdual]
        have hQ : ‖hessianShift f lTilde⁻¹ (x k)‖ ≤ 1 + lTilde⁻¹ * L :=
          norm_hessianShift_le hO hL.le hinv_pos.le hlip
            (hdom (pgSSNRun_x_mem_effDom hrun k))
        have hQ2 : 1 + lTilde⁻¹ * L ≤ 2 := by
          have : lTilde⁻¹ * L < 1 := hinvL; linarith
        exact ((hessianShift f lTilde⁻¹ (x k)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hQ.trans hQ2) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (hs_pos k (hK_gt k hk)).le θ)).trans
        (hkl_z.trans hnorm_q)
    let p : ℝ := 1 - θ * (2 - μ)
    have hp_pos : 0 < p := sub_pos.2 hmul
    have hp_le : p ≤ 1 := by
      have h1 : 0 ≤ θ * (2 - μ) := mul_nonneg (by linarith [hθ.1]) (by linarith [hμ.2])
      dsimp only [p]; linarith
    have hstep_rpow : ∀ k ≥ K,
        ‖pgResidualStar f g lTilde (x k)‖ ^ μ ≤
          ((2 / cStar) ^ (2 - μ) / (p * c₁Bar)) *
            ((sSeq k) ^ p - (sSeq (k + 1)) ^ p) := fun k hk ↦ by
      have hsk := hs_pos k (hK_gt k hk)
      have hsk1 := hs_pos (k + 1) (by have := hK_gt k hk; omega)
      have hdiff_pow : p * (sSeq k) ^ (-(θ * (2 - μ))) * (sSeq k - sSeq (k + 1)) ≤
          (sSeq k) ^ p - (sSeq (k + 1)) ^ p := by
        have hd := rpow_sub_rpow_ge_mul_deriv hsk1 (hsSeq_anti k hk) hp_pos hp_le
        have he1 : p - 1 = -(θ * (2 - μ)) := by dsimp [p]; ring
        change p * (sSeq k) ^ (-(θ * (2 - μ))) * (sSeq k - sSeq (k + 1)) ≤
          (sSeq k) ^ p - (sSeq (k + 1)) ^ p
        rwa [← he1]
      have hr_lb : (cStar / 2) * (sSeq k) ^ θ ≤ ‖pgResidualStar f g lTilde (x k)‖ := by
        linarith [hkl_k k hk]
      have hpow_lb : (cStar / 2) ^ (2 - μ) * (sSeq k) ^ (θ * (2 - μ)) ≤
          ‖pgResidualStar f g lTilde (x k)‖ ^ (2 - μ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hr_lb (by linarith [hμ.2] : 0 ≤ 2 - μ)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hsk.le θ),
          ← Real.rpow_mul hsk.le] at h1
        exact h1
      have hr_pos : 0 < ‖pgResidualStar f g lTilde (x k)‖ := by
        have : 0 < (cStar / 2) * (sSeq k) ^ θ :=
          mul_pos (by positivity) (Real.rpow_pos_of_pos hsk θ)
        linarith
      have hpow_pos : 0 < ‖pgResidualStar f g lTilde (x k)‖ ^ (2 - μ) :=
        Real.rpow_pos_of_pos hr_pos _
      have hdesc_s : c₁Bar * ‖pgResidualStar f g lTilde (x k)‖ ^ 2 ≤ sSeq k - sSeq (k + 1) := by
        have hd := (le_max_right _ _).trans (hdesc k)
        have hk1 : kBar < k := hK_gt k hk
        have hk2 : kBar < k + 1 := by omega
        rw [(hkBar k hk1).2.1, (hkBar (k + 1) hk2).2.1] at hd
        rw [← fbeStar_apply, ← fbeStar_apply] at hd
        rw [pgResidualStar_apply]
        dsimp only [sSeq]; linarith
      have hmul_pos : 0 < (cStar / 2) ^ (2 - μ) * (sSeq k) ^ (θ * (2 - μ)) :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hsk _)
      have hmul_pow : (sSeq k) ^ (θ * (2 - μ)) * (sSeq k) ^ (-(θ * (2 - μ))) = 1 := by
        rw [← Real.rpow_add hsk, add_neg_cancel, Real.rpow_zero]
      have hΔ_nn : 0 ≤ (sSeq k) ^ p - (sSeq (k + 1)) ^ p :=
        (mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hsk.le _))
          (sub_nonneg.2 (hsSeq_anti k hk))).trans hdiff_pow
      have h1 : p * c₁Bar * (cStar / 2) ^ (2 - μ) * ‖pgResidualStar f g lTilde (x k)‖ ^ 2 ≤
          ‖pgResidualStar f g lTilde (x k)‖ ^ (2 - μ) * ((sSeq k) ^ p - (sSeq (k + 1)) ^ p) := by
        have hstep1 : p * c₁Bar * (cStar / 2) ^ (2 - μ) * ‖pgResidualStar f g lTilde (x k)‖ ^ 2 ≤
            (cStar / 2) ^ (2 - μ) * (sSeq k) ^ (θ * (2 - μ)) *
              ((sSeq k) ^ p - (sSeq (k + 1)) ^ p) := by
          have ha := mul_le_mul_of_nonneg_left hdiff_pow hmul_pos.le
          have hlhs : (cStar / 2) ^ (2 - μ) * (sSeq k) ^ (θ * (2 - μ)) *
              (p * (sSeq k) ^ (-(θ * (2 - μ))) * (sSeq k - sSeq (k + 1))) =
              p * (cStar / 2) ^ (2 - μ) * (sSeq k - sSeq (k + 1)) := by
            calc (cStar / 2) ^ (2 - μ) * (sSeq k) ^ (θ * (2 - μ)) *
                  (p * (sSeq k) ^ (-(θ * (2 - μ))) * (sSeq k - sSeq (k + 1)))
                = p * (cStar / 2) ^ (2 - μ) *
                    ((sSeq k) ^ (θ * (2 - μ)) * (sSeq k) ^ (-(θ * (2 - μ)))) *
                    (sSeq k - sSeq (k + 1)) := by ring
              _ = p * (cStar / 2) ^ (2 - μ) * (sSeq k - sSeq (k + 1)) := by rw [hmul_pow, mul_one]
          have hb : p * c₁Bar * (cStar / 2) ^ (2 - μ) * ‖pgResidualStar f g lTilde (x k)‖ ^ 2 ≤
              p * (cStar / 2) ^ (2 - μ) * (sSeq k - sSeq (k + 1)) := by
            rw [show p * c₁Bar * (cStar / 2) ^ (2 - μ) * ‖pgResidualStar f g lTilde (x k)‖ ^ 2 =
              p * (cStar / 2) ^ (2 - μ) * (c₁Bar * ‖pgResidualStar f g lTilde (x k)‖ ^ 2) by ring]
            exact mul_le_mul_of_nonneg_left hdesc_s (mul_nonneg hp_pos.le (by positivity))
          linarith
        exact hstep1.trans (mul_le_mul_of_nonneg_right hpow_lb hΔ_nn)
      have hdiv := div_le_div_of_nonneg_right h1 hpow_pos.le
      have hsplit : ‖pgResidualStar f g lTilde (x k)‖ ^ 2 /
          ‖pgResidualStar f g lTilde (x k)‖ ^ (2 - μ) =
          ‖pgResidualStar f g lTilde (x k)‖ ^ μ := by
        rw [← Real.rpow_natCast ‖pgResidualStar f g lTilde (x k)‖ 2, Nat.cast_ofNat,
          ← Real.rpow_sub hr_pos]
        congr 1; ring
      have hdiv2 : p * c₁Bar * (cStar / 2) ^ (2 - μ) * ‖pgResidualStar f g lTilde (x k)‖ ^ μ ≤
          (sSeq k) ^ p - (sSeq (k + 1)) ^ p := by
        calc p * c₁Bar * (cStar / 2) ^ (2 - μ) * ‖pgResidualStar f g lTilde (x k)‖ ^ μ
            = (p * c₁Bar * (cStar / 2) ^ (2 - μ) * ‖pgResidualStar f g lTilde (x k)‖ ^ 2) /
                ‖pgResidualStar f g lTilde (x k)‖ ^ (2 - μ) := by rw [← hsplit]; ring
          _ ≤ (‖pgResidualStar f g lTilde (x k)‖ ^ (2 - μ) * ((sSeq k) ^ p - (sSeq (k + 1)) ^ p)) /
                ‖pgResidualStar f g lTilde (x k)‖ ^ (2 - μ) := hdiv
          _ = (sSeq k) ^ p - (sSeq (k + 1)) ^ p := mul_div_cancel_left₀ _ hpow_pos.ne'
      have hden_pos : 0 < p * c₁Bar * (cStar / 2) ^ (2 - μ) :=
        mul_pos (mul_pos hp_pos hc₁) (Real.rpow_pos_of_pos (by positivity) _)
      have hfinal := (le_div_iff₀' hden_pos).2 hdiv2
      have hinv_eq : (2 / cStar) ^ (2 - μ) / (p * c₁Bar) =
          (p * c₁Bar * (cStar / 2) ^ (2 - μ))⁻¹ := by
        rw [show (2 / cStar) ^ (2 - μ) = ((cStar / 2) ^ (2 - μ))⁻¹ by
          rw [← Real.inv_rpow (by positivity), inv_div], div_eq_mul_inv, ← mul_inv, mul_comm]
      rwa [div_eq_inv_mul, ← hinv_eq] at hfinal
    rw [← summable_nat_add_iff K]
    refine summable_of_sum_range_le
      (c := ((2 / cStar) ^ (2 - μ) / (p * c₁Bar)) * (sSeq K) ^ p)
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) μ) fun N ↦ ?_
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦ hstep_rpow (K + j) (by omega)
    simp_rw [Nat.add_assoc K _ 1] at hsum
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ (sSeq (K + j)) ^ p) N] at hsum
    have hnonneg_N : 0 ≤ (sSeq (K + N)) ^ p :=
      Real.rpow_nonneg (hs_pos (K + N) (by have := hK_gt K le_rfl; omega)).le p
    have hcoef_nn : 0 ≤ (2 / cStar) ^ (2 - μ) / (p * c₁Bar) :=
      div_nonneg (Real.rpow_nonneg (by positivity) _) (mul_pos hp_pos hc₁).le
    have hrew : (∑ j ∈ Finset.range N, ‖pgResidualStar f g lTilde (x (j + K))‖ ^ μ) =
        ∑ j ∈ Finset.range N, ‖pgResidualStar f g lTilde (x (K + j))‖ ^ μ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [add_comm j K]
    rw [hrew]
    exact hsum.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hnonneg_N) hcoef_nn)

private lemma summable_increments_of_residual_bounds
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    (hxy : Summable (fun k ↦ ‖x k - y k‖))
    (hxy_succ : Summable (fun k ↦ ‖x k - y (k + 1)‖)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Summable (fun k ↦ ‖y (k + 1) - y k‖) ∧
      ∃ xStar ∈ stationarySetStar f g lTilde,
        Tendsto x atTop (𝓝 xStar) ∧ Tendsto y atTop (𝓝 xStar) := by
  have hsum_x : Summable (fun k ↦ ‖x (k + 1) - x k‖) := by
    have hxy1 : Summable (fun k ↦ ‖x (k + 1) - y (k + 1)‖) := (summable_nat_add_iff 1).2 hxy
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hxy1.add hxy_succ)
    rw [show x (k + 1) - x k = (x (k + 1) - y (k + 1)) - (x k - y (k + 1)) by abel]
    exact norm_sub_le _ _
  have hsum_y : Summable (fun k ↦ ‖y (k + 1) - y k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hxy_succ.add hxy)
    rw [show y (k + 1) - y k = -(x k - y (k + 1)) + (x k - y k) by abel]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist
    (by simpa [dist_eq_norm, norm_sub_rev] using hsum_x)
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxy_zero : Tendsto (fun k ↦ x k - y k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_norm_x_sub_y_zero hreg hprox hrun)
  have hy_lim : Tendsto y atTop (𝓝 xStar) := by simpa using hx_lim.sub hxy_zero
  have hx_ω : xStar ∈ seqClusterSet x :=
    mem_seqClusterSet_of_tendsto_subseq strictMono_id hx_lim
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpg_star, _⟩ :=
    exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
      hreg hprox hrun hbdd hmod hx_ω
  have hx_stat : xStar ∈ stationarySetStar f g lTilde := by
    rw [mem_stationarySetStar_iff, pgResidualSetStar_apply]
    have hlTilde_pos : 0 < lTilde := by
      rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _⟩
      have hL : 0 < L := (isCompositeRegular_iff.1 hreg).2.2.2.1
      linarith
    rw [zero_mem_pgResidualSet_iff (inv_pos.2 hlTilde_pos).ne']
    rw [← pgMapStar_apply, hpg_star]
    exact Set.mem_singleton _
  exact ⟨hsum_x, hsum_y, xStar, hx_stat, hx_lim, hy_lim⟩

/-- Theorem 4.1: under `IsCompositeRegular`, `IsProxRegularObjective`,
`IsPGSSNRun`, `Bornology.IsBounded (Set.range x)`, `IsClusterProxModulusBounded`, and the KL
property of exponent `θ ∈ [1/2, 1 / (2 - ϱ))` on `ω(x⁰)`, the iterate increments are summable and
both `{x^k}` and `{y^k}` converge to the same `x* ∈ 𝒳*`. -/
theorem summable_increments_and_tendsto_of_hasSubdiffLojasiewiczAt
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) (1 / (2 - ϱ)))
    (hKL : ∀ xStar ∈ seqClusterSet x, HasSubdiffLojasiewiczAt (compositeObj f g) xStar θ) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Summable (fun k ↦ ‖y (k + 1) - y k‖) ∧
      ∃ xStar ∈ stationarySetStar f g lTilde,
        Tendsto x atTop (𝓝 xStar) ∧ Tendsto y atTop (𝓝 xStar) := by
  rcases isPGSSNConstants_iff.1 (run_const hrun) with
    ⟨hβ0, hβ1, _, _, _, hτ0, hτ1, hϱ0, hϱ1, _, hςHigh, _, _⟩
  have hϱ_lt1 : ϱ < 1 := by linarith
  have h2ϱ_gt1 : 1 < 2 - ϱ := by linarith
  have hinv_lt1 : 1 / (2 - ϱ) < 1 := (div_lt_one (by linarith)).2 h2ϱ_gt1
  have hθ_Ico1 : θ ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hθ.1, hθ.2.trans hinv_lt1⟩
  have hmul : θ * (2 - ϱ) < 1 := (lt_div_iff₀ (by linarith)).1 hθ.2
  have hxy := summable_norm_x_sub_y_of_kl hreg hprox hrun hbdd hKL
  have hr_pow := summable_norm_pgResidualStar_rpow_of_mul_lt_one hreg hprox hrun hbdd hmod
    hθ_Ico1 ⟨hϱ0, hϱ_lt1⟩ hmul hKL
  obtain ⟨kBar, hkBar⟩ := eventually_m_eq_zero_and_gammaTilde_eq_inv_lTilde
    hreg hprox hrun hbdd hmod
  have hr_zero := tendsto_norm_pgResidual_zero hreg hprox hrun hbdd
  have hr_star_zero : Tendsto (fun k ↦ ‖pgResidualStar f g lTilde (x k)‖) atTop (𝓝 0) := by
    refine hr_zero.congr' (eventually_atTop.2 ⟨kBar + 1, fun k hk ↦ ?_⟩)
    dsimp only
    rw [pgResidualStar_apply, (hkBar k hk).2.1]
  have hr_le1 : ∀ᶠ k in atTop, ‖pgResidualStar f g lTilde (x k)‖ ≤ 1 :=
    (Metric.tendsto_nhds.1 hr_star_zero 1 zero_lt_one).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk; exact hk.le
  have hr_lin : Summable (fun k ↦ ‖pgResidualStar f g lTilde (x k)‖) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 hr_le1
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_nat_add_iff K).2 hr_pow)
    have hr1 : ‖pgResidualStar f g lTilde (x (j + K))‖ ^ (1 : ℝ) ≤
        ‖pgResidualStar f g lTilde (x (j + K))‖ ^ ϱ :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hK (j + K) (by omega)) hϱ0.le hϱ_lt1.le
    simpa only [Real.rpow_one] using hr1
  have hlTilde_pos : 0 < lTilde := by
    rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _⟩
    have hL : 0 < L := (isCompositeRegular_iff.1 hreg).2.2.2.1
    linarith
  have hsum_bound : Summable (fun k ↦ ςHigh * ‖pgResidualStar f g lTilde (x k)‖ ^ ϱ +
      lTilde⁻¹ * ‖pgResidualStar f g lTilde (x k)‖) :=
    (Summable.mul_left ςHigh hr_pow).add (Summable.mul_left lTilde⁻¹ hr_lin)
  have hxy_succ : Summable (fun k ↦ ‖x k - y (k + 1)‖) := by
    rw [← summable_nat_add_iff (kBar + 1)]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_nat_add_iff (kBar + 1)).2 hsum_bound)
    let k := j + (kBar + 1)
    have hk : kBar < k := by omega
    have hstep := run_step hrun k
    have hγ_eq := (hkBar k hk).2.1
    have hsub_eq : x k - y (k + 1) =
        -((β ^ l k) • d k + (1 - β ^ l k) • (pgSelectionStar f g lTilde (x k) - x k)) := by
      rw [hstep.2.2.2.2.2.2.2.2.2.2.2.2, ssnTrialPoint_def, hγ_eq, ← pgSelectionStar_apply]
      set p := pgSelectionStar f g lTilde (x k)
      module
    have hsel_eq : pgSelectionStar f g lTilde (x k) - x k =
        -(lTilde⁻¹ • pgResidualStar f g lTilde (x k)) := by
      rw [pgResidualStar_apply, pgSelectionStar_apply, pgResidual_def,
        smul_inv_smul₀ (inv_pos.2 hlTilde_pos).ne']
      abel
    have hβ_nn : 0 ≤ β ^ l k := pow_nonneg hβ0.le (l k)
    have hβ_le : β ^ l k ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    rw [hsub_eq, norm_neg, hsel_eq]
    have htri := norm_add_le ((β ^ l k) • d k)
      ((1 - β ^ l k) • (-(lTilde⁻¹ • pgResidualStar f g lTilde (x k))))
    have hd_bd : ‖(β ^ l k) • d k‖ ≤ ςHigh * ‖pgResidualStar f g lTilde (x k)‖ ^ ϱ := by
      rw [norm_smul, Real.norm_of_nonneg hβ_nn]
      have hd_ball : ‖d k‖ ≤ ς k * ‖pgResidualStar f g lTilde (x k)‖ ^ ϱ := by
        have hb := hstep.2.2.2.2.2.2.2.2.2.1
        rw [Metric.mem_closedBall, dist_zero_right, hγ_eq, ← pgResidualStar_apply] at hb
        exact hb
      exact (mul_le_of_le_one_left (norm_nonneg _) hβ_le).trans
        (hd_ball.trans (mul_le_mul_of_nonneg_right hstep.2.2.2.2.2.2.2.2.1.2
          (Real.rpow_nonneg (norm_nonneg _) ϱ)))
    have hr_bd : ‖(1 - β ^ l k) • (-(lTilde⁻¹ • pgResidualStar f g lTilde (x k)))‖ ≤
        lTilde⁻¹ * ‖pgResidualStar f g lTilde (x k)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hβ_le), norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_pos.2 hlTilde_pos).le]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    exact htri.trans (add_le_add hd_bd hr_bd)
  exact summable_increments_of_residual_bounds hreg hprox hrun hbdd hmod hxy hxy_succ

/-- Remark 4.1(ii) (`Final_version.tex:729`): any KL exponent `θ₀ ∈ (0, 1 / (2 - ϱ))` (in
particular `θ₀ ≤ 1 / 2`) yields the full convergence conclusion of Theorem 4.1 by monotonicity of
KL exponents (`HasSubdiffLojasiewiczAt.mono_exponent`). -/
theorem summable_increments_and_tendsto_of_hasSubdiffLojasiewiczAt_mono
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) (1 / (2 - ϱ)))
    (hKL : ∀ xStar ∈ seqClusterSet x, HasSubdiffLojasiewiczAt (compositeObj f g) xStar θ₀) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Summable (fun k ↦ ‖y (k + 1) - y k‖) ∧
      ∃ xStar ∈ stationarySetStar f g lTilde,
        Tendsto x atTop (𝓝 xStar) ∧ Tendsto y atTop (𝓝 xStar) := by
  have hϱ : 0 < ϱ := (isPGSSNConstants_iff.1 (run_const hrun)).2.2.2.2.2.2.2.1
  have hτ : 0 < τ := (isPGSSNConstants_iff.1 (run_const hrun)).2.2.2.2.2.1
  have hϱ1 : ϱ < 1 - τ := (isPGSSNConstants_iff.1 (run_const hrun)).2.2.2.2.2.2.2.2.1
  have h2ϱ_lt2 : 2 - ϱ < 2 := by linarith
  have h2ϱ_pos : 0 < 2 - ϱ := by linarith
  have hinv_gt : (1 / 2 : ℝ) < 1 / (2 - ϱ) := one_div_lt_one_div_of_lt h2ϱ_pos h2ϱ_lt2
  have hinv_lt1 : 1 / (2 - ϱ) < 1 := (div_lt_one h2ϱ_pos).2 (by linarith)
  let θ : ℝ := max θ₀ (1 / 2)
  have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) (1 / (2 - ϱ)) :=
    ⟨le_max_right _ _, max_lt hθ₀.2 hinv_gt⟩
  have hKL_θ : ∀ xStar ∈ seqClusterSet x, HasSubdiffLojasiewiczAt (compositeObj f g) xStar θ :=
    fun xStar hxStar ↦
      (hKL xStar hxStar).mono_exponent (le_max_left _ _) (hθ_mem.2.trans hinv_lt1)
  exact summable_increments_and_tendsto_of_hasSubdiffLojasiewiczAt
    hreg hprox hrun hbdd hmod hθ_mem hKL_θ

/-- Repaired closed-endpoint Theorem 4.1 at `θ = 1 / (2 - ϱ)`: when `H k` is eventually positive
semidefinite (`0 ≤ ⟪v, H k v⟫`), Step (2b) enforces `‖d^k‖ = O(‖ℛ_*(x^k)‖^{1 - τ})`, and
since `1 / (2 - ϱ) < 1 / (1 + τ)`, finite-length summability and full convergence hold at
`θ = 1 / (2 - ϱ)`. -/
theorem summable_increments_and_tendsto_endpoint_of_eventually_psd
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    (hpsd : ∀ᶠ k in atTop, ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪v, H k v⟫)
    (hKL : ∀ xStar ∈ seqClusterSet x,
      HasSubdiffLojasiewiczAt (compositeObj f g) xStar (1 / (2 - ϱ))) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Summable (fun k ↦ ‖y (k + 1) - y k‖) ∧
      ∃ xStar ∈ stationarySetStar f g lTilde,
        Tendsto x atTop (𝓝 xStar) ∧ Tendsto y atTop (𝓝 xStar) := by
  have hreg_copy := hreg
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, hdom, hL, _, _, hlip, _, _, _, _⟩
  rcases isPGSSNConstants_iff.1 (run_const hrun) with
    ⟨hβ0, hβ1, hα, _, hlTilde, hτ0, hτ1, hϱ0, hϱ1, _, _, hσLow, _⟩
  have hlTilde_pos : 0 < lTilde := by linarith
  have hinv_pos : 0 < lTilde⁻¹ := inv_pos.2 hlTilde_pos
  have hinv_lt_L : lTilde⁻¹ < 1 / L := by rw [one_div]; exact inv_strictAnti₀ hL (by linarith)
  have hinvL : lTilde⁻¹ * L < 1 :=
    (mul_lt_mul_of_pos_right hinv_lt_L hL).trans_eq (one_div_mul_cancel hL.ne')
  let μ : ℝ := 1 - τ
  have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hτ1, sub_lt_self _ hτ0⟩
  have hθ_mem : (1 / (2 - ϱ)) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    have hϱ_lt1 : ϱ < 1 := by linarith
    refine ⟨?_, (div_lt_one (by linarith)).2 (by linarith)⟩
    rw [one_div, one_div]
    exact inv_anti₀ (by linarith) (by linarith)
  have hmul : (1 / (2 - ϱ)) * (2 - μ) < 1 := by
    have h2μ : 2 - μ = 1 + τ := by dsimp [μ]; ring
    have hlt : 1 + τ < 2 - ϱ := by linarith
    rw [h2μ, one_div_mul_eq_div]
    exact (div_lt_one (by linarith)).2 hlt
  have hxy := summable_norm_x_sub_y_of_kl hreg_copy hprox hrun hbdd hKL
  have hr_pow := summable_norm_pgResidualStar_rpow_of_mul_lt_one hreg_copy hprox hrun hbdd hmod
    hθ_mem hμ_mem hmul hKL
  obtain ⟨kBar, hkBar⟩ := eventually_m_eq_zero_and_gammaTilde_eq_inv_lTilde
    hreg_copy hprox hrun hbdd hmod
  obtain ⟨K_psd, hK_psd⟩ := eventually_atTop.1 hpsd
  have hr_zero := tendsto_norm_pgResidual_zero hreg_copy hprox hrun hbdd
  have hr_star_zero : Tendsto (fun k ↦ ‖pgResidualStar f g lTilde (x k)‖) atTop (𝓝 0) := by
    refine hr_zero.congr' (eventually_atTop.2 ⟨kBar + 1, fun k hk ↦ ?_⟩)
    dsimp only
    rw [pgResidualStar_apply, (hkBar k hk).2.1]
  have hr_le1 : ∀ᶠ k in atTop, ‖pgResidualStar f g lTilde (x k)‖ ≤ 1 :=
    (Metric.tendsto_nhds.1 hr_star_zero 1 zero_lt_one).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk; exact hk.le
  have hr_lin : Summable (fun k ↦ ‖pgResidualStar f g lTilde (x k)‖) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 hr_le1
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_nat_add_iff K).2 hr_pow)
    have hr1 : ‖pgResidualStar f g lTilde (x (j + K))‖ ^ (1 : ℝ) ≤
        ‖pgResidualStar f g lTilde (x (j + K))‖ ^ μ :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hK (j + K) (by omega))
        hμ_mem.1.le hμ_mem.2.le
    simpa only [Real.rpow_one] using hr1
  let K₀ : ℕ := max (kBar + 1) K_psd
  have hd_bound : ∀ k ≥ K₀, ‖d k‖ ≤ (4 / σLow) * ‖pgResidualStar f g lTilde (x k)‖ ^ μ := by
    intro k hk
    have hstep := run_step hrun k
    have hk_gt : kBar < k := by omega
    have hγ_eq := (hkBar k hk_gt).2.1
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
        Metric.closedBall 0 (ς k * ‖pgResidual f g (γTilde k) (x k)‖ ^ ϱ) := by
      rw [Metric.mem_closedBall, dist_self]
      exact mul_nonneg (by linarith [hstep.2.2.2.2.2.2.2.2.1.1])
        (Real.rpow_nonneg (norm_nonneg _) ϱ)
    have hq_le0 : ssnSubproblemObj f g (γTilde k) τ (σ k) (x k) (H k) (d k) ≤ 0 := by
      have hm := isMinOn_iff.1 hstep.2.2.2.2.2.2.2.2.2.2.1 0 h0_mem
      rwa [ssnSubproblemObj_zero] at hm
    rw [ssnSubproblemObj_def] at hq_le0
    set r := pgResidual f g (γTilde k) (x k)
    have hr_eq : r = pgResidualStar f g lTilde (x k) := by rw [pgResidualStar_apply, ← hγ_eq]
    have hpsd_k := hK_psd k (by omega) (d k)
    have hinner_exp : ⟪d k, (H k + (‖r‖ ^ τ * σ k) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (d k)⟫ =
        ⟪d k, H k (d k)⟫ + ‖r‖ ^ τ * σ k * ‖d k‖ ^ 2 := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc]
    rw [hinner_exp] at hq_le0
    have hlin_bd : (1 / 2 : ℝ) * (‖r‖ ^ τ * σ k * ‖d k‖ ^ 2) ≤
        2 * ‖r‖ * ‖d k‖ := by
      have hQ : ‖hessianShift f (γTilde k) (x k)‖ ≤ 2 := by
        rw [hγ_eq]
        have h1 := norm_hessianShift_le hO hL.le hinv_pos.le hlip
          (hdom (pgSSNRun_x_mem_effDom hrun k))
        have h2 : lTilde⁻¹ * L < 1 := hinvL
        linarith
      have hcs : -⟪hessianShift f (γTilde k) (x k) r, d k⟫ ≤
          ‖hessianShift f (γTilde k) (x k) r‖ * ‖d k‖ := by
        simpa only [inner_neg_left, norm_neg] using
          real_inner_le_norm (-hessianShift f (γTilde k) (x k) r) (d k)
      have hQr : ‖hessianShift f (γTilde k) (x k) r‖ ≤ 2 * ‖r‖ :=
        ((hessianShift f (γTilde k) (x k)).le_opNorm r).trans
          (mul_le_mul_of_nonneg_right hQ (norm_nonneg r))
      nlinarith [norm_nonneg (d k)]
    by_cases hdr : ‖d k‖ = 0
    · rw [hdr]; positivity
    · have hd_pos : 0 < ‖d k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdr)
      have hr0_case : ‖r‖ = 0 → False := fun hr0 ↦ by
        have hdk_ball : ‖d k‖ ≤ ς k * ‖r‖ ^ ϱ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hstep.2.2.2.2.2.2.2.2.2.1
        rw [hr0, Real.zero_rpow hϱ0.ne', mul_zero] at hdk_ball
        linarith
      have hr_pos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0_case)
      have hσ_pos : σLow ≤ σ k := hstep.2.2.2.2.2.2.2.1.1
      have h1 : (1 / 2 : ℝ) * (‖r‖ ^ τ * σLow) * ‖d k‖ ≤ 2 * ‖r‖ := by
        have hle1 : (1 / 2 : ℝ) * (‖r‖ ^ τ * σLow * ‖d k‖) * ‖d k‖ ≤
            (1 / 2 : ℝ) * (‖r‖ ^ τ * σ k * ‖d k‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hσ_pos (Real.rpow_nonneg hr_pos.le τ)
          nlinarith [sq_nonneg (‖d k‖)]
        have h2 : (1 / 2 : ℝ) * (‖r‖ ^ τ * σLow * ‖d k‖) * ‖d k‖ ≤ 2 * ‖r‖ * ‖d k‖ :=
          hle1.trans hlin_bd
        have h3 := le_of_mul_le_mul_right h2 hd_pos
        linarith
      have hden_pos : 0 < (1 / 2 : ℝ) * (‖r‖ ^ τ * σLow) :=
        mul_pos (by norm_num) (mul_pos (Real.rpow_pos_of_pos hr_pos τ) (by linarith))
      have hdiv := (le_div_iff₀' hden_pos).2 h1
      have hr_div : 2 * ‖r‖ / ((1 / 2 : ℝ) * (‖r‖ ^ τ * σLow)) = (4 / σLow) * ‖r‖ ^ μ := by
        rw [show μ = 1 - τ by rfl, Real.rpow_sub hr_pos, Real.rpow_one]
        field_simp [hσLow.ne', (Real.rpow_pos_of_pos hr_pos τ).ne']
        ring
      rwa [hr_div, hr_eq] at hdiv
  have hsum_bound : Summable (fun k ↦ (4 / σLow) * ‖pgResidualStar f g lTilde (x k)‖ ^ μ +
      lTilde⁻¹ * ‖pgResidualStar f g lTilde (x k)‖) :=
    (Summable.mul_left (4 / σLow) hr_pow).add (Summable.mul_left lTilde⁻¹ hr_lin)
  have hxy_succ : Summable (fun k ↦ ‖x k - y (k + 1)‖) := by
    rw [← summable_nat_add_iff K₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_nat_add_iff K₀).2 hsum_bound)
    let k := j + K₀
    have hk_gt : kBar < k := by omega
    have hstep := run_step hrun k
    have hγ_eq := (hkBar k hk_gt).2.1
    have hsub_eq : x k - y (k + 1) =
        -((β ^ l k) • d k + (1 - β ^ l k) • (pgSelectionStar f g lTilde (x k) - x k)) := by
      rw [hstep.2.2.2.2.2.2.2.2.2.2.2.2, ssnTrialPoint_def, hγ_eq, ← pgSelectionStar_apply]
      set p := pgSelectionStar f g lTilde (x k)
      module
    have hsel_eq : pgSelectionStar f g lTilde (x k) - x k =
        -(lTilde⁻¹ • pgResidualStar f g lTilde (x k)) := by
      rw [pgResidualStar_apply, pgSelectionStar_apply, pgResidual_def,
        smul_inv_smul₀ (inv_pos.2 hlTilde_pos).ne']
      abel
    have hβ_nn : 0 ≤ β ^ l k := pow_nonneg hβ0.le (l k)
    have hβ_le : β ^ l k ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    rw [hsub_eq, norm_neg, hsel_eq]
    have htri := norm_add_le ((β ^ l k) • d k)
      ((1 - β ^ l k) • (-(lTilde⁻¹ • pgResidualStar f g lTilde (x k))))
    have hd_bd : ‖(β ^ l k) • d k‖ ≤ (4 / σLow) * ‖pgResidualStar f g lTilde (x k)‖ ^ μ := by
      rw [norm_smul, Real.norm_of_nonneg hβ_nn]
      exact (mul_le_of_le_one_left (norm_nonneg _) hβ_le).trans (hd_bound k (by omega))
    have hr_bd : ‖(1 - β ^ l k) • (-(lTilde⁻¹ • pgResidualStar f g lTilde (x k)))‖ ≤
        lTilde⁻¹ * ‖pgResidualStar f g lTilde (x k)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hβ_le), norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_pos.2 hlTilde_pos).le]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    exact htri.trans (add_le_add hd_bd hr_bd)
  exact summable_increments_of_residual_bounds hreg_copy hprox hrun hbdd hmod hxy hxy_succ

end GlobalConvergence

end Papers.arxiv_2509_05765
